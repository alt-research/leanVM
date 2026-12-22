#[cfg(test)]
mod leanisa_regression {
    use super::*;

    const K: [u64; 3] = [u64::MAX, 1 << 63, 0x0123_4567_89ab_cdef];
    const WORD: F192 = F192::new(K[0], K[1], K[2]);
    const INPUT: [F192; 2] = [F192::ZERO, F192::ONE];

    fn set(o: u32, [a, b, c]: [u64; 3]) -> Op {
        Op::Set {
            o,
            k: verifier::E::new(a, b, c),
        }
    }

    fn xor(a: u32, b: u32, c: u32) -> Op {
        Op::Xor { a, b, c }
    }

    fn program(mut code: Vec<Op>) -> Program {
        // In the main frame the last slot halts before its instruction runs.
        code.push(set(0, K));
        Program::from(isa::CompiledProgram {
            prog: code,
            hints: Default::default(),
            main_frame: 8,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
        })
    }

    fn run(code: Vec<Op>) -> Result<Execution, ExecError> {
        execute(&program(code), &[], INPUT)
    }

    #[test]
    fn writes_an_unset_cell_and_advances() {
        let e = run(vec![set(3, K)]).unwrap();
        assert_eq!(e.cycles, 1);
        assert_eq!(e.rows(), [0, 0, 1, 0, 0, 0]);
        assert_eq!(e.trace.bytecode_count, [1, 0]);
        let row = e.trace.set.get(0);
        assert_eq!((row.pc, row.fp, row.r, row.bytecode_read), (0, 0, 0, 0));
        let cell = e.mem.cell(3);
        assert_eq!((cell.state, cell.word, cell.count), (State::Written, WORD, 1));
        assert_eq!(e.mem.cell(2), Cell::UNWRITTEN);
        assert_eq!(e.mem.cell(4), Cell::UNWRITTEN);
        assert_eq!(e.mem.word(0), F192::ZERO);
        assert_eq!(e.mem.word(1), F192::ONE);
    }

    #[test]
    fn writes_relative_to_a_nonzero_frame_and_returns_to_main() {
        // Cell 1 holds the public input one, both a true condition and the address of main's frame.
        let e = run(vec![
            set(2, [isa::g_pow(1), 0, 0]),
            set(3, [isa::g_pow(4), 0, 0]),
            set(4, [isa::g_pow(6), 0, 0]),
            Op::Jump { oc: 1, od: 3, of: 2 },
            set(5, K),
            Op::Jump { oc: 0, od: 3, of: 0 },
            set(7, [0; 3]),
        ])
        .unwrap();
        assert_eq!(e.cycles, 7);
        assert_eq!(e.rows(), [0, 0, 5, 0, 2, 0]);
        let store = e.trace.set.get(3);
        assert_eq!((store.pc, store.fp, store.r), (4, 1, 0));
        assert_eq!(e.mem.cell(5), Cell::UNWRITTEN);
        let cell = e.mem.cell(6);
        assert_eq!((cell.state, cell.word, cell.count), (State::Written, WORD, 1));
        let back = e.trace.set.get(4);
        assert_eq!((back.pc, back.fp), (6, 0));
    }

    #[test]
    fn counts_equal_writes_and_records_written_zero() {
        let e = run(vec![set(3, K), set(3, K), set(4, [0; 3])]).unwrap();
        assert_eq!(e.cycles, 3);
        assert_eq!(e.rows(), [0, 0, 3, 0, 0, 0]);
        assert_eq!(e.trace.bytecode_count, [1, 1, 1, 0]);
        for (pc, before) in [0, 1, 0].into_iter().enumerate() {
            let row = e.trace.set.get(pc);
            assert_eq!((row.pc, row.fp, row.r, row.bytecode_read), (pc as u32, 0, before, 0));
        }
        let repeated = e.mem.cell(3);
        assert_eq!((repeated.word, repeated.count), (WORD, 2));
        let zero = e.mem.cell(4);
        assert_eq!((zero.state, zero.word, zero.count), (State::Written, F192::ZERO, 1));
    }

    #[test]
    fn rejects_a_difference_in_any_limb() {
        for limb in 0..3 {
            let mut changed = K;
            changed[limb] ^= 1;
            let err = run(vec![set(3, K), set(3, changed), set(4, K)])
                .err()
                .expect("conflict");
            assert_eq!(err.pc, 1);
            assert_eq!(
                err.fault,
                Fault::Conflict {
                    cell: 3,
                    had: WORD,
                    new: F192::new(changed[0], changed[1], changed[2]),
                    hint: None,
                }
            );
        }
    }

    #[test]
    fn checks_the_frame_relative_address_before_storing() {
        // Check the last legal address with cell_at alone to avoid growing the paged memory.
        assert_eq!(MAX_CELLS, 1 << 28);
        assert_eq!(cell_at(7, MAX_CELLS - 8), Ok(MAX_CELLS - 1));
        assert_eq!(cell_at(7, MAX_CELLS - 7), Err(Fault::OutOfMemory));
        assert_eq!(cell_at(1, u32::MAX), Err(Fault::OutOfMemory));
        assert_eq!(cell_at(0, MAX_CELLS), Err(Fault::OutOfMemory));
        let err = run(vec![set(MAX_CELLS, K)]).err().expect("outside memory");
        assert_eq!((err.pc, err.fault), (0, Fault::OutOfMemory));
    }

    #[test]
    fn xor_reads_and_counts_in_operand_order() {
        let other = [7, 0x1234, u64::MAX];
        let sum = F192::new(K[0] ^ other[0], K[1] ^ other[1], K[2] ^ other[2]);
        // Addresses, expected output and access counts before each read or write.
        for ([a, b, c], expected, counts) in [
            ([2, 3, 4], sum, [1, 1, 0]),
            ([2, 2, 4], F192::ZERO, [1, 2, 0]),
            ([2, 0, 2], WORD, [1, 0, 2]),
            ([0, 2, 2], WORD, [0, 1, 2]),
            ([0, 0, 0], F192::ZERO, [0, 1, 2]),
        ] {
            let e = run(vec![set(2, K), set(3, other), xor(a, b, c)]).unwrap();
            assert_eq!(e.rows(), [1, 0, 2, 0, 0, 0]);
            assert_eq!(e.trace.bytecode_count, [1, 1, 1, 0]);
            assert!(e.unconstrained_reads.is_empty());
            let row = e.trace.xor.get(0);
            assert_eq!((row.pc, row.fp, row.bytecode_read), (2, 0, 0));
            assert_eq!([row.ra, row.rb, row.rc], counts);
            let out = e.mem.cell(c as usize);
            assert_eq!(
                (out.state, out.word, out.count),
                (State::Written, expected, counts[2] + 1)
            );
        }
    }

    #[test]
    fn xor_reports_each_unwritten_source_once_and_proving_refuses_it() {
        // Each address in 2..=4 starts unwritten. The first read fixes its value to zero.
        for ([a, b, c], fresh, before, after) in [
            ([3, 2, 4], vec![3, 2], [0, 0, 0], [1, 1, 1]),
            ([2, 2, 4], vec![2], [0, 1, 0], [2, 0, 1]),
            ([2, 3, 2], vec![2, 3], [0, 0, 1], [2, 1, 0]),
            ([2, 3, 3], vec![2, 3], [0, 0, 1], [1, 2, 0]),
            ([2, 2, 2], vec![2], [0, 1, 2], [3, 0, 0]),
        ] {
            let p = program(vec![xor(a, b, c)]);
            let e = execute(&p, &[], INPUT).unwrap();
            assert_eq!(e.unconstrained_reads, fresh);
            let row = e.trace.xor.get(0);
            assert_eq!([row.ra, row.rb, row.rc], before);
            for (i, count) in after.into_iter().enumerate() {
                let cell = e.mem.cell(i + 2);
                let state = if count == 0 { State::Unwritten } else { State::Written };
                assert_eq!((cell.state, cell.word, cell.count), (state, F192::ZERO, count));
            }
            let err = prove(&p, &[], INPUT, crate::pcs::TEST_LOG_INV_RATE).err();
            assert_eq!(err, Some(ProveError::UnconstrainedReads(fresh)));
        }
    }

    #[test]
    fn set_and_xor_can_touch_one_cell_four_times() {
        let e = run(vec![set(2, [0; 3]), xor(2, 2, 2), set(3, K)]).unwrap();
        let row = e.trace.xor.get(0);
        assert_eq!((row.ra, row.rb, row.rc), (1, 2, 3));
        assert_eq!((e.mem.word(2), e.mem.cell(2).count), (F192::ZERO, 4));
        assert!(e.unconstrained_reads.is_empty());

        // The same operation conflicts when SET fixed a nonzero word.
        let err = run(vec![set(2, K), xor(2, 2, 2), set(3, K)]).err().unwrap();
        assert_eq!(err.pc, 1);
        assert_eq!(
            err.fault,
            Fault::Conflict {
                cell: 2,
                had: WORD,
                new: F192::ZERO,
                hint: None,
            }
        );
    }

    #[test]
    fn set_supplies_only_its_own_address() {
        let p = program(vec![set(2, K), xor(2, 3, 2), set(4, K)]);
        let e = execute(&p, &[], INPUT).unwrap();
        assert_eq!(e.mem.word(2), WORD);
        assert_eq!(e.unconstrained_reads, [3]);
        let error = prove(&p, &[], INPUT, crate::pcs::TEST_LOG_INV_RATE).err();
        assert_eq!(error, Some(ProveError::UnconstrainedReads(vec![3])));
    }

    #[test]
    fn conflicting_set_stops_before_invalid_xor() {
        let error = run(vec![set(0, K), xor(MAX_CELLS, 0, 0), set(4, K)]).err().unwrap();
        assert_eq!(error.pc, 0);
        assert!(matches!(error.fault, Fault::Conflict { cell: 0, .. }));
    }

    #[test]
    fn repeated_xor_preserves_an_equal_output() {
        let e = run(vec![set(2, K), xor(2, 1, 3), xor(1, 2, 3)]).unwrap();
        assert_eq!(e.rows(), [2, 0, 1, 0, 0, 0]);
        assert_eq!(e.mem.word(3), F192::new(K[0] ^ 1, K[1], K[2]));
        assert_eq!(e.mem.cell(3).count, 2);
        let row = e.trace.xor.get(1);
        assert_eq!((row.pc, row.ra, row.rb, row.rc), (2, 1, 2, 1));
    }

    fn in_other_frame(op: Op) -> Result<Execution, ExecError> {
        run(vec![
            set(2, [isa::g_pow(1), 0, 0]),
            set(3, [isa::g_pow(4), 0, 0]),
            set(4, [isa::g_pow(7), 0, 0]),
            Op::Jump { oc: 1, od: 3, of: 2 },
            set(5, K),
            op,
            Op::Jump { oc: 0, od: 3, of: 0 },
        ])
    }

    #[test]
    fn xor_uses_the_set_result_in_the_same_nonzero_frame() {
        let e = in_other_frame(xor(5, 0, 6)).unwrap();
        assert_eq!(e.cycles, 7);
        assert_eq!(e.rows(), [1, 0, 4, 0, 2, 0]);
        assert_eq!(e.trace.bytecode_count, [1, 1, 1, 1, 1, 1, 1, 0]);
        assert!(e.unconstrained_reads.is_empty());
        let store = e.trace.set.get(3);
        let row = e.trace.xor.get(0);
        assert_eq!((store.pc, store.fp, store.r), (4, 1, 0));
        assert_eq!((row.pc, row.fp, row.bytecode_read), (5, 1, 0));
        assert_eq!([row.ra, row.rb, row.rc], [1, 1, 0]);
        assert_eq!(e.mem.cell(5), Cell::UNWRITTEN);
        assert_eq!(e.mem.word(6), WORD);
        assert_eq!(e.mem.word(7), F192::new(K[0] ^ 1, K[1], K[2]));
    }

    #[test]
    fn xor_cannot_change_the_set_result_or_infer_an_unwritten_operand() {
        let err = in_other_frame(xor(5, 0, 5)).err().expect("alias conflict");
        assert_eq!(err.pc, 5);
        assert_eq!(
            err.fault,
            Fault::Conflict {
                cell: 6,
                had: WORD,
                new: F192::new(K[0] ^ 1, K[1], K[2]),
                hint: None,
            }
        );
        let err = run(vec![set(2, K), xor(1, 3, 2), set(4, K)])
            .err()
            .expect("output conflict");
        assert_eq!(err.pc, 1);
        assert_eq!(
            err.fault,
            Fault::Conflict {
                cell: 2,
                had: WORD,
                new: F192::ONE,
                hint: None
            }
        );
    }

    #[test]
    fn xor_checks_each_address_relative_to_the_frame() {
        let bad = MAX_CELLS - 1;
        assert_eq!(cell_at(1, bad), Err(Fault::OutOfMemory));
        for op in [xor(bad, 0, 6), xor(5, bad, 6), xor(5, 0, bad)] {
            let err = in_other_frame(op).err().expect("outside memory");
            assert_eq!((err.pc, err.fault), (5, Fault::OutOfMemory));
        }
    }
}
