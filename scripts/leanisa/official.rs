#[cfg(test)]
mod set_constant_regression {
    use super::*;

    const K: [u64; 3] = [u64::MAX, 1 << 63, 0x0123_4567_89ab_cdef];
    const WORD: F192 = F192::new(K[0], K[1], K[2]);

    fn set(o: u32, [a, b, c]: [u64; 3]) -> Op {
        Op::Set {
            o,
            k: verifier::E::new(a, b, c),
        }
    }

    fn run(mut code: Vec<Op>) -> Result<Execution, ExecError> {
        // In the main frame the last slot halts before its instruction runs.
        code.push(set(0, K));
        let program = Program::from(isa::CompiledProgram {
            prog: code,
            hints: Default::default(),
            main_frame: 8,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
        });
        execute(&program, &[], [F192::ZERO, F192::ONE])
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
}
