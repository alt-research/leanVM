//! Reconstruct each input block from the positions emitted by the hosted caller.

use native_vm::prepare;
use std::collections::HashSet;

const BLOCK: usize = 8192;

fn check_members(program: &[u64], groups: &[u64]) {
    let mut words = groups.iter().copied();
    for block in program.chunks(BLOCK) {
        let mut keys = HashSet::new();
        let mut decoded = vec![0; block.len()];
        for _ in 0..words.next().unwrap() {
            let key = words.next().unwrap();
            let count = words.next().unwrap() as usize;
            assert_ne!(key, 0);
            assert!(keys.insert(key), "a value occurs in multiple groups");
            assert!((1..=block.len()).contains(&count));
            let mut previous = None;
            for start in (0..count).step_by(4) {
                let packed = words.next().unwrap().to_le_bytes();
                for lane in packed.chunks_exact(2).take(count - start) {
                    let i = u16::from_le_bytes([lane[0], lane[1]]) as usize;
                    assert!(i < block.len());
                    assert!(previous.is_none_or(|p| p < i), "positions are out of order");
                    assert_eq!(decoded[i], 0, "a position occurs twice");
                    decoded[i] = key;
                    previous = Some(i);
                }
            }
        }
        assert_eq!(decoded, block, "positions must reconstruct the block");
    }
    assert_eq!(words.next(), None);
}

fn check(program: &[u64]) {
    // Skip the four hash words and the program length.
    check_members(program, &prepare(program)[5..]);
}

#[test]
fn every_short_block_over_three_values() {
    for len in 0..=7 {
        for mut code in 0..3usize.pow(len) {
            let mut block = Vec::new();
            for _ in 0..len {
                block.push([0, 7, 5][code % 3]);
                code /= 3;
            }
            check(&block);
        }
    }
}

#[test]
fn extremes_of_group_count_and_size() {
    check(&[0; BLOCK]);
    check(&[u64::MAX; BLOCK]);
    check(&(1..=BLOCK as u64).collect::<Vec<_>>());
}

#[test]
fn reset_positions_across_blocks() {
    let mut program = vec![0; BLOCK + 9];
    for i in [0, 17, 42, 4096, BLOCK - 1, BLOCK, BLOCK + 3, BLOCK + 8] {
        program[i] = 1 << 63;
    }
    check(&program);
}

#[test]
#[should_panic(expected = "positions must reconstruct the block")]
fn reject_swapped_positions() {
    // Both positions occur exactly once, but each belongs to the other key.
    check_members(&[7, 5], &[2, 7, 1, 1, 5, 1, 0]);
}
