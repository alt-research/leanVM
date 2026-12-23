//! Compare every word after the four hash words and the bytecode length.

use native_vm::prepare;

const BLOCK: usize = 1 << 13;

// Sort (value, position) pairs before grouping. The tuple order fixes ties
// without relying on map iteration order or a stable sort.
fn expected(program: &[u64]) -> Vec<u64> {
    let mut words = Vec::new();
    for base in (0..program.len()).step_by(BLOCK) {
        let mut pairs: Vec<_> = program[base..]
            .iter()
            .take(BLOCK)
            .enumerate()
            .filter_map(|(i, &v)| (v != 0).then_some((v, i as u64)))
            .collect();
        pairs.sort_unstable();
        let mut groups: Vec<_> = pairs.chunk_by(|a, b| a.0 == b.0).collect();
        groups.sort_unstable_by_key(|g| (g.len(), g[0].0));
        words.push(groups.len() as u64);
        for group in groups {
            words.extend([group[0].0, group.len() as u64]);
            let start = words.len();
            words.resize(start + group.len().div_ceil(4), 0);
            for (i, &(_, position)) in group.iter().enumerate() {
                words[start + i / 4] |= position << (16 * (i % 4));
            }
        }
    }
    words
}

fn first_difference(program: &[u64], actual: &[u64]) -> Option<usize> {
    let words = expected(program);
    (0..words.len().max(actual.len())).find(|&i| words.get(i) != actual.get(i))
}

fn check(program: &[u64]) {
    assert_eq!(first_difference(program, &prepare(program)[5..]), None);
}

#[test]
fn hand_packed_blocks() {
    assert!(prepare(&[])[5..].is_empty());
    assert_eq!(prepare(&[0])[5..], [0]);
    assert_eq!(prepare(&[9, 7, 9, 5])[5..], [3, 5, 1, 3, 7, 1, 1, 9, 2, 0x0002_0000]);
    assert_eq!(
        prepare(&[u64::MAX, 1 << 63, 1])[5..],
        [3, 1, 1, 2, 1 << 63, 1, 1, u64::MAX, 1, 0]
    );
    for (n, last) in [
        (5, 4),
        (6, 0x0005_0004),
        (7, 0x0006_0005_0004),
        (8, 0x0007_0006_0005_0004),
    ] {
        assert_eq!(prepare(&vec![9; n])[5..], [1, 9, n as u64, 0x0003_0002_0001_0000, last]);
    }
}

#[test]
fn every_short_block_over_four_values() {
    for len in 0..=7 {
        for mut code in 0..4usize.pow(len) {
            let mut program = Vec::new();
            for _ in 0..len {
                program.push([0, 9, 7, 5][code % 4]);
                code /= 4;
            }
            check(&program);
        }
    }
}

#[test]
fn block_boundaries() {
    check(&[0; BLOCK]);
    check(&[u64::MAX; BLOCK]);
    check(&(1..=BLOCK as u64).rev().collect::<Vec<_>>());
    let mut program = vec![0; 2 * BLOCK + 5];
    for i in [
        0,
        1,
        BLOCK - 2,
        BLOCK - 1,
        BLOCK,
        2 * BLOCK - 1,
        2 * BLOCK,
        2 * BLOCK + 4,
    ] {
        program[i] = 1 << 63;
    }
    for n in [BLOCK - 1, BLOCK, BLOCK + 1, 2 * BLOCK, program.len()] {
        check(&program[..n]);
    }
}

#[test]
fn comparison_rejects_noncanonical_streams() {
    let compare = |words: &[u64]| first_difference(&[7, 5], words);
    assert_eq!(compare(&[2, 5, 1, 1, 7, 1, 0]), None);
    assert_eq!(compare(&[2, 7, 1, 0, 5, 1, 1]), Some(1)); // reversed tie
    assert_eq!(compare(&[1, 5, 1, 1, 7, 1, 0]), Some(0)); // group count
    assert_eq!(compare(&[2, 5, 2, 1, 7, 1, 0]), Some(2)); // position count
    assert_eq!(compare(&[2, 5, 1, 0x1_0001, 7, 1, 0]), Some(3)); // nonzero padding
    assert_eq!(compare(&[2, 5, 1, 1, 7, 1]), Some(6)); // truncated
    assert_eq!(compare(&[2, 5, 1, 1, 7, 1, 0, 0]), Some(7)); // trailing word
}
