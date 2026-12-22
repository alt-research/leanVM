//! Decode the prepared aggregation guest one block at a time, following NativeVm.Model.prepare.

use std::collections::HashSet;

const BLOCK: usize = 1 << 13;

fn check_block(block: &[u64], words: &mut impl Iterator<Item = u64>) {
    let mut decoded = vec![0; block.len()];
    let mut values = HashSet::new();
    let mut previous = (0, 0);
    for _ in 0..words.next().expect("member count") {
        let value = words.next().expect("value");
        let count = words.next().expect("position count");
        assert!(value != 0 && values.insert(value));
        assert!(count > 0 && count <= block.len() as u64);
        assert!(previous < (count, value), "member order");
        previous = (count, value);

        let mut last = None;
        let mut packed = 0;
        for i in 0..count {
            if i % 4 == 0 {
                packed = words.next().expect("positions");
            }
            let position = (packed & 0xffff) as usize;
            packed >>= 16;
            assert!(last.is_none_or(|p| p < position), "position order");
            assert_eq!(decoded[position], 0, "duplicate position");
            decoded[position] = value;
            last = Some(position);
        }
        assert_eq!(packed, 0, "position padding");
    }
    assert_eq!(decoded, block);
}

#[test]
fn prepared_guest() {
    let guest = aggregation::unified_guest();
    let bytecode = guest.stacked_bytecode();
    let prepared = native_vm::prepare(bytecode);
    let mut words = prepared.iter().copied();
    for chunk in guest.bytecode().fiat_shamir_iv().chunks_exact(8) {
        assert_eq!(words.next(), Some(u64::from_le_bytes(chunk.try_into().unwrap())));
    }
    assert_eq!(words.next(), Some(bytecode.len() as u64));
    for block in bytecode.chunks(BLOCK) {
        check_block(block, &mut words);
    }
    assert_eq!(words.next(), None, "trailing prepared words");
    if let Some(path) = std::env::var_os("LEANVM_TEST_GUEST_DIR") {
        use std::io::{BufWriter, Write};
        use std::path::Path;

        let dir = Path::new(&path);
        let mut input = BufWriter::new(std::fs::File::create(dir.join("input")).unwrap());
        for word in bytecode {
            write!(input, "{word} ").unwrap();
        }
        writeln!(input).unwrap();
        input.flush().unwrap();
        std::fs::write(dir.join("expected"), format!("{prepared:?}\n")).unwrap();
    }
    println!(
        "protocol {}, {} bytecode words, {} blocks, {} prepared words",
        aggregation::PROTOCOL_VERSION,
        bytecode.len(),
        bytecode.chunks(BLOCK).len(),
        prepared.len()
    );
}

#[test]
#[should_panic(expected = "member order")]
fn rejects_reversed_tie() {
    // Both members occur once. Reversing their records preserves the decoded words.
    check_block(&[1, 2], &mut [2, 2, 1, 1, 1, 1, 0].into_iter());
}
