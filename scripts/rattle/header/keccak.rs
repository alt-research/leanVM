//! Observe every call boundary in a test copy of the hosted word reader.

use std::sync::Mutex;

include!("framing.rs");

static INPUTS: Mutex<Vec<State>> = Mutex::new(Vec::new());

// Return distinct nonzero words, including in the eight capacity lanes.
fn reply(call: usize) -> State {
    std::array::from_fn(|i| ((call as u64) << 32) | (i as u64 + 1))
}

fn keccak_f(state: &mut State) {
    let mut inputs = INPUTS.lock().unwrap();
    inputs.push(*state);
    *state = reply(inputs.len());
}

#[test]
fn every_state_before_permutation() {
    let words: Vec<_> = (1..=50u64).map(|x| x * 0x0102_0304_0506_0708).collect();
    for n in 0..=words.len() {
        let header = super::traced_header(&words[..n]);
        let inputs = std::mem::take(&mut *INPUTS.lock().unwrap());

        let mut bytes = b"leanvm-v1".to_vec();
        bytes.extend(words[..n].iter().flat_map(|w| w.to_le_bytes()));
        let blocks = bytes.len() / 136 + 1;
        bytes.push(1);
        bytes.resize(blocks * 136 - 1, 0);
        bytes.push(0x80);
        assert_eq!(inputs.len(), blocks);

        let mut expected = [0; 25];
        for (i, block) in bytes.chunks_exact(136).enumerate() {
            for (lane, octets) in block.chunks_exact(8).enumerate() {
                expected[lane] ^= u64::from_le_bytes(octets.try_into().unwrap());
            }
            assert_eq!(inputs[i], expected, "word count {n}, block {i}");
            expected = reply(i + 1);
        }
        assert_eq!(header.len(), 5);
        assert_eq!(header[..4], expected[..4]);
        assert_eq!(header[4], n as u64);
    }
}
