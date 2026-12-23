//! Check the five words at the front of the actual hosted output, after all blocks have been appended.

#![cfg(test)]

use native_vm::prepare;
use sha3::{Digest, Keccak256};

// In the trace test alone, the copied caller uses a recording permutation.
mod keccak;
include!("request.rs");

fn reference(words: &[u64]) -> [u64; 5] {
    let mut hash = Keccak256::new();
    hash.update(b"leanvm-v1");
    for word in words {
        hash.update(word.to_le_bytes());
    }
    let digest = hash.finalize();
    let mut header = [0; 5];
    for (lane, octets) in header[..4].iter_mut().zip(digest.chunks_exact(8)) {
        *lane = u64::from_le_bytes(octets.try_into().unwrap());
    }
    header[4] = words.len() as u64;
    header
}

fn check(words: &[u64]) {
    let actual = prepare(words);
    assert_eq!(actual[..5], reference(words), "word count {}", words.len());
    assert_eq!(actual[5..].is_empty(), words.is_empty());
}

#[test]
fn known_headers() {
    // tiny-keccak 2.0.2, Keccak::v256, on ASCII "leanvm-v1" alone and followed by aa 01 02 03 04 05 06 ff.
    let empty = [
        0x5dfd_43a6_bd1c_920f,
        0x1d69_4647_ade6_1752,
        0x7002_f370_35ec_f688,
        0xaa4e_8163_1b8a_516c,
        0,
    ];
    let high = [
        0xb8fb_de3d_7864_54f0,
        0x7b7d_58d7_a3f7_58f0,
        0x7e4a_8dea_7c0b_0bb3,
        0x0ca1_6a54_3248_dd82,
        1,
    ];
    assert_eq!(reference(&[]), empty);
    assert_eq!(prepare(&[]), empty);
    let one = [0xff06_0504_0302_01aa];
    assert_eq!(reference(&one), high);
    assert_eq!(prepare(&one)[..5], high);
}

#[test]
fn every_reachable_tail() {
    // 9 + 8n visits the 17 byte offsets 1, 9, ..., 129 modulo 136.
    // Lengths 14, 15 and 16 leave 121, 129 and 1 bytes respectively.
    let words: Vec<_> = (0..51u64).map(|i| u64::MAX - i * 0x0102_0304_0506_0708).collect();
    for n in 0..51 {
        check(&words[..n]);
    }
    check(&[0; 15]);
    check(&[0; 16]);
}

#[test]
fn prepared_body_keeps_the_header() {
    let mut words = vec![0; 8193];
    words[0] = 1;
    words[8191] = 1 << 63;
    words[8192] = u64::MAX;
    for n in [8191, 8192, 8193] {
        check(&words[..n]);
    }
}

#[test]
fn unused_storage_bytes_are_excluded() {
    let actual = prepare(&[0xff06_0504_0302_01aa]);
    let digest: Vec<_> = actual[..4].iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut message = b"leanvm-v1\xaa\x01\x02\x03\x04\x05\x06\xff".to_vec();
    assert_eq!(&digest[..], &Keccak256::digest(&message)[..]);
    message.extend_from_slice(&[0; 7]);
    assert_ne!(&digest[..], &Keccak256::digest(&message)[..]);
}
