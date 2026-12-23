//! Compare the hosted caller with the independent byte hash and direct lane encoder.

use std::io;

include!("reference.rs");

fn main() -> io::Result<()> {
    for line in io::stdin().lines() {
        let program = line?
            .split_whitespace()
            .map(|s| s.parse::<u64>().expect("decimal word"))
            .collect::<Vec<_>>();
        let mut oracle = reference(&program).to_vec();
        oracle.extend(expected(&program));
        let actual = native_vm::prepare(&program);
        assert_eq!(actual, oracle, "hosted prepare differs from the independent encoder");
        println!("{actual:?}");
    }
    Ok(())
}
