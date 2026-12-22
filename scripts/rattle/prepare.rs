//! Prints the prepared words for each line of decimal bytecode words.

use std::io;

fn main() -> io::Result<()> {
    for line in io::stdin().lines() {
        let words: Vec<u64> = line?
            .split_whitespace()
            .map(|s| s.parse().expect("decimal word"))
            .collect();
        println!("{:?}", native_vm::prepare(&words));
    }
    Ok(())
}
