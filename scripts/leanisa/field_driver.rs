// Run the same word operations with the Rattle projection and the native F192.
use leanisa::F192;
use std::io;

fn main() -> io::Result<()> {
    for line in io::stdin().lines() {
        let w: Vec<u64> = line?
            .split_whitespace()
            .map(|s| s.parse().expect("decimal limb"))
            .collect();
        let x = F192::new(w[0], w[1], w[2]);
        let y = F192::new(w[3], w[4], w[5]);
        let p = x.mul(y);
        let i = x.inv();
        println!("{} {} {} {} {} {}", p.c0, p.c1, p.c2, i.c0, i.c1, i.c2);
    }
    Ok(())
}
