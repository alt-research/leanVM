//! Compare the words after the IV and bytecode length with hand-packed examples.

use native_vm::prepare;

#[test]
fn no_positions() {
    assert!(prepare(&[])[5..].is_empty());
    assert_eq!(prepare(&[0; 4])[5..], [0]);
}

#[test]
fn one_value_per_block() {
    let mut program = vec![0; 8192];
    program[0] = 7;
    assert_eq!(prepare(&program)[5..], [1, 7, 1, 0]);
    program[8191] = 7;
    assert_eq!(prepare(&program)[5..], [1, 7, 2, 0x1fff_0000]);
    program[1] = 7;
    assert_eq!(prepare(&program)[5..], [1, 7, 3, 0x0000_1fff_0001_0000]);
    program[258] = 7;
    assert_eq!(prepare(&program)[5..], [1, 7, 4, 0x1fff_0102_0001_0000]);
    program[4096] = 7;
    assert_eq!(prepare(&program)[5..], [1, 7, 5, 0x1000_0102_0001_0000, 8191]);
    program.push(7);
    assert_eq!(
        prepare(&program)[5..],
        [1, 7, 5, 0x1000_0102_0001_0000, 8191, 1, 7, 1, 0]
    );
}
