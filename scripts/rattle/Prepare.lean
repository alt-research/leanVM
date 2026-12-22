import NativeVm.Model.Program.Prepare

/-!
# Prepared words from the Lean model

Each line gives a program as decimal words. The empty line gives the empty program.
-/

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let text := line.trimAscii.toString
    let fields := if text.isEmpty then [] else text.splitOn " "
    let words ← fields.mapM fun field ↦ do
      let some n := field.toNat? | throw (IO.userError "expected a decimal word")
      if n ≥ 2^64 then throw (IO.userError "word exceeds UInt64")
      pure n.toUInt64
    IO.println (NativeVm.Model.prepare words)
