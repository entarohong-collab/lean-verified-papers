module

public import VerifiedProgram

@[expose] public section


/- The same function as the one in UV.file_to_stdout.
   With several pairs it emits one status per pair, in order. -/
def dispatch : List String → IO UInt32
  | [] => pure 0
  | [ _ ] => do
    IO.eprintln "expected pairs of problem.json certificate.json"
    return 2
  | p :: c :: rest => do
    let a ← IO.FS.readBinFile p
    let b ← IO.FS.readBinFile c
    IO.println (UV.output a b)
    dispatch rest

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lean --run Main.lean problem.json certificate.json [problem2.json cert2.json ...]"
    return 2
  dispatch args
