module

public import VerifiedProgram

@[expose] public section


/- A problem-only entry point. The generator's output can be arbitrary bytes. -/
namespace UV

def automatic (p : ByteArray) (proposal : Option ByteArray) : String :=
  match proposal with
  | none => "UNKNOWN"
  | some c => output p c

theorem proposal_sound (p : ByteArray) (proposal : Option ByteArray) :
    automatic p proposal = "UNKNOWN" ∨
    ∃ s t a v c, UTF p = some s ∧ UTF c = some t ∧
      decode s = some a ∧ proposal = some c ∧ decideBytes p c = some v ∧
      automatic p proposal = status v ∧ Meaning a v := by
  cases proposal with
  | none => exact .inl rfl
  | some c =>
    rcases file_to_stdout p c with h|⟨s,t,a,v,hs,ht,ha,hc,hv,hm⟩
    · exact .inl h.1
    · exact .inr ⟨s,t,a,v,c,hs,ht,ha,rfl,hc,hv,hm⟩

theorem solver_end_to_end (generate : ByteArray → Option ByteArray) (p : ByteArray) :
    let answer := automatic p (generate p)
    (answer = "PROVED" → ∃ s a, UTF p = some s ∧ decode s = some a ∧ AllSafe a) ∧
    (answer = "REFUTED" → ∃ s a, UTF p = some s ∧ decode s = some a ∧ Failure a) := by
  cases generate p with
  | none => simp [automatic]
  | some c => exact ⟨printed_positive p c, printed_negative p c⟩

end UV

def proposeIO (f : String) : IO (Option ByteArray) := do
  try
    let r ← IO.Process.output {cmd := "python", args := #["-I","-B","-X","utf8","candidate.py",f]}
    if r.exitCode == 0 then return some r.stdout.toUTF8
    return none
  catch _ => return none

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lean --run Solve.lean problem.json [problem2.json ...]"
    return 2
  for f in args do
    let p ← IO.FS.readBinFile f
    let proposal ← if p.size ≤ 2000000 then proposeIO f else pure none
    IO.println (UV.automatic p proposal)
  return 0
