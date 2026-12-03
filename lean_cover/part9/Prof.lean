import S31Check
open S31Engine

/-- Part 9 timing: the parts of one leaf's check, one at a time. Usage: lean --run part9/Prof.lean TABLE SAMPLE LINE -/
def stamp (msg : String) (t : Nat) : IO Nat := do
  let t' ← IO.monoMsNow
  IO.println s!"{msg}: {t' - t} ms"
  (← IO.getStdout).flush
  pure t'

def main (args : List String) : IO Unit := do
  let [tablePath, samplePath, lineS] := args | throw (IO.userError "usage: TABLE SAMPLE LINE")
  let t ← IO.monoMsNow
  let text ← IO.FS.readFile tablePath
  let some T ← IO.lazyPure (fun _ => parseTable text) | throw (IO.userError "bad table")
  let t ← stamp s!"parse (rows {T.rows.length})" t
  let lines := ((← IO.FS.readFile samplePath).splitOn "\n").filter (· ≠ "")
  let [_, _, q, v] := (lines.getD lineS.toNat! "").splitOn "\t" | throw (IO.userError "bad line")
  let some qq := parseQuery q | throw (IO.userError "bad query")
  let C := Ctx.ofTable T qq
  let pre ← IO.lazyPure fun _ => Pre.of C
  let t ← stamp s!"pre ({pre.lam.size})" t
  let st ← IO.lazyPure fun _ => State.init T
  let t ← stamp "init" t
  let _bt ← IO.lazyPure fun _ => banTab C st
  let t ← stamp s!"banTab (live rows {(liveRows C st).length})" t
  let at' ← IO.lazyPure fun _ => arcTab C pre st
  let t ← stamp s!"arcTab ({at'.size})" t
  let r0 ← IO.lazyPure fun _ => round C pre 1 st
  let t ← stamp s!"round 1 (no arcs): {r0.map (·.2)}" t
  let r1 ← IO.lazyPure fun _ => round C pre 0 st
  let t ← stamp s!"round 0 (arcs): {r1.map (·.2)}" t
  let s24 ← IO.lazyPure fun _ => runRounds C pre 24 0 st
  let t ← stamp s!"24 rounds at the root: {s24.isSome}, engine {v}" t
  let R := (lines.getD lineS.toNat! "").splitOn "\t" |>.getD 1 "0" |>.toNat!
  let ok ← IO.lazyPure fun _ => checkLeaf T qq (if R = 0 then none else some R)
  let _ ← stamp s!"whole leaf (R={R}, {qq.path.length} cuts): lean {if ok then "closed" else "open"}, engine {v}" t
