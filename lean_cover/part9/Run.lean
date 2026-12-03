import S31Check
open S31Engine

/-- Part 9 harness: run `checkLeaf` on lines `mask R query verdict` (tab-separated, `R = 0` for from scratch) and
print the engine's verdict beside Lean's. Usage: lean --run part9/Run.lean TABLE SAMPLE START COUNT -/
def main (args : List String) : IO Unit := do
  let [tablePath, samplePath, startS, countS] := args | throw (IO.userError "usage: TABLE SAMPLE START COUNT")
  let some T := parseTable (← IO.FS.readFile tablePath) | throw (IO.userError "bad table")
  let t0 ← IO.monoMsNow
  let lam ← IO.lazyPure fun _ => lamCheck T.D T.B (lamArc T.D T.B)
  IO.println s!"table D={T.D} B={T.B} Z={T.Z} lamCheck={lam} ({(← IO.monoMsNow) - t0} ms)"
  (← IO.getStdout).flush
  let lines := ((← IO.FS.readFile samplePath).splitOn "\n").filter (· ≠ "")
  for line in (lines.drop startS.toNat!).take countS.toNat! do
    match line.splitOn "\t" with
    | [mask, R, q, v] =>
      match parseQuery q with
      | none => IO.println s!"{mask}\tbad query"
      | some qq =>
        let t1 ← IO.monoMsNow
        let ok ← IO.lazyPure fun _ => checkLeaf T qq (if R.toNat! = 0 then none else some R.toNat!)
        let t2 ← IO.monoMsNow
        IO.println s!"{mask}\tR={R}\tlen={qq.path.length}\tengine={v}\tlean={if ok then "closed" else "open"}\t{t2 - t1} ms"
        (← IO.getStdout).flush
    | _ => IO.println s!"bad line"
