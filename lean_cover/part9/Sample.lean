import S31Check
open S31Engine

/-! Part 9 harness (not part of any receipt): `checkLeaf` on sample lines `mask R query verdict`, with the root
rounds of the incremental schedule computed once per class and owners. `round` never reads the context's path, so
the root state is the same for every leaf of a class, and each line's result is `checkLeaf`'s. Plain lines (`R = 0`)
run `checkLeaf` itself. Usage: Sample TABLE SAMPLE START COUNT -/

def main (args : List String) : IO Unit := do
  let [tablePath, samplePath, startS, countS] := args | throw (IO.userError "usage: TABLE SAMPLE START COUNT")
  let some T := parseTable (← IO.FS.readFile tablePath) | throw (IO.userError "bad table")
  let lines := ((← IO.FS.readFile samplePath).splitOn "\n").filter (· ≠ "")
  let mut cache : Option ((List ℕ × List ℕ) × Option State) := none
  for line in (lines.drop startS.toNat!).take countS.toNat! do
    match line.splitOn "\t" with
    | [mask, R, q, v] =>
      match parseQuery q with
      | none => IO.println s!"{mask}\tbad query"
      | some qq =>
        let r := R.toNat!
        let C := Ctx.ofTable T qq
        let pre := Pre.of C
        let nr := qq.settings.headD 24
        let t1 ← IO.monoMsNow
        let mut rootMs := 0
        let ok ← if r = 0 then IO.lazyPure fun _ => checkLeaf T qq none else do
          let key := (qq.settings, qq.owners)
          let root ← match cache with
            | some (k, st) => if k == key then pure st else do
                let st ← IO.lazyPure fun _ => runRounds C pre nr 0 (State.init T)
                cache := some (key, st); pure st
            | none => do
                let st ← IO.lazyPure fun _ => runRounds C pre nr 0 (State.init T)
                cache := some (key, st); pure st
          rootMs := (← IO.monoMsNow) - t1
          IO.lazyPure fun _ => match root with
            | none => true
            | some st => (qq.path.foldlM (fun st c => runRounds C pre r 0 (Move.apply C (.cut c) st)) st).isNone
        let t2 ← IO.monoMsNow
        IO.println s!"{mask}\tR={R}\tlen={qq.path.length}\tengine={v}\tlean={if ok then "closed" else "open"}\t{t2 - t1} ms\troot {rootMs} ms"
        (← IO.getStdout).flush
    | _ => IO.println s!"bad line"
