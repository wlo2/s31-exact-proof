import S31Walk
open S31Engine S31Classes

/-! Part 10 harness (not part of any receipt): the walk of `S31Walk.walk` on a range of leaves of a class tree, with
every node's time logged. The tree's leaves are numbered in `tree_leaves`' order (depth first, `lo` before `hi`). The
run takes the root's rounds, the root's cuts, then descends only into nodes whose leaves meet the range `[A, B)`;
it uses `cutStep` and `leafTry`, the functions `walk` is made of. `E` is the number of retries at a leaf. A conflict at a node closes all its leaves.

Usage: WalkRun TABLE ROOT TREE NR R E A B (ROOT: the class's index, then its root line)
Output lines: `root ms`, `path i ms`, `n first depth ms ok`, `c first count` (a conflict closes leaves first … first+count-1),
`l index G|E ok|open axis`, and a final summary. -/

partial def S31Engine.CTree.leafCount : CTree → ℕ
  | .leaf _ => 1
  | .node _ _ _ lo hi => lo.leafCount + hi.leafCount

structure Stat where
  nodes : ℕ := 0
  ms : ℕ := 0
  closed : ℕ := 0
  openE : ℕ := 0
  openG : ℕ := 0

/-- Walks a subtree; `first` is the index of its first leaf. -/
partial def walkRange (C : Ctx) (pre : Pre) (R E : ℕ) (a b : ℕ) (log : IO.FS.Stream) :
    CTree → ℕ → ℕ → State → StateT Stat IO Unit
  | .leaf l, first, depth, st => do
    if first < a ∨ b ≤ first then return
    let t0 ← IO.monoMsNow
    let plain ← IO.lazyPure fun _ => leafOK C st l
    let ok ← IO.lazyPure fun _ => leafTry C pre l E R st
    let t1 ← IO.monoMsNow
    let how := if plain then "plain" else "retry"
    match l with
    | .engine .. =>
      if ok then modify fun s => { s with closed := s.closed + 1 } else modify fun s => { s with openE := s.openE + 1 }
      log.putStrLn s!"l {first} E {if ok then "ok" else "open"} {how} {t1 - t0} ms"
    | .guard _ _ axis _ =>
      if ok then modify fun s => { s with closed := s.closed + 1 } else modify fun s => { s with openG := s.openG + 1 }
      log.putStrLn s!"l {first} G {if ok then "ok" else "open"} {axis} {how} {t1 - t0} ms"
    log.flush
  | .node tile axis v lo hi, first, depth, st => do
    let nlo := lo.leafCount
    -- lo child, then hi child
    for (child, f, c) in [(lo, first, (⟨tile, axis, v⟩ : Cut)), (hi, first + nlo, (⟨tile, axis + 1, v⟩ : Cut))] do
      let cnt := child.leafCount
      if f + cnt ≤ a ∨ b ≤ f then continue
      let t0 ← IO.monoMsNow
      let s ← IO.lazyPure fun _ => cutStep C pre R c st
      let t1 ← IO.monoMsNow
      modify fun s => { s with nodes := s.nodes + 1, ms := s.ms + (t1 - t0) }
      match s with
      | none =>
        -- leaves of the subtree inside the range
        let lo' := max f a
        let hi' := min (f + cnt) b
        modify fun s => { s with closed := s.closed + (hi' - lo') }
        log.putStrLn s!"n {f} {depth + 1} {t1 - t0} conflict"
        log.putStrLn s!"c {lo'} {hi' - lo'}"
        log.flush
      | some s' =>
        log.putStrLn s!"n {f} {depth + 1} {t1 - t0} ok"
        walkRange C pre R E a b log child f (depth + 1) s'

def main (args : List String) : IO Unit := do
  let [tablePath, rootPath, treePath, nrS, rS, eS, aS, bS] := args
    | throw (IO.userError "usage: TABLE ROOT TREE NR R E A B")
  let tableText ← IO.FS.readFile tablePath
  let some T := parseTable tableText | throw (IO.userError "bad table")
  let rootLines := (← IO.FS.readFile rootPath).splitOn "\n"
  let e := classList.getD (rootLines.getD 0 "").trimAscii.toString.toNat! (0, 0, none)
  let some root := parseQuery (rootLines.getD 1 "") | throw (IO.userError "bad root")
  let some t := parseTree (← IO.FS.readFile treePath) | throw (IO.userError "bad tree")
  let (nr, R, E, a, b) := (nrS.toNat!, rS.toNat!, eS.toNat!, aS.toNat!, min bS.toNat! t.leafCount)
  let C := Ctx.free T root.owners
  let pre := Pre.of C
  let log ← IO.getStdout
  log.putStrLn s!"tree {t.size} nodes, {t.leafCount} leaves, range [{a}, {b}), R = {R}, nr = {nr}, E = {E}"
  log.putStrLn s!"tableRowsOK {tableRowsOK tableText}, tableLamOK {tableLamOK tableText}, rootOK {rootOK T e root}, B>0 {decide (0 < T.B)}, tree ok {t.ok T.B}, guardsOwned {t.guardsOwned root.owners}"
  log.flush
  let t0 ← IO.monoMsNow
  let some st0 := (← IO.lazyPure fun _ => runRounds C pre nr 0 (State.init T))
    | throw (IO.userError "root rounds end in a conflict")
  let t1 ← IO.monoMsNow
  log.putStrLn s!"root {t1 - t0} ms"
  let mut st := st0
  for c in root.path do
    let t0 ← IO.monoMsNow
    let some st' := (← IO.lazyPure fun _ => cutStep C pre R c st) | throw (IO.userError "root path conflict")
    let t1 ← IO.monoMsNow
    log.putStrLn s!"path {t1 - t0} ms"
    st := st'
  let t2 ← IO.monoMsNow
  let (_, s) ← (walkRange C pre R E a b log t 0 0 st).run {}
  let t3 ← IO.monoMsNow
  log.putStrLn s!"done leaves [{a}, {b}): closed {s.closed} of {b - a}, open engine leaves {s.openE}, open guard leaves {s.openG}; cut steps {s.nodes}, {s.ms} ms in cut steps, walk {t3 - t2} ms, all {t3 - t0} ms"
