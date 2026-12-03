import S31Walk
open S31Engine

/-! Part 10 diagnostic (not part of any receipt): for given leaf indices of a class tree, the leaf's state under the
walk's schedule (root rounds, then each cut with `R` rounds), then extra rounds at the leaf (chunks of 4, continuing
the round number), to see after how many the leaf closes. Usage: OpenRun TABLE ROOT TREE NR R EXTRA LEAF… -/

partial def S31Engine.CTree.leafCount : CTree → ℕ
  | .leaf _ => 1
  | .node _ _ _ lo hi => lo.leafCount + hi.leafCount

/-- The cuts of leaf `i`'s path, from the tree, and the leaf itself. -/
partial def leafPath (t : CTree) (i : ℕ) : List Cut × Leaf :=
  match t with
  | .leaf l => ([], l)
  | .node tile axis v lo hi =>
    let n := lo.leafCount
    if i < n then
      let (p, l) := leafPath lo i; (⟨tile, axis, v⟩ :: p, l)
    else
      let (p, l) := leafPath hi (i - n); (⟨tile, axis + 1, v⟩ :: p, l)

def main (args : List String) : IO Unit := do
  let [tablePath, rootPath, treePath, nrS, rS, exS] := args.take 6 | throw (IO.userError "usage")
  let some T := parseTable (← IO.FS.readFile tablePath) | throw (IO.userError "bad table")
  let some root := parseQuery (((← IO.FS.readFile rootPath).splitOn "\n").getD 1 "") | throw (IO.userError "bad root")
  let some t := parseTree (← IO.FS.readFile treePath) | throw (IO.userError "bad tree")
  let (nr, R, extra) := (nrS.toNat!, rS.toNat!, exS.toNat!)
  let C := Ctx.free T root.owners
  let pre := Pre.of C
  let some st0 := (← IO.lazyPure fun _ => runRounds C pre nr 0 (State.init T)) | throw (IO.userError "root conflict")
  for s in args.drop 6 do
    let i := s.toNat!
    let (path, leaf) := leafPath t i
    let t0 ← IO.monoMsNow
    let mut st : Option State := some st0
    for c in root.path ++ path do
      st := match st with
        | none => none
        | some x => cutStep C pre R c x
    let t1 ← IO.monoMsNow
    let kind := match leaf with | .engine .. => "E" | .guard .. => "G"
    match st with
    | none => IO.println s!"leaf {i} {kind} len {path.length}: conflict at the path ({t1 - t0} ms)"
    | some x =>
      let ok0 := leafOK C x leaf
      IO.println s!"leaf {i} {kind} len {path.length}: path {t1 - t0} ms, leafOK {ok0}"
      let mut y := x
      let mut t := R
      let mut done := false
      let mut res := ""
      for _ in [0:extra] do
        if done then continue
        let t2 ← IO.monoMsNow
        match runRounds C pre 4 t y with
        | none => done := true; res := s!"conflict in rounds {t}..{t + 3}"
        | some y' =>
          let chg := leafOK C y' leaf
          res := s!"rounds {t}..{t + 3}: no conflict, leafOK {chg}"
          y := y'
          if chg then done := true
        let t3 ← IO.monoMsNow
        IO.println s!"  extra from t={t}: {res} ({t3 - t2} ms)"
        (← IO.getStdout).flush
        t := t + 4
