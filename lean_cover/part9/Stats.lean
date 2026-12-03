import S31Check
/-! Part 9 harness (not part of any receipt): counts of what the arc removal meets on one leaf's initial state. -/
open S31Engine

def main (args : List String) : IO Unit := do
  let [tablePath, samplePath, lineS] := args | throw (IO.userError "usage: TABLE SAMPLE LINE")
  let text ← IO.FS.readFile tablePath
  let some T ← IO.lazyPure (fun _ => parseTable text) | throw (IO.userError "bad table")
  let lines := ((← IO.FS.readFile samplePath).splitOn "\n").filter (· ≠ "")
  let [_, _, q, _] := (lines.getD lineS.toNat! "").splitOn "\t" | throw (IO.userError "bad line")
  let some qq := parseQuery q | throw (IO.userError "bad query")
  let C := Ctx.ofTable T qq
  let pre := Pre.of C
  let st := State.init T
  let at' := arcTab C pre st
  let mut calls := 0; let mut withF := 0; let mut keep1 := 0; let mut keep2 := 0; let mut ex := 0
  let mut sP := 0; let mut sF := 0; let mut sG := 0; let mut sIn := 0; let mut sOut := 0; let mut sGv := 0
  let mut sR := 0; let mut sH := 0; let mut maxPairs := 0; let mut sA := 0; let mut sFb := 0
  for i in C.owners do
    for k in List.range C.N do
      let Pg := st.poss k i
      if Pg.isEmpty then continue
      for j in C.owners do
        if j = i then continue
        calls := calls + 1
        match at'.getD (k, j) none with
        | none => pure ()
        | some F =>
          withF := withF + 1
          sF := sF + F.length
          if F.any (fun f => Pg.all (evNonnegF f)) then keep1 := keep1 + 1; continue
          let G := F.filter fun f => Pg.any (evNonnegF f)
          if Pg.all (fun v => G.any fun f => evNonnegF f v) then keep2 := keep2 + 1; continue
          ex := ex + 1
          sP := sP + Pg.length; sG := sG + G.length
          let ins := Pg.filter fun w => G.all fun f => !evNonnegF f w
          let outs := Pg.filter fun v => G.any fun f => evNonnegF f v
          sIn := sIn + ins.length; sOut := sOut + outs.length
          maxPairs := max maxPairs (ins.length * outs.length)
          sGv := sGv + (outs.map fun v => (G.filter fun f => evNonnegF f v).length).sum
          let anc := (anchorCands Pg G).filterMap fun wv => mkAnchor G wv.1 wv.2
          sA := sA + anc.length
          sFb := sFb + (ins.map fun w => (outs.filter fun v => !((pairsOf anc).any fun ch => chordOK w v ch.1 ch.2)).length).sum
          let R := exitPts Pg G
          sR := sR + R.length; sH := sH + (hullC R).length
  IO.println s!"tiles {C.owners.length}, N {C.N}; removeTab calls {calls}, with a family {withF} (mean |F| {sF / max withF 1})"
  IO.println s!"kept by a separating η: {keep1}; kept with no vertex inside: {keep2}; exit form: {ex}"
  IO.println s!"exit form means: |P| {sP / max ex 1}, |G| {sG / max ex 1}, |ins| {sIn / max ex 1}, |outs| {sOut / max ex 1}, sum |Gv| {sGv / max ex 1}, |R| {sR / max ex 1}, |hull R| {sH / max ex 1}, max pairs {maxPairs}, anchors {sA / max ex 1}, uncovered pairs in all {sFb}"
