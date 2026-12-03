import S31Check
open S31Engine

def stamp (msg : String) (t : Nat) : IO Nat := do
  let t' ← IO.monoMsNow
  IO.println s!"{msg}: {t' - t} ms"
  (← IO.getStdout).flush
  pure t'

def dotI64 (n : Int64 × Int64) (v : Int64 × Int64) : Int64 := n.1 * v.1 + n.2 * v.2

def main (args : List String) : IO Unit := do
  let [tablePath] := args | throw (IO.userError "usage: TABLE")
  let some T := parseTable (← IO.FS.readFile tablePath) | throw (IO.userError "bad table")
  let P := T.initOf 10 5
  IO.println s!"poly vertices {P.length}"
  let ns := (triples 64).map fun τ => endVec 64 τ.1 τ.2.1 τ.2.2
  let t ← IO.monoMsNow
  let a ← IO.lazyPure fun _ => (List.range 200).foldl (fun s _ => ns.foldl (fun s n => s + mdot P n) s) (0 : Int)
  let t ← stamp s!"100k mdot (Int) {a}" t
  let P64 : List (Int64 × Int64) := P.map fun v => (Int64.ofInt v.1, Int64.ofInt v.2)
  let ns64 : List (Int64 × Int64) := ns.map fun v => (Int64.ofInt v.1, Int64.ofInt v.2)
  let b ← IO.lazyPure fun _ => (List.range 200).foldl (fun s _ => ns64.foldl (fun s n =>
    s + P64.foldl (fun m v => min m (dotI64 n v)) (dotI64 n P64.head!)) s) (0 : Int64)
  let t ← stamp s!"100k mdot (Int64) {b.toInt}" t
  let c ← IO.lazyPure fun _ => (List.range 200).foldl (fun s l => ns.foldl (fun s n => s + lamArc 1000000 64 (l % 64) n) s) (0 : Int)
  let t ← stamp s!"100k lamArc {c}" t
  let d ← IO.lazyPure fun _ => (List.range 200).foldl (fun s _ => (triples 64).foldl (fun s τ => s + wArc 1000000 64 τ.1 τ.2.1 τ.2.2) s) (0 : Int)
  let _ ← stamp s!"100k wArc {d}" t
