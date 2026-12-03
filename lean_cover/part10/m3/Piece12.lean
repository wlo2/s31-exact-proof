import part10.m3.Data
import S31Replay64
open S31Engine S31Replay64
/-! Part 10, M3: leaves [1014, 1091) of 1350. -/
theorem M3.piece12 : rangeTextOK t64 M3.root M3.tree 24 4 2 1014 1091 = true := by native_decide
