import part10.m3.Data
import S31Replay64
open S31Engine S31Replay64
theorem test_piece : rangeTextOK t64 M3.root M3.tree 24 4 2 0 1 = true := by native_decide
#print axioms test_piece
