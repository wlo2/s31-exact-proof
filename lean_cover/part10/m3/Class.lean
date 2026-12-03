import part10.m3.Piece0
import part10.m3.Piece1
import part10.m3.Piece2
import part10.m3.Piece3
import part10.m3.Piece4
import part10.m3.Piece5
import part10.m3.Piece6
import part10.m3.Piece7
import part10.m3.Piece8
import part10.m3.Piece9
import part10.m3.Piece10
import part10.m3.Piece11
import part10.m3.Piece12
import part10.m3.Piece13
import part10.m3.Piece14
import part10.m3.Piece15

open S31Engine S31Replay64 S31Classes
namespace M3
/-- The leaf ranges of the class, one proved in each Piece file. -/
def ranges : List (ℕ × ℕ) := [(0, 98), (98, 197), (197, 294), (294, 386), (386, 457), (457, 536), (536, 616), (616, 705), (705, 782), (782, 860), (860, 940), (940, 1014), (1014, 1091), (1091, 1166), (1166, 1266), (1266, 1350)]
theorem lam64 : tableLamOK t64 = true := by native_decide
theorem class_ok : classOK t64 (classList.getD 93 (0, 0, none)) root tree = true := by native_decide
theorem cover_ok : rangesCover tree ranges = true := by native_decide
theorem pieces : ∀ r ∈ ranges, rangeTextOK t64 root tree 24 4 2 r.1 r.2 = true := by
  intro r hr
  simp only [ranges, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact piece0
  · exact piece1
  · exact piece2
  · exact piece3
  · exact piece4
  · exact piece5
  · exact piece6
  · exact piece7
  · exact piece8
  · exact piece9
  · exact piece10
  · exact piece11
  · exact piece12
  · exact piece13
  · exact piece14
  · exact piece15
/-- **M3**: the class 1fff7dfff (index 93 of `classList`) is free, checked by Lean end to end. -/
theorem class93_free (smax : ℝ) : ClassFree smax (classList.getD 93 (0, 0, none)) :=
  classFree_of_rangesText cover64 rows64 lam64 class_ok cover_ok pieces smax
end M3
#print axioms M3.class93_free
