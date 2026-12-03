import S31Fine
open S31Engine
#print axioms closes_of_run
#print axioms closes_of_fine
#print axioms stateClaim_of_run
#print axioms stateClaim_of_fine
#print axioms Move.apply_sound
#print axioms arcBan_sound
/-- The spec's wall offset for fine bin `k` of grid `G`: the floor of the smaller end-frame value. -/
def d0 (D G k : ℕ) : ℤ :=
  min (((D : ℤ) * ((G:ℤ)^2 - (k:ℤ)^2 + 2*G*k)) / (2 * ((G:ℤ)^2 + (k:ℤ)^2)))
      (((D : ℤ) * ((G:ℤ)^2 - ((k+1:ℕ):ℤ)^2 + 2*G*(k+1))) / (2 * ((G:ℤ)^2 + ((k+1:ℕ):ℤ)^2)))
#eval (List.range 128).all fun k => fineWallOK 1000000 128 k (d0 1000000 128 k)
#eval (List.range 128).all fun k => !(fineWallOK 1000000 128 k (d0 1000000 128 k + 1))
#eval d0 1000000 128 0
#eval lamCheck 1000000 64 (lamArc 1000000 64)
#eval lamCheck 1000000 128 (lamArc 1000000 128)
