import S31Init
open S31Engine S31Classes

def t32 : String := include_str "initial-32"
def t48 : String := include_str "initial-48"
def t64 : String := include_str "initial-64"
def t96 : String := include_str "initial-96"
def c32 : String := include_str "cert-32"
def c48 : String := include_str "cert-48"
def c64 : String := include_str "cert-64"
def c96 : String := include_str "cert-96"
def roots : List String := ((include_str "roots.txt" : String).splitOn "\n").filter (· ≠ "")

/-- Every class's root line (as n31b writes it) passes `rootOK` on the table. -/
def rootsOK (t : String) : Bool :=
  match parseTable t with
  | some T => roots.length == 273 && classList.length == 273 &&
      (classList.zip roots).all fun (e, l) => match parseQuery l with
        | some q => rootOK T e q
        | none => false
  | none => false

theorem cover32 : tableCoverText t32 c32 = true := by native_decide
theorem cover48 : tableCoverText t48 c48 = true := by native_decide
theorem cover64 : tableCoverText t64 c64 = true := by native_decide
theorem cover96 : tableCoverText t96 c96 = true := by native_decide
theorem roots_ok : [rootsOK t32, rootsOK t48, rootsOK t64, rootsOK t96] = [true, true, true, true] := by native_decide

theorem tables_cover : ∀ t ∈ [t32, t48, t64, t96], ∃ T, parseTable t = some T ∧
    ∀ (smax : ℝ) (e : ClassEntry) (root : Query), rootOK T e root = true → TableCovers T smax e root := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact tableCovers_of_text cover32
  · exact tableCovers_of_text cover48
  · exact tableCovers_of_text cover64
  · exact tableCovers_of_text cover96

#print axioms tables_cover
#print axioms roots_ok
