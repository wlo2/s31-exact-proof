import S31Table
open S31Engine
def t32 : String := include_str "initial-32"
def t48 : String := include_str "initial-48"
def t64 : String := include_str "initial-64"
def t96 : String := include_str "initial-96"
theorem rowsOK_all : [t32, t48, t64, t96].map (fun s => (parseTable s).map fun T => (T.B, rowsOK T)) =
    [some (32, true), some (48, true), some (64, true), some (96, true)] := by native_decide
#print axioms rowsOK_all
