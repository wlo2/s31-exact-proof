import P6Chunk0
import P6Chunk1
import P6Chunk2
import P6Chunk3
import P6Chunk4
import P6Chunk5
import P6Chunk6
import P6Chunk7
import P6Chunk8
import P6Chunk9
import P6Chunk10
import P6Chunk11
import P6Chunk12
import P6Chunk13
import P6Chunk14
import P6Chunk15
import P6Chunk16
import P6Chunk17
import P6Chunk18
import P6Chunk19
import P6Chunk20
import P6Chunk21
import P6Chunk22
import P6Chunk23
import P6Chunk24
import P6Chunk25
import P6Chunk26
import P6Chunk27
import P6Chunk28
import P6Chunk29
import P6Chunk30
import P6Chunk31
import P6Chunk32
import P6Chunk33
import P6Chunk34
import P6Chunk35
import P6Chunk36
import P6Chunk37
import P6Chunk38
import P6Chunk39
import P6Chunk40
import P6Chunk41
import P6Chunk42
import P6Chunk43
import P6Chunk44
import P6Chunk45
import P6Chunk46
import P6Chunk47
import P6Chunk48
import P6Chunk49
import P6Chunk50
import P6Chunk51
import P6Chunk52
import P6Chunk53
import P6Chunk54
import P6Chunk55
import P6Chunk56
import P6Chunk57
import P6Chunk58
import P6Chunk59
import P6Chunk60
import P6Chunk61
import P6Chunk62
import P6Chunk63
import P6Chunk64
import P6Chunk65
import P6Chunk66
import P6Chunk67
import P6Chunk68
import P6Chunk69
import P6Chunk70
import P6Chunk71
import P6Chunk72
import P6Chunk73
import P6Chunk74
import P6Chunk75
import P6Chunk76
import P6Chunk77
open S31Engine S31Classes SquarePackingArchive

/-! Part 6, the assembly (written by part6/all.py): 272 of 273 classes, from runs/replay/parts. -/

namespace P6

def data : List ClassData := P6Chunk0.data ++ P6Chunk1.data ++ P6Chunk2.data ++ P6Chunk3.data ++ P6Chunk4.data ++ P6Chunk5.data ++ P6Chunk6.data ++ P6Chunk7.data ++ P6Chunk8.data ++ P6Chunk9.data ++ P6Chunk10.data ++ P6Chunk11.data ++ P6Chunk12.data ++ P6Chunk13.data ++ P6Chunk14.data ++ P6Chunk15.data ++ P6Chunk16.data ++ P6Chunk17.data ++ P6Chunk18.data ++ P6Chunk19.data ++ P6Chunk20.data ++ P6Chunk21.data ++ P6Chunk22.data ++ P6Chunk23.data ++ P6Chunk24.data ++ P6Chunk25.data ++ P6Chunk26.data ++ P6Chunk27.data ++ P6Chunk28.data ++ P6Chunk29.data ++ P6Chunk30.data ++ P6Chunk31.data ++ P6Chunk32.data ++ P6Chunk33.data ++ P6Chunk34.data ++ P6Chunk35.data ++ P6Chunk36.data ++ P6Chunk37.data ++ P6Chunk38.data ++ P6Chunk39.data ++ P6Chunk40.data ++ P6Chunk41.data ++ P6Chunk42.data ++ P6Chunk43.data ++ P6Chunk44.data ++ P6Chunk45.data ++ P6Chunk46.data ++ P6Chunk47.data ++ P6Chunk48.data ++ P6Chunk49.data ++ P6Chunk50.data ++ P6Chunk51.data ++ P6Chunk52.data ++ P6Chunk53.data ++ P6Chunk54.data ++ P6Chunk55.data ++ P6Chunk56.data ++ P6Chunk57.data ++ P6Chunk58.data ++ P6Chunk59.data ++ P6Chunk60.data ++ P6Chunk61.data ++ P6Chunk62.data ++ P6Chunk63.data ++ P6Chunk64.data ++ P6Chunk65.data ++ P6Chunk66.data ++ P6Chunk67.data ++ P6Chunk68.data ++ P6Chunk69.data ++ P6Chunk70.data ++ P6Chunk71.data ++ P6Chunk72.data ++ P6Chunk73.data ++ P6Chunk74.data ++ P6Chunk75.data ++ P6Chunk76.data ++ P6Chunk77.data

set_option linter.unusedSimpArgs false in
theorem all_ok : data.all (fun c => replayOK S31Replay64.t64 c.entry c.mask c.root c.tree c.rows) = true := by
  simp only [data, List.all_append, P6Chunk0.ok, P6Chunk1.ok, P6Chunk2.ok, P6Chunk3.ok, P6Chunk4.ok, P6Chunk5.ok, P6Chunk6.ok, P6Chunk7.ok, P6Chunk8.ok, P6Chunk9.ok, P6Chunk10.ok, P6Chunk11.ok, P6Chunk12.ok, P6Chunk13.ok, P6Chunk14.ok, P6Chunk15.ok, P6Chunk16.ok, P6Chunk17.ok, P6Chunk18.ok, P6Chunk19.ok, P6Chunk20.ok, P6Chunk21.ok, P6Chunk22.ok, P6Chunk23.ok, P6Chunk24.ok, P6Chunk25.ok, P6Chunk26.ok, P6Chunk27.ok, P6Chunk28.ok, P6Chunk29.ok, P6Chunk30.ok, P6Chunk31.ok, P6Chunk32.ok, P6Chunk33.ok, P6Chunk34.ok, P6Chunk35.ok, P6Chunk36.ok, P6Chunk37.ok, P6Chunk38.ok, P6Chunk39.ok, P6Chunk40.ok, P6Chunk41.ok, P6Chunk42.ok, P6Chunk43.ok, P6Chunk44.ok, P6Chunk45.ok, P6Chunk46.ok, P6Chunk47.ok, P6Chunk48.ok, P6Chunk49.ok, P6Chunk50.ok, P6Chunk51.ok, P6Chunk52.ok, P6Chunk53.ok, P6Chunk54.ok, P6Chunk55.ok, P6Chunk56.ok, P6Chunk57.ok, P6Chunk58.ok, P6Chunk59.ok, P6Chunk60.ok, P6Chunk61.ok, P6Chunk62.ok, P6Chunk63.ok, P6Chunk64.ok, P6Chunk65.ok, P6Chunk66.ok, P6Chunk67.ok, P6Chunk68.ok, P6Chunk69.ok, P6Chunk70.ok, P6Chunk71.ok, P6Chunk72.ok, P6Chunk73.ok, P6Chunk74.ok, P6Chunk75.ok, P6Chunk76.ok, P6Chunk77.ok, Bool.and_self]

/-- **s(31) = 6** from the replay's rows for these classes, and `ClassFree` for the others. -/
theorem s31_eq_six_of_rows (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows)
    (rest : ∀ i < 273, i ∉ data.map (·.index) → ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :
    IsMinimumSide 31 6 :=
  S31Replay64.s31_eq_six_of_rows data all_ok claims rest

def skipped : List Nat := [228]

theorem missing : (List.range 273).all (fun i => decide (i ∈ data.map (·.index) ∨ i ∈ skipped)) = true := by
  native_decide

/-- **s(31) = 6** from the replay's rows and `ClassFree` for the skipped classes (pigeonhole guard leaves). -/
theorem s31_eq_six_except (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows)
    (rest : ∀ i ∈ skipped, ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :
    IsMinimumSide 31 6 :=
  s31_eq_six_of_rows claims (fun i hi hn => by
    have h := List.all_eq_true.mp missing i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at h
    exact rest i (h.resolve_left hn))

end P6

#print axioms P6.s31_eq_six_of_rows
#print axioms P6.s31_eq_six_except
