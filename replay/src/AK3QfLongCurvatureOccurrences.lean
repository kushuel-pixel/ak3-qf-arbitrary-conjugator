import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Dedup

namespace AK3.SSeven.QfLongCurvatureDiagram

set_option autoImplicit false

/-- One occurrence of every element, with no chosen order required by
the ledger. -/
noncomputable def occurrences (D : Type) [Finite D] : List D :=
  letI : Fintype D := Fintype.ofFinite D
  Finset.univ.toList

theorem occurrences_nodup (D : Type) [Finite D] : (occurrences D).Nodup :=
  Finset.nodup_toList _

theorem mem_occurrences {D : Type} [Finite D] (x : D) : x ∈ occurrences D := by
  let : Fintype D := Fintype.ofFinite D
  exact Finset.mem_toList.mpr (Finset.mem_univ x)

end AK3.SSeven.QfLongCurvatureDiagram
