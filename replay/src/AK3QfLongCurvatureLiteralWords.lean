import Mathlib.GroupTheory.FreeGroup.Basic

namespace AK3.SSeven.QfLongCurvatureFreeBoundary

abbrev Word := List (Fin 2 × Bool)
abbrev freeValue (w : Word) : FreeGroup (Fin 2) := FreeGroup.mk w

def based (stem core : Word) : Word := stem ++ core ++ FreeGroup.invRev stem

/-- Insert a cancellable pair so every row has a visible stem. -/
def padStem (w : Word) : Word := (0,true) :: (0,false) :: w

theorem padStem_value (stem : Word) : freeValue (padStem stem) = freeValue stem := by
  have cancel : FreeGroup.Red (padStem stem) stem := FreeGroup.Red.Step.cons_not.to_red
  exact FreeGroup.Red.exact.mpr ⟨stem,cancel,.refl⟩

theorem padded_rows_value (rows : List (Word × Word)) :
    freeValue (rows.flatMap (fun r => based (padStem r.1) r.2)) =
      freeValue (rows.flatMap (fun r => based r.1 r.2)) := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    have head : freeValue (based (padStem r.1) r.2) = freeValue (based r.1 r.2) := by
      change freeValue (padStem r.1) * freeValue r.2 * (freeValue (padStem r.1))⁻¹ =
        freeValue r.1 * freeValue r.2 * (freeValue r.1)⁻¹
      rw [padStem_value]
    simp only [List.flatMap_cons, ← FreeGroup.mul_mk]
    exact congrArg₂ (· * ·) head ih

end AK3.SSeven.QfLongCurvatureFreeBoundary
