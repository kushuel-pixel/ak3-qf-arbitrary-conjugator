import AK3QfLongCancellationSelectedBands

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [Finite D] [DecidableEq D]

section BandEnds

variable (p : Perm D) (pairs : List (D × D))

local notation "a" => switches pairs
local notation "q" => faces p pairs

/-- The boundary positions retained after simultaneously suppressing
the faces of degree two. -/
def BandStop (x : D) : Prop := ¬ (q (q x) = x ∧ q x ≠ x)

noncomputable instance (x : D) : Decidable (q (q x) = x ∧ q x ≠ x) :=
  Classical.propDecidable _

local notation "all" => BivalentSelection.all q

noncomputable def maximalBandWalk : Perm D := SelectedBands.walk p pairs all

local notation "w" => maximalBandWalk p pairs
local notation "K" => BandStop p pairs

noncomputable def bandEnds : Perm (Subtype K) := SelectedBands.endpoint p pairs all

omit [Finite D] in
theorem stop_face_iff (x : D) : K (q x) ↔ K x :=
  SelectedBands.stop_face_iff p pairs all x

omit [Finite D] in
theorem maximalBandWalk_apply (x : D) :
    w x = if (q (q (a x)) = a x ∧ q (a x) ≠ a x) then q (a x) else a x :=
  SelectedBands.walk_apply p pairs all x

variable (nd : (ends pairs).Nodup)
include nd

/-- The other end of a maximal band traverses the same interval
backwards and returns to the starting position. -/
theorem bandEnds_reverse (x : Subtype K) :
    len w K (bandEnds p pairs x) = len w K x ∧
      bandEnds p pairs (bandEnds p pairs x) = x :=
  SelectedBands.endpoint_reverse p pairs all nd x

/-- An interval cannot have the same endpoint on both sides. Reflection
would fix an interior bivalent position or an original paired position. -/
theorem bandEnds_ne (cover : ∀ x : D, x ∈ ends pairs) (x : Subtype K) :
    bandEnds p pairs x ≠ x :=
  SelectedBands.endpoint_ne p pairs all nd cover x

/-- Before its opposite endpoint a maximal band follows consecutive
turns of its starting boundary. -/
theorem maximalBandWalk_prefix (x : Subtype K) (i : ℕ) (prior : i < len w K x) :
    (w^i) x.val = (p^i) x.val :=
  SelectedBands.walk_prefix p pairs all nd x i prior

/-- The two interior corners at reflected distances in a band are
exactly the two darts of the same suppressed face cycle. -/
theorem band_interior_face (x : Subtype K) (i : ℕ) (pos : 0 < i) (inside : i < len w K x) :
    let y := (p ^ (len w K x-i)) (bandEnds p pairs x).val
    let z := (p ^ i) x.val
    q y = z ∧ q z = y ∧ y ≠ z := by
  obtain ⟨there,back,distinct,_⟩ := SelectedBands.interior_face p pairs all nd x i pos inside
  exact ⟨there,back,distinct⟩

/-- Advancing through the full length of one side reaches the corner
on the far side of the paired endpoint. -/
theorem bandEnds_at_boundary (x : Subtype K) :
    (p ^ len w K x) x.val = q (bandEnds p pairs x).val :=
  SelectedBands.endpoint_at_boundary p pairs all nd x

/-- The compressed rotation follows a maximal band and then advances
around the retained face. Both rotations use the original stop positions. -/
theorem bandEnds_rotation :
    prune p K = prune q K * bandEnds p pairs :=
  SelectedBands.endpoint_rotation p pairs all nd

end BandEnds

#print axioms bandEnds_reverse
#print axioms bandEnds_ne
#print axioms bandEnds_rotation

end AK3.SSeven.QfLongCancellation
