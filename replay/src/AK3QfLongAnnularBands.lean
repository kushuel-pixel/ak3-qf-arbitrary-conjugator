import AK3QfLongAnnularSelectedRegions

namespace AK3.SSeven.QfLongAnnularCoordinates

open Equiv QfLongAnnularInput QfLongAnnularFactor QfLongCancellation
open QfLongAnnularCertificate (Row rowSize factor)
open QfLongCurvatureFreeBoundary (Word)
open QfLongCurvatureSewing (cyclicNext)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h}

theorem originalSyllable_lt (f : Row) (i : Fin (rowSize f)) :
    originalSyllable f i < rowSize f := by
  have := i.isLt
  unfold originalSyllable
  omega

theorem originalSyllable_step (f : Row) (i : Fin (rowSize f)) :
    (originalSyllable f (cyclicNext i) + 1) % rowSize f = originalSyllable f i := by
  have lt := i.isLt
  by_cases next : i.val + 1 < rowSize f
  · have bound : rowSize f-1-(i.val+1)+1 < rowSize f := by omega
    simp only [originalSyllable,cyclicNext,Nat.mod_eq_of_lt next,Nat.mod_eq_of_lt bound]
    omega
  · have endRow : i.val+1 = rowSize f := by omega
    simp only [originalSyllable,cyclicNext,endRow,Nat.mod_self,Nat.sub_zero]
    rw [show rowSize f - 1 + 1 = rowSize f by omega,Nat.mod_self]
    omega

theorem CertifiedRow.turn_pow {c : Chart s} {id : ℕ} {f : Row} {m : ℕ}
    (row : CertifiedRow c id f m) (x : RowTurn f m) (k : ℕ) :
    (c.factorRotation^k) (row.turn x).val = (row.turn (rowTurnNext^[k] x)).val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Perm.mul_apply,ih,row.moves,Function.iterate_succ_apply']

theorem originalSyllable_pow {f : Row} {m : ℕ} (x : RowTurn f m) (k : ℕ) :
    (originalSyllable f (rowTurnNext^[k] x).2 + k) % rowSize f = originalSyllable f x.2 := by
  induction k with
  | zero => exact Nat.mod_eq_of_lt (originalSyllable_lt f x.2)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (originalSyllable f (cyclicNext (rowTurnNext^[k] x).2)+(k+1)) % rowSize f = _
    rw [show k+1 = 1+k by omega,← Nat.add_assoc,
      ← Nat.mod_add_mod (originalSyllable f (cyclicNext (rowTurnNext^[k] x).2)+1)]
    rw [originalSyllable_step,ih]

/-- The reflected offset is computed modulo the period, even if
it traverses the row several times. -/
theorem reflected_phase {n a b j : ℕ} (aLt : a < n) (track : (a+(j+1)) % n = b) :
    (b+n-1-j%n) % n = a := by
  let k := j % n
  have kLt : k < n := Nat.mod_lt _ (Nat.zero_lt_of_lt aLt)
  have shortTrack : (a+(k+1)) % n = b := by
    calc
      _ = (k+(a+1)) % n := by rw [Nat.add_left_comm a k 1]
      _ = (j+(a+1)) % n := Nat.mod_add_mod _ _ _
      _ = b := by rw [Nat.add_left_comm j a 1]; exact track
  change (b+n-1-k) % n = a
  by_cases under : a+k+1 < n
  · rw [← Nat.add_assoc, Nat.mod_eq_of_lt under] at shortTrack
    rw [show b+n-1-k = a+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt aLt]
  · have eq : (a+(k+1)) % n = a+k+1-n := by
      rw [← Nat.add_assoc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [eq] at shortTrack
    rw [show b+n-1-k = a by omega, Nat.mod_eq_of_lt aLt]

namespace BoundaryData

variable {c : Chart s} (d : BoundaryData c)

theorem turnCorner_pow (x : c.FactorSite) (k : ℕ) :
    let z := d.coordinates.symm x
    let f := (boundaryProfile s d.first d.second z.1).1
    d.turnCorner ((c.factorRotation^k) x) = (f,originalSyllable f (rowTurnNext^[k] z.2).2) := by
  let z := d.coordinates.symm x
  have origin : d.coordinates z = x := d.coordinates.apply_symm_apply x
  have start : ((d.certifiedRow z.1).turn z.2).val = x := origin
  let f := (boundaryProfile s d.first d.second z.1).1
  change d.turnCorner ((c.factorRotation^k) x) = (f,originalSyllable f (rowTurnNext^[k] z.2).2)
  rw [← start,(d.certifiedRow z.1).turn_pow]
  change d.turnCorner (d.coordinates ⟨z.1,(rowTurnNext^[k]) z.2⟩) = _
  unfold turnCorner
  rw [Equiv.symm_apply_apply]

theorem turnCorner_factor (x : c.FactorSite) :
    factorLetter (factor (d.turnCorner x).1 (d.turnCorner x).2) = Chart.coreFactor x.val := by
  obtain ⟨⟨i,u⟩,rfl⟩ := d.coordinates.surjective x
  unfold turnCorner
  rw [Equiv.symm_apply_apply]
  exact ((d.certifiedRow i).reads u).symm

end BoundaryData
end AK3.SSeven.QfLongAnnularCoordinates

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongAnnularCertificate (rowSize exponent exponent_mod exponent_range opposite slot sideWeights startsAfter)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s) (d : BoundaryData c)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "keep" => BivalentSelection.Keep c.digonSelection
local notation "walk" => SelectedBands.walk turns es c.digonSelection
local notation "mate" => SelectedBands.endpoint turns es c.digonSelection

/-- Forward row coordinates of the first syllable on the side of a band
traversed in reverse from the given stop. -/
noncomputable def bandStart (u : Subtype keep) :=
  d.turnCorner ((turns^(len walk keep u-1)) u.val)

/-- In boundary order the side on the other end of a band begins
immediately after the forward face successor of the current corner. -/
theorem bandStart_after_corner (u : Subtype keep) :
    let next := d.turnCorner ((QfLongCancellation.faces turns es) u.val)
    c.bandStart d (mate u) = (next.1, startsAfter next) := by
  let v := mate u
  let k := len walk keep v
  have positive : 0 < k := (len_spec walk keep v).1
  have twice := (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).2
  have far := SelectedBands.endpoint_at_boundary turns es c.digonSelection c.factorPairs_nodup v
  change (turns^k) v.val = (QfLongCancellation.faces turns es) (mate (mate u)).val at far
  rw [twice] at far
  change c.bandStart d v = _
  rw [← far,bandStart,d.turnCorner_pow,d.turnCorner_pow]
  let z := d.coordinates.symm v.val
  let f := (boundaryProfile s d.first d.second z.1).1
  change (f,originalSyllable f (rowTurnNext^[k-1] z.2).2) =
    (f,(originalSyllable f (rowTurnNext^[k] z.2).2+1) % rowSize f)
  have step := originalSyllable_pow ((rowTurnNext^[k-1]) z.2) 1
  rw [← Function.iterate_add_apply,show 1+(k-1)=k by omega] at step
  exact Prod.ext rfl step.symm

/-- The listed weights of a band side are the weights at its actual
turns, read back in the original boundary direction. -/
theorem band_side_slots (comparison : Bool) (u : Subtype keep) :
    sideWeights comparison (c.bandStart d u).1 (c.bandStart d u).2 (len walk keep u) =
      ((List.range (len walk keep u)).map fun j =>
        slot comparison (d.turnCorner ((walk^j) u.val)).1 (d.turnCorner ((walk^j) u.val)).2).reverse := by
  let z := d.coordinates.symm u.val
  let f := (boundaryProfile s d.first d.second z.1).1
  let k := len walk keep u
  have reverseRange : (List.range k).reverse = (List.range k).map (fun j => k-1-j) := by
    conv_lhs => rw [List.range_eq_range',List.reverse_range',Nat.zero_add]
  unfold sideWeights bandStart
  rw [d.turnCorner_pow,← List.map_reverse,reverseRange,List.map_map]
  apply List.map_congr_left
  intro j member
  have lt : j < k := List.mem_range.mp member
  have alongBand := SelectedBands.walk_prefix turns es c.digonSelection c.factorPairs_nodup
    u (k-1-j) (by omega)
  change slot comparison f (originalSyllable f (rowTurnNext^[k-1] z.2).2+j) =
    slot comparison (d.turnCorner ((walk^(k-1-j)) u.val)).1
      (d.turnCorner ((walk^(k-1-j)) u.val)).2
  rw [alongBand,d.turnCorner_pow]
  have phase := originalSyllable_pow ((rowTurnNext^[k-1-j]) z.2) j
  rw [← Function.iterate_add_apply,show j+(k-1-j)=k-1 by omega] at phase
  change slot comparison f (originalSyllable f (rowTurnNext^[k-1] z.2).2+j) =
    slot comparison f (originalSyllable f (rowTurnNext^[k-1-j] z.2).2)
  change (originalSyllable f (rowTurnNext^[k-1] z.2).2+j) % rowSize f =
    originalSyllable f (rowTurnNext^[k-1-j] z.2).2 at phase
  rw [← phase]
  simp only [slot,Nat.mod_mod]

set_option maxHeartbeats 800000 in
/-- The two sides of a band pair opposite exponents at reflected
interior corners. The phase on either side may wrap around its row. -/
theorem band_opposite (u : Subtype keep) (offset : ℕ) (inside : offset < len walk keep u - 1) :
    opposite (c.bandStart d (mate u)).1 (d.turnCorner u.val).1
      (c.bandStart d (mate u)).2 (d.turnCorner u.val).2 offset = true := by
  let k := len walk keep u
  let x := d.coordinates.symm (mate u).val
  let y := d.coordinates.symm u.val
  let f := (boundaryProfile s d.first d.second x.1).1
  let g := (boundaryProfile s d.first d.second y.1).1
  let i := offset+1
  change offset < k-1 at inside
  have align := SelectedBands.interior_face turns es c.digonSelection c.factorPairs_nodup
    u i (by omega) (by omega)
  rcases align with ⟨across,_,_,gone⟩
  have zero := c.digon_charge d _ gone
  rw [across,d.turnCorner_pow,d.turnCorner_pow] at zero
  have length := (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).1
  unfold bandStart
  rw [length,d.turnCorner_pow]
  let l := originalSyllable f (rowTurnNext^[k-1] x.2).2
  let v := originalSyllable g y.2.2
  let right := originalSyllable g (rowTurnNext^[i] y.2).2
  let j := offset % rowSize g
  change (exponent f (l+offset) + exponent g (v+rowSize g-1-j) == 5) = true
  apply beq_iff_eq.mpr
  have compose : (rowTurnNext^[offset]) ((rowTurnNext^[k-i]) x.2) = (rowTurnNext^[k-1]) x.2 := by
    rw [← Function.iterate_add_apply,show offset+(k-i)=k-1 by omega]
  have advance := originalSyllable_pow ((rowTurnNext^[k-i]) x.2) offset
  rw [compose] at advance
  change (l+offset) % rowSize f = originalSyllable f (rowTurnNext^[k-i] x.2).2 at advance
  have track := originalSyllable_pow y.2 i
  change (right+(offset+1)) % rowSize g = v at track
  have wrap : (v+rowSize g-1-j) % rowSize g = right :=
    reflected_phase (originalSyllable_lt _ _) track
  have sumZero : (exponent f (l+offset) : ZMod 5) + (exponent g (v+rowSize g-1-j) : ZMod 5) = 0 := by
    rw [← exponent_mod f (l+offset),advance,← exponent_mod g (v+rowSize g-1-j),wrap]
    exact zero
  have left := exponent_range f (l+offset)
  have rightBound := exponent_range g (v+rowSize g-1-j)
  rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff] at sumZero
  omega

/-- A band side on a single-copy row cannot pass its starting turn. -/
theorem band_length_le_one_copy (u : Subtype keep)
    (single : (boundaryProfile s d.first d.second (d.coordinates.symm u.val).1).2 = 1) :
    len walk keep u ≤ rowSize (d.turnCorner u.val).1 := by
  let z := d.coordinates.symm u.val
  let f := (boundaryProfile s d.first d.second z.1).1
  change len walk keep u ≤ rowSize f
  by_contra! tooLong
  have period : (rowTurnNext^[rowSize f]) z.2 = z.2 := by
    apply Prod.ext
    · apply Fin.ext
      have a := ((rowTurnNext^[rowSize f]) z.2).1.isLt
      have b := z.2.1.isLt
      change (boundaryProfile s d.first d.second z.1).2 = 1 at single
      have aSmall := Nat.lt_of_lt_of_le a (Nat.le_of_eq single)
      have bSmall := Nat.lt_of_lt_of_le b (Nat.le_of_eq single)
      omega
    · apply Fin.ext
      have phase := originalSyllable_pow z.2 (rowSize f)
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (originalSyllable_lt f _)] at phase
      have a : ((rowTurnNext^[rowSize f]) z.2).2.val < rowSize f :=
        ((rowTurnNext^[rowSize f]) z.2).2.isLt
      have b : z.2.2.val < rowSize f := z.2.2.isLt
      change rowSize f - 1 - ((rowTurnNext^[rowSize f]) z.2).2.val =
        rowSize f - 1 - z.2.2.val at phase
      omega
  have closed : (walk^rowSize f) u.val = u.val := by
    rw [SelectedBands.walk_prefix turns es c.digonSelection c.factorPairs_nodup _ _ tooLong]
    have start : ((d.certifiedRow z.1).turn z.2).val = u.val :=
      d.coordinates.apply_symm_apply _
    rw [← start,(d.certifiedRow z.1).turn_pow,period]
  exact (len_spec walk keep u).2.2 _ (Nat.zero_lt_of_lt z.2.2.isLt) tooLong
    (closed.symm ▸ u.property)

#print axioms band_opposite
#print axioms band_length_le_one_copy
#print axioms bandStart_after_corner
#print axioms band_side_slots

end AK3.SSeven.QfLongAnnularFactor.Chart
