import AK3QfLongAnnularBands
import AK3QfLongAnnularDiagram
import Mathlib.Data.Nat.ModEq

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularCertificate
open QfLongAnnularDiagram (End)
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} {c : Chart s}

namespace BoundaryData

/-- The two original boundary profiles supply all mode-specific row checks.
Every marked row is present in either table and has one copy. -/
structure TableProfiles (d : BoundaryData c) (comparison : Bool) : Prop where
  firstPresent : present comparison d.first.1 = true
  secondPresent : present comparison d.second.1 = true
  firstSingle : isP d.first.1 = false → d.first.2 = 1
  secondSingle : isP d.second.1 = false → d.second.2 = 1

theorem TableProfiles.profile_present {d : BoundaryData c} {comparison : Bool}
    (checks : TableProfiles d comparison) (i : Fin (s.faces.length + 2)) :
    present comparison (boundaryProfile s d.first d.second i).1 = true := by
  unfold boundaryProfile
  split
  · exact checks.firstPresent
  split
  · exact checks.secondPresent
  · have bound := (s.faces[i.val - 2]'(by omega)).2.isLt
    have lt : (s.faces[i.val - 2]'(by omega)).2.val < 16 := by omega
    simp [present, markRow, lt]

theorem TableProfiles.profile_single {d : BoundaryData c} {comparison : Bool}
    (checks : TableProfiles d comparison) (i : Fin (s.faces.length + 2))
    (ordinary : isP (boundaryProfile s d.first d.second i).1 = false) :
    (boundaryProfile s d.first d.second i).2 = 1 := by
  by_cases first : i.val = 0
  · simpa [boundaryProfile, first] using checks.firstSingle
      (by simpa [boundaryProfile, first] using ordinary)
  by_cases second : i.val = 1
  · simpa [boundaryProfile, first, second] using checks.secondSingle
      (by simpa [boundaryProfile, first, second] using ordinary)
  · simp [boundaryProfile, first, second]

theorem centralizer_profiles {h : Qf}
    {s : Presentation (rowWord 14) (rowWord 15) h} (c : Chart s) :
    TableProfiles (QfLongAnnularCoordinates.BoundaryData.centralizer c) false :=
  ⟨by change present false 14 = true; decide +kernel,
    by change present false 15 = true; decide +kernel, fun _ => rfl, fun _ => rfl⟩

theorem comparison_profiles (a : ℤ) (nonzero : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s) :
    TableProfiles (QfLongAnnularCoordinates.BoundaryData.comparison a nonzero c) true := by
  refine ⟨rfl, rfl, ?_, fun _ => rfl⟩
  change isP (powerRow a) = false → a.natAbs = 1
  unfold powerRow
  split <;> intro impossible <;> contradiction

end BoundaryData

variable (c) (d : BoundaryData c)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "face" => QfLongCancellation.faces turns es
local notation "keep" => BivalentSelection.Keep c.digonSelection
local notation "walk" => SelectedBands.walk turns es c.digonSelection
local notation "mate" => SelectedBands.endpoint turns es c.digonSelection

theorem turnCorner_lt (x : c.FactorSite) :
    (d.turnCorner x).2 < rowSize (d.turnCorner x).1 :=
  originalSyllable_lt _ _

theorem bandStart_row (u : Subtype keep) : (c.bandStart d u).1 = (d.turnCorner u.val).1 := by
  unfold bandStart
  rw [d.turnCorner_pow]
  rfl

/-- Move backwards by a cyclic interval length without bounding that length
by the period. -/
private theorem rewind {n a b k : ℕ} (lt : a < n) (positive : 0 < k)
    (phase : (a + (k-1)) % n = b) :
    a = (b + n + 1 - k % n) % n := by
  let t := k % n
  have tlt : t < n := Nat.mod_lt _ (by omega)
  have modulus : Nat.ModEq n k (n + t) := by
    change k % n = (n + k % n) % n
    rw [Nat.add_mod_left, Nat.mod_mod]
  have after : Nat.ModEq n (a + k) (b + 1) := by
    rw [show a+k = (a+(k-1))+1 by omega]
    exact (show Nat.ModEq n (a+(k-1)) b by
      change (a+(k-1)) % n = b % n
      rw [← phase, Nat.mod_mod]).add_right 1
  have shifted : Nat.ModEq n (a + (n+t)) ((b+n+1-t)+(n+t)) := by
    rw [show (b+n+1-t)+(n+t) = (b+1)+n+n by omega]
    have wrap : Nat.ModEq n ((b+1)+n+n) (b+1) := by
      simp only [Nat.ModEq, Nat.add_mod_right]
    exact (modulus.add_left a).symm.trans (after.trans wrap.symm)
  have result := Nat.ModEq.add_right_cancel' (n+t) shifted
  change a % n = (b+n+1-t) % n at result
  rwa [Nat.mod_eq_of_lt lt] at result

theorem bandStart_rewind (u : Subtype keep) :
    let g := (d.turnCorner u.val).1
    (c.bandStart d u).2 =
      ((d.turnCorner u.val).2 + rowSize g + 1 - len walk keep u % rowSize g) % rowSize g := by
  unfold bandStart
  rw [d.turnCorner_pow]
  exact rewind (originalSyllable_lt _ _) (len_spec walk keep u).1 (originalSyllable_pow _ _)

noncomputable def bandEndWeight (comparison : Bool) (u : Subtype keep) : ℤ :=
  leftEnd comparison (c.bandStart d (mate u)).1 (c.bandStart d (mate u)).2 (len walk keep (mate u)) +
  rightEnd comparison (c.bandStart d u).1 (c.bandStart d u).2 (len walk keep u)

theorem bandEndWeight_formula (comparison : Bool) (u : Subtype keep) :
    let a := d.turnCorner (face u.val)
    let b := d.turnCorner u.val
    c.bandEndWeight d comparison u =
      endWeight comparison a.1 b.1 (startsAfter a) b.2 (len walk keep u) := by
  unfold bandEndWeight endWeight
  rw [c.bandStart_after_corner d u, c.bandStart_rewind d u, c.bandStart_row d u,
    (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).1]

/-- The only local checks left on a compressed seam are the certificate
alignment and the separation of the two sides on the single W row. -/
def BandAdmitted (comparison : Bool) (u : Subtype keep) : Prop :=
  let a := d.turnCorner (face u.val)
  let b := d.turnCorner u.val
  alignment comparison a.1 b.1 (startsAfter a) b.2 = true ∧
    disjoint a.1 b.1 (startsAfter a) b.2 (len walk keep u) = true

theorem finiteEnd {comparison factorU : Bool} (u : Subtype keep)
    (profiles : BoundaryData.TableProfiles d comparison) (admitted : c.BandAdmitted d comparison u)
    (a b : Site comparison)
    (source : corner comparison factorU a = d.turnCorner (face u.val))
    (target : corner comparison factorU b = d.turnCorner u.val) :
    ∃ e : End comparison factorU, e.start = a ∧ e.finish = b ∧
      e.weight = c.bandEndWeight d comparison u := by
  have length := (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).1
  have start := c.bandStart_after_corner d u
  have startRow : (d.turnCorner (face u.val)).1 = (d.turnCorner (mate u).val).1 := by
    exact (congrArg Prod.fst start).symm.trans (c.bandStart_row d (mate u))
  have left (ordinary : isP (d.turnCorner (face u.val)).1 = false) :
      len walk keep u ≤ rowSize (d.turnCorner (face u.val)).1 := by
    rw [startRow] at ordinary ⊢
    rw [← length]
    exact c.band_length_le_one_copy d (mate u) (profiles.profile_single _ ordinary)
  have right (ordinary : isP (d.turnCorner u.val).1 = false) :
      len walk keep u ≤ rowSize (d.turnCorner u.val).1 :=
    c.band_length_le_one_copy d u (profiles.profile_single _ ordinary)
  have direction : factor (d.turnCorner (face u.val)).1 (startsAfter (d.turnCorner (face u.val))) ≠
      factor (d.turnCorner u.val).1 (d.turnCorner u.val).2 := by
    have different := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp admitted.1).1).1
    exact bne_iff_ne.mp different
  have interior (j : ℕ) (short : j < len walk keep u - 1) :
      opposite (d.turnCorner (face u.val)).1 (d.turnCorner u.val).1
        (startsAfter (d.turnCorner (face u.val))) (d.turnCorner u.val).2 j = true := by
    simpa only [start] using c.band_opposite d u j short
  have endAt := @End.of_matched_band comparison factorU a b (len walk keep u) (len_spec walk keep u).1
  rw [source, target] at endAt
  rw [c.bandEndWeight_formula]
  exact endAt admitted.1 direction left right interior admitted.2

/-- The W profile, when present, belongs to one original boundary. -/
def UniqueW : Prop :=
  ∀ i j : Fin (s.faces.length + 2),
    (boundaryProfile s d.first d.second i).1 = 16 →
    (boundaryProfile s d.first d.second j).1 = 16 → i = j

theorem centralizer_uniqueW {h : Qf}
    {s : Presentation (rowWord 14) (rowWord 15) h} (c : Chart s) :
    c.UniqueW (QfLongAnnularCoordinates.BoundaryData.centralizer c) := by
  intro i _ first _
  have active := (BoundaryData.centralizer_profiles c).profile_present i
  rw [first] at active
  contradiction

theorem comparison_uniqueW (a : ℤ) (nonzero : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s) :
    c.UniqueW (QfLongAnnularCoordinates.BoundaryData.comparison a nonzero c) := by
  let d := QfLongAnnularCoordinates.BoundaryData.comparison a nonzero c
  have only (i : Fin (s.faces.length + 2)) (label : (boundaryProfile s d.first d.second i).1 = 16) :
      i.val = 1 := by
    unfold boundaryProfile at label
    split at label
    · change powerRow a = 16 at label
      unfold powerRow at label
      split at label <;> contradiction
    split at label
    · assumption
    · obtain bad := congrArg Fin.val label
      have lt := (s.faces[i.val - 2]'(by omega)).2.isLt
      change (s.faces[i.val - 2]'(by omega)).2.val = 16 at bad
      omega
  exact fun i j hi hj => Fin.ext ((only i hi).trans (only j hj).symm)

private theorem turn_eq_of_W_phase {comparison : Bool} (profiles : BoundaryData.TableProfiles d comparison)
    (unique : c.UniqueW d) (x y : c.FactorSite) (left : (d.turnCorner x).1 = 16)
    (right : (d.turnCorner y).1 = 16) (phase : (d.turnCorner x).2 = (d.turnCorner y).2) : x = y := by
  obtain ⟨⟨i,a,u⟩,rfl⟩ := d.coordinates.surjective x
  obtain ⟨⟨j,b,v⟩,rfl⟩ := d.coordinates.surjective y
  unfold QfLongAnnularCoordinates.BoundaryData.turnCorner at left right phase
  rw [Equiv.symm_apply_apply] at left right
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at phase
  obtain rfl := unique i j left right
  have one := profiles.profile_single i (by rw [left]; decide +kernel)
  have sameCopy : a = b := by
    have smallA := Nat.lt_of_lt_of_le a.isLt (Nat.le_of_eq one)
    have smallB := Nat.lt_of_lt_of_le b.isLt (Nat.le_of_eq one)
    exact Fin.ext (by omega)
  obtain rfl := sameCopy
  have samePhase : u = v := by
    have ltU := u.isLt
    have ltV := v.isLt
    change (rowSize (boundaryProfile s d.first d.second i).1) - 1 - u.val =
      (rowSize (boundaryProfile s d.first d.second i).1) - 1 - v.val at phase
    exact Fin.ext (by omega)
  obtain rfl := samePhase
  rfl

private theorem side_phase (u : Subtype keep) (j : ℕ) (short : j < len walk keep u) :
    let b := d.turnCorner u.val
    let atOffset := d.turnCorner ((walk^j) u.val)
    atOffset.1 = b.1 ∧ (atOffset.2+j) % rowSize b.1 = b.2 := by
  rw [SelectedBands.walk_prefix turns es c.digonSelection c.factorPairs_nodup _ _ short, d.turnCorner_pow]
  exact ⟨rfl, originalSyllable_pow _ _⟩

set_option maxHeartbeats 1000000 in
/-- Disjointness on W follows from the occurrence chart, even if both
sides of the same band are on that boundary. -/
theorem band_disjoint {comparison : Bool} (profiles : BoundaryData.TableProfiles d comparison)
    (unique : c.UniqueW d) (u : Subtype keep) :
    let a := d.turnCorner (face u.val)
    let b := d.turnCorner u.val
    disjoint a.1 b.1 (startsAfter a) b.2 (len walk keep u) = true := by
  let v := mate u
  let k := len walk keep u
  let a := d.turnCorner (face u.val)
  let b := d.turnCorner u.val
  let f := (d.turnCorner v.val).1
  let g := b.1
  let n := rowSize g
  let initial := (c.bandStart d v).2
  change disjoint a.1 g (startsAfter a) b.2 k = true
  unfold disjoint
  split
  · rename_i both
    obtain ⟨aw,bw⟩ := Bool.and_eq_true_iff.mp both
    have gW : g = 16 := beq_iff_eq.mp bw
    have start := c.bandStart_after_corner d u
    have init : initial = startsAfter a := congrArg Prod.snd start
    have aW : a.1 = 16 := beq_iff_eq.mp aw
    have fW : f = 16 := (c.bandStart_row d v).symm.trans ((congrArg Prod.fst start).trans aW)
    have sameSize : rowSize a.1 = n := congrArg rowSize (aW.trans gW.symm)
    have sameRow : f = g := fW.trans gW.symm
    have length := (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).1
    have one := profiles.profile_single (d.coordinates.symm u.val).1
      (show isP g = false by rw [gW]; decide +kernel)
    have bound : k ≤ n := c.band_length_le_one_copy d u one
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    apply bne_iff_ne.mpr
    intro overlap
    have ilt : i < k := List.mem_range.mp hi
    have jlt : j < k := List.mem_range.mp hj
    have rr : k-1-i < len walk keep v := by rw [length]; omega
    let x := (walk^(k-1-i)) v.val
    let y := (walk^j) u.val
    have atX := c.side_phase d v (k-1-i) rr
    have atY := c.side_phase d u j jlt
    have xW : (d.turnCorner x).1 = 16 := atX.1.trans fW
    have yW : (d.turnCorner y).1 = 16 := atY.1.trans gW
    have yt := c.turnCorner_lt d y
    have forwardPhase : (initial+i) % n = (d.turnCorner x).2 := by
      let z := d.coordinates.symm v.val
      have pathEq := SelectedBands.walk_prefix turns es c.digonSelection c.factorPairs_nodup v _ rr
      change (initial+i) % n = (d.turnCorner ((walk^(k-1-i)) v.val)).2
      rw [pathEq, d.turnCorner_pow]
      have step := originalSyllable_pow ((rowTurnNext^[k-1-i]) z.2) i
      rw [← Function.iterate_add_apply, show i+(k-1-i)=k-1 by omega] at step
      have first : initial = originalSyllable f (rowTurnNext^[k-1] z.2).2 := by
        change (c.bandStart d v).2 = _
        unfold bandStart
        rw [d.turnCorner_pow, length]
        rfl
      rw [first, ← show rowSize f = n from congrArg rowSize sameRow]
      exact step
    have backwardPhase : (b.2+n-j) % n = (d.turnCorner y).2 := by
      let phase := (d.turnCorner y).2
      have lt : phase < n := by
        change (d.turnCorner y).2 < n
        rwa [atY.1] at yt
      have eq : (phase+j) % n = b.2 := atY.2
      by_cases short : phase+j < n
      · rw [Nat.mod_eq_of_lt short] at eq
        rw [show b.2+n-j = phase+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
        rw [show b.2+n-j = phase by omega, Nat.mod_eq_of_lt lt]
    rw [sameSize, ← init, forwardPhase, backwardPhase] at overlap
    have same := c.turn_eq_of_W_phase d profiles unique x y xW yW overlap
    have positions : (⟨v,⟨k-1-i,rr⟩⟩ : IntervalPosition walk keep) = ⟨u,⟨j,jlt⟩⟩ :=
      (intervalCover walk keep).injective (Subtype.ext same)
    exact SelectedBands.endpoint_ne turns es c.digonSelection c.factorPairs_nodup
      c.factorPairs_cover u (congrArg Sigma.fst positions)
  · rfl

private theorem factor_startsAfter (a : Corner) :
    factor a.1 (startsAfter a) ≠ factor a.1 a.2 := by
  unfold startsAfter
  rw [factor_project]
  unfold factor
  have parity : (a.2 + 1) % 2 = 0 ↔ a.2 % 2 ≠ 0 := by omega
  by_cases even : a.2 % 2 = 0
  · simp [even, parity]
  · simp [even, parity]

/-- A full inverse circuit on the two marked rows at an actual stop. -/
noncomputable def InverseMarkedSeam (u : Subtype keep) : Bool :=
  let a := d.turnCorner (face u.val)
  let b := d.turnCorner u.val
  marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
    (List.range (rowSize a.1)).all (opposite a.1 b.1 (startsAfter a) b.2)

def NoInverseMarkedSeams : Prop :=
  ∀ u : Subtype keep, c.InverseMarkedSeam d u = false

theorem band_direction (u : Subtype keep) :
    let a := d.turnCorner (face u.val)
    let b := d.turnCorner u.val
    factor a.1 (startsAfter a) ≠ factor b.1 b.2 := by
  let a := d.turnCorner (face u.val)
  let b := d.turnCorner u.val
  change factor a.1 (startsAfter a) ≠ factor b.1 b.2
  have sameFactor : factor a.1 a.2 = factor b.1 b.2 := by
    have eq := c.cutRegion_same_factor (c.faceRegion_step u.val).symm
    by_contra colors
    have different : factorLetter (factor a.1 a.2) ≠ factorLetter (factor b.1 b.2) := by
      generalize factor a.1 a.2 = first at colors ⊢
      generalize factor b.1 b.2 = second at colors ⊢
      cases first <;> cases second <;> simp_all [factorLetter]
    exact different ((d.turnCorner_factor (face u.val)).trans (eq.trans
      (d.turnCorner_factor u.val).symm))
  exact sameFactor ▸ factor_startsAfter a

theorem comparison_P_row (a : ℤ) (nz : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s)
    (i : Fin (s.faces.length+2)) :
    let d := QfLongAnnularCoordinates.BoundaryData.comparison a nz c
    let f := (boundaryProfile s d.first d.second i).1
    isP f = true → f = powerRow a := by
  dsimp only
  unfold boundaryProfile
  split
  · intro _
    rfl
  split
  · intro p
    contradiction
  · intro p
    have lt := (s.faces[i.val - 2]'(by omega)).2.isLt
    have fp := Bool.or_eq_true_iff.mp p
    rcases fp with f | f <;>
      have bad := beq_iff_eq.mp f <;>
      change (s.faces[i.val - 2]'(by omega)).2.val = _ at bad <;> omega

theorem band_admitted {comparison : Bool} (profiles : BoundaryData.TableProfiles d comparison)
    (unique : c.UniqueW d) (inverse : c.NoInverseMarkedSeams d)
    (sameP : comparison = true → ∀ x y : c.FactorSite,
      isP (d.turnCorner x).1 = true → isP (d.turnCorner y).1 = true →
      (d.turnCorner x).1 = (d.turnCorner y).1) (u : Subtype keep) :
    c.BandAdmitted d comparison u := by
  refine ⟨?_, c.band_disjoint d profiles unique u⟩
  let a := d.turnCorner (face u.val)
  let b := d.turnCorner u.val
  change alignment comparison a.1 b.1 (startsAfter a) b.2 = true
  have direction : (factor a.1 (startsAfter a) != factor b.1 b.2) = true :=
    bne_iff_ne.mpr (c.band_direction d u)
  have forbid : (comparison && isP a.1 && isP b.1 && a.1 != b.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [Bool.and_eq_true_iff, bne_iff_ne] at yes
    exact yes.2 (sameP yes.1.1.1 _ _ yes.1.1.2 yes.1.2)
  have reduced : (marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
      (List.range (rowSize a.1)).all (opposite a.1 b.1 (startsAfter a) b.2)) = false := inverse u
  rw [alignment, direction, reduced, forbid]
  rfl

theorem centralizer_band_admitted {h : Qf}
    {s : Presentation (rowWord 14) (rowWord 15) h} (c : Chart s)
    (inverse : c.NoInverseMarkedSeams (QfLongAnnularCoordinates.BoundaryData.centralizer c))
    (u : Subtype (BivalentSelection.Keep c.digonSelection)) :
    c.BandAdmitted (QfLongAnnularCoordinates.BoundaryData.centralizer c) false u :=
  c.band_admitted _ (BoundaryData.centralizer_profiles c) (c.centralizer_uniqueW) inverse
    (by intro eq; contradiction) u

theorem comparison_band_admitted (a : ℤ) (nz : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s)
    (inverse : c.NoInverseMarkedSeams (QfLongAnnularCoordinates.BoundaryData.comparison a nz c))
    (u : Subtype (BivalentSelection.Keep c.digonSelection)) :
    c.BandAdmitted (QfLongAnnularCoordinates.BoundaryData.comparison a nz c) true u := by
  apply c.band_admitted _ (BoundaryData.comparison_profiles a nz c)
    (c.comparison_uniqueW a nz) inverse _ u
  intro _ x y px py
  exact (comparison_P_row a nz c _ px).trans (comparison_P_row a nz c _ py).symm

#print axioms bandStart_rewind
#print axioms finiteEnd
#print axioms band_disjoint
#print axioms comparison_band_admitted

end AK3.SSeven.QfLongAnnularFactor.Chart
