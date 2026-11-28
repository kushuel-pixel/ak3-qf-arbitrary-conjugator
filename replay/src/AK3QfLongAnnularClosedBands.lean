import AK3QfLongAnnularLedger
import AK3QfLongAnnularDipole

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularCertificate
open QfLongAnnularRows (rowOfTurn factor_same_row)
open QfLongAnnularDipole (cutTape cutStem rejected_cut_product no_neutral_at_rebased_cut)
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word freeValue)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s) (d : BoundaryData c)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "face" => QfLongCancellation.faces turns es
local notation "sel" => c.digonSelection
local notation "keep" => BivalentSelection.Keep sel
local notation "walk" => SelectedBands.walk turns es sel
local notation "pair" => switches es

/-- Boundary profile at the actual boundary occurrence of the turn. -/
noncomputable def turnProfile (x : c.FactorSite) : Row × ℕ :=
  boundaryProfile s d.first d.second (d.coordinates.symm x).1

theorem turnProfile_row (x : c.FactorSite) : (c.turnProfile d x).1 = (d.turnCorner x).1 := rfl

private theorem coordinates_row (x : c.FactorSite) :
    (d.coordinates.symm x).1.val = rowOfTurn x := by
  let z := d.coordinates.symm x
  have value : d.coordinates z = x := d.coordinates.apply_symm_apply x
  calc
    z.1.val = rowOfTurn (d.coordinates z) := ((d.certifiedRow z.1).turn z.2).property.symm
    _ = rowOfTurn x := congrArg rowOfTurn value

private theorem boundary_card (x : c.FactorSite) :
    Nat.card {y : c.FactorSite // (turns).SameCycle x y} =
      (c.turnProfile d x).2 * rowSize (c.turnProfile d x).1 := by
  let z := d.coordinates.symm x
  let e : {y : c.FactorSite // (turns).SameCycle x y} ≃ {y : c.FactorSite // rowOfTurn y = z.1.val} :=
    (Equiv.refl _).subtypeEquiv (fun y => by
      change (turns).SameCycle x y ↔ rowOfTurn y = z.1.val
      rw [factor_same_row, c.coordinates_row d x])
  rw [Nat.card_congr (e.trans (d.certifiedRow z.1).turn.symm), Nat.card_prod, Nat.card_fin, Nat.card_fin]
  rfl

theorem factor_seam_direction (x : c.FactorSite) :
    factor (d.turnCorner (pair x)).1 (d.turnCorner (pair x)).2 ≠
      factor (d.turnCorner x).1 (d.turnCorner x).2 := by
  have color := FactorSites.mate_color c.factorWalk Chart.coreFactor x
  rw [← FactorSites.pairs_switches] at color
  change Chart.coreFactor (pair x).val ≠ Chart.coreFactor x.val at color
  intro same
  apply color
  rw [← d.turnCorner_factor (pair x), ← d.turnCorner_factor x, same]

/-- Compression tests the alignment at the original matched pair. -/
theorem bandStart_at_seam (x : Subtype keep) :
    c.bandStart d (SelectedBands.endpoint turns es sel x) = d.turnCorner (pair x.val) := by
  let y := SelectedBands.endpoint turns es sel x
  let k := len walk keep y
  have positive : 0 < k := (len_spec walk keep y).1
  have seam : (turns^(k-1)) y.val = pair x.val := by
    apply (turns).injective
    have edge := SelectedBands.endpoint_at_boundary turns es sel c.factorPairs_nodup y
    rw [show SelectedBands.endpoint turns es sel y = x from
      (SelectedBands.endpoint_reverse turns es sel c.factorPairs_nodup x).2] at edge
    change (turns * turns^(k-1)) y.val = face x.val
    rw [← pow_succ', show k-1+1 = k by omega]
    exact edge
  exact congrArg d.turnCorner seam

/-- Opposite signed exponents around the full perimeter of an original
matched pair of marked boundaries. -/
noncomputable def InverseFactorSeam (x : c.FactorSite) : Bool :=
  let a := d.turnCorner (pair x)
  let b := d.turnCorner x
  marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
    (List.range (rowSize a.1)).all (opposite a.1 b.1 a.2 b.2)

def NoInverseFactorSeams : Prop := ∀ x, c.InverseFactorSeam d x = false

theorem inverseMarkedSeam_eq (x : Subtype keep) :
    c.InverseMarkedSeam d x = c.InverseFactorSeam d x.val := by
  have same := (c.bandStart_after_corner d x).symm.trans (c.bandStart_at_seam d x)
  have arow := congrArg Prod.fst same
  have start := congrArg Prod.snd same
  change (marked (d.turnCorner (face x.val)).1 && marked (d.turnCorner x.val).1 &&
    rowSize (d.turnCorner (face x.val)).1 == rowSize (d.turnCorner x.val).1 &&
    (List.range (rowSize (d.turnCorner (face x.val)).1)).all
      (opposite (d.turnCorner (face x.val)).1 (d.turnCorner x.val).1
        (startsAfter (d.turnCorner (face x.val))) (d.turnCorner x.val).2)) = _
  change (d.turnCorner (face x.val)).1 = (d.turnCorner (pair x.val)).1 at arow
  change startsAfter (d.turnCorner (face x.val)) = (d.turnCorner (pair x.val)).2 at start
  rw [arow, start]
  rfl

theorem noInverseMarkedSeams_of_factorSeams (seams : c.NoInverseFactorSeams d) :
    c.NoInverseMarkedSeams d :=
  fun x => (c.inverseMarkedSeam_eq d x).trans (seams x.val)

private theorem closed_miss (x : c.FactorSite) (noStop : ¬ Hits walk keep (orbitRep walk x)) :
    Miss (@bandWalk _ _ turns es (sel).remove (Classical.decPred _) (sel).closed (sel).twice) keep x :=
  (miss_iff walk keep).mpr noStop

/-- A closed band joins two different boundary occurrences and covers the
same number of turns on either side. Copy multiplicities are retained. -/
theorem closed_band_profiles (x : c.FactorSite) (noStop : ¬ Hits walk keep (orbitRep walk x)) :
    rowOfTurn (pair x) ≠ rowOfTurn x ∧
    (c.turnProfile d (pair x)).2 * rowSize (d.turnCorner (pair x)).1 =
      (c.turnProfile d x).2 * rowSize (d.turnCorner x).1 := by
  let : DecidablePred (sel).remove := Classical.decPred _
  have miss := c.closed_miss x noStop
  have different := closed_band_distinct_boundaries turns es c.factorPairs_nodup
    (sel).remove (sel).closed (sel).twice x miss c.factorPairs_cover (sel).ne
  have total := Nat.card_congr (closed_band_boundary_equiv turns es c.factorPairs_nodup
    (sel).remove (sel).closed (sel).twice x miss)
  rw [c.boundary_card d, c.boundary_card d] at total
  simp only [c.turnProfile_row] at total
  exact ⟨fun eq => different ((factor_same_row c x _).mpr eq), total.symm⟩

private theorem phase_advance (x : c.FactorSite) (i : ℕ) :
    let a := d.turnCorner x
    let b := d.turnCorner ((turns^i) x)
    b.1 = a.1 ∧ (b.2+i) % rowSize a.1 = a.2 := by
  rw [d.turnCorner_pow]
  exact ⟨rfl, originalSyllable_pow _ _⟩

set_option maxHeartbeats 800000 in
/-- Every reflected offset in a closed band has opposite exponent,
including offsets crossing one or both profile periods. -/
theorem closed_band_opposite (x : c.FactorSite) (noStop : ¬ Hits walk keep (orbitRep walk x))
    (i : ℕ) :
    let a := d.turnCorner (pair x)
    let b := d.turnCorner x
    opposite a.1 b.1 a.2 b.2 i = true := by
  let : DecidablePred (sel).remove := Classical.decPred _
  have miss := c.closed_miss x noStop
  let a := d.turnCorner (pair x)
  let b := d.turnCorner x
  let y := (turns^(i+1)) x
  let z := face y
  have step (j : ℕ) : pair ((turns^(j+1)) x) = (turns).symm (pair ((turns^j) x)) :=
    closed_band_reverse_step turns es c.factorPairs_nodup (sel).remove (sel).closed (sel).twice x miss j
  have reflected : z = pair ((turns^i) x) := by
    change turns (pair ((turns^(i+1)) x)) = _
    rw [step, Equiv.apply_symm_apply]
  have returns (j : ℕ) : (turns^j) (pair ((turns^j) x)) = pair x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [step, pow_succ, Perm.mul_apply, Equiv.apply_symm_apply, ih]
  have back : (turns^i) z = pair x := reflected ▸ returns i
  have left := c.phase_advance d z i
  change (d.turnCorner ((turns^i) z)).1 = (d.turnCorner z).1 ∧
    ((d.turnCorner ((turns^i) z)).2+i) % rowSize (d.turnCorner z).1 = (d.turnCorner z).2 at left
  rw [back] at left
  have right := c.phase_advance d x (i+1)
  change (d.turnCorner y).1 = b.1 ∧
    ((d.turnCorner y).2+(i+1)) % rowSize b.1 = b.2 at right
  have rightLt := c.turnCorner_lt d y
  rw [right.1] at rightLt
  have wrap := reflected_phase rightLt right.2
  have removed : (sel).remove y := (closed_band_follows_boundary turns es c.factorPairs_nodup
    (sel).remove (sel).closed (sel).twice x miss (i+1)).2.1
  have charge := c.digon_charge d y removed
  change ((exponent (d.turnCorner y).1 (d.turnCorner y).2 : ℕ) : ZMod 5) +
    ((exponent (d.turnCorner z).1 (d.turnCorner z).2 : ℕ) : ZMod 5) = 0 at charge
  change (exponent a.1 (a.2+i) + exponent b.1 (b.2+rowSize b.1-1-i%rowSize b.1) == 5) = true
  apply beq_iff_eq.mpr
  change a.1 = (d.turnCorner z).1 ∧ (a.2+i) % rowSize (d.turnCorner z).1 = (d.turnCorner z).2 at left
  have phaseLeft : (a.2+i) % rowSize a.1 = (d.turnCorner z).2 := left.1.symm ▸ left.2
  rw [right.1, ← left.1, ← wrap, ← phaseLeft, exponent_mod, exponent_mod] at charge
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at charge
  change 5 ∣ exponent b.1 (b.2+rowSize b.1-1-i%rowSize b.1) + exponent a.1 (a.2+i) at charge
  have aBounds := exponent_range a.1 (a.2+i)
  have bBounds := exponent_range b.1 (b.2+rowSize b.1-1-i%rowSize b.1)
  omega

private theorem closed_band_not_periodicPair (x : c.FactorSite)
    (noStop : ¬ Hits walk keep (orbitRep walk x)) :
    periodicPair (d.turnCorner (pair x)).1 (d.turnCorner x).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro periodic
  have bound := periodic_length_le_of_positions (k := 5) periodic (c.factor_seam_direction d x)
    (fun i _ => c.closed_band_opposite d x noStop i)
  omega

private theorem closed_band_not_W {comparison : Bool}
    (profiles : BoundaryData.TableProfiles d comparison) (uniqueW : c.UniqueW d)
    (x : c.FactorSite) (noStop : ¬ Hits walk keep (orbitRep walk x))
    (left : isP (d.turnCorner (pair x)).1 = false) (right : isP (d.turnCorner x).1 = false) :
    (d.turnCorner (pair x)).1 ≠ 16 ∧ (d.turnCorner x).1 ≠ 16 ∧
      rowSize (d.turnCorner (pair x)).1 = rowSize (d.turnCorner x).1 := by
  let a := (d.turnCorner (pair x)).1
  let b := (d.turnCorner x).1
  let i := (d.coordinates.symm (pair x)).1
  let j := (d.coordinates.symm x).1
  obtain ⟨distinct,total⟩ := c.closed_band_profiles d x noStop
  change (boundaryProfile s d.first d.second i).2 * rowSize a =
    (boundaryProfile s d.first d.second j).2 * rowSize b at total
  rw [profiles.profile_single i left, profiles.profile_single j right, one_mul, one_mul] at total
  have sizeW : ∀ f : Row, rowSize f = rowSize 16 → f = 16 := by decide +kernel
  have noTwo (la : a = 16) (lb : b = 16) : False := by
    have eq := uniqueW i j la lb
    apply distinct
    rw [← c.coordinates_row d (pair x), ← c.coordinates_row d x]
    exact congrArg Fin.val eq
  exact ⟨fun la => noTwo la (sizeW b (total.symm.trans (congrArg rowSize la))),
    fun lb => noTwo (sizeW a (total.trans (congrArg rowSize lb))) lb, total⟩

/-- A closed band is either an inverse seam between marked boundaries
or pairs the two opposite signed P profiles. -/
theorem closed_band_classification {comparison : Bool}
    (profiles : BoundaryData.TableProfiles d comparison) (uniqueW : c.UniqueW d)
    (x : c.FactorSite) (noStop : ¬ Hits walk keep (orbitRep walk x)) :
    c.InverseFactorSeam d x = true ∨
      (isP (d.turnCorner (pair x)).1 = true ∧ isP (d.turnCorner x).1 = true ∧
        (d.turnCorner (pair x)).1 ≠ (d.turnCorner x).1) := by
  let a := d.turnCorner (pair x)
  let b := d.turnCorner x
  have period : periodicPair a.1 b.1 = false := c.closed_band_not_periodicPair d x noStop
  cases la : isP a.1 <;> cases lb : isP b.1
  · obtain ⟨aw,bw,size⟩ := c.closed_band_not_W d profiles uniqueW x noStop la lb
    have isMarked : ∀ f : Row, isP f = false → f ≠ 16 → marked f = true := by decide +kernel
    have circuit : ((List.range (rowSize a.1)).all (opposite a.1 b.1 a.2 b.2)) = true :=
      List.all_eq_true.mpr (fun i _ => c.closed_band_opposite d x noStop i)
    left
    change (marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
      (List.range (rowSize a.1)).all (opposite a.1 b.1 a.2 b.2)) = true
    have same : (rowSize a.1 == rowSize b.1) = true := beq_iff_eq.mpr size
    rw [isMarked a.1 la aw, isMarked b.1 lb bw, same, circuit]
    rfl
  · simp [periodicPair, la, lb] at period
  · simp [periodicPair, la, lb] at period
  · right
    exact ⟨rfl,rfl,fun eq => by
      have same : a.1 = b.1 := eq
      simp [periodicPair, lb, same] at period⟩

private theorem marked_face (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (x : c.FactorSite) (label : marked (d.turnCorner x).1 = true) :
    ∃ i : Fin s.faces.length, rowOfTurn x = i.val+2 ∧ (d.turnCorner x).1 = markRow s.faces[i].2 := by
  let j := (d.coordinates.symm x).1
  have atRow : rowOfTurn x = j.val := (c.coordinates_row d x).symm
  change marked (boundaryProfile s d.first d.second j).1 = true at label
  change ∃ i : Fin s.faces.length, rowOfTurn x = i.val+2 ∧
    (boundaryProfile s d.first d.second j).1 = markRow s.faces[i].2
  unfold boundaryProfile at label ⊢
  split
  · rename_i atFirst
    rw [dite_eq_left atFirst, first] at label
    contradiction
  split
  · rename_i notFirst atSecond
    rw [dite_eq_right notFirst, dite_eq_left atSecond, second] at label
    contradiction
  · rename_i notFirst notSecond
    have lt := j.isLt
    refine ⟨⟨j.val-2,by omega⟩, by rw [atRow]; dsimp; omega, rfl⟩

/-- Inverse alignment at the actual matching identifies two distinct
marked occurrences and a neutral product at their cuts. -/
theorem inverse_factor_seam_faces (comparison : Bool)
    (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (x : c.FactorSite) (reject : c.InverseFactorSeam d x = true) :
    let a := d.turnCorner (pair x)
    let b := d.turnCorner x
    ∃ i j : Fin s.faces.length, i ≠ j ∧
      rowOfTurn (pair x) = i.val+2 ∧ rowOfTurn x = j.val+2 ∧
      a.1 = markRow s.faces[i].2 ∧ b.1 = markRow s.faces[j].2 ∧
      s.faces[j].2 = flip s.faces[i].2 ∧
      readTape (cutTape (markRow s.faces[i].2) a.2) *
        readTape (cutTape (markRow s.faces[j].2) b.2) = 1 := by
  let a := d.turnCorner (pair x)
  let b := d.turnCorner x
  have circuit : (marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
      (List.range (rowSize a.1)).all (opposite a.1 b.1 a.2 b.2)) = true := reject
  have parts := circuit
  simp only [Bool.and_eq_true_iff] at parts
  obtain ⟨i,ri,hi⟩ := c.marked_face d first second _ parts.1.1.1
  obtain ⟨j,rj,hj⟩ := c.marked_face d first second _ parts.1.1.2
  have reject : alignment comparison a.1 b.1 a.2 b.2 = false := by
    unfold alignment
    rw [circuit]
    simp
  have direction : factor a.1 a.2 ≠ factor b.1 b.2 := c.factor_seam_direction d x
  change a.1 = _ at hi
  change b.1 = _ at hj
  rw [hi,hj] at direction reject
  have inverse := rejected_cut_product comparison s.faces[i].2 s.faces[j].2
    a.2 b.2 direction reject
  refine ⟨i,j,?_,ri,rj,hi,hj,inverse.1,inverse.2⟩
  intro eq
  subst j
  have different : ∀ k : Fin 14, k ≠ flip k := by decide +kernel
  exact different _ inverse.1

theorem centralizer_unread_zero {h : Qf}
    {s : Presentation (rowWord 14) (rowWord 15) h} (c : Chart s)
    (seams : c.NoInverseFactorSeams (QfLongAnnularCoordinates.BoundaryData.centralizer c))
    (x : c.FactorSite)
    (noStop : ¬ Hits (SelectedBands.walk c.factorRotation c.factorPairs c.digonSelection)
      (BivalentSelection.Keep c.digonSelection)
      (orbitRep (SelectedBands.walk c.factorRotation c.factorPairs c.digonSelection) x)) :
    c.turnWeight (QfLongAnnularCoordinates.BoundaryData.centralizer c) false x = 0 := by
  let d := QfLongAnnularCoordinates.BoundaryData.centralizer c
  rcases c.closed_band_classification d (BoundaryData.centralizer_profiles c)
      (c.centralizer_uniqueW) x noStop with inverse | ⟨_,p,_⟩
  · rw [seams x] at inverse
    contradiction
  · obtain ⟨weights,_,size⟩ := centralizer_zero_tables _ p
    unfold turnWeight slot
    rw [weights, size]
    have lt : (d.turnCorner x).2 % 2 < 2 := Nat.mod_lt _ (by decide)
    have index : (d.turnCorner x).2 % 2 = 0 ∨ (d.turnCorner x).2 % 2 = 1 := by omega
    rcases index with index | index <;> rw [index] <;> rfl

theorem comparison_noClosedBands (a : ℤ) (nz : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s)
    (seams : c.NoInverseFactorSeams (QfLongAnnularCoordinates.BoundaryData.comparison a nz c)) :
    c.NoClosedBands := by
  intro x
  by_contra noStop
  let d := QfLongAnnularCoordinates.BoundaryData.comparison a nz c
  rcases c.closed_band_classification d (BoundaryData.comparison_profiles a nz c)
      (c.comparison_uniqueW a nz) x noStop with inverse | ⟨left,right,ne⟩
  · rw [seams x] at inverse
    contradiction
  · exact ne ((comparison_P_row a nz c _ left).trans (comparison_P_row a nz c _ right).symm)

/-- It suffices to rebase each rejected seam at a common cut while
preserving the projected transversal up to boundary powers. -/
theorem noInverseFactorSeams_of_rebased_cuts (comparison : Bool)
    (rebase : ∀ x : c.FactorSite, c.InverseFactorSeam d x = true →
      let a := d.turnCorner (pair x)
      let b := d.turnCorner x
      ∃ (L : Ambient) (fs : List (Ambient × Fin 14)) (m n : ℤ) (u v : Fin fs.length),
        project (model (freeValue p)) ^ m * project L * project (model (freeValue q)) ^ n = h ∧
        facesValue markedValue fs = perimeter (model (freeValue p)) (model (freeValue q)) L ∧
        fs.length ≤ s.faces.length ∧ u ≠ v ∧
        a.1 = markRow fs[u].2 ∧ b.1 = markRow fs[v].2 ∧
        cutStem fs[u] a.2 = cutStem fs[v] b.2) :
    c.NoInverseFactorSeams d := by
  intro x
  apply Bool.eq_false_iff.mpr
  intro rejected
  let a := d.turnCorner (pair x)
  let b := d.turnCorner x
  obtain ⟨L,fs,m,n,u,v,same,readout,count,distinct,left,right,common⟩ := rebase x rejected
  have circuit : (marked a.1 && marked b.1 && rowSize a.1 == rowSize b.1 &&
      (List.range (rowSize a.1)).all (opposite a.1 b.1 a.2 b.2)) = true := rejected
  have noAlign : alignment comparison a.1 b.1 a.2 b.2 = false := by simp [alignment, circuit]
  have direction : factor a.1 a.2 ≠ factor b.1 b.2 := c.factor_seam_direction d x
  change a.1 = _ at left
  change b.1 = _ at right
  rw [left, right] at noAlign direction
  have neutral := (rejected_cut_product comparison fs[u].2 fs[v].2 a.2 b.2 direction noAlign).2
  exact no_neutral_at_rebased_cut s L fs m n same readout count u v distinct _ _ common neutral


#print axioms closed_band_profiles
#print axioms closed_band_opposite
#print axioms closed_band_classification
#print axioms inverse_factor_seam_faces
#print axioms centralizer_unread_zero
#print axioms comparison_noClosedBands

end AK3.SSeven.QfLongAnnularFactor.Chart
