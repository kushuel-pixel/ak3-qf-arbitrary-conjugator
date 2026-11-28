import AK3QfLongAnnularCharges
import AK3QfLongCancellationFactorEuler

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongAnnularCertificate (exponent)
open QfLongCurvatureFreeBoundary (Word)
open scoped BigOperators
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "D" => Chart.CoreSite (s := s)
local notation "rot" => Chart.coreRotation (s := s)
local notation "K" => FactorSites.Changes c.factorWalk Chart.coreFactor
local notation "mate" => switches c.factorPairs
local notation "face" => QfLongCancellation.faces c.factorRotation c.factorPairs

/-- The factor cuts on the original letter slots. A cut at a turn sits
immediately after that letter in the reverse vertex order. -/
noncomputable def rawFactorPairs : List (D × D) :=
  onPairs Subtype.val c.factorPairs

noncomputable def cutSuccessor : Perm D :=
  QfLongCancellation.faces rot c.rawFactorPairs

theorem cut_mate (x : c.FactorSite) :
    switches c.rawFactorPairs x.val = (mate x).val :=
  switches_under Subtype.val Subtype.val_injective c.factorPairs x

theorem cut_fixed (x : D) (off : ¬ K x) :
    switches c.rawFactorPairs x = x := by
  apply switches_fixed
  rw [rawFactorPairs,ends_onPairs]
  rintro h
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact off y.property

/-- Forgetting the ordinary slots after inserting the cuts recovers
exactly the factor-face permutation, including its orientation. -/
theorem prune_cut :
    prune c.cutSuccessor K = face :=
  prune_face rot (switches c.rawFactorPairs) K mate
    (fun x => (c.cut_mate x).symm) c.cut_fixed

theorem cut_color (x : D) :
    Chart.coreFactor (c.cutSuccessor x) = Chart.coreFactor x := by
  classical
  by_cases keep : K x
  · let u : c.FactorSite := ⟨x,keep⟩
    have switch (a d e : Fin 2) (left : d ≠ a) (right : e ≠ d) : e = a := by
      fin_cases a <;> fin_cases d <;> fin_cases e <;> simp_all
    change Chart.coreFactor (rot (switches c.rawFactorPairs u.val)) = _
    rw [c.cut_mate u]
    have mateColor := FactorSites.mate_color c.factorWalk Chart.coreFactor u
    rw [← FactorSites.pairs_switches c.factorWalk Chart.coreFactor] at mateColor
    exact switch _ _ _ mateColor ((c.factorSite_iff (mate u).val).mp (mate u).property)
  · change Chart.coreFactor (rot (switches c.rawFactorPairs x)) = _
    rw [c.cut_fixed x keep]
    exact not_not.mp (fun ne => keep ((c.factorSite_iff x).mpr ne))

/-- A region is obtained by joining the boundary cycles of the cut
diagram across the actual letter bands. This leaves the original turn
occurrences intact and allows a region to have several boundary loops. -/
abbrev CutRegion := Components c.cutSuccessor c.corePairs

noncomputable def cutRegionAt (x : D) : c.CutRegion :=
  cls c.cutSuccessor c.corePairs x

theorem cutRegion_same_factor {x y : D}
    (same : c.cutRegionAt x = c.cutRegionAt y) : Chart.coreFactor x = Chart.coreFactor y := by
  apply closure_respects _ (Quotient.exact same)
  intro a b step
  change QfLongCancellation.link c.cutSuccessor c.corePairs a b at step
  rcases step with eq | pair
  · rw [eq]
    exact (c.cut_color a).symm
  · exact (congrArg Prod.fst (c.corePairs_labels pair)).symm

theorem cutRegion_compatible (region : c.CutRegion) :
    RunRegion c (fun x => c.cutRegionAt x = region) := by
  constructor
  · intro pair existsPair
    have eq := cls_band c.cutSuccessor c.corePairs existsPair
    change c.cutRegionAt pair.1 = c.cutRegionAt pair.2 at eq
    rw [eq]
  · intro x sameFactor
    have off : ¬ K x := fun hit => (c.factorSite_iff x).mp hit sameFactor
    have next : c.cutSuccessor x = rot x := by
      change rot (switches c.rawFactorPairs x) = _
      rw [c.cut_fixed x off]
    have same := cls_rot c.cutSuccessor c.corePairs x
    change c.cutRegionAt x = c.cutRegionAt (c.cutSuccessor x) at same
    rw [next] at same
    rw [same]

/-- Every face cycle belongs to a single region. Two different face
cycles can map to the same region when joined by the letter bands. -/
theorem faceRegion_step (x : c.FactorSite) :
    c.cutRegionAt x.val = c.cutRegionAt (face x).val := by
  apply same_from_step (cls_rot c.cutSuccessor c.corePairs)
  apply (project_same c.cutSuccessor K _ _).mp
  rw [c.prune_cut]
  exact ⟨1,by simp⟩

noncomputable def regionOfFace : Orbits face → c.CutRegion :=
  Quotient.lift (fun x => c.cutRegionAt x.val)
    (fun _ _ h => same_from_step c.faceRegion_step h)

noncomputable def cornerCharge (g : Fin 2) (x : c.FactorSite) : ZMod 5 :=
  runCharge c g (c.factorRotation.symm x)

theorem cornerCharge_eq_exponent (d : BoundaryData c) (x : c.FactorSite) :
    c.cornerCharge (Chart.coreFactor x.val) x =
      (exponent (d.turnCorner x).1 (d.turnCorner x).2 : ZMod 5) := by
  obtain ⟨⟨i,u⟩, prior⟩ := (d.coordinates).surjective (c.factorRotation.symm x)
  let row := d.certifiedRow i
  change (row.turn u).val = c.factorRotation.symm x at prior
  have nx : (row.turn (rowTurnNext u)).val = x :=
    (row.moves u).symm.trans ((congrArg c.factorRotation prior).trans (c.factorRotation.apply_symm_apply x))
  rw [cornerCharge,← prior,row.run_charge]
  have read := row.reads (rowTurnNext u)
  rw [nx] at read
  rw [ite_eq_left read.symm]
  have coord : d.coordinates ⟨i,rowTurnNext u⟩ = x := (d.coordinates_apply _ _).trans nx
  unfold BoundaryData.turnCorner
  rw [← coord,Equiv.symm_apply_apply]

/-- The coefficient conservation law on the actual regions of the cut
diagram. Every turn is counted at the end of its own syllable. -/
theorem cutRegion_charge (d : BoundaryData c) (region : c.CutRegion) (g : Fin 2)
    [Fintype c.FactorSite] :
    (∑ x : c.FactorSite, @ite (ZMod 5) (c.cutRegionAt x.val = region)
      (Classical.propDecidable _) (c.cornerCharge g x) 0) = 0 := by
  let weight (x : c.FactorSite) := @ite (ZMod 5) (c.cutRegionAt x.val = region)
    (Classical.propDecidable _) (c.cornerCharge g x) 0
  change (∑ x, weight x) = 0
  rw [← Equiv.sum_comp c.factorRotation weight]
  simpa only [weight,cornerCharge,Equiv.symm_apply_apply] using
    c.selected_run_charges d.pBoth d.qAllowed _ (c.cutRegion_compatible region) g

/-- The region equation in the actual syllable indices, without
letter-level charges in the statement. -/
theorem cutRegion_exponents (d : BoundaryData c) (x : D) [Fintype c.FactorSite] :
    (∑ y : c.FactorSite, @ite (ZMod 5) (c.cutRegionAt y.val = c.cutRegionAt x)
      (Classical.propDecidable _) (exponent (d.turnCorner y).1 (d.turnCorner y).2 : ZMod 5) 0) = 0 := by
  refine Eq.trans ?_ (c.cutRegion_charge d (c.cutRegionAt x) (Chart.coreFactor x))
  apply Finset.sum_congr rfl
  intro y _
  by_cases same : c.cutRegionAt y.val = c.cutRegionAt x
  · simp only [ite_eq_left same,← c.cutRegion_same_factor same]
    exact (c.cornerCharge_eq_exponent d y).symm
  · simp only [ite_eq_right same]

/-- A bivalent face has inverse charges whenever its region has just
this one boundary cycle. This is the disc case of region conservation. -/
theorem bivalent_charge (d : BoundaryData c) (x : c.FactorSite)
    (two : face (face x) = x) (distinct : face x ≠ x)
    (disc : ∀ y, c.cutRegionAt y.val = c.cutRegionAt x.val → (face).SameCycle x y)
    (g : Fin 2) :
    c.cornerCharge g x + c.cornerCharge g (face x) = 0 := by
  classical
  let : Fintype c.FactorSite := Fintype.ofFinite _
  let weight (y : c.FactorSite) := @ite (ZMod 5) (c.cutRegionAt y.val = c.cutRegionAt x.val)
    (Classical.propDecidable _) (c.cornerCharge g y) 0
  have zero : (∑ y, weight y) = 0 := c.cutRegion_charge d _ g
  have positions (y : c.FactorSite) (hit : (face).SameCycle x y) : y = x ∨ y = face x := by
    have along (k : ℕ) : (face ^ k) x = x ∨ (face ^ k) x = face x := by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ',Perm.mul_apply]
        rcases ih with same | across
        · exact Or.inr (congrArg (fun u => face u) same)
        · exact Or.inl ((congrArg (fun u => face u) across).trans two)
    obtain ⟨k,_,rfl⟩ := hit.exists_pow_eq'
    exact along k
  have reduce : ∑ y ∈ ({x,face x} : Finset c.FactorSite), weight y = ∑ y, weight y := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ outside
    have separate : c.cutRegionAt y.val ≠ c.cutRegionAt x.val := by
      intro same
      exact outside (Finset.mem_insert.mpr ((positions y (disc y same)).imp id Finset.mem_singleton.mpr))
    exact ite_eq_right separate
  rw [← reduce,Finset.sum_insert (by simpa using distinct.symm),Finset.sum_singleton] at zero
  simpa [weight,(c.faceRegion_step x).symm] using zero

theorem bivalent_exponents (d : BoundaryData c) (x : c.FactorSite)
    (two : face (face x) = x) (distinct : face x ≠ x)
    (disc : ∀ y, c.cutRegionAt y.val = c.cutRegionAt x.val → (face).SameCycle x y) :
    (exponent (d.turnCorner x).1 (d.turnCorner x).2 : ZMod 5) +
      (exponent (d.turnCorner (face x)).1 (d.turnCorner (face x)).2 : ZMod 5) = 0 := by
  have charge := c.bivalent_charge d x two distinct disc (Chart.coreFactor x.val)
  rw [c.cornerCharge_eq_exponent d x,c.cutRegion_same_factor (c.faceRegion_step x),
    c.cornerCharge_eq_exponent d (face x)] at charge
  exact charge

#print axioms prune_cut
#print axioms cutRegion_exponents
#print axioms bivalent_exponents

end AK3.SSeven.QfLongAnnularFactor.Chart
