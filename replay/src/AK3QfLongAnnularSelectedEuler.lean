import AK3QfLongAnnularCutEuler
import AK3QfLongAnnularSelectedRegions
import AK3QfLongCancellationBandEuler

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularRows
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureDiagram (occurrences)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "Core" => Chart.CoreSite (s := s)
local notation "rot" => Chart.coreRotation (s := s)
local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "face" => QfLongCancellation.faces turns es
local notation "keep" => BivalentSelection.Keep c.digonSelection
local notation "ends'" => SelectedBands.endpoint turns es c.digonSelection

private abbrev EmptyRegion := {r : c.CutRegion // ∀ x : c.FactorSite, c.cutRegionAt x.val ≠ r}

private abbrev RemovedRegion :=
  {r : c.CutRegion // ∃ x : c.FactorSite, c.digonSelection.remove x ∧ c.cutRegionAt x.val = r}

private theorem comp_of_empty_at {x y : Core}
    (empty : ∀ u : c.FactorSite, c.cutRegionAt u.val ≠ c.cutRegionAt x)
    (same : cls rot c.corePairs x = cls rot c.corePairs y) :
    c.cutRegionAt x = c.cutRegionAt y := by
  let stay := fun a : Core => c.cutRegionAt a = c.cutRegionAt x
  have step (a : Core) (ha : stay a) : stay (rot a) := by
    have no : ¬ FactorSites.Changes c.factorWalk Chart.coreFactor a := fun turn => empty ⟨a,turn⟩ ha
    have eq : c.cutSuccessor a = rot a := by
      change rot (switches c.rawFactorPairs a) = _
      rw [c.cut_fixed a no]
    exact eq ▸ ((cls_rot c.cutSuccessor c.corePairs a).symm.trans ha)
  have many (a : Core) (ha : stay a) (k : ℕ) : stay ((rot^k) a) := by
    induction k with
    | zero => exact ha
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact step _ ih
  have inv (a : Core) (ha : stay (rot a)) : stay a := by
    have backwards : Perm.SameCycle rot (rot a) a :=
      (show Perm.SameCycle rot a (rot a) from ⟨1, by simp⟩).symm
    obtain ⟨k,_,hit⟩ := backwards.exists_pow_eq'
    exact hit ▸ many _ ha k
  have equal : stay x = stay y := by
    apply closure_respects _ (Quotient.exact same)
    intro a b link
    apply propext
    rcases link with h | h
    · subst b
      exact ⟨step a,inv a⟩
    · change (c.cutRegionAt a = _) ↔ (c.cutRegionAt b = _)
      have sameRegion : c.cutRegionAt a = c.cutRegionAt b := cls_band c.cutSuccessor c.corePairs h
      rw [sameRegion]
  have hx : stay x := rfl
  exact (equal ▸ hx : stay y).symm

private noncomputable def regionCore : c.CutRegion → Components rot c.corePairs :=
  Quotient.lift (cls rot c.corePairs)
    (fun _ _ rel => c.region_within_core (Quotient.sound rel))

private theorem empty_regions_lt_core (d : BoundaryData c) :
    Nat.card (EmptyRegion c) < Nat.card (Components rot c.corePairs) := by
  classical
  let f := fun r : EmptyRegion c => regionCore c r.val
  let : Fintype (EmptyRegion c) := Fintype.ofFinite _
  let : Fintype (Components rot c.corePairs) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro a b eq
    obtain ⟨x,hx⟩ := Quotient.exists_rep a.val
    obtain ⟨y,hy⟩ := Quotient.exists_rep b.val
    change c.cutRegionAt x = a.val at hx
    change c.cutRegionAt y = b.val at hy
    have matchCore : cls rot c.corePairs x = cls rot c.corePairs y := by
      change regionCore c (c.cutRegionAt x) = regionCore c (c.cutRegionAt y)
      rw [hx,hy]
      exact eq
    exact Subtype.ext (hx.symm.trans ((comp_of_empty_at c
      (fun u near => a.property u (near.trans hx)) matchCore).trans hy))
  · intro onto
    obtain ⟨t⟩ := factor_site_nonempty c d.pBoth d.qAllowed
    obtain ⟨r,eq⟩ := onto (cls rot c.corePairs t.val)
    obtain ⟨x,hx⟩ := Quotient.exists_rep r.val
    change c.cutRegionAt x = r.val at hx
    have matchCore : cls rot c.corePairs x = cls rot c.corePairs t.val := by
      change regionCore c (c.cutRegionAt x) = _
      rw [hx]
      exact eq
    exact r.property t ((comp_of_empty_at c
      (fun u near => r.property u (near.trans hx)) matchCore).symm.trans hx)

private noncomputable def removedRegionsEquiv : Lost face keep ≃ RemovedRegion c := by
  classical
  have gone (o : Lost face keep) : c.digonSelection.remove (Quotient.out o.val) := by
    by_contra h
    exact o.property ⟨⟨_,h⟩,Quotient.out_eq _⟩
  let f (o : Lost face keep) : RemovedRegion c :=
    ⟨c.cutRegionAt (Quotient.out o.val).val,⟨_,gone o,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b eq
    have near : c.cutRegionAt (Quotient.out b.val).val =
        c.cutRegionAt (Quotient.out a.val).val := congrArg Subtype.val eq.symm
    have orbital := (gone a).2.2 _ near
    exact Subtype.ext ((Quotient.out_eq a.val).symm.trans
      ((Quotient.sound orbital).trans (Quotient.out_eq b.val)))
  · rintro ⟨r,x,h,hx⟩
    have lost : ¬ Hits face keep (orbitRep face x) := by
      rintro ⟨y,hy⟩
      have same := same_from_step c.faceRegion_step (Quotient.exact hy)
      exact y.property (c.removed_region same h)
    let o : Lost face keep := ⟨orbitRep face x,lost⟩
    have same := same_from_step c.faceRegion_step (Quotient.exact (Quotient.out_eq o.val))
    exact ⟨o,Subtype.ext (same.trans hx)⟩

private theorem kept_region_count :
    Nat.card c.KeptRegion + Nat.card (Lost face keep) + Nat.card (EmptyRegion c) =
      Nat.card c.CutRegion := by
  classical
  rw [Nat.card_congr (removedRegionsEquiv c)]
  let nonempty := fun r : c.CutRegion => ∃ x : c.FactorSite, c.cutRegionAt x.val = r
  let hasKeep := fun r : {r : c.CutRegion // nonempty r} =>
    ∃ x : Subtype keep, c.cutRegionAt x.val.val = r.val
  let e : c.KeptRegion ≃ {r : {r : c.CutRegion // nonempty r} // hasKeep r} :=
    ⟨fun x => ⟨⟨x.val,by obtain ⟨y,h⟩ := x.property; exact ⟨y.val,h⟩⟩,x.property⟩,
      fun x => ⟨x.val.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  let f : RemovedRegion c ≃ {r : {r : c.CutRegion // nonempty r} // ¬hasKeep r} := by
    refine ⟨?_,?_,?_,?_⟩
    · intro r
      have witness : nonempty r.val := by
        obtain ⟨x,_,here⟩ := r.property
        exact ⟨x,here⟩
      refine ⟨⟨r.val,witness⟩,?_⟩
      obtain ⟨x,gone,here⟩ := r.property
      rintro ⟨y,hy⟩
      exact y.property (c.removed_region (hy.trans here.symm) gone)
    · intro r
      refine ⟨r.val.val,?_⟩
      obtain ⟨x,h⟩ := r.val.property
      exact ⟨x,by by_contra hg; exact r.property ⟨⟨x,hg⟩,h⟩,h⟩
    · intro _; rfl
    · intro _; rfl
  let g : EmptyRegion c ≃ {r : c.CutRegion // ¬nonempty r} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => not_exists.symm)
  rw [Nat.card_congr e,Nat.card_congr f,Nat.card_congr g,← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl hasKeep),← Nat.card_sum,Nat.card_congr (Equiv.sumCompl nonempty)]

private theorem sum_kept_chi :
    ((occurrences c.KeptRegion).map c.keptRegionChi).sum =
      2 * (Nat.card c.KeptRegion : ℤ) - Nat.card (Orbits (prune face keep)) := by
  have length {D : Type} [Finite D] : (occurrences D).length = Nat.card D := by
    let : Fintype D := Fintype.ofFinite D
    simp [occurrences,Nat.card_eq_fintype_card]
  have count := c.keptLoops_cover.length_eq
  rw [List.length_flatMap,length] at count
  rw [← count,← length]
  generalize (occurrences c.KeptRegion) = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      keptRegionChi] at *
    omega

/-- In the global layout the auxiliary-only components do not contribute.
Any additional core components with corners strengthen the lower bound. -/
private theorem keptRegion_euler_lower_of_vertices (d : BoundaryData c) :
    (Nat.card (Orbits ends') : ℤ) + 2 - Nat.card (Orbits turns) ≤
      ((occurrences c.KeptRegion).map c.keptRegionChi).sum := by
  rw [sum_kept_chi c]
  have split := orbit_card_split face keep
  have regions := kept_region_count c
  have empty := empty_regions_lt_core c d
  have edges := selected_band_count turns es c.digonSelection c.factorPairs_nodup c.factorPairs_cover
  have euler := c.region_chi_sum
  omega

theorem keptRegion_euler_lower (d : BoundaryData c) :
    (Nat.card (Orbits ends') : ℤ) - s.faces.length ≤
      ((occurrences c.KeptRegion).map c.keptRegionChi).sum := by
  have euler := c.keptRegion_euler_lower_of_vertices d
  rcases d.qAllowed with empty | both
  · rw [factor_vertex_count_disk c d.pBoth empty] at euler
    omega
  · rw [factor_vertex_count c d.pBoth both] at euler
    omega

theorem keptRegion_euler_lower_disk (d : BoundaryData c) (empty : q = []) :
    (Nat.card (Orbits ends') : ℤ) + 1 - s.faces.length ≤
      ((occurrences c.KeptRegion).map c.keptRegionChi).sum := by
  have euler := c.keptRegion_euler_lower_of_vertices d
  rw [factor_vertex_count_disk c d.pBoth empty] at euler
  omega

#print axioms keptRegion_euler_lower
#print axioms keptRegion_euler_lower_disk

end AK3.SSeven.QfLongAnnularFactor.Chart
