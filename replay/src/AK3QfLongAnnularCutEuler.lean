import AK3QfLongAnnularCut
import AK3QfLongCancellationRegionEuler

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "D" => Chart.CoreSite (s := s)
local notation "rot" => Chart.coreRotation (s := s)
local notation "K" => FactorSites.Changes c.factorWalk Chart.coreFactor

theorem rawFactorPairs_nodup : (ends c.rawFactorPairs).Nodup := by
  rw [rawFactorPairs,ends_onPairs]
  exact c.factorPairs_nodup.map Subtype.val_injective

theorem overlay_zero :
    eulerDefect (doubleRotation rot)
      (onPairs (flagSlot true) c.rawFactorPairs ++ onPairs (flagSlot false) c.corePairs) = 0 := by
  have initial := FactorSites.overlay_euler rot c.corePairs Chart.coreFactor c.corePairs_nodup c.core_euler
  exact (gap_perm (doubleRotation rot) List.perm_append_comm
    (FactorSites.overlay_nodup c.corePairs_nodup c.rawFactorPairs_nodup)).symm.trans initial

private theorem cuts_inside_core {x y : D} (h : (x,y) ∈ c.rawFactorPairs) :
    cls rot c.corePairs x = cls rot c.corePairs y := by
  obtain ⟨k,_,hit⟩ := FactorSites.pairs_first c.factorWalk Chart.coreFactor h
  have each (x : D) : cls rot c.corePairs x = cls rot c.corePairs (c.factorWalk x) := by
    exact (cls_rot rot c.corePairs x).trans
      (cls_product rot c.corePairs c.corePairs (fun _ h => h) (rot x)).symm
  exact same_from_step each ⟨(k : ℤ), by rwa [zpow_natCast]⟩

private theorem cut_component_core :
    comp rot (c.rawFactorPairs ++ c.corePairs) = comp rot c.corePairs := by
  ext x y
  constructor
  · intro h
    apply Quotient.exact
    apply closure_respects _ h
    intro a b step
    change link rot (c.rawFactorPairs ++ c.corePairs) a b at step
    rcases step with rfl | edge
    · exact cls_rot rot c.corePairs a
    · rcases List.mem_append.mp edge with cut | letter
      · exact cuts_inside_core c cut
      · exact cls_band rot c.corePairs letter
  · intro h
    apply Quotient.exact
    apply closure_respects _ h
    intro a b step
    exact Quotient.sound (comp_link rot (c.rawFactorPairs ++ c.corePairs)
      (step.imp id (List.mem_append_right _)))

theorem region_within_core {x y : D}
    (same : c.cutRegionAt x = c.cutRegionAt y) : cls rot c.corePairs x = cls rot c.corePairs y := by
  have related : (comp rot (c.rawFactorPairs ++ c.corePairs)).r x y := by
    apply Quotient.exact
    apply closure_respects _ (Quotient.exact same)
    intro a b edge
    rcases edge with rfl | band
    · exact (cls_product rot (c.rawFactorPairs ++ c.corePairs) c.rawFactorPairs
        (fun _ h => List.mem_append_left _ h) a).symm.trans
        (cls_rot rot (c.rawFactorPairs ++ c.corePairs) _)
    · exact cls_band rot _ (List.mem_append_right _ band)
  rw [cut_component_core c] at related
  exact Quotient.sound related

private theorem raw_component_count :
    Nat.card (Components rot c.rawFactorPairs) =
      Nat.card (Components c.factorRotation c.factorPairs) + Nat.card (Lost rot K) := by
  rw [Nat.card_congr (bandMix rot c.rawFactorPairs c.rawFactorPairs_nodup),
    Nat.card_congr (bandMix c.factorRotation c.factorPairs c.factorPairs_nodup)]
  exact comp_card_split rot (switches c.rawFactorPairs) K (switches c.factorPairs)
    (fun x => (c.cut_mate x).symm) c.cut_fixed

private theorem raw_face_count :
    Nat.card (Orbits c.cutSuccessor) =
      Nat.card (Orbits (QfLongCancellation.faces c.factorRotation c.factorPairs)) +
        Nat.card (Lost rot K) := by
  have h := orbit_card_split c.cutSuccessor K
  rw [c.prune_cut] at h
  rw [h]
  congr 1
  symm
  exact lost_card_same rot K (switches c.rawFactorPairs) c.cut_fixed

private theorem overlay_proper :
    ∀ e ∈ onPairs (flagSlot true) c.rawFactorPairs ++ onPairs (flagSlot false) c.corePairs,
      e.1 ≠ e.2 :=
  proper_of_used ((used_perm
    (List.perm_append_comm (l₁:=onPairs (flagSlot false) c.corePairs)
      (l₂:=onPairs (flagSlot true) c.rawFactorPairs))).nodup_iff.mp
    (FactorSites.overlay_nodup c.corePairs_nodup c.rawFactorPairs_nodup))

/-- Global incidence Euler identity. The boundary loops of the cut
regions are the factor-face cycles, and joining chart components across
letter bands decreases the number of regions by the same amount. -/
theorem region_euler :
    Nat.card c.CutRegion + Nat.card (Components c.factorRotation c.factorPairs) =
      Nat.card (Orbits (QfLongCancellation.faces c.factorRotation c.factorPairs)) +
        Nat.card (Components rot c.corePairs) := by
  have h := cut_region_count_double rot c.rawFactorPairs c.corePairs (overlay_proper c) c.overlay_zero
  change Nat.card c.CutRegion + _ = Nat.card (Orbits c.cutSuccessor) + _ at h
  rw [raw_component_count c,raw_face_count c,
    show Components rot (c.rawFactorPairs ++ c.corePairs) = Components rot c.corePairs from
      congrArg Quotient (cut_component_core c)] at h
  omega

/-- A region with several boundary loops contributes two minus the
number of loops. This is the resulting total before disk suppression. -/
theorem region_chi_sum :
    2 * (Nat.card c.CutRegion : ℤ) -
      Nat.card (Orbits (QfLongCancellation.faces c.factorRotation c.factorPairs)) =
      (c.factorPairs.length : ℤ) - Nat.card (Orbits c.factorRotation) +
        2 * Nat.card (Components rot c.corePairs) := by
  have count := c.region_euler
  have euler := c.factor_euler
  unfold eulerDefect deficit at euler
  unfold Components at count ⊢
  omega

/-- Inside a factor-chart component a region specifies its boundary
loop uniquely, even if the region meets other components. -/
theorem face_in_component {x y : c.FactorSite}
    (sameChart : cls c.factorRotation c.factorPairs x = cls c.factorRotation c.factorPairs y)
    (sameRegion : c.cutRegionAt x.val = c.cutRegionAt y.val) :
    (QfLongCancellation.faces c.factorRotation c.factorPairs).SameCycle x y := by
  have rawSame : cls rot c.rawFactorPairs x.val = cls rot c.rawFactorPairs y.val := by
    apply closure_respects _ (Quotient.exact sameChart)
    intro u v step
    change link c.factorRotation c.factorPairs u v at step
    rcases step with rfl | edge
    · apply same_from_step (cls_rot rot c.rawFactorPairs)
      exact ⟨(len rot K u : ℤ),by rw [zpow_natCast]; exact (prune_spec rot K u).symm⟩
    · exact cls_band rot c.rawFactorPairs (List.mem_map_of_mem edge)
  let cuts := onPairs (flagSlot true) c.rawFactorPairs
  let letters := onPairs (flagSlot false) c.corePairs
  have chart : cls (doubleRotation rot) cuts (x.val,false) = cls (doubleRotation rot) cuts (y.val,false) := by
    apply (double_components rot cuts).injective
    change cls rot (onPairs Prod.fst cuts) x.val = cls rot (onPairs Prod.fst cuts) y.val
    unfold cuts
    rw [project_flags]
    exact rawSame
  have region : cls (QfLongCancellation.faces (doubleRotation rot) cuts) letters (x.val,false) =
      cls (QfLongCancellation.faces (doubleRotation rot) cuts) letters (y.val,false) := by
    rw [show QfLongCancellation.faces (doubleRotation rot) cuts = doubleRotation c.cutSuccessor from
      cut_double_faces rot c.rawFactorPairs]
    apply (double_components c.cutSuccessor letters).injective
    change cls c.cutSuccessor (onPairs Prod.fst letters) x.val =
      cls c.cutSuccessor (onPairs Prod.fst letters) y.val
    unfold letters
    rw [project_flags]
    exact sameRegion
  have cycle := one_loop_per_component (doubleRotation rot) cuts letters (overlay_proper c) c.overlay_zero
    (Quotient.exact chart) (Quotient.exact region)
  have cycle' : (doubleRotation c.cutSuccessor).SameCycle (x.val,false) (y.val,false) := by
    unfold cuts at cycle
    rw [cut_double_faces] at cycle
    exact cycle
  have raw : orbitRep c.cutSuccessor x.val = orbitRep c.cutSuccessor y.val := by
    apply same_from_step (f := fun u : D × Bool => orbitRep c.cutSuccessor u.1) ?_ cycle'
    intro u
    obtain ⟨u,b⟩ := u
    cases b
    · rfl
    · exact orbit_step c.cutSuccessor u
  rw [← c.prune_cut]
  exact (project_same c.cutSuccessor K x y).mpr (Quotient.exact raw)

#print axioms region_euler
#print axioms region_chi_sum
#print axioms face_in_component

end AK3.SSeven.QfLongAnnularFactor.Chart
