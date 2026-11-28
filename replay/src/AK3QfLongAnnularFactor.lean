import AK3QfLongAnnularInput
import AK3QfLongCancellationFactorEuler

namespace AK3.SSeven.QfLongAnnularFactor

open Equiv QfLongAnnularInput QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word)
open QfLongCurvatureSewing (Position coreSites forward letterCharge charge_paired)

set_option autoImplicit false

variable {p q : Word} {h : Qf}

/-- The literal matching extracted from a two-boundary presentation. -/
structure Chart (s : Presentation p q h) where
  pairs : List (Position s.rows × Position s.rows)
  splices : SpliceRun s.sewn.outer s.sewn.seams pairs
  cover : (ends pairs).Perm (coreSites s.rows)
  labels : ∀ e ∈ pairs, Opposite (forward s.rows) e.1 e.2

theorem exists_chart (s : Presentation p q h) : Nonempty (Chart s) := by
  obtain ⟨pairs, splices, cover, labels, _⟩ := s.core_matching
  exact ⟨⟨pairs, splices, cover, labels⟩⟩

namespace Chart

variable {s : Presentation p q h} (c : Chart s)

abbrev CoreSite := {x : Position s.rows // x ∈ coreSites s.rows}

noncomputable def coreRotation : Perm (CoreSite (s := s)) :=
  prune (rotation s.sewn.innerCycles) (· ∈ coreSites s.rows)

def corePairs : List (CoreSite (s := s) × CoreSite (s := s)) :=
  restrictPairs (· ∈ coreSites s.rows) c.pairs (fun _ hx => c.cover.mem_iff.mp hx)

def coreFactor (x : CoreSite (s := s)) : Fin 2 := (forward s.rows x.val).1

private theorem corePairs_val : onPairs Subtype.val c.corePairs = c.pairs :=
  restrictPairs_val _ _ _

theorem corePairs_nodup : (ends c.corePairs).Nodup :=
  restrictPairs_nodup _ _ _ (c.cover.nodup_iff.mpr ((List.nodup_finRange _).filter _))

theorem corePairs_cover (x : CoreSite (s := s)) : x ∈ ends c.corePairs := by
  have inCore := c.cover.mem_iff.mpr x.property
  rw [← c.corePairs_val, ends_onPairs] at inCore
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp inCore
  exact (show y = x from Subtype.ext eq) ▸ hy

theorem corePairs_labels {e : CoreSite (s := s) × CoreSite (s := s)}
    (edge : e ∈ c.corePairs) : Opposite (fun x : CoreSite (s := s) => forward s.rows x.val) e.1 e.2 := by
  have lift : (e.1.val,e.2.val) ∈ c.pairs := by
    rw [← c.corePairs_val]
    exact List.mem_map_of_mem edge
  exact c.labels _ lift

theorem coreMate_factor (x : CoreSite (s := s)) :
    coreFactor (switches c.corePairs x) = coreFactor x := by
  obtain ⟨⟨a,b⟩, edge, atEnd⟩ := List.mem_flatMap.mp (c.corePairs_cover x)
  have pair := partners c.corePairs_nodup edge
  have eq := congrArg (fun ab : Fin 2 × Bool => ab.1) (c.corePairs_labels edge)
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using atEnd : x = a ∨ x = b)
    with rfl | rfl
  · exact (congrArg coreFactor pair.1).trans eq
  · exact (congrArg coreFactor pair.2).trans eq.symm

theorem core_euler : eulerDefect (coreRotation (s := s)) c.corePairs = 0 :=
  (prune_pairs _ _ _ _ (c.cover.nodup_iff.mpr ((List.nodup_finRange _).filter _))).trans
    (s.sewn.splice_euler_zero c.splices)

noncomputable abbrev factorWalk : Perm (CoreSite (s := s)) :=
  FactorSites.walk (coreRotation (s := s)) c.corePairs

abbrev FactorSite := FactorSites.Site c.factorWalk coreFactor

noncomputable def factorPairs : List (c.FactorSite × c.FactorSite) :=
  FactorSites.pairs c.factorWalk coreFactor

noncomputable def factorRotation : Perm c.FactorSite :=
  prune (coreRotation (s := s)) (FactorSites.Changes c.factorWalk coreFactor)

theorem factorSite_iff (x : CoreSite (s := s)) :
    FactorSites.Changes c.factorWalk coreFactor x ↔
      coreFactor (coreRotation (s := s) x) ≠ coreFactor x :=
  FactorSites.changes_iff _ _ _ c.coreMate_factor x

theorem factorPairs_nodup : (ends c.factorPairs).Nodup :=
  FactorSites.pairs_nodup c.factorWalk coreFactor

theorem factorPairs_cover (x : c.FactorSite) : x ∈ ends c.factorPairs :=
  FactorSites.pairs_cover c.factorWalk coreFactor x

theorem factor_euler : eulerDefect c.factorRotation c.factorPairs = 0 :=
  FactorSites.factor_euler _ _ _ c.corePairs_nodup c.core_euler

def coefficientSetoid : Setoid (CoreSite (s := s)) :=
  Relation.EqvGen.setoid fun x y =>
    (x,y) ∈ c.corePairs ∨
      coreRotation x = y ∧ coreFactor x = coreFactor y

abbrev CoefficientRegion := Quotient c.coefficientSetoid

def regionAt (x : CoreSite (s := s)) : c.CoefficientRegion := Quotient.mk _ x

theorem pair_same_region (e : CoreSite (s := s) × CoreSite (s := s)) (mem : e ∈ c.corePairs) :
    c.regionAt e.1 = c.regionAt e.2 :=
  Quotient.sound (.rel _ _ (Or.inl mem))

theorem step_same_region (x : CoreSite (s := s))
    (equal : coreFactor (coreRotation x) = coreFactor x) :
    c.regionAt (coreRotation x) = c.regionAt x :=
  (Quotient.sound (s := c.coefficientSetoid) (.rel _ _ (Or.inr ⟨rfl,equal.symm⟩))).symm

theorem region_one_factor {x y : CoreSite (s := s)} (same : c.regionAt x = c.regionAt y) :
    coreFactor x = coreFactor y := by
  have path := Quotient.exact same
  clear same
  change Relation.EqvGen (fun a b =>
    (a,b) ∈ c.corePairs ∨ coreRotation a = b ∧ coreFactor a = coreFactor b) x y at path
  induction path with
  | rel a b move =>
    rcases move with pair | step
    · exact (congrArg Prod.fst (c.corePairs_labels pair)).symm
    · exact step.2
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ left right => exact left.trans right

noncomputable def coefficientCharge (r : c.CoefficientRegion) (g : Fin 2) : ZMod 5 :=
  open Classical in
  (((ends c.corePairs).filter (fun x => decide (c.regionAt x = r))).map
    (letterCharge g ∘ fun x => forward s.rows x.val)).sum

/-- All actual paired positions occur once, and the two members of
each pair lie in the same coefficient region with opposite signs. -/
theorem coefficient_charge_zero (r : c.CoefficientRegion) (g : Fin 2) :
    c.coefficientCharge r g = 0 := by
  classical
  apply charge_paired (fun x => forward s.rows x.val) g c.corePairs
  · intro e mem
    simp only [c.pair_same_region e mem]
  · intro e mem
    exact c.corePairs_labels mem

end Chart

#print axioms exists_chart
#print axioms Chart.factorSite_iff
#print axioms Chart.factor_euler
#print axioms Chart.coefficient_charge_zero

end AK3.SSeven.QfLongAnnularFactor
