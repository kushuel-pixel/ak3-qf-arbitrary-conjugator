import AK3QfLongAnnularEnd
import AK3QfLongCancellationOccurrenceLedger

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularCertificate
open QfLongAnnularDiagram (Side Band rowSlots nonzeroSlots)
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureDiagram (occurrences occurrences_nodup mem_occurrences perm_occurrences
  intervals_cover_mapped pairs_cover)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s) (d : BoundaryData c)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "keep" => BivalentSelection.Keep c.digonSelection
local notation "walk" => SelectedBands.walk turns es c.digonSelection
local notation "mate" => SelectedBands.endpoint turns es c.digonSelection

/-- Every position of a band lies in an orbit with a retained end. -/
def NoClosedBands : Prop := ∀ x, Hits walk keep (orbitRep walk x)

noncomputable def selectedSide (u : Subtype keep) : Side :=
  ⟨(c.bandStart d u).1, (c.bandStart d u).2, len walk keep u⟩

noncomputable def selectedBands : List Band :=
  (occurrences (Orbits mate)).map fun o =>
    ⟨c.selectedSide d (mate (Quotient.out o)), c.selectedSide d (Quotient.out o)⟩

theorem selectedBands_length : (c.selectedBands d).length = Nat.card (Orbits mate) := by
  let : Fintype (Orbits mate) := Fintype.ofFinite _
  simp [selectedBands, occurrences, Nat.card_eq_fintype_card]

private theorem stops_cover :
    ((occurrences (Orbits mate)).flatMap (fun o => [Quotient.out o, mate (Quotient.out o)])).Perm
      (occurrences (Subtype keep)) :=
  pairs_cover mate
    (fun u => (SelectedBands.endpoint_reverse turns es c.digonSelection c.factorPairs_nodup u).2)
    (SelectedBands.endpoint_ne turns es c.digonSelection c.factorPairs_nodup c.factorPairs_cover)

set_option maxHeartbeats 800000 in
theorem selectedBands_ends (comparison : Bool) :
    ((c.selectedBands d).flatMap (Band.ends comparison)).Perm
      ((occurrences (Subtype keep)).map (c.bandEndWeight d comparison)) := by
  have ledger := (c.stops_cover.map (c.bandEndWeight d comparison))
  rw [List.map_flatMap] at ledger
  unfold selectedBands
  rw [List.flatMap_map]
  refine (List.Perm.of_eq (List.flatMap_congr (fun o _ => ?_))).trans ledger
  have twice := (SelectedBands.endpoint_reverse turns es c.digonSelection
    c.factorPairs_nodup (Quotient.out o)).2
  simp only [Band.ends, selectedSide, bandEndWeight, twice, List.map_cons, List.map_nil,
    List.cons.injEq, true_and, and_true]
  exact add_comm _ _

noncomputable def turnWeight (comparison : Bool) (x : c.FactorSite) : ℤ :=
  slot comparison (d.turnCorner x).1 (d.turnCorner x).2

local notation "covered" => fun (x : c.FactorSite) => Hits walk keep (orbitRep walk x)

private theorem selectedBands_slots_active (comparison : Bool) :
    ((c.selectedBands d).flatMap (Band.slots comparison)).Perm
      ((occurrences {x : c.FactorSite // covered x}).map
        (fun x => c.turnWeight d comparison x.val)) := by
  have weights := intervals_cover_mapped walk keep (intervalCover walk keep)
    (fun x => c.turnWeight d comparison x.val)
  have side (u : Subtype keep) : (c.selectedSide d u).slots comparison =
      (List.ofFn (fun j : Fin (len walk keep u) => c.turnWeight d comparison
        (intervalAt walk keep ⟨u,j⟩))).reverse := by
    have eq := c.band_side_slots d comparison u
    change (c.selectedSide d u).slots comparison =
      ((List.range (len walk keep u)).map fun j => c.turnWeight d comparison ((walk^j) u.val)).reverse at eq
    rw [eq]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [intervalAt]
  change ((occurrences (Subtype keep)).flatMap (fun u =>
      (List.ofFn (fun j : Fin (len walk keep u) => c.turnWeight d comparison
        (intervalAt walk keep ⟨u,j⟩))).reverse)).Perm _ at weights
  have sideCover := c.stops_cover.flatMap_right (fun u => (c.selectedSide d u).slots comparison)
  rw [List.flatMap_assoc] at sideCover
  rw [← List.flatMap_congr (l := occurrences (Subtype keep)) (fun u _ => side u)] at weights
  refine List.Perm.trans ?_ (sideCover.trans weights)
  unfold selectedBands
  rw [List.flatMap_map]
  apply List.Perm.flatMap_left
  intro o _
  simp only [Band.slots, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.perm_append_comm

private noncomputable def coveredFlag (x : c.FactorSite) : Bool :=
  @decide (covered x) (Classical.propDecidable _)

private theorem covered_positions :
    ((occurrences {x : c.FactorSite // covered x}).map Subtype.val).Perm
      ((occurrences c.FactorSite).filter c.coveredFlag) := by
  have nd := (occurrences_nodup {x : c.FactorSite // covered x}).map
    (show Function.Injective (Subtype.val : {x : c.FactorSite // covered x} → c.FactorSite) from
      Subtype.val_injective)
  apply (List.perm_ext_iff_of_nodup nd ((occurrences_nodup _).filter _)).mpr
  intro x
  simp only [List.mem_filter, mem_occurrences, true_and, coveredFlag, decide_eq_true_eq, List.mem_map]
  exact ⟨fun ⟨y,eq⟩ => eq ▸ y.property, fun ok => ⟨⟨x,ok⟩,rfl⟩⟩

theorem selectedBands_slots_occurrences (comparison : Bool) (hits : c.NoClosedBands) :
    ((c.selectedBands d).flatMap (Band.slots comparison)).Perm
      ((occurrences c.FactorSite).map (c.turnWeight d comparison)) := by
  classical
  have perm := (c.covered_positions.map (c.turnWeight d comparison))
  rw [List.map_map] at perm
  have all : (occurrences c.FactorSite).filter c.coveredFlag = occurrences c.FactorSite := by
    exact List.filter_eq_self.mpr fun x _ => decide_eq_true (hits x)
  rw [all] at perm
  exact (c.selectedBands_slots_active d comparison).trans perm

/-- Circuits of weight zero can be omitted without losing any nonzero
boundary weight. The multiset retains distinct equal-weight occurrences. -/
theorem selectedBands_nonzero_slots (comparison : Bool)
    (unreadZero : ∀ x, ¬ covered x → c.turnWeight d comparison x = 0) :
    (nonzeroSlots ((c.selectedBands d).flatMap (Band.slots comparison))).Perm
      (nonzeroSlots ((occurrences c.FactorSite).map (c.turnWeight d comparison))) := by
  classical
  let weight := c.turnWeight d comparison
  have perm := (c.covered_positions.map weight)
  rw [List.map_map] at perm
  have erase (l : List c.FactorSite) :
      nonzeroSlots ((l.filter c.coveredFlag).map weight) = nonzeroSlots (l.map weight) := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hit : covered x
      · have flag : c.coveredFlag x = true := decide_eq_true hit
        simp only [nonzeroSlots] at ih
        simp [List.filter_cons, flag, nonzeroSlots, ih]
      · have flag : c.coveredFlag x = false := decide_eq_false hit
        have zero : weight x = 0 := unreadZero x hit
        simpa [List.filter_cons, flag, nonzeroSlots, zero] using ih
  have coveredPerm := ((c.selectedBands_slots_active d comparison).trans perm).filter (· != 0)
  exact coveredPerm.trans (List.Perm.of_eq (erase _))

/-- List each boundary's weights in the original row order, with
one copy of the list for every period of that boundary. -/
def profileSlots (comparison : Bool) (profile : Row × ℕ) : List ℤ :=
  (List.replicate profile.2 (rowSlots comparison profile.1)).flatten

private def profileTurns (f : Row) (n : ℕ) : List (RowTurn f n) :=
  (List.finRange n).flatMap fun copy =>
    (List.finRange (rowSize f)).map fun phase => (copy, phase.rev)

private theorem profileTurns_mem (f : Row) (n : ℕ) (x : RowTurn f n) :
    x ∈ profileTurns f n := by
  exact List.mem_flatMap.mpr ⟨x.1, List.mem_finRange _, List.mem_map.mpr
    ⟨x.2.rev, List.mem_finRange _, by simp⟩⟩

private theorem profileTurns_nodup (f : Row) (n : ℕ) : (profileTurns f n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun copy _ => (List.nodup_finRange _).map (fun _ _ h =>
    Fin.rev_injective (congrArg Prod.snd h)), ?_⟩
  apply (List.nodup_finRange n).imp_of_mem
  intro a b _ _ ne
  rw [Function.onFun, List.disjoint_left]
  intro x hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq).symm

private theorem masses_size (comparison : Bool) (f : Row) :
    present comparison f = true → (masses comparison f).size = rowSize f := by
  revert comparison f
  decide +kernel

private theorem rowSlots_finRange (comparison : Bool) (f : Row) (active : present comparison f = true) :
    ((List.finRange (rowSize f)).map (fun j => slot comparison f j.val)) = rowSlots comparison f := by
  have size := masses_size comparison f active
  apply List.ext_getElem
  · simp [rowSlots, size]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, rowSlots, Array.getElem_toList]
    have lt : i < rowSize f := by simpa using hi
    rw [slot, Nat.mod_eq_of_lt lt, getElem!_pos _ _ (by omega)]

private theorem profileTurns_slots (comparison : Bool) (f : Row) (n : ℕ)
    (active : present comparison f = true) :
    ((profileTurns f n).map (fun x => slot comparison f (originalSyllable f x.2))) =
      profileSlots comparison (f,n) := by
  have indexes (copy : Fin n) :
      (((List.finRange (rowSize f)).map fun phase => (copy,phase.rev)).map
        (fun x => slot comparison f (originalSyllable f x.2))) = rowSlots comparison f := by
    rw [List.map_map, ← rowSlots_finRange comparison f active]
    apply List.map_congr_left
    intro j _
    have eq : originalSyllable f j.rev = j.val := by
      simp only [originalSyllable, Fin.val_rev]
      have := j.isLt
      omega
    simp [eq]
  unfold profileTurns profileSlots
  rw [List.map_flatMap, List.flatMap_congr (l := List.finRange n) (fun copy _ => indexes copy),
    List.flatMap_def]
  change ((List.finRange n).map (Function.const (Fin n) (rowSlots comparison f))).flatten = _
  rw [List.map_const, List.length_finRange]

/-- The position weights of the chart enumerate all original rows,
including both distinguished boundaries with their multiplicities. -/
theorem turnWeights_cover (comparison : Bool) (profiles : BoundaryData.TableProfiles d comparison) :
    ((occurrences c.FactorSite).map (c.turnWeight d comparison)).Perm
      ((List.finRange (s.faces.length+2)).flatMap (fun i =>
        profileSlots comparison (boundaryProfile s d.first d.second i))) := by
  let profile := boundaryProfile s d.first d.second
  let pos := (List.finRange (s.faces.length+2)).flatMap fun i =>
    (profileTurns (profile i).1 (profile i).2).map (Sigma.mk i)
  have nd : pos.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (profileTurns_nodup _ _).map (fun _ _ eq =>
      eq_of_heq (Sigma.mk.inj eq).2), ?_⟩
    apply (List.nodup_finRange _).imp_of_mem
    intro i j _ _ ne
    rw [Function.onFun, List.disjoint_left]
    intro x hx hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst eq).symm
  have all : (pos.map d.coordinates).Perm (occurrences c.FactorSite) :=
    perm_occurrences _ (nd.map d.coordinates.injective) (fun x => by
      obtain ⟨⟨i,y⟩,rfl⟩ := d.coordinates.surjective x
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
        List.mem_map_of_mem (profileTurns_mem _ _ y)⟩))
  have ledger := all.symm.map (c.turnWeight d comparison)
  rw [List.map_map] at ledger
  have turnEq : c.turnWeight d comparison ∘ d.coordinates =
      fun x => slot comparison (profile x.1).1 (originalSyllable (profile x.1).1 x.2.2) := by
    funext x
    let z := d.coordinates.symm (d.coordinates x)
    change slot comparison (profile z.1).1 (originalSyllable (profile z.1).1 z.2.2) = _
    have eq : z = x := d.coordinates.symm_apply_apply x
    rw [eq]
  rw [turnEq] at ledger
  apply ledger.trans
  unfold pos
  rw [List.map_flatMap]
  apply List.Perm.of_eq
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  exact profileTurns_slots comparison (profile i).1 (profile i).2 (profiles.profile_present i)

#print axioms selectedBands_ends
#print axioms selectedBands_slots_occurrences
#print axioms turnWeights_cover

end AK3.SSeven.QfLongAnnularFactor.Chart
