import AK3QfLongAnnularLedger
import AK3QfLongAnnularReadout
import AK3QfLongAnnularSelectedEuler

namespace AK3.SSeven.QfLongAnnularDiagram

set_option autoImplicit false

/-- Consecutive finite ends along a closed orbit form a closed chain. -/
theorem Chain.cyclic {S : Type} {comparison factorU : Bool} (next : S → S)
    (endAt : S → End comparison factorU)
    (joins : ∀ x, (endAt x).finish = (endAt (next x)).start)
    (x : S) (k : ℕ) (closed : (next^[k]) x = x) :
    Chain comparison factorU (endAt x).start (endAt x).start
      ((List.range k).map (fun j => endAt ((next^[j]) x))) := by
  have path (j : ℕ) :
      Chain comparison factorU (endAt x).start (endAt ((next^[j]) x)).start
        ((List.range j).map (fun i => endAt ((next^[i]) x))) := by
    induction j with
    | zero => exact Chain.nil _
    | succ j ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,Function.iterate_succ_apply',← joins]
      exact .snoc ih
  simpa only [closed] using path k

end AK3.SSeven.QfLongAnnularDiagram

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularCertificate QfLongAnnularDiagram
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureDiagram (occurrences)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s) (d : BoundaryData c)

local notation "keep" => BivalentSelection.Keep c.digonSelection

/-- All occurrences of a region have the same factor, including corners
on its separate boundary loops. -/
private noncomputable def regionFactor (r : c.KeptRegion) : Bool :=
  let x := Classical.choose r.property
  factor (d.turnCorner x.val).1 (d.turnCorner x.val).2

private theorem regionFactor_eq (r : c.KeptRegion) (x : c.CornersAt r) :
    factor (d.turnCorner x.val.val).1 (d.turnCorner x.val.val).2 = c.regionFactor d r := by
  let ref := Classical.choose r.property
  have inject : Function.Injective factorLetter := by
    intro a b eq
    cases a <;> cases b <;> simp_all [factorLetter]
  apply inject
  change factorLetter (factor (d.turnCorner x.val.val).1 (d.turnCorner x.val.val).2) =
    factorLetter (factor (d.turnCorner ref.val).1 (d.turnCorner ref.val).2)
  rw [d.turnCorner_factor, d.turnCorner_factor]
  apply c.cutRegion_same_factor
  exact (congrArg Subtype.val x.property).trans (Classical.choose_spec r.property).symm

variable {comparison : Bool} (profiles : BoundaryData.TableProfiles d comparison)
  (allowed : ∀ u : Subtype (BivalentSelection.Keep c.digonSelection), c.BandAdmitted d comparison u)

include profiles in
private theorem exists_regionSite (r : c.KeptRegion) (x : c.CornersAt r) :
    ∃ a : Site comparison, corner comparison (c.regionFactor d r) a = d.turnCorner x.val.val := by
  rw [← c.regionFactor_eq d r x]
  exact corner_exists comparison _ _ (profiles.profile_present _) (c.turnCorner_lt d _)

private noncomputable def regionSite (r : c.KeptRegion) (x : c.CornersAt r) :
    Site comparison :=
  Classical.choose (c.exists_regionSite d profiles r x)

include allowed in
private theorem exists_regionEnd (r : c.KeptRegion) (x : c.CornersAt r) :
    ∃ e : End comparison (c.regionFactor d r),
      e.start = c.regionSite d profiles r (c.regionNext r x) ∧
      e.finish = c.regionSite d profiles r x ∧
      e.weight = c.bandEndWeight d comparison x.val := by
  apply c.finiteEnd d x.val profiles (allowed x.val)
  · rw [← c.regionNext_val r x]
    exact Classical.choose_spec (c.exists_regionSite d profiles r (c.regionNext r x))
  · exact Classical.choose_spec (c.exists_regionSite d profiles r x)

private noncomputable def regionEnd (r : c.KeptRegion) (x : c.CornersAt r) :
    End comparison (c.regionFactor d r) :=
  Classical.choose (c.exists_regionEnd d profiles allowed r x)

private theorem regionEnd_joins (r : c.KeptRegion) (x : c.CornersAt r) :
    (c.regionEnd d profiles allowed r x).finish =
      (c.regionEnd d profiles allowed r ((c.regionNext r).symm x)).start := by
  let prev := (c.regionNext r).symm x
  have finish : (c.regionEnd d profiles allowed r x).finish = c.regionSite d profiles r x :=
    (Classical.choose_spec (c.exists_regionEnd d profiles allowed r x)).2.1
  have start : (c.regionEnd d profiles allowed r prev).start =
      c.regionSite d profiles r (c.regionNext r prev) :=
    (Classical.choose_spec (c.exists_regionEnd d profiles allowed r prev)).1
  change (c.regionEnd d profiles allowed r x).finish = (c.regionEnd d profiles allowed r prev).start
  rw [finish, start]
  exact congrArg (c.regionSite d profiles r) ((c.regionNext r).apply_symm_apply x).symm

private theorem regionEnd_charge (r : c.KeptRegion) (x : c.CornersAt r) :
    (c.regionEnd d profiles allowed r x).charge =
      (exponent (d.turnCorner (c.regionNext r x).val.val).1
        (d.turnCorner (c.regionNext r x).val.val).2 : ZMod 5) := by
  have start : (c.regionEnd d profiles allowed r x).start =
      c.regionSite d profiles r (c.regionNext r x) :=
    (Classical.choose_spec (c.exists_regionEnd d profiles allowed r x)).1
  have loc : corner comparison (c.regionFactor d r)
      (c.regionSite d profiles r (c.regionNext r x)) = d.turnCorner (c.regionNext r x).val.val :=
    Classical.choose_spec (c.exists_regionSite d profiles r (c.regionNext r x))
  simp only [End.charge, graph_residue, start, loc]

include d in
private theorem readOrder_positions (r : c.KeptRegion) :
    ((c.readOrder r).map Subtype.val).Perm (c.keptCorners r) :=
  ((c.readOrder_cover d r).map Subtype.val).trans (c.cornersAt_cover r)

/-- Read the retained region with its actual corners and with the
finite ends in the boundary order. -/
noncomputable def labelledRegion (r : c.KeptRegion) : LabelledRegion comparison := by
  let ends := (c.readOrder r).map (c.regionEnd d profiles allowed r)
  have length : ends.length = (c.keptCorners r).length := by
    simpa only [ends, List.length_map] using (c.readOrder_positions d r).length_eq
  refine ⟨c.regionFactor d r, c.keptRegionChi r, ends, c.keptRegionChi_le_one r,
    length.symm ▸ c.keptCorners_degree d r, fun disk => length.symm ▸ c.keptDisk_degree d r disk, ?_⟩
  intro disk _
  obtain ⟨base,size,closed,order⟩ := c.readOrder_cycle r disk
  refine ⟨(c.regionEnd d profiles allowed r base).start, ?_, ?_⟩
  · simpa only [ends, order, List.map_map, Function.comp_def] using
      Chain.cyclic ((c.regionNext r).symm) (c.regionEnd d profiles allowed r)
        (c.regionEnd_joins d profiles allowed r) base size closed
  · have perm := (c.map_regionNext_cover d r).map (fun x : Subtype keep =>
      (exponent (d.turnCorner x.val).1 (d.turnCorner x.val).2 : ZMod 5))
    have same := perm.sum_eq.trans (c.keptCorners_charge d r)
    simpa only [ends, List.map_map, Function.comp_def, c.regionEnd_charge d profiles allowed r] using same

private theorem labelledRegion_weights (r : c.KeptRegion) :
    (c.labelledRegion d profiles allowed r).weights.Perm
      ((c.keptCorners r).map (c.bandEndWeight d comparison)) := by
  have eq (x : c.CornersAt r) : (c.regionEnd d profiles allowed r x).weight =
      c.bandEndWeight d comparison x.val :=
    (Classical.choose_spec (c.exists_regionEnd d profiles allowed r x)).2.2
  simpa only [LabelledRegion.weights,labelledRegion,List.map_map,Function.comp_def,eq] using
    (c.readOrder_positions d r).map (c.bandEndWeight d comparison)

private theorem all_region_weights :
    (((occurrences c.KeptRegion).map (c.labelledRegion d profiles allowed)).flatMap
      LabelledRegion.weights).Perm
        ((occurrences (Subtype keep)).map (c.bandEndWeight d comparison)) := by
  rw [List.flatMap_map]
  have ledger := (c.keptCorners_cover.map (c.bandEndWeight d comparison))
  rw [List.map_flatMap] at ledger
  refine (List.Perm.flatMap_left _ ?_).trans ledger
  intro r _
  exact c.labelledRegion_weights d profiles allowed r

private theorem profileSlots_split :
    ((List.finRange (s.faces.length+2)).flatMap (fun i =>
      profileSlots comparison (boundaryProfile s d.first d.second i))) =
        profileSlots comparison d.first ++ profileSlots comparison d.second ++
          s.faces.flatMap (fun f => rowSlots comparison (markRow f.2)) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map,
    List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  have tail : ((List.finRange s.faces.length).flatMap fun j =>
      profileSlots comparison (boundaryProfile s d.first d.second j.succ.succ)) =
        s.faces.flatMap (fun f => rowSlots comparison (markRow f.2)) := by
    have eq (j : Fin s.faces.length) :
        boundaryProfile s d.first d.second j.succ.succ = (markRow s.faces[j].2,1) := by
      simp [boundaryProfile, Fin.val_succ]
    simp only [eq, profileSlots, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    change ((List.finRange s.faces.length).flatMap fun j =>
      rowSlots comparison (markRow (s.faces[j.val]'j.isLt).2)) = _
    simpa only [List.flatMap_map, Function.comp_def] using
      congrArg (List.flatMap (fun f => rowSlots comparison (markRow f.2)))
        (List.map_getElem_finRange s.faces)
  change profileSlots comparison d.first ++
    (profileSlots comparison d.second ++ ((List.finRange s.faces.length).flatMap fun j =>
      profileSlots comparison (boundaryProfile s d.first d.second j.succ.succ))) = _
  rw [tail, List.append_assoc]

/-- Assemble the weighted diagram from its actual compressed band and
region occurrences. An orbit without ends may contribute only zero
boundary weights. -/
noncomputable def diagram_of_weighted_bands
    (unreadZero : ∀ x : c.FactorSite, ¬ Hits
      (SelectedBands.walk c.factorRotation c.factorPairs c.digonSelection)
      (BivalentSelection.Keep c.digonSelection)
      (orbitRep (SelectedBands.walk c.factorRotation c.factorPairs c.digonSelection) x) →
      c.turnWeight d comparison x = 0)
    {special : List ℤ}
    (boundary : profileSlots comparison d.first ++ profileSlots comparison d.second = special) :
    Diagram comparison (s.faces.map (fun f => markRow f.2)) special := by
  refine ⟨c.selectedBands d, (occurrences c.KeptRegion).map (c.labelledRegion d profiles allowed),
    ?_, (c.all_region_weights d profiles allowed).trans (c.selectedBands_ends d comparison).symm,
    ?_, ?_⟩
  · intro f member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
    exact decide_eq_true a.2.isLt
  · have weights := c.turnWeights_cover d comparison profiles
    rw [profileSlots_split, boundary] at weights
    exact (c.selectedBands_nonzero_slots d comparison unreadZero).trans
      (by simpa only [nonzeroSlots, List.flatMap_map, Function.comp_def] using weights.filter (· != 0))
  · simpa only [c.selectedBands_length, List.length_map, List.map_map, Function.comp_def,
      labelledRegion] using c.keptRegion_euler_lower d

noncomputable def diagram_of_bands (hits : c.NoClosedBands) {special : List ℤ}
    (boundary : profileSlots comparison d.first ++ profileSlots comparison d.second = special) :
    Diagram comparison (s.faces.map (fun f => markRow f.2)) special :=
  c.diagram_of_weighted_bands d profiles allowed (fun x missed => (missed (hits x)).elim) boundary

/-- The empty second boundary leaves the assembled disk with one
more unit of Euler characteristic than the annular bound. -/
theorem diagram_of_bands_disk_euler (hits : c.NoClosedBands) {special : List ℤ}
    (boundary : profileSlots comparison d.first ++ profileSlots comparison d.second = special)
    (empty : q = []) :
    let diagram := c.diagram_of_bands d profiles allowed hits boundary
    (diagram.bands.length : ℤ) + 1 - (s.faces.length : ℤ) ≤
      (diagram.regions.map LabelledRegion.chi).sum := by
  change ((c.selectedBands d).length : ℤ) + 1 - (s.faces.length : ℤ) ≤
    (((occurrences c.KeptRegion).map (c.labelledRegion d profiles allowed)).map LabelledRegion.chi).sum
  simpa only [c.selectedBands_length, List.map_map, Function.comp_def,
    labelledRegion] using c.keptRegion_euler_lower_disk d empty

#print axioms labelledRegion
#print axioms diagram_of_bands

end AK3.SSeven.QfLongAnnularFactor.Chart
