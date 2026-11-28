import AK3QfLongAnnularSelectedRegions
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureDiagram (occurrences occurrences_nodup mem_occurrences)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "face" => QfLongCancellation.faces turns es
local notation "keep" => BivalentSelection.Keep c.digonSelection
local notation "faceNext" => prune face keep

private theorem faceNext_val (x : Subtype keep) : (faceNext x).val = face x.val := by
  have first : First face keep x.val 1 :=
    ⟨by decide,by simpa only [pow_one] using
      (SelectedBands.stop_face_iff turns es c.digonSelection x.val).mpr x.property,
      fun j pos bound => by omega⟩
  rw [prune_spec,first_length_unique _ (len_spec _ _ x) first,pow_one]

abbrev CornersAt (r : c.KeptRegion) := {x : Subtype keep // c.keptRegionAt x = r}

noncomputable def regionNext (r : c.KeptRegion) : Perm (c.CornersAt r) :=
  Equiv.subtypeEquiv faceNext (fun x => by
    have same : c.keptRegionAt x = c.keptRegionAt (faceNext x) := by
      apply Subtype.ext
      change c.cutRegionAt x.val.val = c.cutRegionAt (faceNext x).val.val
      rw [faceNext_val]
      exact c.faceRegion_step x.val
    rw [← same])

theorem regionNext_val (r : c.KeptRegion) (u : c.CornersAt r) :
    ((c.regionNext r u).val).val = face u.val.val :=
  faceNext_val c u.val

private noncomputable def firstCorner (r : c.KeptRegion) : c.CornersAt r :=
  ⟨Classical.choose r.property,Subtype.ext (Classical.choose_spec r.property)⟩

private theorem disk_same_cycle (r : c.KeptRegion) (disk : c.keptRegionChi r = 1)
    (u v : c.CornersAt r) : (c.regionNext r).SameCycle u v := by
  have same : (face).SameCycle u.val.val v.val.val :=
    c.singleLoop_of_chi r disk u.val u.property v.val.val
      (congrArg Subtype.val (v.property.trans u.property.symm))
  obtain ⟨k,_,hit⟩ := same.exists_pow_eq'
  have follows (j : ℕ) : (((c.regionNext r)^j) u).val.val = (face^j) u.val.val := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,regionNext_val,ih]
  refine ⟨k,?_⟩
  rw [zpow_natCast]
  exact Subtype.ext (Subtype.ext ((follows k).trans hit))

private theorem disk_moving (d : BoundaryData c) (r : c.KeptRegion) (disk : c.keptRegionChi r = 1)
    (u : c.CornersAt r) : (c.regionNext r).symm u ≠ u := by
  intro fixed
  have fwd : c.regionNext r u = u :=
    (congrArg (c.regionNext r) fixed).symm.trans ((c.regionNext r).apply_symm_apply u)
  obtain ⟨v,ne,same⟩ := c.region_has_other_corner d u.val.val
  let v' : Subtype keep := ⟨v,c.kept_region same u.val.property⟩
  let v'' : c.CornersAt r := ⟨v',Subtype.ext (same.trans (congrArg Subtype.val u.property))⟩
  obtain ⟨k,_,reach⟩ := (disk_same_cycle c r disk u v'').exists_pow_eq'
  have loc := (Perm.pow_apply_eq_self_of_apply_eq_self fwd k).symm.trans reach
  exact ne (congrArg (fun o : c.CornersAt r => o.val.val) loc.symm)

/-- On a disk the corners are listed in reverse face order, so a band
end's forward successor supplies the start of the next step. -/
noncomputable def readOrder (r : c.KeptRegion) : List (c.CornersAt r) := by
  classical
  let : Fintype (c.CornersAt r) := Fintype.ofFinite _
  exact if c.keptRegionChi r = 1 then
    Perm.toList (c.regionNext r).symm (firstCorner c r) else occurrences _

theorem readOrder_disk (r : c.KeptRegion) (disk : c.keptRegionChi r = 1)
    [Fintype (c.CornersAt r)] [DecidableEq (c.CornersAt r)] :
    readOrder c r = Perm.toList (c.regionNext r).symm (firstCorner c r) := by
  unfold readOrder
  rw [ite_eq_left disk]
  congr <;> apply Subsingleton.elim

/-- A retained disk is traversed by a complete orbit of the reverse
boundary permutation. -/
theorem readOrder_cycle (r : c.KeptRegion) (disk : c.keptRegionChi r = 1) :
    ∃ (base : c.CornersAt r) (size : ℕ),
      ((((c.regionNext r).symm : c.CornersAt r → c.CornersAt r)^[size]) base = base) ∧
      c.readOrder r =
        (List.range size).map (fun j =>
          (((c.regionNext r).symm : c.CornersAt r → c.CornersAt r)^[j]) base) := by
  classical
  let : Fintype (c.CornersAt r) := Fintype.ofFinite _
  let base := firstCorner c r
  let back : Perm (c.CornersAt r) := (c.regionNext r).symm
  let size := (back.cycleOf base).support.card
  have travel (j : ℕ) : (back^[j]) base = (back^j) base := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', Perm.mul_apply]
  refine ⟨base,size,?_,?_⟩
  · change (back^[size]) base = base
    rw [travel,← Perm.pow_mod_card_support_cycleOf_self_apply,Nat.mod_self,pow_zero,Perm.one_apply]
  · rw [c.readOrder_disk r disk]
    change back.toList base = (List.range size).map (fun j => (back^[j]) base)
    apply List.ext_getElem
    · simp [size]
    · intro j _ _
      rw [Perm.getElem_toList,List.getElem_map,List.getElem_range,travel]

theorem readOrder_cover (d : BoundaryData c) (r : c.KeptRegion) :
    (readOrder c r).Perm (occurrences (c.CornersAt r)) := by
  classical
  let : Fintype (c.CornersAt r) := Fintype.ofFinite _
  by_cases disk : c.keptRegionChi r = 1
  · rw [readOrder_disk c r disk]
    refine (List.perm_ext_iff_of_nodup (Perm.nodup_toList _ _) (occurrences_nodup _)).mpr ?_
    intro u
    refine iff_of_true (Perm.mem_toList_iff.mpr ⟨(disk_same_cycle c r disk _ _).inv,?_⟩)
      (mem_occurrences u)
    exact Perm.mem_support.mpr (disk_moving c d r disk _)
  · unfold readOrder
    rw [ite_eq_right disk]

theorem cornersAt_cover (r : c.KeptRegion) :
    ((occurrences (c.CornersAt r)).map Subtype.val).Perm (c.keptCorners r) := by
  have nd := (occurrences_nodup (c.CornersAt r)).map Subtype.val_injective
  have keptNd : (c.keptCorners r).Nodup := (occurrences_nodup _).filter _
  apply (List.perm_ext_iff_of_nodup nd keptNd).mpr
  intro x
  rw [c.mem_keptCorners]
  constructor
  · intro member
    obtain ⟨u,_,eq⟩ := List.mem_map.mp member
    exact eq ▸ u.property
  · intro region
    exact List.mem_map.mpr ⟨⟨x,region⟩,mem_occurrences _,rfl⟩

theorem map_regionNext_cover (d : BoundaryData c) (r : c.KeptRegion) :
    ((readOrder c r).map (fun x => (c.regionNext r x).val)).Perm (c.keptCorners r) := by
  have order := (readOrder_cover c d r).map (c.regionNext r)
  have perm : ((occurrences (c.CornersAt r)).map (c.regionNext r)).Perm (occurrences (c.CornersAt r)) := by
    apply (List.perm_ext_iff_of_nodup ((occurrences_nodup _).map (c.regionNext r).injective)
      (occurrences_nodup _)).mpr
    intro x
    exact iff_of_true (List.mem_map.mpr ⟨(c.regionNext r).symm x,mem_occurrences _,(c.regionNext r).apply_symm_apply _⟩)
      (mem_occurrences x)
  simpa only [List.map_map,Function.comp_def] using ((order.trans perm).map Subtype.val).trans (cornersAt_cover c r)

#print axioms map_regionNext_cover

end AK3.SSeven.QfLongAnnularFactor.Chart
