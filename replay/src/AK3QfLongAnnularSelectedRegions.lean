import AK3QfLongAnnularCut
import AK3QfLongCancellationSelectedBands
import AK3QfLongCurvatureOccurrences

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongAnnularCertificate (exponent exponent_charge_ne_zero)
open QfLongCurvatureDiagram (occurrences occurrences_nodup mem_occurrences)
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "turns" => c.factorRotation
local notation "es" => c.factorPairs
local notation "face" => QfLongCancellation.faces turns es

/-- The actual coefficient region of a single boundary loop. -/
def SingleLoop (x : c.FactorSite) : Prop :=
  ∀ y : c.FactorSite, c.cutRegionAt y.val = c.cutRegionAt x.val → (face).SameCycle x y

/-- Suppress only a degree-two region with a single boundary loop. -/
def digonSelection : BivalentSelection face where
  remove x := face (face x) = x ∧ face x ≠ x ∧ c.SingleLoop x
  closed x h := by
    refine ⟨congrArg face h.1,fun eq => h.2.1 ((face).injective eq),?_⟩
    intro y same
    have across : (face).SameCycle x (face x) := ⟨1,by simp⟩
    exact across.symm.trans (h.2.2 y (same.trans (c.faceRegion_step x).symm))
  twice _ h := h.1
  ne _ h := h.2.1

local notation "keep" => BivalentSelection.Keep c.digonSelection

theorem removed_region {x y : c.FactorSite}
    (same : c.cutRegionAt y.val = c.cutRegionAt x.val) (gone : c.digonSelection.remove x) :
    c.digonSelection.remove y := by
  have on : (face).SameCycle x y := gone.2.2 y same
  have eq := same_from_step (f := c.digonSelection.remove)
    (fun z => propext (c.digonSelection.remove_step z).symm) on
  exact eq ▸ gone

theorem kept_region {x y : c.FactorSite}
    (same : c.cutRegionAt y.val = c.cutRegionAt x.val) (stays : keep x) :
    keep y := fun gone => stays (c.removed_region same.symm gone)

theorem digon_charge (d : BoundaryData c) (x : c.FactorSite) (gone : c.digonSelection.remove x) :
    (exponent (d.turnCorner x).1 (d.turnCorner x).2 : ZMod 5) +
    (exponent (d.turnCorner (face x)).1 (d.turnCorner (face x)).2 : ZMod 5) = 0 :=
  c.bivalent_exponents d x gone.1 gone.2.1 gone.2.2

/-- Every actual region with a turn has at least two distinct corners.
In particular this also excludes a one-corner region with holes. -/
theorem region_has_other_corner (d : BoundaryData c) (x : c.FactorSite) :
    ∃ y : c.FactorSite, y ≠ x ∧ c.cutRegionAt y.val = c.cutRegionAt x.val := by
  classical
  let : Fintype c.FactorSite := Fintype.ofFinite _
  by_contra! alone
  let charge (y : c.FactorSite) : ZMod 5 :=
    @ite (ZMod 5) (c.cutRegionAt y.val = c.cutRegionAt x.val)
      (Classical.propDecidable _) (exponent (d.turnCorner y).1 (d.turnCorner y).2) 0
  have zero : (Finset.univ.sum charge) = 0 := c.cutRegion_exponents d x.val
  have only : (Finset.univ.sum charge) = charge x := by
    apply Finset.sum_eq_single x
    · intro y _ diff
      have outside : c.cutRegionAt y.val ≠ c.cutRegionAt x.val := alone y diff
      exact ite_eq_right outside
    · simp
  rw [only] at zero
  exact exponent_charge_ne_zero _ _ (by simpa [charge] using zero)

abbrev KeptRegion :=
  {r : c.CutRegion // ∃ x : Subtype keep, c.cutRegionAt x.val.val = r}

noncomputable def keptRegionAt (x : Subtype keep) : c.KeptRegion :=
  ⟨c.cutRegionAt x.val.val,⟨x,rfl⟩⟩

private noncomputable def occurrencesAt {D R : Type} [Finite D] (f : D → R) (r : R) : List D :=
  (occurrences D).filter (fun x => @decide (f x = r) (Classical.propDecidable _))

private theorem mem_occurrencesAt {D R : Type} [Finite D] (f : D → R) (r : R) (x : D) :
    x ∈ occurrencesAt f r ↔ f x = r := by
  simp only [occurrencesAt,List.mem_filter,decide_eq_true_eq,mem_occurrences,true_and]

private theorem occurrencesAt_cover {D R : Type} [Finite D] [Finite R] (f : D → R) :
    ((occurrences R).flatMap (occurrencesAt f)).Perm (occurrences D) := by
  have nodup : ((occurrences R).flatMap (occurrencesAt f)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => (occurrences_nodup D).filter _,?_⟩
    apply (occurrences_nodup R).imp_of_mem
    intro r s _ _ diff
    change List.Disjoint (occurrencesAt f r) (occurrencesAt f s)
    rw [List.disjoint_left]
    exact fun x h k => diff (((mem_occurrencesAt f r x).mp h).symm.trans
      ((mem_occurrencesAt f s x).mp k))
  refine (List.perm_ext_iff_of_nodup nodup (occurrences_nodup _)).mpr ?_
  intro x
  constructor
  · exact fun _ => mem_occurrences x
  · intro _
    exact List.mem_flatMap.mpr ⟨f x,mem_occurrences _,(mem_occurrencesAt _ _ _).mpr rfl⟩

noncomputable def keptCorners (r : c.KeptRegion) : List (Subtype keep) :=
  occurrencesAt c.keptRegionAt r

theorem mem_keptCorners (r : c.KeptRegion) (x : Subtype keep) :
    x ∈ c.keptCorners r ↔ c.keptRegionAt x = r :=
  mem_occurrencesAt _ _ _

theorem keptCorners_cover :
    ((occurrences c.KeptRegion).flatMap c.keptCorners).Perm (occurrences (Subtype keep)) :=
  occurrencesAt_cover c.keptRegionAt

/-- A retained region keeps all of its own corners. Its original
coefficient equation therefore transfers directly to the corner ledger. -/
theorem keptCorners_charge (d : BoundaryData c) (r : c.KeptRegion) :
    ((c.keptCorners r).map (fun x =>
      (exponent (d.turnCorner x.val).1 (d.turnCorner x.val).2 : ZMod 5))).sum = 0 := by
  classical
  obtain ⟨x,hx⟩ := r.property
  let mass (y : c.FactorSite) : ZMod 5 :=
    (exponent (d.turnCorner y).1 (d.turnCorner y).2 : ZMod 5)
  let loc (y : c.FactorSite) := c.cutRegionAt y.val = c.cutRegionAt x.val.val
  have exactCorners : ((c.keptCorners r).map Subtype.val).Perm
      ((occurrences c.FactorSite).filter (fun y =>
        @decide (loc y) (Classical.propDecidable _))) := by
    apply (List.perm_ext_iff_of_nodup
      ((List.Nodup.filter _ (occurrences_nodup _)).map Subtype.val_injective)
      ((occurrences_nodup _).filter _)).mpr
    intro y
    simp only [List.mem_map,List.mem_filter,mem_occurrences,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨u,here,rfl⟩
      exact (congrArg Subtype.val here).trans hx.symm
    · intro near
      let u : Subtype keep := ⟨y,c.kept_region near x.property⟩
      exact ⟨u,Subtype.ext (near.trans hx),rfl⟩
  let : Fintype c.FactorSite := Fintype.ofFinite _
  let weighted (y : c.FactorSite) : ZMod 5 :=
    @ite (ZMod 5) (loc y) (Classical.propDecidable _) (mass y) 0
  have eq (l : List c.FactorSite) :
      ((l.filter (fun y => @decide (loc y) (Classical.propDecidable _))).map mass).sum =
        (l.map weighted).sum := by
    induction l with
    | nil => rfl
    | cons y tail ih =>
      by_cases inside : loc y <;> simp [weighted,inside,ih]
  have sums := (exactCorners.map mass).sum_eq
  rw [List.map_map,eq] at sums
  change ((c.keptCorners r).map (mass ∘ Subtype.val)).sum = _
  rw [sums]
  unfold occurrences Finset.toList
  rw [Multiset.sum_map_toList]
  exact c.cutRegion_exponents d x.val.val

theorem keptCorners_degree (d : BoundaryData c) (r : c.KeptRegion) :
    2 ≤ (c.keptCorners r).length := by
  obtain ⟨x,hx⟩ := r.property
  obtain ⟨y,ne,same⟩ := c.region_has_other_corner d x.val
  let y' : Subtype keep := ⟨y,c.kept_region same x.property⟩
  have mx : x ∈ c.keptCorners r := (c.mem_keptCorners _ _).mpr (Subtype.ext hx)
  have my : y' ∈ c.keptCorners r := (c.mem_keptCorners _ _).mpr (Subtype.ext (same.trans hx))
  cases len : c.keptCorners r with
  | nil => simp [len] at mx
  | cons v tail =>
    cases tail with
    | nil =>
      rw [len,List.mem_singleton] at mx my
      exact (ne (congrArg Subtype.val (my.trans mx.symm))).elim
    | cons w tail => simp

/-- A retained loop has the same actual region at all its corners. -/
noncomputable def keptLoopRegion : Orbits (prune face keep) → c.KeptRegion :=
  Quotient.lift c.keptRegionAt (fun x y same =>
    Subtype.ext (same_from_step c.faceRegion_step ((project_same face keep x y).mp same)))

theorem keptLoopRegion_surjective : Function.Surjective c.keptLoopRegion := by
  intro r
  obtain ⟨x,hx⟩ := r.property
  exact ⟨orbitRep (prune face keep) x,Subtype.ext hx⟩

/-- Occurrences of the boundary loops meeting a retained region. -/
noncomputable def keptLoops (r : c.KeptRegion) : List (Orbits (prune face keep)) :=
  occurrencesAt c.keptLoopRegion r

theorem mem_keptLoops (r : c.KeptRegion) (l : Orbits (prune face keep)) :
    l ∈ c.keptLoops r ↔ c.keptLoopRegion l = r :=
  mem_occurrencesAt _ _ _

theorem keptLoops_cover :
    ((occurrences c.KeptRegion).flatMap c.keptLoops).Perm (occurrences (Orbits (prune face keep))) :=
  occurrencesAt_cover c.keptLoopRegion

theorem keptLoops_ne_nil (r : c.KeptRegion) : c.keptLoops r ≠ [] := by
  obtain ⟨l,eq⟩ := c.keptLoopRegion_surjective r
  have member := (c.mem_keptLoops r l).mpr eq
  intro empty
  simp [empty] at member

/-- Euler characteristic of a planar region with these boundary loops. -/
noncomputable def keptRegionChi (r : c.KeptRegion) : ℤ := 2 - (c.keptLoops r).length

theorem keptRegionChi_le_one (r : c.KeptRegion) : c.keptRegionChi r ≤ 1 := by
  have pos := List.length_pos_of_ne_nil (c.keptLoops_ne_nil r)
  unfold keptRegionChi
  omega

theorem singleLoop_of_chi (r : c.KeptRegion) (disk : c.keptRegionChi r = 1)
    (x : Subtype keep) (hx : c.keptRegionAt x = r) : c.SingleLoop x.val := by
  have len : (c.keptLoops r).length = 1 := by
    unfold keptRegionChi at disk
    omega
  obtain ⟨o,ho⟩ : ∃ o, c.keptLoops r = [o] := by
    cases listing : c.keptLoops r with
    | nil => simp [listing] at len
    | cons l tail =>
      have : tail = [] := List.length_eq_zero_iff.mp (by simpa [listing] using len)
      exact ⟨l,by rw [this]⟩
  intro y same
  let y' : Subtype keep := ⟨y,c.kept_region same x.property⟩
  let rot := prune face keep
  have a : orbitRep rot x ∈ c.keptLoops r := (c.mem_keptLoops _ _).mpr hx
  have b : orbitRep rot y' ∈ c.keptLoops r := (c.mem_keptLoops _ _).mpr
    (Subtype.ext (same.trans (congrArg Subtype.val hx)))
  rw [ho,List.mem_singleton] at a b
  exact (project_same face keep _ _).mp (Quotient.exact (a.trans b.symm))

theorem keptDisk_degree (d : BoundaryData c) (r : c.KeptRegion)
    (disk : c.keptRegionChi r = 1) : 3 ≤ (c.keptCorners r).length := by
  by_contra! small
  have len : (c.keptCorners r).length = 2 := by
    have := c.keptCorners_degree d r
    omega
  obtain ⟨x,y,listing⟩ := List.length_eq_two.mp len
  have different : x ≠ y := by
    have h : (c.keptCorners r).Nodup := (occurrences_nodup _).filter _
    rw [listing] at h
    simpa using h
  have hx : c.keptRegionAt x = r := (c.mem_keptCorners _ _).mp (by simp [listing])
  have hy : c.keptRegionAt y = r := (c.mem_keptCorners _ _).mp (by simp [listing])
  have single := c.singleLoop_of_chi r disk x hx
  have step (z : Subtype keep) (h : c.keptRegionAt z = r) : face z.val = x.val ∨ face z.val = y.val := by
    let next : Subtype keep := ⟨face z.val,(SelectedBands.stop_face_iff turns es c.digonSelection z.val).mpr z.property⟩
    have nextAt : c.keptRegionAt next = r := Subtype.ext
      ((c.faceRegion_step z.val).symm.trans (congrArg Subtype.val h))
    have mem := (c.mem_keptCorners r next).mpr nextAt
    rw [listing] at mem
    exact (by simpa using mem : next = x ∨ next = y).imp (congrArg Subtype.val) (congrArg Subtype.val)
  have nonfixed : face x.val ≠ x.val := by
    intro fixed
    have hit := single y.val (congrArg Subtype.val (hy.trans hx.symm))
    obtain ⟨k,_,reach⟩ := hit.exists_pow_eq'
    exact different (Subtype.ext ((Perm.pow_apply_eq_self_of_apply_eq_self fixed k).symm.trans reach))
  have xy : face x.val = y.val := (step x hx).resolve_left nonfixed
  have yx : face y.val = x.val := (step y hy).resolve_right
    (fun fixed => different (Subtype.ext ((face).injective (xy.trans fixed.symm))))
  exact x.property ⟨(congrArg (fun z => face z) xy).trans yx,nonfixed,single⟩

#print axioms keptCorners_cover
#print axioms keptCorners_charge
#print axioms keptDisk_degree

end AK3.SSeven.QfLongAnnularFactor.Chart
