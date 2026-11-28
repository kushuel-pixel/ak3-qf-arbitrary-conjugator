import AK3QfLongAnnularCertificate

namespace AK3.SSeven.QfLongAnnularDiagram

open QfLongAnnularCertificate
open QfLongCurvatureWalks (Walk)
open QfLongEndpointCurvature (Region RegionBound no_weighted_sphere_of_euler_lower)

set_option autoImplicit false

structure End (comparison factorU : Bool) where
  start : Site comparison
  finish : Site comparison
  length : ℕ
  allowed : length ∈ lengths comparison (corner comparison factorU start).1
    (corner comparison factorU finish).1 (startsAfter (corner comparison factorU start))
    (corner comparison factorU finish).2

def End.weight {comparison factorU : Bool} (e : End comparison factorU) : ℤ :=
  endWeight comparison (corner comparison factorU e.start).1
    (corner comparison factorU e.finish).1 (startsAfter (corner comparison factorU e.start))
    (corner comparison factorU e.finish).2 e.length

def End.charge {comparison factorU : Bool} (e : End comparison factorU) : ZMod 5 :=
  (graph comparison factorU).residue e.start

theorem End.weight_le {comparison factorU : Bool} (e : End comparison factorU) :
    e.weight ≤ (graph comparison factorU).weight e.start e.finish :=
  allowed_end_le comparison factorU e.start e.finish e.allowed

/-- Convert a band from the cyclic boundary coordinates to a finite end.
For a zero-weight band between P profiles the representative keeps the
same corners and weight even when its stored length is one. -/
theorem End.of_matched_band {comparison factorU : Bool} (u v : Site comparison) {k : ℕ}
    (positive : 0 < k)
    (admitted : alignment comparison (corner comparison factorU u).1
      (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
      (corner comparison factorU v).2 = true)
    (direction : factor (corner comparison factorU u).1 (startsAfter (corner comparison factorU u)) ≠
      factor (corner comparison factorU v).1 (corner comparison factorU v).2)
    (left : isP (corner comparison factorU u).1 = false →
      k ≤ rowSize (corner comparison factorU u).1)
    (right : isP (corner comparison factorU v).1 = false →
      k ≤ rowSize (corner comparison factorU v).1)
    (interior : ∀ h < k-1, opposite (corner comparison factorU u).1
      (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
      (corner comparison factorU v).2 h = true)
    (separate : disjoint (corner comparison factorU u).1
      (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
      (corner comparison factorU v).2 k = true) :
    ∃ e : End comparison factorU, e.start = u ∧ e.finish = v ∧
      e.weight = endWeight comparison (corner comparison factorU u).1
        (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
        (corner comparison factorU v).2 k := by
  let f := (corner comparison factorU u).1
  let g := (corner comparison factorU v).1
  let i := startsAfter (corner comparison factorU u)
  let j := (corner comparison factorU v).2
  change alignment comparison f g i j = true at admitted
  change ∃ e : End comparison factorU, e.start = u ∧ e.finish = v ∧
    e.weight = endWeight comparison f g i j k
  by_cases special : (!comparison && isP f && isP g) = true
  · have parts := special
    simp only [Bool.and_eq_true] at parts
    obtain ⟨⟨mode, first⟩, second⟩ := parts
    have cmp : comparison = false := by cases comparison <;> simp_all
    have one : 1 ∈ lengths comparison f g i j := by simp [lengths, admitted, special]
    refine ⟨⟨u,v,1,one⟩, rfl, rfl, ?_⟩
    change endWeight comparison f g i j 1 = endWeight comparison f g i j k
    rw [cmp, centralizer_p_weight first second, centralizer_p_weight first second]
  · have ordinary : (!comparison && isP f && isP g) = false := Bool.eq_false_iff.mpr special
    have bounded : k ≤ min (cap f) (cap g) := by
      have period (anyP : isP f = true ∨ isP g = true) : k ≤ 4 := by
        apply periodic_length_le_of_positions (f := f) (g := g) (i := i) (j := j) _ direction interior
        cases hp : isP f <;> cases hq : isP g
        · simp [hp, hq] at anyP
        · simp [periodicPair, hp, hq]
        · simp [periodicPair, hp, hq]
        · have cmp : comparison = true := by
            cases comparison <;> simp_all
          have equal : f = g := by
            by_contra different
            simp [alignment, cmp, hp, hq, different] at admitted
          simp [periodicPair, hq, equal]
      apply le_min
      · cases h : isP f
        · simpa [cap, h] using left h
        · simpa [cap, h] using period (Or.inl h)
      · cases h : isP g
        · simpa [cap, h] using right h
        · simpa [cap, h] using period (Or.inr h)
    exact ⟨⟨u,v,k,interval_mem admitted ordinary positive bounded interior separate⟩, rfl, rfl, rfl⟩

inductive Chain (comparison factorU : Bool) :
    Site comparison → Site comparison → List (End comparison factorU) → Prop where
  | nil (a : Site comparison) : Chain comparison factorU a a []
  | snoc {a : Site comparison} {prior : List (End comparison factorU)} {e : End comparison factorU}
      (chain : Chain comparison factorU a e.start prior) :
      Chain comparison factorU a e.finish (prior ++ [e])

theorem Chain.walk {comparison factorU : Bool} {u v : Site comparison}
    {es : List (End comparison factorU)} (h : Chain comparison factorU u v es) :
    Walk (graph comparison factorU) es.length u v
      (es.map End.charge).sum (es.map End.weight).sum := by
  induction h with
  | nil => exact .nil _
  | @snoc _ e _ ih =>
    simpa only [List.length_append, List.length_singleton, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton, End.charge] using
      Walk.snoc ih e.weight_le

structure LabelledRegion (comparison : Bool) where
  factorU : Bool
  chi : ℤ
  ends : List (End comparison factorU)
  planar : chi ≤ 1
  degree : 2 ≤ ends.length
  suppressed : chi = 1 → 3 ≤ ends.length
  smallDisc : chi = 1 → ends.length ≤ 5 →
    ∃ a, Chain comparison factorU a a ends ∧ (ends.map End.charge).sum = 0

def LabelledRegion.weights {comparison : Bool} (r : LabelledRegion comparison) : List ℤ :=
  r.ends.map End.weight

def LabelledRegion.region {comparison : Bool} (r : LabelledRegion comparison) : Region :=
  ⟨r.chi, r.weights⟩

theorem LabelledRegion.bounded {comparison : Bool} (r : LabelledRegion comparison) :
    RegionBound (scale comparison) r.region := by
  refine ⟨r.planar, ?_, ?_, ?_⟩
  · simpa [LabelledRegion.region, LabelledRegion.weights, Region.degree] using r.degree
  · intro w mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    have localBound := checked_ends comparison r.factorU e.start e.finish
    have edge := e.weight_le
    omega
  · intro disk small
    have hs : r.ends.length ≤ 5 := by
      simpa [LabelledRegion.region, LabelledRegion.weights, Region.degree] using small
    obtain ⟨a, closed, charge⟩ := r.smallDisc disk hs
    have walk := closed.walk
    rw [charge] at walk
    have bound := checked_walks comparison r.factorU (r.suppressed disk) hs walk
    simpa [LabelledRegion.region, LabelledRegion.weights, Region.degree] using bound

structure Side where
  row : Row
  start : ℕ
  length : ℕ

def Side.slots (comparison : Bool) (s : Side) : List ℤ :=
  sideWeights comparison s.row s.start s.length

structure Band where
  first : Side
  second : Side

def Band.slots (comparison : Bool) (b : Band) : List ℤ :=
  b.first.slots comparison ++ b.second.slots comparison

def Band.ends (comparison : Bool) (b : Band) : List ℤ :=
  [leftEnd comparison b.first.row b.first.start b.first.length +
    rightEnd comparison b.second.row b.second.start b.second.length,
   rightEnd comparison b.first.row b.first.start b.first.length +
    leftEnd comparison b.second.row b.second.start b.second.length]

theorem Band.mass (comparison : Bool) (b : Band) :
    (b.ends comparison).sum = (b.slots comparison).sum := by
  have first := endpoints_add comparison b.first.row b.first.start b.first.length
  have second := endpoints_add comparison b.second.row b.second.start b.second.length
  simp only [ends, slots, Side.slots, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  omega

def rowSlots (comparison : Bool) (f : Row) : List ℤ := (masses comparison f).toList

def centralizerSlots : List ℤ := rowSlots false 14 ++ rowSlots false 15

def comparisonSlots (f : Row) (n : ℕ) : List ℤ :=
  (List.replicate n (rowSlots true f)).flatten ++ rowSlots true 16

def nonzeroSlots (weights : List ℤ) : List ℤ := weights.filter (· != 0)

@[simp] theorem nonzeroSlots_sum (weights : List ℤ) :
    (nonzeroSlots weights).sum = weights.sum := by
  induction weights with
  | nil => rfl
  | cons x xs ih =>
    by_cases zero : x = 0 <;> simp_all [nonzeroSlots]

/-- The readout of a reduced annulus after suppression. The ledger
preserves all nonzero boundary weights with their multiplicities. -/
structure Diagram (comparison : Bool) (labels : List Row) (special : List ℤ) where
  bands : List Band
  regions : List (LabelledRegion comparison)
  markedRows : ∀ f ∈ labels, marked f = true
  endsCover : (regions.flatMap LabelledRegion.weights).Perm (bands.flatMap (Band.ends comparison))
  slotsCover : (nonzeroSlots (bands.flatMap (Band.slots comparison))).Perm
    (nonzeroSlots (special ++ labels.flatMap (rowSlots comparison)))
  euler : (bands.length : ℤ) - (labels.length : ℤ) ≤ (regions.map LabelledRegion.chi).sum

private theorem sum_flatMap {α : Type} (f : α → List ℤ) (xs : List α) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem length_regions {comparison : Bool} (regions : List (LabelledRegion comparison)) :
    ((regions.flatMap LabelledRegion.weights).length : ℤ) =
      (regions.map (fun r => r.region.degree)).sum := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.cast_add, List.map_cons, List.sum_cons, ih]
    rfl

private theorem length_bands (comparison : Bool) (bands : List Band) :
    ((bands.flatMap (Band.ends comparison)).length : ℤ) = 2 * (bands.length : ℤ) := by
  induction bands with
  | nil => simp
  | cons b bs ih =>
    simp only [Band.ends, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil, Nat.cast_add, Nat.cast_succ, Nat.cast_zero, ih]
    omega

private theorem Diagram.region_degrees {comparison : Bool} {labels : List Row} {special : List ℤ}
    (d : Diagram comparison labels special) :
    ((d.regions.map LabelledRegion.region).map Region.degree).sum = 2 * (d.bands.length : ℤ) := by
  rw [List.map_map, Function.comp_def, ← length_regions, d.endsCover.length_eq, length_bands]

private theorem Diagram.region_mass {comparison : Bool} {labels : List Row} {special : List ℤ}
    (d : Diagram comparison labels special) :
    ((d.regions.map LabelledRegion.region).map (fun r => r.ends.sum)).sum =
      special.sum + (labels.map (mass comparison)).sum := by
  have pair : (d.bands.flatMap (Band.ends comparison)).sum =
      (d.bands.flatMap (Band.slots comparison)).sum := by
    rw [sum_flatMap, sum_flatMap]
    exact congrArg List.sum (List.map_congr_left (fun x _ => x.mass comparison))
  have ledger : (d.regions.flatMap LabelledRegion.weights).sum =
      special.sum + (labels.map (mass comparison)).sum := by
    have slots := d.slotsCover.sum_eq
    simp only [nonzeroSlots_sum] at slots
    rw [d.endsCover.sum_eq, pair, slots, List.sum_append, sum_flatMap]
    rfl
  rw [List.map_map]
  change (d.regions.map (fun r => r.weights.sum)).sum = _
  rw [← sum_flatMap, ledger]

private theorem Diagram.impossible_of_euler_budget {comparison : Bool} {labels : List Row}
    {special : List ℤ} (d : Diagram comparison labels special) (budget : List ℤ) (target : ℤ)
    (euler : (d.bands.length : ℤ) + 1 - (budget.length : ℤ) ≤ (d.regions.map LabelledRegion.chi).sum)
    (ledger : special.sum + (labels.map (mass comparison)).sum = target + budget.sum)
    (faceBounds : ∀ w ∈ budget, 2 * scale comparison ≤ w)
    (strict : -2 * scale comparison < target) : False := by
  refine no_weighted_sphere_of_euler_lower _ (scale_positive comparison).le
    (d.regions.map LabelledRegion.region) _ _ budget d.region_degrees ?_ ?_
    (d.region_mass.trans ledger) faceBounds strict
  · rw [List.map_map]
    exact euler
  · intro r mem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp mem
    exact s.bounded

/-- One auxiliary mass of 2D converts the sphere budget to the annulus
budget. A positive portion of the marked mass can be counted in the
special boundary contribution. -/
theorem Diagram.impossible_of_positive_budget {comparison : Bool} {labels : List Row}
    {special : List ℤ} (d : Diagram comparison labels special) (budget : List ℤ) (extra : ℤ)
    (count : budget.length = labels.length)
    (faceBounds : ∀ w ∈ budget, 2 * scale comparison ≤ w)
    (strict : 0 < special.sum + extra)
    (total : (labels.map (mass comparison)).sum = budget.sum + extra) : False := by
  refine d.impossible_of_euler_budget (2 * scale comparison :: budget)
    (special.sum + extra - 2 * scale comparison) ?_ ?_ ?_ (by omega)
  · rw [List.length_cons, Nat.cast_succ, count]
    have euler := d.euler
    omega
  · rw [total,List.sum_cons]
    omega
  · intro w mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact le_rfl
    · exact faceBounds w tail

/-- The comparison table also excludes a disk whose only special
boundary is the cyclic representative of V. -/
theorem Diagram.disk_impossible {labels : List Row} (d : Diagram true labels (rowSlots true 16))
    (euler : (d.bands.length : ℤ) + 1 - (labels.length : ℤ) ≤ (d.regions.map LabelledRegion.chi).sum) :
    False := by
  refine d.impossible_of_euler_budget (labels.map (mass true)) (mass true 16)
    (by simpa only [List.length_map] using euler) rfl ?_ ?_
  · intro w mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    exact comparison_marked_mass f (d.markedRows f hf)
  · decide +kernel

theorem Diagram.centralizer_impossible {labels : List Row} (nonempty : labels ≠ [])
    (d : Diagram false labels centralizerSlots) : False := by
  cases labels with
  | nil => exact (nonempty rfl).elim
  | cons f rest =>
    let budget := (mass false f - 1) :: rest.map (mass false)
    refine d.impossible_of_positive_budget budget 1 (by simp [budget]) ?_
      (by decide +kernel) ?_
    · intro w mem
      simp only [budget, List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | ⟨g, hg, rfl⟩
      · have h := centralizer_marked_mass f (d.markedRows f (by simp))
        omega
      · exact (centralizer_marked_mass g (d.markedRows g (List.mem_cons_of_mem _ hg))).le
    · simp [budget]
      omega

private theorem comparisonSlots_sum (f : Row) (n : ℕ) :
    (comparisonSlots f n).sum = (n : ℤ) * mass true f + mass true 16 := by
  suffices (List.replicate n (rowSlots true f)).flatten.sum = (n : ℤ) * mass true f by
    simp [comparisonSlots, List.sum_append, rowSlots, mass]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.sum_append, ih,
      Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]
    rfl

theorem Diagram.comparison_impossible {labels : List Row} {f : Row} (p : isP f = true)
    {n : ℕ} (positive : 0 < n) (d : Diagram true labels (comparisonSlots f n)) : False := by
  refine d.impossible_of_positive_budget (labels.map (mass true)) 0 (by simp) ?_ ?_ (by simp)
  · intro w mem
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
    exact comparison_marked_mass g (d.markedRows g hg)
  · rw [add_zero, comparisonSlots_sum]
    exact comparison_boundary_mass f p positive

#print axioms Diagram.centralizer_impossible
#print axioms Diagram.comparison_impossible

end AK3.SSeven.QfLongAnnularDiagram
