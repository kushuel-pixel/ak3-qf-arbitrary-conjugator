import AK3QfLongCancellationSpliceEuler
import AK3QfLongCancellationFactorEuler

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type} [DecidableEq D] [Finite D]

omit [Finite D] in
private theorem faces_append (p : Perm D) (a b : List (D × D)) :
    faces p (a ++ b) = faces (faces p a) b := by
  simp [faces,switches,List.prod_append,mul_assoc]

omit [DecidableEq D] [Finite D] in
private theorem comp_mono (p : Perm D) {a b : List (D × D)}
    (inc : ∀ e ∈ a, e ∈ b) {x y : D} (related : (comp p a).r x y) :
    (comp p b).r x y := by
  apply Quotient.exact
  apply closure_respects _ related
  intro x y e
  exact Quotient.sound (comp_link p b (e.imp id (inc _)))

omit [Finite D] in
private theorem region_within (p : Perm D) (cuts letters : List (D × D)) {x y : D}
    (related : (comp (faces p cuts) letters).r x y) : (comp p (cuts ++ letters)).r x y := by
  apply Quotient.exact
  apply closure_respects _ related
  intro x y e
  change link (faces p cuts) letters x y at e
  rcases e with rfl | edge
  · change cls p (cuts ++ letters) x = cls p (cuts ++ letters) (p (switches cuts x))
    exact (cls_product p (cuts ++ letters) cuts (fun _ h => List.mem_append_left _ h) x).symm.trans
      (cls_rot p (cuts ++ letters) _)
  · exact cls_band p (cuts ++ letters) (List.mem_append_right _ edge)

private theorem same_region_of_step (p : Perm D) (cuts old : List (D × D)) (a b : D)
    (ne : a ≠ b) (proper : ∀ e ∈ cuts ++ old, e.1 ≠ e.2) (zero : eulerDefect p ((cuts ++ old) ++ [(a,b)]) = 0) :
    (comp (faces p cuts) old).r a b ↔ (comp p (cuts ++ old)).r a b := by
  constructor
  · exact region_within p cuts old
  · intro compSame
    have sameCycle : (faces p (cuts ++ old)).SameCycle a b := by
      classical
      by_contra! separated
      rw [gap_snoc p (cuts ++ old) a b ne,ite_eq_left ⟨compSame,separated⟩] at zero
      have nonnegative := gap_nonnegative p (cuts ++ old) proper
      omega
    rw [faces_append] at sameCycle
    exact face_within _ _ sameCycle

omit [DecidableEq D] in
private theorem count_snoc (p : Perm D) (pairs : List (D × D)) (a b : D) :
    Nat.card (Components p (pairs ++ [(a,b)])) +
      (@ite ℕ ((comp p pairs).r a b) (Classical.propDecidable _) 0 1) = Nat.card (Components p pairs) := by
  classical
  rw [Nat.card_congr (comp_snoc p pairs a b)]
  by_cases same : (comp p pairs).r a b
  · rw [ite_eq_left same,add_zero,component_same _ _ _ same]
  · rw [ite_eq_right same]
    exact component_merge _ _ _ same

/-- Cutting the face cycles apart gives the initial boundary loops.
When the letter bands are added back, joining different components
joins their regions as well. All other zero-defect steps stay within a
single region. -/
theorem cut_region_count (p : Perm D) (cuts letters : List (D × D))
    (proper : ∀ e ∈ cuts ++ letters, e.1 ≠ e.2)
    (zero : eulerDefect p (cuts ++ letters) = 0) :
    Nat.card (Components (faces p cuts) letters) + Nat.card (Components p cuts) =
      Nat.card (Orbits (faces p cuts)) + Nat.card (Components p (cuts ++ letters)) := by
  classical
  induction letters using List.reverseRecOn with
  | nil =>
    rw [List.append_nil,Nat.card_congr (comp_empty (faces p cuts))]
  | append_singleton old e ih =>
    obtain ⟨a,b⟩ := e
    rw [← List.append_assoc] at proper zero ⊢
    have ne : a ≠ b := proper (a,b) (by simp)
    have prefixProper (e : D × D) (he : e ∈ cuts ++ old) : e.1 ≠ e.2 :=
      proper e (List.mem_append_left _ he)
    have be := ih prefixProper (delete_last_zero p _ a b proper zero)
    have r := count_snoc (faces p cuts) old a b
    have m := count_snoc p (cuts ++ old) a b
    rw [propext (same_region_of_step p cuts old a b ne prefixProper zero)] at r
    omega

omit [DecidableEq D] [Finite D] in
theorem bridge_cases (p : Perm D) (old : List (D × D)) (a b x y : D)
    (h : (comp p (old ++ [(a,b)])).r x y) :
    (comp p old).r x y ∨
      ((comp p old).r x a ∧ (comp p old).r b y) ∨
      ((comp p old).r x b ∧ (comp p old).r a y) := by
  classical
  let f := cls p old
  let s := Equiv.swap (f a) (f b)
  have twice (u : Components p old) : s (s u) = u := Equiv.swap_apply_self _ _ _
  let S : Setoid (Components p old) :=
    ⟨fun u v => u = v ∨ s u = v,⟨fun u => Or.inl rfl,by
       rintro u v (rfl | eq)
       · exact Or.inl rfl
       · exact Or.inr (eq ▸ twice u),by
       rintro u v z (rfl | eq) (rfl | back)
       · exact Or.inl rfl
       · exact Or.inr back
       · exact Or.inr eq
       · exact Or.inl ((twice u).symm.trans (eq.symm ▸ back))⟩⟩
  have merged : S.r (f x) (f y) := by
    apply Quotient.exact
    apply closure_respects _ h
    intro u v edge
    apply Quotient.sound
    change link p (old ++ [(a,b)]) u v at edge
    rcases edge with rfl | part
    · exact Or.inl (cls_rot p old u)
    · rcases List.mem_append.mp part with earlier | next
      · exact Or.inl (cls_band p old earlier)
      · have eq := List.mem_singleton.mp next
        cases eq
        exact Or.inr (Equiv.swap_apply_left _ _)
  change f x = f y ∨ s (f x) = f y at merged
  rcases merged with same | same
  · exact Or.inl (Quotient.exact same)
  · by_cases left : f x = f a
    · rw [left, show s (f a) = f b from Equiv.swap_apply_left _ _] at same
      exact Or.inr (Or.inl ⟨Quotient.exact left,Quotient.exact same⟩)
    · by_cases right : f x = f b
      · rw [right, show s (f b) = f a from Equiv.swap_apply_right _ _] at same
        exact Or.inr (Or.inr ⟨Quotient.exact right,Quotient.exact same⟩)
      · exact Or.inl (Quotient.exact ((Equiv.swap_apply_of_ne_of_ne left right).symm.trans same))

/-- A region has at most one boundary loop in each component of the
cut graph. A repeated encounter would either use a band inside an
existing face or create positive Euler defect. -/
theorem one_loop_per_component (p : Perm D) (cuts letters : List (D × D))
    (proper : ∀ e ∈ cuts ++ letters, e.1 ≠ e.2)
    (zero : eulerDefect p (cuts ++ letters) = 0) {x y : D}
    (same : (comp p cuts).r x y)
    (region : (comp (faces p cuts) letters).r x y) :
    (faces p cuts).SameCycle x y := by
  classical
  induction letters using List.reverseRecOn with
  | nil => exact (empty_same (faces p cuts) x y).mp region
  | append_singleton old e ih =>
    obtain ⟨a,b⟩ := e
    rw [← List.append_assoc] at proper zero
    have initial := delete_last_zero p (cuts ++ old) a b proper zero
    have prefixProper (e : D × D) (he : e ∈ cuts ++ old) : e.1 ≠ e.2 :=
      proper e (List.mem_append_left _ he)
    apply ih prefixProper initial
    have inside : (comp p (cuts ++ old)).r x y :=
      comp_mono _ (fun _ h => List.mem_append_left _ h) same
    have joined := same_region_of_step p cuts old a b (proper (a,b) (by simp)) prefixProper zero
    let T := comp (faces p cuts) old
    let U := comp p (cuts ++ old)
    rcases bridge_cases (faces p cuts) old a b x y region with own | ⟨xa,byy⟩ | ⟨xb,ayy⟩
    · exact own
    · have across : U.r a b := U.trans (U.symm (region_within p cuts old xa))
        (U.trans inside (U.symm (region_within p cuts old byy)))
      exact T.trans xa (T.trans (joined.mpr across) byy)
    · have across : U.r b a := U.trans (U.symm (region_within p cuts old xb))
        (U.trans inside (U.symm (region_within p cuts old ayy)))
      exact T.trans xb (T.trans (T.symm (joined.mpr (U.symm across))) ayy)

#print axioms cut_region_count
#print axioms one_loop_per_component

end AK3.SSeven.QfLongCancellation

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type}

private theorem flag_same (p : Perm D) (bands : List ((D × Bool) × (D × Bool)))
    (x : D) (b : Bool) :
    cls (doubleRotation p) bands (x,false) = cls (doubleRotation p) bands (x,b) := by
  cases b
  · rfl
  · exact cls_rot (doubleRotation p) bands (x,false)

/-- Erasing the duplicate flags identifies the connected components
with those of the projected rotation and projected edges. -/
def double_components (p : Perm D) (bands : List ((D × Bool) × (D × Bool))) :
    Components (doubleRotation p) bands ≃ Components p (onPairs Prod.fst bands) where
  toFun := Quotient.lift (fun x => cls p (onPairs Prod.fst bands) x.1) (by
    intro u v same
    apply closure_respects _ same
    rintro ⟨x,b⟩ y step
    change link (doubleRotation p) bands (x,b) y at step
    rcases step with rfl | he
    · cases b
      · rfl
      · exact cls_rot p (onPairs Prod.fst bands) x
    · exact cls_band p (onPairs Prod.fst bands) (List.mem_map_of_mem he))
  invFun := Quotient.lift (fun x => cls (doubleRotation p) bands (x,false)) (by
    intro x y same
    apply closure_respects _ same
    intro a b step
    change link p (onPairs Prod.fst bands) a b at step
    rcases step with rfl | he
    · exact (cls_rot (doubleRotation p) bands (a,false)).trans
        (cls_rot (doubleRotation p) bands (a,true))
    · obtain ⟨⟨u,v⟩,actual,pair⟩ := List.mem_map.mp he
      have aU : u.1 = a := congrArg Prod.fst pair
      have bV : v.1 = b := congrArg Prod.snd pair
      rw [← aU,← bV]
      exact (flag_same p bands u.1 u.2).trans
        ((cls_band (doubleRotation p) bands actual).trans (flag_same p bands v.1 v.2).symm))
  left_inv o := Quotient.inductionOn o (fun x => flag_same p bands x.1 x.2)
  right_inv o := Quotient.inductionOn o (fun _ => rfl)

theorem project_flags (b : Bool) (es : List (D × D)) :
    onPairs Prod.fst (onPairs (flagSlot b) es) = es := by
  simp [onPairs,List.map_map,Function.comp_def,flagSlot]

private theorem project_both (a b : List (D × D)) :
    onPairs Prod.fst (onPairs (flagSlot true) a ++ onPairs (flagSlot false) b) = a ++ b := by
  unfold onPairs at *
  rw [List.map_append]
  exact congrArg₂ List.append (project_flags true a) (project_flags false b)

theorem cut_double_faces [DecidableEq D] (p : Perm D) (cuts : List (D × D)) :
    faces (doubleRotation p) (onPairs (flagSlot true) cuts) = doubleRotation (faces p cuts) := by
  apply Equiv.ext
  rintro ⟨a,b⟩
  change doubleRotation p (switches (onPairs (flagSlot true) cuts) (a,b)) =
    doubleRotation (faces p cuts) (a,b)
  rw [double_switches]
  cases b
  · rw [onFlag_off _ _ _ _ (by decide)]
    rfl
  · rw [onFlag_on]
    rfl

theorem cut_region_count_double [DecidableEq D] [Finite D] (p : Perm D) (cuts letters : List (D × D))
    (proper : ∀ e ∈ onPairs (flagSlot true) cuts ++ onPairs (flagSlot false) letters, e.1 ≠ e.2)
    (zero : eulerDefect (doubleRotation p)
      (onPairs (flagSlot true) cuts ++ onPairs (flagSlot false) letters) = 0) :
    Nat.card (Components (faces p cuts) letters) + Nat.card (Components p cuts) =
      Nat.card (Orbits (faces p cuts)) + Nat.card (Components p (cuts ++ letters)) := by
  have h := cut_region_count (doubleRotation p) (onPairs (flagSlot true) cuts)
    (onPairs (flagSlot false) letters) proper zero
  rw [cut_double_faces] at h
  rw [Nat.card_congr (double_components (faces p cuts) _),project_flags,
    Nat.card_congr (double_components p (onPairs (flagSlot true) cuts)),project_flags,
    Nat.card_congr (double_components p (onPairs (flagSlot true) cuts ++ onPairs (flagSlot false) letters)),
    project_both] at h
  have count := (Nat.card_congr (comp_empty (doubleRotation (faces p cuts)))).symm.trans
    ((Nat.card_congr (double_components (faces p cuts) [])).trans (Nat.card_congr (comp_empty (faces p cuts))))
  rwa [count] at h

namespace FactorSites
variable [DecidableEq D] [Finite D]

/-- Contract one factor seam while retaining all letter pairs. -/
theorem contract_seam (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (nd : (ends letters).Nodup) (euler : eulerDefect p letters = 0)
    {x y : Site (walk p letters) color} (edge : (x,y) ∈ pairs (walk p letters) color) :
    eulerDefect (twist p x.val y.val) letters = 0 := by
  classical
  let e := ((x.val,true),(y.val,true))
  let raw := onPairs Subtype.val (pairs (walk p letters) color)
  let cuts := onPairs (flagSlot true) raw
  let tagged := onPairs (flagSlot false) letters
  have nr : (ends raw).Nodup := by
    rw [ends_onPairs]
    exact (pairs_nodup (walk p letters) color).map Subtype.val_injective
  have mem : e ∈ cuts := List.mem_map_of_mem (List.mem_map_of_mem edge)
  obtain ⟨left,right,split⟩ := List.append_of_mem mem
  have order : (tagged ++ cuts).Perm ((e :: tagged) ++ (left ++ right)) := by
    have front : cuts.Perm (e :: left ++ right) := by
      rw [split]
      exact List.perm_middle
    exact (front.append_left tagged).trans List.perm_middle
  have together := overlay_nodup nd nr
  have used := (used_perm order).nodup_iff.mp together
  have zero := (gap_perm (doubleRotation p) order together).symm.trans
    (overlay_euler p letters color nd euler)
  have retained := zero_of_append (doubleRotation p) (e :: tagged) (left ++ right)
    (proper_of_used used) zero
  have disjoint : (ends (e :: tagged)).Nodup :=
    (List.nodup_append.mp (by simpa only [ends,List.flatMap_append] using used)).1
  have contracted := paired_seam_zero (doubleRotation p) [] tagged e.1 e.2 disjoint retained
  have doubled := cut_double_faces p [(x.val,y.val)]
  change doubleRotation p * swap e.1 e.2 = doubleRotation (twist p x.val y.val) at doubled
  change eulerDefect (doubleRotation p * swap e.1 e.2) tagged = 0 at contracted
  rw [doubled,double_euler false _ _ nd] at contracted
  exact contracted

end FactorSites

end AK3.SSeven.QfLongCancellation
