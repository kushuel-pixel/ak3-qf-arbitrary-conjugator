import AK3QfLongCancellationFactorEuler

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [Finite D] [DecidableEq D]

section Component

variable (p : Perm D) (pairs : List (D × D)) (t : D)

abbrev AtComponent (x : D) : Prop := cls p pairs x = cls p pairs t

noncomputable def componentRotation : Perm (Subtype (AtComponent p pairs t)) :=
  prune p (AtComponent p pairs t)

private noncomputable def inComponent (e : D × D) : Bool :=
  @decide (AtComponent p pairs t e.1) (Classical.propDecidable _)

private noncomputable def componentEdges : List (D × D) :=
  pairs.filter (inComponent p pairs t)

omit [Finite D] [DecidableEq D] in
private theorem componentEdges_iff (e : D × D) :
    e ∈ componentEdges p pairs t ↔ e ∈ pairs ∧ AtComponent p pairs t e.1 := by
  simp only [componentEdges,List.mem_filter,inComponent,decide_eq_true_eq]

omit [Finite D] [DecidableEq D] in
private theorem component_support (x : D) (h : x ∈ ends (componentEdges p pairs t)) :
    AtComponent p pairs t x := by
  obtain ⟨⟨a,b⟩,edge,side⟩ := List.mem_flatMap.mp h
  obtain ⟨all,inside⟩ := (componentEdges_iff p pairs t (a,b)).mp edge
  have other := (cls_band p pairs all).symm.trans inside
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side : x = a ∨ x = b)
    with rfl | rfl
  · exact inside
  · exact other

noncomputable def componentPairs :
    List (Subtype (AtComponent p pairs t) × Subtype (AtComponent p pairs t)) :=
  restrictPairs _ (componentEdges p pairs t) (component_support p pairs t)

omit [DecidableEq D] in
theorem componentRotation_apply (x : Subtype (AtComponent p pairs t)) :
    (componentRotation p pairs t x).val = p x.val := by
  have next : AtComponent p pairs t (p x.val) :=
    (cls_rot p pairs x.val).symm.trans x.property
  have first : First p (AtComponent p pairs t) x.val 1 :=
    ⟨by decide,by simpa using next,fun j pos lt => by omega⟩
  change (prune p (AtComponent p pairs t) x).val = _
  rw [prune_spec,first_length_unique _ (len_spec _ _ x) first,pow_one]

omit [Finite D] [DecidableEq D] in
private theorem componentPair_mem {a b : Subtype (AtComponent p pairs t)}
    (h : (a.val,b.val) ∈ pairs) : (a,b) ∈ componentPairs p pairs t := by
  have old := (componentEdges_iff p pairs t (a.val,b.val)).mpr ⟨h,a.property⟩
  change (a,b) ∈ restrictPairs _ (componentEdges p pairs t) (component_support p pairs t)
  rw [← restrictPairs_val (AtComponent p pairs t) _ (component_support p pairs t)] at old
  obtain ⟨e,mem,eq⟩ := List.mem_map.mp old
  have exactPair : e = (a,b) :=
    Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  exact exactPair ▸ mem

omit [Finite D] [DecidableEq D] in
theorem componentPairs_cover (cover : ∀ x : D, x ∈ ends pairs)
    (x : Subtype (AtComponent p pairs t)) : x ∈ ends (componentPairs p pairs t) := by
  obtain ⟨⟨a,b⟩,mem,side⟩ := List.mem_flatMap.mp (cover x.val)
  have sides : x.val = a ∨ x.val = b := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using side
  have same := cls_band p pairs mem
  have inside : AtComponent p pairs t a ∧ AtComponent p pairs t b := by
    rcases sides with rfl | rfl
    · exact ⟨x.property,same.symm.trans x.property⟩
    · exact ⟨same.trans x.property,x.property⟩
  let a' : Subtype (AtComponent p pairs t) := ⟨a,inside.1⟩
  let b' : Subtype (AtComponent p pairs t) := ⟨b,inside.2⟩
  obtain ⟨left,right⟩ := pair_ends (componentPair_mem p pairs t (a := a') (b := b') mem)
  rcases sides with h | h
  · exact (show x = a' from Subtype.ext h) ▸ left
  · exact (show x = b' from Subtype.ext h) ▸ right

omit [Finite D] [DecidableEq D] in
theorem componentPairs_nodup (nd : (ends pairs).Nodup) :
    (ends (componentPairs p pairs t)).Nodup :=
  restrictPairs_nodup _ _ _ ((List.filter_sublist.flatMap _).nodup nd)

omit [DecidableEq D] in
theorem componentRotation_pow (x : Subtype (AtComponent p pairs t)) (k : ℕ) :
    ((componentRotation p pairs t ^ k) x).val = (p^k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,componentRotation_apply,ih]

omit [Finite D] in
theorem componentSwitches_apply (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs)
    (x : Subtype (AtComponent p pairs t)) :
    (switches (componentPairs p pairs t) x).val = switches pairs x.val := by
  obtain ⟨⟨u,v⟩,mem,side⟩ := List.mem_flatMap.mp
    (componentPairs_cover p pairs t cover x)
  have seen : (u.val,v.val) ∈ onPairs Subtype.val (componentPairs p pairs t) :=
    List.mem_map.mpr ⟨(u,v),mem,rfl⟩
  unfold componentPairs at seen
  rw [restrictPairs_val] at seen
  have original := ((componentEdges_iff p pairs t (u.val,v.val)).mp seen).1
  have short := partners (componentPairs_nodup p pairs t nd) mem
  have full := partners nd original
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side : x = u ∨ x = v)
    with rfl | rfl
  · rw [short.1,full.1]
  · rw [short.2,full.2]

theorem componentFaces_apply (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs)
    (x : Subtype (AtComponent p pairs t)) :
    (faces (componentRotation p pairs t) (componentPairs p pairs t) x).val = faces p pairs x.val := by
  simp only [faces,Perm.mul_apply,componentRotation_apply,componentSwitches_apply p pairs t nd cover]

/-- Deleting the bands outside one component, then pruning the positions
of the resulting isolated vertices, preserves zero Euler deficit. -/
theorem component_zero (nd : (ends pairs).Nodup) (zero : eulerDefect p pairs = 0) :
    eulerDefect (componentRotation p pairs t) (componentPairs p pairs t) = 0 := by
  let k := inComponent p pairs t
  let rest := pairs.filter (fun e => !k e)
  have perm : (componentEdges p pairs t ++ rest).Perm pairs := List.filter_append_perm k pairs
  have allNd := ((used_perm perm).nodup_iff).mpr nd
  have reordered := (gap_perm p perm allNd).trans zero
  have selected := zero_of_append p (componentEdges p pairs t) rest (proper_of_used allNd) reordered
  exact (prune_pairs p _ _ (component_support p pairs t)
    ((List.filter_sublist.flatMap _).nodup nd)).trans selected

omit [DecidableEq D] in
private theorem component_connected {a b : D} (h : Relation.EqvGen (link p pairs) a b) :
    ∀ (ha : AtComponent p pairs t a) (hb : AtComponent p pairs t b),
      (comp (componentRotation p pairs t) (componentPairs p pairs t)).r ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction h with
  | rel a b step =>
    intro ha hb
    apply comp_link
    rcases step with rfl | edge
    · exact Or.inl (Subtype.ext (componentRotation_apply p pairs t ⟨a,ha⟩).symm)
    · exact Or.inr (componentPair_mem p pairs t edge)
  | refl x =>
    intro ha hb
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    intro ha hb
    exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b d ab _ ih1 ih2 =>
    intro ha hd
    have hb : AtComponent p pairs t b := (Quotient.sound (s := comp p pairs) ab).symm.trans ha
    exact (comp (componentRotation p pairs t) (componentPairs p pairs t)).trans (ih1 ha hb) (ih2 hb hd)

omit [DecidableEq D] in
theorem component_count :
    Nat.card (Components (componentRotation p pairs t) (componentPairs p pairs t)) = 1 := by
  let one := cls (componentRotation p pairs t) (componentPairs p pairs t) ⟨t,rfl⟩
  have eq (q : Components (componentRotation p pairs t) (componentPairs p pairs t)) : q = one := by
    induction q using Quotient.inductionOn with
    | h x =>
      exact Quotient.sound (component_connected p pairs t (Quotient.exact x.property) x.property rfl)
  let e : Components (componentRotation p pairs t) (componentPairs p pairs t) ≃ Unit :=
    ⟨fun _ => (),fun _ => one,fun x => (eq x).symm,fun _ => rfl⟩
  simp [Nat.card_congr e]

theorem component_euler (nd : (ends pairs).Nodup) (zero : eulerDefect p pairs = 0) :
    Nat.card (Orbits (faces (componentRotation p pairs t) (componentPairs p pairs t))) +
      Nat.card (Orbits (componentRotation p pairs t)) =
      (componentPairs p pairs t).length + 2 := by
  have h := component_zero p pairs t nd zero
  unfold eulerDefect deficit at h
  rw [component_count p pairs t] at h
  omega

end Component

#print axioms component_zero
#print axioms component_euler

end AK3.SSeven.QfLongCancellation
