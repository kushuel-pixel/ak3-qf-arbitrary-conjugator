import AK3QfLongCancellationPrune

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D E : Type}

def onPairs (f : D → E) (pairs : List (D × D)) : List (E × E) :=
  pairs.map (fun e => (f e.1, f e.2))

theorem ends_onPairs (f : D → E) (pairs : List (D × D)) :
    ends (onPairs f pairs) = (ends pairs).map f := by
  induction pairs with
  | nil => rfl
  | cons e rest ih =>
    change f e.1 :: f e.2 :: ends (onPairs f rest) =
      f e.1 :: f e.2 :: (ends rest).map f
    rw [ih]

theorem switches_under [DecidableEq D] [DecidableEq E] (f : D → E) (inj : Function.Injective f)
    (pairs : List (D × D)) (x : D) : switches (onPairs f pairs) (f x) = f (switches pairs x) := by
  induction pairs with
  | nil => rfl
  | cons e rest ih =>
    change swap (f e.1) (f e.2) (switches (onPairs f rest) (f x)) =
      f (swap e.1 e.2 (switches rest x))
    rw [ih]
    simp only [swap_apply_def, inj.eq_iff]
    split_ifs <;> rfl

theorem pair_ends {pairs : List (D × D)} {e : D × D} (mem : e ∈ pairs) :
    e.1 ∈ ends pairs ∧ e.2 ∈ ends pairs :=
  ⟨List.mem_flatMap.mpr ⟨e,mem,by simp⟩, List.mem_flatMap.mpr ⟨e,mem,by simp⟩⟩

theorem partners [DecidableEq D] {pairs : List (D × D)} (nd : (ends pairs).Nodup)
    {a b : D} (mem : (a,b) ∈ pairs) : switches pairs a = b ∧ switches pairs b = a := by
  induction pairs with
  | nil => simp at mem
  | cons e rest ih =>
    have all : (e.1 :: e.2 :: ends rest).Nodup := nd
    obtain ⟨noFirst,noSecond,tailNd⟩ := by simpa only [List.nodup_cons] using all
    rcases List.mem_cons.mp mem with rfl | later
    · change swap a b (switches rest a) = b ∧ swap a b (switches rest b) = a
      rw [switches_fixed (fun h => noFirst (List.mem_cons_of_mem _ h)), switches_fixed noSecond]
      exact ⟨swap_apply_left _ _,swap_apply_right _ _⟩
    · obtain ⟨ha,hb⟩ := pair_ends later
      obtain ⟨pa,pb⟩ := ih tailNd later
      have off (x : D) (hx : x ∈ ends rest) : swap e.1 e.2 x = x :=
        swap_apply_of_ne_of_ne (fun eq => noFirst (List.mem_cons_of_mem _ (eq ▸ hx)))
          (fun eq => noSecond (eq ▸ hx))
      change swap e.1 e.2 (switches rest a) = b ∧ swap e.1 e.2 (switches rest b) = a
      rw [pa, pb, off b hb, off a ha]
      exact ⟨rfl,rfl⟩

theorem switches_eq_of_pairs [DecidableEq D] (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup)
    (matched : ∀ e ∈ pairs, p e.1 = e.2 ∧ p e.2 = e.1)
    (fixed : ∀ x, x ∉ ends pairs → p x = x) : switches pairs = p := by
  ext x
  by_cases present : x ∈ ends pairs
  · obtain ⟨⟨a,b⟩,he,which⟩ := List.mem_flatMap.mp present
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using which : x = a ∨ x = b)
      with rfl | rfl
    · exact (partners nd he).1.trans (matched _ he).1.symm
    · exact (partners nd he).2.trans (matched _ he).2.symm
  · exact (switches_fixed present).trans (fixed x present).symm

def restrictPairs (K : D → Prop) (pairs : List (D × D))
    (keep : ∀ x ∈ ends pairs, K x) : List (Subtype K × Subtype K) :=
  pairs.attach.map (fun e => (⟨e.val.1, keep _ (pair_ends e.property).1⟩,
    ⟨e.val.2, keep _ (pair_ends e.property).2⟩))

theorem restrictPairs_val (K : D → Prop) (pairs : List (D × D))
    (keep : ∀ x ∈ ends pairs, K x) : onPairs Subtype.val (restrictPairs K pairs keep) = pairs := by
  simpa only [onPairs, restrictPairs, List.map_map, Function.comp_def] using List.attach_map_subtype_val pairs

theorem restrictPairs_length (K : D → Prop) (pairs : List (D × D))
    (keep : ∀ x ∈ ends pairs, K x) : (restrictPairs K pairs keep).length = pairs.length := by
  simp [restrictPairs]

theorem restrictPairs_nodup (K : D → Prop) (pairs : List (D × D))
    (keep : ∀ x ∈ ends pairs, K x) (nd : (ends pairs).Nodup) :
    (ends (restrictPairs K pairs keep)).Nodup := by
  have mapped : ((ends (restrictPairs K pairs keep)).map Subtype.val).Nodup := by
    rwa [← ends_onPairs, restrictPairs_val]
  exact mapped.of_map _

namespace FirstReturn

def bandMix [Finite D] [DecidableEq D] (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) : Components p pairs ≃ Mix p (switches pairs) where
  toFun := Quotient.lift (mrep p (switches pairs)) (by
    intro a b e
    apply closure_respects _ e
    intro a b h
    rcases h with rfl | edge
    · exact Quot.sound (.inl ⟨1,by simp⟩)
    · exact Quot.sound (.inr (partners nd edge).1))
  invFun := Quot.lift (cls p pairs) (by
    intro a b h
    rcases h with h | rfl
    · exact same_from_step (cls_rot p pairs) h
    · exact (cls_product p pairs pairs (fun _ h => h) a).symm)
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

/-- Pruning to a set containing all the paired endpoints preserves the
Euler defect of the actual pair list. -/
theorem prune_pairs [Finite D] [DecidableEq D] (p : Perm D) (K : D → Prop)
    (pairs : List (D × D)) (keep : ∀ x ∈ ends pairs, K x) (nd : (ends pairs).Nodup) :
    eulerDefect (prune p K) (restrictPairs K pairs keep) = eulerDefect p pairs := by
  classical
  let short := restrictPairs K pairs keep
  have lifted (x : Subtype K) : (switches short x).val = switches pairs x.val := by
    rw [← restrictPairs_val K pairs keep]
    exact (switches_under Subtype.val Subtype.val_injective short x).symm
  have fixed (x : D) (outside : ¬ K x) : switches pairs x = x :=
    switches_fixed (fun member => outside (keep x member))
  have balance := prune_euler p (switches pairs) K (switches short) lifted fixed pairs.length
  unfold eulerDefect faces
  rw [Nat.card_congr (bandMix p pairs nd),
    Nat.card_congr (bandMix (prune p K) short (restrictPairs_nodup K pairs keep nd))]
  rw [restrictPairs_length]
  exact balance

#print axioms prune_pairs

end FirstReturn
end AK3.SSeven.QfLongCancellation
