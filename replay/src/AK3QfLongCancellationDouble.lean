import AK3QfLongCancellationPrunePairs

namespace AK3.SSeven.QfLongCancellation
open Equiv FirstReturn
set_option autoImplicit false

/- Relabelling and doubling the positions are the operations used by the
fixed six-boundary chart proof. The definitions here use pairs with a flag. -/

private def quotientUnder {D E : Type} (e : D ≃ E) (r : D → D → Prop) (s : E → E → Prop)
    (h : ∀ x y, r x y ↔ s (e x) (e y)) : Quot r ≃ Quot s where
  toFun := Quot.lift (fun x => Quot.mk _ (e x)) (fun x y step => Quot.sound ((h x y).mp step))
  invFun := Quot.lift (fun x => Quot.mk _ (e.symm x)) (fun x y step => Quot.sound
    ((h (e.symm x) (e.symm y)).mpr (by simpa using step)))
  left_inv x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk r) (e.symm_apply_apply a)
  right_inv x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk s) (e.apply_symm_apply a)

theorem sameCycle_under {D E : Type} [Finite D] [Finite E] (e : D ≃ E)
    (p : Perm D) (q : Perm E) (agree : ∀ x, e (p x) = q (e x)) {x y : D} :
    p.SameCycle x y ↔ q.SameCycle (e x) (e y) := by
  have powers (n : Nat) : e ((p ^ n) x) = (q ^ n) (e x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, agree, ih]
  constructor
  · intro old
    obtain ⟨n, _, eq⟩ := old.exists_pow_eq'
    exact ⟨n, by rw [zpow_natCast, ← powers n, eq]⟩
  · intro new
    obtain ⟨n, _, eq⟩ := new.exists_pow_eq'
    exact ⟨n, by rw [zpow_natCast]; exact e.injective ((powers n).trans eq)⟩

/-- Euler deficit is invariant under a common bijection of the dart sets. -/
theorem deficit_under {D E : Type} [Finite D] [Finite E] (e : D ≃ E)
    (p a : Perm D) (q b : Perm E) (rot : ∀ x, e (p x) = q (e x))
    (mate : ∀ x, e (a x) = b (e x)) (edges : Nat) :
    deficit (Nat.card (Orbits q)) edges (Nat.card (Orbits (q * b))) (Nat.card (Mix q b)) =
    deficit (Nat.card (Orbits p)) edges (Nat.card (Orbits (p * a))) (Nat.card (Mix p a)) := by
  have r (x y : D) : p.SameCycle x y ↔ q.SameCycle (e x) (e y) := sameCycle_under e p q rot
  have f (x y : D) : (p * a).SameCycle x y ↔ (q * b).SameCycle (e x) (e y) :=
    sameCycle_under e (p * a) (q * b) (by intro z; simp only [Perm.mul_apply, rot, mate])
  have c (x y : D) : mix p a x y ↔ mix q b (e x) (e y) := by
    unfold mix
    rw [← mate, e.apply_eq_iff_eq, r]
  have cv : Orbits p ≃ Orbits q := quotientUnder e p.SameCycle q.SameCycle r
  have cf : Orbits (p * a) ≃ Orbits (q * b) := quotientUnder e (p * a).SameCycle (q * b).SameCycle f
  have cc : Mix p a ≃ Mix q b := quotientUnder e (mix p a) (mix q b) c
  rw [← Nat.card_congr cv, ← Nat.card_congr cf, ← Nat.card_congr cc]

private theorem twist_congr {D E : Type} [DecidableEq D] [DecidableEq E] (e : D ≃ E)
    (p : Perm D) (a b : D) : e.permCongr (twist p a b) = twist (e.permCongr p) (e a) (e b) := by
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [twist, permCongr_apply, symm_apply_apply, Perm.mul_apply, swap_apply_def, e.apply_eq_iff_eq]
  split_ifs <;> simp

theorem Splits.under {D E : Type} [Finite D] [Finite E] [DecidableEq D] [DecidableEq E]
    (e : D ≃ E) {p : Perm D} {pairs : List (D × D)} (h : Splits p pairs) :
    Splits (e.permCongr p) (onPairs e pairs) := by
  induction h with
  | done => exact .done _
  | @step p a b rest ne same _ ih =>
    have together := (sameCycle_under e p (e.permCongr p) (fun x => by simp)).mp same
    have next : e.permCongr (p * swap a b) = e.permCongr p * swap (e a) (e b) :=
      twist_congr e p a b
    exact .step (fun h => ne (e.injective h)) together (next ▸ ih)

variable {D : Type}

def flagSlot (flag : Bool) (x : D) : D × Bool := (x,flag)

theorem flagSlot_injective (flag : Bool) : Function.Injective (flagSlot (D := D) flag) :=
  fun _ _ eq => congrArg Prod.fst eq

def doubleRotation (p : Perm D) : Perm (D × Bool) where
  toFun x := if x.2 then (p x.1,false) else (x.1,true)
  invFun x := if x.2 then (x.1,false) else (p.symm x.1,true)
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

@[simp] theorem double_false (p : Perm D) (x : D) :
    doubleRotation p (x,false) = (x,true) := rfl

@[simp] theorem double_true (p : Perm D) (x : D) :
    doubleRotation p (x,true) = (p x,false) := rfl

theorem double_power (p : Perm D) (x : D) (b : Bool) (n : ℕ) :
    (doubleRotation p ^ (2*n)) (x,b) = ((p^n) x,b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (2*n), pow_add, Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
    rw [pow_one]
    cases b <;> simp only [double_false,double_true,pow_succ',Perm.mul_apply]

def onFlag (flag : Bool) (p : Perm D) : Perm (D × Bool) where
  toFun x := (if x.2 = flag then p x.1 else x.1,x.2)
  invFun x := (if x.2 = flag then p.symm x.1 else x.1,x.2)
  left_inv := by
    rintro ⟨x,b⟩
    by_cases h : b = flag <;> simp [h]
  right_inv := by
    rintro ⟨x,b⟩
    by_cases h : b = flag <;> simp [h]

theorem onFlag_on (flag : Bool) (p : Perm D) (x : D) :
    onFlag flag p (x,flag) = (p x,flag) := by
  change (if flag = flag then p x else x,flag) = _
  simp

theorem onFlag_off (flag b : Bool) (p : Perm D) (x : D) (off : b ≠ flag) :
    onFlag flag p (x,b) = (x,b) := by
  change (if b = flag then p x else x,b) = _
  rw [ite_eq_right off]

theorem double_switches [DecidableEq D] (flag : Bool) (pairs : List (D × D)) :
    switches (onPairs (flagSlot flag) pairs) = onFlag flag (switches pairs) := by
  apply Equiv.ext
  rintro ⟨x,b⟩
  by_cases active : b = flag
  · subst b
    rw [onFlag_on]
    exact switches_under (flagSlot flag) (flagSlot_injective flag) pairs x
  · rw [onFlag_off _ _ _ _ active]
    apply switches_fixed
    rw [ends_onPairs]
    rintro h
    obtain ⟨y,_,eq⟩ := List.mem_map.mp h
    exact active (congrArg Prod.snd eq).symm

private def onFlagEquiv (flag : Bool) : D ≃ {x : D × Bool // x.2 = flag} where
  toFun x := ⟨(x,flag),rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨x,b⟩,h⟩; cases h; rfl

theorem double_prune [Finite D] (flag : Bool) (p : Perm D) (x : D) :
    prune (doubleRotation p) (fun x => x.2 = flag) (onFlagEquiv flag x) = onFlagEquiv flag (p x) := by
  have hit : (doubleRotation p ^ 2) (x,flag) = (p x,flag) := by
    rw [pow_two, Perm.mul_apply]
    cases flag <;> rfl
  have first : First (doubleRotation p) (fun x => x.2 = flag) (x,flag) 2 := by
    refine ⟨by decide, by rw [hit], ?_⟩
    intro j positive before
    have eq : j = 1 := by omega
    subst j
    rw [pow_one]
    cases flag <;> simp
  have steps := first_length_unique _ (len_spec _ _ (onFlagEquiv flag x)) first
  apply Subtype.ext
  rw [prune_spec, steps]
  exact hit

/-- A second position can be inserted next to every position of the
rotation. A pairing on either copy has exactly the original defect. -/
theorem double_euler [Finite D] [DecidableEq D] (flag : Bool) (p : Perm D)
    (pairs : List (D × D)) (nd : (ends pairs).Nodup) :
    eulerDefect (doubleRotation p) (onPairs (flagSlot flag) pairs) = eulerDefect p pairs := by
  classical
  let copy := onPairs (flagSlot flag) pairs
  let e := onFlagEquiv (D := D) flag
  let mate := e.permCongr (switches pairs)
  have ndCopy : (ends copy).Nodup := by
    rw [show ends copy = (ends pairs).map (flagSlot flag) from ends_onPairs _ _]
    exact nd.map (flagSlot_injective flag)
  have lift (x : {x : D × Bool // x.2 = flag}) : (mate x).val = switches copy x.val := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [show switches copy = onFlag flag (switches pairs) from double_switches _ _]
    simp only [mate, permCongr_apply, symm_apply_apply]
    exact (onFlag_on flag (switches pairs) y).symm
  have fixed (x : D × Bool) (off : ¬ x.2 = flag) : switches copy x = x := by
    rw [show switches copy = onFlag flag (switches pairs) from double_switches _ _]
    exact onFlag_off _ _ _ _ off
  have smaller := prune_euler (doubleRotation p) (switches copy) (fun x => x.2 = flag)
    mate lift fixed pairs.length
  have same := deficit_under e p (switches pairs) (prune (doubleRotation p) (fun x => x.2 = flag))
    mate (fun x => (double_prune flag p x).symm)
    (fun x => by simp only [mate, permCongr_apply, symm_apply_apply]) pairs.length
  change eulerDefect (doubleRotation p) copy = eulerDefect p pairs
  unfold eulerDefect faces
  rw [Nat.card_congr (bandMix (doubleRotation p) copy ndCopy), Nat.card_congr (bandMix p pairs nd)]
  rw [show copy.length = pairs.length from List.length_map _]
  exact smaller.symm.trans same

private theorem double_twist_true [DecidableEq D] (p : Perm D) (a b : D) :
    doubleRotation (p * swap a b) = doubleRotation p * swap (a,true) (b,true) := by
  apply Equiv.ext
  rintro ⟨x,f⟩
  cases f with
  | false =>
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  | true =>
    simp only [Perm.mul_apply, double_true, swap_apply_def, Prod.mk.injEq, and_true]
    split_ifs <;> rfl

theorem Splits.double_true [Finite D] [DecidableEq D] {p : Perm D} {pairs : List (D × D)}
    (h : Splits p pairs) : Splits (doubleRotation p) (onPairs (flagSlot true) pairs) := by
  induction h with
  | done => exact .done _
  | @step p a b rest ne same _ ih =>
    obtain ⟨n,_,hn⟩ := same.exists_pow_eq'
    have joined : (doubleRotation p).SameCycle (a,true) (b,true) := by
      refine ⟨(2*n : ℕ), ?_⟩
      rw [zpow_natCast, double_power, hn]
    exact .step (fun h => ne (congrArg Prod.fst h)) joined (double_twist_true p a b ▸ ih)

#print axioms double_euler

end AK3.SSeven.QfLongCancellation
