import AK3QfLongCancellationBivalent

namespace AK3.SSeven.QfLongCancellation.FirstReturn

open Equiv
set_option autoImplicit false

variable {D : Type} [Finite D] (w : Perm D) (keep : D → Prop)

/-- A position in the half-open interval from one retained site to its
next retained site. The endpoint starts the next interval. -/
abbrev IntervalPosition := Σ start : Subtype keep, Fin (len w keep start)

noncomputable def intervalAt (site : IntervalPosition w keep) : D :=
  (w^site.2.val) site.1.val

private theorem intervalAt_injective : Function.Injective (intervalAt w keep) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change (w^i.val) a.val = (w^j.val) b.val at h
  have compare {x y : Subtype keep} {m n : ℕ} (h : (w^m) x.val = (w^n) y.val)
      (prior : n < len w keep y) : n ≤ m := by
    by_contra! less
    have elapsed : m + (n-m) = n := by omega
    have eq : x.val = (w^(n-m)) y.val :=
      (w^m).injective (by rw [forward_two,elapsed]; exact h)
    exact (len_spec w keep y).2.2 (n-m) (by omega) (by omega) (eq ▸ x.property)
  have steps : i.val = j.val := Nat.le_antisymm (compare h.symm i.isLt) (compare h j.isLt)
  have sites : a = b := by
    rw [steps] at h
    exact Subtype.ext ((w^j.val).injective h)
  subst b
  cases Fin.ext steps
  rfl

private theorem intervalAt_reaches (n : ℕ) (x : Subtype keep) :
    ∃ i : IntervalPosition w keep, intervalAt w keep i = (w^n) x.val := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases early : n < len w keep x
    · exact ⟨⟨x,⟨n,early⟩⟩,rfl⟩
    · let k := len w keep x
      have positive : 0 < k := (len_spec w keep x).1
      have smaller : n-k < n := by omega
      obtain ⟨i,h⟩ := ih (n-k) smaller (prune w keep x)
      refine ⟨i, h.trans ?_⟩
      rw [prune_spec,forward_two]
      have elapsed : n-k + len w keep x = n := by change n-k+k=n; omega
      rw [elapsed]

/-- These intervals cover each position of every orbit that meets the
retained set exactly once, even with arbitrarily long intervening runs. -/
noncomputable def intervalCover :
    IntervalPosition w keep ≃ {x : D // Hits w keep (orbitRep w x)} := by
  let chart (i : IntervalPosition w keep) :
      {x : D // Hits w keep (orbitRep w x)} :=
    ⟨intervalAt w keep i,⟨i.1,Quotient.sound ⟨i.2.val,by rw [zpow_natCast]; rfl⟩⟩⟩
  apply Equiv.ofBijective chart
  constructor
  · intro i j eq
    exact intervalAt_injective w keep (congrArg Subtype.val eq)
  · rintro ⟨x,⟨start,same⟩⟩
    have path : w.SameCycle start.val x := Quotient.exact same
    obtain ⟨n,_,hit⟩ := path.exists_pow_eq'
    obtain ⟨i,h⟩ := intervalAt_reaches w keep n start
    exact ⟨i,Subtype.ext (h.trans hit)⟩

end AK3.SSeven.QfLongCancellation.FirstReturn

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [Finite D] [DecidableEq D]

/-- On suppressed face cycles the turn follows the face successor.
It fixes every retained position. -/
def bivalentTurn (q : Perm D) (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (q x)) (twice : ∀ x, remove x → q (q x) = x) : Perm D := by
  let turn (x : D) := if remove x then q x else x
  have invol : Function.Involutive turn := by
    intro x
    by_cases h : remove x
    · simp only [turn, h, closed x h, ite_true, twice x h]
    · simp only [turn, h, ite_false]
  exact ⟨turn,turn,invol,invol⟩

omit [Finite D] [DecidableEq D] in
theorem bivalentTurn_apply (q : Perm D) (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (q x)) (twice : ∀ x, remove x → q (q x) = x) (x : D) :
    bivalentTurn q remove closed twice x = if remove x then q x else x := rfl

def bandWalk (p : Perm D) (pairs : List (D × D))
    (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (faces p pairs x))
    (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x) : Perm D :=
  bivalentTurn (faces p pairs) remove closed twice * switches pairs

/-- The maximal oriented intervals through the specified bivalent
vertices partition all positions on the band-walk orbits meeting a stop. -/
noncomputable def bivalentIntervalCover (p : Perm D) (pairs : List (D × D))
    (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (faces p pairs x))
    (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x) :
    let w := bandWalk p pairs remove closed twice
    IntervalPosition w (fun x => ¬ remove x) ≃ {x : D // Hits w (fun x => ¬ remove x) (orbitRep w x)} :=
  intervalCover _ _

omit [Finite D] in
/-- A closed band follows a whole boundary vertex. All positions of that
boundary and all their mates lie at suppressed faces. -/
theorem closed_band_follows_boundary (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (faces p pairs x))
    (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x)
    (x : D) (noStop : Miss (bandWalk p pairs remove closed twice) (fun y => ¬ remove y) x) :
    ∀ n : ℕ, (bandWalk p pairs remove closed twice ^ n) x = (p^n) x ∧
      remove ((p^n) x) ∧ remove (switches pairs ((p^n) x)) := by
  let w := bandWalk p pairs remove closed twice
  let a := switches pairs
  have inv (y : D) : a (a y) = y :=
    congrArg (fun g : Perm D => g y) (switches_mul_self pairs nd)
  have step (y : D) (next : remove (w y)) : remove (a y) ∧ w y = p y := by
    have forMate : remove (a y) := by
      by_contra! no
      change remove (bivalentTurn (faces p pairs) remove closed twice (a y)) at next
      rw [bivalentTurn_apply, ite_eq_right no] at next
      exact no next
    refine ⟨forMate,?_⟩
    change bivalentTurn (faces p pairs) remove closed twice (a y) = _
    rw [bivalentTurn_apply, ite_eq_left forMate]
    change p (a (a y)) = p y
    rw [inv]
  have every (n : ℕ) : remove ((w^n) x) := by
    exact not_not.mp (noStop n)
  have path (n : ℕ) : (w^n) x = (p^n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have next : remove (w ((w^n) x)) := by simpa only [pow_succ',Perm.mul_apply] using every (n+1)
      simp only [pow_succ',Perm.mul_apply]
      rw [(step _ next).2,ih]
  intro n
  have next : remove (w ((w^n) x)) := by simpa only [pow_succ',Perm.mul_apply] using every (n+1)
  exact ⟨path n,path n ▸ every n,path n ▸ (step _ next).1⟩

omit [Finite D] in
/-- The mates along a closed band read the other boundary in the
opposite cyclic order. -/
theorem closed_band_reverse_step (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (faces p pairs x))
    (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x)
    (x : D) (noStop : Miss (bandWalk p pairs remove closed twice) (fun y => ¬ remove y) x) :
    ∀ n, switches pairs ((p^(n+1)) x) = p.symm (switches pairs ((p^n) x)) := by
  intro n
  let y := (p^n) x
  let a := switches pairs
  have dropMate : remove (a y) :=
    (closed_band_follows_boundary p pairs nd remove closed twice x noStop n).2.2
  have inv : a (a y) = y := congrArg (fun g : Perm D => g y) (switches_mul_self pairs nd)
  have h := twice (a y) dropMate
  change p (a (p (a (a y)))) = a y at h
  rw [inv] at h
  rw [pow_succ',Perm.mul_apply]
  exact p.injective (by rw [p.apply_symm_apply]; exact h)

/-- A closed band pairs all positions of two complete boundary orbits.
This identifies their sizes without requiring the two orbits to be distinct. -/
noncomputable def closed_band_boundary_equiv (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) (remove : D → Prop) [DecidablePred remove]
    (closed : ∀ x, remove x → remove (faces p pairs x))
    (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x)
    (x : D) (noStop : Miss (bandWalk p pairs remove closed twice) (fun y => ¬ remove y) x) :
    {y : D // p.SameCycle x y} ≃ {y : D // p.SameCycle (switches pairs x) y} := by
  let a := switches pairs
  have path (n : ℕ) : a ((p^n) x) = ((p⁻¹)^n) (a x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [closed_band_reverse_step p pairs nd remove closed twice x noStop n]
      rw [pow_succ',Perm.mul_apply]
      exact congrArg p.symm ih
  let across (y : {y : D // p.SameCycle x y}) : {y : D // p.SameCycle (a x) y} := by
    refine ⟨a y.val,?_⟩
    obtain ⟨n,_,eq⟩ := y.property.exists_pow_eq'
    apply Perm.SameCycle.of_inv
    refine ⟨n, by rw [zpow_natCast, ← path, eq]⟩
  apply Equiv.ofBijective across
  constructor
  · intro y z h
    exact Subtype.ext (a.injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨n,_,hit⟩ := y.property.inv.exists_pow_eq'
    let base : {y : D // p.SameCycle x y} := ⟨(p^n) x,⟨n,by rw [zpow_natCast]⟩⟩
    exact ⟨base,Subtype.ext ((path n).trans hit)⟩

#print axioms bivalentIntervalCover
#print axioms closed_band_reverse_step
#print axioms closed_band_boundary_equiv

end AK3.SSeven.QfLongCancellation
