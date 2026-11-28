import AK3QfLongCancellationCycles
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.SetTheory.Cardinal.NatCard

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type} [DecidableEq D]

abbrev Orbits (p : Perm D) := Quotient (Perm.SameCycle.setoid p)

private theorem rotation_fixed {cycles : List (List D)} {x : D}
    (outside : x ∉ cycles.flatten) : rotation cycles x = x := by
  induction cycles with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at outside
    change (c.formPerm * rotation rest) x = x
    rw [Perm.mul_apply, ih outside.2, List.formPerm_apply_of_notMem outside.1]

private theorem rotation_on {cycles : List (List D)} (distinct : cycles.flatten.Nodup)
    {cycle : List D} (member : cycle ∈ cycles) {x : D} (hx : x ∈ cycle) :
    rotation cycles x = cycle.formPerm x := by
  induction cycles with
  | nil => simp at member
  | cons c rest ih =>
    obtain ⟨_,nd,disjoint⟩ := List.nodup_append.mp distinct
    rcases List.mem_cons.mp member with rfl | later
    · change (cycle.formPerm * rotation rest) x = _
      rw [Perm.mul_apply, rotation_fixed (fun h => disjoint x hx x h rfl)]
    · change (c.formPerm * rotation rest) x = _
      rw [Perm.mul_apply, ih nd later]
      exact List.formPerm_apply_of_notMem
        (fun hc => disjoint _ hc _ (List.mem_flatten_of_mem later (List.formPerm_apply_mem_of_mem hx)) rfl)

private theorem rotation_pow_on {cycles : List (List D)} (distinct : cycles.flatten.Nodup)
    {cycle : List D} (member : cycle ∈ cycles) {x : D} (hx : x ∈ cycle) (n : ℕ) :
    (rotation cycles ^ n) x = (cycle.formPerm ^ n) x ∧ (rotation cycles ^ n) x ∈ cycle := by
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
    rw [rotation_on distinct member ih.2, ← ih.1]
    exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩

theorem sameCycle_rotation_of_mem {cycles : List (List D)} (distinct : cycles.flatten.Nodup)
    {cycle : List D} (mem : cycle ∈ cycles) {a b : D} (ha : a ∈ cycle) (hb : b ∈ cycle) :
    (rotation cycles).SameCycle a b := by
  cases cycle with
  | nil => simp at ha
  | cons first rest =>
    have nd := (List.nodup_flatten.mp distinct).1 _ mem
    have fromFirst (x : D) (hx : x ∈ first :: rest) : (rotation cycles).SameCycle first x := by
      obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hx
      refine ⟨n,?_⟩
      rw [zpow_natCast, (rotation_pow_on distinct mem (List.mem_cons_self) n).1,
        List.formPerm_pow_apply_head _ _ nd]
      congr 1
      exact Nat.mod_eq_of_lt hn
    exact (fromFirst a ha).symm.trans (fromFirst b hb)

private theorem mem_of_sameCycle [Finite D] {cycles : List (List D)}
    (distinct : cycles.flatten.Nodup) {cycle : List D} (mem : cycle ∈ cycles)
    {a b : D} (ha : a ∈ cycle) (same : (rotation cycles).SameCycle a b) : b ∈ cycle := by
  obtain ⟨n,_,rfl⟩ := Perm.SameCycle.exists_pow_eq' same
  exact (rotation_pow_on distinct mem ha n).2

/-- When the lists partition the positions, the listed cycles are exactly
the permutation orbits, including singleton cycles. -/
theorem card_orbits_rotation [Finite D] (cycles : List (List D))
    (distinct : cycles.flatten.Nodup) (cover : ∀ x : D, x ∈ cycles.flatten)
    (nonempty : ∀ cycle ∈ cycles, cycle ≠ []) :
    Nat.card (Orbits (rotation cycles)) = cycles.length := by
  classical
  let representative (i : Fin cycles.length) : D :=
    cycles[i].head (nonempty _ (List.getElem_mem i.isLt))
  have rep_mem (i : Fin cycles.length) : representative i ∈ cycles[i] :=
    List.head_mem _
  let orbit (i : Fin cycles.length) : Orbits (rotation cycles) :=
    Quotient.mk _ (representative i)
  have injective : Function.Injective orbit := by
    intro i j eq
    apply Fin.ext
    by_contra ne
    have same : (rotation cycles).SameCycle (representative i) (representative j) :=
      Quotient.exact eq
    have shared := mem_of_sameCycle distinct (List.getElem_mem i.isLt) (rep_mem i) same
    have disjoint := (List.nodup_flatten.mp distinct).2
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (List.pairwise_iff_getElem.mp disjoint _ _ i.isLt j.isLt lt) shared (rep_mem j)
    · exact (List.pairwise_iff_getElem.mp disjoint _ _ j.isLt i.isLt gt) (rep_mem j) shared
  have surjective : Function.Surjective orbit := by
    intro o
    induction o using Quotient.inductionOn with
    | h x =>
      obtain ⟨c,member,hx⟩ := List.mem_flatten.mp (cover x)
      obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp member
      let i : Fin cycles.length := ⟨k,hk⟩
      exact ⟨i, Quotient.sound (sameCycle_rotation_of_mem distinct (List.getElem_mem hk) (rep_mem i) hx)⟩
  exact (Nat.card_congr (Equiv.ofBijective orbit ⟨injective,surjective⟩)).symm.trans (Nat.card_fin _)

end AK3.SSeven.QfLongCancellation
