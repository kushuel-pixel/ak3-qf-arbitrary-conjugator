import AK3QfLongCancellationPrunePairs

namespace AK3.SSeven.QfLongCancellation.FactorSites
open Equiv FirstReturn
set_option autoImplicit false

/- The two-factor pairing of consecutive changes from
AK3HomeBoundaryGapPairs, separated from the fixed list of rows. -/

def Changes {D : Type} (p : Perm D) (color : D → Fin 2) (x : D) : Prop :=
  color (p x) ≠ color x

theorem first_after_change {D R : Type} [Finite D] (p : Perm D) (color : D → Fin 2)
    (value : D → R) (constant : ∀ x, ¬ Changes p color x → value (p x) = value x)
    (x : Subtype (Changes p color)) : value (prune p (Changes p color) x).val = value (p x.val) := by
  let n := len p (Changes p color) x
  have first : First p (Changes p color) x.val n := len_spec p (Changes p color) x
  have step (k : Nat) (pos : 0 < k) (bound : k ≤ n) : value ((p ^ k) x.val) = value (p x.val) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases beginning : k = 0
      · subst k
        simp
      · rw [pow_succ', Perm.mul_apply, constant _ (first.2.2 k (by omega) (by omega))]
        exact ih (by omega) (by omega)
  rw [prune_spec]
  exact step n first.1 le_rfl

private theorem next_color {D : Type} [Finite D] (p : Perm D) (color : D → Fin 2)
    (x : Subtype (Changes p color)) : color (prune p (Changes p color) x).val = color (p x.val) :=
  first_after_change p color color (fun _ h => not_not.mp h) x

private theorem other_color {a b : Fin 2} (different : a ≠ b) : (a = 0 ↔ b ≠ 0) := by
  fin_cases a <;> fin_cases b <;> simp_all

private noncomputable def pairChange {D : Type} [Finite D] (p : Perm D) (color : D → Fin 2)
    (x : Subtype (Changes p color)) : Subtype (Changes p color) :=
  let q := prune p (Changes p color)
  if color x.val = 0 then q x else q.symm x

private theorem change_next_diff {D : Type} [Finite D] (p : Perm D) (color : D → Fin 2)
    (x : Subtype (Changes p color)) : color (prune p (Changes p color) x).val ≠ color x.val := by
  rw [next_color p color x]
  exact x.property

private theorem change_pair_invol {D : Type} [Finite D] (p : Perm D) (color : D → Fin 2) :
    Function.Involutive (pairChange p color) := by
  intro x
  let q := prune p (Changes p color)
  by_cases c : color x.val = 0
  · have nxt : color (q x).val ≠ 0 :=
      (other_color (change_next_diff p color x).symm).mp c
    simp only [pairChange, c, ite_true, show color (prune p (Changes p color) x).val ≠ 0 from nxt,
      ite_false, Equiv.symm_apply_apply]
  · have prev : color (q.symm x).val = 0 := by
      have neq := change_next_diff p color (q.symm x)
      change color (q (q.symm x)).val ≠ color (q.symm x).val at neq
      rw [q.apply_symm_apply] at neq
      exact (other_color neq.symm).mpr c
    simp only [pairChange, c, ite_false, show color ((prune p (Changes p color)).symm x).val = 0 from prev,
      ite_true, Equiv.apply_symm_apply]

private theorem change_pair_color {D : Type} [Finite D] (p : Perm D) (color : D → Fin 2)
    (x : Subtype (Changes p color)) : color (pairChange p color x).val ≠ color x.val := by
  let q := prune p (Changes p color)
  by_cases c : color x.val = 0
  · simpa only [pairChange, c, ite_true] using change_next_diff p color x
  · have neq := change_next_diff p color (q.symm x)
    change color (q (q.symm x)).val ≠ color (q.symm x).val at neq
    rw [q.apply_symm_apply] at neq
    simpa only [pairChange, c, ite_false] using neq.symm

variable {D : Type} [Finite D] (walk : Perm D) (color : D → Fin 2)

abbrev Site := Subtype (Changes walk color)

noncomputable def mate : Perm (Site walk color) :=
  ⟨pairChange walk color,pairChange walk color,change_pair_invol walk color,change_pair_invol walk color⟩

theorem mate_involutive : Function.Involutive (mate walk color) := change_pair_invol walk color

theorem mate_color (x : Site walk color) : color (mate walk color x).val ≠ color x.val :=
  change_pair_color walk color x

theorem mate_first (x : Site walk color) (zero : color x.val = 0) :
    mate walk color x = prune walk (Changes walk color) x := by
  change pairChange walk color x = _
  simp only [pairChange, zero, ite_true]

private noncomputable def zeroSites : Finset (Site walk color) := by
  classical
  let _ : Fintype (Site walk color) := Fintype.ofFinite _
  exact Finset.univ.filter (fun x => color x.val = 0)

private theorem mem_zero (x : Site walk color) : x ∈ zeroSites walk color ↔ color x.val = 0 := by
  classical
  simp [zeroSites]

noncomputable def pairs : List (Site walk color × Site walk color) :=
  (zeroSites walk color).toList.map (fun x => (x,mate walk color x))

theorem ends_pairs :
    ends (pairs walk color) = (zeroSites walk color).toList.flatMap (fun x => [x,mate walk color x]) := by
  simp only [pairs, ends, List.flatMap_map]

theorem pairs_nodup : (ends (pairs walk color)).Nodup := by
  rw [ends_pairs]
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro x _
    have ne : x ≠ mate walk color x := fun e =>
      mate_color walk color x (congrArg (fun y : Site walk color => color y.val) e.symm)
    simp [ne]
  · apply (Finset.nodup_toList (zeroSites walk color)).imp_of_mem
    intro a b ha hb ne
    change List.Disjoint [a, mate walk color a] [b, mate walk color b]
    have aZero := (mem_zero walk color a).mp (Finset.mem_toList.mp ha)
    have bZero := (mem_zero walk color b).mp (Finset.mem_toList.mp hb)
    have cross (x y : Site walk color) (hx : color x.val = 0) (hy : color y.val = 0) :
        x ≠ mate walk color y := by
      intro e
      apply mate_color walk color y
      rw [← e, hx, hy]
    rw [List.disjoint_left]
    intro x left right
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left right
    rcases left with e | e <;> subst x <;> rcases right with e | e
    · exact ne e
    · exact cross a b aZero bZero e
    · exact cross b a bZero aZero e.symm
    · exact ne ((mate walk color).injective e)

theorem pairs_cover (x : Site walk color) : x ∈ ends (pairs walk color) := by
  rw [ends_pairs]
  apply List.mem_flatMap.mpr
  by_cases zero : color x.val = 0
  · exact ⟨x,Finset.mem_toList.mpr ((mem_zero walk color x).mpr zero),by simp⟩
  · have other := (other_color (mate_color walk color x)).mpr zero
    refine ⟨mate walk color x,Finset.mem_toList.mpr ((mem_zero walk color _).mpr other),?_⟩
    rw [mate_involutive]
    simp

theorem pairs_first {e : D × D} (member : e ∈ onPairs Subtype.val (pairs walk color)) :
    ∃ n, First walk (Changes walk color) e.1 n ∧ (walk^n) e.1 = e.2 := by
  obtain ⟨ab,mem,rfl⟩ := List.mem_map.mp member
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have zero := (mem_zero walk color x).mp (Finset.mem_toList.mp hx)
  refine ⟨_,len_spec walk (Changes walk color) x,?_⟩
  rw [mate_first walk color x zero]
  exact (prune_spec walk (Changes walk color) x).symm

theorem pairs_switches [DecidableEq D] : switches (pairs walk color) = mate walk color := by
  classical
  apply switches_eq_of_pairs _ _ (pairs_nodup walk color)
  · intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,mate_involutive walk color x⟩
  · exact fun x h => (h (pairs_cover walk color x)).elim

#print axioms pairs_cover

end AK3.SSeven.QfLongCancellation.FactorSites
