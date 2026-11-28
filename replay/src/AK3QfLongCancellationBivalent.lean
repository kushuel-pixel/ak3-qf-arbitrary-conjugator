import AK3QfLongCancellationPrunePairs
import AK3QfLongCancellationSpliceEuler

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type}

def withoutPair (a b : D) (x : D) : Prop := x ≠ a ∧ x ≠ b

theorem Splice.retained_nodup {a b : D} {old new : List (D × D)}
    (h : Splice a b old new) (nd : (ends old).Nodup) : (ends new).Nodup :=
  (h.endpoints.nodup_iff.mpr nd).of_cons.of_cons

theorem Splice.retained_support {a b : D} {old new : List (D × D)}
    (h : Splice a b old new) (nd : (ends old).Nodup) :
    ∀ x ∈ ends new, withoutPair a b x := by
  have distinct := h.endpoints.nodup_iff.mpr nd
  intro x member
  exact ⟨fun eq => distinct.notMem (List.mem_cons_of_mem _ (eq ▸ member)),
    fun eq => distinct.of_cons.notMem (eq ▸ member)⟩

theorem Splice.retained_cover {a b : D} {old new : List (D × D)}
    (h : Splice a b old new) (cover : ∀ x : D, x ∈ ends old) :
    ∀ x : D, withoutPair a b x → x ∈ ends new := by
  intro x hx
  have hit := h.endpoints.mem_iff.mpr (cover x)
  rcases List.mem_cons.mp hit with eq | rest
  · exact (hx.1 eq).elim
  rcases List.mem_cons.mp rest with eq | rest
  · exact (hx.2 eq).elim
  · exact rest

variable [Finite D] [DecidableEq D]

/-- Suppress the two positions of a bivalent face in the dual rotation.
The splice and the subsequent first-return pruning preserve zero defect. -/
theorem suppress_bivalent (p : Perm D) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs) (zero : eulerDefect p pairs = 0)
    (a b : D) (ne : a ≠ b) (ab : faces p pairs a = b) (ba : faces p pairs b = a) :
    ∃ (remaining : List (D × D)) (support : ∀ x ∈ ends remaining, withoutPair a b x),
      Splice a b pairs remaining ∧
      (∀ x : Subtype (withoutPair a b), x ∈ ends (restrictPairs _ remaining support)) ∧
      (ends (restrictPairs _ remaining support)).Nodup ∧
      faces (faces p pairs * swap a b) remaining a = a ∧
      faces (faces p pairs * swap a b) remaining b = b ∧
      eulerDefect (prune (faces (faces p pairs * swap a b) remaining) (withoutPair a b))
        (restrictPairs _ remaining support) = 0 := by
  obtain ⟨remaining,splice⟩ := Splice.exists_of_mem (cover a) (cover b) ne
  let q := faces p pairs
  have same : q.SameCycle a b := ⟨1,by simpa using ab⟩
  have dualZero := (gap_dual p pairs nd).trans zero
  have turnZero := splice.euler_zero q same nd dualZero
  have ndRest := splice.retained_nodup nd
  let support := splice.retained_support nd
  have backZero := (gap_dual (q * swap a b) remaining ndRest).trans turnZero
  have fixa : switches remaining a = a := switches_fixed (fun m => (support a m).1 rfl)
  have fixb : switches remaining b = b := switches_fixed (fun m => (support b m).2 rfl)
  have removeA : faces (q * swap a b) remaining a = a := by
    rw [faces, Perm.mul_apply, fixa, Perm.mul_apply, swap_apply_left]
    exact ba
  have removeB : faces (q * swap a b) remaining b = b := by
    rw [faces, Perm.mul_apply, fixb, Perm.mul_apply, swap_apply_right]
    exact ab
  refine ⟨remaining,support,splice,?_,restrictPairs_nodup _ _ _ ndRest,removeA,removeB,
    (prune_pairs _ _ _ _ ndRest).trans backZero⟩
  intro x
  have h := splice.retained_cover cover x.val x.property
  rw [← restrictPairs_val _ remaining support, ends_onPairs] at h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  exact (show y = x from Subtype.ext eq) ▸ hy

#print axioms suppress_bivalent

end AK3.SSeven.QfLongCancellation
