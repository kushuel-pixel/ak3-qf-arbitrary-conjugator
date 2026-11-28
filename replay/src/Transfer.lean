import Anchored
namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks
set_option autoImplicit false

/-- A graph certificate may bound the original edge weights pointwise.
Matching the charges preserves which walks are charged zero. -/
theorem transportWalk {n : ℕ} {original bound : Graph n}
    (charges : ∀ x, original.residue x = bound.residue x)
    (weights : ∀ a b, original.weight a b ≤ bound.weight a b)
    {k : ℕ} {a b : Fin n} {q : ZMod 5} {w : ℤ} (path : Walk original k a b q w) :
    Walk bound k a b q w := by
  induction path with
  | nil a => exact .nil a
  | @snoc k a b c q w v prior edge ih =>
    rw [charges b]
    exact .snoc ih (edge.trans (weights b c))

#print axioms transportWalk
end AK3.KernelTrial

