import AnnularFiveBridge
import AnnularPeriodicKernel
import Batteries.Tactic.OpenPrivate
namespace AK3.SSeven.QfLongAnnularCertificate
open QfLongCurvatureWalks
open QfLongAnnularData
open private rowSize_positive graphWeight from AnnularPinnedGraph
set_option autoImplicit false
set_option maxRecDepth 30000
/-- Bounded comparison of phases suffices even if an actual interval is
on a power of unbounded length. -/
theorem periodic_length_le {f g : Row} {i : Fin (rowSize f)} {j : Fin (rowSize g)}
    {k : ℕ} (pair : periodicPair f g = true) (direction : factor f i ≠ factor g j)
    (interior : ∀ h < k-1, opposite f g i j h = true) : k ≤ 4 := by
  by_contra! long
  have all : ((List.range 4).all (opposite f g i j)) = true :=
    List.all_eq_true.mpr fun h hh => interior h (by have := List.mem_range.mp hh; omega)
  rw [periodic_break f g i j pair direction] at all
  contradiction

theorem periodic_length_le_of_positions {f g : Row} {i j k : ℕ}
    (pair : periodicPair f g = true) (direction : factor f i ≠ factor g j)
    (interior : ∀ h < k-1, opposite f g i j h = true) : k ≤ 4 := by
  let a : Fin (rowSize f) := ⟨i % rowSize f, Nat.mod_lt _ (rowSize_positive f)⟩
  let b : Fin (rowSize g) := ⟨j % rowSize g, Nat.mod_lt _ (rowSize_positive g)⟩
  exact periodic_length_le (i := a) (j := b) pair
    (by simpa [a, b, factor_project] using direction)
    (fun h hh => by simpa [a, b, opposite_project] using interior h hh)

@[simp] theorem graph_residue (comparison factorU : Bool) (u : Site comparison) :
    (graph comparison factorU).residue u =
      (exponent (corner comparison factorU u).1 (corner comparison factorU u).2 : ZMod 5) := by
  simp [Graph.residue, graph]

theorem allowed_end_le (comparison factorU : Bool) (u v : Site comparison) {k : ℕ}
    (allowed : k ∈ lengths comparison (corner comparison factorU u).1
      (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
      (corner comparison factorU v).2) :
    endWeight comparison (corner comparison factorU u).1 (corner comparison factorU v).1
      (startsAfter (corner comparison factorU u)) (corner comparison factorU v).2 k ≤
      (graph comparison factorU).weight u v := by
  have h := le_max_fold
    (fun k => endWeight comparison (corner comparison factorU u).1
      (corner comparison factorU v).1 (startsAfter (corner comparison factorU u))
      (corner comparison factorU v).2 k) _ floorWeight allowed
  simpa [Graph.weight, graph, graphWeight] using h

theorem centralizer_p_end_le (factorU : Bool) (u v : Site false) (k : ℕ)
    (fp : isP (corner false factorU u).1 = true) (gp : isP (corner false factorU v).1 = true)
    (admitted : alignment false (corner false factorU u).1 (corner false factorU v).1
      (startsAfter (corner false factorU u)) (corner false factorU v).2 = true) :
    endWeight false (corner false factorU u).1 (corner false factorU v).1
      (startsAfter (corner false factorU u)) (corner false factorU v).2 k ≤
      (graph false factorU).weight u v := by
  have member : 1 ∈ lengths false (corner false factorU u).1 (corner false factorU v).1
      (startsAfter (corner false factorU u)) (corner false factorU v).2 := by
    simp [lengths, admitted, fp, gp]
  have bound := allowed_end_le false factorU u v member
  rw [centralizer_p_weight fp gp] at bound ⊢
  exact bound

def mass (comparison : Bool) (f : Row) : ℤ := (masses comparison f).toList.sum

theorem scale_positive (comparison : Bool) : 0 < scale comparison := by
  cases comparison <;> decide +kernel

theorem centralizer_marked_mass (f : Row) (h : marked f = true) :
    2 * scale false < mass false f := by
  revert f
  decide +kernel

theorem comparison_marked_mass (f : Row) (h : marked f = true) :
    2 * scale true ≤ mass true f := by
  revert f
  decide +kernel

theorem comparison_boundary_mass (f : Row) (p : isP f = true) {n : ℕ} (pos : 0 < n) :
    0 < (n : ℤ) * mass true f + mass true 16 := by
  have b : ∀ f : Row, isP f = true → 0 ≤ mass true f ∧ 0 < mass true f + mass true 16 := by
    decide +kernel
  have nbound : (1 : ℤ) ≤ (n : ℤ) := by omega
  have mul := mul_le_mul_of_nonneg_right nbound (b f p).1
  rw [one_mul] at mul
  have pair := (b f p).2
  omega


theorem checked_walks_of_short
    (short : ∀ (comparison factorU : Bool) {k : ℕ}, 3 ≤ k → k ≤ 4 →
      ∀ {a : Site comparison} {w : ℤ}, Walk (graph comparison factorU) k a a 0 w →
        w ≤ ((k : ℤ) - 2) * scale comparison)
    (comparison factorU : Bool) {k : ℕ} (low : 3 ≤ k) (high : k ≤ 5)
    {a : Site comparison} {w : ℤ} (walk : Walk (graph comparison factorU) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale comparison := by
  by_cases hk : k = 5
  · subst k
    have h := kernel_five_walk comparison factorU walk
    norm_num
    exact h
  · exact short comparison factorU low (by omega) walk

#print axioms checked_walks_of_short
#print axioms periodic_length_le_of_positions
#print axioms allowed_end_le
#print axioms centralizer_p_end_le
end AK3.SSeven.QfLongAnnularCertificate
