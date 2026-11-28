import CYCheck18
import CYCheck155

namespace AK3.KernelTrial.CentralizerY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate

theorem both_ends {a : Fin 210} (ha : a = 18 ∨ a = 155) (b : Fin 210) :
    3 * (graph false false).weight a b ≤ 2 * scale false := by
  have hb : (graph false false).weight a b ≤ (clipped candidate transpose edgeCap).weight a b := by
    rcases ha with rfl | rfl
    · exact original_row_18 b
    · exact original_row_155 b
  rw [clipped_weight] at hb
  have hc : (graph false false).weight a b ≤ edgeCap := hb.trans (min_le_left _ _)
  have capBound : 3 * edgeCap ≤ 2 * scale false := by decide +kernel
  omega

theorem both_walks
    (edges : ∀ a b, (graph false false).weight a b ≤ (clipped candidate transpose edgeCap).weight a b)
    {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) {a : Fin 210} (ha : a = 18 ∨ a = 155)
    {w : ℤ} (walk : Walk (graph false false) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale false := by
  rcases ha with rfl | rfl
  · exact Seed18.checked_original_walk edges lo hi walk
  · exact Seed155.checked_original_walk edges lo hi walk

open Lean in
run_cmd do
  for decl in [``both_ends, ``both_walks] do
    let axs ← collectAxioms decl
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}: {axs}"
#print axioms both_ends
#print axioms both_walks
end AK3.KernelTrial.CentralizerY

