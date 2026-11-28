import CYGraphData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.CentralizerY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 210) :
    (graph false false).weight a b =
      graphWeight false (corner false false a) (corner false false b) := by
  simp [Graph.weight, graph]

theorem original_row_130 (b : Fin 210) :
    (graph false false).weight 130 b ≤ (clipped candidate transpose edgeCap).weight 130 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 130) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 130 c := by
    decide +kernel
  exact checked b
#print axioms original_row_130

theorem original_row_131 (b : Fin 210) :
    (graph false false).weight 131 b ≤ (clipped candidate transpose edgeCap).weight 131 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 131) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 131 c := by
    decide +kernel
  exact checked b
#print axioms original_row_131

theorem original_row_132 (b : Fin 210) :
    (graph false false).weight 132 b ≤ (clipped candidate transpose edgeCap).weight 132 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 132) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 132 c := by
    decide +kernel
  exact checked b
#print axioms original_row_132

theorem original_row_133 (b : Fin 210) :
    (graph false false).weight 133 b ≤ (clipped candidate transpose edgeCap).weight 133 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 133) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 133 c := by
    decide +kernel
  exact checked b
#print axioms original_row_133

theorem original_row_134 (b : Fin 210) :
    (graph false false).weight 134 b ≤ (clipped candidate transpose edgeCap).weight 134 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 134) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 134 c := by
    decide +kernel
  exact checked b
#print axioms original_row_134

end AK3.KernelTrial.CentralizerY
