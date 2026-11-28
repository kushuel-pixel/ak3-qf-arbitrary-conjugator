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

theorem original_row_120 (b : Fin 210) :
    (graph false false).weight 120 b ≤ (clipped candidate transpose edgeCap).weight 120 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 120) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 120 c := by
    decide +kernel
  exact checked b
#print axioms original_row_120

theorem original_row_121 (b : Fin 210) :
    (graph false false).weight 121 b ≤ (clipped candidate transpose edgeCap).weight 121 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 121) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 121 c := by
    decide +kernel
  exact checked b
#print axioms original_row_121

theorem original_row_122 (b : Fin 210) :
    (graph false false).weight 122 b ≤ (clipped candidate transpose edgeCap).weight 122 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 122) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 122 c := by
    decide +kernel
  exact checked b
#print axioms original_row_122

theorem original_row_123 (b : Fin 210) :
    (graph false false).weight 123 b ≤ (clipped candidate transpose edgeCap).weight 123 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 123) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 123 c := by
    decide +kernel
  exact checked b
#print axioms original_row_123

theorem original_row_124 (b : Fin 210) :
    (graph false false).weight 124 b ≤ (clipped candidate transpose edgeCap).weight 124 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 124) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 124 c := by
    decide +kernel
  exact checked b
#print axioms original_row_124

end AK3.KernelTrial.CentralizerY
