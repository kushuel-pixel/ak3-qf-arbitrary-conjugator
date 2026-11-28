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

theorem original_row_80 (b : Fin 210) :
    (graph false false).weight 80 b ≤ (clipped candidate transpose edgeCap).weight 80 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 80) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 80 c := by
    decide +kernel
  exact checked b
#print axioms original_row_80

theorem original_row_81 (b : Fin 210) :
    (graph false false).weight 81 b ≤ (clipped candidate transpose edgeCap).weight 81 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 81) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 81 c := by
    decide +kernel
  exact checked b
#print axioms original_row_81

theorem original_row_82 (b : Fin 210) :
    (graph false false).weight 82 b ≤ (clipped candidate transpose edgeCap).weight 82 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 82) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 82 c := by
    decide +kernel
  exact checked b
#print axioms original_row_82

theorem original_row_83 (b : Fin 210) :
    (graph false false).weight 83 b ≤ (clipped candidate transpose edgeCap).weight 83 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 83) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 83 c := by
    decide +kernel
  exact checked b
#print axioms original_row_83

theorem original_row_84 (b : Fin 210) :
    (graph false false).weight 84 b ≤ (clipped candidate transpose edgeCap).weight 84 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 84) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 84 c := by
    decide +kernel
  exact checked b
#print axioms original_row_84

end AK3.KernelTrial.CentralizerY
