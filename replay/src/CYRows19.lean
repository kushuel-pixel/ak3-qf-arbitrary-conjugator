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

theorem original_row_95 (b : Fin 210) :
    (graph false false).weight 95 b ≤ (clipped candidate transpose edgeCap).weight 95 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 95) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 95 c := by
    decide +kernel
  exact checked b
#print axioms original_row_95

theorem original_row_96 (b : Fin 210) :
    (graph false false).weight 96 b ≤ (clipped candidate transpose edgeCap).weight 96 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 96) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 96 c := by
    decide +kernel
  exact checked b
#print axioms original_row_96

theorem original_row_97 (b : Fin 210) :
    (graph false false).weight 97 b ≤ (clipped candidate transpose edgeCap).weight 97 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 97) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 97 c := by
    decide +kernel
  exact checked b
#print axioms original_row_97

theorem original_row_98 (b : Fin 210) :
    (graph false false).weight 98 b ≤ (clipped candidate transpose edgeCap).weight 98 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 98) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 98 c := by
    decide +kernel
  exact checked b
#print axioms original_row_98

theorem original_row_99 (b : Fin 210) :
    (graph false false).weight 99 b ≤ (clipped candidate transpose edgeCap).weight 99 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 99) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 99 c := by
    decide +kernel
  exact checked b
#print axioms original_row_99

end AK3.KernelTrial.CentralizerY
