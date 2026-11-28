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

theorem original_row_5 (b : Fin 210) :
    (graph false false).weight 5 b ≤ (clipped candidate transpose edgeCap).weight 5 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 5) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 5 c := by
    decide +kernel
  exact checked b
#print axioms original_row_5

theorem original_row_6 (b : Fin 210) :
    (graph false false).weight 6 b ≤ (clipped candidate transpose edgeCap).weight 6 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 6) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 6 c := by
    decide +kernel
  exact checked b
#print axioms original_row_6

theorem original_row_7 (b : Fin 210) :
    (graph false false).weight 7 b ≤ (clipped candidate transpose edgeCap).weight 7 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 7) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 7 c := by
    decide +kernel
  exact checked b
#print axioms original_row_7

theorem original_row_8 (b : Fin 210) :
    (graph false false).weight 8 b ≤ (clipped candidate transpose edgeCap).weight 8 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 8) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 8 c := by
    decide +kernel
  exact checked b
#print axioms original_row_8

theorem original_row_9 (b : Fin 210) :
    (graph false false).weight 9 b ≤ (clipped candidate transpose edgeCap).weight 9 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 9) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 9 c := by
    decide +kernel
  exact checked b
#print axioms original_row_9

end AK3.KernelTrial.CentralizerY
