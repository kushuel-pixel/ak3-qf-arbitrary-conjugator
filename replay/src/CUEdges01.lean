import CUData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchCU
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 210) :
    (graph false true).weight a b =
      graphWeight false (corner false true a) (corner false true b) := by
  simp [Graph.weight, graph]

theorem original_row_5 (b : Fin 210) :
    (graph false true).weight 5 b ≤ (clipped candidate transpose edgeCap).weight 5 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 5) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 5 c := by
    decide +kernel
  exact checked b
#print axioms original_row_5

theorem original_row_6 (b : Fin 210) :
    (graph false true).weight 6 b ≤ (clipped candidate transpose edgeCap).weight 6 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 6) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 6 c := by
    decide +kernel
  exact checked b
#print axioms original_row_6

theorem original_row_7 (b : Fin 210) :
    (graph false true).weight 7 b ≤ (clipped candidate transpose edgeCap).weight 7 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 7) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 7 c := by
    decide +kernel
  exact checked b
#print axioms original_row_7

theorem original_row_8 (b : Fin 210) :
    (graph false true).weight 8 b ≤ (clipped candidate transpose edgeCap).weight 8 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 8) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 8 c := by
    decide +kernel
  exact checked b
#print axioms original_row_8

theorem original_row_9 (b : Fin 210) :
    (graph false true).weight 9 b ≤ (clipped candidate transpose edgeCap).weight 9 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 9) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 9 c := by
    decide +kernel
  exact checked b
#print axioms original_row_9

end AK3.KernelTrial.BatchCU
