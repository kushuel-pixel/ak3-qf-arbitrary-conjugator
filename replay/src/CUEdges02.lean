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

theorem original_row_10 (b : Fin 210) :
    (graph false true).weight 10 b ≤ (clipped candidate transpose edgeCap).weight 10 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 10) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 10 c := by
    decide +kernel
  exact checked b
#print axioms original_row_10

theorem original_row_11 (b : Fin 210) :
    (graph false true).weight 11 b ≤ (clipped candidate transpose edgeCap).weight 11 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 11) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 11 c := by
    decide +kernel
  exact checked b
#print axioms original_row_11

theorem original_row_12 (b : Fin 210) :
    (graph false true).weight 12 b ≤ (clipped candidate transpose edgeCap).weight 12 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 12) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 12 c := by
    decide +kernel
  exact checked b
#print axioms original_row_12

theorem original_row_13 (b : Fin 210) :
    (graph false true).weight 13 b ≤ (clipped candidate transpose edgeCap).weight 13 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 13) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 13 c := by
    decide +kernel
  exact checked b
#print axioms original_row_13

theorem original_row_14 (b : Fin 210) :
    (graph false true).weight 14 b ≤ (clipped candidate transpose edgeCap).weight 14 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 14) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 14 c := by
    decide +kernel
  exact checked b
#print axioms original_row_14

end AK3.KernelTrial.BatchCU
