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

theorem original_row_85 (b : Fin 210) :
    (graph false true).weight 85 b ≤ (clipped candidate transpose edgeCap).weight 85 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 85) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 85 c := by
    decide +kernel
  exact checked b
#print axioms original_row_85

theorem original_row_86 (b : Fin 210) :
    (graph false true).weight 86 b ≤ (clipped candidate transpose edgeCap).weight 86 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 86) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 86 c := by
    decide +kernel
  exact checked b
#print axioms original_row_86

theorem original_row_87 (b : Fin 210) :
    (graph false true).weight 87 b ≤ (clipped candidate transpose edgeCap).weight 87 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 87) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 87 c := by
    decide +kernel
  exact checked b
#print axioms original_row_87

theorem original_row_88 (b : Fin 210) :
    (graph false true).weight 88 b ≤ (clipped candidate transpose edgeCap).weight 88 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 88) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 88 c := by
    decide +kernel
  exact checked b
#print axioms original_row_88

theorem original_row_89 (b : Fin 210) :
    (graph false true).weight 89 b ≤ (clipped candidate transpose edgeCap).weight 89 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 89) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 89 c := by
    decide +kernel
  exact checked b
#print axioms original_row_89

end AK3.KernelTrial.BatchCU
