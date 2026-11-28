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

theorem original_row_135 (b : Fin 210) :
    (graph false true).weight 135 b ≤ (clipped candidate transpose edgeCap).weight 135 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 135) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 135 c := by
    decide +kernel
  exact checked b
#print axioms original_row_135

theorem original_row_136 (b : Fin 210) :
    (graph false true).weight 136 b ≤ (clipped candidate transpose edgeCap).weight 136 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 136) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 136 c := by
    decide +kernel
  exact checked b
#print axioms original_row_136

theorem original_row_137 (b : Fin 210) :
    (graph false true).weight 137 b ≤ (clipped candidate transpose edgeCap).weight 137 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 137) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 137 c := by
    decide +kernel
  exact checked b
#print axioms original_row_137

theorem original_row_138 (b : Fin 210) :
    (graph false true).weight 138 b ≤ (clipped candidate transpose edgeCap).weight 138 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 138) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 138 c := by
    decide +kernel
  exact checked b
#print axioms original_row_138

theorem original_row_139 (b : Fin 210) :
    (graph false true).weight 139 b ≤ (clipped candidate transpose edgeCap).weight 139 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 139) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 139 c := by
    decide +kernel
  exact checked b
#print axioms original_row_139

end AK3.KernelTrial.BatchCU
