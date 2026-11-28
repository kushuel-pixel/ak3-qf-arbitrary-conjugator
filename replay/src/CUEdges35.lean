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

theorem original_row_175 (b : Fin 210) :
    (graph false true).weight 175 b ≤ (clipped candidate transpose edgeCap).weight 175 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 175) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 175 c := by
    decide +kernel
  exact checked b
#print axioms original_row_175

theorem original_row_176 (b : Fin 210) :
    (graph false true).weight 176 b ≤ (clipped candidate transpose edgeCap).weight 176 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 176) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 176 c := by
    decide +kernel
  exact checked b
#print axioms original_row_176

theorem original_row_177 (b : Fin 210) :
    (graph false true).weight 177 b ≤ (clipped candidate transpose edgeCap).weight 177 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 177) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 177 c := by
    decide +kernel
  exact checked b
#print axioms original_row_177

theorem original_row_178 (b : Fin 210) :
    (graph false true).weight 178 b ≤ (clipped candidate transpose edgeCap).weight 178 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 178) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 178 c := by
    decide +kernel
  exact checked b
#print axioms original_row_178

theorem original_row_179 (b : Fin 210) :
    (graph false true).weight 179 b ≤ (clipped candidate transpose edgeCap).weight 179 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 179) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 179 c := by
    decide +kernel
  exact checked b
#print axioms original_row_179

end AK3.KernelTrial.BatchCU
