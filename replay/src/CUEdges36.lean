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

theorem original_row_180 (b : Fin 210) :
    (graph false true).weight 180 b ≤ (clipped candidate transpose edgeCap).weight 180 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 180) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 180 c := by
    decide +kernel
  exact checked b
#print axioms original_row_180

theorem original_row_181 (b : Fin 210) :
    (graph false true).weight 181 b ≤ (clipped candidate transpose edgeCap).weight 181 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 181) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 181 c := by
    decide +kernel
  exact checked b
#print axioms original_row_181

theorem original_row_182 (b : Fin 210) :
    (graph false true).weight 182 b ≤ (clipped candidate transpose edgeCap).weight 182 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 182) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 182 c := by
    decide +kernel
  exact checked b
#print axioms original_row_182

theorem original_row_183 (b : Fin 210) :
    (graph false true).weight 183 b ≤ (clipped candidate transpose edgeCap).weight 183 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 183) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 183 c := by
    decide +kernel
  exact checked b
#print axioms original_row_183

theorem original_row_184 (b : Fin 210) :
    (graph false true).weight 184 b ≤ (clipped candidate transpose edgeCap).weight 184 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 184) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 184 c := by
    decide +kernel
  exact checked b
#print axioms original_row_184

end AK3.KernelTrial.BatchCU
