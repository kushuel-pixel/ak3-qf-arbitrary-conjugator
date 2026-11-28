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

theorem original_row_70 (b : Fin 210) :
    (graph false true).weight 70 b ≤ (clipped candidate transpose edgeCap).weight 70 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 70) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 70 c := by
    decide +kernel
  exact checked b
#print axioms original_row_70

theorem original_row_71 (b : Fin 210) :
    (graph false true).weight 71 b ≤ (clipped candidate transpose edgeCap).weight 71 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 71) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 71 c := by
    decide +kernel
  exact checked b
#print axioms original_row_71

theorem original_row_72 (b : Fin 210) :
    (graph false true).weight 72 b ≤ (clipped candidate transpose edgeCap).weight 72 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 72) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 72 c := by
    decide +kernel
  exact checked b
#print axioms original_row_72

theorem original_row_73 (b : Fin 210) :
    (graph false true).weight 73 b ≤ (clipped candidate transpose edgeCap).weight 73 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 73) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 73 c := by
    decide +kernel
  exact checked b
#print axioms original_row_73

theorem original_row_74 (b : Fin 210) :
    (graph false true).weight 74 b ≤ (clipped candidate transpose edgeCap).weight 74 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 74) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 74 c := by
    decide +kernel
  exact checked b
#print axioms original_row_74

end AK3.KernelTrial.BatchCU
