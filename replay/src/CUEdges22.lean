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

theorem original_row_110 (b : Fin 210) :
    (graph false true).weight 110 b ≤ (clipped candidate transpose edgeCap).weight 110 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 110) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 110 c := by
    decide +kernel
  exact checked b
#print axioms original_row_110

theorem original_row_111 (b : Fin 210) :
    (graph false true).weight 111 b ≤ (clipped candidate transpose edgeCap).weight 111 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 111) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 111 c := by
    decide +kernel
  exact checked b
#print axioms original_row_111

theorem original_row_112 (b : Fin 210) :
    (graph false true).weight 112 b ≤ (clipped candidate transpose edgeCap).weight 112 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 112) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 112 c := by
    decide +kernel
  exact checked b
#print axioms original_row_112

theorem original_row_113 (b : Fin 210) :
    (graph false true).weight 113 b ≤ (clipped candidate transpose edgeCap).weight 113 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 113) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 113 c := by
    decide +kernel
  exact checked b
#print axioms original_row_113

theorem original_row_114 (b : Fin 210) :
    (graph false true).weight 114 b ≤ (clipped candidate transpose edgeCap).weight 114 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 114) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 114 c := by
    decide +kernel
  exact checked b
#print axioms original_row_114

end AK3.KernelTrial.BatchCU
