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

theorem original_row_105 (b : Fin 210) :
    (graph false true).weight 105 b ≤ (clipped candidate transpose edgeCap).weight 105 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 105) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 105 c := by
    decide +kernel
  exact checked b
#print axioms original_row_105

theorem original_row_106 (b : Fin 210) :
    (graph false true).weight 106 b ≤ (clipped candidate transpose edgeCap).weight 106 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 106) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 106 c := by
    decide +kernel
  exact checked b
#print axioms original_row_106

theorem original_row_107 (b : Fin 210) :
    (graph false true).weight 107 b ≤ (clipped candidate transpose edgeCap).weight 107 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 107) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 107 c := by
    decide +kernel
  exact checked b
#print axioms original_row_107

theorem original_row_108 (b : Fin 210) :
    (graph false true).weight 108 b ≤ (clipped candidate transpose edgeCap).weight 108 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 108) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 108 c := by
    decide +kernel
  exact checked b
#print axioms original_row_108

theorem original_row_109 (b : Fin 210) :
    (graph false true).weight 109 b ≤ (clipped candidate transpose edgeCap).weight 109 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 109) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 109 c := by
    decide +kernel
  exact checked b
#print axioms original_row_109

end AK3.KernelTrial.BatchCU
