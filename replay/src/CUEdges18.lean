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

theorem original_row_90 (b : Fin 210) :
    (graph false true).weight 90 b ≤ (clipped candidate transpose edgeCap).weight 90 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 90) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 90 c := by
    decide +kernel
  exact checked b
#print axioms original_row_90

theorem original_row_91 (b : Fin 210) :
    (graph false true).weight 91 b ≤ (clipped candidate transpose edgeCap).weight 91 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 91) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 91 c := by
    decide +kernel
  exact checked b
#print axioms original_row_91

theorem original_row_92 (b : Fin 210) :
    (graph false true).weight 92 b ≤ (clipped candidate transpose edgeCap).weight 92 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 92) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 92 c := by
    decide +kernel
  exact checked b
#print axioms original_row_92

theorem original_row_93 (b : Fin 210) :
    (graph false true).weight 93 b ≤ (clipped candidate transpose edgeCap).weight 93 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 93) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 93 c := by
    decide +kernel
  exact checked b
#print axioms original_row_93

theorem original_row_94 (b : Fin 210) :
    (graph false true).weight 94 b ≤ (clipped candidate transpose edgeCap).weight 94 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 94) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 94 c := by
    decide +kernel
  exact checked b
#print axioms original_row_94

end AK3.KernelTrial.BatchCU
