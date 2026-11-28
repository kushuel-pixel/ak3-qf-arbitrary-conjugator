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

theorem original_row_140 (b : Fin 210) :
    (graph false true).weight 140 b ≤ (clipped candidate transpose edgeCap).weight 140 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 140) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 140 c := by
    decide +kernel
  exact checked b
#print axioms original_row_140

theorem original_row_141 (b : Fin 210) :
    (graph false true).weight 141 b ≤ (clipped candidate transpose edgeCap).weight 141 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 141) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 141 c := by
    decide +kernel
  exact checked b
#print axioms original_row_141

theorem original_row_142 (b : Fin 210) :
    (graph false true).weight 142 b ≤ (clipped candidate transpose edgeCap).weight 142 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 142) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 142 c := by
    decide +kernel
  exact checked b
#print axioms original_row_142

theorem original_row_143 (b : Fin 210) :
    (graph false true).weight 143 b ≤ (clipped candidate transpose edgeCap).weight 143 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 143) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 143 c := by
    decide +kernel
  exact checked b
#print axioms original_row_143

theorem original_row_144 (b : Fin 210) :
    (graph false true).weight 144 b ≤ (clipped candidate transpose edgeCap).weight 144 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 144) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 144 c := by
    decide +kernel
  exact checked b
#print axioms original_row_144

end AK3.KernelTrial.BatchCU
