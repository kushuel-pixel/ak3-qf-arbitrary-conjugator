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

theorem original_row_125 (b : Fin 210) :
    (graph false true).weight 125 b ≤ (clipped candidate transpose edgeCap).weight 125 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 125) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 125 c := by
    decide +kernel
  exact checked b
#print axioms original_row_125

theorem original_row_126 (b : Fin 210) :
    (graph false true).weight 126 b ≤ (clipped candidate transpose edgeCap).weight 126 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 126) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 126 c := by
    decide +kernel
  exact checked b
#print axioms original_row_126

theorem original_row_127 (b : Fin 210) :
    (graph false true).weight 127 b ≤ (clipped candidate transpose edgeCap).weight 127 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 127) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 127 c := by
    decide +kernel
  exact checked b
#print axioms original_row_127

theorem original_row_128 (b : Fin 210) :
    (graph false true).weight 128 b ≤ (clipped candidate transpose edgeCap).weight 128 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 128) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 128 c := by
    decide +kernel
  exact checked b
#print axioms original_row_128

theorem original_row_129 (b : Fin 210) :
    (graph false true).weight 129 b ≤ (clipped candidate transpose edgeCap).weight 129 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 129) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 129 c := by
    decide +kernel
  exact checked b
#print axioms original_row_129

end AK3.KernelTrial.BatchCU
