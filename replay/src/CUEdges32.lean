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

theorem original_row_160 (b : Fin 210) :
    (graph false true).weight 160 b ≤ (clipped candidate transpose edgeCap).weight 160 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 160) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 160 c := by
    decide +kernel
  exact checked b
#print axioms original_row_160

theorem original_row_161 (b : Fin 210) :
    (graph false true).weight 161 b ≤ (clipped candidate transpose edgeCap).weight 161 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 161) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 161 c := by
    decide +kernel
  exact checked b
#print axioms original_row_161

theorem original_row_162 (b : Fin 210) :
    (graph false true).weight 162 b ≤ (clipped candidate transpose edgeCap).weight 162 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 162) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 162 c := by
    decide +kernel
  exact checked b
#print axioms original_row_162

theorem original_row_163 (b : Fin 210) :
    (graph false true).weight 163 b ≤ (clipped candidate transpose edgeCap).weight 163 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 163) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 163 c := by
    decide +kernel
  exact checked b
#print axioms original_row_163

theorem original_row_164 (b : Fin 210) :
    (graph false true).weight 164 b ≤ (clipped candidate transpose edgeCap).weight 164 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 164) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 164 c := by
    decide +kernel
  exact checked b
#print axioms original_row_164

end AK3.KernelTrial.BatchCU
