import DYData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchDY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 218) :
    (graph true false).weight a b =
      graphWeight true (corner true false a) (corner true false b) := by
  simp [Graph.weight, graph]

theorem original_row_195 (b : Fin 218) :
    (graph true false).weight 195 b ≤ (clipped candidate transpose edgeCap).weight 195 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 195) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 195 c := by
    decide +kernel
  exact checked b
#print axioms original_row_195

theorem original_row_196 (b : Fin 218) :
    (graph true false).weight 196 b ≤ (clipped candidate transpose edgeCap).weight 196 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 196) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 196 c := by
    decide +kernel
  exact checked b
#print axioms original_row_196

theorem original_row_197 (b : Fin 218) :
    (graph true false).weight 197 b ≤ (clipped candidate transpose edgeCap).weight 197 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 197) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 197 c := by
    decide +kernel
  exact checked b
#print axioms original_row_197

theorem original_row_198 (b : Fin 218) :
    (graph true false).weight 198 b ≤ (clipped candidate transpose edgeCap).weight 198 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 198) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 198 c := by
    decide +kernel
  exact checked b
#print axioms original_row_198

theorem original_row_199 (b : Fin 218) :
    (graph true false).weight 199 b ≤ (clipped candidate transpose edgeCap).weight 199 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 199) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 199 c := by
    decide +kernel
  exact checked b
#print axioms original_row_199

end AK3.KernelTrial.BatchDY
