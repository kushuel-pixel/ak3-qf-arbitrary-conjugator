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

theorem original_row_215 (b : Fin 218) :
    (graph true false).weight 215 b ≤ (clipped candidate transpose edgeCap).weight 215 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 215) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 215 c := by
    decide +kernel
  exact checked b
#print axioms original_row_215

theorem original_row_216 (b : Fin 218) :
    (graph true false).weight 216 b ≤ (clipped candidate transpose edgeCap).weight 216 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 216) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 216 c := by
    decide +kernel
  exact checked b
#print axioms original_row_216

theorem original_row_217 (b : Fin 218) :
    (graph true false).weight 217 b ≤ (clipped candidate transpose edgeCap).weight 217 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 217) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 217 c := by
    decide +kernel
  exact checked b
#print axioms original_row_217

end AK3.KernelTrial.BatchDY
