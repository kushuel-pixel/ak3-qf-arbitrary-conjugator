import DUData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchDU
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 218) :
    (graph true true).weight a b =
      graphWeight true (corner true true a) (corner true true b) := by
  simp [Graph.weight, graph]

theorem original_row_215 (b : Fin 218) :
    (graph true true).weight 215 b ≤ (clipped candidate transpose edgeCap).weight 215 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 215) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 215 c := by
    decide +kernel
  exact checked b
#print axioms original_row_215

theorem original_row_216 (b : Fin 218) :
    (graph true true).weight 216 b ≤ (clipped candidate transpose edgeCap).weight 216 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 216) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 216 c := by
    decide +kernel
  exact checked b
#print axioms original_row_216

theorem original_row_217 (b : Fin 218) :
    (graph true true).weight 217 b ≤ (clipped candidate transpose edgeCap).weight 217 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 217) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 217 c := by
    decide +kernel
  exact checked b
#print axioms original_row_217

end AK3.KernelTrial.BatchDU
