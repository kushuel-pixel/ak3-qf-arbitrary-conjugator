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

theorem original_row_175 (b : Fin 218) :
    (graph true true).weight 175 b ≤ (clipped candidate transpose edgeCap).weight 175 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 175) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 175 c := by
    decide +kernel
  exact checked b
#print axioms original_row_175

theorem original_row_176 (b : Fin 218) :
    (graph true true).weight 176 b ≤ (clipped candidate transpose edgeCap).weight 176 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 176) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 176 c := by
    decide +kernel
  exact checked b
#print axioms original_row_176

theorem original_row_177 (b : Fin 218) :
    (graph true true).weight 177 b ≤ (clipped candidate transpose edgeCap).weight 177 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 177) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 177 c := by
    decide +kernel
  exact checked b
#print axioms original_row_177

theorem original_row_178 (b : Fin 218) :
    (graph true true).weight 178 b ≤ (clipped candidate transpose edgeCap).weight 178 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 178) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 178 c := by
    decide +kernel
  exact checked b
#print axioms original_row_178

theorem original_row_179 (b : Fin 218) :
    (graph true true).weight 179 b ≤ (clipped candidate transpose edgeCap).weight 179 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 179) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 179 c := by
    decide +kernel
  exact checked b
#print axioms original_row_179

end AK3.KernelTrial.BatchDU
