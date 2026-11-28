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

theorem original_row_155 (b : Fin 218) :
    (graph true true).weight 155 b ≤ (clipped candidate transpose edgeCap).weight 155 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 155) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 155 c := by
    decide +kernel
  exact checked b
#print axioms original_row_155

theorem original_row_156 (b : Fin 218) :
    (graph true true).weight 156 b ≤ (clipped candidate transpose edgeCap).weight 156 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 156) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 156 c := by
    decide +kernel
  exact checked b
#print axioms original_row_156

theorem original_row_157 (b : Fin 218) :
    (graph true true).weight 157 b ≤ (clipped candidate transpose edgeCap).weight 157 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 157) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 157 c := by
    decide +kernel
  exact checked b
#print axioms original_row_157

theorem original_row_158 (b : Fin 218) :
    (graph true true).weight 158 b ≤ (clipped candidate transpose edgeCap).weight 158 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 158) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 158 c := by
    decide +kernel
  exact checked b
#print axioms original_row_158

theorem original_row_159 (b : Fin 218) :
    (graph true true).weight 159 b ≤ (clipped candidate transpose edgeCap).weight 159 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 159) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 159 c := by
    decide +kernel
  exact checked b
#print axioms original_row_159

end AK3.KernelTrial.BatchDU
