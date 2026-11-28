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

theorem original_row_120 (b : Fin 218) :
    (graph true true).weight 120 b ≤ (clipped candidate transpose edgeCap).weight 120 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 120) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 120 c := by
    decide +kernel
  exact checked b
#print axioms original_row_120

theorem original_row_121 (b : Fin 218) :
    (graph true true).weight 121 b ≤ (clipped candidate transpose edgeCap).weight 121 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 121) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 121 c := by
    decide +kernel
  exact checked b
#print axioms original_row_121

theorem original_row_122 (b : Fin 218) :
    (graph true true).weight 122 b ≤ (clipped candidate transpose edgeCap).weight 122 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 122) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 122 c := by
    decide +kernel
  exact checked b
#print axioms original_row_122

theorem original_row_123 (b : Fin 218) :
    (graph true true).weight 123 b ≤ (clipped candidate transpose edgeCap).weight 123 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 123) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 123 c := by
    decide +kernel
  exact checked b
#print axioms original_row_123

theorem original_row_124 (b : Fin 218) :
    (graph true true).weight 124 b ≤ (clipped candidate transpose edgeCap).weight 124 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 124) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 124 c := by
    decide +kernel
  exact checked b
#print axioms original_row_124

end AK3.KernelTrial.BatchDU
