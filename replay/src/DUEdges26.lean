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

theorem original_row_130 (b : Fin 218) :
    (graph true true).weight 130 b ≤ (clipped candidate transpose edgeCap).weight 130 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 130) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 130 c := by
    decide +kernel
  exact checked b
#print axioms original_row_130

theorem original_row_131 (b : Fin 218) :
    (graph true true).weight 131 b ≤ (clipped candidate transpose edgeCap).weight 131 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 131) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 131 c := by
    decide +kernel
  exact checked b
#print axioms original_row_131

theorem original_row_132 (b : Fin 218) :
    (graph true true).weight 132 b ≤ (clipped candidate transpose edgeCap).weight 132 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 132) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 132 c := by
    decide +kernel
  exact checked b
#print axioms original_row_132

theorem original_row_133 (b : Fin 218) :
    (graph true true).weight 133 b ≤ (clipped candidate transpose edgeCap).weight 133 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 133) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 133 c := by
    decide +kernel
  exact checked b
#print axioms original_row_133

theorem original_row_134 (b : Fin 218) :
    (graph true true).weight 134 b ≤ (clipped candidate transpose edgeCap).weight 134 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 134) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 134 c := by
    decide +kernel
  exact checked b
#print axioms original_row_134

end AK3.KernelTrial.BatchDU
