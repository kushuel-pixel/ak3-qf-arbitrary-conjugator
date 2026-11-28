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

theorem original_row_80 (b : Fin 218) :
    (graph true true).weight 80 b ≤ (clipped candidate transpose edgeCap).weight 80 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 80) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 80 c := by
    decide +kernel
  exact checked b
#print axioms original_row_80

theorem original_row_81 (b : Fin 218) :
    (graph true true).weight 81 b ≤ (clipped candidate transpose edgeCap).weight 81 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 81) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 81 c := by
    decide +kernel
  exact checked b
#print axioms original_row_81

theorem original_row_82 (b : Fin 218) :
    (graph true true).weight 82 b ≤ (clipped candidate transpose edgeCap).weight 82 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 82) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 82 c := by
    decide +kernel
  exact checked b
#print axioms original_row_82

theorem original_row_83 (b : Fin 218) :
    (graph true true).weight 83 b ≤ (clipped candidate transpose edgeCap).weight 83 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 83) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 83 c := by
    decide +kernel
  exact checked b
#print axioms original_row_83

theorem original_row_84 (b : Fin 218) :
    (graph true true).weight 84 b ≤ (clipped candidate transpose edgeCap).weight 84 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 84) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 84 c := by
    decide +kernel
  exact checked b
#print axioms original_row_84

end AK3.KernelTrial.BatchDU
