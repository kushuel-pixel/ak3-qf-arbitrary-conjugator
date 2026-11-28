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

theorem original_row_95 (b : Fin 218) :
    (graph true true).weight 95 b ≤ (clipped candidate transpose edgeCap).weight 95 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 95) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 95 c := by
    decide +kernel
  exact checked b
#print axioms original_row_95

theorem original_row_96 (b : Fin 218) :
    (graph true true).weight 96 b ≤ (clipped candidate transpose edgeCap).weight 96 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 96) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 96 c := by
    decide +kernel
  exact checked b
#print axioms original_row_96

theorem original_row_97 (b : Fin 218) :
    (graph true true).weight 97 b ≤ (clipped candidate transpose edgeCap).weight 97 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 97) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 97 c := by
    decide +kernel
  exact checked b
#print axioms original_row_97

theorem original_row_98 (b : Fin 218) :
    (graph true true).weight 98 b ≤ (clipped candidate transpose edgeCap).weight 98 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 98) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 98 c := by
    decide +kernel
  exact checked b
#print axioms original_row_98

theorem original_row_99 (b : Fin 218) :
    (graph true true).weight 99 b ≤ (clipped candidate transpose edgeCap).weight 99 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 99) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 99 c := by
    decide +kernel
  exact checked b
#print axioms original_row_99

end AK3.KernelTrial.BatchDU
