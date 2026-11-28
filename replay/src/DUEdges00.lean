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

theorem original_row_0 (b : Fin 218) :
    (graph true true).weight 0 b ≤ (clipped candidate transpose edgeCap).weight 0 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 0) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 0 c := by
    decide +kernel
  exact checked b
#print axioms original_row_0

theorem original_row_1 (b : Fin 218) :
    (graph true true).weight 1 b ≤ (clipped candidate transpose edgeCap).weight 1 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 1) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 1 c := by
    decide +kernel
  exact checked b
#print axioms original_row_1

theorem original_row_2 (b : Fin 218) :
    (graph true true).weight 2 b ≤ (clipped candidate transpose edgeCap).weight 2 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 2) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 2 c := by
    decide +kernel
  exact checked b
#print axioms original_row_2

theorem original_row_3 (b : Fin 218) :
    (graph true true).weight 3 b ≤ (clipped candidate transpose edgeCap).weight 3 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 3) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 3 c := by
    decide +kernel
  exact checked b
#print axioms original_row_3

theorem original_row_4 (b : Fin 218) :
    (graph true true).weight 4 b ≤ (clipped candidate transpose edgeCap).weight 4 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 4) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 4 c := by
    decide +kernel
  exact checked b
#print axioms original_row_4

end AK3.KernelTrial.BatchDU
