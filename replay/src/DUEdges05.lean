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

theorem original_row_25 (b : Fin 218) :
    (graph true true).weight 25 b ≤ (clipped candidate transpose edgeCap).weight 25 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 25) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 25 c := by
    decide +kernel
  exact checked b
#print axioms original_row_25

theorem original_row_26 (b : Fin 218) :
    (graph true true).weight 26 b ≤ (clipped candidate transpose edgeCap).weight 26 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 26) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 26 c := by
    decide +kernel
  exact checked b
#print axioms original_row_26

theorem original_row_27 (b : Fin 218) :
    (graph true true).weight 27 b ≤ (clipped candidate transpose edgeCap).weight 27 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 27) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 27 c := by
    decide +kernel
  exact checked b
#print axioms original_row_27

theorem original_row_28 (b : Fin 218) :
    (graph true true).weight 28 b ≤ (clipped candidate transpose edgeCap).weight 28 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 28) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 28 c := by
    decide +kernel
  exact checked b
#print axioms original_row_28

theorem original_row_29 (b : Fin 218) :
    (graph true true).weight 29 b ≤ (clipped candidate transpose edgeCap).weight 29 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 29) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 29 c := by
    decide +kernel
  exact checked b
#print axioms original_row_29

end AK3.KernelTrial.BatchDU
