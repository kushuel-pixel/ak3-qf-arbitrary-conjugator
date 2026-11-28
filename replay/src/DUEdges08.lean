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

theorem original_row_40 (b : Fin 218) :
    (graph true true).weight 40 b ≤ (clipped candidate transpose edgeCap).weight 40 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 40) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 40 c := by
    decide +kernel
  exact checked b
#print axioms original_row_40

theorem original_row_41 (b : Fin 218) :
    (graph true true).weight 41 b ≤ (clipped candidate transpose edgeCap).weight 41 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 41) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 41 c := by
    decide +kernel
  exact checked b
#print axioms original_row_41

theorem original_row_42 (b : Fin 218) :
    (graph true true).weight 42 b ≤ (clipped candidate transpose edgeCap).weight 42 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 42) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 42 c := by
    decide +kernel
  exact checked b
#print axioms original_row_42

theorem original_row_43 (b : Fin 218) :
    (graph true true).weight 43 b ≤ (clipped candidate transpose edgeCap).weight 43 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 43) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 43 c := by
    decide +kernel
  exact checked b
#print axioms original_row_43

theorem original_row_44 (b : Fin 218) :
    (graph true true).weight 44 b ≤ (clipped candidate transpose edgeCap).weight 44 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 44) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 44 c := by
    decide +kernel
  exact checked b
#print axioms original_row_44

end AK3.KernelTrial.BatchDU
