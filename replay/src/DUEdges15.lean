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

theorem original_row_75 (b : Fin 218) :
    (graph true true).weight 75 b ≤ (clipped candidate transpose edgeCap).weight 75 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 75) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 75 c := by
    decide +kernel
  exact checked b
#print axioms original_row_75

theorem original_row_76 (b : Fin 218) :
    (graph true true).weight 76 b ≤ (clipped candidate transpose edgeCap).weight 76 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 76) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 76 c := by
    decide +kernel
  exact checked b
#print axioms original_row_76

theorem original_row_77 (b : Fin 218) :
    (graph true true).weight 77 b ≤ (clipped candidate transpose edgeCap).weight 77 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 77) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 77 c := by
    decide +kernel
  exact checked b
#print axioms original_row_77

theorem original_row_78 (b : Fin 218) :
    (graph true true).weight 78 b ≤ (clipped candidate transpose edgeCap).weight 78 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 78) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 78 c := by
    decide +kernel
  exact checked b
#print axioms original_row_78

theorem original_row_79 (b : Fin 218) :
    (graph true true).weight 79 b ≤ (clipped candidate transpose edgeCap).weight 79 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 79) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 79 c := by
    decide +kernel
  exact checked b
#print axioms original_row_79

end AK3.KernelTrial.BatchDU
