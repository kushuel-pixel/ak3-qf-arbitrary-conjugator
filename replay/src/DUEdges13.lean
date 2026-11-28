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

theorem original_row_65 (b : Fin 218) :
    (graph true true).weight 65 b ≤ (clipped candidate transpose edgeCap).weight 65 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 65) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 65 c := by
    decide +kernel
  exact checked b
#print axioms original_row_65

theorem original_row_66 (b : Fin 218) :
    (graph true true).weight 66 b ≤ (clipped candidate transpose edgeCap).weight 66 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 66) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 66 c := by
    decide +kernel
  exact checked b
#print axioms original_row_66

theorem original_row_67 (b : Fin 218) :
    (graph true true).weight 67 b ≤ (clipped candidate transpose edgeCap).weight 67 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 67) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 67 c := by
    decide +kernel
  exact checked b
#print axioms original_row_67

theorem original_row_68 (b : Fin 218) :
    (graph true true).weight 68 b ≤ (clipped candidate transpose edgeCap).weight 68 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 68) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 68 c := by
    decide +kernel
  exact checked b
#print axioms original_row_68

theorem original_row_69 (b : Fin 218) :
    (graph true true).weight 69 b ≤ (clipped candidate transpose edgeCap).weight 69 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 69) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 69 c := by
    decide +kernel
  exact checked b
#print axioms original_row_69

end AK3.KernelTrial.BatchDU
