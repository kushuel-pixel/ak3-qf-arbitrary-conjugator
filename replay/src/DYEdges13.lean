import DYData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchDY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 218) :
    (graph true false).weight a b =
      graphWeight true (corner true false a) (corner true false b) := by
  simp [Graph.weight, graph]

theorem original_row_65 (b : Fin 218) :
    (graph true false).weight 65 b ≤ (clipped candidate transpose edgeCap).weight 65 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 65) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 65 c := by
    decide +kernel
  exact checked b
#print axioms original_row_65

theorem original_row_66 (b : Fin 218) :
    (graph true false).weight 66 b ≤ (clipped candidate transpose edgeCap).weight 66 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 66) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 66 c := by
    decide +kernel
  exact checked b
#print axioms original_row_66

theorem original_row_67 (b : Fin 218) :
    (graph true false).weight 67 b ≤ (clipped candidate transpose edgeCap).weight 67 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 67) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 67 c := by
    decide +kernel
  exact checked b
#print axioms original_row_67

theorem original_row_68 (b : Fin 218) :
    (graph true false).weight 68 b ≤ (clipped candidate transpose edgeCap).weight 68 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 68) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 68 c := by
    decide +kernel
  exact checked b
#print axioms original_row_68

theorem original_row_69 (b : Fin 218) :
    (graph true false).weight 69 b ≤ (clipped candidate transpose edgeCap).weight 69 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 69) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 69 c := by
    decide +kernel
  exact checked b
#print axioms original_row_69

end AK3.KernelTrial.BatchDY
