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

theorem original_row_135 (b : Fin 218) :
    (graph true false).weight 135 b ≤ (clipped candidate transpose edgeCap).weight 135 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 135) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 135 c := by
    decide +kernel
  exact checked b
#print axioms original_row_135

theorem original_row_136 (b : Fin 218) :
    (graph true false).weight 136 b ≤ (clipped candidate transpose edgeCap).weight 136 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 136) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 136 c := by
    decide +kernel
  exact checked b
#print axioms original_row_136

theorem original_row_137 (b : Fin 218) :
    (graph true false).weight 137 b ≤ (clipped candidate transpose edgeCap).weight 137 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 137) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 137 c := by
    decide +kernel
  exact checked b
#print axioms original_row_137

theorem original_row_138 (b : Fin 218) :
    (graph true false).weight 138 b ≤ (clipped candidate transpose edgeCap).weight 138 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 138) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 138 c := by
    decide +kernel
  exact checked b
#print axioms original_row_138

theorem original_row_139 (b : Fin 218) :
    (graph true false).weight 139 b ≤ (clipped candidate transpose edgeCap).weight 139 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 139) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 139 c := by
    decide +kernel
  exact checked b
#print axioms original_row_139

end AK3.KernelTrial.BatchDY
