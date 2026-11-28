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

theorem original_row_170 (b : Fin 218) :
    (graph true false).weight 170 b ≤ (clipped candidate transpose edgeCap).weight 170 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 170) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 170 c := by
    decide +kernel
  exact checked b
#print axioms original_row_170

theorem original_row_171 (b : Fin 218) :
    (graph true false).weight 171 b ≤ (clipped candidate transpose edgeCap).weight 171 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 171) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 171 c := by
    decide +kernel
  exact checked b
#print axioms original_row_171

theorem original_row_172 (b : Fin 218) :
    (graph true false).weight 172 b ≤ (clipped candidate transpose edgeCap).weight 172 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 172) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 172 c := by
    decide +kernel
  exact checked b
#print axioms original_row_172

theorem original_row_173 (b : Fin 218) :
    (graph true false).weight 173 b ≤ (clipped candidate transpose edgeCap).weight 173 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 173) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 173 c := by
    decide +kernel
  exact checked b
#print axioms original_row_173

theorem original_row_174 (b : Fin 218) :
    (graph true false).weight 174 b ≤ (clipped candidate transpose edgeCap).weight 174 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 174) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 174 c := by
    decide +kernel
  exact checked b
#print axioms original_row_174

end AK3.KernelTrial.BatchDY
