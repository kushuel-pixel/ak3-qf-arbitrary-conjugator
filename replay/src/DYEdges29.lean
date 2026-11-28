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

theorem original_row_145 (b : Fin 218) :
    (graph true false).weight 145 b ≤ (clipped candidate transpose edgeCap).weight 145 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 145) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 145 c := by
    decide +kernel
  exact checked b
#print axioms original_row_145

theorem original_row_146 (b : Fin 218) :
    (graph true false).weight 146 b ≤ (clipped candidate transpose edgeCap).weight 146 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 146) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 146 c := by
    decide +kernel
  exact checked b
#print axioms original_row_146

theorem original_row_147 (b : Fin 218) :
    (graph true false).weight 147 b ≤ (clipped candidate transpose edgeCap).weight 147 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 147) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 147 c := by
    decide +kernel
  exact checked b
#print axioms original_row_147

theorem original_row_148 (b : Fin 218) :
    (graph true false).weight 148 b ≤ (clipped candidate transpose edgeCap).weight 148 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 148) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 148 c := by
    decide +kernel
  exact checked b
#print axioms original_row_148

theorem original_row_149 (b : Fin 218) :
    (graph true false).weight 149 b ≤ (clipped candidate transpose edgeCap).weight 149 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 149) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 149 c := by
    decide +kernel
  exact checked b
#print axioms original_row_149

end AK3.KernelTrial.BatchDY
