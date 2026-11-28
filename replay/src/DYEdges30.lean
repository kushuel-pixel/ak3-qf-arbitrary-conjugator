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

theorem original_row_150 (b : Fin 218) :
    (graph true false).weight 150 b ≤ (clipped candidate transpose edgeCap).weight 150 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 150) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 150 c := by
    decide +kernel
  exact checked b
#print axioms original_row_150

theorem original_row_151 (b : Fin 218) :
    (graph true false).weight 151 b ≤ (clipped candidate transpose edgeCap).weight 151 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 151) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 151 c := by
    decide +kernel
  exact checked b
#print axioms original_row_151

theorem original_row_152 (b : Fin 218) :
    (graph true false).weight 152 b ≤ (clipped candidate transpose edgeCap).weight 152 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 152) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 152 c := by
    decide +kernel
  exact checked b
#print axioms original_row_152

theorem original_row_153 (b : Fin 218) :
    (graph true false).weight 153 b ≤ (clipped candidate transpose edgeCap).weight 153 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 153) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 153 c := by
    decide +kernel
  exact checked b
#print axioms original_row_153

theorem original_row_154 (b : Fin 218) :
    (graph true false).weight 154 b ≤ (clipped candidate transpose edgeCap).weight 154 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 154) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 154 c := by
    decide +kernel
  exact checked b
#print axioms original_row_154

end AK3.KernelTrial.BatchDY
