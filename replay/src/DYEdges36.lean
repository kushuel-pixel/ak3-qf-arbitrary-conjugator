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

theorem original_row_180 (b : Fin 218) :
    (graph true false).weight 180 b ≤ (clipped candidate transpose edgeCap).weight 180 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 180) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 180 c := by
    decide +kernel
  exact checked b
#print axioms original_row_180

theorem original_row_181 (b : Fin 218) :
    (graph true false).weight 181 b ≤ (clipped candidate transpose edgeCap).weight 181 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 181) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 181 c := by
    decide +kernel
  exact checked b
#print axioms original_row_181

theorem original_row_182 (b : Fin 218) :
    (graph true false).weight 182 b ≤ (clipped candidate transpose edgeCap).weight 182 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 182) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 182 c := by
    decide +kernel
  exact checked b
#print axioms original_row_182

theorem original_row_183 (b : Fin 218) :
    (graph true false).weight 183 b ≤ (clipped candidate transpose edgeCap).weight 183 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 183) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 183 c := by
    decide +kernel
  exact checked b
#print axioms original_row_183

theorem original_row_184 (b : Fin 218) :
    (graph true false).weight 184 b ≤ (clipped candidate transpose edgeCap).weight 184 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 184) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 184 c := by
    decide +kernel
  exact checked b
#print axioms original_row_184

end AK3.KernelTrial.BatchDY
