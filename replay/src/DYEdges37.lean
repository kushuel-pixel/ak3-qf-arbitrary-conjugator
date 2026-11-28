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

theorem original_row_185 (b : Fin 218) :
    (graph true false).weight 185 b ≤ (clipped candidate transpose edgeCap).weight 185 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 185) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 185 c := by
    decide +kernel
  exact checked b
#print axioms original_row_185

theorem original_row_186 (b : Fin 218) :
    (graph true false).weight 186 b ≤ (clipped candidate transpose edgeCap).weight 186 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 186) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 186 c := by
    decide +kernel
  exact checked b
#print axioms original_row_186

theorem original_row_187 (b : Fin 218) :
    (graph true false).weight 187 b ≤ (clipped candidate transpose edgeCap).weight 187 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 187) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 187 c := by
    decide +kernel
  exact checked b
#print axioms original_row_187

theorem original_row_188 (b : Fin 218) :
    (graph true false).weight 188 b ≤ (clipped candidate transpose edgeCap).weight 188 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 188) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 188 c := by
    decide +kernel
  exact checked b
#print axioms original_row_188

theorem original_row_189 (b : Fin 218) :
    (graph true false).weight 189 b ≤ (clipped candidate transpose edgeCap).weight 189 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 189) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 189 c := by
    decide +kernel
  exact checked b
#print axioms original_row_189

end AK3.KernelTrial.BatchDY
