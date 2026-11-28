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

theorem original_row_210 (b : Fin 218) :
    (graph true false).weight 210 b ≤ (clipped candidate transpose edgeCap).weight 210 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 210) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 210 c := by
    decide +kernel
  exact checked b
#print axioms original_row_210

theorem original_row_211 (b : Fin 218) :
    (graph true false).weight 211 b ≤ (clipped candidate transpose edgeCap).weight 211 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 211) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 211 c := by
    decide +kernel
  exact checked b
#print axioms original_row_211

theorem original_row_212 (b : Fin 218) :
    (graph true false).weight 212 b ≤ (clipped candidate transpose edgeCap).weight 212 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 212) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 212 c := by
    decide +kernel
  exact checked b
#print axioms original_row_212

theorem original_row_213 (b : Fin 218) :
    (graph true false).weight 213 b ≤ (clipped candidate transpose edgeCap).weight 213 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 213) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 213 c := by
    decide +kernel
  exact checked b
#print axioms original_row_213

theorem original_row_214 (b : Fin 218) :
    (graph true false).weight 214 b ≤ (clipped candidate transpose edgeCap).weight 214 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 214) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 214 c := by
    decide +kernel
  exact checked b
#print axioms original_row_214

end AK3.KernelTrial.BatchDY
