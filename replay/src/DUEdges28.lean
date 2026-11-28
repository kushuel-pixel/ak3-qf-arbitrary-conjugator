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

theorem original_row_140 (b : Fin 218) :
    (graph true true).weight 140 b ≤ (clipped candidate transpose edgeCap).weight 140 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 140) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 140 c := by
    decide +kernel
  exact checked b
#print axioms original_row_140

theorem original_row_141 (b : Fin 218) :
    (graph true true).weight 141 b ≤ (clipped candidate transpose edgeCap).weight 141 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 141) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 141 c := by
    decide +kernel
  exact checked b
#print axioms original_row_141

theorem original_row_142 (b : Fin 218) :
    (graph true true).weight 142 b ≤ (clipped candidate transpose edgeCap).weight 142 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 142) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 142 c := by
    decide +kernel
  exact checked b
#print axioms original_row_142

theorem original_row_143 (b : Fin 218) :
    (graph true true).weight 143 b ≤ (clipped candidate transpose edgeCap).weight 143 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 143) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 143 c := by
    decide +kernel
  exact checked b
#print axioms original_row_143

theorem original_row_144 (b : Fin 218) :
    (graph true true).weight 144 b ≤ (clipped candidate transpose edgeCap).weight 144 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 144) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 144 c := by
    decide +kernel
  exact checked b
#print axioms original_row_144

end AK3.KernelTrial.BatchDU
