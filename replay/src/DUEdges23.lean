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

theorem original_row_115 (b : Fin 218) :
    (graph true true).weight 115 b ≤ (clipped candidate transpose edgeCap).weight 115 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 115) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 115 c := by
    decide +kernel
  exact checked b
#print axioms original_row_115

theorem original_row_116 (b : Fin 218) :
    (graph true true).weight 116 b ≤ (clipped candidate transpose edgeCap).weight 116 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 116) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 116 c := by
    decide +kernel
  exact checked b
#print axioms original_row_116

theorem original_row_117 (b : Fin 218) :
    (graph true true).weight 117 b ≤ (clipped candidate transpose edgeCap).weight 117 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 117) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 117 c := by
    decide +kernel
  exact checked b
#print axioms original_row_117

theorem original_row_118 (b : Fin 218) :
    (graph true true).weight 118 b ≤ (clipped candidate transpose edgeCap).weight 118 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 118) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 118 c := by
    decide +kernel
  exact checked b
#print axioms original_row_118

theorem original_row_119 (b : Fin 218) :
    (graph true true).weight 119 b ≤ (clipped candidate transpose edgeCap).weight 119 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 119) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 119 c := by
    decide +kernel
  exact checked b
#print axioms original_row_119

end AK3.KernelTrial.BatchDU
