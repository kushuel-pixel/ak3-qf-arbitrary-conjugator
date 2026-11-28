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

theorem original_row_125 (b : Fin 218) :
    (graph true false).weight 125 b ≤ (clipped candidate transpose edgeCap).weight 125 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 125) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 125 c := by
    decide +kernel
  exact checked b
#print axioms original_row_125

theorem original_row_126 (b : Fin 218) :
    (graph true false).weight 126 b ≤ (clipped candidate transpose edgeCap).weight 126 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 126) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 126 c := by
    decide +kernel
  exact checked b
#print axioms original_row_126

theorem original_row_127 (b : Fin 218) :
    (graph true false).weight 127 b ≤ (clipped candidate transpose edgeCap).weight 127 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 127) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 127 c := by
    decide +kernel
  exact checked b
#print axioms original_row_127

theorem original_row_128 (b : Fin 218) :
    (graph true false).weight 128 b ≤ (clipped candidate transpose edgeCap).weight 128 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 128) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 128 c := by
    decide +kernel
  exact checked b
#print axioms original_row_128

theorem original_row_129 (b : Fin 218) :
    (graph true false).weight 129 b ≤ (clipped candidate transpose edgeCap).weight 129 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 129) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 129 c := by
    decide +kernel
  exact checked b
#print axioms original_row_129

end AK3.KernelTrial.BatchDY
