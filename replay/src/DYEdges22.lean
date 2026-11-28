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

theorem original_row_110 (b : Fin 218) :
    (graph true false).weight 110 b ≤ (clipped candidate transpose edgeCap).weight 110 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 110) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 110 c := by
    decide +kernel
  exact checked b
#print axioms original_row_110

theorem original_row_111 (b : Fin 218) :
    (graph true false).weight 111 b ≤ (clipped candidate transpose edgeCap).weight 111 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 111) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 111 c := by
    decide +kernel
  exact checked b
#print axioms original_row_111

theorem original_row_112 (b : Fin 218) :
    (graph true false).weight 112 b ≤ (clipped candidate transpose edgeCap).weight 112 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 112) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 112 c := by
    decide +kernel
  exact checked b
#print axioms original_row_112

theorem original_row_113 (b : Fin 218) :
    (graph true false).weight 113 b ≤ (clipped candidate transpose edgeCap).weight 113 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 113) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 113 c := by
    decide +kernel
  exact checked b
#print axioms original_row_113

theorem original_row_114 (b : Fin 218) :
    (graph true false).weight 114 b ≤ (clipped candidate transpose edgeCap).weight 114 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 114) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 114 c := by
    decide +kernel
  exact checked b
#print axioms original_row_114

end AK3.KernelTrial.BatchDY
