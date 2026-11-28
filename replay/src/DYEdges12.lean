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

theorem original_row_60 (b : Fin 218) :
    (graph true false).weight 60 b ≤ (clipped candidate transpose edgeCap).weight 60 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 60) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 60 c := by
    decide +kernel
  exact checked b
#print axioms original_row_60

theorem original_row_61 (b : Fin 218) :
    (graph true false).weight 61 b ≤ (clipped candidate transpose edgeCap).weight 61 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 61) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 61 c := by
    decide +kernel
  exact checked b
#print axioms original_row_61

theorem original_row_62 (b : Fin 218) :
    (graph true false).weight 62 b ≤ (clipped candidate transpose edgeCap).weight 62 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 62) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 62 c := by
    decide +kernel
  exact checked b
#print axioms original_row_62

theorem original_row_63 (b : Fin 218) :
    (graph true false).weight 63 b ≤ (clipped candidate transpose edgeCap).weight 63 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 63) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 63 c := by
    decide +kernel
  exact checked b
#print axioms original_row_63

theorem original_row_64 (b : Fin 218) :
    (graph true false).weight 64 b ≤ (clipped candidate transpose edgeCap).weight 64 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 64) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 64 c := by
    decide +kernel
  exact checked b
#print axioms original_row_64

end AK3.KernelTrial.BatchDY
