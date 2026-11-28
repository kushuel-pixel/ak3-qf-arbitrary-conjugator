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

theorem original_row_50 (b : Fin 218) :
    (graph true false).weight 50 b ≤ (clipped candidate transpose edgeCap).weight 50 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 50) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 50 c := by
    decide +kernel
  exact checked b
#print axioms original_row_50

theorem original_row_51 (b : Fin 218) :
    (graph true false).weight 51 b ≤ (clipped candidate transpose edgeCap).weight 51 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 51) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 51 c := by
    decide +kernel
  exact checked b
#print axioms original_row_51

theorem original_row_52 (b : Fin 218) :
    (graph true false).weight 52 b ≤ (clipped candidate transpose edgeCap).weight 52 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 52) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 52 c := by
    decide +kernel
  exact checked b
#print axioms original_row_52

theorem original_row_53 (b : Fin 218) :
    (graph true false).weight 53 b ≤ (clipped candidate transpose edgeCap).weight 53 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 53) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 53 c := by
    decide +kernel
  exact checked b
#print axioms original_row_53

theorem original_row_54 (b : Fin 218) :
    (graph true false).weight 54 b ≤ (clipped candidate transpose edgeCap).weight 54 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 54) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 54 c := by
    decide +kernel
  exact checked b
#print axioms original_row_54

end AK3.KernelTrial.BatchDY
