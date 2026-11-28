import CUData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchCU
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 210) :
    (graph false true).weight a b =
      graphWeight false (corner false true a) (corner false true b) := by
  simp [Graph.weight, graph]

theorem original_row_55 (b : Fin 210) :
    (graph false true).weight 55 b ≤ (clipped candidate transpose edgeCap).weight 55 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 55) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 55 c := by
    decide +kernel
  exact checked b
#print axioms original_row_55

theorem original_row_56 (b : Fin 210) :
    (graph false true).weight 56 b ≤ (clipped candidate transpose edgeCap).weight 56 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 56) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 56 c := by
    decide +kernel
  exact checked b
#print axioms original_row_56

theorem original_row_57 (b : Fin 210) :
    (graph false true).weight 57 b ≤ (clipped candidate transpose edgeCap).weight 57 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 57) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 57 c := by
    decide +kernel
  exact checked b
#print axioms original_row_57

theorem original_row_58 (b : Fin 210) :
    (graph false true).weight 58 b ≤ (clipped candidate transpose edgeCap).weight 58 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 58) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 58 c := by
    decide +kernel
  exact checked b
#print axioms original_row_58

theorem original_row_59 (b : Fin 210) :
    (graph false true).weight 59 b ≤ (clipped candidate transpose edgeCap).weight 59 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 59) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 59 c := by
    decide +kernel
  exact checked b
#print axioms original_row_59

end AK3.KernelTrial.BatchCU
