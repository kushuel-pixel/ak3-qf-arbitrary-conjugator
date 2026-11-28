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

theorem original_row_50 (b : Fin 210) :
    (graph false true).weight 50 b ≤ (clipped candidate transpose edgeCap).weight 50 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 50) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 50 c := by
    decide +kernel
  exact checked b
#print axioms original_row_50

theorem original_row_51 (b : Fin 210) :
    (graph false true).weight 51 b ≤ (clipped candidate transpose edgeCap).weight 51 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 51) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 51 c := by
    decide +kernel
  exact checked b
#print axioms original_row_51

theorem original_row_52 (b : Fin 210) :
    (graph false true).weight 52 b ≤ (clipped candidate transpose edgeCap).weight 52 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 52) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 52 c := by
    decide +kernel
  exact checked b
#print axioms original_row_52

theorem original_row_53 (b : Fin 210) :
    (graph false true).weight 53 b ≤ (clipped candidate transpose edgeCap).weight 53 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 53) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 53 c := by
    decide +kernel
  exact checked b
#print axioms original_row_53

theorem original_row_54 (b : Fin 210) :
    (graph false true).weight 54 b ≤ (clipped candidate transpose edgeCap).weight 54 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 54) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 54 c := by
    decide +kernel
  exact checked b
#print axioms original_row_54

end AK3.KernelTrial.BatchCU
