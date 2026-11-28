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

theorem original_row_35 (b : Fin 210) :
    (graph false true).weight 35 b ≤ (clipped candidate transpose edgeCap).weight 35 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 35) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 35 c := by
    decide +kernel
  exact checked b
#print axioms original_row_35

theorem original_row_36 (b : Fin 210) :
    (graph false true).weight 36 b ≤ (clipped candidate transpose edgeCap).weight 36 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 36) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 36 c := by
    decide +kernel
  exact checked b
#print axioms original_row_36

theorem original_row_37 (b : Fin 210) :
    (graph false true).weight 37 b ≤ (clipped candidate transpose edgeCap).weight 37 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 37) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 37 c := by
    decide +kernel
  exact checked b
#print axioms original_row_37

theorem original_row_38 (b : Fin 210) :
    (graph false true).weight 38 b ≤ (clipped candidate transpose edgeCap).weight 38 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 38) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 38 c := by
    decide +kernel
  exact checked b
#print axioms original_row_38

theorem original_row_39 (b : Fin 210) :
    (graph false true).weight 39 b ≤ (clipped candidate transpose edgeCap).weight 39 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 39) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 39 c := by
    decide +kernel
  exact checked b
#print axioms original_row_39

end AK3.KernelTrial.BatchCU
