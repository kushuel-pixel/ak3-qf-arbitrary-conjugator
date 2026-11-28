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

theorem original_row_30 (b : Fin 210) :
    (graph false true).weight 30 b ≤ (clipped candidate transpose edgeCap).weight 30 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 30) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 30 c := by
    decide +kernel
  exact checked b
#print axioms original_row_30

theorem original_row_31 (b : Fin 210) :
    (graph false true).weight 31 b ≤ (clipped candidate transpose edgeCap).weight 31 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 31) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 31 c := by
    decide +kernel
  exact checked b
#print axioms original_row_31

theorem original_row_32 (b : Fin 210) :
    (graph false true).weight 32 b ≤ (clipped candidate transpose edgeCap).weight 32 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 32) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 32 c := by
    decide +kernel
  exact checked b
#print axioms original_row_32

theorem original_row_33 (b : Fin 210) :
    (graph false true).weight 33 b ≤ (clipped candidate transpose edgeCap).weight 33 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 33) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 33 c := by
    decide +kernel
  exact checked b
#print axioms original_row_33

theorem original_row_34 (b : Fin 210) :
    (graph false true).weight 34 b ≤ (clipped candidate transpose edgeCap).weight 34 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 34) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 34 c := by
    decide +kernel
  exact checked b
#print axioms original_row_34

end AK3.KernelTrial.BatchCU
