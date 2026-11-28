import CYGraphData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.CentralizerY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 210) :
    (graph false false).weight a b =
      graphWeight false (corner false false a) (corner false false b) := by
  simp [Graph.weight, graph]

theorem original_row_20 (b : Fin 210) :
    (graph false false).weight 20 b ≤ (clipped candidate transpose edgeCap).weight 20 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 20) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 20 c := by
    decide +kernel
  exact checked b
#print axioms original_row_20

theorem original_row_21 (b : Fin 210) :
    (graph false false).weight 21 b ≤ (clipped candidate transpose edgeCap).weight 21 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 21) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 21 c := by
    decide +kernel
  exact checked b
#print axioms original_row_21

theorem original_row_22 (b : Fin 210) :
    (graph false false).weight 22 b ≤ (clipped candidate transpose edgeCap).weight 22 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 22) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 22 c := by
    decide +kernel
  exact checked b
#print axioms original_row_22

theorem original_row_23 (b : Fin 210) :
    (graph false false).weight 23 b ≤ (clipped candidate transpose edgeCap).weight 23 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 23) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 23 c := by
    decide +kernel
  exact checked b
#print axioms original_row_23

theorem original_row_24 (b : Fin 210) :
    (graph false false).weight 24 b ≤ (clipped candidate transpose edgeCap).weight 24 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 24) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 24 c := by
    decide +kernel
  exact checked b
#print axioms original_row_24

end AK3.KernelTrial.CentralizerY
