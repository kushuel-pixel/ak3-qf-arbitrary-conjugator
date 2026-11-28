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

theorem original_row_15 (b : Fin 210) :
    (graph false false).weight 15 b ≤ (clipped candidate transpose edgeCap).weight 15 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 15) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 15 c := by
    decide +kernel
  exact checked b
#print axioms original_row_15

theorem original_row_16 (b : Fin 210) :
    (graph false false).weight 16 b ≤ (clipped candidate transpose edgeCap).weight 16 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 16) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 16 c := by
    decide +kernel
  exact checked b
#print axioms original_row_16

theorem original_row_17 (b : Fin 210) :
    (graph false false).weight 17 b ≤ (clipped candidate transpose edgeCap).weight 17 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 17) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 17 c := by
    decide +kernel
  exact checked b
#print axioms original_row_17

theorem original_row_19 (b : Fin 210) :
    (graph false false).weight 19 b ≤ (clipped candidate transpose edgeCap).weight 19 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 19) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 19 c := by
    decide +kernel
  exact checked b
#print axioms original_row_19

end AK3.KernelTrial.CentralizerY
