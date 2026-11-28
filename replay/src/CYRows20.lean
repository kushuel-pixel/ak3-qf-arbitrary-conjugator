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

theorem original_row_100 (b : Fin 210) :
    (graph false false).weight 100 b ≤ (clipped candidate transpose edgeCap).weight 100 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 100) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 100 c := by
    decide +kernel
  exact checked b
#print axioms original_row_100

theorem original_row_101 (b : Fin 210) :
    (graph false false).weight 101 b ≤ (clipped candidate transpose edgeCap).weight 101 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 101) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 101 c := by
    decide +kernel
  exact checked b
#print axioms original_row_101

theorem original_row_102 (b : Fin 210) :
    (graph false false).weight 102 b ≤ (clipped candidate transpose edgeCap).weight 102 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 102) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 102 c := by
    decide +kernel
  exact checked b
#print axioms original_row_102

theorem original_row_103 (b : Fin 210) :
    (graph false false).weight 103 b ≤ (clipped candidate transpose edgeCap).weight 103 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 103) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 103 c := by
    decide +kernel
  exact checked b
#print axioms original_row_103

theorem original_row_104 (b : Fin 210) :
    (graph false false).weight 104 b ≤ (clipped candidate transpose edgeCap).weight 104 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 104) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 104 c := by
    decide +kernel
  exact checked b
#print axioms original_row_104

end AK3.KernelTrial.CentralizerY
