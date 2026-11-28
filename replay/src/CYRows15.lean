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

theorem original_row_75 (b : Fin 210) :
    (graph false false).weight 75 b ≤ (clipped candidate transpose edgeCap).weight 75 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 75) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 75 c := by
    decide +kernel
  exact checked b
#print axioms original_row_75

theorem original_row_76 (b : Fin 210) :
    (graph false false).weight 76 b ≤ (clipped candidate transpose edgeCap).weight 76 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 76) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 76 c := by
    decide +kernel
  exact checked b
#print axioms original_row_76

theorem original_row_77 (b : Fin 210) :
    (graph false false).weight 77 b ≤ (clipped candidate transpose edgeCap).weight 77 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 77) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 77 c := by
    decide +kernel
  exact checked b
#print axioms original_row_77

theorem original_row_78 (b : Fin 210) :
    (graph false false).weight 78 b ≤ (clipped candidate transpose edgeCap).weight 78 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 78) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 78 c := by
    decide +kernel
  exact checked b
#print axioms original_row_78

theorem original_row_79 (b : Fin 210) :
    (graph false false).weight 79 b ≤ (clipped candidate transpose edgeCap).weight 79 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 79) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 79 c := by
    decide +kernel
  exact checked b
#print axioms original_row_79

end AK3.KernelTrial.CentralizerY
