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

theorem original_row_150 (b : Fin 210) :
    (graph false false).weight 150 b ≤ (clipped candidate transpose edgeCap).weight 150 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 150) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 150 c := by
    decide +kernel
  exact checked b
#print axioms original_row_150

theorem original_row_151 (b : Fin 210) :
    (graph false false).weight 151 b ≤ (clipped candidate transpose edgeCap).weight 151 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 151) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 151 c := by
    decide +kernel
  exact checked b
#print axioms original_row_151

theorem original_row_152 (b : Fin 210) :
    (graph false false).weight 152 b ≤ (clipped candidate transpose edgeCap).weight 152 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 152) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 152 c := by
    decide +kernel
  exact checked b
#print axioms original_row_152

theorem original_row_153 (b : Fin 210) :
    (graph false false).weight 153 b ≤ (clipped candidate transpose edgeCap).weight 153 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 153) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 153 c := by
    decide +kernel
  exact checked b
#print axioms original_row_153

theorem original_row_154 (b : Fin 210) :
    (graph false false).weight 154 b ≤ (clipped candidate transpose edgeCap).weight 154 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 154) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 154 c := by
    decide +kernel
  exact checked b
#print axioms original_row_154

end AK3.KernelTrial.CentralizerY
