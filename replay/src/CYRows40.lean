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

theorem original_row_200 (b : Fin 210) :
    (graph false false).weight 200 b ≤ (clipped candidate transpose edgeCap).weight 200 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 200) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 200 c := by
    decide +kernel
  exact checked b
#print axioms original_row_200

theorem original_row_201 (b : Fin 210) :
    (graph false false).weight 201 b ≤ (clipped candidate transpose edgeCap).weight 201 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 201) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 201 c := by
    decide +kernel
  exact checked b
#print axioms original_row_201

theorem original_row_202 (b : Fin 210) :
    (graph false false).weight 202 b ≤ (clipped candidate transpose edgeCap).weight 202 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 202) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 202 c := by
    decide +kernel
  exact checked b
#print axioms original_row_202

theorem original_row_203 (b : Fin 210) :
    (graph false false).weight 203 b ≤ (clipped candidate transpose edgeCap).weight 203 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 203) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 203 c := by
    decide +kernel
  exact checked b
#print axioms original_row_203

theorem original_row_204 (b : Fin 210) :
    (graph false false).weight 204 b ≤ (clipped candidate transpose edgeCap).weight 204 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 204) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 204 c := by
    decide +kernel
  exact checked b
#print axioms original_row_204

end AK3.KernelTrial.CentralizerY
