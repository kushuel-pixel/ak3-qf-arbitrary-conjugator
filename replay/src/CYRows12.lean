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

theorem original_row_60 (b : Fin 210) :
    (graph false false).weight 60 b ≤ (clipped candidate transpose edgeCap).weight 60 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 60) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 60 c := by
    decide +kernel
  exact checked b
#print axioms original_row_60

theorem original_row_61 (b : Fin 210) :
    (graph false false).weight 61 b ≤ (clipped candidate transpose edgeCap).weight 61 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 61) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 61 c := by
    decide +kernel
  exact checked b
#print axioms original_row_61

theorem original_row_62 (b : Fin 210) :
    (graph false false).weight 62 b ≤ (clipped candidate transpose edgeCap).weight 62 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 62) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 62 c := by
    decide +kernel
  exact checked b
#print axioms original_row_62

theorem original_row_63 (b : Fin 210) :
    (graph false false).weight 63 b ≤ (clipped candidate transpose edgeCap).weight 63 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 63) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 63 c := by
    decide +kernel
  exact checked b
#print axioms original_row_63

theorem original_row_64 (b : Fin 210) :
    (graph false false).weight 64 b ≤ (clipped candidate transpose edgeCap).weight 64 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 64) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 64 c := by
    decide +kernel
  exact checked b
#print axioms original_row_64

end AK3.KernelTrial.CentralizerY
