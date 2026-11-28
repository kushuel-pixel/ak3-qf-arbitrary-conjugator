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

theorem original_row_45 (b : Fin 210) :
    (graph false false).weight 45 b ≤ (clipped candidate transpose edgeCap).weight 45 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 45) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 45 c := by
    decide +kernel
  exact checked b
#print axioms original_row_45

theorem original_row_46 (b : Fin 210) :
    (graph false false).weight 46 b ≤ (clipped candidate transpose edgeCap).weight 46 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 46) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 46 c := by
    decide +kernel
  exact checked b
#print axioms original_row_46

theorem original_row_47 (b : Fin 210) :
    (graph false false).weight 47 b ≤ (clipped candidate transpose edgeCap).weight 47 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 47) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 47 c := by
    decide +kernel
  exact checked b
#print axioms original_row_47

theorem original_row_48 (b : Fin 210) :
    (graph false false).weight 48 b ≤ (clipped candidate transpose edgeCap).weight 48 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 48) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 48 c := by
    decide +kernel
  exact checked b
#print axioms original_row_48

theorem original_row_49 (b : Fin 210) :
    (graph false false).weight 49 b ≤ (clipped candidate transpose edgeCap).weight 49 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 49) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 49 c := by
    decide +kernel
  exact checked b
#print axioms original_row_49

end AK3.KernelTrial.CentralizerY
