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

theorem original_row_165 (b : Fin 210) :
    (graph false true).weight 165 b ≤ (clipped candidate transpose edgeCap).weight 165 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 165) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 165 c := by
    decide +kernel
  exact checked b
#print axioms original_row_165

theorem original_row_166 (b : Fin 210) :
    (graph false true).weight 166 b ≤ (clipped candidate transpose edgeCap).weight 166 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 166) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 166 c := by
    decide +kernel
  exact checked b
#print axioms original_row_166

theorem original_row_167 (b : Fin 210) :
    (graph false true).weight 167 b ≤ (clipped candidate transpose edgeCap).weight 167 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 167) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 167 c := by
    decide +kernel
  exact checked b
#print axioms original_row_167

theorem original_row_168 (b : Fin 210) :
    (graph false true).weight 168 b ≤ (clipped candidate transpose edgeCap).weight 168 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 168) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 168 c := by
    decide +kernel
  exact checked b
#print axioms original_row_168

theorem original_row_169 (b : Fin 210) :
    (graph false true).weight 169 b ≤ (clipped candidate transpose edgeCap).weight 169 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false true 169) (corner false true c) ≤
        clippedWeight candidate transpose edgeCap 169 c := by
    decide +kernel
  exact checked b
#print axioms original_row_169

end AK3.KernelTrial.BatchCU
