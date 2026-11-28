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

theorem original_row_205 (b : Fin 210) :
    (graph false false).weight 205 b ≤ (clipped candidate transpose edgeCap).weight 205 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 205) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 205 c := by
    decide +kernel
  exact checked b
#print axioms original_row_205

theorem original_row_206 (b : Fin 210) :
    (graph false false).weight 206 b ≤ (clipped candidate transpose edgeCap).weight 206 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 206) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 206 c := by
    decide +kernel
  exact checked b
#print axioms original_row_206

theorem original_row_207 (b : Fin 210) :
    (graph false false).weight 207 b ≤ (clipped candidate transpose edgeCap).weight 207 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 207) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 207 c := by
    decide +kernel
  exact checked b
#print axioms original_row_207

theorem original_row_208 (b : Fin 210) :
    (graph false false).weight 208 b ≤ (clipped candidate transpose edgeCap).weight 208 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 208) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 208 c := by
    decide +kernel
  exact checked b
#print axioms original_row_208

theorem original_row_209 (b : Fin 210) :
    (graph false false).weight 209 b ≤ (clipped candidate transpose edgeCap).weight 209 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 209) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 209 c := by
    decide +kernel
  exact checked b
#print axioms original_row_209

end AK3.KernelTrial.CentralizerY
