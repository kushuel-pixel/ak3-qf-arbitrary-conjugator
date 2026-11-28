import DYData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchDY
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 218) :
    (graph true false).weight a b =
      graphWeight true (corner true false a) (corner true false b) := by
  simp [Graph.weight, graph]

theorem original_row_190 (b : Fin 218) :
    (graph true false).weight 190 b ≤ (clipped candidate transpose edgeCap).weight 190 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 190) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 190 c := by
    decide +kernel
  exact checked b
#print axioms original_row_190

theorem original_row_191 (b : Fin 218) :
    (graph true false).weight 191 b ≤ (clipped candidate transpose edgeCap).weight 191 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 191) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 191 c := by
    decide +kernel
  exact checked b
#print axioms original_row_191

theorem original_row_192 (b : Fin 218) :
    (graph true false).weight 192 b ≤ (clipped candidate transpose edgeCap).weight 192 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 192) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 192 c := by
    decide +kernel
  exact checked b
#print axioms original_row_192

theorem original_row_193 (b : Fin 218) :
    (graph true false).weight 193 b ≤ (clipped candidate transpose edgeCap).weight 193 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 193) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 193 c := by
    decide +kernel
  exact checked b
#print axioms original_row_193

theorem original_row_194 (b : Fin 218) :
    (graph true false).weight 194 b ≤ (clipped candidate transpose edgeCap).weight 194 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 194) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 194 c := by
    decide +kernel
  exact checked b
#print axioms original_row_194

end AK3.KernelTrial.BatchDY
