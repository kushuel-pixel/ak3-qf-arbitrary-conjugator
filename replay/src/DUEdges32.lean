import DUData
import AnnularPinnedGraph
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial.BatchDU
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
open private graphWeight from AnnularPinnedGraph
set_option maxHeartbeats 0
set_option maxRecDepth 30000
private theorem weight_formula (a b : Fin 218) :
    (graph true true).weight a b =
      graphWeight true (corner true true a) (corner true true b) := by
  simp [Graph.weight, graph]

theorem original_row_160 (b : Fin 218) :
    (graph true true).weight 160 b ≤ (clipped candidate transpose edgeCap).weight 160 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 160) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 160 c := by
    decide +kernel
  exact checked b
#print axioms original_row_160

theorem original_row_161 (b : Fin 218) :
    (graph true true).weight 161 b ≤ (clipped candidate transpose edgeCap).weight 161 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 161) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 161 c := by
    decide +kernel
  exact checked b
#print axioms original_row_161

theorem original_row_162 (b : Fin 218) :
    (graph true true).weight 162 b ≤ (clipped candidate transpose edgeCap).weight 162 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 162) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 162 c := by
    decide +kernel
  exact checked b
#print axioms original_row_162

theorem original_row_163 (b : Fin 218) :
    (graph true true).weight 163 b ≤ (clipped candidate transpose edgeCap).weight 163 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 163) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 163 c := by
    decide +kernel
  exact checked b
#print axioms original_row_163

theorem original_row_164 (b : Fin 218) :
    (graph true true).weight 164 b ≤ (clipped candidate transpose edgeCap).weight 164 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 164) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 164 c := by
    decide +kernel
  exact checked b
#print axioms original_row_164

end AK3.KernelTrial.BatchDU
