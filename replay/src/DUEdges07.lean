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

theorem original_row_35 (b : Fin 218) :
    (graph true true).weight 35 b ≤ (clipped candidate transpose edgeCap).weight 35 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 35) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 35 c := by
    decide +kernel
  exact checked b
#print axioms original_row_35

theorem original_row_36 (b : Fin 218) :
    (graph true true).weight 36 b ≤ (clipped candidate transpose edgeCap).weight 36 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 36) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 36 c := by
    decide +kernel
  exact checked b
#print axioms original_row_36

theorem original_row_37 (b : Fin 218) :
    (graph true true).weight 37 b ≤ (clipped candidate transpose edgeCap).weight 37 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 37) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 37 c := by
    decide +kernel
  exact checked b
#print axioms original_row_37

theorem original_row_38 (b : Fin 218) :
    (graph true true).weight 38 b ≤ (clipped candidate transpose edgeCap).weight 38 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 38) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 38 c := by
    decide +kernel
  exact checked b
#print axioms original_row_38

theorem original_row_39 (b : Fin 218) :
    (graph true true).weight 39 b ≤ (clipped candidate transpose edgeCap).weight 39 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true true 39) (corner true true c) ≤
        clippedWeight candidate transpose edgeCap 39 c := by
    decide +kernel
  exact checked b
#print axioms original_row_39

end AK3.KernelTrial.BatchDU
