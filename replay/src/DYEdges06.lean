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

theorem original_row_30 (b : Fin 218) :
    (graph true false).weight 30 b ≤ (clipped candidate transpose edgeCap).weight 30 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 30) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 30 c := by
    decide +kernel
  exact checked b
#print axioms original_row_30

theorem original_row_31 (b : Fin 218) :
    (graph true false).weight 31 b ≤ (clipped candidate transpose edgeCap).weight 31 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 31) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 31 c := by
    decide +kernel
  exact checked b
#print axioms original_row_31

theorem original_row_32 (b : Fin 218) :
    (graph true false).weight 32 b ≤ (clipped candidate transpose edgeCap).weight 32 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 32) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 32 c := by
    decide +kernel
  exact checked b
#print axioms original_row_32

theorem original_row_33 (b : Fin 218) :
    (graph true false).weight 33 b ≤ (clipped candidate transpose edgeCap).weight 33 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 33) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 33 c := by
    decide +kernel
  exact checked b
#print axioms original_row_33

theorem original_row_34 (b : Fin 218) :
    (graph true false).weight 34 b ≤ (clipped candidate transpose edgeCap).weight 34 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 218,
      graphWeight true (corner true false 34) (corner true false c) ≤
        clippedWeight candidate transpose edgeCap 34 c := by
    decide +kernel
  exact checked b
#print axioms original_row_34

end AK3.KernelTrial.BatchDY
