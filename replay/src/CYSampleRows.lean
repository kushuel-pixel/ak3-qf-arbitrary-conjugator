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

private theorem graph_residue (c u : Bool) (b : Site c) :
    (graph c u).residue b = (exponent (corner c u b).1 (corner c u b).2 : ZMod 5) := by
  simp [Graph.residue, graph]

theorem original_charges : ∀ b : Fin 210,
    (graph false false).residue b = (clipped candidate transpose edgeCap).residue b := by
  simp only [graph_residue,clipped_residue]
  decide +kernel
#print axioms original_charges

theorem original_scale : scale false = scaleD := by decide +kernel
#print axioms original_scale

theorem original_row_18 (b : Fin 210) :
    (graph false false).weight 18 b ≤ (clipped candidate transpose edgeCap).weight 18 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 18) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 18 c := by
    decide +kernel
  exact checked b
#print axioms original_row_18

theorem original_row_155 (b : Fin 210) :
    (graph false false).weight 155 b ≤ (clipped candidate transpose edgeCap).weight 155 b := by
  rw [weight_formula, clipped_weight]
  have checked : ∀ c : Fin 210,
      graphWeight false (corner false false 155) (corner false false c) ≤
        clippedWeight candidate transpose edgeCap 155 c := by
    decide +kernel
  exact checked b
#print axioms original_row_155

end AK3.KernelTrial.CentralizerY
