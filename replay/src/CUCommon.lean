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

private theorem graph_residue (c u : Bool) (b : Site c) :
    (graph c u).residue b = (exponent (corner c u b).1 (corner c u b).2 : ZMod 5) := by
  simp [Graph.residue, graph]

theorem original_charges : ∀ b : Fin 210,
    (graph false true).residue b = (clipped candidate transpose edgeCap).residue b := by
  simp only [graph_residue,clipped_residue]
  decide +kernel
#print axioms original_charges

theorem original_scale : scale false = scaleD := by decide +kernel
#print axioms original_scale


end AK3.KernelTrial.BatchCU
