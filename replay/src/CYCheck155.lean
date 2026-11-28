import CYSampleRows
import CYData155

namespace AK3.KernelTrial.CentralizerY.Seed155
open AK3.SSeven.QfLongCurvatureWalks
open AK3.SSeven.QfLongAnnularCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem forward_checked : ∀ b : Fin 210, forwardRow candidate anchor b outCodes = true := by
  decide +kernel
#print axioms forward_checked

private theorem backward_checked : ∀ b : Fin 210, backwardRow candidate transpose anchor b backCodes = true := by
  decide +kernel
#print axioms backward_checked

private abbrev g := clipped candidate transpose edgeCap
private abbrev t := indexed candidate outCodes backCodes

private theorem three_checked : closes3 g anchor t scaleD = true := by
  simp only [closes3,clipped_weight,clipped_residue,indexed_out]
  decide +kernel
#print axioms three_checked

private theorem four_checked : closes4 t scaleD = true := by
  simp only [closes4,indexed_out,indexed_back]
  decide +kernel
#print axioms four_checked

private theorem peaks_checked : peakChecked t peaks = true := by
  simp only [peakChecked,indexed_back]
  decide +kernel
#print axioms peaks_checked

private theorem five_checked : pruned5 g t scaleD edgeCap peaks = true := by
  simp only [pruned5,clipped_weight,clipped_residue,indexed_out,indexed_back]
  decide +kernel
#print axioms five_checked

theorem checked_candidate_walk {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5)
    {w : ℤ} (walk : Walk g k anchor anchor 0 w) : w ≤ ((k : ℤ) - 2) * scaleD :=
  closed_from_rows forward_checked backward_checked three_checked four_checked peaks_checked five_checked lo hi walk

/-- The pointwise edge bound is the only input still required to transfer
this concrete starting-vertex check to the original graph. -/
theorem checked_original_walk
    (edges : ∀ a b, (graph false false).weight a b ≤ g.weight a b)
    {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) {w : ℤ}
    (walk : Walk (graph false false) k anchor anchor 0 w) :
    w ≤ ((k : ℤ) - 2) * scale false := by
  rw [original_scale]
  exact checked_candidate_walk lo hi (transportWalk original_charges edges walk)

#print axioms checked_candidate_walk
#print axioms checked_original_walk
end AK3.KernelTrial.CentralizerY.Seed155
