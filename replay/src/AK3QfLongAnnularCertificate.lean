import AnnularLemmasKernel
import CY34Audit
import CUAudit
import DYAudit
import DUAudit

namespace AK3.SSeven.QfLongAnnularCertificate
open QfLongCurvatureWalks
set_option autoImplicit false

theorem checked_ends (comparison factorU : Bool) (u v : Site comparison) :
    3 * (graph comparison factorU).weight u v ≤ 2 * scale comparison :=
  kernel_checked_ends comparison factorU u v

theorem checked_walks (comparison factorU : Bool) {k : ℕ} (low : 3 ≤ k) (high : k ≤ 5)
    {a : Site comparison} {w : ℤ} (walk : Walk (graph comparison factorU) k a a 0 w) :
    w ≤ ((k : ℤ) - 2) * scale comparison := by
  refine checked_walks_of_short ?_ comparison factorU low high walk
  intro c u l lo hi x z h
  cases c <;> cases u
  · exact AK3.KernelTrial.CentralizerY.cy_checked34 lo hi h
  · exact AK3.KernelTrial.BatchCU.checked34 lo hi h
  · exact AK3.KernelTrial.BatchDY.checked34 lo hi h
  · exact AK3.KernelTrial.BatchDU.checked34 lo hi h

#print axioms checked_ends
#print axioms checked_walks
end AK3.SSeven.QfLongAnnularCertificate
