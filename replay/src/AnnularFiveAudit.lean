import AnnularFiveAllZF
import AnnularFiveAllZT
import AnnularFiveAllCF
import AnnularFiveAllCT
import AnnularEdgeAudit
namespace AK3.SSeven.QfLongAnnularCertificate
theorem kernel_five (comparison factorU : Bool) (a b c d e : Site comparison) :
    let w := (graph comparison factorU).weight
    w a b + w b c + w c d + w d e + w e a ≤ 3 * scale comparison := by
  cases comparison <;> cases factorU
  · apply AnnularSparseZF.five _ a b c d e
    intro u v
    have h := kernel_checked_ends false false u v
    change 3 * AnnularSparseZF.exact u v ≤ 20000 at h
    unfold AnnularSparseZF.hi
    omega
  · apply AnnularSparseZT.five _ a b c d e
    intro u v
    have h := kernel_checked_ends false true u v
    change 3 * AnnularSparseZT.exact u v ≤ 20000 at h
    unfold AnnularSparseZT.hi
    omega
  · apply AnnularSparseCF.five _ a b c d e
    intro u v
    have h := kernel_checked_ends true false u v
    change 3 * AnnularSparseCF.exact u v ≤ 20000000 at h
    unfold AnnularSparseCF.hi
    omega
  · apply AnnularSparseCT.five _ a b c d e
    intro u v
    have h := kernel_checked_ends true true u v
    change 3 * AnnularSparseCT.exact u v ≤ 20000000 at h
    unfold AnnularSparseCT.hi
    omega
#print axioms kernel_five
end AK3.SSeven.QfLongAnnularCertificate
