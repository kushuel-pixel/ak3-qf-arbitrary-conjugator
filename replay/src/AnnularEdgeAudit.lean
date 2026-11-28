import AnnularEdgesAllZF
import AnnularEdgesAllZT
import AnnularEdgesAllCF
import AnnularEdgesAllCT
namespace AK3.SSeven.QfLongAnnularCertificate
theorem kernel_checked_ends (comparison factorU : Bool) (u v : Site comparison) : 3 * (graph comparison factorU).weight u v ≤ 2 * scale comparison := by
  cases comparison <;> cases factorU
  · exact allEdgesZF u v
  · exact allEdgesZT u v
  · exact allEdgesCF u v
  · exact allEdgesCT u v
#print axioms kernel_checked_ends
end AK3.SSeven.QfLongAnnularCertificate
