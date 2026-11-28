import AnnularPinnedGraph
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem edgeCT000 : ∀ v : Site true, 3 * (graph true true).weight (0 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCT001 : ∀ v : Site true, 3 * (graph true true).weight (1 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCT002 : ∀ v : Site true, 3 * (graph true true).weight (2 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCT003 : ∀ v : Site true, 3 * (graph true true).weight (3 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCT004 : ∀ v : Site true, 3 * (graph true true).weight (4 : Site true) v ≤ 2 * scale true := by
  decide +kernel
#print axioms edgeCT000
end AK3.SSeven.QfLongAnnularCertificate
