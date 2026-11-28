import AnnularPinnedGraph
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem edgeCF000 : ∀ v : Site true, 3 * (graph true false).weight (0 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCF001 : ∀ v : Site true, 3 * (graph true false).weight (1 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCF002 : ∀ v : Site true, 3 * (graph true false).weight (2 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCF003 : ∀ v : Site true, 3 * (graph true false).weight (3 : Site true) v ≤ 2 * scale true := by
  decide +kernel
theorem edgeCF004 : ∀ v : Site true, 3 * (graph true false).weight (4 : Site true) v ≤ 2 * scale true := by
  decide +kernel
#print axioms edgeCF000
end AK3.SSeven.QfLongAnnularCertificate
