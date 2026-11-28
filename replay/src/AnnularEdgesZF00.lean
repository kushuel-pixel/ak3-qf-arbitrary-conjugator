import AnnularPinnedGraph
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem edgeZF000 : ∀ v : Site false, 3 * (graph false false).weight (0 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF001 : ∀ v : Site false, 3 * (graph false false).weight (1 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF002 : ∀ v : Site false, 3 * (graph false false).weight (2 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF003 : ∀ v : Site false, 3 * (graph false false).weight (3 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF004 : ∀ v : Site false, 3 * (graph false false).weight (4 : Site false) v ≤ 2 * scale false := by
  decide +kernel
#print axioms edgeZF000
end AK3.SSeven.QfLongAnnularCertificate
