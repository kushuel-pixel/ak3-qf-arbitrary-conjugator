import AnnularPinnedGraph
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem edgeZT000 : ∀ v : Site false, 3 * (graph false true).weight (0 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZT001 : ∀ v : Site false, 3 * (graph false true).weight (1 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZT002 : ∀ v : Site false, 3 * (graph false true).weight (2 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZT003 : ∀ v : Site false, 3 * (graph false true).weight (3 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZT004 : ∀ v : Site false, 3 * (graph false true).weight (4 : Site false) v ≤ 2 * scale false := by
  decide +kernel
#print axioms edgeZT000
end AK3.SSeven.QfLongAnnularCertificate
