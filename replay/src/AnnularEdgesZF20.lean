import AnnularPinnedGraph
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem edgeZF100 : ∀ v : Site false, 3 * (graph false false).weight (100 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF101 : ∀ v : Site false, 3 * (graph false false).weight (101 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF102 : ∀ v : Site false, 3 * (graph false false).weight (102 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF103 : ∀ v : Site false, 3 * (graph false false).weight (103 : Site false) v ≤ 2 * scale false := by
  decide +kernel
theorem edgeZF104 : ∀ v : Site false, 3 * (graph false false).weight (104 : Site false) v ≤ 2 * scale false := by
  decide +kernel
#print axioms edgeZF100
end AK3.SSeven.QfLongAnnularCertificate
