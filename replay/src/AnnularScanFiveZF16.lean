import AnnularSparseFiveZF
namespace AnnularSparseZF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan080 : scan cert 80 = true := by decide +kernel
theorem scan081 : scan cert 81 = true := by decide +kernel
theorem scan082 : scan cert 82 = true := by decide +kernel
theorem scan083 : scan cert 83 = true := by decide +kernel
theorem scan084 : scan cert 84 = true := by decide +kernel
#print axioms scan080
end AnnularSparseZF
