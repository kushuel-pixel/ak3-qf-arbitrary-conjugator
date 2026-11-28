import AnnularSparseFiveZF
namespace AnnularSparseZF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan150 : scan cert 150 = true := by decide +kernel
theorem scan151 : scan cert 151 = true := by decide +kernel
theorem scan152 : scan cert 152 = true := by decide +kernel
theorem scan153 : scan cert 153 = true := by decide +kernel
theorem scan154 : scan cert 154 = true := by decide +kernel
#print axioms scan150
end AnnularSparseZF
