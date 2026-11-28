import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan140 : scan cert 140 = true := by decide +kernel
theorem scan141 : scan cert 141 = true := by decide +kernel
theorem scan142 : scan cert 142 = true := by decide +kernel
theorem scan143 : scan cert 143 = true := by decide +kernel
theorem scan144 : scan cert 144 = true := by decide +kernel
#print axioms scan140
end AnnularSparseZT
