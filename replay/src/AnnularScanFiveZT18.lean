import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan090 : scan cert 90 = true := by decide +kernel
theorem scan091 : scan cert 91 = true := by decide +kernel
theorem scan092 : scan cert 92 = true := by decide +kernel
theorem scan093 : scan cert 93 = true := by decide +kernel
theorem scan094 : scan cert 94 = true := by decide +kernel
#print axioms scan090
end AnnularSparseZT
