import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan050 : scan cert 50 = true := by decide +kernel
theorem scan051 : scan cert 51 = true := by decide +kernel
theorem scan052 : scan cert 52 = true := by decide +kernel
theorem scan053 : scan cert 53 = true := by decide +kernel
theorem scan054 : scan cert 54 = true := by decide +kernel
#print axioms scan050
end AnnularSparseZT
