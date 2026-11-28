import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan030 : scan cert 30 = true := by decide +kernel
theorem scan031 : scan cert 31 = true := by decide +kernel
theorem scan032 : scan cert 32 = true := by decide +kernel
theorem scan033 : scan cert 33 = true := by decide +kernel
theorem scan034 : scan cert 34 = true := by decide +kernel
#print axioms scan030
end AnnularSparseZT
