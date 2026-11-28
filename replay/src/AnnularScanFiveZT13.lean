import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan065 : scan cert 65 = true := by decide +kernel
theorem scan066 : scan cert 66 = true := by decide +kernel
theorem scan067 : scan cert 67 = true := by decide +kernel
theorem scan068 : scan cert 68 = true := by decide +kernel
theorem scan069 : scan cert 69 = true := by decide +kernel
#print axioms scan065
end AnnularSparseZT
