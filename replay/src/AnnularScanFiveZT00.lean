import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan000 : scan cert 0 = true := by decide +kernel
theorem scan001 : scan cert 1 = true := by decide +kernel
theorem scan002 : scan cert 2 = true := by decide +kernel
theorem scan003 : scan cert 3 = true := by decide +kernel
theorem scan004 : scan cert 4 = true := by decide +kernel
#print axioms scan000
end AnnularSparseZT
