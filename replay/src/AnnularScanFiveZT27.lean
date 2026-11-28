import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan135 : scan cert 135 = true := by decide +kernel
theorem scan136 : scan cert 136 = true := by decide +kernel
theorem scan137 : scan cert 137 = true := by decide +kernel
theorem scan138 : scan cert 138 = true := by decide +kernel
theorem scan139 : scan cert 139 = true := by decide +kernel
#print axioms scan135
end AnnularSparseZT
