import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan120 : scan cert 120 = true := by decide +kernel
theorem scan121 : scan cert 121 = true := by decide +kernel
theorem scan122 : scan cert 122 = true := by decide +kernel
theorem scan123 : scan cert 123 = true := by decide +kernel
theorem scan124 : scan cert 124 = true := by decide +kernel
#print axioms scan120
end AnnularSparseCF
