import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan110 : scan cert 110 = true := by decide +kernel
theorem scan111 : scan cert 111 = true := by decide +kernel
theorem scan112 : scan cert 112 = true := by decide +kernel
theorem scan113 : scan cert 113 = true := by decide +kernel
theorem scan114 : scan cert 114 = true := by decide +kernel
#print axioms scan110
end AnnularSparseCT
