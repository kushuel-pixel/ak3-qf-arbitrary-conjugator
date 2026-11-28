import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan210 : scan cert 210 = true := by decide +kernel
theorem scan211 : scan cert 211 = true := by decide +kernel
theorem scan212 : scan cert 212 = true := by decide +kernel
theorem scan213 : scan cert 213 = true := by decide +kernel
theorem scan214 : scan cert 214 = true := by decide +kernel
#print axioms scan210
end AnnularSparseCT
