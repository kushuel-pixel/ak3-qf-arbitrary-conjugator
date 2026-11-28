import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan195 : scan cert 195 = true := by decide +kernel
theorem scan196 : scan cert 196 = true := by decide +kernel
theorem scan197 : scan cert 197 = true := by decide +kernel
theorem scan198 : scan cert 198 = true := by decide +kernel
theorem scan199 : scan cert 199 = true := by decide +kernel
#print axioms scan195
end AnnularSparseCF
