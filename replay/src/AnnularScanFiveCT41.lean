import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan205 : scan cert 205 = true := by decide +kernel
theorem scan206 : scan cert 206 = true := by decide +kernel
theorem scan207 : scan cert 207 = true := by decide +kernel
theorem scan208 : scan cert 208 = true := by decide +kernel
theorem scan209 : scan cert 209 = true := by decide +kernel
#print axioms scan205
end AnnularSparseCT
