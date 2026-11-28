import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan185 : scan cert 185 = true := by decide +kernel
theorem scan186 : scan cert 186 = true := by decide +kernel
theorem scan187 : scan cert 187 = true := by decide +kernel
theorem scan188 : scan cert 188 = true := by decide +kernel
theorem scan189 : scan cert 189 = true := by decide +kernel
#print axioms scan185
end AnnularSparseCT
