import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan190 : scan cert 190 = true := by decide +kernel
theorem scan191 : scan cert 191 = true := by decide +kernel
theorem scan192 : scan cert 192 = true := by decide +kernel
theorem scan193 : scan cert 193 = true := by decide +kernel
theorem scan194 : scan cert 194 = true := by decide +kernel
#print axioms scan190
end AnnularSparseCT
