import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan160 : scan cert 160 = true := by decide +kernel
theorem scan161 : scan cert 161 = true := by decide +kernel
theorem scan162 : scan cert 162 = true := by decide +kernel
theorem scan163 : scan cert 163 = true := by decide +kernel
theorem scan164 : scan cert 164 = true := by decide +kernel
#print axioms scan160
end AnnularSparseCT
