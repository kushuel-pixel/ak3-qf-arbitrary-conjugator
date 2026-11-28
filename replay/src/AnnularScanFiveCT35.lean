import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan175 : scan cert 175 = true := by decide +kernel
theorem scan176 : scan cert 176 = true := by decide +kernel
theorem scan177 : scan cert 177 = true := by decide +kernel
theorem scan178 : scan cert 178 = true := by decide +kernel
theorem scan179 : scan cert 179 = true := by decide +kernel
#print axioms scan175
end AnnularSparseCT
