import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan145 : scan cert 145 = true := by decide +kernel
theorem scan146 : scan cert 146 = true := by decide +kernel
theorem scan147 : scan cert 147 = true := by decide +kernel
theorem scan148 : scan cert 148 = true := by decide +kernel
theorem scan149 : scan cert 149 = true := by decide +kernel
#print axioms scan145
end AnnularSparseCF
