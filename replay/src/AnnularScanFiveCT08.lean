import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan040 : scan cert 40 = true := by decide +kernel
theorem scan041 : scan cert 41 = true := by decide +kernel
theorem scan042 : scan cert 42 = true := by decide +kernel
theorem scan043 : scan cert 43 = true := by decide +kernel
theorem scan044 : scan cert 44 = true := by decide +kernel
#print axioms scan040
end AnnularSparseCT
