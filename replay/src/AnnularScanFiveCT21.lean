import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan105 : scan cert 105 = true := by decide +kernel
theorem scan106 : scan cert 106 = true := by decide +kernel
theorem scan107 : scan cert 107 = true := by decide +kernel
theorem scan108 : scan cert 108 = true := by decide +kernel
theorem scan109 : scan cert 109 = true := by decide +kernel
#print axioms scan105
end AnnularSparseCT
