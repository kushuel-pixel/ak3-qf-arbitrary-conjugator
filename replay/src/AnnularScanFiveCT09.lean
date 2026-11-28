import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan045 : scan cert 45 = true := by decide +kernel
theorem scan046 : scan cert 46 = true := by decide +kernel
theorem scan047 : scan cert 47 = true := by decide +kernel
theorem scan048 : scan cert 48 = true := by decide +kernel
theorem scan049 : scan cert 49 = true := by decide +kernel
#print axioms scan045
end AnnularSparseCT
