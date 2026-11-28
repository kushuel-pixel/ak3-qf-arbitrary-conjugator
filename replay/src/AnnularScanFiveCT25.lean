import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan125 : scan cert 125 = true := by decide +kernel
theorem scan126 : scan cert 126 = true := by decide +kernel
theorem scan127 : scan cert 127 = true := by decide +kernel
theorem scan128 : scan cert 128 = true := by decide +kernel
theorem scan129 : scan cert 129 = true := by decide +kernel
#print axioms scan125
end AnnularSparseCT
