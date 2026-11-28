import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan165 : scan cert 165 = true := by decide +kernel
theorem scan166 : scan cert 166 = true := by decide +kernel
theorem scan167 : scan cert 167 = true := by decide +kernel
theorem scan168 : scan cert 168 = true := by decide +kernel
theorem scan169 : scan cert 169 = true := by decide +kernel
#print axioms scan165
end AnnularSparseCF
