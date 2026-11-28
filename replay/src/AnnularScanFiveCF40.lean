import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan200 : scan cert 200 = true := by decide +kernel
theorem scan201 : scan cert 201 = true := by decide +kernel
theorem scan202 : scan cert 202 = true := by decide +kernel
theorem scan203 : scan cert 203 = true := by decide +kernel
theorem scan204 : scan cert 204 = true := by decide +kernel
#print axioms scan200
end AnnularSparseCF
