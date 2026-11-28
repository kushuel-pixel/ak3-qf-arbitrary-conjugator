import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan215 : scan cert 215 = true := by decide +kernel
theorem scan216 : scan cert 216 = true := by decide +kernel
theorem scan217 : scan cert 217 = true := by decide +kernel
#print axioms scan215
end AnnularSparseCF
