import AnnularScanFiveCF43
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match215 : observed exact (215:V) = cert 215 := by decide +kernel
theorem match216 : observed exact (216:V) = cert 216 := by decide +kernel
theorem match217 : observed exact (217:V) = cert 217 := by decide +kernel
#print axioms match215
end AnnularSparseCF
