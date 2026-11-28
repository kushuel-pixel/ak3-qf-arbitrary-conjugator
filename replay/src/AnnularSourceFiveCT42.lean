import AnnularScanFiveCT42
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match210 : observed exact (210:V) = cert 210 := by decide +kernel
theorem match211 : observed exact (211:V) = cert 211 := by decide +kernel
theorem match212 : observed exact (212:V) = cert 212 := by decide +kernel
theorem match213 : observed exact (213:V) = cert 213 := by decide +kernel
theorem match214 : observed exact (214:V) = cert 214 := by decide +kernel
#print axioms match210
end AnnularSparseCT
