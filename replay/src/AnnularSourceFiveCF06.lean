import AnnularScanFiveCF06
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match030 : observed exact (30:V) = cert 30 := by decide +kernel
theorem match031 : observed exact (31:V) = cert 31 := by decide +kernel
theorem match032 : observed exact (32:V) = cert 32 := by decide +kernel
theorem match033 : observed exact (33:V) = cert 33 := by decide +kernel
theorem match034 : observed exact (34:V) = cert 34 := by decide +kernel
#print axioms match030
end AnnularSparseCF
