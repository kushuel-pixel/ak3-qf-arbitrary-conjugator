import AnnularScanFiveCF05
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match025 : observed exact (25:V) = cert 25 := by decide +kernel
theorem match026 : observed exact (26:V) = cert 26 := by decide +kernel
theorem match027 : observed exact (27:V) = cert 27 := by decide +kernel
theorem match028 : observed exact (28:V) = cert 28 := by decide +kernel
theorem match029 : observed exact (29:V) = cert 29 := by decide +kernel
#print axioms match025
end AnnularSparseCF
