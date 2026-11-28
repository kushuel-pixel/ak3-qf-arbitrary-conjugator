import AnnularScanFiveZT25
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match125 : observed exact (125:V) = cert 125 := by decide +kernel
theorem match126 : observed exact (126:V) = cert 126 := by decide +kernel
theorem match127 : observed exact (127:V) = cert 127 := by decide +kernel
theorem match128 : observed exact (128:V) = cert 128 := by decide +kernel
theorem match129 : observed exact (129:V) = cert 129 := by decide +kernel
#print axioms match125
end AnnularSparseZT
