import AnnularScanFiveZF24
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match120 : observed exact (120:V) = cert 120 := by decide +kernel
theorem match121 : observed exact (121:V) = cert 121 := by decide +kernel
theorem match122 : observed exact (122:V) = cert 122 := by decide +kernel
theorem match123 : observed exact (123:V) = cert 123 := by decide +kernel
theorem match124 : observed exact (124:V) = cert 124 := by decide +kernel
#print axioms match120
end AnnularSparseZF
