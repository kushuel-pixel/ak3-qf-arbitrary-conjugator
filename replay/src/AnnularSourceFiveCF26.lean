import AnnularScanFiveCF26
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match130 : observed exact (130:V) = cert 130 := by decide +kernel
theorem match131 : observed exact (131:V) = cert 131 := by decide +kernel
theorem match132 : observed exact (132:V) = cert 132 := by decide +kernel
theorem match133 : observed exact (133:V) = cert 133 := by decide +kernel
theorem match134 : observed exact (134:V) = cert 134 := by decide +kernel
#print axioms match130
end AnnularSparseCF
