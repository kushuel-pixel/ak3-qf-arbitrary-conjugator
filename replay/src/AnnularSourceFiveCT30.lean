import AnnularScanFiveCT30
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match150 : observed exact (150:V) = cert 150 := by decide +kernel
theorem match151 : observed exact (151:V) = cert 151 := by decide +kernel
theorem match152 : observed exact (152:V) = cert 152 := by decide +kernel
theorem match153 : observed exact (153:V) = cert 153 := by decide +kernel
theorem match154 : observed exact (154:V) = cert 154 := by decide +kernel
#print axioms match150
end AnnularSparseCT
