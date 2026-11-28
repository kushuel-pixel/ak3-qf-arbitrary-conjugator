import AnnularScanFiveCF29
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match145 : observed exact (145:V) = cert 145 := by decide +kernel
theorem match146 : observed exact (146:V) = cert 146 := by decide +kernel
theorem match147 : observed exact (147:V) = cert 147 := by decide +kernel
theorem match148 : observed exact (148:V) = cert 148 := by decide +kernel
theorem match149 : observed exact (149:V) = cert 149 := by decide +kernel
#print axioms match145
end AnnularSparseCF
