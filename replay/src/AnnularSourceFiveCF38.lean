import AnnularScanFiveCF38
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match190 : observed exact (190:V) = cert 190 := by decide +kernel
theorem match191 : observed exact (191:V) = cert 191 := by decide +kernel
theorem match192 : observed exact (192:V) = cert 192 := by decide +kernel
theorem match193 : observed exact (193:V) = cert 193 := by decide +kernel
theorem match194 : observed exact (194:V) = cert 194 := by decide +kernel
#print axioms match190
end AnnularSparseCF
