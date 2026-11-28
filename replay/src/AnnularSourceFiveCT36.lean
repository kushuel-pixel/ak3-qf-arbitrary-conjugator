import AnnularScanFiveCT36
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match180 : observed exact (180:V) = cert 180 := by decide +kernel
theorem match181 : observed exact (181:V) = cert 181 := by decide +kernel
theorem match182 : observed exact (182:V) = cert 182 := by decide +kernel
theorem match183 : observed exact (183:V) = cert 183 := by decide +kernel
theorem match184 : observed exact (184:V) = cert 184 := by decide +kernel
#print axioms match180
end AnnularSparseCT
