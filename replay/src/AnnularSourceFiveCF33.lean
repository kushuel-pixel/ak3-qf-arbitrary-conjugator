import AnnularScanFiveCF33
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match165 : observed exact (165:V) = cert 165 := by decide +kernel
theorem match166 : observed exact (166:V) = cert 166 := by decide +kernel
theorem match167 : observed exact (167:V) = cert 167 := by decide +kernel
theorem match168 : observed exact (168:V) = cert 168 := by decide +kernel
theorem match169 : observed exact (169:V) = cert 169 := by decide +kernel
#print axioms match165
end AnnularSparseCF
