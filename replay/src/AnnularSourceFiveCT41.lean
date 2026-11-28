import AnnularScanFiveCT41
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match205 : observed exact (205:V) = cert 205 := by decide +kernel
theorem match206 : observed exact (206:V) = cert 206 := by decide +kernel
theorem match207 : observed exact (207:V) = cert 207 := by decide +kernel
theorem match208 : observed exact (208:V) = cert 208 := by decide +kernel
theorem match209 : observed exact (209:V) = cert 209 := by decide +kernel
#print axioms match205
end AnnularSparseCT
