import AnnularScanFiveCT37
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match185 : observed exact (185:V) = cert 185 := by decide +kernel
theorem match186 : observed exact (186:V) = cert 186 := by decide +kernel
theorem match187 : observed exact (187:V) = cert 187 := by decide +kernel
theorem match188 : observed exact (188:V) = cert 188 := by decide +kernel
theorem match189 : observed exact (189:V) = cert 189 := by decide +kernel
#print axioms match185
end AnnularSparseCT
