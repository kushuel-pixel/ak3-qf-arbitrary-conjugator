import AnnularScanFiveZT28
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match140 : observed exact (140:V) = cert 140 := by decide +kernel
theorem match141 : observed exact (141:V) = cert 141 := by decide +kernel
theorem match142 : observed exact (142:V) = cert 142 := by decide +kernel
theorem match143 : observed exact (143:V) = cert 143 := by decide +kernel
theorem match144 : observed exact (144:V) = cert 144 := by decide +kernel
#print axioms match140
end AnnularSparseZT
