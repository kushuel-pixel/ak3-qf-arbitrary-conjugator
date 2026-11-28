import AnnularScanFiveZT35
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match175 : observed exact (175:V) = cert 175 := by decide +kernel
theorem match176 : observed exact (176:V) = cert 176 := by decide +kernel
theorem match177 : observed exact (177:V) = cert 177 := by decide +kernel
theorem match178 : observed exact (178:V) = cert 178 := by decide +kernel
theorem match179 : observed exact (179:V) = cert 179 := by decide +kernel
#print axioms match175
end AnnularSparseZT
