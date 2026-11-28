import AnnularScanFiveZF32
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match160 : observed exact (160:V) = cert 160 := by decide +kernel
theorem match161 : observed exact (161:V) = cert 161 := by decide +kernel
theorem match162 : observed exact (162:V) = cert 162 := by decide +kernel
theorem match163 : observed exact (163:V) = cert 163 := by decide +kernel
theorem match164 : observed exact (164:V) = cert 164 := by decide +kernel
#print axioms match160
end AnnularSparseZF
