import AnnularScanFiveZF15
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match075 : observed exact (75:V) = cert 75 := by decide +kernel
theorem match076 : observed exact (76:V) = cert 76 := by decide +kernel
theorem match077 : observed exact (77:V) = cert 77 := by decide +kernel
theorem match078 : observed exact (78:V) = cert 78 := by decide +kernel
theorem match079 : observed exact (79:V) = cert 79 := by decide +kernel
#print axioms match075
end AnnularSparseZF
