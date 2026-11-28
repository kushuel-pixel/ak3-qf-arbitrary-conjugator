import AnnularScanFiveZF21
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match105 : observed exact (105:V) = cert 105 := by decide +kernel
theorem match106 : observed exact (106:V) = cert 106 := by decide +kernel
theorem match107 : observed exact (107:V) = cert 107 := by decide +kernel
theorem match108 : observed exact (108:V) = cert 108 := by decide +kernel
theorem match109 : observed exact (109:V) = cert 109 := by decide +kernel
#print axioms match105
end AnnularSparseZF
