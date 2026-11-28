import AnnularScanFiveZF00
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match000 : observed exact (0:V) = cert 0 := by decide +kernel
theorem match001 : observed exact (1:V) = cert 1 := by decide +kernel
theorem match002 : observed exact (2:V) = cert 2 := by decide +kernel
theorem match003 : observed exact (3:V) = cert 3 := by decide +kernel
theorem match004 : observed exact (4:V) = cert 4 := by decide +kernel
#print axioms match000
end AnnularSparseZF
