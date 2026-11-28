import AnnularScanFiveZT08
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match040 : observed exact (40:V) = cert 40 := by decide +kernel
theorem match041 : observed exact (41:V) = cert 41 := by decide +kernel
theorem match042 : observed exact (42:V) = cert 42 := by decide +kernel
theorem match043 : observed exact (43:V) = cert 43 := by decide +kernel
theorem match044 : observed exact (44:V) = cert 44 := by decide +kernel
#print axioms match040
end AnnularSparseZT
