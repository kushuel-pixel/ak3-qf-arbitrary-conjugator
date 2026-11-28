import AnnularScanFiveZT10
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match050 : observed exact (50:V) = cert 50 := by decide +kernel
theorem match051 : observed exact (51:V) = cert 51 := by decide +kernel
theorem match052 : observed exact (52:V) = cert 52 := by decide +kernel
theorem match053 : observed exact (53:V) = cert 53 := by decide +kernel
theorem match054 : observed exact (54:V) = cert 54 := by decide +kernel
#print axioms match050
end AnnularSparseZT
