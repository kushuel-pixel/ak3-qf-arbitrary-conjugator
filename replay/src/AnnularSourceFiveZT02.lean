import AnnularScanFiveZT02
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match010 : observed exact (10:V) = cert 10 := by decide +kernel
theorem match011 : observed exact (11:V) = cert 11 := by decide +kernel
theorem match012 : observed exact (12:V) = cert 12 := by decide +kernel
theorem match013 : observed exact (13:V) = cert 13 := by decide +kernel
theorem match014 : observed exact (14:V) = cert 14 := by decide +kernel
#print axioms match010
end AnnularSparseZT
