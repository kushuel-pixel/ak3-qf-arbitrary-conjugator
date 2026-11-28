import AnnularScanFiveZT03
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match015 : observed exact (15:V) = cert 15 := by decide +kernel
theorem match016 : observed exact (16:V) = cert 16 := by decide +kernel
theorem match017 : observed exact (17:V) = cert 17 := by decide +kernel
theorem match018 : observed exact (18:V) = cert 18 := by decide +kernel
theorem match019 : observed exact (19:V) = cert 19 := by decide +kernel
#print axioms match015
end AnnularSparseZT
