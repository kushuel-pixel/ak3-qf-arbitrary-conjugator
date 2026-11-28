import AnnularScanFiveCF09
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match045 : observed exact (45:V) = cert 45 := by decide +kernel
theorem match046 : observed exact (46:V) = cert 46 := by decide +kernel
theorem match047 : observed exact (47:V) = cert 47 := by decide +kernel
theorem match048 : observed exact (48:V) = cert 48 := by decide +kernel
theorem match049 : observed exact (49:V) = cert 49 := by decide +kernel
#print axioms match045
end AnnularSparseCF
