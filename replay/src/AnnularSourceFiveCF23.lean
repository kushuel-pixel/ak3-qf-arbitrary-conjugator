import AnnularScanFiveCF23
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match115 : observed exact (115:V) = cert 115 := by decide +kernel
theorem match116 : observed exact (116:V) = cert 116 := by decide +kernel
theorem match117 : observed exact (117:V) = cert 117 := by decide +kernel
theorem match118 : observed exact (118:V) = cert 118 := by decide +kernel
theorem match119 : observed exact (119:V) = cert 119 := by decide +kernel
#print axioms match115
end AnnularSparseCF
