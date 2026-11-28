import AnnularScanFiveCF18
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match090 : observed exact (90:V) = cert 90 := by decide +kernel
theorem match091 : observed exact (91:V) = cert 91 := by decide +kernel
theorem match092 : observed exact (92:V) = cert 92 := by decide +kernel
theorem match093 : observed exact (93:V) = cert 93 := by decide +kernel
theorem match094 : observed exact (94:V) = cert 94 := by decide +kernel
#print axioms match090
end AnnularSparseCF
