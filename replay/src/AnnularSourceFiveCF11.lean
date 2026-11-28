import AnnularScanFiveCF11
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match055 : observed exact (55:V) = cert 55 := by decide +kernel
theorem match056 : observed exact (56:V) = cert 56 := by decide +kernel
theorem match057 : observed exact (57:V) = cert 57 := by decide +kernel
theorem match058 : observed exact (58:V) = cert 58 := by decide +kernel
theorem match059 : observed exact (59:V) = cert 59 := by decide +kernel
#print axioms match055
end AnnularSparseCF
