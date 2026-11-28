import AnnularScanFiveCF16
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match080 : observed exact (80:V) = cert 80 := by decide +kernel
theorem match081 : observed exact (81:V) = cert 81 := by decide +kernel
theorem match082 : observed exact (82:V) = cert 82 := by decide +kernel
theorem match083 : observed exact (83:V) = cert 83 := by decide +kernel
theorem match084 : observed exact (84:V) = cert 84 := by decide +kernel
#print axioms match080
end AnnularSparseCF
