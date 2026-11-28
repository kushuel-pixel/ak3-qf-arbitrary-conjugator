import AnnularScanFiveCF14
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match070 : observed exact (70:V) = cert 70 := by decide +kernel
theorem match071 : observed exact (71:V) = cert 71 := by decide +kernel
theorem match072 : observed exact (72:V) = cert 72 := by decide +kernel
theorem match073 : observed exact (73:V) = cert 73 := by decide +kernel
theorem match074 : observed exact (74:V) = cert 74 := by decide +kernel
#print axioms match070
end AnnularSparseCF
