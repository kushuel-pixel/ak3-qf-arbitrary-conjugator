import AnnularScanFiveCT04
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match020 : observed exact (20:V) = cert 20 := by decide +kernel
theorem match021 : observed exact (21:V) = cert 21 := by decide +kernel
theorem match022 : observed exact (22:V) = cert 22 := by decide +kernel
theorem match023 : observed exact (23:V) = cert 23 := by decide +kernel
theorem match024 : observed exact (24:V) = cert 24 := by decide +kernel
#print axioms match020
end AnnularSparseCT
