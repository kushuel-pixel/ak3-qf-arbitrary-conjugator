import AnnularScanFiveCT22
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match110 : observed exact (110:V) = cert 110 := by decide +kernel
theorem match111 : observed exact (111:V) = cert 111 := by decide +kernel
theorem match112 : observed exact (112:V) = cert 112 := by decide +kernel
theorem match113 : observed exact (113:V) = cert 113 := by decide +kernel
theorem match114 : observed exact (114:V) = cert 114 := by decide +kernel
#print axioms match110
end AnnularSparseCT
