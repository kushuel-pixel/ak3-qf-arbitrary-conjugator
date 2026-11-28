import AnnularScanFiveCT12
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match060 : observed exact (60:V) = cert 60 := by decide +kernel
theorem match061 : observed exact (61:V) = cert 61 := by decide +kernel
theorem match062 : observed exact (62:V) = cert 62 := by decide +kernel
theorem match063 : observed exact (63:V) = cert 63 := by decide +kernel
theorem match064 : observed exact (64:V) = cert 64 := by decide +kernel
#print axioms match060
end AnnularSparseCT
