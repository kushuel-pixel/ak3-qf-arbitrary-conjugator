import AnnularScanFiveCT17
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match085 : observed exact (85:V) = cert 85 := by decide +kernel
theorem match086 : observed exact (86:V) = cert 86 := by decide +kernel
theorem match087 : observed exact (87:V) = cert 87 := by decide +kernel
theorem match088 : observed exact (88:V) = cert 88 := by decide +kernel
theorem match089 : observed exact (89:V) = cert 89 := by decide +kernel
#print axioms match085
end AnnularSparseCT
