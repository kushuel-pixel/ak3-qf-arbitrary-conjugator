import AnnularScanFiveCT01
namespace AnnularSparseCT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match005 : observed exact (5:V) = cert 5 := by decide +kernel
theorem match006 : observed exact (6:V) = cert 6 := by decide +kernel
theorem match007 : observed exact (7:V) = cert 7 := by decide +kernel
theorem match008 : observed exact (8:V) = cert 8 := by decide +kernel
theorem match009 : observed exact (9:V) = cert 9 := by decide +kernel
#print axioms match005
end AnnularSparseCT
