import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan005 : scan cert 5 = true := by decide +kernel
theorem scan006 : scan cert 6 = true := by decide +kernel
theorem scan007 : scan cert 7 = true := by decide +kernel
theorem scan008 : scan cert 8 = true := by decide +kernel
theorem scan009 : scan cert 9 = true := by decide +kernel
#print axioms scan005
end AnnularSparseCT
