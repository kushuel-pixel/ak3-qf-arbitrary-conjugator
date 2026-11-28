import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan060 : scan cert 60 = true := by decide +kernel
theorem scan061 : scan cert 61 = true := by decide +kernel
theorem scan062 : scan cert 62 = true := by decide +kernel
theorem scan063 : scan cert 63 = true := by decide +kernel
theorem scan064 : scan cert 64 = true := by decide +kernel
#print axioms scan060
end AnnularSparseCT
