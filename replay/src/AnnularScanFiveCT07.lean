import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan035 : scan cert 35 = true := by decide +kernel
theorem scan036 : scan cert 36 = true := by decide +kernel
theorem scan037 : scan cert 37 = true := by decide +kernel
theorem scan038 : scan cert 38 = true := by decide +kernel
theorem scan039 : scan cert 39 = true := by decide +kernel
#print axioms scan035
end AnnularSparseCT
