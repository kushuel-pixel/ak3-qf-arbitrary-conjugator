import AnnularSparseFiveCT
namespace AnnularSparseCT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan180 : scan cert 180 = true := by decide +kernel
theorem scan181 : scan cert 181 = true := by decide +kernel
theorem scan182 : scan cert 182 = true := by decide +kernel
theorem scan183 : scan cert 183 = true := by decide +kernel
theorem scan184 : scan cert 184 = true := by decide +kernel
#print axioms scan180
end AnnularSparseCT
