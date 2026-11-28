import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan170 : scan cert 170 = true := by decide +kernel
theorem scan171 : scan cert 171 = true := by decide +kernel
theorem scan172 : scan cert 172 = true := by decide +kernel
theorem scan173 : scan cert 173 = true := by decide +kernel
theorem scan174 : scan cert 174 = true := by decide +kernel
#print axioms scan170
end AnnularSparseCF
