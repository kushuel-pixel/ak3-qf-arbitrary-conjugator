import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan100 : scan cert 100 = true := by decide +kernel
theorem scan101 : scan cert 101 = true := by decide +kernel
theorem scan102 : scan cert 102 = true := by decide +kernel
theorem scan103 : scan cert 103 = true := by decide +kernel
theorem scan104 : scan cert 104 = true := by decide +kernel
#print axioms scan100
end AnnularSparseCF
