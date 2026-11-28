import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan130 : scan cert 130 = true := by decide +kernel
theorem scan131 : scan cert 131 = true := by decide +kernel
theorem scan132 : scan cert 132 = true := by decide +kernel
theorem scan133 : scan cert 133 = true := by decide +kernel
theorem scan134 : scan cert 134 = true := by decide +kernel
#print axioms scan130
end AnnularSparseCF
