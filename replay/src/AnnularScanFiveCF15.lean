import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan075 : scan cert 75 = true := by decide +kernel
theorem scan076 : scan cert 76 = true := by decide +kernel
theorem scan077 : scan cert 77 = true := by decide +kernel
theorem scan078 : scan cert 78 = true := by decide +kernel
theorem scan079 : scan cert 79 = true := by decide +kernel
#print axioms scan075
end AnnularSparseCF
