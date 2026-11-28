import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan015 : scan cert 15 = true := by decide +kernel
theorem scan016 : scan cert 16 = true := by decide +kernel
theorem scan017 : scan cert 17 = true := by decide +kernel
theorem scan018 : scan cert 18 = true := by decide +kernel
theorem scan019 : scan cert 19 = true := by decide +kernel
#print axioms scan015
end AnnularSparseCF
