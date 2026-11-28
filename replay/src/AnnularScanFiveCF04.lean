import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan020 : scan cert 20 = true := by decide +kernel
theorem scan021 : scan cert 21 = true := by decide +kernel
theorem scan022 : scan cert 22 = true := by decide +kernel
theorem scan023 : scan cert 23 = true := by decide +kernel
theorem scan024 : scan cert 24 = true := by decide +kernel
#print axioms scan020
end AnnularSparseCF
