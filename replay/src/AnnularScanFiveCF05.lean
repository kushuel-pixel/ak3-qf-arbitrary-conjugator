import AnnularSparseFiveCF
namespace AnnularSparseCF
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan025 : scan cert 25 = true := by decide +kernel
theorem scan026 : scan cert 26 = true := by decide +kernel
theorem scan027 : scan cert 27 = true := by decide +kernel
theorem scan028 : scan cert 28 = true := by decide +kernel
theorem scan029 : scan cert 29 = true := by decide +kernel
#print axioms scan025
end AnnularSparseCF
