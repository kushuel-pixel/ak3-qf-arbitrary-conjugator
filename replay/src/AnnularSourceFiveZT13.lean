import AnnularScanFiveZT13
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match065 : observed exact (65:V) = cert 65 := by decide +kernel
theorem match066 : observed exact (66:V) = cert 66 := by decide +kernel
theorem match067 : observed exact (67:V) = cert 67 := by decide +kernel
theorem match068 : observed exact (68:V) = cert 68 := by decide +kernel
theorem match069 : observed exact (69:V) = cert 69 := by decide +kernel
#print axioms match065
end AnnularSparseZT
