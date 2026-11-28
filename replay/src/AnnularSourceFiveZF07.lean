import AnnularScanFiveZF07
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match035 : observed exact (35:V) = cert 35 := by decide +kernel
theorem match036 : observed exact (36:V) = cert 36 := by decide +kernel
theorem match037 : observed exact (37:V) = cert 37 := by decide +kernel
theorem match038 : observed exact (38:V) = cert 38 := by decide +kernel
theorem match039 : observed exact (39:V) = cert 39 := by decide +kernel
#print axioms match035
end AnnularSparseZF
