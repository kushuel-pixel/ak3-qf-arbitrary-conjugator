import AnnularScanFiveZF40
namespace AnnularSparseZF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match200 : observed exact (200:V) = cert 200 := by decide +kernel
theorem match201 : observed exact (201:V) = cert 201 := by decide +kernel
theorem match202 : observed exact (202:V) = cert 202 := by decide +kernel
theorem match203 : observed exact (203:V) = cert 203 := by decide +kernel
theorem match204 : observed exact (204:V) = cert 204 := by decide +kernel
#print axioms match200
end AnnularSparseZF
