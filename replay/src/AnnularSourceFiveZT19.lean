import AnnularScanFiveZT19
namespace AnnularSparseZT
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match095 : observed exact (95:V) = cert 95 := by decide +kernel
theorem match096 : observed exact (96:V) = cert 96 := by decide +kernel
theorem match097 : observed exact (97:V) = cert 97 := by decide +kernel
theorem match098 : observed exact (98:V) = cert 98 := by decide +kernel
theorem match099 : observed exact (99:V) = cert 99 := by decide +kernel
#print axioms match095
end AnnularSparseZT
