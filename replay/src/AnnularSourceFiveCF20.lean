import AnnularScanFiveCF20
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match100 : observed exact (100:V) = cert 100 := by decide +kernel
theorem match101 : observed exact (101:V) = cert 101 := by decide +kernel
theorem match102 : observed exact (102:V) = cert 102 := by decide +kernel
theorem match103 : observed exact (103:V) = cert 103 := by decide +kernel
theorem match104 : observed exact (104:V) = cert 104 := by decide +kernel
#print axioms match100
end AnnularSparseCF
