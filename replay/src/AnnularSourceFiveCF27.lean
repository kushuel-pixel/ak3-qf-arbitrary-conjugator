import AnnularScanFiveCF27
namespace AnnularSparseCF
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem match135 : observed exact (135:V) = cert 135 := by decide +kernel
theorem match136 : observed exact (136:V) = cert 136 := by decide +kernel
theorem match137 : observed exact (137:V) = cert 137 := by decide +kernel
theorem match138 : observed exact (138:V) = cert 138 := by decide +kernel
theorem match139 : observed exact (139:V) = cert 139 := by decide +kernel
#print axioms match135
end AnnularSparseCF
