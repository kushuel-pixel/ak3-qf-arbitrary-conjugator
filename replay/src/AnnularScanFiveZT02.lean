import AnnularSparseFiveZT
namespace AnnularSparseZT
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem scan010 : scan cert 10 = true := by decide +kernel
theorem scan011 : scan cert 11 = true := by decide +kernel
theorem scan012 : scan cert 12 = true := by decide +kernel
theorem scan013 : scan cert 13 = true := by decide +kernel
theorem scan014 : scan cert 14 = true := by decide +kernel
#print axioms scan010
end AnnularSparseZT
