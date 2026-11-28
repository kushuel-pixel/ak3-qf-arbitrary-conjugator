import AnnularPinnedGraph
import Mathlib.Tactic.FinCases
namespace AK3.SSeven.QfLongAnnularCertificate
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def BreakAt (f : Row) : Prop :=
    ∀ (g : Row) (i : Fin (rowSize f)) (j : Fin (rowSize g)),
      periodicPair f g = true → factor f i ≠ factor g j →
        ((List.range 4).all (opposite f g i j)) = false
private theorem break0 : BreakAt 0 := by
  unfold BreakAt
  decide +kernel

private theorem break1 : BreakAt 1 := by
  unfold BreakAt
  decide +kernel

private theorem break2 : BreakAt 2 := by
  unfold BreakAt
  decide +kernel

private theorem break3 : BreakAt 3 := by
  unfold BreakAt
  decide +kernel

private theorem break4 : BreakAt 4 := by
  unfold BreakAt
  decide +kernel

private theorem break5 : BreakAt 5 := by
  unfold BreakAt
  decide +kernel

private theorem break6 : BreakAt 6 := by
  unfold BreakAt
  decide +kernel

private theorem break7 : BreakAt 7 := by
  unfold BreakAt
  decide +kernel

private theorem break8 : BreakAt 8 := by
  unfold BreakAt
  decide +kernel

private theorem break9 : BreakAt 9 := by
  unfold BreakAt
  decide +kernel

private theorem break10 : BreakAt 10 := by
  unfold BreakAt
  decide +kernel

private theorem break11 : BreakAt 11 := by
  unfold BreakAt
  decide +kernel

private theorem break12 : BreakAt 12 := by
  unfold BreakAt
  decide +kernel

private theorem break13 : BreakAt 13 := by
  unfold BreakAt
  decide +kernel

private theorem break14 : BreakAt 14 := by
  unfold BreakAt
  decide +kernel

private theorem break15 : BreakAt 15 := by
  unfold BreakAt
  decide +kernel

private theorem break16 : BreakAt 16 := by
  unfold BreakAt
  decide +kernel

theorem periodic_break : ∀ (f g : Row) (i : Fin (rowSize f)) (j : Fin (rowSize g)),
      periodicPair f g = true → factor f i ≠ factor g j →
        ((List.range 4).all (opposite f g i j)) = false := by
  intro f
  change BreakAt f
  fin_cases f
  · exact break0
  · exact break1
  · exact break2
  · exact break3
  · exact break4
  · exact break5
  · exact break6
  · exact break7
  · exact break8
  · exact break9
  · exact break10
  · exact break11
  · exact break12
  · exact break13
  · exact break14
  · exact break15
  · exact break16
#print axioms periodic_break
end AK3.SSeven.QfLongAnnularCertificate

