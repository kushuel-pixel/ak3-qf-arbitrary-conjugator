import AK3QfLongAnnularDiagram
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace AK3.SSeven.QfLongAnnularTransport

open QfLongAnnularCertificate (Row isP)
open QfLongAnnularDiagram (Diagram centralizerSlots comparisonSlots)
open scoped commutatorElement

set_option autoImplicit false

variable {G : Type*} [Group G]

/-- The two existence statements for passage from group equations to
the compressed annulus. The first statement includes the zero-face case
and preserves the specified element of the centralizer. -/
structure AnnularTransport (p v : G) : Prop where
  centralizer : ∀ h : G, Commute p h →
    (∃ a : ℤ, p ^ a = h) ∨
      ∃ labels : List Row, labels ≠ [] ∧ Nonempty (Diagram false labels centralizerSlots)
  comparison : ∀ (a : ℤ) (h : G), a ≠ 0 → h * v * h⁻¹ = p ^ a →
    ∃ (labels : List Row) (f : Row), isP f = true ∧
      Nonempty (Diagram true labels (comparisonSlots f a.natAbs))

theorem centralizer_eq {p v : G} (transport : AnnularTransport p v) :
    Subgroup.centralizer {p} = Subgroup.zpowers p := by
  ext h
  constructor
  · intro mem
    have comm : Commute p h := (Subgroup.mem_centralizer_singleton_iff.mp mem).symm
    rcases transport.centralizer h comm with power | ⟨labels, positive, ⟨d⟩⟩
    · exact Subgroup.mem_zpowers_iff.mpr power
    · exact (d.centralizer_impossible positive).elim
  · intro mem
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl p).zpow_left a)

theorem comparison_ne {p v : G} (transport : AnnularTransport p v) (v_ne_one : v ≠ 1)
    (a : ℤ) (h : G) : h * v * h⁻¹ ≠ p ^ a := by
  intro equation
  by_cases zero : a = 0
  · subst a
    apply v_ne_one
    have eq := congrArg (fun x : G => h⁻¹ * x * h) equation
    simpa [mul_assoc] using eq
  · obtain ⟨labels, f, pRow, ⟨d⟩⟩ := transport.comparison a h zero equation
    exact d.comparison_impossible pRow (Int.natAbs_pos.mpr zero)

theorem arbitrary_commutator_ne_one {p v : G} (transport : AnnularTransport p v)
    (v_ne_one : v ≠ 1) (k : G) : ⁅p, k * v * k⁻¹⁆ ≠ 1 := by
  intro equation
  have mem : k * v * k⁻¹ ∈ Subgroup.centralizer {p} :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      (commutatorElement_eq_one_iff_commute.mp equation).symm.eq
  rw [centralizer_eq transport] at mem
  obtain ⟨a, same⟩ := Subgroup.mem_zpowers_iff.mp mem
  exact comparison_ne transport v_ne_one a k same.symm

#print axioms arbitrary_commutator_ne_one

end AK3.SSeven.QfLongAnnularTransport
