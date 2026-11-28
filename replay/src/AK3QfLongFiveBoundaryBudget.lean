import Mathlib.Tactic

namespace AK3.SSeven.QfLongFiveBoundaryBudget

set_option autoImplicit false

/-- The number of retained ends at a region after suppressing two-corner discs.
A region can have several boundary components. -/
def retainedEnds (degree chi : ℤ) : ℤ :=
  if chi = 1 ∧ degree = 2 then 0 else degree

def excess (degree chi : ℤ) : ℤ := degree - 2 * chi

private theorem ends_le_three_excess (degree chi : ℤ)
    (positive : 2 ≤ degree) (planar : chi ≤ 1) :
    retainedEnds degree chi ≤ 3 * excess degree chi := by
  unfold retainedEnds excess
  split <;> omega

/-- Cut a five-holed sphere along A arcs. The total region degree is 2A,
and the sum of the Euler characteristics of the regions is A−3.
This bounds the number of retained ends by 18, including regions with holes. -/
theorem retained_le_eighteen (regions : List (ℤ × ℤ)) (arcs : ℤ)
    (degrees : (regions.map Prod.fst).sum = 2 * arcs)
    (euler : (regions.map Prod.snd).sum = arcs - 3)
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1) :
    (regions.map (fun r => retainedEnds r.1 r.2)).sum ≤ 18 := by
  have ledger : ∀ rs : List (ℤ × ℤ), (∀ r ∈ rs, 2 ≤ r.1 ∧ r.2 ≤ 1) →
      (rs.map (fun r => retainedEnds r.1 r.2)).sum ≤
        3 * ((rs.map Prod.fst).sum - 2 * (rs.map Prod.snd).sum) := by
    intro rs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      intro hr
      obtain ⟨hp,hc⟩ := hr r (by simp)
      have head := ends_le_three_excess r.1 r.2 hp hc
      have tail := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.sum_cons] at *
      simp only [excess] at head
      omega
  have h := ledger regions valid
  omega

#print axioms retained_le_eighteen

end AK3.SSeven.QfLongFiveBoundaryBudget
