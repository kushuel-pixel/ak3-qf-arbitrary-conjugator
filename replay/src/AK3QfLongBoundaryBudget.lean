import AK3QfLongFiveBoundaryBudget

namespace AK3.SSeven.QfLongBoundaryBudget

open QfLongFiveBoundaryBudget (retainedEnds excess)

set_option autoImplicit false

private def slack (r : ℤ × ℤ) : ℤ := 3 * excess r.1 r.2 - retainedEnds r.1 r.2

private theorem slack_nonneg (r : ℤ × ℤ) (degree : 2 ≤ r.1) (planar : r.2 ≤ 1) :
    0 ≤ slack r := by
  unfold slack excess retainedEnds
  split <;> omega

private theorem slack_sum (rs : List (ℤ × ℤ)) :
    (rs.map slack).sum = 3 * ((rs.map Prod.fst).sum - 2 * (rs.map Prod.snd).sum) -
      (rs.map (fun r => retainedEnds r.1 r.2)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ih, slack, excess]
    ring

private theorem slack_pos (regions : List (ℤ × ℤ))
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1) : 0 ≤ (regions.map slack).sum := by
  induction regions with
  | nil => simp
  | cons r rs ih =>
    have head := valid r (by simp)
    have tail := ih (fun s hs => valid s (List.mem_cons_of_mem _ hs))
    simpa only [List.map_cons, List.sum_cons] using add_nonneg (slack_nonneg r head.1 head.2) tail

private theorem single_le_slack (regions : List (ℤ × ℤ))
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1) {r : ℤ × ℤ} (mem : r ∈ regions) :
    slack r ≤ (regions.map slack).sum := by
  induction regions with
  | nil => simp at mem
  | cons s rs ih =>
    have svalid := valid s (by simp)
    have tail := fun t ht => valid t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa only [List.map_cons, List.sum_cons] using le_add_of_nonneg_right (slack_pos rs tail)
    · simp only [List.map_cons, List.sum_cons]
      exact (ih tail mem).trans (le_add_of_nonneg_left (slack_nonneg s svalid.1 svalid.2))

/-- For a sphere with F boundaries cut along A arcs, suppressing the
two-corner disc regions leaves at most 6(F−2) arc ends. -/
theorem retained_bound (regions : List (ℤ × ℤ)) (arcs boundaries : ℤ)
    (degrees : (regions.map Prod.fst).sum = 2 * arcs)
    (euler : (regions.map Prod.snd).sum = arcs + 2 - boundaries)
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1) :
    (regions.map (fun r => retainedEnds r.1 r.2)).sum ≤ 6 * (boundaries - 2) := by
  have h := slack_pos regions valid
  rw [slack_sum, degrees, euler] at h
  omega

/-- If a diagram nearly attains its end bound, all cut regions are discs. -/
theorem all_discs_near_bound (regions : List (ℤ × ℤ)) (arcs boundaries : ℤ)
    (degrees : (regions.map Prod.fst).sum = 2 * arcs)
    (euler : (regions.map Prod.snd).sum = arcs + 2 - boundaries)
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1)
    (near : 6 * (boundaries - 2) - 3 ≤ (regions.map (fun r => retainedEnds r.1 r.2)).sum)
    (r : ℤ × ℤ) (mem : r ∈ regions) : r.2 = 1 := by
  have h := single_le_slack regions valid mem
  rw [slack_sum, degrees, euler] at h
  have limit : slack r ≤ 3 := by omega
  have v := valid r mem
  unfold slack excess retainedEnds at limit
  split at limit <;> omega

/-- In the equality case, each retained region is a three-corner disc. -/
theorem trivalent_at_bound (regions : List (ℤ × ℤ)) (arcs boundaries : ℤ)
    (degrees : (regions.map Prod.fst).sum = 2 * arcs)
    (euler : (regions.map Prod.snd).sum = arcs + 2 - boundaries)
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1)
    (eq : (regions.map (fun r => retainedEnds r.1 r.2)).sum = 6 * (boundaries - 2))
    (r : ℤ × ℤ) (mem : r ∈ regions) :
    r.2 = 1 ∧ (r.1 = 2 ∨ r.1 = 3) := by
  have chi := all_discs_near_bound regions arcs boundaries degrees euler valid (by omega) r mem
  refine ⟨chi, ?_⟩
  have h := single_le_slack regions valid mem
  rw [slack_sum, degrees, euler, eq] at h
  have zero : slack r ≤ 0 := by omega
  have v := valid r mem
  unfold slack excess retainedEnds at zero
  simp only [chi, true_and] at zero
  split at zero <;> omega

/-- The weight of six boundaries cannot exceed twelve times the bound
on one shared interval when every one of its ends survives in the ledger. -/
theorem six_boundary_weight_bound (regions : List (ℤ × ℤ)) (arcs : ℤ)
    (degrees : (regions.map Prod.fst).sum = 2 * arcs)
    (euler : (regions.map Prod.snd).sum = arcs - 4)
    (valid : ∀ r ∈ regions, 2 ≤ r.1 ∧ r.2 ≤ 1)
    (weights : List ℤ) (ends : (regions.map (fun r => retainedEnds r.1 r.2)).sum =
      2 * (weights.length : ℤ))
    (cap : ℤ) (nonneg : 0 ≤ cap) (localBound : ∀ w ∈ weights, w ≤ cap) :
    weights.sum ≤ 12 * cap := by
  have budget := retained_bound regions arcs 6 degrees (by rw [euler]; ring) valid
  have count : (weights.length : ℤ) ≤ 12 := by omega
  have sumBound : ∀ ws : List ℤ, (∀ w ∈ ws, w ≤ cap) → ws.sum ≤ (ws.length : ℤ) * cap := by
    intro ws
    induction ws with
    | nil => simp
    | cons w tail ih =>
      intro legal
      have hd := legal w (by simp)
      have tl := ih (fun t ht => legal t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      omega
  exact (sumBound weights localBound).trans (mul_le_mul_of_nonneg_right count nonneg)

#print axioms retained_bound
#print axioms all_discs_near_bound
#print axioms trivalent_at_bound
#print axioms six_boundary_weight_bound

end AK3.SSeven.QfLongBoundaryBudget
