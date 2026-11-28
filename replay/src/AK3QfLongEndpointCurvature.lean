import AK3QfLongBoundaryBudget

namespace AK3.SSeven.QfLongEndpointCurvature

set_option autoImplicit false

structure Region where
  chi : ℤ
  ends : List ℤ

def Region.degree (r : Region) : ℤ := r.ends.length

/-- Conditions on a region after two-corner discs have been suppressed. -/
structure RegionBound (D : ℤ) (r : Region) : Prop where
  planar : r.chi ≤ 1
  degree : 2 ≤ r.degree
  endpoint : ∀ w ∈ r.ends, 3 * w ≤ 2 * D
  small_disc : r.chi = 1 → r.degree ≤ 5 → r.ends.sum ≤ (r.degree - 2) * D

private theorem sum_endpoints (D : ℤ) (ws : List ℤ)
    (h : ∀ w ∈ ws, 3 * w ≤ 2 * D) : 3 * ws.sum ≤ 2 * D * (ws.length : ℤ) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have head := h w (by simp)
    have tail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    omega

/-- The endpoint cap covers high-degree discs and regions with holes.
The three low disc degrees can be checked by charged closed walks. -/
theorem region_bound (D : ℤ) (nonneg : 0 ≤ D) (r : Region) (h : RegionBound D r) :
    r.ends.sum ≤ (r.degree - 2 * r.chi) * D := by
  by_cases small : r.chi = 1 ∧ r.degree ≤ 5
  · rw [small.1]
    simpa only [mul_one] using h.small_disc small.1 small.2
  · have covered : 2 * r.degree ≤ 3 * (r.degree - 2 * r.chi) := by
      have d := h.degree
      have c := h.planar
      omega
    have scaled : 2 * D * r.degree ≤ 3 * ((r.degree - 2 * r.chi) * D) := by
      calc
        _ = (2 * r.degree) * D := by ring
        _ ≤ (3 * (r.degree - 2 * r.chi)) * D := mul_le_mul_of_nonneg_right covered nonneg
        _ = _ := by ring
    have rays : 3 * r.ends.sum ≤ 2 * D * r.degree := sum_endpoints D r.ends h.endpoint
    have both := rays.trans scaled
    omega

private theorem region_sum (D : ℤ) (positive : 0 ≤ D) (rs : List Region)
    (bounds : ∀ r ∈ rs, RegionBound D r) :
    (rs.map (fun r => r.ends.sum)).sum ≤
      ((rs.map Region.degree).sum - 2 * (rs.map Region.chi).sum) * D := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head := region_bound D positive r (bounds r (by simp))
    have tail := ih (fun s hs => bounds s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ (r.degree - 2 * r.chi) * D +
        ((rs.map Region.degree).sum - 2 * (rs.map Region.chi).sum) * D := add_le_add head tail
      _ = _ := by ring

private theorem relator_sum (D : ℤ) (ms : List ℤ)
    (h : ∀ mass ∈ ms, 2 * D ≤ mass) : 2 * D * (ms.length : ℤ) ≤ ms.sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have head := h m (by simp)
    have tail := ih (fun n hn => h n (List.mem_cons_of_mem _ hn))
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    omega

/-- If the face masses add to the endpoint ledger, the Euler characteristic
rules out a sphere with an arbitrary number of relator boundaries. -/
theorem no_weighted_sphere_of_euler_lower (D : ℤ) (nonneg : 0 ≤ D)
    (regions : List Region) (arcs targetMass : ℤ) (relatorMasses : List ℤ)
    (degrees : (regions.map Region.degree).sum = 2 * arcs)
    (euler : arcs + 1 - (relatorMasses.length : ℤ) ≤ (regions.map Region.chi).sum)
    (localBounds : ∀ r ∈ regions, RegionBound D r)
    (ledger : (regions.map (fun r => r.ends.sum)).sum = targetMass + relatorMasses.sum)
    (relators : ∀ mass ∈ relatorMasses, 2 * D ≤ mass) (target : -2 * D < targetMass) :
    False := by
  have upper := region_sum D nonneg regions localBounds
  rw [ledger, degrees] at upper
  have limit := upper.trans (mul_le_mul_of_nonneg_right
    (show 2 * arcs - 2 * (regions.map Region.chi).sum ≤
      2 * arcs - 2 * (arcs + 1 - (relatorMasses.length : ℤ)) by omega) nonneg)
  have rhs : (2 * arcs - 2 * (arcs + 1 - (relatorMasses.length : ℤ))) * D =
      2 * D * (relatorMasses.length : ℤ) - 2 * D := by ring
  rw [rhs] at limit
  have lower := relator_sum D relatorMasses relators
  omega

theorem no_weighted_sphere (D : ℤ) (nonneg : 0 ≤ D)
    (regions : List Region) (arcs targetMass : ℤ) (relatorMasses : List ℤ)
    (degrees : (regions.map Region.degree).sum = 2 * arcs)
    (euler : (regions.map Region.chi).sum = arcs + 1 - (relatorMasses.length : ℤ))
    (localBounds : ∀ r ∈ regions, RegionBound D r)
    (ledger : (regions.map (fun r => r.ends.sum)).sum = targetMass + relatorMasses.sum)
    (relators : ∀ mass ∈ relatorMasses, 2 * D ≤ mass) (target : -2 * D < targetMass) :
    False :=
  no_weighted_sphere_of_euler_lower D nonneg regions arcs targetMass relatorMasses
    degrees euler.ge localBounds ledger relators target

theorem midpoint_not_inverse (e : ZMod 5) (h : e ≠ 0) : e + e ≠ 0 := by
  revert e
  decide +kernel

#print axioms region_bound
#print axioms no_weighted_sphere
#print axioms midpoint_not_inverse

open Lean in
run_cmd do
  for n in [``region_bound, ``no_weighted_sphere, ``no_weighted_sphere_of_euler_lower, ``midpoint_not_inverse] do
    unless (← Lean.collectAxioms n).all
        (fun ax => [``propext, ``Classical.choice, ``Quot.sound].contains ax) do
      throwError m!"Unexpected axiom in {n}"

end AK3.SSeven.QfLongEndpointCurvature
