import AK3QfLongCurvatureWordSewing
import AK3QfLongCancellationSpliceEuler
import Mathlib.Data.ZMod.Basic

namespace AK3.SSeven.QfLongCurvatureSewing

open QfLongCancellation

set_option autoImplicit false

def coreSites (rows : Rows) : List (Position rows) :=
  (indices rows).filter (fun x => !isStem (atPosition rows x))

private theorem Sewing.seam_letters {rows : Rows} (s : Sewing rows) (e : Position rows × Position rows)
    (he : e ∈ s.seams) : Opposite (forward rows) e.1 e.2 := by
  have key := s.innerKeys e he
  have factor := congrArg (fun p : StemKey × Bool => p.1.2.2) key
  have sign := congrArg (fun p : StemKey × Bool => !p.2) key
  refine Prod.ext factor ?_
  simpa [interiorKey, forward, stemKey] using sign

theorem Sewing.core_matching {rows : Rows} (s : Sewing rows) :
    ∃ pairs, SpliceRun s.outer s.seams pairs ∧ (ends pairs).Perm (coreSites rows) ∧
      ∀ e ∈ pairs, Opposite (forward rows) e.1 e.2 := by
  have nd : (indices rows).Nodup := List.nodup_finRange _
  have seamNd : (ends s.seams).Nodup := s.innerSites.nodup_iff.mpr
    (List.Nodup.filter _ (List.nodup_reverse.mpr nd))
  have belongs (x : Position rows) : x ∈ ends s.outer :=
    s.outerSites.mem_iff.mpr (List.mem_finRange x)
  obtain ⟨pairs,run,cover,labels⟩ := splice_matching (forward rows) s.outer s.seams
    seamNd (fun x _ => belongs x) s.outerLetters s.seam_letters
  have all := cover.trans s.outerSites
  have disjoint := List.nodup_append.mp (all.nodup_iff.mpr nd)
  have seam (x : Position rows) : x ∈ ends s.seams ↔ isStem (atPosition rows x) = true := by
    rw [s.innerSites.mem_iff, stemSites, List.mem_filter, List.mem_reverse]
    simp [indices]
  have core (x : Position rows) : x ∈ coreSites rows ↔ ¬ x ∈ ends s.seams := by
    rw [seam]
    simp [coreSites, indices]
  refine ⟨pairs,run,(List.perm_ext_iff_of_nodup disjoint.2.1 (nd.filter _)).mpr ?_,labels⟩
  intro x
  change x ∈ ends pairs ↔ x ∈ coreSites rows
  rw [core x]
  constructor
  · exact fun inPairs inSeams => disjoint.2.2 _ inSeams _ inPairs rfl
  · intro notSeam
    have hx := all.mem_iff.mpr (List.mem_finRange x)
    exact (List.mem_append.mp hx).resolve_left notSeam

def letterCharge (factor : Fin 2) (a : Fin 2 × Bool) : ZMod 5 :=
  if a.1 = factor then if a.2 then 1 else -1 else 0

private theorem charge_inverse (factor : Fin 2) (a : Fin 2 × Bool) :
    letterCharge factor (a.1,!a.2) = -letterCharge factor a := by
  rcases a with ⟨g,s⟩
  by_cases same : g = factor <;> cases s <;> simp [letterCharge, same]

theorem charge_fifth (factor g : Fin 2) (sign : Bool) :
    ((List.replicate 5 (g,sign)).map (letterCharge factor)).sum = 0 := by
  revert factor g sign
  decide +kernel

/-- The charge of any set of positions closed under the pairing is zero.
The equation holds for either factor, independently of the number of pairs. -/
theorem charge_paired {D : Type} (label : D → Fin 2 × Bool) (factor : Fin 2)
    (pairs : List (D × D)) (keep : D → Bool)
    (closed : ∀ e ∈ pairs, keep e.1 = keep e.2)
    (labels : ∀ e ∈ pairs, Opposite label e.1 e.2) :
    (((ends pairs).filter keep).map (letterCharge factor ∘ label)).sum = 0 := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    have mark := closed (a,b) List.mem_cons_self
    have h : label b = ((label a).1, !(label a).2) :=
      labels _ List.mem_cons_self
    have tail := ih (fun e m => closed e (List.mem_cons_of_mem _ m))
      (fun e m => labels e (List.mem_cons_of_mem _ m))
    change (((a :: b :: ends rest).filter keep).map (letterCharge factor ∘ label)).sum = 0
    by_cases yes : keep a = true
    · have yes' : keep b = true := mark ▸ yes
      simp [yes, yes', tail, h, charge_inverse]
    · have no : keep a = false := Bool.eq_false_iff.mpr yes
      have no' : keep b = false := mark ▸ no
      simpa [no, no'] using tail

theorem selected_core_charge {rows : Rows} {pairs : List (Position rows × Position rows)}
    (cover : (ends pairs).Perm (coreSites rows)) (factor : Fin 2) (keep : Position rows → Bool)
    (closed : ∀ e ∈ pairs, keep e.1 = keep e.2)
    (labels : ∀ e ∈ pairs, Opposite (forward rows) e.1 e.2) :
    (((coreSites rows).filter keep).map (letterCharge factor ∘ forward rows)).sum = 0 := by
  rw [← ((cover.filter keep).map (letterCharge factor ∘ forward rows)).sum_eq]
  exact charge_paired _ _ _ _ closed labels

end AK3.SSeven.QfLongCurvatureSewing

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type} [DecidableEq D]

omit [DecidableEq D] in
private theorem components_card_one [Nonempty D] (p : Perm D) (pairs : List (D × D))
    (oneOrbit : ∀ a b : D, p.SameCycle a b) [Finite D] :
    Nat.card (Components p pairs) = 1 := by
  let cl : D → Components p pairs := Quotient.mk _
  have powers (a : D) (n : ℕ) : cl a = cl ((p^n) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (Quotient.sound (.rel _ _ (Or.inl rfl)))
  have equivalent (a b : D) : cl a = cl b := by
    obtain ⟨n,_,rfl⟩ := Perm.SameCycle.exists_pow_eq' (oneOrbit a b)
    exact powers a n
  have : Subsingleton (Components p pairs) :=
    ⟨fun a b => Quotient.inductionOn₂ a b equivalent⟩
  have : Nonempty (Components p pairs) := Nonempty.map cl inferInstance
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

private def inverseOrbits (p : Perm D) : Orbits p⁻¹ ≃ Orbits p where
  toFun := Quotient.lift (Quotient.mk _) (fun _ _ h => Quotient.sound h.of_inv)
  invFun := Quotient.lift (Quotient.mk _) (fun _ _ h => Quotient.sound h.inv)
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

private def conjugateOrbits (p q : Perm D) : Orbits p ≃ Orbits (q * p * q⁻¹) where
  toFun := Quotient.lift (fun x => Quotient.mk _ (q x)) (fun _ _ h => Quotient.sound h.conj)
  invFun := Quotient.lift (fun x => Quotient.mk _ (q⁻¹ x))
    (fun _ _ h => Quotient.sound (Perm.sameCycle_conj.mp h))
  left_inv x := Quotient.inductionOn x (fun a => by
    change Quotient.mk (Perm.SameCycle.setoid p) (q⁻¹ (q a)) = Quotient.mk _ a
    simp)
  right_inv x := Quotient.inductionOn x (fun a => by
    change Quotient.mk (Perm.SameCycle.setoid (q * p * q⁻¹)) (q (q⁻¹ a)) = Quotient.mk _ a
    simp)

theorem face_orbits_reverse (p : Perm D) (pairs : List (D × D)) (nodup : (ends pairs).Nodup) :
    Nat.card (Orbits (p⁻¹ * switches pairs)) = Nat.card (Orbits (p * switches pairs)) := by
  let mate := switches pairs
  have inverse : mate⁻¹ = mate := by
    calc
      _ = mate⁻¹ * (mate * mate) := by rw [show mate * mate = 1 from switches_mul_self pairs nodup, mul_one]
      _ = _ := by simp [← mul_assoc]
  have conjugate : mate * (p * mate)⁻¹ * mate⁻¹ = p⁻¹ * mate := by
    rw [mul_inv_rev, ← mul_assoc mate, mul_inv_cancel, one_mul, inverse]
  rw [← show mate * (p * mate)⁻¹ * mate⁻¹ = p⁻¹ * switches pairs from conjugate]
  exact (Nat.card_congr (conjugateOrbits (p * mate)⁻¹ mate)).symm.trans
    (Nat.card_congr (inverseOrbits (p * mate)))

end AK3.SSeven.QfLongCancellation

namespace AK3.SSeven.QfLongCurvatureSewing
open QfLongCancellation

set_option autoImplicit false

/-- The outer pairing on the reversed literal boundary has zero Euler
defect. This is the rotation on which stem sewing takes place. -/
theorem Sewing.initial_euler {rows : Rows} (s : Sewing rows) :
    eulerDefect (indices rows).reverse.formPerm s.outer = 0 := by
  let l := (indices rows).reverse
  have nd : l.Nodup := List.nodup_reverse.mpr (List.nodup_finRange _)
  have mem (i : Position rows) : i ∈ l := List.mem_reverse.mpr (List.mem_finRange i)
  have nonempty : l ≠ [] := by simpa [l] using s.nonempty
  have : Nonempty (Position rows) := ⟨l.head nonempty⟩
  have same (i j : Position rows) : l.formPerm.SameCycle i j := by
    have rotated : QfLongCancellation.rotation [l] = l.formPerm := by simp [QfLongCancellation.rotation]
    rw [← rotated]
    exact sameCycle_rotation_of_mem (cycles := [l]) (cycle := l)
      (by simpa using nd) (by simp) (mem i) (mem j)
  have components := components_card_one l.formPerm s.outer same
  have vertices : Nat.card (Orbits l.formPerm) = 1 := by
    simpa [QfLongCancellation.rotation] using card_orbits_rotation [l] (by simpa using nd)
      (fun i => by simpa using mem i) (by simpa using nonempty)
  have faces : Nat.card (Orbits (l.formPerm * switches s.outer)) = 1 + s.outer.length := by
    rw [show l.formPerm = (indices rows).formPerm⁻¹ from List.formPerm_reverse _]
    rw [face_orbits_reverse _ _ (s.outerSites.nodup_iff.mpr (List.nodup_finRange _))]
    exact s.outer_orbits
  change 2 * (Nat.card (Components l.formPerm s.outer) : ℤ) -
    (Nat.card (Orbits l.formPerm) : ℤ) + (s.outer.length : ℤ) -
    (Nat.card (Orbits (l.formPerm * switches s.outer)) : ℤ) = 0
  rw [components, vertices, faces]
  omega


/-- Euler defect is preserved along the actual splices, independently
of the words written on the distinguished rows. -/
theorem Sewing.splice_euler_zero {rows : Rows} (s : Sewing rows)
    {pairs : List (Position rows × Position rows)} (splices : SpliceRun s.outer s.seams pairs) :
    eulerDefect (QfLongCancellation.rotation s.innerCycles) pairs = 0 := by
  rw [s.interior]
  exact (splices.invariant _ s.innerSplits (fun p pairs => (ends pairs).Nodup ∧ eulerDefect p pairs = 0)
    (fun p _ _ _ _ _ same splice initial =>
      ⟨(splice.endpoints.nodup_iff.mpr initial.1).of_cons.of_cons,
        splice.euler_zero p same initial.1 initial.2⟩)
    ⟨s.outerSites.nodup_iff.mpr (List.nodup_finRange _), s.initial_euler⟩).2

end AK3.SSeven.QfLongCurvatureSewing
