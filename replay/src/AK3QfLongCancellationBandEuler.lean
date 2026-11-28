import AK3QfLongCancellationBandEnds
import AK3QfLongCancellationComponent

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

private theorem card_two_fibres {D R : Type} [Finite D] [Finite R] (f : D → R)
    (two : ∀ y, Nat.card {x : D // f x = y} = 2) :
    Nat.card D = 2 * Nat.card R := by
  let e : D ≃ R × Fin 2 := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun y => Finite.equivFinOfCardEq (two y)))
  simpa only [Nat.card_prod,Nat.card_fin,Nat.mul_comm] using Nat.card_congr e

private theorem orbit_fibre_two {D : Type} [Finite D] (r : Perm D) (x : D)
    (twice : r (r x) = x) (ne : r x ≠ x) :
    Nat.card {y : D // orbitRep r y = orbitRep r x} = 2 := by
  let a : {y : D // orbitRep r y = orbitRep r x} := ⟨x,rfl⟩
  let b : {y : D // orbitRep r y = orbitRep r x} := ⟨r x,(orbit_step r x).symm⟩
  refine Nat.card_eq_two_iff.mpr ⟨a,b,fun eq => ne (congrArg Subtype.val eq.symm),?_⟩
  have only (k : ℕ) : (r^k) x = x ∨ (r^k) x = r x := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg r h)
      · exact Or.inl ((congrArg r h).trans twice)
  apply Set.eq_univ_of_forall
  intro y
  have same : r.SameCycle x y.val := Quotient.exact y.property.symm
  obtain ⟨j,_,hit⟩ := same.exists_pow_eq'
  rcases only j with left | right
  · exact Or.inl (Subtype.ext (hit.symm.trans left))
  · exact Or.inr (show y = b from Subtype.ext (hit.symm.trans right))

variable {D : Type} [Finite D] [DecidableEq D]

section Counts

variable (p : Perm D) (pairs : List (D × D))

local notation "q" => faces p pairs
variable (drop : BivalentSelection (faces p pairs))

local notation "K" => drop.Keep
local notation "a'" => SelectedBands.endpoint p pairs drop

private theorem paired_slots (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs) :
    Nat.card D = 2 * pairs.length := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  have all : (ends pairs).toFinset = (Finset.univ : Finset D) := by
    ext x
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cover x
  have uses : (ends pairs).length = Fintype.card D := by
    rw [← List.toFinset_card_of_nodup nd,all,Finset.card_univ]
  have count (es : List (D × D)) : (ends es).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih => change (ends es).length+2 = 2*(es.length+1); omega
  rw [Nat.card_eq_fintype_card,← uses,count]

private theorem retained_slots (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs) :
    Nat.card (Subtype K) = 2 * Nat.card (Orbits a') := by
  apply card_two_fibres (orbitRep a')
  intro o
  induction o using Quotient.inductionOn with
  | h x =>
    exact orbit_fibre_two a' x (SelectedBands.endpoint_reverse p pairs drop nd x).2 (SelectedBands.endpoint_ne p pairs drop nd cover x)

private theorem removed_slots :
    Nat.card {x : D // ¬ K x} = 2 * Nat.card (Lost q K) := by
  let forget (x : {x : D // ¬ K x}) : Lost q K :=
    ⟨orbitRep q x.val,(miss_iff q K).mp (fun j => by
      have h := x.property
      induction j with
      | zero => exact h
      | succ j ih =>
        rw [pow_succ',Perm.mul_apply]
        intro stop
        exact ih ((SelectedBands.stop_face_iff p pairs drop _).mp stop))⟩
  apply card_two_fibres forget
  intro o
  let fibre := {x : D // orbitRep q x = o.val}
  let e : {x : {x : D // ¬ K x} // forget x = o} ≃ fibre :=
    ⟨fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩,
      fun x => ⟨⟨x.val,fun hit => o.property ⟨⟨x.val,hit⟩,x.property⟩⟩,Subtype.ext x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  obtain ⟨x,hx⟩ := Quotient.exists_rep o.val
  have absent : ¬ K x := fun hit => o.property ⟨⟨x,hit⟩,hx⟩
  classical
  have removed : drop.remove x := not_not.mp absent
  rw [Nat.card_congr e]
  change Nat.card {y : D // orbitRep q y = o.val} = 2
  rw [← hx]
  exact orbit_fibre_two q x (drop.twice x removed) (drop.ne x removed)

theorem selected_band_count (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs) :
    Nat.card (Orbits a') + Nat.card (Lost q K) = pairs.length := by
  classical
  have slots := Nat.card_congr (Equiv.sumCompl K).symm
  rw [Nat.card_sum,paired_slots pairs nd cover,retained_slots p pairs drop nd cover,
    removed_slots p pairs drop] at slots
  omega

/-- Simultaneous suppression removes one edge and one face per
bivalent face. If all boundary rows retain positions, the spherical
Euler relation survives with the compressed band and face orbits. -/
theorem selected_band_euler (chi : ℕ) (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs)
    (sphere : Nat.card (Orbits q) + Nat.card (Orbits p) = pairs.length + chi)
    (boundaryHits : ∀ x : D, Hits p K (orbitRep p x)) :
    Nat.card (Orbits (prune q K)) + Nat.card (Orbits (prune p K)) =
      Nat.card (Orbits a') + chi := by
  classical
  have count := selected_band_count p pairs drop nd cover
  have faceCycles := orbit_card_split q K
  have boundaryCycles := orbit_card_split p K
  let _ : IsEmpty (Lost p K) :=
    ⟨fun o => by
      obtain ⟨x,hx⟩ := Quotient.exists_rep o.val
      exact o.property (hx ▸ boundaryHits x)⟩
  rw [Nat.card_of_isEmpty (α := Lost p K),add_zero] at boundaryCycles
  rw [faceCycles,boundaryCycles] at sphere
  omega

theorem band_euler_sphere (nd : (ends pairs).Nodup) (cover : ∀ x : D, x ∈ ends pairs)
    (sphere : Nat.card (Orbits q) + Nat.card (Orbits p) = pairs.length + 2)
    (boundaryHits : ∀ x : D, Hits p (BandStop p pairs) (orbitRep p x)) :
    Nat.card (Orbits (prune q (BandStop p pairs))) + Nat.card (Orbits (prune p (BandStop p pairs))) =
      Nat.card (Orbits (bandEnds p pairs)) + 2 :=
  selected_band_euler p pairs (BivalentSelection.all q) 2 nd cover sphere boundaryHits

end Counts

#print axioms band_euler_sphere

end AK3.SSeven.QfLongCancellation
