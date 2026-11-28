import AK3QfLongCancellationIntervals
import AK3QfLongCurvatureOccurrences

namespace AK3.SSeven.QfLongCurvatureDiagram

open Equiv QfLongCancellation QfLongCancellation.FirstReturn
set_option autoImplicit false

theorem perm_occurrences {D : Type} [Finite D] (l : List D)
    (nd : l.Nodup) (all : ∀ x, x ∈ l) : l.Perm (occurrences D) :=
  (List.perm_ext_iff_of_nodup nd (occurrences_nodup D)).mpr
    (fun x => iff_of_true (all x) (mem_occurrences x))

section Intervals

variable {D : Type} [Finite D] (w : Perm D) (keep : D → Prop)

private noncomputable def offsets (x : Subtype keep) : List (IntervalPosition w keep) :=
  (List.ofFn fun i : Fin (len w keep x) => (⟨x,i⟩ : IntervalPosition w keep)).reverse

private theorem offsets_cover :
    ((occurrences (Subtype keep)).flatMap (offsets w keep)).Perm
      (occurrences (IntervalPosition w keep)) := by
  apply perm_occurrences
  · refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro x _
      exact (List.nodup_reverse).mpr (List.nodup_ofFn_ofInjective (fun i j eq =>
        eq_of_heq (Sigma.mk.inj eq).2))
    · apply (occurrences_nodup (Subtype keep)).imp_of_mem
      intro a b ha hb distinct
      change List.Disjoint (offsets w keep a) (offsets w keep b)
      rw [List.disjoint_left]
      intro site ia ib
      obtain ⟨i,ie⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ia)
      obtain ⟨j,je⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ib)
      exact distinct (congrArg Sigma.fst (ie.trans je.symm))
  · rintro ⟨x,i⟩
    exact List.mem_flatMap.mpr ⟨x,mem_occurrences x,List.mem_reverse.mpr
      (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

/-- Reversing each side back to the original row orientation preserves
the exact multiset of position weights. -/
theorem intervals_cover_mapped {E : Type} [Finite E]
    (bij : IntervalPosition w keep ≃ E) (mass : E → ℤ) :
    ((occurrences (Subtype keep)).flatMap (fun x =>
      (List.ofFn fun i : Fin (len w keep x) => mass (bij ⟨x,i⟩)).reverse)).Perm
      ((occurrences E).map mass) := by
  have transport : ((occurrences (IntervalPosition w keep)).map bij).Perm (occurrences E) :=
    perm_occurrences _ ((occurrences_nodup _).map bij.injective) (fun y => by
      obtain ⟨x,rfl⟩ := bij.surjective y
      exact List.mem_map_of_mem (mem_occurrences x))
  have before := ((offsets_cover w keep).map (mass ∘ bij)).trans
    (by simpa only [List.map_map] using transport.map mass)
  rw [List.map_flatMap] at before
  simpa only [offsets, List.map_reverse, List.map_ofFn, Function.comp_def] using before

theorem intervals_cover_slots
    (bij : IntervalPosition w keep ≃ D)
    (follows : ∀ x, bij x = intervalAt w keep x) (mass : D → ℤ) :
    ((occurrences (Subtype keep)).flatMap (fun x =>
      (List.ofFn fun i : Fin (len w keep x) => mass (intervalAt w keep ⟨x,i⟩)).reverse)).Perm
      ((occurrences D).map mass) := by
  simpa only [follows] using intervals_cover_mapped w keep bij mass

end Intervals

section Matching

variable {S : Type} [Finite S] (a : Perm S)

theorem pairs_cover (twice : Function.Involutive a) (free : ∀ x, a x ≠ x) :
    ((occurrences (Orbits a)).flatMap (fun o => [Quotient.out o,a (Quotient.out o)])).Perm
      (occurrences S) := by
  have here (o : Orbits a) (x : S) (h : x ∈ [Quotient.out o,a (Quotient.out o)]) :
      orbitRep a x = o := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact Quotient.out_eq o
    · exact (orbit_step a _).symm.trans (Quotient.out_eq o)
  apply perm_occurrences
  · refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro o _
      simp [(free (Quotient.out o)).symm]
    · apply (occurrences_nodup (Orbits a)).imp_of_mem
      intro u v _ _ unequal
      change List.Disjoint [Quotient.out u,a (Quotient.out u)] [Quotient.out v,a (Quotient.out v)]
      rw [List.disjoint_left]
      exact fun x hx hy => unequal ((here u x hx).symm.trans (here v x hy))
  · intro x
    let o := orbitRep a x
    let y := Quotient.out o
    have near : a.SameCycle y x := Quotient.exact (Quotient.out_eq o)
    obtain ⟨k,_,hit⟩ := near.exists_pow_eq'
    have all (i : ℕ) : (a^i) y = y ∨ (a^i) y = a y := by
      induction i with
      | zero => exact Or.inl rfl
      | succ i ih =>
        rw [pow_succ',Perm.mul_apply]
        rcases ih with e | e
        · exact Or.inr (congrArg a e)
        · exact Or.inl ((congrArg a e).trans (twice y))
    have member : x = y ∨ x = a y := hit ▸ all k
    exact List.mem_flatMap.mpr ⟨o,mem_occurrences o,by simpa using member⟩

end Matching

end AK3.SSeven.QfLongCurvatureDiagram
