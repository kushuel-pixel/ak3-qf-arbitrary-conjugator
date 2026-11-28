import AK3QfLongCancellationFactorEuler

namespace AK3.SSeven.QfLongCancellation.FactorSites

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [Finite D] [DecidableEq D]

def Monochrome (p : Perm D) (color : D → Fin 2) (o : Orbits p) : Prop :=
  ∀ x y, orbitRep p x = o → orbitRep p y = o → color x = color y

/-- A vertex orbit disappears in the factor chart precisely if the
entire orbit uses one factor. -/
theorem missing_iff_monochrome (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (colorMate : ∀ x, color (switches letters x) = color x) (o : Orbits p) :
    ¬ Hits p (Changes (walk p letters) color) o ↔ Monochrome p color o := by
  constructor
  · intro noTurn x y hx hy
    have same : p.SameCycle x y := Quotient.exact (hx.trans hy.symm)
    obtain ⟨n,_,rfl⟩ := same.exists_pow_eq'
    have noChange (a : D) (ha : orbitRep p a = o) : color (p a) = color a := by
      by_contra neq
      exact noTurn ⟨⟨a,(changes_iff p letters color colorMate a).mpr neq⟩,ha⟩
    have track (j : ℕ) : color ((p^j) x) = color x := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, noChange _ ?_,ih]
        exact (Quotient.sound (show p.SameCycle x ((p^j) x) from
          ⟨j,by rw [zpow_natCast]⟩)).symm.trans hx
    exact (track n).symm
  · rintro monochrome ⟨site, inOrbit⟩
    have next := (orbit_step p site.val).symm.trans inOrbit
    exact (changes_iff p letters color colorMate _).mp site.property
      (monochrome _ _ next inOrbit)

/-- Dropping the monochromatic vertex orbits leaves exactly the chart's
vertex orbits, with their original identities. -/
noncomputable def chartVertexEquiv (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (colorMate : ∀ x, color (switches letters x) = color x) :
    Orbits (prune p (Changes (walk p letters) color)) ≃
      {o : Orbits p // ¬ Monochrome p color o} := by
  classical
  refine (retainedOrbitEquiv p (Changes (walk p letters) color)).trans ?_
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun o => by
    have h := missing_iff_monochrome p letters color colorMate o
    change Hits p (Changes (walk p letters) color) o ↔ ¬ Monochrome p color o
    rw [← h, not_not])

end AK3.SSeven.QfLongCancellation.FactorSites
