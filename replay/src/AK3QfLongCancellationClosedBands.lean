import AK3QfLongCancellationIntervals

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [Finite D] [DecidableEq D]

omit [Finite D] in
theorem mate_ne_of_cover (pairs : List (D × D)) (distinct : (ends pairs).Nodup)
    (x : D) (cover : x ∈ ends pairs) : switches pairs x ≠ x := by
  obtain ⟨⟨a,b⟩,member,side⟩ := List.mem_flatMap.mp cover
  obtain ⟨first,second⟩ := partners distinct member
  have ne := proper_of_used distinct (a,b) member
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side : x = a ∨ x = b)
    with rfl | rfl
  · rw [first]
    exact ne.symm
  · rw [second]
    exact ne

section Closed

variable (p : Perm D) (pairs : List (D × D)) (distinct : (ends pairs).Nodup)
variable (remove : D → Prop) [DecidablePred remove]
variable (closed : ∀ x, remove x → remove (faces p pairs x))
variable (twice : ∀ x, remove x → faces p pairs (faces p pairs x) = x)
variable (x : D) (noStop : Miss (bandWalk p pairs remove closed twice) (fun y => ¬ remove y) x)

include distinct

omit [Finite D] in
/-- A boundary with no stop is itself a closed band. If the next
boundary position is removable, its predecessor at the same face is
also removable, so the band successor follows the boundary. -/
theorem miss_boundary_implies_closed_band
    (misses : Miss p (fun y => ¬ remove y) x) :
    Miss (bandWalk p pairs remove closed twice) (fun y => ¬ remove y) x := by
  let a := switches pairs
  let w := bandWalk p pairs remove closed twice
  have inv (y : D) : a (a y) = y :=
    congrArg (fun f : Perm D => f y) (switches_mul_self pairs distinct)
  have track (k : ℕ) : (w^k) x = (p^k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let y := (p^k) x
      have drop : remove (p y) := by
        apply not_not.mp
        simpa only [y,pow_succ',Perm.mul_apply] using misses (k+1)
      have sameFace : faces p pairs (a y) = p y := by
        change p (a (a y)) = p y
        rw [inv]
      have mateDrops : remove (a y) := by
        rw [← sameFace] at drop
        have twoBack : faces p pairs (faces p pairs (a y)) = a y :=
          (faces p pairs).injective (twice _ drop)
        exact twoBack ▸ closed _ drop
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,ih]
      change bivalentTurn (faces p pairs) remove closed twice (a y) = p y
      rw [bivalentTurn_apply,ite_eq_left mateDrops,sameFace]
  intro k
  rw [show (bandWalk p pairs remove closed twice ^ k) x = (p^k) x from track k]
  exact misses k

include noStop

/-- A closed band through two-position faces cannot join a boundary to
itself. A reflection on that boundary either fixes one paired position
or identifies two successive positions, producing a one-position face. -/
theorem closed_band_distinct_boundaries (cover : ∀ y : D, y ∈ ends pairs)
    (two : ∀ y, remove y → faces p pairs y ≠ y) :
    ¬ p.SameCycle x (switches pairs x) := by
  intro same
  obtain ⟨j,_,landing⟩ := same.exists_pow_eq'
  let a := switches pairs
  have mirror (k : ℕ) (bound : k ≤ j) : a ((p^k) x) = (p^(j-k)) x := by
    induction k with
    | zero => simpa only [pow_zero,Perm.one_apply,Nat.sub_zero] using landing.symm
    | succ k ih =>
      change switches pairs ((p^(k+1)) x) = _
      rw [closed_band_reverse_step p pairs distinct remove closed twice x noStop]
      change p.symm (a ((p^k) x)) = _
      rw [ih (by omega), show j-k = (j-(k+1))+1 by omega, pow_succ', Perm.mul_apply]
      exact p.symm_apply_apply _
  let k := j / 2
  by_cases parity : j % 2 = 0
  · have eq := mirror k (by dsimp [k]; omega)
    have index : j-k = k := by dsimp [k]; omega
    rw [index] at eq
    exact mate_ne_of_cover pairs distinct _ (cover _) eq
  · let y := (p^(k+1)) x
    have eq := mirror (k+1) (by dsimp [k]; omega)
    have index : j-(k+1) = k := by dsimp [k]; omega
    rw [index] at eq
    have suppressed := (closed_band_follows_boundary p pairs distinct remove closed twice x noStop (k+1)).2.1
    apply two y suppressed
    change p (a ((p^(k+1)) x)) = (p^(k+1)) x
    rw [eq,pow_succ',Perm.mul_apply]

/-- A closed band is confined to the union of the two entire boundary
orbits that it pairs. The restriction applies to the connected component
in the chart, not just to powers of the band walk. -/
theorem closed_band_component {y : D} (same : cls p pairs x = cls p pairs y) :
    p.SameCycle x y ∨ p.SameCycle (switches pairs x) y := by
  let a := switches pairs
  let P (z : D) := p.SameCycle x z ∨ p.SameCycle (a x) z
  let e := closed_band_boundary_equiv p pairs distinct remove closed twice x noStop
  have actual (z : {z : D // p.SameCycle x z}) : (e z).val = a z.val := rfl
  have aTwice (z : D) : a (a z) = z :=
    congrArg (fun f : Perm D => f z) (switches_mul_self pairs distinct)
  have walk (z : D) : P z ↔ P (p z) := by
    have step : p.SameCycle z (p z) := ⟨1,by simp⟩
    exact ⟨fun h => h.imp (·.trans step) (·.trans step),fun h => h.imp (·.trans step.symm) (·.trans step.symm)⟩
  have across (z : D) : P z → P (a z) := by
    rintro (h | h)
    · exact Or.inr (actual ⟨z,h⟩ ▸ (e ⟨z,h⟩).property)
    · obtain ⟨u,eq⟩ := e.surjective ⟨z,h⟩
      have point : a u.val = z := (actual u).symm.trans (congrArg Subtype.val eq)
      have back : a z = u.val := by rw [← point,aTwice]
      exact Or.inl (back.symm ▸ u.property)
  have sameClass : P x = P y := by
    apply closure_respects _ (Quotient.exact same)
    intro b d h
    apply propext
    rcases h with rfl | edge
    · exact walk b
    · have eq : a b = d := (partners distinct edge).1
      exact ⟨fun h => eq ▸ across b h,fun h => by
        have back := across d h
        rw [← eq,aTwice] at back
        exact back⟩
  have hx : P x := Or.inl (Perm.SameCycle.refl p x)
  show P y
  exact sameClass ▸ hx

end Closed

#print axioms miss_boundary_implies_closed_band
#print axioms closed_band_distinct_boundaries
#print axioms closed_band_component

end AK3.SSeven.QfLongCancellation
