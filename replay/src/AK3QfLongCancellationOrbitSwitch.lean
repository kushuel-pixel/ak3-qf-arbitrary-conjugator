import AK3QfLongCancellationOrbits

namespace AK3.SSeven.QfLongCancellation
open Equiv

/- The orbit switch kernel from SwitchOrbit, SwitchMerge, and SwitchCount.
It needs only the permutation orbit quotient, independent of the boundary presentation. -/

section
variable {D : Type} [DecidableEq D] [Finite D]

def twist (p : Equiv.Perm D) (a b : D) := p * Equiv.swap a b

omit [Finite D] in
theorem twist_twice (p : Equiv.Perm D) (a b : D) :
    twist (twist p a b) a b = p := by
  simp [twist,mul_assoc]

/-- If two different corners lie in one cycle, switching their successors
puts them in different cycles. The arc between them closes on itself. -/
theorem split_cycle {p : Equiv.Perm D} {a b : D}
    (ab : a ≠ b) (same : p.SameCycle a b) :
    ¬ (twist p a b).SameCycle a b := by
  classical
  let q := twist p a b
  let P : Nat → Prop := fun k => (p^k) a = b
  obtain ⟨m,_,hm⟩ := Perm.SameCycle.exists_pow_eq' same
  have ex : ∃ k, P k := ⟨m,hm⟩
  let k := Nat.find ex
  have reach : (p^k) a=b := Nat.find_spec ex
  have minimal {j : Nat} (hj : j<k) : (p^j) a≠b := by
    intro e
    exact (Nat.not_le_of_lt hj) (Nat.find_min' ex e)
  have pos : 0<k := by
    by_contra! h
    have e : k=0 := by omega
    rw [e,pow_zero] at reach
    exact ab reach
  have avoid_a {j : Nat} (hj : 0<j) (jk : j≤k) : (p^j) a≠a := by
    intro e
    have sub : k-j+j=k := by omega
    have ee := congrArg (fun x : D => (p^(k-j)) x) e
    rw [←Perm.mul_apply,←pow_add,sub,reach] at ee
    exact minimal (by omega : k-j<k) ee.symm
  have arc (j : Nat) (hj : 0<j) (jk : j≤k) : (q^j) b=(p^j) a := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases z : j=0
      · subst j
        simp [q,twist,Perm.mul_apply]
      · rw [pow_succ' q, pow_succ' p,Perm.mul_apply,Perm.mul_apply,
          ih (by omega) (by omega)]
        change p (Equiv.swap a b ((p^j) a)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (avoid_a (by omega) (by omega)) (minimal (by omega))]
  have closed := (arc k pos (by omega)).trans reach
  have mult (s : Nat) : (q^(s*k)) b=b := by
    rw [Nat.mul_comm,pow_mul]
    exact Perm.pow_apply_eq_self_of_apply_eq_self closed s
  intro new
  obtain ⟨r,_,hr⟩ := Perm.SameCycle.exists_pow_eq' new.symm
  have mod_eq : r%k+(r/k)*k=r := by
    have t := Nat.mod_add_div r k
    simpa only [Nat.mul_comm] using t
  have hmod : (q^(r%k)) b=a := by
    have e := congrArg (fun x : D => (q^(r%k)) x) (mult (r/k))
    rw [←Perm.mul_apply,←pow_add,mod_eq,hr] at e
    exact e.symm
  have lt := Nat.mod_lt r pos
  by_cases rz : r%k=0
  · rw [rz,pow_zero] at hmod
    exact ab hmod.symm
  · rw [arc _ (by omega) (by omega)] at hmod
    exact avoid_a (by omega : 0<r%k) (by omega) hmod

theorem switch_toggle {p : Equiv.Perm D} {a b : D} (ab : a ≠ b) :
    (twist p a b).SameCycle a b ↔ ¬ p.SameCycle a b := by
  constructor
  · intro h e
    exact split_cycle ab e h
  · intro h
    by_contra hn
    apply h
    by_contra hp
    -- Forward traversal on distinct original cycles merges the two.
    -- This direction is supplied by the companion join proof.
    exact hn (by
      obtain ⟨n,np,nq⟩ := Perm.SameCycle.exists_pow_eq'' (Perm.SameCycle.refl p b)
      have neA (j : Nat) : (p^j) b ≠ a := by
        intro e
        exact hp (Perm.SameCycle.symm ⟨j,by simpa using e⟩)
      have minB : ∃ s : Nat, 0 < s ∧ (p^s) b = b := ⟨n,np,nq.2⟩
      let s := Nat.find minB
      have sb := Nat.find_spec minB
      have firstB (j : Nat) (jp : 0<j) (js : j<s) : (p^j) b≠b := by
        intro e
        exact (Nat.not_le_of_lt js) (Nat.find_min' minB ⟨jp,e⟩)
      let q := twist p a b
      have walk (j : Nat) (jp : 0<j) (js : j≤s) : (q^j) a=(p^j) b := by
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases z : j=0
          · subst j
            simp [q,twist,Perm.mul_apply]
          · rw [pow_succ' q,pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih (by omega) (by omega)]
            change p (Equiv.swap a b ((p^j) b)) = _
            rw [Equiv.swap_apply_of_ne_of_ne (neA j) (firstB _ (by omega) (by omega))]
      exact ⟨s,by simpa using (walk s sb.1 (by omega)).trans sb.2⟩)
end

def Collapse {D : Type} (a b : D) (x y : D) : Prop := x=a ∧ y=b

theorem same_from_step {D T : Type} [Finite D] {p : Equiv.Perm D} {f : D → T}
    (s : ∀ x, f x=f (p x)) {x y : D} (h : p.SameCycle x y) : f x=f y := by
  obtain ⟨n,hlt,hn⟩ := Perm.SameCycle.exists_pow_eq' h
  rw [←hn]
  clear h hlt hn y
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,←s,←ih]

theorem swap_respects_value {D T : Type} [DecidableEq D]
    {f : D → T} {a b : D} (h : f a=f b) (x : D) :
    f (Equiv.swap a b x)=f x := by
  rw [Equiv.swap_apply_def]
  split_ifs with ha hb
  · rw [ha,h]
  · rw [hb,h]
  · rfl

section
variable {D : Type} [DecidableEq D] [Finite D]

abbrev orbitRep (p : Perm D) (x : D) : Orbits p := Quotient.mk _ x

omit [DecidableEq D] [Finite D] in
theorem orbit_step (p : Perm D) (x : D) : orbitRep p x=orbitRep p (p x) :=
  Quotient.sound (show p.SameCycle x (p x) from ⟨1,by simp⟩)

def collapsed (p : Perm D) (a b : D) :=
  Quot (Collapse (orbitRep p a) (orbitRep p b))

abbrev classAfter (p : Perm D) (a b : D) (x : D) : collapsed p a b :=
  Quot.mk _ (orbitRep p x)

omit [DecidableEq D] [Finite D] in
theorem classAfter_bridge (p : Perm D) (a b : D) :
    classAfter p a b a = classAfter p a b b :=
  Quot.sound (show Collapse _ _ (orbitRep p a) (orbitRep p b) from ⟨rfl,rfl⟩)

omit [Finite D] in
theorem twist_respects_collapse (p : Perm D) (a b x : D) :
    classAfter p a b x=classAfter p a b (twist p a b x) := by
  change classAfter p a b x=classAfter p a b (p (Equiv.swap a b x))
  have e := swap_respects_value (classAfter_bridge p a b) x
  exact e.symm.trans (congrArg (Quot.mk _) (orbit_step p _))

/-- If the switched permutation joins the two marked points, its orbits
are exactly the old orbit set with the two marked classes identified. -/
def mergedEquiv (p : Perm D) (a b : D)
    (joined : (twist p a b).SameCycle a b) :
    Orbits (twist p a b) ≃ collapsed p a b where
  toFun := Quotient.lift (classAfter p a b) (fun _ _ h =>
    same_from_step (twist_respects_collapse p a b) h)
  invFun := Quot.lift (Quotient.lift (orbitRep (twist p a b)) (by
    intro x y j
    apply same_from_step _ j
    intro d
    have h : orbitRep (twist p a b) a=orbitRep (twist p a b) b := Quotient.sound joined
    have r := swap_respects_value h d
    have st := orbit_step (twist p a b) (Equiv.swap a b d)
    have e : (twist p a b) (Equiv.swap a b d) = p d := by
      change p (Equiv.swap a b (Equiv.swap a b d)) = p d
      simp
    rw [e] at st
    exact r.symm.trans st)) (by
      rintro x y ⟨rfl,rfl⟩
      exact Quotient.sound joined)
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun y => Quotient.inductionOn y (fun _ => rfl))
end

section
variable {D : Type} [DecidableEq D] (a b : D) (ab : a ≠ b)

def keepOne (x : D) : {d : D // d ≠ b} :=
  if h : x=b then ⟨a,ab⟩ else ⟨x,h⟩

def collapsedPointEquiv : Quot (Collapse a b) ≃ {d : D // d ≠ b} where
  toFun := Quot.lift (keepOne a b ab) (by
    rintro x y ⟨rfl,rfl⟩
    simp [keepOne,ab])
  invFun p := Quot.mk _ p.val
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ x =>
      by_cases h : x=b
      · subst x
        change Quot.mk (Collapse a b) (keepOne a b ab b).val=Quot.mk _ b
        simp only [keepOne]
        exact Quot.sound ⟨rfl,rfl⟩
      · change Quot.mk (Collapse a b) (keepOne a b ab x).val=Quot.mk _ x
        simp [keepOne,h]
  right_inv := by
    rintro ⟨x,h⟩
    change keepOne a b ab x=_
    simp [keepOne,h]

def dropPointEquiv : D ≃ Option {d : D // d ≠ b} where
  toFun x := if h : x=b then none else some ⟨x,h⟩
  invFun x := (x.map Subtype.val).getD b
  left_inv x := by
    by_cases h : x=b <;> simp [h]
  right_inv x := by
    rcases x with _ | ⟨x,h⟩ <;> simp [*]

end

theorem card_point_collapse {D : Type} [Finite D] {a b : D} (ab : a ≠ b) :
    Nat.card (Quot (Collapse a b)) + 1 = Nat.card D := by
  classical
  rw [Nat.card_congr (collapsedPointEquiv a b ab),
    Nat.card_congr (dropPointEquiv b),Finite.card_option]

/-- Two distinct old cycles are merged by the switch, and the actual orbit
quotient loses exactly one class. -/
theorem card_merge {D : Type} [Finite D] [DecidableEq D] {p : Perm D} {a b : D}
    (ab : a ≠ b) (separate : ¬ p.SameCycle a b) :
    Nat.card (Orbits (twist p a b)) + 1 = Nat.card (Orbits p) := by
  have join := (switch_toggle ab).mpr separate
  rw [Nat.card_congr (mergedEquiv p a b join)]
  apply card_point_collapse
  intro eq
  exact separate (Quotient.exact eq)

/-- Switching within one old cycle adds exactly one new class. -/
theorem card_split {D : Type} [Finite D] [DecidableEq D] {p : Perm D} {a b : D}
    (ab : a ≠ b) (joined : p.SameCycle a b) :
    Nat.card (Orbits (twist p a b)) = Nat.card (Orbits p) + 1 := by
  have sep := split_cycle ab joined
  have e := card_merge (p := twist p a b) ab sep
  rw [twist_twice] at e
  exact e.symm

end AK3.SSeven.QfLongCancellation
