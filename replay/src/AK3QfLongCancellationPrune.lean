import AK3QfLongCancellationEulerBands

namespace AK3.SSeven.QfLongCancellation.FirstReturn

open Equiv

/- The first-return and Euler-pruning lemmas from SlotReturn, SlotOrbit,
SlotFaces, EmptyOrbits, OrbitBalance, ComponentBalance and EulerTransfer.
The only diagram inputs are the permutations of the positions. -/

section Return
variable {D : Type} (p : Perm D) (K : D → Prop)

def First (x : D) (n : Nat) : Prop :=
  0<n ∧ K ((p^n) x) ∧ ∀ j, 0<j → j<n → ¬ K ((p^j) x)

theorem first_exists [Finite D] (x : Subtype K) : ∃ n, First p K x.val n := by
  classical
  let P : Nat → Prop := fun n => 0<n ∧ K ((p^n) x.val)
  have ex : ∃ n, P n := by
    refine ⟨orderOf p,orderOf_pos p,?_⟩
    rw [pow_orderOf_eq_one]
    exact x.property
  obtain ⟨pos,ret⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,pos,ret,fun j hj jn k =>
    (Nat.not_le_of_lt jn) (Nat.find_min' ex ⟨hj,k⟩)⟩

noncomputable def len [Finite D] (x : Subtype K) : Nat :=
  Classical.choose (first_exists p K x)

theorem len_spec [Finite D] (x : Subtype K) : First p K x.val (len p K x) :=
  Classical.choose_spec (first_exists p K x)

noncomputable def next [Finite D] (x : Subtype K) : Subtype K :=
  ⟨(p^(len p K x)) x.val,(len_spec p K x).2.1⟩

theorem forward_two (a b : Nat) (x : D) : (p^a) ((p^b) x) = (p^(a+b)) x := by
  rw [pow_add,Perm.mul_apply]

theorem first_inj [Finite D] : Function.Injective (next p K) := by
  intro a b eq
  have H := congrArg (fun t : Subtype K => t.val) eq
  let m := len p K a
  let n := len p K b
  change (p^m) a.val=(p^n) b.val at H
  have hA := len_spec p K a
  have hB := len_spec p K b
  have cmp {a b : D} {m n : Nat} (H : (p^m) a=(p^n) b)
      (ha : K a) (hp : 0<m) (F : First p K b n) : n≤m := by
    by_contra! lt
    have h : m+(n-m)=n := by omega
    have e : a=(p^(n-m)) b := (p^m).injective (by rw [forward_two,h]; exact H)
    exact F.2.2 (n-m) (by omega) (by omega) (e ▸ ha)
  have same : m=n := Nat.le_antisymm
    (cmp H.symm b.property hB.1 hA) (cmp H a.property hA.1 hB)
  rw [same] at H
  exact Subtype.ext ((p^n).injective H)

noncomputable def prune [Finite D] : Perm (Subtype K) :=
  Equiv.ofBijective (next p K) ⟨first_inj p K,Finite.surjective_of_injective (first_inj p K)⟩

theorem prune_spec [Finite D] (x : Subtype K) :
    (prune p K x).val=(p^(len p K x)) x.val := rfl
end Return

section Orbit
variable {D : Type} [Finite D] (p : Perm D) (K : D → Prop)

theorem reach_after_prune (n : Nat) (x y : Subtype K) (e : (p^n) x.val=y.val) :
    (prune p K).SameCycle x y := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      exact (Subtype.ext e).sameCycle _
    · let k := len p K x
      have hspec := len_spec p K x
      have le : k≤n := by
        by_contra! lt
        exact hspec.2.2 n (Nat.pos_of_ne_zero hn) lt (e.symm ▸ y.property)
      have eq : (p^(n-k)) (prune p K x).val = y.val := by
        rw [prune_spec,forward_two]
        have a : n-k+len p K x=n := by change n-k+k=n; omega
        rwa [a]
      have shorter : n-k<n := by have hk : 0<k := hspec.1; omega
      have path := ih (n-k) shorter (prune p K x) eq
      exact (show (prune p K).SameCycle x (prune p K x) from ⟨1,by simp⟩).trans path

theorem project_same (x y : Subtype K) :
    (prune p K).SameCycle x y ↔ p.SameCycle x.val y.val := by
  constructor
  · intro h
    let f : Subtype K → Orbits p := fun d => Quotient.mk _ d.val
    have s (a : Subtype K) : f a=f (prune p K a) := by
      apply Quotient.sound
      exact ⟨len p K a,by rw [zpow_natCast,prune_spec]⟩
    exact Quotient.exact (same_from_step s h)
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact reach_after_prune p K n x y e

def Hits (o : Orbits p) : Prop :=
  ∃ x : Subtype K, (Quotient.mk _ x.val : Orbits p)=o

noncomputable def mapOrbit : Orbits (prune p K) → {o : Orbits p // Hits p K o} :=
  Quotient.lift (fun x => ⟨Quotient.mk _ x.val,⟨x,rfl⟩⟩)
    (fun x y h => Subtype.ext (Quotient.sound ((project_same p K x y).mp h)))

theorem mapOrbit_inj : Function.Injective (mapOrbit p K) := by
  intro x y e
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      apply (project_same p K x y).mpr
      have q := congrArg (fun z : {o : Orbits p // Hits p K o} => z.val) e
      exact Quotient.exact q

theorem mapOrbit_surj : Function.Surjective (mapOrbit p K) := by
  intro o
  obtain ⟨x,e⟩ := o.property
  exact ⟨Quotient.mk _ x,Subtype.ext e⟩

/-- Pruning preserves exactly the orbits that meet the retained slots,
without a size bound on an interval of removed slots. -/
noncomputable def retainedOrbitEquiv :
    Orbits (prune p K) ≃ {o : Orbits p // Hits p K o} :=
  Equiv.ofBijective (mapOrbit p K) ⟨mapOrbit_inj p K,mapOrbit_surj p K⟩
end Orbit

section Face
variable {D : Type} [Finite D] (p A : Perm D) (K : D → Prop)

omit [Finite D] in
theorem first_length_unique {r : Perm D} {x : D} {m n : Nat}
    (u : First r K x m) (v : First r K x n) : m=n := by
  rcases lt_trichotomy m n with q|q|q
  · exact False.elim (v.2.2 _ u.1 q u.2.1)
  · exact q
  · exact False.elim (u.2.2 _ v.1 q v.2.1)

theorem track (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x)
    (x : Subtype K) (n : Nat) (pos : 0<n) (last : n≤len p K (ak x)) :
    ((p*A)^n) x.val=(p^n) (ak x).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · subst n
      rw [pow_one,pow_one,Perm.mul_apply,lifted]
    · have np : 0<n := Nat.pos_of_ne_zero e
      have nlt : n<len p K (ak x) := by omega
      rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih np (by omega)]
      change p (A ((p^n) (ak x).val)) = _
      rw [fixed _ ((len_spec p K (ak x)).2.2 n np nlt)]
      rfl

/-- Removing unpaired slots commutes with forming the face successor:
take the retained mate first, then the first surviving vertex step. -/
theorem prune_face (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x) :
    prune (p*A) K = prune p K * ak := by
  apply Equiv.ext
  intro x
  let n := len p K (ak x)
  have h := len_spec p K (ak x)
  have ff : First (p*A) K x.val n := by
    refine ⟨h.1,?_,?_⟩
    · rw [track p A K ak lifted fixed x n h.1 (by omega)]
      exact h.2.1
    · intro j hj jl
      rw [track p A K ak lifted fixed x j hj (by omega)]
      exact h.2.2 j hj jl
  have e := first_length_unique K (len_spec (p*A) K x) ff
  apply Subtype.ext
  rw [Perm.mul_apply,prune_spec,prune_spec,e]
  exact track p A K ak lifted fixed x n h.1 (by omega)
end Face

section Empty
variable {D : Type} (p A : Perm D) (K : D → Prop)

def Miss (x : D) : Prop := ∀ n : Nat, ¬ K ((p^n) x)

theorem off_graph {x : D} (fixed : ∀ x, ¬K x → A x=x)
    (avoid : Miss p K x) (n : Nat) :
    ((p*A)^n) x=(p^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply,ih]
    change p (A ((p^n) x))=p ((p^n) x)
    rw [fixed _ (avoid n)]

theorem off_graph_rev {x : D} (fixed : ∀ x, ¬K x → A x=x)
    (avoid : Miss (p*A) K x) (n : Nat) :
    ((p*A)^n) x=(p^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (p*A),pow_succ' p,Perm.mul_apply,Perm.mul_apply]
    change p (A (((p*A)^n) x))=p ((p^n) x)
    rw [fixed _ (avoid n),ih]

theorem misses_same {x : D} (fixed : ∀ x, ¬K x → A x=x) :
    Miss p K x ↔ Miss (p*A) K x := by
  constructor
  · intro h n
    rw [off_graph p A K fixed h n]
    exact h n
  · intro h n
    rw [←off_graph_rev p A K fixed h n]
    exact h n

/-- A discarded orbit that does not meet any retained slot is the same
as a vertex or a face orbit. There is no change of its underlying slots. -/
theorem missing_cycle_same [Finite D] {x y : D} (fixed : ∀ x, ¬K x → A x=x)
    (away : Miss p K x) : p.SameCycle x y ↔ (p*A).SameCycle x y := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [zpow_natCast,off_graph p A K fixed away n,e]⟩
  · intro h
    obtain ⟨n,_,e⟩ := h.exists_pow_eq'
    exact ⟨n,by rw [zpow_natCast,←off_graph p A K fixed away n,e]⟩
end Empty

section Balance
variable {D : Type} [Finite D] (p : Perm D) (K : D → Prop)

abbrev rep (x : D) : Orbits p := Quotient.mk _ x
abbrev Lost := {o : Orbits p // ¬Hits p K o}

theorem miss_iff {x : D} : Miss p K x ↔ ¬Hits p K (rep p x) := by
  constructor
  · intro m h
    obtain ⟨y,eq⟩ := h
    have t : p.SameCycle y.val x := Quotient.exact eq
    obtain ⟨n,_,e⟩ := t.symm.exists_pow_eq'
    exact m n (e.symm ▸ y.property)
  · intro h n hn
    apply h
    exact ⟨⟨(p^n) x,hn⟩,Quotient.sound ⟨-(n:ℤ),by rw [zpow_neg,zpow_natCast]; simp⟩⟩

theorem orbit_card_split :
    Nat.card (Orbits p) = Nat.card (Orbits (prune p K)) + Nat.card (Lost p K) := by
  classical
  have e := (Equiv.sumCompl (Hits p K)).symm
  rw [Nat.card_congr e,Nat.card_sum,←Nat.card_congr (retainedOrbitEquiv p K)]

variable (A : Perm D) (fixed : ∀ x, ¬K x → A x=x)

noncomputable def pushLost (o : Lost p K) : Lost (p*A) K := by
  let x := Quotient.out o.val
  have eq : rep p x=o.val := Quotient.out_eq _
  have m : Miss p K x := (miss_iff p K).mpr (eq.symm ▸ o.property)
  exact ⟨rep (p*A) x,(miss_iff (p*A) K).mp ((misses_same p A K fixed).mp m)⟩

theorem pushLost_rep {x : D} (m : Miss p K x) :
    (pushLost p K A fixed ⟨rep p x,(miss_iff p K).mp m⟩).val=rep (p*A) x := by
  apply Quotient.sound
  exact ((missing_cycle_same p A K fixed m).mp
    (Quotient.exact (Quotient.out_eq (rep p x))).symm).symm

theorem pushLost_inj : Function.Injective (pushLost p K A fixed) := by
  intro a b e
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      have mx := (miss_iff p K).mpr ha
      have my := (miss_iff p K).mpr hb
      have g := congrArg Subtype.val e
      rw [pushLost_rep p K A fixed mx,pushLost_rep p K A fixed my] at g
      exact Subtype.ext (Quotient.sound ((missing_cycle_same p A K fixed mx).mpr (Quotient.exact g)))

theorem pushLost_surj : Function.Surjective (pushLost p K A fixed) := by
  rintro ⟨o,h⟩
  induction o using Quotient.inductionOn with
  | _ x =>
    have m := (misses_same p A K fixed).mpr ((miss_iff (p*A) K).mpr h)
    exact ⟨⟨rep p x,(miss_iff p K).mp m⟩,Subtype.ext (pushLost_rep p K A fixed m)⟩

include fixed in
theorem lost_card_same : Nat.card (Lost p K)=Nat.card (Lost (p*A) K) :=
  Nat.card_congr (Equiv.ofBijective _ ⟨pushLost_inj p K A fixed,pushLost_surj p K A fixed⟩)
end Balance

section Component
variable {D : Type} [Finite D] (p A : Perm D) (K : D → Prop)

def mix (p A : Perm D) (x y : D) : Prop := p.SameCycle x y ∨ A x=y
abbrev Mix (p A : Perm D) := Quot (mix p A)
abbrev mrep (p A : Perm D) (x : D) : Mix p A := Quot.mk _ x

variable (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
variable (fixed : ∀ x, ¬K x → A x=x)

noncomputable def pushVertex (o : Orbits p) : Mix (prune p K) ak ⊕ Lost p K := by
  classical
  exact if h : Hits p K o then .inl (mrep _ _ (Classical.choose h)) else .inr ⟨o,h⟩

theorem pushVertex_kept (x : Subtype K) :
    pushVertex p K ak (rep p x.val) = .inl (mrep (prune p K) ak x) := by
  classical
  have h : Hits p K (rep p x.val) := ⟨x,rfl⟩
  unfold pushVertex
  rw [dite_eq_left h]
  apply congrArg Sum.inl
  exact Quot.sound (.inl ((project_same p K _ _).mpr (Quotient.exact (Classical.choose_spec h))))

noncomputable def pushMix : Mix p A → Mix (prune p K) ak ⊕ Lost p K :=
  Quot.lift (fun x => pushVertex p K ak (rep p x)) (by
    intro x y h
    rcases h with h|rfl
    · exact congrArg (pushVertex p K ak) (Quotient.sound h)
    · by_cases hx : K x
      · let xx : Subtype K := ⟨x,hx⟩
        change pushVertex p K ak (rep p xx.val) = pushVertex p K ak (rep p (A xx.val))
        rw [←lifted xx,pushVertex_kept,pushVertex_kept]
        exact congrArg Sum.inl (Quot.sound (.inr rfl))
      · rw [fixed x hx])

def pullKept : Mix (prune p K) ak → Mix p A :=
  Quot.lift (fun x => mrep p A x.val) (by
    intro x y h
    rcases h with h|rfl
    · exact Quot.sound (.inl ((project_same p K x y).mp h))
    · exact Quot.sound (.inr (lifted x).symm))

def pullVertex : Orbits p → Mix p A :=
  Quotient.lift (mrep p A) (fun _ _ h => Quot.sound (.inl h))

noncomputable def mixEquiv : Mix p A ≃ Mix (prune p K) ak ⊕ Lost p K where
  toFun := pushMix p A K ak lifted fixed
  invFun
    | .inl m => pullKept p A K ak lifted m
    | .inr o => pullVertex p A o.val
  left_inv m := by
    induction m using Quot.ind with
    | _ x =>
      change (match pushVertex p K ak (rep p x) with
        | .inl m => pullKept p A K ak lifted m
        | .inr o => pullVertex p A o.val) = mrep p A x
      classical
      unfold pushVertex
      by_cases h : Hits p K (rep p x)
      · rw [dite_eq_left h]
        exact congrArg (pullVertex p A) (Classical.choose_spec h)
      · rw [dite_eq_right h]
        rfl
  right_inv m := by
    rcases m with m|⟨o,h⟩
    · induction m using Quot.ind with
      | _ x => exact pushVertex_kept p K ak x
    · induction o using Quotient.inductionOn with
      | _ x =>
        change pushVertex p K ak (rep p x) = _
        simp [pushVertex,h]

include lifted fixed in
theorem comp_card_split :
    Nat.card (Mix p A) = Nat.card (Mix (prune p K) ak)+Nat.card (Lost p K) := by
  rw [Nat.card_congr (mixEquiv p A K ak lifted fixed),Nat.card_sum]
end Component

section Euler
variable {D : Type} [Finite D] [DecidableEq D]
omit [DecidableEq D] in
theorem prune_euler (p A : Perm D) (K : D → Prop)
    (ak : Perm (Subtype K)) (lifted : ∀ x, (ak x).val=A x.val)
    (fixed : ∀ x, ¬K x → A x=x) (edges : Nat) :
    deficit (Nat.card (Orbits (prune p K))) edges
      (Nat.card (Orbits (prune p K * ak))) (Nat.card (Mix (prune p K) ak)) =
    deficit (Nat.card (Orbits p)) edges (Nat.card (Orbits (p*A))) (Nat.card (Mix p A)) := by
  have cv := orbit_card_split p K
  have cf := orbit_card_split (p*A) K
  have cc := comp_card_split p A K ak lifted fixed
  rw [prune_face p A K ak lifted fixed,←lost_card_same p K A fixed] at cf
  unfold deficit
  rw [cv,cf,cc]
  omega
end Euler

#print axioms prune_euler

end AK3.SSeven.QfLongCancellation.FirstReturn
