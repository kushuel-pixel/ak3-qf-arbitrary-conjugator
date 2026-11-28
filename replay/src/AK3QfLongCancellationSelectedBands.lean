import AK3QfLongCancellationClosedBands

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

/-- The face cycles selected for suppression. Keeping the other
degree-two cycles allows regions with more than one boundary loop. -/
structure BivalentSelection {D : Type} (q : Perm D) where
  remove : D → Prop
  closed : ∀ x, remove x → remove (q x)
  twice : ∀ x, remove x → q (q x) = x
  ne : ∀ x, remove x → q x ≠ x

namespace BivalentSelection

variable {D : Type} {q : Perm D}

abbrev Keep (s : BivalentSelection q) (x : D) := ¬ s.remove x

theorem remove_step (s : BivalentSelection q) (x : D) : s.remove (q x) ↔ s.remove x :=
  ⟨fun h => (q.injective (s.twice _ h)) ▸ s.closed _ h,s.closed x⟩

def all (q : Perm D) : BivalentSelection q where
  remove x := q (q x) = x ∧ q x ≠ x
  closed _ h := ⟨congrArg q h.1,fun eq => h.2 (q.injective eq)⟩
  twice _ h := h.1
  ne _ h := h.2

end BivalentSelection

namespace SelectedBands

variable {D : Type} [Finite D] [DecidableEq D]

section BandEnds

variable (p : Perm D) (pairs : List (D × D))

local notation "a" => switches pairs
local notation "q" => faces p pairs

variable (drop : BivalentSelection (faces p pairs))

local notation "K" => drop.Keep

private noncomputable def turn : Perm D :=
  letI : DecidablePred drop.remove := Classical.decPred _
  bivalentTurn q drop.remove drop.closed drop.twice

noncomputable def walk : Perm D := turn p pairs drop * a

local notation "b" => turn p pairs drop
local notation "w" => walk p pairs drop

noncomputable def endpoint : Perm (Subtype K) := prune w K

omit [Finite D] in
private theorem turn_stop (x : D) (stop : K x) : b x = x := by
  classical
  unfold turn
  rw [bivalentTurn_apply,ite_eq_right stop]

omit [Finite D] in
private theorem turn_twice (x : D) : b (b x) = x := by
  change (turn p pairs drop).symm (b x) = x
  exact (turn p pairs drop).symm_apply_apply x

omit [Finite D] in
private theorem turn_fixed_iff (x : D) : b x = x ↔ K x := by
  classical
  refine ⟨fun eq gone => drop.ne x gone ?_,turn_stop p pairs drop x⟩
  unfold turn at eq
  rwa [bivalentTurn_apply,ite_eq_left gone] at eq

omit [Finite D] in
theorem stop_face_iff (x : D) : K (q x) ↔ K x :=
  not_congr (drop.remove_step x)

omit [Finite D] in
theorem walk_apply (x : D) :
    w x = @ite D (drop.remove (a x)) (Classical.propDecidable _) (q (a x)) (a x) :=
  @bivalentTurn_apply D q drop.remove (Classical.decPred _) drop.closed drop.twice (a x)

variable (nd : (ends pairs).Nodup)

omit [Finite D] in
private theorem turn_step (x : D) : b (w x) = a x := by
  exact turn_twice p pairs drop (a x)

omit [Finite D] in
include nd in
private theorem turn_reverse (x : D) : b (w x) = (walk p pairs drop).symm (b x) := by
  apply (walk p pairs drop).injective
  rw [Equiv.apply_symm_apply,turn_step]
  change b (a (a x)) = b x
  rw [show a (a x) = x from congrArg (fun f : Perm D => f x) (switches_mul_self pairs nd)]

include nd in
private theorem reflect_interval (x : Subtype K) (i : ℕ) (inside : i ≤ len w K x) :
    b ((w^i) (endpoint p pairs drop x).val) = (w^(len w K x-i)) x.val := by
  induction i with
  | zero =>
    rw [pow_zero,Perm.one_apply,Nat.sub_zero,turn_stop p pairs drop _ (endpoint p pairs drop x).property]
    exact prune_spec w K x
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply,turn_reverse p pairs drop nd,ih (by omega)]
    rw [show len w K x-i = (len w K x-(i+1))+1 by omega,pow_succ',Perm.mul_apply]
    exact (walk p pairs drop).symm_apply_apply _

include nd

/-- The other end of a maximal band traverses the same interval
backwards and returns to the starting position. -/
theorem endpoint_reverse (x : Subtype K) :
    len w K (endpoint p pairs drop x) = len w K x ∧
      endpoint p pairs drop (endpoint p pairs drop x) = x := by
  let m := len w K x
  let y := endpoint p pairs drop x
  have spec := len_spec w K x
  have full := reflect_interval p pairs drop nd x m le_rfl
  have back : (w^m) y.val = x.val := by
    apply (turn p pairs drop).injective
    change b ((w^m) y.val) = b x.val
    rw [turn_stop p pairs drop _ x.property]
    change b ((w^m) y.val) = (w^(m-m)) x.val at full
    simpa only [Nat.sub_self,pow_zero,Perm.one_apply] using full
  have first : First w K y.val m := by
    refine ⟨spec.1,back.symm ▸ x.property,?_⟩
    intro i pos prior stop
    have ref := reflect_interval p pairs drop nd x i (by omega)
    rw [turn_stop p pairs drop _ stop] at ref
    exact spec.2.2 _ (by change 0 < m-i; omega) (by change m-i < m; omega) (ref ▸ stop)
  have length := first_length_unique _ (len_spec w K y) first
  refine ⟨length,Subtype.ext ?_⟩
  change (prune w K y).val = x.val
  rw [prune_spec,length]
  exact back

/-- An interval cannot have the same endpoint on both sides. Reflection
would fix an interior bivalent position or an original paired position. -/
theorem endpoint_ne (cover : ∀ x : D, x ∈ ends pairs) (x : Subtype K) :
    endpoint p pairs drop x ≠ x := by
  intro loop
  let m := len w K x
  have spec := len_spec w K x
  have positive : 0 < m := spec.1
  let k := m / 2
  by_cases parity : m % 2 = 0
  · have eq := reflect_interval p pairs drop nd x k (by dsimp [k]; omega)
    rw [loop,show len w K x-k = k by change m-k=k; dsimp [k]; omega] at eq
    have stop := (turn_fixed_iff p pairs drop _).mp eq
    exact spec.2.2 k (by dsimp [k]; omega) (by dsimp [k]; omega) stop
  · have eq := reflect_interval p pairs drop nd x (k+1) (by dsimp [k]; omega)
    rw [loop,pow_succ',Perm.mul_apply,turn_step p pairs,
      show len w K x-(k+1) = k by change m-(k+1)=k; dsimp [k]; omega] at eq
    exact mate_ne_of_cover pairs nd _ (cover _) eq

omit [Finite D] in
private theorem step_inside (x : D) (discard : ¬ K (w x)) : w x = p x := by
  classical
  have removed : drop.remove (a x) := by
    apply not_not.mp
    intro stop
    apply discard
    change K (b (a x))
    rw [turn_stop p pairs drop _ stop]
    exact stop
  have inv : a (a x) = x :=
    congrArg (fun f : Perm D => f x) (switches_mul_self pairs nd)
  change b (a x) = p x
  unfold turn
  rw [bivalentTurn_apply,ite_eq_left removed]
  change p (a (a x)) = p x
  rw [inv]

omit [Finite D] in
private theorem step_to_stop (x : D) (stop : K (w x)) : p x = q (w x) := by
  classical
  have good : K (a x) := by
    by_contra absent
    have bad : ¬ K (q (a x)) := fun hit => (stop_face_iff p pairs drop (a x)).mp hit absent
    change K (b (a x)) at stop
    unfold turn at stop
    rw [bivalentTurn_apply,ite_eq_left absent] at stop
    exact bad stop
  have inv : a (a x) = x :=
    congrArg (fun f : Perm D => f x) (switches_mul_self pairs nd)
  change p x = q (b (a x))
  rw [turn_stop p pairs drop _ good]
  change p x = p (a (a x))
  rw [inv]

/-- Before its opposite endpoint a maximal band follows consecutive
turns of its starting boundary. -/
theorem walk_prefix (x : Subtype K) (i : ℕ) (prior : i < len w K x) :
    (w^i) x.val = (p^i) x.val := by
  have spec := len_spec w K x
  induction i with
  | zero => rfl
  | succ i ih =>
    have discard : ¬ K (w ((w^i) x.val)) := by
      simpa only [pow_succ',Perm.mul_apply] using spec.2.2 (i+1) (by omega) prior
    rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply,step_inside p pairs drop nd _ discard,
      ih (by omega)]

/-- The two interior corners at reflected distances in a band are
exactly the two darts of the same suppressed face cycle. -/
theorem interior_face (x : Subtype K) (i : ℕ) (pos : 0 < i) (inside : i < len w K x) :
    let y := (p ^ (len w K x-i)) (endpoint p pairs drop x).val
    let z := (p ^ i) x.val
    q y = z ∧ q z = y ∧ y ≠ z ∧ drop.remove y := by
  classical
  let n := len w K x
  let u := endpoint p pairs drop x
  have backwards := (endpoint_reverse p pairs drop nd x).1
  have short : n-i < len w K u := by change n-i < len w K (endpoint p pairs drop x); rw [backwards]; omega
  have unused : ¬ K ((w^(n-i)) u.val) :=
    (len_spec w K u).2.2 _ (by omega) short
  have gone : drop.remove ((w^(n-i)) u.val) := not_not.mp unused
  have across := reflect_interval p pairs drop nd x (n-i) (by omega)
  change b ((w^(n-i)) u.val) = (w^(n-(n-i))) x.val at across
  rw [show n-(n-i) = i by omega] at across
  have qb : b ((w^(n-i)) u.val) = q ((w^(n-i)) u.val) := by
    unfold turn
    rw [bivalentTurn_apply,ite_eq_left gone]
  rw [qb] at across
  have back := drop.twice _ gone
  have ne := drop.ne _ gone
  rw [across] at back ne
  have uPower := walk_prefix p pairs drop nd u (n-i) short
  have xPower := walk_prefix p pairs drop nd x i inside
  rw [xPower,uPower] at across back ne
  rw [uPower] at gone
  exact ⟨across,back,ne.symm,gone⟩

/-- Advancing through the full length of one side reaches the corner
on the far side of the paired endpoint. -/
theorem endpoint_at_boundary (x : Subtype K) :
    (p ^ len w K x) x.val = q (endpoint p pairs drop x).val := by
  let m := len w K x
  have spec := len_spec w K x
  have priorStep (i : ℕ) (prior : i < m) :
      (w^i) x.val = (p^i) x.val := walk_prefix p pairs drop nd x i prior
  have positive : 0 < m := spec.1
  have last : m-1+1 = m := by omega
  have stop : K (w ((w^(m-1)) x.val)) := by
    rw [← Perm.mul_apply,← pow_succ',last]
    exact spec.2.1
  have step := step_to_stop p pairs drop nd _ stop
  rw [priorStep (m-1) (by omega)] at step
  calc
    (p^m) x.val = p ((p^(m-1)) x.val) := by rw [← Perm.mul_apply,← pow_succ',last]
    _ = q (w ((p^(m-1)) x.val)) := step
    _ = q ((w^m) x.val) := by
      rw [← priorStep (m-1) (by omega)]
      apply congrArg q
      rw [← Perm.mul_apply,← pow_succ',last]
    _ = q (endpoint p pairs drop x).val := (congrArg q (prune_spec w K x)).symm

/-- The compressed rotation follows a maximal band and then advances
around the retained face. Both rotations use the original stop positions. -/
theorem endpoint_rotation :
    prune p K = prune q K * endpoint p pairs drop := by
  ext x
  let m := len w K x
  have spec := len_spec w K x
  have priorStep (i : ℕ) (prior : i < m) :
      (w^i) x.val = (p^i) x.val := walk_prefix p pairs drop nd x i prior
  have positive : 0 < m := spec.1
  have endPoint : (p^m) x.val = q ((w^m) x.val) :=
    (endpoint_at_boundary p pairs drop nd x).trans (congrArg q (prune_spec w K x))
  have first : First p K x.val m := by
    refine ⟨positive,endPoint.symm ▸ (stop_face_iff p pairs drop _).mpr spec.2.1,?_⟩
    intro j pos prior hit
    exact spec.2.2 j pos prior ((priorStep j prior).symm ▸ hit)
  have atFace (y : Subtype K) : (prune q K y).val = q y.val := by
    have next : First q K y.val 1 := ⟨by decide, by
      simpa only [pow_one] using (stop_face_iff p pairs drop y.val).mpr y.property,
      fun j pos lt => by omega⟩
    rw [prune_spec,first_length_unique _ (len_spec _ _ y) next,pow_one]
  rw [prune_spec,first_length_unique _ (len_spec _ _ x) first,Perm.mul_apply,atFace]
  exact endPoint.trans (congrArg q (prune_spec w K x)).symm

end BandEnds

end SelectedBands

end AK3.SSeven.QfLongCancellation
