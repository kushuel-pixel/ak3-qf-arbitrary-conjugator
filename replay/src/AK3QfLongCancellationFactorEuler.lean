import AK3QfLongCancellationDouble
import AK3QfLongCancellationFactorSites

namespace AK3.SSeven.QfLongCancellation

open Equiv FirstReturn
set_option autoImplicit false

variable {D : Type} [DecidableEq D]

/-- Successive first-return pairs can be inserted in the actual order
because earlier pairs do not meet the interior of any later path. -/
theorem splits_first_returns (p : Perm D) (keep : D → Prop) (pairs : List (D × D))
    (nd : (ends pairs).Nodup) (retained : ∀ x ∈ ends pairs, keep x)
    (paths : ∀ e ∈ pairs, ∃ n, First p keep e.1 n ∧ (p ^ n) e.1 = e.2) :
    Splits p pairs := by
  have run : ∀ rest pre : List (D × D), pairs = pre ++ rest →
      Splits (p * switches pre) rest := by
    intro rest
    induction rest with
    | nil => exact fun pre _ => .done _
    | cons e rest ih =>
      obtain ⟨a,b⟩ := e
      intro pre split
      have member : (a,b) ∈ pairs := by rw [split]; simp
      obtain ⟨n, prior, endAt⟩ := paths (a,b) member
      have nd' : (ends pre ++ ends ((a,b) :: rest)).Nodup := by
        simpa only [split, ends, List.flatMap_append] using nd
      have apart : a ∉ ends pre := fun h =>
        (List.nodup_append.mp nd').2.2 a h a (by simp [ends]) rfl
      have agree (j : Nat) (within : j ≤ n) : ((p * switches pre)^j) a = (p^j) a := by
        induction j with
        | zero => rfl
        | succ j ih =>
          have away : (p^j) a ∉ ends pre := by
            by_cases head : j = 0
            · subst j; simpa using apart
            · intro h
              have full : (p^j) a ∈ ends pairs := by
                rw [split]
                simpa only [ends,List.flatMap_append] using List.mem_append_left (ends ((a,b)::rest)) h
              exact prior.2.2 j (by omega) (by omega) (retained _ full)
          simp only [pow_succ', Perm.mul_apply, ih (by omega), switches_fixed away]
      have joined : (p * switches pre).SameCycle a b := by
        refine ⟨n,?_⟩
        rw [zpow_natCast, agree n le_rfl, endAt]
      have further : pairs = (pre ++ [(a,b)]) ++ rest := by
        simpa only [List.append_assoc,List.singleton_append] using split
      have next := ih _ further
      have turn : p * switches (pre ++ [(a,b)]) = (p * switches pre) * swap a b := by
        simp [switches,List.prod_append,mul_assoc]
      rw [turn] at next
      exact .step (proper_of_used nd _ member) joined next
  simpa only [switches,List.map_nil,List.prod_nil,mul_one] using run pairs [] rfl

variable [Finite D]

theorem Splits.append_zero {p : Perm D} {pairs : List (D × D)} (h : Splits p pairs)
    (r : Perm D) (base : List (D × D)) (eq : faces r base = p)
    (zero : eulerDefect r base = 0) : eulerDefect r (base ++ pairs) = 0 := by
  induction h generalizing base with
  | done => simpa using zero
  | @step p a b tail ne same _ ih =>
    have nextFace : faces r (base ++ [(a,b)]) = p * swap a b := by rw [faces_snoc, eq]; rfl
    have nextZero : eulerDefect r (base ++ [(a,b)]) = 0 := by
      classical
      rw [gap_snoc r base a b ne, eq, zero]
      simp [same]
    simpa only [List.append_assoc,List.singleton_append] using ih _ nextFace nextZero

theorem zero_of_append (p : Perm D) (base extra : List (D × D))
    (proper : ∀ e ∈ base ++ extra, e.1 ≠ e.2)
    (zero : eulerDefect p (base ++ extra) = 0) : eulerDefect p base = 0 := by
  induction extra using List.reverseRecOn with
  | nil => simpa using zero
  | append_singleton pre e ih =>
    obtain ⟨a,b⟩ := e
    rw [← List.append_assoc] at proper zero
    exact ih (fun e h => proper e (List.mem_append_left _ h)) (delete_last_zero p _ _ _ proper zero)

namespace FactorSites

noncomputable abbrev walk (p : Perm D) (letters : List (D × D)) : Perm D :=
  switches letters * p

omit [Finite D] in
theorem changes_iff (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (colorMate : ∀ x, color (switches letters x) = color x) (x : D) :
    Changes (walk p letters) color x ↔ color (p x) ≠ color x := by
  simp only [Changes, walk, Perm.mul_apply, colorMate]

omit [Finite D] in
private theorem double_before (p : Perm D) (letters : List (D × D)) (nd : (ends letters).Nodup) :
    (onFlag false (switches letters)).permCongr (doubleRotation (walk p letters)) =
      faces (doubleRotation p) (onPairs (flagSlot false) letters) := by
  let m := switches letters
  let e := onFlag false m
  have twice (x : D) : m (m x) = x :=
    congrArg (fun g : Perm D => g x) (switches_mul_self letters nd)
  apply Equiv.ext
  intro y
  obtain ⟨⟨x,b⟩,rfl⟩ := e.surjective y
  change (e.permCongr (doubleRotation (walk p letters))) (e (x,b)) = _
  rw [permCongr_apply, symm_apply_apply, faces, double_switches, Perm.mul_apply]
  change e (doubleRotation (walk p letters) (x,b)) = doubleRotation p (e (e (x,b)))
  cases b
  · rw [double_false, show e (x,true) = (x,true) from onFlag_off _ _ _ _ (by decide)]
    rw [show e (x,false) = (m x,false) from onFlag_on _ _ _,
      show e (m x,false) = (m (m x),false) from onFlag_on _ _ _, twice, double_false]
  · rw [double_true, show e ((walk p letters) x,false) = (m ((walk p letters) x),false) from onFlag_on _ _ _]
    have off : e (x,true) = (x,true) := onFlag_off _ _ _ _ (by decide)
    exact (congrArg (fun z => (z,false)) (twice (p x))).trans
      (congrArg (doubleRotation p) off).symm

/-- On the doubled positions the letter bands and the factor cuts
coexist with zero Euler defect. -/
theorem overlay_euler (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (nd : (ends letters).Nodup) (euler : eulerDefect p letters = 0) :
    eulerDefect (doubleRotation p)
      (onPairs (flagSlot false) letters ++
        onPairs (flagSlot true) (onPairs Subtype.val (pairs (walk p letters) color))) = 0 := by
  classical
  let w := walk p letters
  let sites := pairs w color
  let raw := onPairs Subtype.val sites
  let l := onPairs (flagSlot false) letters
  let g := onPairs (flagSlot true) raw
  have nr : (ends raw).Nodup := by
    rw [show ends raw = (ends sites).map Subtype.val from ends_onPairs _ _]
    exact (pairs_nodup w color).map Subtype.val_injective
  have keep (x : D) (hx : x ∈ ends raw) : Changes w color x := by
    rw [show ends raw = (ends sites).map Subtype.val from ends_onPairs _ _] at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact a.property
  have trace := splits_first_returns w (Changes w color) raw nr keep (fun _ h => pairs_first w color h)
  let e := onFlag false (switches letters)
  have moved := (trace.double_true).under e
  have unchanged : onPairs e g = g := by
    unfold g onPairs
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    exact Prod.ext (onFlag_off _ _ _ _ (by decide)) (onFlag_off _ _ _ _ (by decide))
  have front : Splits (faces (doubleRotation p) l) g := by
    change Splits (e.permCongr (doubleRotation w)) (onPairs e g) at moved
    rwa [unchanged, double_before p letters nd] at moved
  have firstZero : eulerDefect (doubleRotation p) l = 0 :=
    (double_euler false p letters nd).trans euler
  exact front.append_zero (doubleRotation p) l rfl firstZero

omit [Finite D] [DecidableEq D] in
theorem overlay_nodup {l g : List (D × D)} (nd : (ends l).Nodup) (nr : (ends g).Nodup) :
    (ends (onPairs (flagSlot false) l ++ onPairs (flagSlot true) g)).Nodup := by
  simp only [ends, List.flatMap_append]
  change (ends (onPairs (flagSlot false) l) ++ ends (onPairs (flagSlot true) g)).Nodup
  rw [ends_onPairs, ends_onPairs]
  refine List.nodup_append.mpr ⟨nd.map (flagSlot_injective false),nr.map (flagSlot_injective true),?_⟩
  intro a ha b hb eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact Bool.false_ne_true (congrArg Prod.snd eq)

/-- The factor-change bands are planar on precisely the occurrence sites
where the actual vertex rotation changes factor. -/
theorem factor_euler (p : Perm D) (letters : List (D × D)) (color : D → Fin 2)
    (nd : (ends letters).Nodup) (euler : eulerDefect p letters = 0) :
    eulerDefect (prune p (Changes (walk p letters) color)) (pairs (walk p letters) color) = 0 := by
  classical
  let w := walk p letters
  let sites := pairs w color
  let raw := onPairs Subtype.val sites
  let l := onPairs (flagSlot false) letters
  let g := onPairs (flagSlot true) raw
  have nr : (ends raw).Nodup := by
    rw [show ends raw = (ends sites).map Subtype.val from ends_onPairs _ _]
    exact (pairs_nodup w color).map Subtype.val_injective
  have keep (x : D) (hx : x ∈ ends raw) : Changes w color x := by
    rw [show ends raw = (ends sites).map Subtype.val from ends_onPairs _ _] at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact a.property
  have combined : eulerDefect (doubleRotation p) (l ++ g) = 0 :=
    overlay_euler p letters color nd euler
  have ndTogether : (ends (l ++ g)).Nodup := overlay_nodup nd nr
  have perm : (l ++ g).Perm (g ++ l) := List.perm_append_comm
  have reversed := (gap_perm (doubleRotation p) perm ndTogether).symm.trans combined
  have gZero := zero_of_append (doubleRotation p) g l (proper_of_used ((used_perm perm).nodup_iff.mp ndTogether))
    reversed
  have rawZero := (double_euler true p raw nr).symm.trans gZero
  have short := (prune_pairs p (Changes w color) raw keep nr).trans rawZero
  have eq : restrictPairs (Changes w color) raw keep = sites := by
    have inj : Function.Injective (fun e : Site w color × Site w color => (e.1.val,e.2.val)) := by
      intro a b h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    exact List.map_injective_iff.mpr inj (restrictPairs_val (Changes w color) raw keep)
  rwa [eq] at short

#print axioms factor_euler

end FactorSites
end AK3.SSeven.QfLongCancellation
