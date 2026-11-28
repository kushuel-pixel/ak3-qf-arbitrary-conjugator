import AK3QfLongCurvatureRowSites

namespace AK3.SSeven.QfLongCurvatureSewing

open Equiv QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word)

set_option autoImplicit false

section Rotation
variable {D : Type} [DecidableEq D] [Finite D]

/-- Adding a single temporary slot after a core contributes one extra step
at its last site. First return to the retained positions restores the
literal permutation of the core. -/
theorem core_first_return (p : Perm D) (keep : D → Prop) (core : List D) (seam : D)
    (keeps : ∀ x ∈ core, keep x) (drops : ¬ keep seam)
    (acts : ∀ x ∈ (core ++ [seam]), p x = (core ++ [seam]).formPerm x)
    (x : Subtype keep) (mem : x.val ∈ core) :
    (prune p keep x).val = core.formPerm x.val := by
  let last := core.getLast (List.ne_nil_of_mem mem)
  have lastMem : last ∈ core := List.getLast_mem _
  have coreSplit : core.dropLast ++ [last] = core := List.dropLast_append_getLast _
  have form : (core ++ [seam]).formPerm = core.formPerm * Equiv.swap last seam := by
    calc
      _ = (core.dropLast ++ [last, seam]).formPerm :=
        congrArg List.formPerm (by rw [← coreSplit]; simp)
      _ = _ := by rw [List.formPerm_append_pair, coreSplit]
  have seamNot : seam ∉ core := fun h => drops (keeps seam h)
  have seamFixed : core.formPerm seam = seam := List.formPerm_apply_of_notMem seamNot
  have hSeam : p seam = core.formPerm last := by
    rw [acts seam (List.mem_append_right _ (by simp)), form, Equiv.Perm.mul_apply,
      Equiv.swap_apply_right]
  have pLast : p last = seam := by
    rw [acts last (List.mem_append_left _ lastMem), form, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, seamFixed]
  have coreStays : keep (core.formPerm x.val) :=
    keeps _ (List.formPerm_apply_mem_of_mem mem)
  by_cases atLast : x.val = last
  · have stepOne : p x.val = seam := atLast ▸ pLast
    have stepTwo : (p ^ 2) x.val = core.formPerm x.val := by
      rw [pow_succ, pow_one, Equiv.Perm.mul_apply, stepOne, hSeam, atLast]
    have first : First p keep x.val 2 := by
      refine ⟨by decide, ?_, ?_⟩
      · rwa [stepTwo]
      · intro j hj lt
        have eq : j = 1 := by omega
        rwa [eq, pow_one, stepOne]
    rw [prune_spec, first_length_unique keep (len_spec p keep x) first, stepTwo]
  · have notSeam : x.val ≠ seam := by
      intro eq
      apply seamNot
      rw [← eq]
      exact mem
    have stepOne : p x.val = core.formPerm x.val := by
      rw [acts x.val (List.mem_append_left _ mem), form, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne atLast notSeam]
    have first : First p keep x.val 1 := by
      refine ⟨by decide, ?_, ?_⟩
      · rwa [pow_one, stepOne]
      · intro j hj lt
        omega
    rw [prune_spec, first_length_unique keep (len_spec p keep x) first, pow_one, stepOne]

end Rotation

private theorem formPerm_agree_segment {D : Type} [DecidableEq D]
    (pre l post : List D) (nd : (pre ++ l ++ post).Nodup) (x : D) (mem : x ∈ l)
    (notLast : x ≠ l.getLast (List.ne_nil_of_mem mem)) :
    (pre ++ l ++ post).formPerm x = l.formPerm x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  have next : i + 1 < l.length := by
    by_contra! h
    have index : l.length - 1 = i := by omega
    apply notLast
    simp only [List.getLast_eq_getElem, index]
  have point (j : ℕ) (hj : j < l.length) :
      (pre ++ l ++ post)[pre.length + j]'(by simp only [List.length_append]; omega) = l[j] := by
    rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    congr 1
    omega
  have length : pre.length + i + 1 < (pre ++ l ++ post).length := by
    simp only [List.length_append]
    omega
  have distinct : l.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  calc
    (pre ++ l ++ post).formPerm l[i] = (pre ++ l ++ post)[pre.length + (i+1)]'(by omega) := by
      rw [← point i hi]
      simpa only [Nat.add_assoc] using List.formPerm_apply_lt_getElem _ nd _ length
    _ = l[i+1] := point (i+1) next
    _ = l.formPerm l[i] := (List.formPerm_apply_lt_getElem _ distinct i next).symm

theorem coreSites_iff (rows : Rows) (x : Position rows) :
    x ∈ coreSites rows ↔ (atPosition rows x).part = .core := by
  simp [coreSites,indices,isStem]

namespace RowSites

variable {rows : Rows} {r : Word × Word} {id : ℕ}

theorem first_return (s : RowSites rows r id) (d : Sewing rows) (nonempty : r.1 ≠ [])
    (x : {x : Position rows // x ∈ coreSites rows}) (mem : x.val ∈ s.core) :
    (prune (QfLongCancellation.rotation d.innerCycles) (· ∈ coreSites rows) x).val =
      s.core.formPerm x.val := by
  let k := r.1.length - 1
  have klt : k < r.1.length := by
    have := List.length_pos_iff.mpr nonempty
    dsimp only [k]
    omega
  let a := s.returns[k]'(s.return_length.symm ▸ klt)
  let b := s.outward[k]'(s.outward_length.symm ▸ klt)
  have pair : (a,b) ∈ s.pairs := by
    have bound : k < s.pairs.length := by simpa [pairs,s.return_length,s.outward_length] using klt
    have hit := List.getElem_mem (l := s.pairs) bound
    simpa only [pairs, List.getElem_zip, a,b] using hit
  obtain ⟨i,ac,bc⟩ := s.pair_coordinates (a,b) pair
  have ar : (atPosition rows a).part = .returnStem := congrArg (fun p : PositionCoordinate => p.2.1) ac
  have br : (atPosition rows b).part = .outwardStem := congrArg (fun p : PositionCoordinate => p.2.1) bc
  have matched : switches d.seams b = a := (d.canonical_mates a b
    ((congrArg Prod.fst ac).trans (congrArg Prod.fst bc).symm)
    ((congrArg (fun p : PositionCoordinate => p.2.2) ac).trans
      (congrArg (fun p : PositionCoordinate => p.2.2) bc).symm) ar br).2
  have returns : s.returns = s.returns.dropLast ++ [a] := by
    rw (occs := .pos [1]) [← List.dropLast_append_getLast (l := s.returns)
      (List.length_pos_iff.mp (by rw [s.return_length]; exact List.length_pos_iff.mpr nonempty))]
    congr 2
    rw [List.getLast_eq_getElem]
    simp [a,k,s.return_length]
  have outward : s.outward.reverse = b :: s.outward.dropLast.reverse := by
    have split : s.outward = s.outward.dropLast ++ [b] := by
      rw (occs := .pos [1]) [← List.dropLast_append_getLast (l := s.outward)
        (List.length_pos_iff.mp (by rw [s.outward_length]; exact List.length_pos_iff.mpr nonempty))]
      congr 2
      rw [List.getLast_eq_getElem]
      simp [b,k,s.outward_length]
    conv_lhs => rw [split]
    simp
  obtain ⟨first,tail,core⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
  let perimeter := (indices rows).reverse
  have nodup : perimeter.Nodup := List.nodup_reverse.mpr (List.nodup_finRange _)
  let middle := s.core ++ [b]
  let pre := s.prePorts ++ s.returns
  let post := s.outward.dropLast.reverse ++ s.postPorts
  have split : perimeter = pre ++ middle ++ post := by
    rw [show perimeter = _ from s.perimeter, outward]
    simp [pre,middle,post,List.append_assoc]
  have hop : perimeter.formPerm a = first := by
    let left := s.prePorts ++ s.returns.dropLast
    let right := tail ++ s.outward.reverse ++ s.postPorts
    have split' : perimeter = left ++ [a,first] ++ right := by
      rw [show perimeter = _ from s.perimeter, returns, core]
      simp [left,right,List.append_assoc]
    have nd : (left ++ [a,first] ++ right).Nodup := split' ▸ nodup
    have step := formPerm_agree_segment left [a,first] right nd a (by simp) (by
      intro eq
      have all := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
      exact (List.nodup_cons.mp all).1 (List.mem_cons.mpr (Or.inl eq)))
    rw [← split'] at step
    rw [step,List.formPerm_apply_head _ _ _
      (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1]
  have mLast : middle.getLast (by simp [middle]) = b := by simp [middle]
  apply core_first_return _ _ s.core b
  · exact fun y hy => (coreSites_iff rows y).mpr (s.core_part y hy).2
  · rw [coreSites_iff,br]
    decide
  · intro y hy
    have act : QfLongCancellation.rotation d.innerCycles y = perimeter.formPerm (switches d.seams y) := by
      rw [d.interior,Perm.mul_apply]
    rw [act]
    rcases List.mem_append.mp hy with inCore | seam
    · have notSeam : y ∉ ends d.seams := fun h =>
        ((d.seam_iff_stem y).mp h) (s.core_part y inCore).2
      have diff : y ≠ b := by
        intro same
        have part := (s.core_part y inCore).2
        rw [same,br] at part
        cases part
      rw [switches_fixed notSeam, split]
      apply formPerm_agree_segment pre middle post (split ▸ nodup) y (List.mem_append_left _ inCore)
      exact fun h => diff (h.trans mLast)
    · have eq := List.mem_singleton.mp seam
      subst y
      rw [matched,hop]
      change first = middle.formPerm b
      have form : middle = first :: (tail ++ [b]) := by simp [middle,core]
      have last : (first :: (tail ++ [b])).getLast (by simp) = b := by simp
      rw [form]
      have actLast := List.formPerm_apply_getLast first (tail ++ [b])
      rw [last] at actLast
      exact actLast.symm
  · exact mem

end RowSites

abbrev LiteralCoreSite (rows : Rows) :=
  {x : Position rows // x ∈ coreSites rows}

noncomputable def Sewing.coreRotation {rows : Rows} (d : Sewing rows) : Perm (LiteralCoreSite rows) :=
  prune (QfLongCancellation.rotation d.innerCycles) (· ∈ coreSites rows)

/-- Every nonempty literal core is one vertex orbit, with exactly the
letters and occurrences of that row. -/
theorem Sewing.row_orbit {rows : Rows} (d : Sewing rows) (r : Word × Word) (id : ℕ)
    (member : (r,id) ∈ rows.zipIdx) (stem : r.1 ≠ []) (positive : r.2 ≠ []) :
    ∃ o : Orbits d.coreRotation,
      (∀ x : LiteralCoreSite rows, orbitRep d.coreRotation x = o ↔ (atPosition rows x.val).row = id) ∧
      (∀ x : LiteralCoreSite rows, orbitRep d.coreRotation x = o → forward rows x.val ∈ r.2) ∧
      (∀ letter ∈ r.2, ∃ x : LiteralCoreSite rows, orbitRep d.coreRotation x = o ∧ forward rows x.val = letter) := by
  obtain ⟨s⟩ := row_sites rows r id member
  have nonempty : s.core ≠ [] := by
    intro empty
    have words := s.core_letters
    rw [empty] at words
    exact positive (List.reverse_eq_nil_iff.mp words.symm)
  let a : LiteralCoreSite rows := ⟨s.core.head nonempty,
    (coreSites_iff _ _).mpr (s.core_part _ (List.head_mem nonempty)).2⟩
  have aMem : a.val ∈ s.core := List.head_mem nonempty
  have power (k : ℕ) (x : LiteralCoreSite rows) (hx : x.val ∈ s.core) :
      ((d.coreRotation^k) x).val = (s.core.formPerm^k) x.val ∧ ((d.coreRotation^k) x).val ∈ s.core := by
    induction k with
    | zero => exact ⟨rfl,hx⟩
    | succ k ih =>
      rw [pow_succ',pow_succ',Perm.mul_apply,Perm.mul_apply]
      have step := s.first_return d stem ((d.coreRotation^k) x) ih.2
      exact ⟨step.trans (congrArg (s.core.formPerm : Perm (Position rows)) ih.1),
        step.symm ▸ List.formPerm_apply_mem_of_mem ih.2⟩
  have same (x : LiteralCoreSite rows) : d.coreRotation.SameCycle a x ↔ x.val ∈ s.core := by
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := h.exists_pow_eq'
      exact (power k a aMem).2
    · intro hx
      have together : s.core.formPerm.SameCycle a.val x.val := by
        have eq : QfLongCancellation.rotation [s.core] = s.core.formPerm := by simp [QfLongCancellation.rotation]
        rw [← eq]
        exact sameCycle_rotation_of_mem (by simpa using s.core_nodup) (List.mem_cons_self) aMem hx
      obtain ⟨k,_,hk⟩ := together.exists_pow_eq'
      exact ⟨k, by rw [zpow_natCast]; exact Subtype.ext ((power k a aMem).1.trans hk)⟩
  let o := orbitRep d.coreRotation a
  have actual (x : LiteralCoreSite rows) : orbitRep d.coreRotation x = o ↔ x.val ∈ s.core := by
    exact ⟨fun h => (same x).mp ((Quotient.exact h).symm),
      fun h => Quotient.sound ((same x).mpr h).symm⟩
  refine ⟨o,?_,?_,?_⟩
  · intro x
    rw [actual, s.core_complete member, (coreSites_iff _ _).mp x.property]
    simp
  · intro x h
    have letter := List.mem_map_of_mem (f := forward rows) ((actual x).mp h)
    rw [s.core_letters, List.mem_reverse] at letter
    exact letter
  · intro letter h
    have hit : letter ∈ s.core.map (forward rows) := by
      rw [s.core_letters, List.mem_reverse]
      exact h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    let site : LiteralCoreSite rows := ⟨x,(coreSites_iff _ _).mpr (s.core_part x hx).2⟩
    exact ⟨site,(actual site).mpr hx,eq⟩

def cyclicNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The literal core positions of a row, read in the reverse boundary order.
The displayed successor agrees with the sewn rotation on occurrences. -/
structure LiteralBoundaryOrder {rows : Rows} (d : Sewing rows) (w : Word) (id : ℕ) where
  slot : Fin w.reverse.length ≃ {x : LiteralCoreSite rows // (atPosition rows x.val).row = id}
  reads : ∀ j, forward rows (slot j).val.val = w.reverse[j]
  moves : ∀ j, d.coreRotation (slot j).val = (slot (cyclicNext j)).val
  originalIndex : ∀ j, (atPosition rows (slot j).val.val).slot = w.length - 1 - j.val

theorem Sewing.literal_order {rows : Rows} (d : Sewing rows) (r : Word × Word) (id : ℕ)
    (member : (r,id) ∈ rows.zipIdx) (stem : r.1 ≠ []) : Nonempty (LiteralBoundaryOrder d r.2 id) := by
  obtain ⟨s⟩ := row_sites rows r id member
  have word := s.core_letters
  have len : s.core.length = r.2.reverse.length := by
    simpa only [List.length_map] using congrArg List.length word
  have toRow (j : Fin r.2.reverse.length) : j.val < s.core.length := len.symm ▸ j.isLt
  let raw (j : Fin r.2.reverse.length) := s.core[j.val]'(toRow j)
  have inRow (j : Fin r.2.reverse.length) : raw j ∈ s.core := List.getElem_mem (toRow j)
  let use (j : Fin r.2.reverse.length) : {x : LiteralCoreSite rows // (atPosition rows x.val).row = id} :=
    ⟨⟨raw j,(coreSites_iff _ _).mpr (s.core_part _ (inRow j)).2⟩,(s.core_part _ (inRow j)).1⟩
  have injective : Function.Injective use := by
    intro a b eq
    have same : raw a = raw b := congrArg (fun x : {x : LiteralCoreSite rows // (atPosition rows x.val).row = id} =>
      x.val.val) eq
    exact Fin.ext ((s.core_nodup.getElem_inj_iff).mp same)
  have onto : Function.Surjective use := by
    intro x
    have has : x.val.val ∈ s.core :=
      (s.core_complete member _).mpr ⟨x.property,(coreSites_iff _ _).mp x.val.property⟩
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp has
    exact ⟨⟨j,len ▸ hj⟩,Subtype.ext (Subtype.ext eq)⟩
  refine ⟨⟨Equiv.ofBijective use ⟨injective,onto⟩,?_,?_,?_⟩⟩
  · intro j
    have point := congrArg (fun l : Word => l[j.val]?) word
    have left : j.val < (s.core.map (forward rows)).length := by
      rw [List.length_map]; exact toRow j
    simp only [List.getElem?_eq_getElem left,List.getElem?_eq_getElem j.isLt,List.getElem_map,
      Option.some.injEq] at point
    exact point
  · intro j
    apply Subtype.ext
    change (d.coreRotation (use j).val).val = raw (cyclicNext j)
    have step := List.formPerm_apply_getElem s.core s.core_nodup j.val (toRow j)
    have atNext : (j.val + 1) % s.core.length = (cyclicNext j).val := by simp [cyclicNext,len]
    have nextBound : (j.val + 1) % s.core.length < s.core.length := Nat.mod_lt _ (by have := toRow j; omega)
    have exactIndex := congrArg (fun k : Nat => s.core[k]?) atNext
    simp only [List.getElem?_eq_getElem nextBound,List.getElem?_eq_getElem (toRow (cyclicNext j)),
      Option.some.injEq] at exactIndex
    exact (s.first_return d stem (use j).val (inRow j)).trans (step.trans exactIndex)
  · intro j
    change (atPosition rows (raw j)).slot = _
    have reading := congrArg (fun l : List Mark => l[j.val]?) s.coreMarks
    have left : j.val < (s.core.map (atPosition rows)).length := by
      simpa only [List.length_map] using toRow j
    have right : j.val < (markRun id .core r.2).reverse.length := by
      simpa [markRun] using j.isLt
    simp only [List.getElem?_eq_getElem left, List.getElem?_eq_getElem right,
      Option.some.injEq,List.getElem_map,List.getElem_reverse] at reading
    rw [show atPosition rows (raw j) = _ from reading]
    simp only [markRun,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,List.length_map,
      List.length_zipIdx]

def literalTurn (l : Word) (i : Fin l.length) : Prop :=
  (l[cyclicNext i]).1 ≠ (l[i]).1

instance (l : Word) (i : Fin l.length) : Decidable (literalTurn l i) := by
  unfold literalTurn
  infer_instance

abbrev LiteralTurns (l : Word) := Subtype (literalTurn l)

/-- Consecutive copies in the reverse literal boundary. The copy number
distinguishes occurrences even when the row is a power. -/
def copies (b : Word) : ℕ → Word
  | 0 => []
  | n + 1 => b ++ copies b n

theorem copies_length (b : Word) (n : ℕ) : (copies b n).length = b.length * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem copies_read (b : Word) (n i : ℕ) (hi : i < (copies b n).length) :
    (copies b n)[i]? = b[i % b.length]? := by
  induction n generalizing i with
  | zero => simp [copies] at hi
  | succ n ih =>
    rw [copies] at hi ⊢
    by_cases first : i < b.length
    · rw [List.getElem?_append_left first,Nat.mod_eq_of_lt first]
    · have past : b.length ≤ i := by omega
      rw [List.getElem?_append_right past,ih _ (by simp only [List.length_append] at hi; omega)]
      exact congrArg (fun j : ℕ => b[j]?) (by
        conv_rhs => rw [← Nat.add_sub_of_le past]
        simp)

theorem copies_turn_iff (b : Word) (count : ℕ) (pos : 0 < b.length)
    (i : Fin (copies b count).length) :
    literalTurn (copies b count) i ↔ literalTurn b ⟨i.val % b.length,Nat.mod_lt _ pos⟩ := by
  have twoMod (j : ℕ) :
      j % (copies b count).length % b.length = j % b.length := by
    rw [copies_length]
    exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  let j : Fin b.length := ⟨i.val % b.length,Nat.mod_lt _ pos⟩
  have before := copies_read b count i.val i.isLt
  have after := copies_read b count (cyclicNext i).val (cyclicNext i).isLt
  have atNext : (cyclicNext i).val % b.length = (cyclicNext j).val := by
    change (i.val+1) % (copies b count).length % b.length = (i.val % b.length + 1) % b.length
    rw [twoMod, Nat.mod_add_mod]
  change (copies b count)[i.val]? = b[j.val]? at before
  rw [atNext] at after
  simp only [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem (cyclicNext i).isLt,
    List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem (cyclicNext j).isLt,Option.some.injEq] at before after
  change literalTurn (copies b count) i ↔ literalTurn b j
  simp only [literalTurn,Fin.getElem_fin,before,after]

def advance {N : ℕ} (j : Fin N) (h : ℕ) : Fin N :=
  ⟨(j.val+h) % N,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

theorem advance_succ {N : ℕ} (j : Fin N) (h : ℕ) :
    advance j (h+1) = cyclicNext (advance j h) := by
  apply Fin.ext
  change (j.val+(h+1)) % N = ((j.val+h) % N+1) % N
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem advance_zero {N : ℕ} (j : Fin N) : advance j 0 = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

#print axioms Sewing.row_orbit
#print axioms Sewing.literal_order

end AK3.SSeven.QfLongCurvatureSewing
