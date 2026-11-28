import AK3QfLongCancellationTrace
import Mathlib.Data.List.Nodup

namespace AK3.SSeven.QfLongCancellation

set_option autoImplicit false

variable {D A : Type}

def Opposite (label : D → A × Bool) (a b : D) : Prop :=
  label b = ((label a).1, !(label a).2)

theorem Opposite.symm {label : D → A × Bool} {a b : D} (h : Opposite label a b) :
    Opposite label b a := by
  unfold Opposite at *
  rw [h]
  simp

/-- Remove the pair containing the specified occurrence, preserving the order
and orientation of every other pair. -/
inductive Peel (a b : D) : List (D × D) → List (D × D) → Prop where
  | left (rest : List (D × D)) : Peel a b ((a,b) :: rest) rest
  | right (rest : List (D × D)) : Peel a b ((b,a) :: rest) rest
  | skip {old new : List (D × D)} (e : D × D) (peel : Peel a b old new) :
      Peel a b (e :: old) (e :: new)

theorem Peel.exists_of_mem {a : D} {pairs : List (D × D)} (member : a ∈ ends pairs) :
    ∃ b rest, Peel a b pairs rest := by
  induction pairs with
  | nil => simp [ends] at member
  | cons pair rest ih =>
    rcases pair with ⟨l,r⟩
    rcases (show a = l ∨ a = r ∨ a ∈ ends rest by simpa [ends] using member) with rfl | rfl | later
    · exact ⟨r,rest,.left _⟩
    · exact ⟨l,rest,.right _⟩
    · obtain ⟨b,smaller,peel⟩ := ih later
      exact ⟨b,(l,r)::smaller,.skip _ peel⟩

theorem Peel.endpoints {a b : D} {old new : List (D × D)} (h : Peel a b old new) :
    (a :: b :: ends new).Perm (ends old) := by
  induction h with
  | left => exact .refl _
  | right => exact .swap _ _ _
  | @skip old new e _ ih =>
    change (a :: b :: ([e.1,e.2] ++ ends _)).Perm ([e.1,e.2] ++ ends _)
    have move := List.perm_append_comm (l₁ := [a,b]) (l₂ := [e.1,e.2])
    have reorder := move.append_right (ends new)
    simp only [List.append_assoc] at reorder
    exact reorder.trans (ih.append_left [e.1,e.2])

theorem Peel.labels {label : D → A × Bool} {a b : D} {old new : List (D × D)}
    (h : Peel a b old new) (pairs : ∀ e ∈ old, Opposite label e.1 e.2) :
    Opposite label a b ∧ ∀ e ∈ new, Opposite label e.1 e.2 := by
  induction h with
  | left =>
    exact ⟨pairs _ (List.mem_cons_self), fun e he => pairs e (List.mem_cons_of_mem _ he)⟩
  | right =>
    exact ⟨(pairs _ (List.mem_cons_self)).symm, fun e he => pairs e (List.mem_cons_of_mem _ he)⟩
  | skip e _ ih =>
    obtain ⟨first,tail⟩ := ih (fun p hp => pairs p (List.mem_cons_of_mem _ hp))
    exact ⟨first, fun p hp => (List.mem_cons.mp hp).elim
      (fun eq => eq.symm ▸ pairs e List.mem_cons_self) (tail p)⟩

/-- Sew two sites: if they were already paired, discard that pair. Otherwise
pair their former partners. -/
inductive Splice (a b : D) : List (D × D) → List (D × D) → Prop where
  | close {old new : List (D × D)} (pair : Peel a b old new) : Splice a b old new
  | join {x y : D} {old middle rest : List (D × D)}
      (first : Peel a x old middle) (second : Peel b y middle rest) :
      Splice a b old ((x,y) :: rest)

theorem Splice.exists_of_mem {a b : D} {pairs : List (D × D)}
    (ha : a ∈ ends pairs) (hb : b ∈ ends pairs) (ne : a ≠ b) :
    ∃ next, Splice a b pairs next := by
  classical
  obtain ⟨x,rest,first⟩ := Peel.exists_of_mem ha
  rcases (show b = x ∨ b ∈ ends rest from by
    have h := first.endpoints.mem_iff.mpr hb
    simpa [List.mem_cons, ne.symm] using h) with rfl | hrest
  · exact ⟨rest,.close first⟩
  · obtain ⟨y,tail,second⟩ := Peel.exists_of_mem hrest
    exact ⟨(x,y)::tail,.join first second⟩

theorem Splice.endpoints {a b : D} {old new : List (D × D)} (h : Splice a b old new) :
    (a :: b :: ends new).Perm (ends old) := by
  cases h with
  | close first => exact first.endpoints
  | join first second =>
    exact ((List.Perm.swap _ _ _).cons a).trans
      (((second.endpoints.cons _).cons a).trans first.endpoints)

theorem Splice.labels {label : D → A × Bool} {a b : D} {old new : List (D × D)}
    (h : Splice a b old new) (seam : Opposite label a b)
    (pairs : ∀ e ∈ old, Opposite label e.1 e.2) : ∀ e ∈ new, Opposite label e.1 e.2 := by
  cases h with
  | close first => exact (first.labels pairs).2
  | @join x y _ _ rest first second =>
    obtain ⟨hx,tail⟩ := first.labels pairs
    obtain ⟨hy,restLabels⟩ := second.labels tail
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | later
    · change Opposite label x y
      unfold Opposite at *
      rw [hy, hx, seam]
    · exact restLabels pair later

inductive SpliceRun : List (D × D) → List (D × D) → List (D × D) → Prop where
  | done (pairs : List (D × D)) : SpliceRun pairs [] pairs
  | step {a b : D} {old new seams final : List (D × D)}
      (splice : Splice a b old new) (later : SpliceRun new seams final) :
      SpliceRun old ((a,b) :: seams) final

theorem splice_matching (label : D → A × Bool) (pairs seams : List (D × D))
    (distinct : (ends seams).Nodup) (present : ∀ x ∈ ends seams, x ∈ ends pairs)
    (pairLabels : ∀ p ∈ pairs, Opposite label p.1 p.2)
    (seamLabels : ∀ p ∈ seams, Opposite label p.1 p.2) :
    ∃ final, SpliceRun pairs seams final ∧ (ends seams ++ ends final).Perm (ends pairs) ∧
      ∀ p ∈ final, Opposite label p.1 p.2 := by
  induction seams generalizing pairs with
  | nil => exact ⟨pairs,.done _,.refl _,pairLabels⟩
  | cons h rest ih =>
    obtain ⟨a,b⟩ := h
    obtain ⟨aAway,bAway,restDistinct⟩ : (a ∉ b :: ends rest) ∧
        (b ∉ ends rest) ∧ (ends rest).Nodup := by
      simpa only [ends, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] using distinct
    have ne : a ≠ b := fun eq => aAway (eq ▸ List.mem_cons_self)
    obtain ⟨new,step⟩ := Splice.exists_of_mem (present a (by simp [ends]))
      (present b (by simp [ends])) ne
    have covered (x : D) (hx : x ∈ ends rest) : x ∈ ends new := by
      have before := present x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have left := step.endpoints.mem_iff.mpr before
      rcases List.mem_cons.mp left with rfl | later
      · exact (aAway (List.mem_cons_of_mem _ hx)).elim
      rcases List.mem_cons.mp later with rfl | yes
      · exact (bAway hx).elim
      · exact yes
    obtain ⟨final,run,cover,labels⟩ := ih new restDistinct covered
      (step.labels (seamLabels _ List.mem_cons_self) pairLabels)
      (fun p hp => seamLabels p (List.mem_cons_of_mem _ hp))
    exact ⟨final,.step step run,((cover.cons b).cons a).trans step.endpoints,labels⟩

section Rotation
open Equiv
variable [DecidableEq D]

theorem switches_fixed {pairs : List (D × D)} {x : D}
    (outside : x ∉ ends pairs) : switches pairs x = x := by
  induction pairs with
  | nil => rfl
  | cons e rest ih =>
    have no : x ≠ e.1 ∧ x ≠ e.2 ∧ x ∉ ends rest := by
      simpa only [ends, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, not_or]
        using outside
    change (swap e.1 e.2 * switches rest) x = x
    rw [Perm.mul_apply, ih no.2.2, swap_apply_of_ne_of_ne no.1 no.2.1]

theorem switches_mul_self (pairs : List (D × D)) (distinct : (ends pairs).Nodup) :
    switches pairs * switches pairs = 1 := by
  induction pairs with
  | nil => rfl
  | cons e rest ih =>
    have nd : (e.1 :: e.2 :: ends rest).Nodup := distinct
    obtain ⟨offA,offB,tailNd⟩ := by simpa only [List.nodup_cons] using nd
    let q := switches rest
    have commute : q * swap e.1 e.2 = swap e.1 e.2 * q := by
      rw [mul_swap_eq_swap_mul, switches_fixed (fun h => offA (List.mem_cons_of_mem _ h)),
        switches_fixed offB]
    change (swap e.1 e.2 * q) * (swap e.1 e.2 * q) = 1
    calc
      _ = swap e.1 e.2 * (q * swap e.1 e.2) * q := by simp only [mul_assoc]
      _ = (swap e.1 e.2 * swap e.1 e.2) * (q * q) := by rw [commute]; simp only [mul_assoc]
      _ = 1 := by rw [show q*q = 1 from ih tailNd]; simp

theorem Peel.switches {a b : D} {old new : List (D × D)}
    (h : Peel a b old new) (distinct : (ends old).Nodup) :
    QfLongCancellation.switches old = swap a b * QfLongCancellation.switches new := by
  induction h with
  | left => rfl
  | right =>
    change swap b a * QfLongCancellation.switches _ = _
    rw [Equiv.swap_comm b a]
  | @skip old new e peel ih =>
    have parts : (e.1 :: e.2 :: ends old).Nodup := distinct
    obtain ⟨first,second,nd⟩ := by simpa only [List.nodup_cons] using parts
    have ha : a ∈ ends old := peel.endpoints.mem_iff.mp List.mem_cons_self
    have hb : b ∈ ends old := peel.endpoints.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have awayA : a ≠ e.1 ∧ a ≠ e.2 := by
      exact ⟨fun eq => first (List.mem_cons_of_mem _ (eq ▸ ha)), fun eq => second (eq ▸ ha)⟩
    have awayB : b ≠ e.1 ∧ b ≠ e.2 := by
      exact ⟨fun eq => first (List.mem_cons_of_mem _ (eq ▸ hb)), fun eq => second (eq ▸ hb)⟩
    have commute : swap e.1 e.2 * swap a b = swap a b * swap e.1 e.2 := by
      rw [mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne awayA.1 awayA.2,
        swap_apply_of_ne_of_ne awayB.1 awayB.2]
    change swap e.1 e.2 * QfLongCancellation.switches old =
      swap a b * (swap e.1 e.2 * QfLongCancellation.switches new)
    rw [ih nd, ← mul_assoc, commute, mul_assoc]

-- This is the four-position transposition identity used in AK3SeamEulerSplice.
private theorem swap_four (a b c d : D)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    swap a b * swap c d * swap a d * swap b c = swap a c * swap b d := by
  ext x
  by_cases ha : x = a
  · subst x
    simp [Perm.mul_apply, swap_apply_def, ab, ac, ad, ac.symm, bc.symm]
  by_cases hb : x = b
  · subst x
    simp [Perm.mul_apply, swap_apply_def, cd, ac.symm, ad.symm, bd.symm, cd.symm]
  by_cases hc : x = c
  · subst x
    simp [Perm.mul_apply, swap_apply_def, bc, bd, cd, ab.symm, bc.symm]
  by_cases hd : x = d
  · subst x
    simp [Perm.mul_apply, swap_apply_def, ac, ad, bc, ab.symm, bd.symm, cd.symm]
  simp [Perm.mul_apply, swap_apply_def, ha, hb, hc, hd]

theorem join_face_switches {a b c d : D} {before middle rest : List (D × D)}
    (first : Peel a c before middle) (second : Peel b d middle rest)
    (distinct : (ends before).Nodup) (p : Perm D) :
    (p * swap a b) * switches (((c,d) :: rest) ++ [(a,d),(b,c)]) = p * switches before := by
  have nd := first.endpoints.nodup_iff.mpr distinct
  have ndMid := nd.of_cons.of_cons
  have all := ((second.endpoints.cons c).cons a).nodup_iff.mpr nd
  obtain ⟨firstFour,_,away⟩ := List.nodup_append.mp
    (show ([a,c,b,d] ++ ends rest).Nodup from all)
  have distinctFour : (a ≠ c ∧ a ≠ b ∧ a ≠ d) ∧ (c ≠ b ∧ c ≠ d) ∧ b ≠ d := by
    simpa only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true] using firstFour
  obtain ⟨⟨ac,ab,ad⟩,⟨cb,cd⟩,bd⟩ := distinctFour
  have fixed (x : D) (hx : x ∈ [a,c,b,d]) : switches rest x = x :=
    switches_fixed (fun h => away x hx x h rfl)
  have commuteAD : switches rest * swap a d = swap a d * switches rest := by
    rw [mul_swap_eq_swap_mul, fixed a (by simp), fixed d (by simp)]
  have commuteBC : switches rest * swap b c = swap b c * switches rest := by
    rw [mul_swap_eq_swap_mul, fixed b (by simp), fixed c (by simp)]
  have move : switches rest * (swap a d * swap b c) =
      (swap a d * swap b c) * switches rest := by
    rw [← mul_assoc, commuteAD, mul_assoc, commuteBC, ← mul_assoc]
  have appended : switches ((c,d) :: rest ++ [(a,d),(b,c)]) =
      swap c d * (switches rest * (swap a d * swap b c)) := by
    simp [switches, List.prod_append]
  rw [appended, move, first.switches distinct, second.switches ndMid]
  calc
    _ = p * ((swap a b * swap c d * swap a d * swap b c) * switches rest) := by simp only [mul_assoc]
    _ = _ := by rw [swap_four a b c d ab ac ad cb.symm bd cd]; simp only [mul_assoc]

/-- A splice of an already paired seam leaves the face permutation unchanged.
A splice with distinct partners has the same face permutation after two
explicit additional switches, so the change can be analyzed as two deletions. -/
theorem Splice.face_switches {a b : D} {old new : List (D × D)}
    (h : Splice a b old new) (distinct : (ends old).Nodup) (p : Perm D) :
    ∃ extra : List (D × D), extra.length ≤ 2 ∧
      (p * swap a b) * switches (new ++ extra) = p * switches old := by
  cases h with
  | close pair =>
    refine ⟨[],by simp,?_⟩
    rw [List.append_nil, pair.switches distinct, mul_assoc]
  | @join c d before middle rest first second =>
    exact ⟨[(a,d),(b,c)], by simp, join_face_switches first second distinct p⟩

/-- A fact preserved by one same-cycle splice propagates to the literal
final rotation and pairing, with no choice of a new splice order. -/
theorem SpliceRun.invariant {old seams final : List (D × D)}
    (run : SpliceRun old seams final) (p : Perm D) (split : Splits p seams)
    (property : Perm D → List (D × D) → Prop)
    (preserve : ∀ (q : Perm D) (a b : D) (ps qs : List (D × D)), a ≠ b →
      q.SameCycle a b → Splice a b ps qs → property q ps → property (q * swap a b) qs)
    (initial : property p old) :
    property (p * switches seams) final := by
  induction run generalizing p with
  | done => simpa [switches] using initial
  | @step a b old new seams final splice later ih =>
    cases split with
    | step ne same rest =>
      have step := ih (p * swap a b) rest (preserve p a b old new ne same splice initial)
      simpa only [switches, List.map_cons, List.prod_cons, mul_assoc] using step

end Rotation

end AK3.SSeven.QfLongCancellation
