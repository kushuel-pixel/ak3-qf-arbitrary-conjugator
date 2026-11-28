import AK3QfLongCancellationOrbitSwitch
import AK3QfLongCancellationSplice

namespace AK3.SSeven.QfLongCancellation
open Equiv

/- The generic band-defect calculation from BandComponent, BandEuler,
BandGraph, ComponentDelete and DeleteEuler, on the literal rotations and
pair lists of the present proof. -/

section
variable {D : Type} (S : Setoid D) (a b : D)

def Extra (x y : D) : Prop := S.r x y ∨ Collapse a b x y

abbrev joinedComponents := Quot (Extra S a b)

abbrev oldComponent (d : D) : Quotient S := Quotient.mk _ d

def extraEquiv : joinedComponents S a b ≃
    Quot (Collapse (oldComponent S a) (oldComponent S b)) where
  toFun := Quot.lift (fun d => Quot.mk _ (oldComponent S d)) (by
    intro x y h
    rcases h with h|⟨rfl,rfl⟩
    · exact congrArg (Quot.mk _) (Quotient.sound h)
    · exact Quot.sound ⟨rfl,rfl⟩)
  invFun := Quot.lift (Quotient.lift (Quot.mk _) (fun _ _ h => Quot.sound (Or.inl h))) (by
    rintro _ _ ⟨rfl,rfl⟩
    exact Quot.sound (Or.inr ⟨rfl,rfl⟩))
  left_inv x := Quot.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun y => Quotient.inductionOn y (fun _ => rfl))

theorem component_merge [Finite D] (h : ¬ S.r a b) :
    Nat.card (joinedComponents S a b) + 1 = Nat.card (Quotient S) := by
  rw [Nat.card_congr (extraEquiv S a b)]
  exact card_point_collapse (fun e => h (Quotient.exact e))

theorem component_same (h : S.r a b) :
    Nat.card (joinedComponents S a b) = Nat.card (Quotient S) := by
  let e : joinedComponents S a b ≃ Quotient S :=
    { toFun := Quot.lift (oldComponent S) (by
        intro x y j
        rcases j with j|⟨rfl,rfl⟩
        · exact Quotient.sound j
        · exact Quotient.sound h)
      invFun := Quotient.lift (Quot.mk _) (fun _ _ j => Quot.sound (Or.inl j))
      left_inv := fun x => Quot.inductionOn x (fun _ => rfl)
      right_inv := fun x => Quotient.inductionOn x (fun _ => rfl) }
  exact Nat.card_congr e

end

open scoped Classical

def deficit (V E F C : Nat) : Int :=
  2*(C:Int) - V + E - F

/-- On a fixed vertex set, one new band never decreases the Euler
deficit. It adds two only when it joins different face cycles already
inside the same connected component. The component setoid here is an
input; the actual seam schedule must still supply this interface. -/
theorem band_deficit {D : Type} [Finite D] [DecidableEq D]
    (p : Perm D) (S : Setoid D) (a b : D) (ab : a≠b)
    (h : p.SameCycle a b → S.r a b) (V E : Nat) :
    deficit V (E+1) (Nat.card (Orbits (twist p a b))) (Nat.card (joinedComponents S a b)) =
      deficit V E (Nat.card (Orbits p)) (Nat.card (Quotient S)) +
        (if S.r a b ∧ ¬p.SameCycle a b then 2 else 0) := by
  classical
  by_cases face : p.SameCycle a b
  · have ec := component_same S a b (h face)
    have ef := card_split ab face
    rw [ec,ef]
    simp [face,deficit]
    omega
  · have ef := card_merge ab face
    by_cases comp : S.r a b
    · rw [component_same S a b comp]
      simp [comp,face,deficit]
      omega
    · have ec := component_merge S a b comp
      simp [comp,deficit]
      omega

variable {D : Type}


def link (rot : Perm D) (tr : List (D×D)) (a b : D) : Prop :=
  b=rot a ∨ (a,b) ∈ tr

def comp (rot : Perm D) (tr : List (D×D)) : Setoid D :=
  Relation.EqvGen.setoid (link rot tr)

abbrev Components (p : Perm D) (pairs : List (D × D)) := Quotient (comp p pairs)

abbrev cls (rot : Perm D) (tr : List (D×D)) (a : D) : Quotient (comp rot tr) :=
  Quotient.mk _ a

theorem comp_link (rot : Perm D) (tr : List (D×D)) {a b : D}
    (h : link rot tr a b) : (comp rot tr).r a b :=
  Relation.EqvGen.rel _ _ h

theorem cls_rot (rot : Perm D) (tr : List (D×D)) (a : D) :
    cls rot tr a=cls rot tr (rot a) :=
  Quotient.sound (comp_link rot tr (.inl rfl))

theorem cls_band (rot : Perm D) (tr : List (D×D)) {a b : D} (h : (a,b)∈tr) :
    cls rot tr a=cls rot tr b :=
  Quotient.sound (comp_link rot tr (.inr h))

theorem cls_product [DecidableEq D] (rot : Perm D) (tr k : List (D×D))
    (sub : ∀ e ∈ k, e ∈ tr) (a : D) :
    cls rot tr (switches k a) = cls rot tr a := by
  induction k with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have xy := cls_band rot tr (sub _ (List.mem_cons_self))
    have fixed := swap_respects_value xy (switches es a)
    change cls rot tr (swap x y (switches es a))=_
    exact fixed.trans (ih (fun p m => sub p (List.mem_cons_of_mem _ m)))

def faces [DecidableEq D] (rot : Perm D) (tr : List (D×D)) : Perm D :=
  rot * switches tr

theorem face_within [DecidableEq D] [Finite D] (rot : Perm D) (tr : List (D×D)) {a b : D} :
    (faces rot tr).SameCycle a b → (comp rot tr).r a b := by
  intro h
  apply Quotient.exact
  apply same_from_step _ h
  intro d
  change cls rot tr d=cls rot tr (rot (switches tr d))
  exact (cls_product rot tr tr (fun _ h => h) d).symm.trans (cls_rot rot tr _)

theorem faces_snoc [DecidableEq D] (rot : Perm D) (tr : List (D×D)) (a b : D) :
    faces rot (tr++[(a,b)]) = twist (faces rot tr) a b := by
  simp [faces,twist,switches,List.prod_append,mul_assoc]

theorem closure_respects {r : D → D → Prop} {X : Type} {f : D → X}
    (h : ∀ {a b}, r a b → f a=f b) {a b : D} (t : Relation.EqvGen r a b) : f a=f b := by
  induction t with
  | rel a b h' => exact h h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

def comp_snoc (rot : Perm D) (tr : List (D×D)) (a b : D) :
    Quotient (comp rot (tr++[(a,b)])) ≃ joinedComponents (comp rot tr) a b where
  toFun := Quotient.lift (fun x => Quot.mk _ x) (by
    intro x y h
    apply closure_respects _ h
    intro x y j
    rcases j with j|j
    · exact Quot.sound (Or.inl (comp_link rot tr (Or.inl j)))
    · rcases List.mem_append.mp j with j|j
      · exact Quot.sound (Or.inl (comp_link rot tr (Or.inr j)))
      · have e := List.mem_singleton.mp j
        exact Quot.sound (Or.inr ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩))
  invFun := Quot.lift (cls rot (tr++[(a,b)])) (by
    intro x y j
    rcases j with j|⟨rfl,rfl⟩
    · apply closure_respects _ j
      intro x y h
      rcases h with h|h
      · exact Quotient.sound (comp_link rot _ (Or.inl h))
      · exact cls_band rot _ (List.mem_append_left _ h)
    · exact cls_band rot _ (List.mem_append_right _ (List.mem_singleton_self _)))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quot.inductionOn x (fun _ => rfl)

theorem empty_same [DecidableEq D] [Finite D] (rot : Perm D) (x y : D) :
    (comp rot []).r x y ↔ rot.SameCycle x y := by
  constructor
  · intro h
    have t : Relation.EqvGen (link rot []) x y := h
    clear h
    induction t with
    | rel a b e =>
      rcases e with rfl|e
      · exact ⟨1,by simp⟩
      · simp at e
    | refl => exact Perm.SameCycle.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  · intro h
    apply face_within rot []
    simpa [faces,switches] using h

def comp_empty [DecidableEq D] [Finite D] (rot : Perm D) :
    Quotient (comp rot []) ≃ Orbits rot where
  toFun := Quotient.lift (Quotient.mk _) (fun a b e => Quotient.sound ((empty_same rot a b).mp e))
  invFun := Quotient.lift (Quotient.mk _) (fun a b e => Quotient.sound ((empty_same rot a b).mpr e))
  left_inv x := Quotient.inductionOn x (fun _ => rfl)
  right_inv x := Quotient.inductionOn x (fun _ => rfl)

variable [DecidableEq D] [Finite D]


noncomputable def eulerDefect (rot : Perm D) (tr : List (D×D)) : Int :=
  deficit (Nat.card (Orbits rot)) tr.length
    (Nat.card (Orbits (faces rot tr))) (Nat.card (Quotient (comp rot tr)))

theorem gap_empty (rot : Perm D) : eulerDefect rot []=0 := by
  have f : faces rot []=rot := by simp [faces,switches]
  simp [eulerDefect,f,Nat.card_congr (comp_empty rot),deficit]
  omega

open scoped Classical in
theorem gap_snoc (rot : Perm D) (tr : List (D×D)) (a b : D) (ab : a≠b) :
    eulerDefect rot (tr++[(a,b)]) =
      eulerDefect rot tr + (if (comp rot tr).r a b ∧ ¬ (faces rot tr).SameCycle a b then 2 else 0) := by
  have e := band_deficit (faces rot tr) (comp rot tr) a b ab
    (face_within rot tr) (Nat.card (Orbits rot)) tr.length
  simpa only [eulerDefect,List.length_append,List.length_singleton,faces_snoc,
    Nat.card_congr (comp_snoc rot tr a b)] using e

theorem gap_nonnegative (rot : Perm D) (tr : List (D×D))
    (proper : ∀ e ∈ tr, e.1≠e.2) : 0≤eulerDefect rot tr := by
  classical
  induction tr using List.reverseRecOn with
  | nil => rw [gap_empty]
  | append_singleton tr e ih =>
    have prior := ih (fun p h => proper p (List.mem_append_left _ h))
    have ne := proper e (by simp)
    obtain ⟨a,b⟩ := e
    rw [gap_snoc rot tr a b ne]
    split <;> omega

/-- With fixed vertex slots (including any now-isolated vertex), deleting
one last band cannot spoil a vanishing Euler deficit. -/
theorem delete_last_zero (rot : Perm D) (tr : List (D×D)) (a b : D)
    (proper : ∀ e ∈ tr++[(a,b)], e.1≠e.2)
    (h : eulerDefect rot (tr++[(a,b)])=0) : eulerDefect rot tr=0 := by
  classical
  have ne := proper (a,b) (by simp)
  have ge := gap_nonnegative rot tr (fun p m => proper p (List.mem_append_left _ m))
  rw [gap_snoc rot tr a b ne] at h
  split at h <;> omega

omit [DecidableEq D] [Finite D] in
theorem proper_of_used {tr : List (D×D)} (nd : (ends tr).Nodup) :
    ∀ e∈tr, e.1 ≠ e.2 := by
  intro e he eq
  induction tr with
  | nil => simp at he
  | cons a tr ih =>
    have n := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl|he
    · exact n.1 (List.mem_cons.mpr (Or.inl eq))
    · exact ih (List.nodup_cons.mp n.2).2 he

omit [DecidableEq D] [Finite D] in
theorem used_perm {tr es : List (D×D)} (p : tr.Perm es) : (ends tr).Perm (ends es) :=
  p.flatMap_right _

omit [Finite D] in
theorem band_perm_order {tr es : List (D×D)} (p : tr.Perm es)
    (nd : (ends tr).Nodup) : switches tr=switches es := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have h : (ends _).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    change Equiv.swap a.1 a.2 * switches _ = Equiv.swap a.1 a.2 * switches _
    rw [ih h]
  | swap a b tr =>
    have h : [b.1,b.2,a.1,a.2].Nodup := by
      have k : ([b.1,b.2,a.1,a.2]++ends tr).Nodup := nd
      exact (List.nodup_append.mp k).1
    have e := (Equiv.Perm.disjoint_swap_swap h).commute.eq
    simp only [switches,List.map_cons,List.prod_cons,←mul_assoc,e]
  | trans p q ih jh => exact (ih nd).trans (jh ((used_perm p).nodup_iff.mp nd))

omit [DecidableEq D] [Finite D] in
theorem comp_perm (rot : Perm D) {tr es : List (D×D)} (p : tr.Perm es) :
    comp rot tr = comp rot es := by
  unfold comp
  congr 1
  funext a b
  apply propext
  constructor
  · exact fun xy => xy.imp id p.mem_iff.mp
  · exact fun xy => xy.imp id p.mem_iff.mpr

omit [Finite D] in
theorem gap_perm (rot : Perm D) {tr es : List (D×D)} (p : tr.Perm es)
    (nd : (ends tr).Nodup) : eulerDefect rot tr=eulerDefect rot es := by
  unfold eulerDefect
  change deficit _ tr.length (Nat.card (Orbits (rot * switches tr))) _ =
    deficit _ es.length (Nat.card (Orbits (rot * switches es))) _
  rw [p.length_eq,band_perm_order p nd,comp_perm rot p]

theorem delete_middle_zero (rot : Perm D) (pre post : List (D×D)) (a b : D)
    (nd : (ends (pre++(a,b)::post)).Nodup)
    (h : eulerDefect rot (pre++(a,b)::post)=0) : eulerDefect rot (pre++post)=0 := by
  have p : (pre++(a,b)::post).Perm ((pre++post)++[(a,b)]) := by
    exact List.perm_middle.trans (by
      simpa only [List.cons_append,List.nil_append] using
        (List.perm_append_comm (l₁:=[(a,b)]) (l₂:=pre++post)))
  exact delete_last_zero rot (pre++post) a b
    (proper_of_used ((used_perm p).nodup_iff.mp nd)) ((gap_perm rot p nd).symm.trans h)


end AK3.SSeven.QfLongCancellation
