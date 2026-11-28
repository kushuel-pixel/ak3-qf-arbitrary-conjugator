import AK3QfLongCancellationBasedProducts
import Batteries.Tactic.OpenPrivate

namespace AK3.SSeven.QfLongCurvatureReconstruction

open Equiv QfLongCancellation
open private rotation_fixed rotation_on from AK3QfLongCancellationOrbits
open private clear_off from AK3QfLongCancellationBasedProducts
set_option autoImplicit false

variable {G : Type} [Group G]

private theorem readout_product {l : List G} (unit : l.prod = 1) : ContractionReadout l := by
  have expand (words : List G) (a : G) (tail : List G) :
      ContractionReadout ((a * words.prod) :: tail) → ContractionReadout (a :: words ++ tail) := by
    induction words generalizing a tail with
    | nil => simp
    | cons b words ih =>
      intro h
      have step := ContractionReadout.join h
      have order : (a :: (b*words.prod) :: tail).Perm ((b*words.prod) :: a :: tail) := .swap _ _ _
      have next := ih b (a :: tail) (step.perm order)
      have front : (b :: words ++ a :: tail).Perm (a :: b :: words ++ tail) :=
        List.perm_middle
      exact next.perm front
  cases l with
  | nil => exact .empty
  | cons a words =>
    change a * words.prod = 1 at unit
    simpa using expand words a [] (by rw [unit]; exact .neutral .empty)

/-- A product of conjugates of value one can be folded back into a
readout. This also permits the removal of unused neutral perimeters. -/
theorem ContractionReadout.of_based {l : List G} (h : BasedProduct l 1) : ContractionReadout l := by
  obtain ⟨words,order,value⟩ := h
  have undo (l : List (G × G)) (tail : List G) :
      ContractionReadout ((l.map (fun x => readoutConj x.1 x.2)) ++ tail) →
        ContractionReadout ((l.map Prod.snd) ++ tail) := by
    induction l generalizing tail with
    | nil => simp
    | cons x rest ih =>
      intro h
      have fixed : readoutConj x.1⁻¹ (readoutConj x.1 x.2) = x.2 := by simp [readoutConj,mul_assoc]
      have first := ContractionReadout.rotate x.1⁻¹ h
      rw [fixed] at first
      have order : (x.2 :: rest.map (fun y => readoutConj y.1 y.2) ++ tail).Perm
          (rest.map (fun y => readoutConj y.1 y.2) ++ x.2 :: tail) := List.perm_middle.symm
      exact (ih (x.2 :: tail) (first.perm order)).perm List.perm_middle
  exact (by simpa using undo words [] (by simpa using readout_product value) :
    ContractionReadout (words.map Prod.snd)).perm order

theorem ContractionReadout.drop_neutral {l : List G} (h : ContractionReadout (1::l)) :
    ContractionReadout l :=
  .of_based h.based.omit_neutral

theorem ContractionReadout.rotate_at {l : List G} (stem : G) {g : G}
    (h : ContractionReadout (readoutConj stem g :: l)) : ContractionReadout (g :: l) := by
  have next := h.rotate stem⁻¹
  simpa [readoutConj,mul_assoc] using next

/-- Inverting each perimeter preserves existence of a readout.
The conjugate factors are then multiplied in reverse order. -/
theorem ContractionReadout.inverse {l : List G} (h : ContractionReadout l) :
    ContractionReadout (l.map Inv.inv) := by
  obtain ⟨words,order,value⟩ := h.based
  have eval (ws : List (G × G)) :
      basedValue (ws.reverse.map (fun a => (a.1,a.2⁻¹))) = (basedValue ws)⁻¹ := by
    induction ws with
    | nil => simp [basedValue]
    | cons x xs ih =>
      unfold basedValue at ih ⊢
      simp only [List.reverse_cons,List.map_append,List.map_map,List.map_cons,List.map_nil,
        List.prod_append,List.prod_cons,List.prod_nil,Function.comp_def,mul_inv_rev,mul_one]
      simpa [readoutConj,mul_assoc,Function.comp_def] using congrArg (fun z => z * (readoutConj x.1 x.2)⁻¹) ih
  apply ContractionReadout.of_based
  refine ⟨words.reverse.map (fun a => (a.1,a.2⁻¹)),?_,by rw [eval,value,inv_one]⟩
  simpa only [List.map_map,Function.comp_def] using ((List.reverse_perm words).map Prod.snd).trans order |>.map Inv.inv

variable {D : Type}

private theorem perimeter_append (label : D → G) (u v : List D) :
    perimeterValue label (u++v) = perimeterValue label u * perimeterValue label v := by
  simp [perimeterValue]

theorem rotated_perimeter_value (label : D → G) {u v : List D} (h : u ~r v) :
    ∃ s : G, perimeterValue label v = readoutConj s (perimeterValue label u) := by
  obtain ⟨i,rfl⟩ := h
  by_cases empty : u = []
  · subst u
    exact ⟨1,by simp [readoutConj]⟩
  let k := i % u.length
  have bound : k ≤ u.length := Nat.le_of_lt (Nat.mod_lt _ (List.length_pos_iff.mpr empty))
  refine ⟨(perimeterValue label (u.take k))⁻¹,?_⟩
  have old := perimeter_append label (u.take k) (u.drop k)
  rw [List.take_append_drop] at old
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take bound, perimeter_append, old]
  simp [readoutConj]

private theorem rotated_head {u v : List D} (label : D → G) (h : u ~r v) (rest : List G)
    (read : ContractionReadout (perimeterValue label v :: rest)) :
    ContractionReadout (perimeterValue label u :: rest) := by
  obtain ⟨s,eq⟩ := rotated_perimeter_value label h
  rw [eq] at read
  exact read.rotate_at s

variable [DecidableEq D]

private theorem perm_rotation {cs ds : List (List D)} (h : cs.Perm ds)
    (distinct : cs.flatten.Nodup) : rotation cs = rotation ds := by
  have parts := h.flatMap_right id
  have flat : cs.flatten.Perm ds.flatten := by simpa only [List.flatMap_id] using parts
  have nd := flat.nodup_iff.mp distinct
  ext x
  by_cases inList : x ∈ cs.flatten
  · obtain ⟨cycle,member,inside⟩ := List.mem_flatten.mp inList
    rw [rotation_on distinct member inside,rotation_on nd (h.mem_iff.mp member) inside]
  · rw [rotation_fixed inList, rotation_fixed (fun k => inList (flat.mem_iff.mpr k))]

private theorem commute_swap_fixed (p : Perm D) (a b : D) (ha : p a = a) (hb : p b = b) :
    p * swap a b = swap a b * p := by
  ext x
  simp only [Perm.mul_apply]
  by_cases left : x = a
  · subst x
    rw [ha,swap_apply_left,hb]
  · by_cases right : x = b
    · subst x
      rw [hb,swap_apply_right,ha]
    · rw [swap_apply_of_ne_of_ne left right,swap_apply_of_ne_of_ne
        (fun h => left (p.injective (h.trans ha.symm)))
        (fun h => right (p.injective (h.trans hb.symm)))]

private theorem split_rotation (u v : List D) (a b : D) (rest : List (List D))
    (distinct : ((u ++ a :: v ++ [b]) :: rest).flatten.Nodup) :
    twist (rotation ((u ++ a :: v ++ [b])::rest)) a b =
      rotation ((v++[b]) :: (u++[a]) :: rest) := by
  obtain ⟨nd,_,separate⟩ := List.nodup_append.mp distinct
  have absent (x : D) (mem : x ∈ u ++ a :: v ++ [b]) : rotation rest x = x :=
    rotation_fixed (fun h => separate x mem x h rfl)
  change ((u ++ a :: v ++ [b]).formPerm * rotation rest) * swap a b =
    (v++[b]).formPerm * ((u++[a]).formPerm * rotation rest)
  rw [mul_assoc,commute_swap_fixed _ _ _ (absent a (by simp)) (absent b (by simp)),
    ← mul_assoc,split_perimeter u v [] a b (by simpa using nd),mul_assoc]

omit [DecidableEq D] in
private theorem split_slots (u v : List D) (a b : D) (rest : List (List D)) :
    ((u ++ a :: v ++ [b])::rest).flatten.Perm
      ((v++[b]) :: (u++[a]) :: rest).flatten := by
  simpa only [List.flatten_cons,List.append_assoc,List.cons_append,List.nil_append] using
    (List.perm_append_comm (l₁ := u++[a]) (l₂ := v++[b])).append_right rest.flatten

private def maskLabel (label : D → G) (keep : D → Bool) (x : D) : G :=
  if keep x then label x else 1

omit [DecidableEq D] in
private theorem masked_perimeter (label : D → G) (keep : D → Bool) (c : List D) (tag : Bool)
    (agrees : ∀ x ∈ c, keep x = tag) :
    perimeterValue (maskLabel label keep) c = if tag then perimeterValue label c else 1 := by
  induction c with
  | nil => simp [perimeterValue]
  | cons x cs ih =>
    have head := agrees x List.mem_cons_self
    have tail := ih (fun z hz => agrees z (List.mem_cons_of_mem _ hz))
    change maskLabel label keep x * perimeterValue (maskLabel label keep) cs =
      if tag then label x * perimeterValue label cs else 1
    cases tag <;> simp [maskLabel,head,tail]

omit [DecidableEq D] in
private theorem read_unmask (label : D → G) (keep : D → Bool) (tag : List D → Bool)
    (circuits : List (List D)) (rest : List G)
    (agrees : ∀ c ∈ circuits, ∀ x ∈ c, keep x = tag c)
    (read : ContractionReadout (circuits.map (perimeterValue (maskLabel label keep)) ++ rest)) :
    ContractionReadout ((circuits.filter tag).map (perimeterValue label) ++ rest) := by
  induction circuits generalizing rest with
  | nil => exact read
  | cons c cs ih =>
    have head := masked_perimeter label keep c (tag c) (agrees c List.mem_cons_self)
    have later : ∀ d ∈ cs, ∀ x ∈ d, keep x = tag d := fun d hd => agrees d (List.mem_cons_of_mem _ hd)
    have existing : ContractionReadout
        (perimeterValue (maskLabel label keep) c :: cs.map (perimeterValue (maskLabel label keep)) ++ rest) := read
    rw [head] at existing
    by_cases hc : tag c = true
    · rw [ite_eq_left hc] at existing
      have moved := existing.perm
        (List.perm_middle.symm : (perimeterValue label c :: cs.map _ ++ rest).Perm
          (cs.map _ ++ perimeterValue label c :: rest))
      have kept := ih (perimeterValue label c :: rest) later moved
      simpa only [List.filter_cons,hc,ite_true,List.map_cons,List.cons_append]
        using kept.perm (List.perm_middle : (_ ++ perimeterValue label c :: rest).Perm _)
    · have hc' : tag c = false := Bool.eq_false_iff.mpr hc
      rw [ite_eq_right hc] at existing
      simpa only [List.filter_cons,hc',Bool.false_eq_true,ite_false] using ih rest later existing.drop_neutral

private theorem filters_cover {X : Type} (keep : X → Bool) (l : List X) :
    ((l.filter (!keep ·)) ++ l.filter keep).Perm l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    cases value : keep x with
    | false => simpa only [List.filter_cons,value,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,List.cons_append] using ih.cons x
    | true =>
      simp only [List.filter_cons,value,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      exact List.perm_middle.trans (ih.cons x)

omit [DecidableEq D] in
private theorem rebase_after {a : D} {cycle : List D} (hit : a ∈ cycle) :
    ∃ u : List D, cycle ~r u++[a] := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hit
  refine ⟨after++before,?_⟩
  simpa only [List.append_assoc,List.singleton_append] using
    (List.isRotated_append (l := before++[a]) (l' := after))

omit [DecidableEq D] in
private theorem split_rebase {a b : D} {cycle : List D}
    (different : a ≠ b) (here : a ∈ cycle) (there : b ∈ cycle) :
    ∃ u v : List D, cycle ~r u ++ a :: v ++ [b] := by
  obtain ⟨around,rot⟩ := rebase_after here
  have later := rot.perm.mem_iff.mp there
  have inside : b ∈ around := (List.mem_append.mp later).resolve_right
    (fun h => different ((List.mem_singleton.mp h).symm))
  obtain ⟨v,u,found⟩ := List.append_of_mem inside
  have turn : (around++[a]) ~r u ++ a :: v ++ [b] := by
    rw [found]
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      (List.isRotated_append (l := v++[b]) (l' := u++[a]))
  exact ⟨u,v,rot.trans turn⟩

omit [DecidableEq D] in
private theorem outside_split (u v : List D) (a b : D)
    (nd : (u ++ a :: v ++ [b]).Nodup) : (a ∉ u ∧ b ∉ u) ∧ (a ∉ v ∧ b ∉ v) := by
  have right : u.Nodup ∧ (a::(v++[b])).Nodup ∧
      ∀ x ∈ u, ∀ y ∈ a::(v++[b]), x ≠ y := List.nodup_append.mp
      (by simpa only [List.append_assoc,List.cons_append] using nd)
  have middle : a ∉ v++[b] ∧ (v++[b]).Nodup := List.nodup_cons.mp right.2.1
  have last : v.Nodup ∧ [b].Nodup ∧ ∀ x ∈ v, ∀ y ∈ [b], x ≠ y := List.nodup_append.mp middle.2
  exact ⟨⟨fun h => right.2.2 a h a (by simp) rfl,fun h => right.2.2 b h b (by simp) rfl⟩,
    ⟨fun h => middle.1 (List.mem_append_left _ h),fun h => last.2.2 b h b (by simp) rfl⟩⟩

variable [Finite D]

private theorem split_readout (label : D → G) (es : List (D × D)) (a b : D) (u v : List D)
    (rest : List (List D)) (distinct : ((u ++ a :: v ++ [b])::rest).flatten.Nodup)
    (nd : (ends ((a,b)::es)).Nodup)
    (zero : eulerDefect (rotation ((u ++ a :: v ++ [b])::rest)) ((a,b)::es) = 0)
    (inverse : label b = (label a)⁻¹)
    (recur : ∀ keep : D → Bool, (∀ x y, (x,y) ∈ es → keep x = keep y) →
      ContractionReadout
        (((v++[b]) :: (u++[a]) :: rest).map (perimeterValue (maskLabel (clearSeam label a b) keep)))) :
    ContractionReadout (((u ++ a :: v ++ [b])::rest).map (perimeterValue label)) := by
  classical
  let cycles := (v++[b]) :: (u++[a]) :: rest
  let p := rotation ((u ++ a :: v ++ [b])::rest)
  let r := rotation cycles
  have planar := split_rotation u v a b rest distinct
  have same : p.SameCycle a b :=
    sameCycle_rotation_of_mem distinct List.mem_cons_self (by simp) (by simp)
  have separate : cls r es a ≠ cls r es b := by
    have eq : twist p a b = r := planar
    exact eq ▸ loop_contraction_separates p es a b nd zero same
  have newNd : cycles.flatten.Nodup := (split_slots u v a b rest).nodup_iff.mp distinct
  let keep (x : D) : Bool := decide (cls r es x = cls r es a)
  let tag (c : List D) : Bool := c.any keep
  have uniform (c : List D) (hc : c ∈ cycles) (x : D) (hx : x ∈ c) : keep x = tag c := by
    have agree (y : D) (hy : y ∈ c) : keep y = keep x := by
      have near := same_from_step (cls_rot r es) (sameCycle_rotation_of_mem newNd hc hy hx)
      simp only [keep,near]
    cases chosen : keep x with
    | true => exact (List.any_eq_true.mpr ⟨x,hx,chosen⟩).symm
    | false =>
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨y,hy,yesY⟩ := List.any_eq_true.mp yes
      rw [agree y hy,chosen] at yesY
      contradiction
  have preserve (x y : D) (edge : (x,y) ∈ es) : keep x = keep y := by
    simp only [keep,cls_band r es edge]
  have taga : tag (u++[a]) = true := by
    rw [← uniform _ (by simp [cycles]) a (by simp)]
    simp [keep]
  have tagb : tag (v++[b]) = false := by
    rw [← uniform _ List.mem_cons_self b (by simp)]
    simp [keep,separate.symm]
  let cleared := clearSeam label a b
  let left := rest.filter tag
  let right := rest.filter (!tag ·)
  have A := read_unmask cleared keep tag cycles [] uniform (by simpa only [List.append_nil] using recur keep preserve)
  have invert (vertices : List D) (within : vertices ∈ cycles) (x : D) (mem : x ∈ vertices) :
      (!keep x) = !tag vertices := congrArg Bool.not (uniform vertices within x mem)
  have B := read_unmask cleared (!keep ·) (!tag ·) cycles [] invert
    (by simpa only [List.append_nil] using recur (!keep ·) (fun x y edge => congrArg Bool.not (preserve x y edge)))
  have regionA : ContractionReadout (perimeterValue cleared (u++[a]) :: left.map (perimeterValue cleared)) := by
    simpa only [cycles,List.filter_cons,taga,tagb,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.append_nil] using A
  have regionB : ContractionReadout (perimeterValue cleared (v++[b]) :: right.map (perimeterValue cleared)) := by
    simpa only [cycles,List.filter_cons,taga,tagb,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.append_nil] using B
  have off (c : List D) (hc : c ∈ rest) : a ∉ c ∧ b ∉ c := by
    have disj := (List.nodup_append.mp distinct).2.2
    refine ⟨fun h => disj a (by simp) a (List.mem_flatten.mpr ⟨c,hc,h⟩) rfl,
      fun h => disj b (by simp) b (List.mem_flatten.mpr ⟨c,hc,h⟩) rfl⟩
  have eq (part : List (List D)) (small : ∀ c ∈ part, c ∈ rest) :
      part.map (perimeterValue cleared) = part.map (perimeterValue label) :=
    List.map_congr_left (fun c hc => clear_off label a b c (off c (small c hc)))
  rw [eq left (fun _ h => (List.mem_filter.mp h).1)] at regionA
  rw [eq right (fun _ h => (List.mem_filter.mp h).1)] at regionB
  have joined := ContractionReadout.of_split_perimeter label a b u v _ _
    (outside_split u v a b (List.nodup_append.mp distinct).1) inverse regionA regionB
  apply ContractionReadout.perm _ joined
  exact List.Perm.cons _ (by simpa only [List.map_append] using (filters_cover tag rest).map (perimeterValue label))

omit [Finite D] in
private theorem rebase_rotation {l l' : List D} (h : l ~r l') (distinct : l.Nodup)
    (cycles : List (List D)) : rotation (l::cycles) = rotation (l'::cycles) := by
  change l.formPerm * rotation cycles = l'.formPerm * rotation cycles
  rw [List.formPerm_eq_of_isRotated distinct h]

omit [Finite D] in
private theorem join_rotation (u v : List D) (a b : D) (rest : List (List D))
    (distinct : ((u ++ a :: v ++ [b]) :: rest).flatten.Nodup) :
    rotation ((u ++ a :: v ++ [b])::rest) =
      twist (rotation ((v++[b]) :: (u++[a]) :: rest)) a b := by
  have e := congrArg (fun p => twist p a b) (split_rotation u v a b rest distinct)
  rwa [twist_twice] at e

/-- Reading every circuit of a labelled planar matching gives a product
of conjugates of value one, with each circuit represented exactly once.
Unpaired slots can carry the identity, for example cut positions. -/
theorem planar_readout (cycles : List (List D)) (label : D → G) (es : List (D × D))
    (distinct : cycles.flatten.Nodup) (cover : ∀ x : D, x ∈ cycles.flatten)
    (nd : (ends es).Nodup) (zero : eulerDefect (rotation cycles) es = 0)
    (paired : ∀ x y, (x,y) ∈ es → label y = (label x)⁻¹)
    (unused : ∀ x, x ∉ ends es → label x = 1) :
    ContractionReadout (cycles.map (perimeterValue label)) := by
  classical
  induction es generalizing cycles label with
  | nil =>
    have unit : ∀ x : D, label x = 1 := fun x => unused x (by simp [ends])
    have all : ∀ c : List D, perimeterValue label c = 1 := by
      intro c
      induction c with
      | nil => rfl
      | cons x rest ih =>
        change label x * perimeterValue label rest = 1
        rw [unit,ih,mul_one]
    clear distinct cover nd zero paired unused
    induction cycles with
    | nil => exact .empty
    | cons c rest ih => rw [List.map_cons,all]; exact .neutral ih
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have ne := proper_of_used nd (a,b) List.mem_cons_self
    have inverse := paired a b List.mem_cons_self
    have tailNd := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have nevera : a ∉ ends es := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
    have neverb : b ∉ ends es := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    let clear := clearSeam label a b
    let p := rotation cycles
    let r := twist p a b
    have nextZero : eulerDefect r es = 0 := paired_seam_zero p [] es a b nd zero
    have next (cs : List (List D)) (slots : cycles.flatten.Perm cs.flatten)
        (rot : rotation cs = r) (keep : D → Bool)
        (preserve : ∀ x y, (x,y) ∈ es → keep x = keep y) :
        ContractionReadout (cs.map (perimeterValue (maskLabel clear keep))) := by
      refine ih cs (maskLabel clear keep) (slots.nodup_iff.mp distinct)
        (fun x => slots.mem_iff.mp (cover x)) tailNd (rot.symm ▸ nextZero) ?_ ?_
      · intro x y edge
        obtain ⟨hx,hy⟩ := pair_ends edge
        have neitherX : ¬ (x = a ∨ x = b) := by
          rintro (rfl | rfl)
          · exact nevera hx
          · exact neverb hx
        have neitherY : ¬ (y = a ∨ y = b) := by
          rintro (rfl | rfl)
          · exact nevera hy
          · exact neverb hy
        have eq := paired x y (List.mem_cons_of_mem _ edge)
        cases k : keep y <;> simp [maskLabel,preserve _ _ edge,k,clear,clearSeam,neitherX,neitherY,eq]
      · intro x off
        by_cases endsHere : x = a ∨ x = b
        · simp [maskLabel,clear,clearSeam,endsHere]
        · have wasOff : x ∉ ends ((a,b)::es) := by
            simpa only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] using
              show ¬(x = a ∨ x = b ∨ x ∈ ends es) from
                fun h => h.elim (fun ea => endsHere (.inl ea)) (fun h => h.elim (fun eb => endsHere (.inr eb)) off)
          simp [maskLabel,clear,clearSeam,endsHere,unused x wasOff]
    obtain ⟨A,ha,insideA⟩ := List.mem_flatten.mp (cover a)
    obtain ⟨before,after,loc⟩ := List.append_of_mem ha
    let rest := before ++ after
    have move : cycles.Perm (A::rest) := loc ▸ List.perm_middle
    have moveSlots : cycles.flatten.Perm (A::rest).flatten := by
      simpa only [List.flatMap_id] using move.flatMap_right id
    have pMoved : rotation cycles = rotation (A::rest) := perm_rotation move distinct
    by_cases same : b ∈ A
    · obtain ⟨u,v,turn⟩ := split_rebase ne insideA same
      let cur := (u ++ a :: v ++ [b]) :: rest
      have rebase : (A::rest).flatten.Perm cur.flatten := turn.perm.append_right _
      have slots := moveSlots.trans rebase
      have curNd := slots.nodup_iff.mp distinct
      have pCur : p = rotation cur :=
        pMoved.trans (rebase_rotation turn (List.nodup_append.mp (moveSlots.nodup_iff.mp distinct)).1 _)
      have zeroCur : eulerDefect (rotation cur) ((a,b)::es) = 0 := pCur ▸ zero
      have read : ContractionReadout (cur.map (perimeterValue label)) :=
        split_readout label es a b u v rest curNd nd zeroCur inverse (fun keep keepPair =>
          next _ (slots.trans (split_slots u v a b rest))
            ((split_rotation u v a b rest curNd).symm.trans (congrArg (fun p => twist p a b) pCur.symm))
            keep keepPair)
      have old := rotated_head label turn (rest.map (perimeterValue label)) read
      exact old.perm (move.symm.map _)
    · have later : b ∈ rest.flatten := (List.mem_append.mp (moveSlots.mem_iff.mp (cover b))).resolve_left same
      obtain ⟨B,hb,insideB⟩ := List.mem_flatten.mp later
      obtain ⟨start,finish,locB⟩ := List.append_of_mem hb
      let others := start ++ finish
      have moveB : rest.Perm (B::others) := locB ▸ List.perm_middle
      have front : cycles.Perm (B::A::others) :=
        (move.trans (moveB.cons A)).trans (List.Perm.swap _ _ _)
      have frontSlots : cycles.flatten.Perm (B::A::others).flatten := by
        simpa only [List.flatMap_id] using front.flatMap_right id
      obtain ⟨u,rebaseA⟩ := rebase_after insideA
      obtain ⟨v,rebaseB⟩ := rebase_after insideB
      let rebased := (v++[b]) :: (u++[a]) :: others
      have rebase : (B::A::others).flatten.Perm rebased.flatten :=
        rebaseB.perm.append (rebaseA.perm.append_right _)
      have oldNd := frontSlots.nodup_iff.mp distinct
      have origB : B.Nodup := (List.nodup_append.mp oldNd).1
      have origA : A.Nodup := (List.nodup_append.mp (List.nodup_append.mp oldNd).2.1).1
      have rotB := rebase_rotation rebaseB origB (A::others)
      have rotA := rebase_rotation rebaseA origA others
      have pRebase : p = rotation rebased := calc
        _ = rotation (B::A::others) := perm_rotation front distinct
        _ = rotation ((v++[b]) :: A :: others) := rotB
        _ = _ := congrArg (fun r => (v++[b]).formPerm * r) rotA
      let joined := (u ++ a :: v ++ [b]) :: others
      have slots := (frontSlots.trans rebase).trans (split_slots u v a b others).symm
      have joinedNd := slots.nodup_iff.mp distinct
      have rot : rotation joined = r := (join_rotation u v a b others joinedNd).trans
        (congrArg (fun p => twist p a b) pRebase.symm)
      have masked := next joined slots rot (fun _ => true) (fun _ _ _ => rfl)
      have read : ContractionReadout (joined.map (perimeterValue clear)) := by
        have all : maskLabel clear (fun _ => true) = clear := funext (fun x => by simp [maskLabel])
        rwa [all] at masked
      have off (cs : List D) (h : cs ∈ others) : a ∉ cs ∧ b ∉ cs := by
        have disj := (List.nodup_append.mp joinedNd).2.2
        exact ⟨fun e => disj a (by simp) a (List.mem_flatten.mpr ⟨cs,h,e⟩) rfl,
          fun e => disj b (by simp) b (List.mem_flatten.mpr ⟨cs,h,e⟩) rfl⟩
      have eq : others.map (perimeterValue clear) = others.map (perimeterValue label) :=
        List.map_congr_left (fun cs h => clear_off label a b cs (off cs h))
      change ContractionReadout (perimeterValue clear (u ++ a :: v ++ [b]) :: others.map (perimeterValue clear)) at read
      rw [eq] at read
      have base := ContractionReadout.of_joined_perimeter label a b u v _
        (outside_split u v a b (List.nodup_append.mp joinedNd).1) inverse read
      have rotLeft := rotated_head label rebaseA _ base
      have switch := rotLeft.perm (List.Perm.swap _ _ _)
      have rb : B ~r b::v := rebaseB.trans
        (by simpa only [List.singleton_append] using (List.isRotated_append (l:=v) (l':=[b])))
      have old := rotated_head label rb _ switch
      exact old.perm (front.symm.map _)

#print axioms planar_readout

end AK3.SSeven.QfLongCurvatureReconstruction
