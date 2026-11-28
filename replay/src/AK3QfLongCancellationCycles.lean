import Mathlib.GroupTheory.Perm.List

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type} [DecidableEq D]

/- The list-permutation split calculation is from the earlier CapCycleSplit
proof. It depends only on the ordered positions, so it applies to any word. -/
private theorem pivot (xs : List D) (a : D) (ys : List D) :
    (xs ++ a::ys).formPerm = (xs ++ [a]).formPerm * (a::ys).formPerm := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y xs =>
      simpa only [List.cons_append,List.formPerm_cons_cons,mul_assoc] using
        congrArg (fun f : Perm D => Equiv.swap x y * f) ih

private theorem split_at_last (xs ys : List D) (a b : D)
    (h : (xs ++ [a] ++ ys ++ [b]).Nodup) :
    (xs ++ [a] ++ ys ++ [b]).formPerm * Equiv.swap a b =
      (xs ++ [a]).formPerm * (ys ++ [b]).formPerm := by
  have hh : (a :: (ys ++ [b])).Nodup := by
    have e : (xs ++ (a::(ys ++ [b]))).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h
    exact (List.nodup_append.mp e).2.1
  have rot := List.formPerm_eq_of_isRotated hh (List.isRotated_append (l:=[a]) (l':=ys++[b]))
  have e : (a::(ys++[b])).formPerm = (ys++[b]).formPerm * Equiv.swap a b := by
    rw [rot]
    simpa [List.append_assoc,Equiv.swap_comm] using List.formPerm_append_pair ys b a
  have form : (xs ++ [a] ++ ys ++ [b]).formPerm =
      (xs ++ [a]).formPerm * (a::(ys++[b])).formPerm := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using pivot xs a (ys++[b])
  rw [form,e]
  simp [mul_assoc]

theorem split_perimeter (pre mid tail : List D) (a b : D)
    (h : (pre ++ a::mid ++ b::tail).Nodup) :
    (pre ++ a::mid ++ b::tail).formPerm * Equiv.swap a b =
      (mid ++ [b]).formPerm * (pre ++ a::tail).formPerm := by
  let u := pre ++ [a]
  let v := mid ++ [b] ++ tail
  have nd : (u++v).Nodup := by
    simpa only [u,v,List.append_assoc,List.cons_append,List.nil_append] using h
  have rotated := List.formPerm_eq_of_isRotated nd (List.isRotated_append (l:=u) (l':=v))
  have nd' : (mid ++ [b] ++ (tail++pre) ++ [a]).Nodup := by
    have h' := (List.perm_append_comm (l₁:=u) (l₂:=v)).nodup_iff.mp nd
    simpa only [u,v,List.append_assoc] using h'
  have e := split_at_last mid (tail++pre) b a nd'
  have endnd : ((pre++[a])++tail).Nodup := by
    have hn := List.nodup_append.mp nd
    have tailnd := (List.nodup_append.mp
      (show ((mid++[b])++tail).Nodup from hn.2.1)).2.1
    exact List.nodup_append.mpr ⟨hn.1,tailnd,fun x hx y hy =>
      hn.2.2 x hx y (List.mem_append_right _ hy)⟩
  have er := List.formPerm_eq_of_isRotated endnd
    (List.isRotated_append (l:=pre++[a]) (l':=tail))
  simpa only [u,v,List.append_assoc,List.cons_append,List.nil_append,Equiv.swap_comm a b]
    using (calc
      (u++v).formPerm * Equiv.swap b a
          = (v++u).formPerm * Equiv.swap b a := by rw [rotated]
      _ = _ := by
        have e' : (v++u).formPerm * Equiv.swap b a =
            (mid++[b]).formPerm * ((tail++pre)++[a]).formPerm := by
          simpa only [u,v,List.append_assoc] using e
        rw [e']
        congr 1
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using er.symm)

section
omit [DecidableEq D]

def ports (l : List (D × Bool)) : List D := l.map Prod.fst

def active (l : List (D × Bool)) : List D :=
  l.filterMap (fun pair => if pair.2 then some pair.1 else none)

private theorem active_append (a b : List (D × Bool)) :
    active (a ++ b) = active a ++ active b := by
  simp [active]

private theorem split_active {l : List (D × Bool)} {pre tail : List D} {a : D}
    (h : active l = pre ++ a :: tail) :
    ∃ u v, l = u ++ (a,true) :: v ∧ active u = pre ∧ active v = tail := by
  induction l generalizing pre with
  | nil => simp [active] at h
  | cons pair rest ih =>
    obtain ⟨b,enabled⟩ := pair
    cases enabled
    · change active rest = pre ++ a :: tail at h
      obtain ⟨u,v,eq,before,after⟩ := ih h
      exact ⟨(b,false)::u,v,by rw [eq]; rfl,before,after⟩
    · change b :: active rest = pre ++ a :: tail at h
      cases pre with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        exact ⟨[],rest,rfl,rfl,rfl⟩
      | cons first pre =>
        obtain ⟨rfl,eq⟩ := List.cons.inj h
        obtain ⟨u,v,uv,before,after⟩ := ih eq
        refine ⟨(b,true)::u,v,by rw [uv]; rfl,?_,after⟩
        change b :: active u = b :: pre
        rw [before]

end

def rotation (cycles : List (List D)) : Perm D := (cycles.map List.formPerm).prod

structure Layout (D : Type) where
  boundary : List (D × Bool)
  closed : List (List D)
  distinct : (closed.flatten ++ ports boundary).Nodup
  nonempty : ∀ cycle ∈ closed, cycle ≠ []

def Layout.cycles (s : Layout D) : List (List D) := s.closed ++ [ports s.boundary]
def Layout.current (s : Layout D) : Perm D := rotation s.cycles

def Layout.initial (boundary : List (D × Bool)) (distinct : (ports boundary).Nodup) : Layout D :=
  ⟨boundary, [], by simpa using distinct, by simp⟩

theorem Layout.initial_current (boundary : List (D × Bool))
    (distinct : (ports boundary).Nodup) :
    (Layout.initial boundary distinct).current = (ports boundary).formPerm := by
  simp [Layout.initial, Layout.current, Layout.cycles, rotation]

private theorem Layout.current_eq (s : Layout D) :
    s.current = rotation s.closed * (ports s.boundary).formPerm := by
  simp [Layout.current, Layout.cycles, rotation, List.prod_append]

/-- Gluing adjacent live positions closes one actual cycle, keeping the
two cut ports in the new cyclic orders. -/
theorem Layout.remove_adjacent (s : Layout D) (pre tail : List D) (a b : D)
    (h : active s.boundary = pre ++ a :: b :: tail) :
    ∃ r : Layout D, active r.boundary = pre ++ tail ∧
      r.current = s.current * Equiv.swap a b ∧
      r.cycles.flatten.Perm s.cycles.flatten ∧
      r.cycles.length = s.cycles.length + 1 ∧
      ports r.boundary ≠ [] := by
  obtain ⟨u,v,boundary,preActive,vActive⟩ := split_active h
  obtain ⟨m,w,mw,_,tailActive⟩ := split_active (pre := []) vActive
  have form : ports s.boundary = ports u ++ a :: ports m ++ b :: ports w := by
    simp [boundary, mw, ports]
  have distinct : (ports u ++ a :: ports m ++ b :: ports w).Nodup := by
    rw [← form]
    exact (List.nodup_append.mp s.distinct).2.1
  let new := u ++ (a,false) :: w
  let cut := ports m ++ [b]
  have newPorts : ports new = ports u ++ a :: ports w := by simp [new, ports]
  have perm : (cut ++ ports new).Perm (ports s.boundary) := by
    rw [form, newPorts]
    have move := (List.perm_append_comm (l₁ := cut) (l₂ := ports u ++ [a])).append_right (ports w)
    simpa only [cut, List.append_assoc, List.cons_append, List.nil_append] using move
  have cover : (s.closed.flatten ++ cut ++ ports new).Perm
      (s.closed.flatten ++ ports s.boundary) := by
    simpa only [List.append_assoc] using perm.append_left s.closed.flatten
  let r : Layout D :=
    ⟨new, s.closed ++ [cut],
      by simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          using cover.nodup_iff.mpr s.distinct,
      by
        intro cycle mem
        rcases List.mem_append.mp mem with old | justCut
        · exact s.nonempty cycle old
        · have eq := List.mem_singleton.mp justCut
          simp [eq, cut]⟩
  refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
  · change active new = pre ++ tail
    rw [show new = u ++ (a,false) :: w from rfl, active_append, preActive]
    change pre ++ active w = _
    rw [tailActive]
  · rw [r.current_eq, s.current_eq]
    change rotation (s.closed ++ [cut]) * (ports new).formPerm = _
    simp only [rotation, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, mul_assoc, form, newPorts]
    exact congrArg (fun q : Perm D => rotation s.closed * q)
      (split_perimeter (ports u) (ports m) (ports w) a b distinct).symm
  · simpa [r, Layout.cycles] using cover
  · simp [r, Layout.cycles, Nat.add_assoc]
  · simp [r, newPorts]

end AK3.SSeven.QfLongCancellation
