import AK3QfLongCancellationSpliceEuler
import AK3QfLongCancellationRegionEuler

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D : Type} [DecidableEq D] [Finite D]

omit [Finite D] in
private theorem twist_head_components_le (p : Perm D) (es : List (D × D)) (a b : D) {x y : D}
    (h : (comp (twist p a b) ((a,b) :: es)).r x y) :
    (comp p ((a,b) :: es)).r x y := by
  apply Quotient.exact
  apply closure_respects _ h
  intro u v step
  rcases step with rfl | edge
  · let f := cls p ((a,b) :: es)
    have same : f a = f b := cls_band p ((a,b) :: es) List.mem_cons_self
    exact (swap_respects_value same u).symm.trans (cls_rot p ((a,b) :: es) (swap a b u))
  · exact cls_band p ((a,b) :: es) edge

omit [Finite D] in
theorem twist_head_components (p : Perm D) (es : List (D × D)) (a b : D) :
    comp (twist p a b) ((a,b) :: es) = comp p ((a,b) :: es) := by
  ext x y
  refine ⟨twist_head_components_le p es a b,?_⟩
  intro h
  apply twist_head_components_le (twist p a b) es a b
  rw [twist_twice]
  exact h

omit [Finite D] in
/-- Every perimeter in the old seam component belongs to one of the
two components meeting the seam after contraction. -/
theorem contraction_component_cases (p : Perm D) (es : List (D × D)) (a b x : D)
    (near : cls p ((a,b)::es) x = cls p ((a,b)::es) a) :
    cls (twist p a b) es x = cls (twist p a b) es a ∨
      cls (twist p a b) es x = cls (twist p a b) es b := by
  let r := twist p a b
  have move : (((a,b)::es) : List (D × D)).Perm (es++[(a,b)]) :=
    List.perm_append_comm (l₁ := [(a,b)]) (l₂ := es)
  have related : (comp r (es++[(a,b)])).r x a := by
    rw [← comp_perm r move,twist_head_components p es a b]
    exact Quotient.exact near
  rcases bridge_cases r es a b x a related with own | ⟨own,_⟩ | ⟨own,_⟩
  · exact Or.inl (Quotient.sound own)
  · exact Or.inl (Quotient.sound own)
  · exact Or.inr (Quotient.sound own)

/-- A seam between different perimeters joins them in the contracted
rotation, so the two cases of the component partition coincide. -/
theorem join_contraction_keeps_component (p : Perm D) (es : List (D × D)) (a b x : D)
    (ne : a ≠ b) (different : ¬ p.SameCycle a b)
    (near : cls p ((a,b)::es) x = cls p ((a,b)::es) a) :
    cls (twist p a b) es x = cls (twist p a b) es a := by
  have join := (switch_toggle ne).mpr different
  have new := same_from_step (cls_rot (twist p a b) es) join
  exact (contraction_component_cases p es a b x near).elim id (·.trans new.symm)

/-- Contracting a band whose ends are on one perimeter separates the
two new perimeters into distinct connected components. Thus their
based products can be reconstructed independently. -/
theorem loop_contraction_separates (p : Perm D) (es : List (D × D)) (a b : D)
    (nd : (ends ((a,b) :: es)).Nodup) (zero : eulerDefect p ((a,b) :: es) = 0)
    (loop : p.SameCycle a b) :
    cls (twist p a b) es a ≠ cls (twist p a b) es b := by
  classical
  let r := twist p a b
  intro shared
  have ab := proper_of_used nd (a,b) List.mem_cons_self
  have nz : eulerDefect r es = 0 := paired_seam_zero p [] es a b nd zero
  have fc : faces p ((a,b)::es) = faces r es := by simp [r,twist,faces,switches,mul_assoc]
  have vc := card_split ab loop
  change Nat.card (Orbits r) = Nat.card (Orbits p) + 1 at vc
  have reorder : (((a,b) :: es) : List (D × D)).Perm (es ++ [(a,b)]) :=
    List.perm_append_comm (l₁ := [(a,b)]) (l₂ := es)
  have old : Nat.card (Components p ((a,b)::es)) = Nat.card (Components r es) := by
    have same : (comp r es).r a b := Quotient.exact shared
    have setoids : comp r ((a,b)::es) = comp p ((a,b)::es) := twist_head_components p es a b
    rw [show Components p ((a,b)::es) = Components r ((a,b)::es) from congrArg Quotient setoids.symm]
    have order := comp_perm r reorder
    rw [show Components r ((a,b)::es) = Components r (es++[(a,b)]) from congrArg Quotient order,
      Nat.card_congr (comp_snoc r es a b)]
    exact component_same _ _ _ same
  unfold eulerDefect deficit at zero nz
  change 2 * (Nat.card (Components p ((a,b)::es)) : ℤ) - Nat.card (Orbits p) +
    ((a,b)::es).length - Nat.card (Orbits (faces p ((a,b)::es))) = 0 at zero
  change 2 * (Nat.card (Components r es) : ℤ) - Nat.card (Orbits r) + es.length -
    Nat.card (Orbits (faces r es)) = 0 at nz
  rw [old,fc,List.length_cons] at zero
  omega

/-- Any initial segment of the matching can be contracted while
retaining zero Euler defect on the uncontracted bands. -/
theorem contraction_prefix (p : Perm D) (pre post : List (D × D))
    (nd : (ends (pre++post)).Nodup) (planar : eulerDefect p (pre++post) = 0) :
    eulerDefect (faces p pre) post = 0 := by
  induction pre generalizing p with
  | nil => simpa [faces,switches] using planar
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    have next : eulerDefect (twist p a b) (rest++post) = 0 :=
      paired_seam_zero p [] (rest++post) a b nd planar
    have tail : (ends (rest++post)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have h := ih (twist p a b) tail next
    simpa [faces,twist,switches,mul_assoc] using h

#print axioms contraction_prefix
#print axioms loop_contraction_separates

end AK3.SSeven.QfLongCancellation
