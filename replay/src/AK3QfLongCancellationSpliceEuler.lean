import AK3QfLongCancellationEulerBands

namespace AK3.SSeven.QfLongCancellation
open Equiv

variable {D : Type} [DecidableEq D] [Finite D]

/- The duality and connected-component equivalence from AK3SeamEulerDual
and AK3SeamEulerSplice, on arbitrary literal boundary position types. -/

omit [Finite D] in
private theorem band_twice (tr : List (D × D)) (nd : (ends tr).Nodup) :
    switches tr * switches tr = 1 := by
  exact switches_mul_self tr nd

omit [Finite D] in
private theorem dual_faces (rot : Perm D) (tr : List (D × D)) (nd : (ends tr).Nodup) :
    faces (faces rot tr) tr = rot := by
  simp only [faces, mul_assoc, band_twice tr nd, mul_one]

omit [Finite D] in
private theorem dual_face_perm (rot : Perm D) (tr : List (D × D)) (nd : (ends tr).Nodup)
    (x : D) : faces rot tr (switches tr x) = rot x := by
  change rot (switches tr (switches tr x)) = rot x
  exact congrArg rot (congrArg (fun f : Perm D => f x) (switches_mul_self tr nd))

omit [Finite D] in
private def dualComponents (rot : Perm D) (tr : List (D × D)) (nd : (ends tr).Nodup) :
    Quotient (comp rot tr) ≃ Quotient (comp (faces rot tr) tr) where
  toFun := Quotient.lift (cls (faces rot tr) tr) (by
    intro a b h
    apply closure_respects _ h
    intro a b step
    rcases step with rfl | band
    · rw [← dual_face_perm rot tr nd a]
      exact (cls_product _ tr tr (fun _ h => h) a).symm.trans (cls_rot _ tr _)
    · exact cls_band (faces rot tr) tr band)
  invFun := Quotient.lift (cls rot tr) (by
    intro a b h
    apply closure_respects _ h
    intro a b step
    rcases step with rfl | band
    · exact (cls_product rot tr tr (fun _ h => h) a).symm.trans (cls_rot rot tr _)
    · exact cls_band rot tr band)
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

omit [Finite D] in
/-- Dualizing a matching exchanges vertex and face counts. -/
theorem gap_dual (rot : Perm D) (tr : List (D × D)) (nd : (ends tr).Nodup) :
    eulerDefect (faces rot tr) tr = eulerDefect rot tr := by
  unfold eulerDefect
  rw [dual_faces rot tr nd, ← Nat.card_congr (dualComponents rot tr nd)]
  unfold deficit
  omega

/-- If the seam ends are already paired by a band, delete that band
in the dual map and dualize back. The seam twist has zero deficit. -/
theorem paired_seam_zero (rot : Perm D) (pre post : List (D × D)) (a b : D)
    (nd : (ends (pre ++ (a, b) :: post)).Nodup)
    (zero : eulerDefect rot (pre ++ (a, b) :: post) = 0) :
    eulerDefect (rot * Equiv.swap a b) (pre ++ post) = 0 := by
  have order : (pre ++ (a, b) :: post).Perm ((a, b) :: (pre ++ post)) :=
    List.perm_middle
  have nd' := (used_perm order).nodup_iff.mp nd
  have tail : (ends (pre ++ post)).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd').2).2
  have dual := (gap_dual rot _ nd).trans zero
  have erased := delete_middle_zero _ pre post a b nd dual
  have returnGap := (gap_dual _ (pre ++ post) tail).trans erased
  have perm : switches (pre ++ (a, b) :: post) = Equiv.swap a b * switches (pre ++ post) :=
    band_perm_order order nd
  have rotate : faces (faces rot (pre ++ (a, b) :: post)) (pre ++ post) =
      rot * Equiv.swap a b := by
    simp only [faces, perm, mul_assoc, band_twice _ tail, mul_one]
  rwa [rotate] at returnGap

private def spliceComponents (rot : Perm D) (rest : List (D × D)) (a b c d : D)
    (same : rot.SameCycle a b) :
    Quotient (comp rot ((a,c) :: (b,d) :: rest)) ≃
      Quotient (comp (rot * swap a b) (((c,d) :: rest) ++ [(a,d), (b,c)])) := by
  let old := (a,c) :: (b,d) :: rest
  let added := ((c,d) :: rest) ++ [(a,d), (b,c)]
  let q := rot * swap a b
  let f := cls rot old
  let g := cls q added
  have fAB : f a = f b := same_from_step (cls_rot rot old) same
  have fAC : f a = f c := cls_band rot old (by simp [old])
  have fBD : f b = f d := cls_band rot old (by simp [old])
  have gAD : g a = g d := cls_band q added (by simp [added])
  have gBC : g b = g c := cls_band q added (by simp [added])
  have gCD : g c = g d := cls_band q added (by simp [added])
  have gAB : g a = g b := gAD.trans (gCD.symm.trans gBC.symm)
  refine ⟨Quotient.lift g ?_, Quotient.lift f ?_, ?_, ?_⟩
  · intro x y h
    apply closure_respects _ h
    intro x y step
    rcases step with rfl | edge
    · calc
        g x = g (swap a b x) := (swap_respects_value gAB x).symm
        _ = g (q (swap a b x)) := cls_rot q added _
        _ = g (rot x) := by simp [q, Perm.mul_apply]
    · change (x,y) ∈ (a,c) :: (b,d) :: rest at edge
      rcases List.mem_cons.mp edge with eq | restEdge
      · cases eq
        exact gAD.trans gCD.symm
      · rcases List.mem_cons.mp restEdge with eq | restEdge
        · cases eq
          exact gBC.trans gCD
        · exact cls_band q added (by simp [added, restEdge])
  · intro x y h
    apply closure_respects _ h
    intro x y step
    rcases step with rfl | edge
    · exact (swap_respects_value fAB x).symm.trans (cls_rot rot old _)
    · change (x,y) ∈ ((c,d) :: rest) ++ [(a,d), (b,c)] at edge
      rcases List.mem_append.mp edge with front | back
      · rcases List.mem_cons.mp front with eq | restEdge
        · cases eq
          exact fAC.symm.trans (fAB.trans fBD)
        · exact cls_band rot old (by simp [old, restEdge])
      · rcases List.mem_cons.mp back with eq | last
        · cases eq
          exact fAB.trans fBD
        · cases List.mem_singleton.mp last
          exact fAB.symm.trans fAC
  · exact fun q => Quotient.inductionOn q (fun _ => rfl)
  · exact fun q => Quotient.inductionOn q (fun _ => rfl)


private def edgeEitherWay (pairs : List (D × D)) (a b : D) : Prop :=
  (a,b) ∈ pairs ∨ (b,a) ∈ pairs

omit [DecidableEq D] [Finite D] in
private theorem edgeEitherWay_cons (e : D × D) (pairs : List (D × D)) (a b : D) :
    edgeEitherWay (e :: pairs) a b ↔ ((a,b) = e ∨ (b,a) = e) ∨ edgeEitherWay pairs a b := by
  simp only [edgeEitherWay, List.mem_cons]
  exact or_or_or_comm

omit [DecidableEq D] [Finite D] in
private theorem Peel.edges {a b : D} {old new : List (D × D)} (h : Peel a b old new)
    (x y : D) : edgeEitherWay old x y ↔ edgeEitherWay ((a,b) :: new) x y := by
  induction h with
  | left => rfl
  | right =>
    simp only [edgeEitherWay, List.mem_cons, Prod.mk.injEq]
    tauto
  | skip e _ ih =>
    simp only [edgeEitherWay, List.mem_cons] at ih ⊢
    tauto

omit [DecidableEq D] [Finite D] in
private theorem comp_same_edges (p : Perm D) {old new : List (D × D)}
    (same : ∀ x y, edgeEitherWay old x y ↔ edgeEitherWay new x y) : comp p old = comp p new := by
  have forward (source target : List (D × D))
      (includeEdges : ∀ x y, edgeEitherWay source x y → edgeEitherWay target x y) :
      ∀ x y, (comp p source).r x y → (comp p target).r x y := by
    intro x y connected
    apply Quotient.exact
    apply closure_respects _ connected
    intro a b step
    rcases step with rfl | edge
    · exact cls_rot p target a
    · rcases includeEdges a b (Or.inl edge) with go | back
      · exact cls_band p target go
      · exact (cls_band p target back).symm
  ext x y
  exact ⟨forward old new (fun x y => (same x y).mp) x y,
    forward new old (fun x y => (same x y).mpr) x y⟩

omit [DecidableEq D] [Finite D] in
private theorem ends_length (pairs : List (D × D)) : (ends pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons a rest ih =>
    simp only [ends, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

omit [DecidableEq D] [Finite D] in
private theorem Peel.length {a b : D} {old new : List (D × D)} (h : Peel a b old new) :
    old.length = new.length + 1 := by
  have eq := h.endpoints.length_eq
  simp only [List.length_cons, ends_length] at eq
  omega

set_option maxHeartbeats 500000 in
/-- A splice along one vertex cycle preserves zero Euler defect, on the
same darts and with exactly the matching produced by the splice. -/
theorem Splice.euler_zero {a b : D} {old new : List (D × D)} (s : Splice a b old new)
    (p : Perm D) (same : p.SameCycle a b) (distinct : (ends old).Nodup)
    (zero : eulerDefect p old = 0) : eulerDefect (p * Equiv.swap a b) new = 0 := by
  cases s with
  | close peel =>
    have count := peel.length
    have components := comp_same_edges p peel.edges
    have planar : eulerDefect p ((a,b) :: new) = 0 := by
      unfold eulerDefect faces at *
      rw [components, count, peel.switches distinct] at zero
      exact zero
    exact paired_seam_zero p [] new a b (peel.endpoints.nodup_iff.mpr distinct) planar
  | @join c d before middle rest first second =>
    let q := p * Equiv.swap a b
    let after := (c,d) :: rest
    let aux := after ++ [(a,d),(b,c)]
    have nd := first.endpoints.nodup_iff.mpr distinct
    have all : ([a,c,b,d] ++ ends rest).Nodup :=
      ((second.endpoints.cons c).cons a).nodup_iff.mpr nd
    obtain ⟨four,ndRest,_⟩ := List.nodup_append.mp all
    have distinctFour : (a ≠ c ∧ a ≠ b ∧ a ≠ d) ∧ (c ≠ b ∧ c ≠ d) ∧ b ≠ d := by
      simpa only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true] using four
    obtain ⟨⟨_,ab,ad⟩,⟨cb,cd⟩,_⟩ := distinctFour
    have oldComponents : comp p old = comp p ((a,c) :: (b,d) :: rest) := by
      apply comp_same_edges
      intro x y
      refine (first.edges x y).trans ?_
      exact (edgeEitherWay_cons _ _ _ _).trans
        ((or_congr Iff.rfl (second.edges x y)).trans (edgeEitherWay_cons _ _ _ _).symm)
    have newComponents := Nat.card_congr (spliceComponents p rest a b c d same)
    rw [← oldComponents] at newComponents
    have face : faces q aux = faces p old :=
      join_face_switches first second distinct p
    have vertices : Nat.card (Orbits q) = Nat.card (Orbits p) + 1 := card_split ab same
    have bandCount : aux.length = old.length + 1 := by
      have h₁ := first.length
      have h₂ := second.length
      simp only [aux, after, List.length_append, List.length_cons, List.length_nil]
      omega
    have augmented : eulerDefect q aux = 0 := by
      unfold eulerDefect deficit at zero ⊢
      rw [face, vertices, bandCount, ← newComponents]
      omega
    have proper : ∀ e ∈ aux, e.1 ≠ e.2 := by
      intro e he
      rcases List.mem_append.mp he with front | back
      · rcases List.mem_cons.mp front with rfl | tail
        · exact cd
        · exact proper_of_used ndRest e tail
      · rcases List.mem_cons.mp back with rfl | last
        · exact ad
        · obtain rfl := List.mem_singleton.mp last
          exact cb.symm
    have drop : eulerDefect q (after ++ [(a,d)]) = 0 := by
      apply delete_last_zero q _ b c
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using proper
      · simpa only [List.append_assoc, List.cons_append, List.nil_append] using augmented
    apply delete_last_zero q after a d _ drop
    intro e he
    apply proper e
    rcases List.mem_append.mp he with head | last
    · exact List.mem_append_left _ head
    · obtain rfl := List.mem_singleton.mp last
      simp [aux]

#print axioms Splice.euler_zero

end AK3.SSeven.QfLongCancellation
