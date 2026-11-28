import AK3QfLongAnnularTransversal

namespace AK3.SSeven.QfLongAnnularDipole

open QfLongAnnularInput
open QfLongAnnularTransversal (conjugated_faces)
open QfLongCurvatureFreeBoundary (Word freeValue)
open QfLongAnnularCertificate (Row rowSize factor exponent marked isP opposite alignment factor_project)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 26000

private def rowTotal (f : Row) : ℕ := ∑ h ∈ Finset.range (rowSize f), exponent f h

private theorem exponent_period (f : Row) (i : ℕ) :
    exponent f (i+rowSize f) = exponent f i := by
  simp only [exponent,Nat.add_mod_right]

private theorem rowTotal_shift (f : Row) (i : ℕ) :
    (∑ h ∈ Finset.range (rowSize f), exponent f (i+h)) = rowTotal f := by
  induction i with
  | zero => simp [rowTotal]
  | succ i ih =>
    have shift := Finset.sum_range_succ' (fun h => exponent f (i+h)) (rowSize f)
    rw [Finset.sum_range_succ,exponent_period,ih] at shift
    have eq : (∑ h ∈ Finset.range (rowSize f), exponent f (i+(h+1))) =
        ∑ h ∈ Finset.range (rowSize f), exponent f (i+1+h) :=
      Finset.sum_congr rfl (fun h _ => congrArg (exponent f) (by omega))
    simp only [Nat.add_zero,eq] at shift
    exact Nat.add_right_cancel shift.symm

private theorem rowTotal_reverse (f : Row) (i : ℕ) :
    (∑ h ∈ Finset.range (rowSize f), exponent f (i+rowSize f-1-h)) = rowTotal f := by
  calc
    _ = ∑ h ∈ Finset.range (rowSize f), exponent f (i+(rowSize f-1-h)) := by
      apply Finset.sum_congr rfl
      intro h mem
      have bound := Finset.mem_range.mp mem
      exact congrArg (exponent f) (by omega)
    _ = rowTotal f := by
      exact (Finset.sum_range_reflect (fun h => exponent f (i+h)) (rowSize f)).trans
        (rowTotal_shift f i)

private theorem opposite_totals (f g : Row) (i j : ℕ)
    (size : rowSize f = rowSize g)
    (inverse : ∀ h < rowSize f, exponent f (i+h) + exponent g (j+rowSize g-1-h) = 5) :
    rowTotal f + rowTotal g = 5 * rowSize f := by
  rw [← rowTotal_reverse g j, ← rowTotal_shift f i, ← size, ← Finset.sum_add_distrib]
  have each : ∀ h ∈ Finset.range (rowSize f),
      exponent f (i+h) + exponent g (j+rowSize f-1-h) = 5 := by
    intro h mem
    rw [size] at *
    exact inverse h (Finset.mem_range.mp mem)
  rw [Finset.sum_congr rfl each,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.mul_comm]
  rfl

set_option maxHeartbeats 0 in
private theorem totals_select_flip (u v : Fin 14) :
    rowSize (markRow u) = rowSize (markRow v) →
    rowTotal (markRow u) + rowTotal (markRow v) = 5 * rowSize (markRow u) → v = flip u := by
  revert v
  fin_cases u <;> decide +kernel

private theorem marked_conditions (u : Fin 14) :
    marked (markRow u) = true ∧ isP (markRow u) = false := by
  have lt := u.isLt
  simp [marked,isP,markRow,lt,show u.val ≠ 14 by omega,show u.val ≠ 15 by omega]

private theorem rejected_inverse (comparison : Bool) (u v : Fin 14) (i j : ℕ)
    (direction : factor (markRow u) i ≠ factor (markRow v) j)
    (reject : alignment comparison (markRow u) (markRow v) i j = false) :
    rowSize (markRow u) = rowSize (markRow v) ∧
      ∀ h < rowSize (markRow u),
        exponent (markRow u) (i+h) + exponent (markRow v) (j+rowSize (markRow v)-1-h) = 5 := by
  have blocked : (rowSize (markRow u) == rowSize (markRow v) &&
      (List.range (rowSize (markRow u))).all (opposite (markRow u) (markRow v) i j)) = true := by
    simpa [alignment,direction,(marked_conditions u).1,(marked_conditions v).1,
      (marked_conditions u).2,Bool.and_assoc] using reject
  obtain ⟨size,all⟩ := Bool.and_eq_true_iff.mp blocked
  have same := beq_iff_eq.mp size
  refine ⟨same,?_⟩
  intro h small
  have hit := List.all_eq_true.mp all h (List.mem_range.mpr small)
  unfold opposite at hit
  rw [Nat.mod_eq_of_lt (same ▸ small)] at hit
  exact beq_iff_eq.mp hit

private theorem tape_length (f : Row) : (tape f).length = rowSize f := by
  simp [tape,rowSize]

def cutTape (f : Row) (i : ℕ) : Tape := (tape f).rotate i

private theorem cut_length (f : Row) (i : ℕ) : (cutTape f i).length = rowSize f := by
  simp [cutTape,tape_length]

private theorem tape_get (f : Row) (h : ℕ) (bound : h < (tape f).length) :
    (tape f)[h] = (factor f h, exponent f h) := by
  have small : h < rowSize f := by simpa only [tape_length] using bound
  simp only [tape,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,Array.getElem_toList]
  simp only [exponent,Nat.mod_eq_of_lt small]
  exact Prod.ext rfl (getElem!_pos (QfLongAnnularData.digits[f.val]!) h small).symm

private theorem cut_get (f : Row) (i h : ℕ) (bound : h < (cutTape f i).length) :
    (cutTape f i)[h] = (factor f (i+h),exponent f (i+h)) := by
  unfold cutTape at bound ⊢
  rw [List.getElem_rotate,tape_get,tape_length,Nat.add_comm h i,factor_project]
  simp [exponent]

private theorem color_at_parity (f : Row) (i j : ℕ) :
    factor f i = if i%2 = j%2 then factor f j else !(factor f j) := by
  simp only [factor]
  by_cases hi : i%2 = 0 <;> by_cases hj : j%2 = 0 <;> simp_all

private theorem reflected_color (f g : Row) (i j h : ℕ) (small : h < rowSize g)
    (direction : factor f i ≠ factor g j) :
    factor f (i+h) = factor g (j+rowSize g-1-h) := by
  have even : ∀ f : Row, rowSize f % 2 = 0 := by decide +kernel
  have e := even g
  rw [color_at_parity f (i+h) i,color_at_parity g (j+rowSize g-1-h) j]
  have forward : (i+h)%2 = i%2 ↔ h%2 = 0 := by omega
  have back : (j+rowSize g-1-h)%2 = j%2 ↔ h%2 ≠ 0 := by omega
  simp only [forward,back]
  by_cases parity : h%2 = 0 <;> cases h₁ : factor f i <;> cases h₂ : factor g j <;> simp_all

private theorem cut_inverse (f g : Row) (i j : ℕ)
    (size : rowSize f = rowSize g) (direction : factor f i ≠ factor g j)
    (inverse : ∀ h < rowSize f, exponent f (i+h) + exponent g (j+rowSize g-1-h) = 5) :
    cutTape f i = invTape (cutTape g j) := by
  unfold invTape
  apply List.ext_getElem
  · simp [cut_length,size]
  · intro h left right
    have hsmall : h < rowSize f := by simpa only [cut_length] using left
    have small : h < rowSize g := size ▸ hsmall
    rw [cut_get f i h left,List.getElem_map,List.getElem_reverse]
    have bound : (cutTape g j).length - 1 - h < (cutTape g j).length := by
      rw [cut_length]
      omega
    rw [cut_get g j _ bound]
    simp only [cut_length]
    have offset : j+(rowSize g-1-h) = j+rowSize g-1-h := by omega
    apply Prod.ext
    · change factor f (i+h) = factor g (j+(rowSize g-1-h))
      rw [offset]
      exact reflected_color f g i j h small direction
    · change exponent f (i+h) = 5 - exponent g (j+(rowSize g-1-h))
      rw [offset]
      have sum := inverse h hsmall
      omega

/-- A rejected marked seam joins opposite signs of the same relator,
and the two whole perimeters based at that seam have neutral product. -/
theorem rejected_cut_product (comparison : Bool) (u v : Fin 14) (i j : ℕ)
    (direction : factor (markRow u) i ≠ factor (markRow v) j)
    (reject : alignment comparison (markRow u) (markRow v) i j = false) :
    v = flip u ∧ readTape (cutTape (markRow u) i) * readTape (cutTape (markRow v) j) = 1 := by
  obtain ⟨size,inverse⟩ := rejected_inverse comparison u v i j direction reject
  refine ⟨totals_select_flip u v size (opposite_totals _ _ i j size inverse),?_⟩
  rw [cut_inverse _ _ i j size direction inverse,readTape_inv,inv_mul_cancel]
  intro x mem
  have all : ∀ (f : Row), ∀ x ∈ tape f, x.2 ≤ 5 := by decide +kernel
  exact all (markRow v) x (List.mem_rotate.mp mem)

def prefixValue (u : Fin 14) (i : ℕ) : Ambient :=
  readTape ((tape (markRow u)).take (i % rowSize (markRow u)))

theorem read_at_cut (u : Fin 14) (i : ℕ) :
    readTape (cutTape (markRow u) i) = conj (prefixValue u i)⁻¹ (markedValue u) := by
  let w := tape (markRow u)
  let k := i % w.length
  have sizes : ∀ f : Row, 0 < rowSize f := by decide +kernel
  have bound : i % w.length ≤ w.length :=
    (Nat.mod_lt _ (by rw [show w.length = rowSize (markRow u) from tape_length _]; exact sizes _)).le
  have split : readTape w = readTape (w.take k) * readTape (w.drop k) := by
    rw [← readTape_append,List.take_append_drop]
  change readTape (w.rotate i) =
    conj (readTape (w.take (i % rowSize (markRow u))))⁻¹ (readTape w)
  rw [← tape_length (markRow u)]
  change readTape (w.rotate i) = conj (readTape (w.take k))⁻¹ (readTape w)
  rw [← List.rotate_mod w i, List.rotate_eq_drop_append_take bound,readTape_append,split]
  unfold conj
  group
  rfl

def cutStem (a : Ambient × Fin 14) (i : ℕ) : Ambient := a.1 * prefixValue a.2 i

/-- Evaluate the marked cut using the literal marked stem followed
by the syllable prefix up to the cut. Padding is neutral in the reading. -/
theorem cutStem_of_literal {p q : Word} {h : Qf} (s : Presentation p q h)
    (u : Fin s.faces.length) (i : ℕ) :
    let stem := s.stems[u.val]'(by rw [s.markedCount]; exact u.isLt)
    let f := markRow s.faces[u].2
    model (freeValue (QfLongCurvatureFreeBoundary.padStem stem ++
      expand ((tape f).take (i % rowSize f)))) = cutStem s.faces[u] i := by
  let stem := s.stems[u.val]'(by rw [s.markedCount]; exact u.isLt)
  let f := markRow s.faces[u].2
  let initial := (tape f).take (i % rowSize f)
  have value : model (freeValue stem) = s.faces[u].1 := s.markedStem_value u
  change model (freeValue (QfLongCurvatureFreeBoundary.padStem stem) *
    freeValue (expand initial)) = _
  rw [map_mul, QfLongCurvatureFreeBoundary.padStem_value, value, model_expand]
  rfl

theorem face_at_cut (a : Ambient × Fin 14) (i : ℕ) :
    faceValue markedValue a = conj (cutStem a i) (readTape (cutTape (markRow a.2) i)) := by
  rw [read_at_cut]
  simp only [cutStem,faceValue,conj]
  group

private theorem remove_inverse_faces (pre middle tail : List (Ambient × Fin 14))
    (a b : Ambient × Fin 14) (inverse : faceValue markedValue b = (faceValue markedValue a)⁻¹) :
    facesValue markedValue (pre ++ a :: middle ++ b :: tail) =
      facesValue markedValue (pre ++ middle.map (fun f => (faceValue markedValue a * f.1,f.2)) ++ tail) := by
  have split (xs ys : List (Ambient × Fin 14)) :
      facesValue markedValue (xs ++ ys) = facesValue markedValue xs * facesValue markedValue ys := by
    simp [facesValue]
  have push (x : Ambient × Fin 14) (xs : List (Ambient × Fin 14)) :
      facesValue markedValue (x :: xs) = faceValue markedValue x * facesValue markedValue xs := rfl
  simp only [split,push,conjugated_faces,inverse,conj,mul_assoc]

/-- At a common based cut in the ambient free product, a rejected
pair can be removed while keeping the original transversal. -/
theorem no_rejected_at_common_cut {p q : Word} {h : Qf} (s : Presentation p q h)
    (comparison : Bool) (pre middle tail : List (Ambient × Fin 14)) (a b : Ambient × Fin 14)
    (occurs : s.faces = pre ++ a :: middle ++ b :: tail) (i j : ℕ)
    (direction : factor (markRow a.2) i ≠ factor (markRow b.2) j)
    (reject : alignment comparison (markRow a.2) (markRow b.2) i j = false)
    (common : cutStem a i = cutStem b j) : False := by
  have localProduct := (rejected_cut_product comparison a.2 b.2 i j direction reject).2
  have inverse : faceValue markedValue b = (faceValue markedValue a)⁻¹ := by
    rw [face_at_cut a i,face_at_cut b j,common,eq_inv_of_mul_eq_one_right localProduct]
    simp [conj,mul_inv_rev,mul_assoc]
  have equation := s.equation
  rw [occurs,remove_inverse_faces _ _ _ _ _ inverse] at equation
  have impossible := s.minimal (model (freeValue s.transversal)) _ s.projected equation
  rw [occurs] at impossible
  simp only [List.length_append,List.length_map,List.length_cons] at impossible
  omega

private theorem split_faces_at {A : Type} (fs : List A) (u v : Fin fs.length) (before : u.val < v.val) :
    ∃ pre middle tail : List A, fs = pre ++ fs[u] :: middle ++ fs[v] :: tail ∧
      fs.take u.val = pre ∧ fs.take v.val = pre ++ fs[u] :: middle := by
  let rest := fs.drop (u.val+1)
  let k := v.val-(u.val+1)
  have valid : k < rest.length := by
    have lt := v.isLt
    simp only [rest, k, List.length_drop]
    omega
  have element : rest[k] = fs[v] := by
    simp only [rest,List.getElem_drop,Fin.getElem_fin]
    congr 1
    dsimp [k]
    omega
  let pre := fs.take u.val
  let middle := rest.take k
  let tail := rest.drop (k+1)
  have split := (List.take_append_drop u.val fs).symm
  rw [List.drop_eq_getElem_cons u.isLt] at split
  have mid := (List.take_append_drop k rest).symm
  rw [List.drop_eq_getElem_cons valid,element] at mid
  refine ⟨pre,middle,tail,?_,rfl,?_⟩
  · refine split.trans ?_
    simpa only [List.append_assoc,List.cons_append,Fin.getElem_fin,rest] using
      congrArg (fun xs => pre ++ fs[u] :: xs) mid
  · have len : (pre ++ fs[u] :: middle).length = v.val := by
      simp only [pre,middle, List.length_append,List.length_cons,
        List.length_take_of_le u.isLt.le,List.length_take_of_le valid.le,k]
      omega
    have eq : fs = (pre ++ fs[u] :: middle) ++ fs[v] :: tail := by
      calc
        fs = pre ++ fs[u] :: rest := split
        _ = _ := by
          rw [mid]
          simp only [List.append_assoc,List.cons_append]
          rfl
    have take := congrArg (List.take v.val) eq
    have trim := congrArg (fun n => List.take n ((pre ++ fs[u] :: middle) ++ fs[v] :: tail)) len.symm
    exact take.trans (trim.trans List.take_append_length)

/-- A neutral pair at a common cut lowers the number of faces in any
rebased readout of no greater cost. Boundary powers in the projected
transversal are allowed. -/
theorem no_neutral_at_rebased_cut {p q : Word} {h : Qf} (s : Presentation p q h)
    (L : Ambient) (fs : List (Ambient × Fin 14)) (m n : ℤ)
    (same : project (model (freeValue p)) ^ m * project L *
      project (model (freeValue q)) ^ n = h)
    (readout : facesValue markedValue fs = perimeter (model (freeValue p)) (model (freeValue q)) L)
    (count : fs.length ≤ s.faces.length) (u v : Fin fs.length) (distinct : u ≠ v) (i j : ℕ)
    (common : cutStem fs[u] i = cutStem fs[v] j)
    (neutral : readTape (cutTape (markRow fs[u].2) i) *
      readTape (cutTape (markRow fs[v].2) j) = 1) : False := by
  have inverse : faceValue markedValue fs[v] = (faceValue markedValue fs[u])⁻¹ := by
    rw [face_at_cut fs[u] i,face_at_cut fs[v] j,common,eq_inv_of_mul_eq_one_right neutral]
    simp [conj,mul_inv_rev,mul_assoc]
  have remove (a b : Fin fs.length) (before : a.val < b.val)
      (cancels : faceValue markedValue fs[b] = (faceValue markedValue fs[a])⁻¹) : False := by
    obtain ⟨pre,middle,tail,layout,_,_⟩ := split_faces_at fs a b before
    let remains := pre ++ middle.map (fun f => (faceValue markedValue fs[a] * f.1,f.2)) ++ tail
    have unchanged : facesValue markedValue remains = facesValue markedValue fs :=
      (remove_inverse_faces pre middle tail _ _ cancels).symm.trans (congrArg (facesValue markedValue) layout.symm)
    have bound := QfLongAnnularTransversal.minimal_of_boundary_powers s L remains m n same
      (unchanged.trans readout)
    have shorter : remains.length + 2 = fs.length := by
      have len := congrArg List.length layout
      simp only [List.length_append, List.length_cons, List.length_map, remains] at len ⊢
      omega
    omega
  rcases lt_or_gt_of_ne (fun eq => distinct (Fin.ext eq)) with before | after
  · exact remove u v before inverse
  · exact remove v u after (by rw [inverse, inv_inv])


/-- Equal cut values in the original prefix reading already align
the two faces after moving the later occurrence past the intervening
factors. The resulting deletion preserves the original transversal. -/
theorem no_neutral_at_equal_prefix {p q : Word} {h : Qf} (s : Presentation p q h)
    (u v : Fin s.faces.length) (distinct : u ≠ v) (i j : ℕ)
    (common : facesValue markedValue (s.faces.take u.val) * cutStem s.faces[u] i =
      facesValue markedValue (s.faces.take v.val) * cutStem s.faces[v] j)
    (neutral : readTape (cutTape (markRow s.faces[u].2) i) *
      readTape (cutTape (markRow s.faces[v].2) j) = 1) : False := by
  have cancel (a b : Fin s.faces.length) (before : a.val < b.val) (i j : ℕ)
      (align : facesValue markedValue (s.faces.take a.val) * cutStem s.faces[a] i =
        facesValue markedValue (s.faces.take b.val) * cutStem s.faces[b] j)
      (inverse : readTape (cutTape (markRow s.faces[a].2) i) *
        readTape (cutTape (markRow s.faces[b].2) j) = 1) : False := by
    obtain ⟨pre,middle,tail,layout,left,right⟩ := split_faces_at s.faces a b before
    have join (l r : List (Ambient × Fin 14)) :
        facesValue markedValue (l ++ r) = facesValue markedValue l * facesValue markedValue r := by
      simp [facesValue]
    have cons (f : Ambient × Fin 14) (l : List (Ambient × Fin 14)) :
        facesValue markedValue (f :: l) = faceValue markedValue f * facesValue markedValue l := rfl
    rw [left,right,join,cons] at align
    have sameCut : cutStem s.faces[a] i =
        (faceValue markedValue s.faces[a] * facesValue markedValue middle) * cutStem s.faces[b] j := by
      apply mul_left_cancel (a := facesValue markedValue pre)
      simpa only [mul_assoc] using align
    let A := faceValue markedValue s.faces[a]
    let M := facesValue markedValue middle
    let B := faceValue markedValue s.faces[b]
    change cutStem s.faces[a] i = (A * M) * cutStem s.faces[b] j at sameCut
    have undo : (A * M) * B = M := by
      have second := face_at_cut s.faces[b] j
      have first := face_at_cut s.faces[a] i
      have inv := eq_inv_of_mul_eq_one_right inverse
      rw [inv] at second
      calc
        (A*M)*B = conj (cutStem s.faces[a] i) (readTape (cutTape (markRow s.faces[a].2) i))⁻¹ * (A*M) := by
          rw [show B = _ from second, sameCut]
          unfold conj
          group
        _ = M := by
          have inverseA : conj (cutStem s.faces[a] i)
              (readTape (cutTape (markRow s.faces[a].2) i))⁻¹ = A⁻¹ := by
            rw [show A = _ from first]
            unfold conj
            group
          rw [inverseA, ← mul_assoc, inv_mul_cancel, one_mul]
    have unchanged : facesValue markedValue (pre ++ middle ++ tail) = facesValue markedValue s.faces := by
      have read := congrArg (facesValue markedValue) layout
      simp only [join,cons] at read ⊢
      rw [read]
      change (facesValue markedValue pre * M) * facesValue markedValue tail =
        (facesValue markedValue pre * (A*M)) * (B * facesValue markedValue tail)
      rw [mul_assoc _ _ (_ * _), ← mul_assoc (A*M) B _,undo, ← mul_assoc]
    have bound := s.minimal (model (freeValue s.transversal)) (pre ++ middle ++ tail)
      s.projected (unchanged.trans s.equation)
    have len := congrArg List.length layout
    simp only [List.length_append,List.length_cons] at bound len
    omega
  rcases lt_or_gt_of_ne (fun eq => distinct (Fin.ext eq)) with before | after
  · exact cancel u v before i j common neutral
  · exact cancel v u after j i common.symm (mul_eq_one_comm.mp neutral)

#print axioms rejected_cut_product
#print axioms no_rejected_at_common_cut

end AK3.SSeven.QfLongAnnularDipole
