import AK3QfLongCurvatureLiteralWords
import AK3QfLongCancellationTrace

namespace AK3.SSeven.QfLongCurvatureSewing

open QfLongCurvatureFreeBoundary (Word based)
open QfLongCancellation

set_option autoImplicit false

inductive BoundaryPart where
  | outwardStem
  | core
  | returnStem
  deriving DecidableEq

structure Mark where
  row : ℕ
  part : BoundaryPart
  slot : ℕ
  letter : Fin 2 × Bool

def markRun (row : ℕ) (part : BoundaryPart) (w : Word) : List Mark :=
  w.zipIdx.map (fun (letter, slot) => ⟨row, part, slot, letter⟩)

def Mark.returnMark (mark : Mark) : Mark :=
  { mark with part := .returnStem, letter := (mark.letter.1, !mark.letter.2) }

def markRow (row : ℕ) (stem core : Word) : List Mark :=
  markRun row .outwardStem stem ++ markRun row .core core ++
    ((markRun row .outwardStem stem).reverse.map Mark.returnMark)

abbrev Rows := List (Word × Word)

def marks (rows : Rows) : List Mark :=
  rows.zipIdx.flatMap (fun (row, index) => markRow index row.1 row.2)

private theorem markRun_letters (n : ℕ) (part : BoundaryPart) (w : Word) :
    (markRun n part w).map Mark.letter = w := by
  simpa only [markRun, List.map_map, Function.comp_def] using List.zipIdx_map_fst 0 w

theorem markRow_letters (i : ℕ) (stem core : Word) :
    (markRow i stem core).map Mark.letter = based stem core := by
  rw [markRow, List.map_append, List.map_append, markRun_letters, markRun_letters]
  have back : (((markRun i .outwardStem stem).reverse.map Mark.returnMark).map Mark.letter) =
      FreeGroup.invRev (((markRun i .outwardStem stem).map Mark.letter)) := by
    simp only [List.map_map, FreeGroup.invRev, ← List.map_reverse]
    rfl
  rw [back, markRun_letters]
  rfl

theorem marks_letters (rows : Rows) :
    (marks rows).map Mark.letter = rows.flatMap (fun r => based r.1 r.2) := by
  rw [marks, List.map_flatMap]
  simp only [markRow_letters]
  rw [← List.flatMap_map Prod.fst (fun r : Word × Word => based r.1 r.2), List.zipIdx_map_fst]

def isStem (mark : Mark) : Bool := decide (mark.part ≠ .core)

abbrev StemKey := ℕ × ℕ × Fin 2

def stemKey (mark : Mark) : StemKey × Bool :=
  ((mark.row, mark.slot, mark.letter.1), mark.letter.2)

def stemKeys (positions : List Mark) : List (StemKey × Bool) :=
  (positions.filter isStem).map stemKey

private theorem markRow_stemKeys (row : ℕ) (stem core : Word) :
    stemKeys (markRow row stem core) =
      let keys := (markRun row .outwardStem stem).map stemKey
      keys ++ FreeGroup.invRev keys := by
  simp only [stemKeys, markRow, List.filter_append, List.map_append]
  have forward :
      (markRun row .outwardStem stem).filter isStem = markRun row .outwardStem stem := by
    simp [markRun, List.filter_map, Function.comp_def, isStem]
  have middle : (markRun row .core core).filter isStem = [] := by
    simp [markRun, List.filter_map, Function.comp_def, isStem]
  have backwards :
      ((markRun row .outwardStem stem).reverse.map Mark.returnMark).filter isStem =
        (markRun row .outwardStem stem).reverse.map Mark.returnMark := by
    simp [List.filter_map, Function.comp_def, isStem, Mark.returnMark]
  rw [forward, middle, backwards]
  simp only [List.map_nil, List.append_nil, List.map_map, FreeGroup.invRev, ← List.map_reverse]
  rfl

private theorem red_backtrack {A : Type} (l : List (A × Bool)) :
    FreeGroup.Red (l ++ FreeGroup.invRev l) [] := by
  have collapse : FreeGroup.mk (l ++ FreeGroup.invRev l) = FreeGroup.mk [] := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]
    rfl
  obtain ⟨r, h, e⟩ := FreeGroup.Red.exact.mp collapse
  exact (FreeGroup.Red.nil_iff.mp e) ▸ h

theorem red_stems (rows : Rows) : FreeGroup.Red (stemKeys (marks rows)) [] := by
  unfold marks
  induction rows.zipIdx with
  | nil => exact .refl
  | cons head tail ih =>
    change FreeGroup.Red (stemKeys (markRow head.2 head.1.1 head.1.2 ++
      tail.flatMap (fun (r,i) => markRow i r.1 r.2))) []
    simp only [stemKeys, List.filter_append, List.map_append]
    change FreeGroup.Red (stemKeys (markRow head.2 head.1.1 head.1.2) ++
      stemKeys (tail.flatMap (fun (r,i) => markRow i r.1 r.2))) []
    rw [markRow_stemKeys]
    exact (red_backtrack _).append_append ih

abbrev Position (rows : Rows) := Fin (marks rows).length

def atPosition (rows : Rows) (i : Position rows) : Mark := (marks rows)[i]

def indices (rows : Rows) : List (Position rows) := List.finRange _
def forward (rows : Rows) (i : Position rows) : Fin 2 × Bool := (atPosition rows i).letter

def interiorKey (rows : Rows) (i : Position rows) : StemKey × Bool :=
  let k := stemKey (atPosition rows i)
  (k.1, !k.2)

def stemSites (rows : Rows) : List (Position rows) :=
  (indices rows).reverse.filter (fun i => isStem (atPosition rows i))

theorem marks_at_indices (rows : Rows) : (indices rows).map (atPosition rows) = marks rows := by
  apply List.ext_getElem (by simp [indices])
  intro n h k
  simp [indices, atPosition]

private theorem interior_read (rows : Rows) :
    (stemSites rows).map (interiorKey rows) = FreeGroup.invRev (stemKeys (marks rows)) := by
  rw [stemSites, List.filter_reverse, List.map_reverse, ← marks_at_indices rows, stemKeys]
  simp only [FreeGroup.invRev, ← List.map_reverse, List.filter_map, List.map_map]
  rfl

/-- Two cancellation traces occupy opposite sides of the same literal word.
The outside pairs inverse letters. The inside sews stems by their row and
position. Each list of cycles records the actual permutation after switching. -/
structure Sewing (rows : Rows) where
  outer : List (Position rows × Position rows)
  seams : List (Position rows × Position rows)
  outerCycles : List (List (Position rows))
  innerCycles : List (List (Position rows))
  exterior : rotation outerCycles = (indices rows).formPerm * switches outer
  interior : rotation innerCycles = (indices rows).reverse.formPerm * switches seams
  outerSites : (ends outer).Perm (indices rows)
  innerSites : (ends seams).Perm (stemSites rows)
  outerLetters : ∀ pair ∈ outer, forward rows pair.2 =
    ((forward rows pair.1).1, !(forward rows pair.1).2)
  innerKeys : ∀ pair ∈ seams, interiorKey rows pair.2 =
    ((interiorKey rows pair.1).1, !(interiorKey rows pair.1).2)
  outerCover : outerCycles.flatten.Perm (indices rows)
  innerCover : innerCycles.flatten.Perm (indices rows)
  outerNonempty : ∀ c ∈ outerCycles, c ≠ []
  innerNonempty : ∀ c ∈ innerCycles, c ≠ []
  outerCount : outerCycles.length = 1 + outer.length
  innerCount : innerCycles.length = 1 + seams.length
  outerSplits : Splits (indices rows).formPerm outer
  outerCancellation : AdjacentTrace (indices rows) outer
  innerSplits : Splits (indices rows).reverse.formPerm seams
  nonempty : indices rows ≠ []

private theorem active_marked {D : Type} (ports : List D) (f : D → Bool) :
    active (ports.map fun x => (x, f x)) = ports.filter f := by
  induction ports with
  | nil => rfl
  | cons x rest ih => cases h : f x <;> simp [active, h, active] at ih ⊢ <;> simp [ih]

theorem sew (rows : Rows) (positive : marks rows ≠ [])
    (red : FreeGroup.Red ((marks rows).map Mark.letter) []) : Nonempty (Sewing rows) := by
  let boundary := indices rows
  let outerPorts := boundary.map (fun i => (i,true))
  let innerPorts := boundary.reverse.map (fun i => (i,isStem (atPosition rows i)))
  have nd : boundary.Nodup := List.nodup_finRange _
  have outer_port : ports outerPorts = boundary := by simp [outerPorts, ports, List.map_map, Function.comp_def]
  have inner_port : ports innerPorts = boundary.reverse := by simp [innerPorts, ports, List.map_map, Function.comp_def]
  let outer := Layout.initial outerPorts (outer_port.symm ▸ nd)
  let inner := Layout.initial innerPorts (inner_port.symm ▸ List.nodup_reverse.mpr nd)
  have outerRead : (active outer.boundary).map (forward rows) = (marks rows).map Mark.letter := by
    change (active outerPorts).map (forward rows) = _
    rw [active_marked, List.filter_true]
    change boundary.map ((Mark.letter) ∘ atPosition rows) = _
    rw [← List.map_map, marks_at_indices]
  have innerRead : (active inner.boundary).map (interiorKey rows) =
      FreeGroup.invRev (stemKeys (marks rows)) := by
    change (active innerPorts).map (interiorKey rows) = _
    rw [active_marked]
    exact interior_read rows
  have hn : boundary ≠ [] := by
    have h := List.length_pos_iff.mpr positive
    exact List.length_pos_iff.mp (by simpa [boundary, indices] using h)
  obtain ⟨outside,outerTrace,exterior,outerSites,outerLetters,outerNonempty,outerCover,outerCount,outerSplits,outerOrder⟩ :=
    trace_of_reduction_with_order (forward rows) red outer (outer_port.symm ▸ hn) outerRead
  obtain ⟨inside,seams,interior,innerSites,innerKeys,innerNonempty,innerCover,innerCount,innerSplits⟩ :=
    trace_of_reduction (interiorKey rows) (red_stems rows).invRev inner
      (inner_port.symm ▸ (by simpa using hn : boundary.reverse ≠ [])) innerRead
  have outerStart : outer.current = boundary.formPerm := (Layout.initial_current _ _).trans
    (congrArg List.formPerm outer_port)
  have innerStart : inner.current = boundary.reverse.formPerm := (Layout.initial_current _ _).trans
    (congrArg List.formPerm inner_port)
  refine ⟨⟨outerTrace,seams,outside.cycles,inside.cycles,?_,?_,?_,?_,outerLetters,innerKeys,
    ?_,?_,outerNonempty,innerNonempty,?_,?_,outerStart ▸ outerSplits,?_,innerStart ▸ innerSplits,hn⟩⟩
  · change outside.current = boundary.formPerm * switches outerTrace
    rw [exterior, outerStart]
  · change inside.current = boundary.reverse.formPerm * switches seams
    rw [interior, innerStart]
  · simpa only [outer, Layout.initial, outerPorts, active_marked, List.filter_true] using outerSites
  · simpa only [inner, Layout.initial, innerPorts, active_marked, stemSites, boundary] using innerSites
  · simpa [outer, Layout.cycles, Layout.initial, outer_port] using outerCover
  · have reverse := List.reverse_perm boundary
    exact (by simpa [inner, Layout.cycles, Layout.initial, inner_port] using innerCover :
      inside.cycles.flatten.Perm boundary.reverse).trans reverse
  · simpa [outer, Layout.cycles, Layout.initial] using outerCount
  · simpa [inner, Layout.cycles, Layout.initial] using innerCount
  · simpa only [outer, Layout.initial, outerPorts, active_marked, List.filter_true] using outerOrder

theorem Sewing.outer_orbits {rows : Rows} (s : Sewing rows) :
    Nat.card (Orbits ((indices rows).formPerm * switches s.outer)) = 1 + s.outer.length := by
  rw [← s.exterior, ← s.outerCount]
  exact card_orbits_rotation s.outerCycles
    (s.outerCover.nodup_iff.mpr (List.nodup_finRange _))
    (fun i => s.outerCover.mem_iff.mpr (List.mem_finRange i)) s.outerNonempty

theorem Sewing.inner_orbits {rows : Rows} (s : Sewing rows) :
    Nat.card (Orbits ((indices rows).reverse.formPerm * switches s.seams)) = 1 + s.seams.length := by
  rw [← s.interior, ← s.innerCount]
  exact card_orbits_rotation s.innerCycles
    (s.innerCover.nodup_iff.mpr (List.nodup_finRange _))
    (fun i => s.innerCover.mem_iff.mpr (List.mem_finRange i)) s.innerNonempty

end AK3.SSeven.QfLongCurvatureSewing
