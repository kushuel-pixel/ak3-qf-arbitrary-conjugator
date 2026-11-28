import AK3QfLongCurvatureWordCore
import AK3QfLongCancellationPrunePairs

namespace AK3.SSeven.QfLongCurvatureSewing
open Equiv QfLongCancellation FirstReturn
open QfLongCurvatureFreeBoundary (Word)

set_option autoImplicit false

/- The literal-position coordinates from AK3StemCoordinates and
AK3ActualRowSlots, for an arbitrary list of rows. -/

abbrev PositionCoordinate := Nat × BoundaryPart × Nat

def Mark.coordinate (m : Mark) : PositionCoordinate :=
  (m.row, m.part, m.slot)

private def runCoordinates (row : Nat) (part : BoundaryPart) (n : Nat) :=
  (List.range' 0 n).map (fun slot => (row, part, slot))

private theorem coordinates_run (row : Nat) (part : BoundaryPart) (w : Word) :
    (markRun row part w).map Mark.coordinate = runCoordinates row part w.length := by
  simpa only [runCoordinates, markRun, List.map_map, Function.comp_def, Mark.coordinate] using
    congrArg (List.map (fun slot => (row, part, slot))) (List.zipIdx_map_snd 0 w)

private theorem coordinates_back (row : Nat) (w : Word) :
    ((markRun row .outwardStem w).reverse.map Mark.returnMark).map
      Mark.coordinate = (runCoordinates row .returnStem w.length).reverse := by
  calc
    _ = ((markRun row .returnStem w).map Mark.coordinate).reverse := by
      simp only [List.map_map, List.map_reverse, markRun]
      rfl
    _ = _ := congrArg List.reverse (coordinates_run row .returnStem w)

private theorem coordinates_row (row : Nat) (stem core : Word) :
    (markRow row stem core).map Mark.coordinate =
      runCoordinates row .outwardStem stem.length ++ runCoordinates row .core core.length ++
        (runCoordinates row .returnStem stem.length).reverse := by
  rw [markRow, List.map_append, List.map_append, coordinates_run, coordinates_run, coordinates_back]

private theorem coordinate_run_mem {row : Nat} {part : BoundaryPart} {n : Nat}
    {x : PositionCoordinate} (h : x ∈ runCoordinates row part n) : x.1 = row ∧ x.2.1 = part := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl⟩

private theorem coordinate_run_nodup (row : Nat) (part : BoundaryPart) (n : Nat) :
    (runCoordinates row part n).Nodup :=
  List.Nodup.map (fun _ _ e => congrArg (fun p : PositionCoordinate => p.2.2) e) List.nodup_range'

private theorem coordinates_row_nodup (row : Nat) (stem core : Word) :
    ((markRow row stem core).map Mark.coordinate).Nodup := by
  rw [coordinates_row, List.nodup_append]
  refine ⟨?_, List.nodup_reverse.mpr (coordinate_run_nodup _ _ _), ?_⟩
  · rw [List.nodup_append]
    refine ⟨coordinate_run_nodup _ _ _, coordinate_run_nodup _ _ _, ?_⟩
    intro x hx y hy e
    subst y
    exact (by decide : BoundaryPart.outwardStem ≠ .core)
      ((coordinate_run_mem hx).2.symm.trans (coordinate_run_mem hy).2)
  · intro x hx y hy e
    subst y
    have ret := (coordinate_run_mem (List.mem_reverse.mp hy)).2
    rcases List.mem_append.mp hx with out | coreMem
    · exact (by decide : BoundaryPart.outwardStem ≠ .returnStem)
        ((coordinate_run_mem out).2.symm.trans ret)
    · exact (by decide : BoundaryPart.core ≠ .returnStem)
        ((coordinate_run_mem coreMem).2.symm.trans ret)

private theorem coordinate_row_mem (row : Nat) (stem core : Word)
    {x : PositionCoordinate} (h : x ∈ (markRow row stem core).map Mark.coordinate) :
    x.1 = row := by
  rw [coordinates_row] at h
  rcases List.mem_append.mp h with outOrCore | ret
  · exact (List.mem_append.mp outOrCore).elim
      (fun out => (coordinate_run_mem out).1) (fun coreMem => (coordinate_run_mem coreMem).1)
  · exact (coordinate_run_mem (List.mem_reverse.mp ret)).1

private theorem coordinates_nodup (rows : Rows) :
    ((marks rows).map Mark.coordinate).Nodup := by
  simp only [marks, List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun e _ => coordinates_row_nodup e.2 e.1.1 e.1.2, ?_⟩
  have tags : ((rows.zipIdx).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have distinct := List.pairwise_map.mp tags
  apply distinct.imp
  intro a b ne
  change List.Disjoint ((markRow a.2 a.1.1 a.1.2).map Mark.coordinate)
    ((markRow b.2 b.1.1 b.1.2).map Mark.coordinate)
  rw [List.disjoint_left]
  intro x hx hy
  exact ne ((coordinate_row_mem _ _ _ hx).symm.trans (coordinate_row_mem _ _ _ hy))

theorem atPosition_coordinate_injective (rows : Rows) :
    Function.Injective (fun i => (atPosition rows i).coordinate) := by
  intro a b eq
  apply Fin.ext
  have ha : a.val < ((marks rows).map Mark.coordinate).length := by simp
  have hb : b.val < ((marks rows).map Mark.coordinate).length := by simp
  have atEq : ((marks rows).map Mark.coordinate)[a.val]'ha =
      ((marks rows).map Mark.coordinate)[b.val]'hb := by
    simp only [List.getElem_map]
    exact eq
  exact (coordinates_nodup rows).eq_of_getElem_eq ha hb atEq

structure RowSites (rows : Rows) (row : Word × Word) (id : Nat) where
  prePorts : List (Position rows)
  returns : List (Position rows)
  core : List (Position rows)
  outward : List (Position rows)
  postPorts : List (Position rows)
  perimeter : (indices rows).reverse = prePorts ++ returns ++ core ++ outward.reverse ++ postPorts
  returnMarks : returns.map (atPosition rows) = (markRun id .outwardStem row.1).map Mark.returnMark
  coreMarks : core.map (atPosition rows) = (markRun id .core row.2).reverse
  outwardMarks : outward.map (atPosition rows) = markRun id .outwardStem row.1

/-- Split the actual reverse perimeter using its exact marks. No positional
ordering of the seam trace is required to recover these lists. -/
theorem row_sites (rows : Rows) (row : Word × Word) (id : Nat)
    (member : (row, id) ∈ rows.zipIdx) : Nonempty (RowSites rows row id) := by
  obtain ⟨earlier, later, split⟩ := List.append_of_mem member
  let before := (later.flatMap (fun (r,i) => markRow i r.1 r.2)).reverse
  let after := (earlier.flatMap (fun (r,i) => markRow i r.1 r.2)).reverse
  have reads : (indices rows).reverse.map (atPosition rows) =
      before ++ ((markRun id .outwardStem row.1).map Mark.returnMark ++
        ((markRun id .core row.2).reverse ++ ((markRun id .outwardStem row.1).reverse ++ after))) := by
    rw [List.map_reverse, marks_at_indices]
    change (rows.zipIdx.flatMap (fun (r,i) => markRow i r.1 r.2)).reverse = _
    rw [split]
    simp [before, after, markRow, List.reverse_append, List.map_reverse, List.append_assoc]
  obtain ⟨prePorts, rest, sizes, _, restRead⟩ := List.map_eq_append_iff.mp reads
  obtain ⟨returns, rest', sizes', retRead, restRead'⟩ := List.map_eq_append_iff.mp restRead
  obtain ⟨core, rest'', sizes'', coreRead, restRead''⟩ := List.map_eq_append_iff.mp restRead'
  obtain ⟨outwardBack, postPorts, final, outRead, _⟩ := List.map_eq_append_iff.mp restRead''
  refine ⟨⟨prePorts, returns, core, outwardBack.reverse, postPorts, ?_, retRead, coreRead, ?_⟩⟩
  · rw [sizes, sizes', sizes'', final, List.reverse_reverse]
    simp [List.append_assoc]
  · simpa only [List.map_reverse, List.reverse_reverse] using congrArg List.reverse outRead

namespace RowSites

variable {rows : Rows} {row : Word × Word} {id : Nat}

def pairs (s : RowSites rows row id) : List (Position rows × Position rows) :=
  s.returns.zip s.outward

theorem return_length (s : RowSites rows row id) : s.returns.length = row.1.length := by
  simpa only [List.length_map, markRun, List.length_zipIdx] using
    congrArg List.length s.returnMarks

theorem outward_length (s : RowSites rows row id) : s.outward.length = row.1.length := by
  simpa only [List.length_map, markRun, List.length_zipIdx] using
    congrArg List.length s.outwardMarks

theorem pairs_first (s : RowSites rows row id) : s.pairs.map Prod.fst = s.returns := by
  exact List.map_fst_zip (by rw [s.return_length, s.outward_length])

theorem pairs_second (s : RowSites rows row id) : s.pairs.map Prod.snd = s.outward := by
  exact List.map_snd_zip (by rw [s.return_length, s.outward_length])

private theorem run_coordinate (rowId : Nat) (kind : BoundaryPart) (w : Word)
    (i : Nat) (bound : i < (markRun rowId kind w).length) :
    ((markRun rowId kind w)[i]'bound).coordinate = (rowId, kind, i) := by
  simp [markRun, Mark.coordinate, List.getElem_zipIdx]

private theorem return_coordinate (rowId : Nat) (w : Word)
    (i : Nat) (bound : i < ((markRun rowId .outwardStem w).map Mark.returnMark).length) :
    (((markRun rowId .outwardStem w).map Mark.returnMark)[i]'bound).coordinate =
      (rowId, .returnStem, i) := by
  simp [markRun, Mark.returnMark, Mark.coordinate, List.getElem_zipIdx]

theorem pair_coordinates (s : RowSites rows row id) (e : Position rows × Position rows)
    (h : e ∈ s.pairs) :
    ∃ i : Nat, ((atPosition rows) e.1).coordinate = (id, .returnStem, i) ∧
      ((atPosition rows) e.2).coordinate = (id, .outwardStem, i) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨i, ?_, ?_⟩
  · have ret : i < (s.returns.map (atPosition rows)).length := by
      simpa only [List.length_map] using List.lt_length_left_of_zip
        (l := s.returns) (l' := s.outward) hi
    have bound : i < ((markRun id .outwardStem row.1).map Mark.returnMark).length :=
      s.returnMarks ▸ ret
    calc
      _ = (((s.returns.map (atPosition rows))[i]'ret)).coordinate := by
        simp only [pairs, List.getElem_zip, List.getElem_map]
      _ = (((markRun id .outwardStem row.1).map Mark.returnMark)[i]'bound).coordinate := by
        simp only [s.returnMarks]
      _ = _ := return_coordinate id row.1 i bound
  · have out : i < (s.outward.map (atPosition rows)).length := by
      simpa only [List.length_map] using List.lt_length_right_of_zip
        (l := s.returns) (l' := s.outward) hi
    have bound : i < (markRun id .outwardStem row.1).length := s.outwardMarks ▸ out
    calc
      _ = ((s.outward.map (atPosition rows))[i]'out).coordinate := by
        simp only [pairs, List.getElem_zip, List.getElem_map]
      _ = ((markRun id .outwardStem row.1)[i]'bound).coordinate := by
        simp only [s.outwardMarks]
      _ = _ := run_coordinate id .outwardStem row.1 i bound

theorem core_part (s : RowSites rows row id) (x : Position rows) (hx : x ∈ s.core) :
    ((atPosition rows) x).row = id ∧ ((atPosition rows) x).part = .core := by
  have mark : (atPosition rows) x ∈ (markRun id .core row.2).reverse :=
    s.coreMarks ▸ (List.mem_map_of_mem hx)
  obtain ⟨a, _, e⟩ := List.mem_map.mp (List.mem_reverse.mp mark)
  rw [← e]
  exact ⟨rfl, rfl⟩

theorem core_letters (s : RowSites rows row id) :
    s.core.map (fun i => forward rows i) = row.2.reverse := by
  have read : s.core.map (fun i => forward rows i) =
      (s.core.map (atPosition rows)).map Mark.letter := by
    simp only [List.map_map, Function.comp_def, forward]
  rw [read, s.coreMarks, List.map_reverse]
  simpa only [markRun, List.map_map, Function.comp_def] using
    congrArg List.reverse (List.zipIdx_map_fst 0 row.2)

end RowSites

theorem Sewing.seams_nodup {rows : Rows} (s : Sewing rows) : (ends s.seams).Nodup :=
  s.innerSites.nodup_iff.mpr ((List.nodup_reverse.mpr (List.nodup_finRange _)).filter _)

theorem Sewing.seam_iff_stem {rows : Rows} (s : Sewing rows) (i : Position rows) :
    i ∈ ends s.seams ↔ (atPosition rows i).part ≠ .core := by
  rw [s.innerSites.mem_iff, stemSites, List.mem_filter, List.mem_reverse]
  simp [indices,isStem]

theorem Sewing.seam_coordinates {rows : Rows} (s : Sewing rows)
    {e : Position rows × Position rows} (mem : e ∈ s.seams) :
    let a := atPosition rows e.1
    let b := atPosition rows e.2
    a.row = b.row ∧ a.slot = b.slot ∧
      ((a.part = .outwardStem ∧ b.part = .returnStem) ∨
       (a.part = .returnStem ∧ b.part = .outwardStem)) := by
  dsimp only
  have key := congrArg (fun k : StemKey × Bool => k.1) (s.innerKeys e mem)
  have row := (congrArg Prod.fst key).symm
  have slot := (congrArg (fun k : StemKey => k.2.1) key).symm
  have first := (s.seam_iff_stem e.1).mp (pair_ends mem).1
  have second := (s.seam_iff_stem e.2).mp (pair_ends mem).2
  have diff : (atPosition rows e.1).part ≠ (atPosition rows e.2).part := by
    intro eq
    apply proper_of_used s.seams_nodup e mem
    apply atPosition_coordinate_injective rows
    change _ = (atPosition rows e.2).coordinate
    simp only [Mark.coordinate, show (atPosition rows e.1).row = (atPosition rows e.2).row from row,
      show (atPosition rows e.1).slot = (atPosition rows e.2).slot from slot, eq]
  refine ⟨row,slot,?_⟩
  cases ha : (atPosition rows e.1).part <;> cases hb : (atPosition rows e.2).part <;> simp_all

theorem Sewing.canonical_mates {rows : Rows} (d : Sewing rows)
    (a b : Position rows) (row : ((atPosition rows) a).row = ((atPosition rows) b).row)
    (slot : ((atPosition rows) a).slot = ((atPosition rows) b).slot)
    (ret : ((atPosition rows) a).part = .returnStem) (out : ((atPosition rows) b).part = .outwardStem) :
    switches d.seams a = b ∧ switches d.seams b = a := by
  have live : a ∈ ends d.seams := (d.seam_iff_stem a).mpr (by rw [ret]; decide)
  have identify (v : Position rows) (r : ((atPosition rows) a).row = ((atPosition rows) v).row)
      (s : ((atPosition rows) a).slot = ((atPosition rows) v).slot)
      (p : ((atPosition rows) v).part = .outwardStem) : v = b := by
    apply atPosition_coordinate_injective rows
    change ((atPosition rows) v).coordinate = ((atPosition rows) b).coordinate
    simp only [Mark.coordinate, ← row, ← slot, ← r, ← s, p, out]
  have identifyOther (u v : Position rows) (starts : a = u)
      (r : ((atPosition rows) u).row = ((atPosition rows) v).row)
      (s : ((atPosition rows) u).slot = ((atPosition rows) v).slot)
      (parts : (((atPosition rows) u).part = .outwardStem ∧ ((atPosition rows) v).part = .returnStem) ∨
        (((atPosition rows) u).part = .returnStem ∧ ((atPosition rows) v).part = .outwardStem)) : v = b := by
    subst u
    apply identify v r s
    rcases parts with ⟨impossible, _⟩ | ⟨_, answer⟩
    · rw [ret] at impossible
      cases impossible
    · exact answer
  obtain ⟨e, member, position⟩ := List.mem_flatMap.mp live
  obtain ⟨r, s, roles⟩ := d.seam_coordinates member
  have actual := partners d.seams_nodup member
  have hit : a = e.1 ∨ a = e.2 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using position
  rcases hit with first | second
  · have mate := identifyOther e.1 e.2 first r s roles
    rwa [← first, mate] at actual
  · have reversed :
      (((atPosition rows) e.2).part = .outwardStem ∧ ((atPosition rows) e.1).part = .returnStem) ∨
      (((atPosition rows) e.2).part = .returnStem ∧ ((atPosition rows) e.1).part = .outwardStem) :=
        roles.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
    have mate := identifyOther e.2 e.1 second r.symm s.symm reversed
    rw [← second, mate] at actual
    exact ⟨actual.2, actual.1⟩

private theorem mark_in_run {n : Nat} {side : BoundaryPart} {w : Word} {m : Mark}
    (h : m ∈ markRun n side w) : m.row = n ∧ m.part = side := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl⟩

private theorem mark_in_row {n : Nat} {row : Word × Word} {m : Mark}
    (h : m ∈ markRow n row.1 row.2) :
    m.row = n ∧ (m.part = .core → m ∈ (markRun n .core row.2).reverse) := by
  unfold markRow at h
  rcases List.mem_append.mp h with h | ret
  · rcases List.mem_append.mp h with outward | core
    · obtain ⟨index, part⟩ := mark_in_run outward
      exact ⟨index, fun bad => by rw [part] at bad; cases bad⟩
    · exact ⟨(mark_in_run core).1, fun _ => List.mem_reverse.mpr core⟩
  · obtain ⟨ahead, ha, rfl⟩ := List.mem_map.mp ret
    exact ⟨(mark_in_run (List.mem_reverse.mp ha)).1, fun bad => by cases bad⟩

theorem mark_has_row (rows : Rows) (x : Position rows) :
    ∃ row : Word × Word, (row, (atPosition rows x).row) ∈ rows.zipIdx ∧
      atPosition rows x ∈ markRow (atPosition rows x).row row.1 row.2 := by
  have h : atPosition rows x ∈ marks rows := by
    unfold atPosition
    exact List.getElem_mem _
  obtain ⟨⟨r, id⟩, hr, position⟩ := List.mem_flatMap.mp h
  have eq := (mark_in_row (row := r) position).1
  rw [eq]
  exact ⟨r, hr, position⟩

theorem RowSites.core_complete {rows : Rows} {row : Word × Word}
    {id : Nat} (s : RowSites rows row id) (member : (row, id) ∈ rows.zipIdx)
    (x : Position rows) :
    x ∈ s.core ↔ (atPosition rows x).row = id ∧ (atPosition rows x).part = .core := by
  refine ⟨s.core_part x, ?_⟩
  rintro ⟨sameRow, core⟩
  obtain ⟨markedRow, actual, reading⟩ := mark_has_row rows x
  rw [sameRow] at actual reading
  have eq : markedRow = row := (List.mem_zipIdx' actual).2.trans (List.mem_zipIdx' member).2.symm
  rw [eq] at reading
  have belongs : atPosition rows x ∈ (markRun id .core row.2).reverse :=
    (mark_in_row (row := row) reading).2 core
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (s.coreMarks.symm ▸ belongs)
  have e : y = x := atPosition_coordinate_injective rows
    (congrArg Mark.coordinate same)
  simpa only [e] using hy

theorem RowSites.core_nodup {rows : Rows} {row : Word × Word}
    {id : Nat} (s : RowSites rows row id) : s.core.Nodup := by
  have nd : (indices rows).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange _)
  rw [s.perimeter] at nd
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd).1).1).2.1

end AK3.SSeven.QfLongCurvatureSewing
