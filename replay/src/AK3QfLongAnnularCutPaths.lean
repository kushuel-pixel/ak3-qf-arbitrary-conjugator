import AK3QfLongAnnularClosedBands

namespace AK3.SSeven.QfLongCancellation

set_option autoImplicit false
variable {D G : Type} [Group G]

/-- A reading assigns a group element to the entrance of each
position in a specified sequence. -/
inductive PathReading (letter atStart : D → G) : G → List D → Prop where
  | done (g : G) : PathReading letter atStart g []
  | step {g : G} {x : D} {tail : List D}
      (arrive : atStart x = g) (rest : PathReading letter atStart (g * letter x) tail) :
      PathReading letter atStart g (x :: tail)

theorem PathReading.of_prefix {letter atStart : D → G} (g : G) (l : List D)
    (read : ∀ pre x tail, l = pre ++ x :: tail → atStart x = g * (pre.map letter).prod) :
    PathReading letter atStart g l := by
  induction l generalizing g with
  | nil => exact .done _
  | cons a l ih =>
    refine .step (by simpa using read [] a l rfl) (ih (g * letter a) ?_)
    intro pre x tail split
    simpa only [List.map_cons, List.prod_cons, mul_assoc] using read (a :: pre) x tail
      (congrArg (a :: ·) split)

private theorem PathReading.erase_adjacent {letter atStart : D → G} {g : G}
    {a b : D} {pre tail : List D} (read : PathReading letter atStart g (pre ++ a :: b :: tail))
    (cancel : letter a * letter b = 1) :
    PathReading letter atStart g (pre ++ tail) ∧
      atStart a * letter a = atStart b ∧ atStart b * letter b = atStart a := by
  induction pre generalizing g with
  | nil =>
    cases read with
    | step atA rest =>
      cases rest with
      | step atB next =>
        have path : (g * letter a) * letter b = g := by rw [mul_assoc, cancel, mul_one]
        exact ⟨path ▸ next, by rw [atA, atB], by rw [atB, atA, path]⟩
  | cons x pre ih =>
    cases read with
    | step atX rest =>
      obtain ⟨next,ab,ba⟩ := ih rest
      exact ⟨.step atX next,ab,ba⟩

/-- The sides of each cancellation have equal group values at the
corresponding endpoints in the original reading. -/
theorem AdjacentTrace.endpoints {l : List D} {pairs : List (D × D)} (trace : AdjacentTrace l pairs)
    {letter atStart : D → G} {g : G} (read : PathReading letter atStart g l)
    (inverse : ∀ e ∈ pairs, letter e.1 * letter e.2 = 1) :
    ∀ e ∈ pairs, atStart e.1 * letter e.1 = atStart e.2 ∧
      atStart e.2 * letter e.2 = atStart e.1 := by
  induction trace with
  | done => simp
  | @step a b pre tail ps later ih =>
    obtain ⟨rest,left,right⟩ := read.erase_adjacent (inverse _ List.mem_cons_self)
    intro e mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨left,right⟩
    · exact ih rest (fun p hp => inverse p (List.mem_cons_of_mem _ hp)) e old

/-- Removing adjacent inverse letters preserves the identity read
around the complete boundary. -/
theorem AdjacentTrace.product_one {l : List D} {pairs : List (D × D)} (trace : AdjacentTrace l pairs)
    (letter : D → G) (inverse : ∀ e ∈ pairs, letter e.1 * letter e.2 = 1) :
    (l.map letter).prod = 1 := by
  induction trace with
  | done => rfl
  | @step a b pre tail ps later ih =>
    have cancel := inverse (a,b) List.mem_cons_self
    have rest := ih (fun e mem => inverse e (List.mem_cons_of_mem _ mem))
    simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons] at rest ⊢
    rwa [← mul_assoc (letter a), cancel, one_mul]

end AK3.SSeven.QfLongCancellation

namespace AK3.SSeven.QfLongCurvatureSewing

open QfLongCurvatureFreeBoundary (Word freeValue based)
open QfLongCancellation
set_option autoImplicit false

def prefixValue (rows : Rows) (x : Position rows) : FreeGroup (Fin 2) :=
  freeValue (((marks rows).take x.val).map Mark.letter)

def edgeValue (rows : Rows) (x : Position rows) : FreeGroup (Fin 2) :=
  freeValue [forward rows x]

private theorem evaluation_as_prod (letters : Word) :
    freeValue letters = (letters.map (fun a => freeValue [a])).prod := by
  induction letters with
  | nil => rfl
  | cons a rest ih =>
    change freeValue ([a] ++ rest) = freeValue [a] * (rest.map (fun a => freeValue [a])).prod
    rw [← ih]
    rfl

theorem prefix_reading (rows : Rows) :
    PathReading (edgeValue rows) (prefixValue rows) 1 (indices rows) := by
  apply PathReading.of_prefix
  intro pre x tail split
  have eq : x.val = pre.length := by
    have valid : pre.length < (indices rows).length := by
      rw [split]
      simp
    have atX : (indices rows)[pre.length] = x := by
      rw [List.getElem_eq_iff]
      rw [split]
      simp
    exact (congrArg Fin.val atX).symm.trans (by simp [indices])
  have before : (indices rows).take x.val = pre := by rw [eq,split,List.take_append_length]
  have read : pre.map (forward rows) = ((marks rows).take x.val).map Mark.letter := by
    rw [← before]
    rw [List.map_take]
    have values : (indices rows).map (forward rows) = (marks rows).map Mark.letter := by
      change (indices rows).map (Mark.letter ∘ atPosition rows) = _
      rw [← List.map_map, marks_at_indices]
    rw [values, List.map_take]
  rw [prefixValue, ← read, evaluation_as_prod, one_mul, List.map_map]
  rfl

private theorem literal_inverse {rows : Rows} (s : Sewing rows)
    (e : Position rows × Position rows) (mem : e ∈ s.outer) :
    edgeValue rows e.1 * edgeValue rows e.2 = 1 := by
  unfold edgeValue
  rw [s.outerLetters e mem]
  rcases forward rows e.1 with ⟨f,b⟩
  change freeValue ([(f,b)] ++ [(f,!b)]) = 1
  exact FreeGroup.Red.exact.mpr ⟨[],FreeGroup.Red.Step.cons_not.to_red,.refl⟩

theorem Sewing.perimeter_value_one {rows : Rows} (s : Sewing rows) :
    freeValue ((marks rows).map Mark.letter) = 1 := by
  have read : (indices rows).map (forward rows) = (marks rows).map Mark.letter := by
    change (indices rows).map (Mark.letter ∘ atPosition rows) = _
    rw [← List.map_map,marks_at_indices]
  have prod := s.outerCancellation.product_one (edgeValue rows) (literal_inverse s)
  rw [← read,evaluation_as_prod,List.map_map]
  exact prod

theorem Sewing.next_prefix {rows : Rows} (s : Sewing rows) (x : Position rows) :
    prefixValue rows ((indices rows).formPerm x) = prefixValue rows x * edgeValue rows x := by
  let n := (marks rows).length
  have pos : 0 < n := Nat.zero_lt_of_lt x.isLt
  have present : x.val < (indices rows).length := by simp [indices]
  have indexed : (indices rows)[x.val]'present = x := by simp [indices]
  have jump := List.formPerm_apply_getElem (indices rows) (List.nodup_finRange _) x.val present
  rw [indexed] at jump
  have off : ((indices rows).formPerm x).val = (x.val+1) % n := by
    have found := congrArg Fin.val jump
    simpa [indices,n] using found
  have value : prefixValue rows x * edgeValue rows x =
      freeValue (((marks rows).take (x.val+1)).map Mark.letter) := by
    rw [List.take_succ_eq_append_getElem x.isLt,List.map_append]
    rfl
  unfold prefixValue
  rw [off]
  change freeValue (((marks rows).take ((x.val+1)%n)).map Mark.letter) =
    prefixValue rows x * edgeValue rows x
  rw [value]
  by_cases beforeEnd : x.val+1 < n
  · rw [Nat.mod_eq_of_lt beforeEnd]
  · have last : x.val+1 = n := by have := x.isLt; dsimp [n] at *; omega
    rw [last,Nat.mod_self]
    change 1 = freeValue (((marks rows).take n).map Mark.letter)
    rw [List.take_of_length_le (by rfl), s.perimeter_value_one]

/-- The word-reduction pairing joins equal vertices in the free group,
before projection or sewing. -/
theorem Sewing.outer_prefix_endpoints {rows : Rows} (s : Sewing rows)
    (e : Position rows × Position rows) (mem : e ∈ s.outer) :
    prefixValue rows e.1 * edgeValue rows e.1 = prefixValue rows e.2 ∧
    prefixValue rows e.2 * edgeValue rows e.2 = prefixValue rows e.1 := by
  exact s.outerCancellation.endpoints (prefix_reading rows) (literal_inverse s) e mem


private theorem read_append (u v : Word) : freeValue (u ++ v) = freeValue u * freeValue v := rfl

private theorem return_letters (ms : List Mark) :
    (ms.reverse.map Mark.returnMark).map Mark.letter = FreeGroup.invRev (ms.map Mark.letter) := by
  simp only [FreeGroup.invRev, List.map_map, List.map_reverse]
  rfl

private theorem get_at_split {A : Type} {xs pre tail : List A} {x : A}
    (split : xs = pre ++ x :: tail) (bound : pre.length < xs.length) :
    xs[pre.length] = x := by
  have atIdx := congrArg (fun ys : List A => ys[pre.length]?) split
  rw [List.getElem?_eq_getElem bound, List.getElem?_append_right (le_refl _),
    Nat.sub_self, List.getElem?_cons_zero] at atIdx
  exact Option.some.inj atIdx

private theorem prefix_at_mark {rows : Rows} (x : Position rows)
    (pre post : List Mark) (split : marks rows = pre ++ atPosition rows x :: post) :
    prefixValue rows x = freeValue (pre.map Mark.letter) := by
  let y : Position rows := ⟨pre.length, by rw [split]; simp⟩
  have read : atPosition rows y = atPosition rows x := by
    exact get_at_split split y.isLt
  have same : x = y := atPosition_coordinate_injective rows (congrArg Mark.coordinate read.symm)
  change freeValue (((marks rows).take x.val).map Mark.letter) = _
  rw [same]
  change freeValue (((marks rows).take pre.length).map Mark.letter) = _
  rw [split, List.take_append_length]

private theorem split_row_marks {rows : Rows} {r : Word × Word} {id : ℕ}
    (member : (r,id) ∈ rows.zipIdx) :
    ∃ pre post : List Mark, marks rows = pre ++ markRow id r.1 r.2 ++ post ∧
      pre.map Mark.letter = (rows.take id).flatMap (fun r => based r.1 r.2) := by
  obtain ⟨prior,later,split⟩ := List.append_of_mem member
  let collect (xs : List ((Word × Word) × ℕ)) :=
    xs.flatMap (fun (r,k) => markRow k r.1 r.2)
  have index : prior.length = id := by
    have bound : prior.length < rows.zipIdx.length := by rw [split]; simp
    have atRow : rows.zipIdx[prior.length] = (r,id) := get_at_split split bound
    have number := congrArg Prod.snd atRow
    simpa only [List.getElem_zipIdx, Nat.zero_add] using number
  refine ⟨collect prior,collect later, ?_, ?_⟩
  · unfold marks
    rw [split]
    simp [collect,List.append_assoc]
  · have first : prior.map Prod.fst = rows.take id := by
      have take : (rows.zipIdx).take id = prior := by rw [← index, split, List.take_append_length]
      rw [← take, List.map_take, List.zipIdx_map_fst]
    unfold collect
    rw [List.map_flatMap]
    simp only [markRow_letters]
    rw [← first, List.flatMap_map]

/-- The change between the two copies of a stem is the whole based
boundary read from the start of the original row. -/
theorem stem_prefix_transport {rows : Rows} {out ret : Position rows}
    (outPart : (atPosition rows out).part = .outwardStem)
    (retPart : (atPosition rows ret).part = .returnStem)
    (sameRow : (atPosition rows out).row = (atPosition rows ret).row)
    (sameSlot : (atPosition rows out).slot = (atPosition rows ret).slot) :
    ∃ r : Word × Word, (r,(atPosition rows out).row) ∈ rows.zipIdx ∧
      let base := freeValue (((rows.take (atPosition rows out).row).flatMap
        (fun r => based r.1 r.2)))
      let around := base * freeValue (based r.1 r.2) * base⁻¹
      prefixValue rows ret = around * (prefixValue rows out * edgeValue rows out) ∧
      prefixValue rows ret * edgeValue rows ret = around * prefixValue rows out := by
  let id := (atPosition rows out).row
  let m := atPosition rows out
  obtain ⟨r,member,occurs⟩ := mark_has_row rows out
  change (r,id) ∈ rows.zipIdx at member
  let run := markRun id .outwardStem r.1
  have inRun : m ∈ run := by
    change m ∈ markRow id r.1 r.2 at occurs
    change m.part = .outwardStem at outPart
    rcases List.mem_append.mp occurs with front | back
    · rcases List.mem_append.mp front with onStem | onCore
      · exact onStem
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp onCore
        rw [← eq] at outPart
        contradiction
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp back
      rw [← eq] at outPart
      contradiction
  obtain ⟨l,t,stemSplit⟩ := List.append_of_mem inRun
  obtain ⟨earlier,later,rowsSplit,baseRead⟩ := split_row_marks member
  have reading : marks rows = (earlier ++ l) ++ m ::
      (t ++ markRun id .core r.2 ++ (t.reverse.map Mark.returnMark) ++
        m.returnMark :: (l.reverse.map Mark.returnMark) ++ later) := by
    rw [rowsSplit, markRow]
    change earlier ++ (run ++ _ ++ run.reverse.map _) ++ later = _
    rw [stemSplit]
    simp [List.reverse_append,List.map_reverse,List.append_assoc]
  let preRet := (earlier ++ l) ++ m :: (t ++ markRun id .core r.2 ++ t.reverse.map Mark.returnMark)
  have readRet : marks rows = preRet ++ m.returnMark :: (l.reverse.map Mark.returnMark ++ later) := by
    rw [reading]
    simp only [preRet,List.append_assoc,List.cons_append]
  let y : Position rows := ⟨preRet.length,by rw [readRet]; simp⟩
  have readY : atPosition rows y = m.returnMark := by
    exact get_at_split readRet y.isLt
  have retY : ret = y := atPosition_coordinate_injective rows (by
    change (atPosition rows ret).coordinate = (atPosition rows y).coordinate
    rw [readY]
    exact Prod.ext sameRow.symm (Prod.ext retPart sameSlot.symm))
  refine ⟨r,member,?_⟩
  have left := prefix_at_mark out _ _ reading
  have right : prefixValue rows ret = freeValue (preRet.map Mark.letter) := by
    apply prefix_at_mark ret _ (l.reverse.map Mark.returnMark ++ later)
    rw [retY,readY]
    exact readRet
  have retLetter : forward rows ret = m.returnMark.letter := by
    unfold forward
    rw [retY,readY]
  have inv : freeValue [m.returnMark.letter] = (freeValue [m.letter])⁻¹ := rfl
  have coreRead : (markRun id .core r.2).map Mark.letter = r.2 := by
    simpa only [markRun,List.map_map,Function.comp_def] using (List.zipIdx_map_fst 0 r.2)
  have stemRead : r.1 = l.map Mark.letter ++ m.letter :: t.map Mark.letter := by
    have all : run.map Mark.letter = r.1 := by
      simpa only [run,markRun,List.map_map,Function.comp_def] using (List.zipIdx_map_fst 0 r.1)
    rw [stemSplit,List.map_append,List.map_cons] at all
    exact all.symm
  let base := freeValue (earlier.map Mark.letter)
  let leftStem := freeValue (l.map Mark.letter)
  let rightStem := freeValue (t.map Mark.letter)
  let letter := freeValue [m.letter]
  let core := freeValue r.2
  have leave : prefixValue rows out = base * leftStem := by
    simpa only [List.map_append,read_append,base,leftStem] using left
  have expanded : freeValue r.1 = leftStem * (letter * rightStem) := by rw [stemRead]; rfl
  have perimeter : freeValue (based r.1 r.2) =
      (leftStem * (letter * rightStem)) * core * (leftStem * (letter * rightStem))⁻¹ := by
    change freeValue r.1 * core * (freeValue r.1)⁻¹ = _
    rw [expanded]
  have comeBack : prefixValue rows ret =
      (base * leftStem) * (letter * (rightStem * core * rightStem⁻¹)) := by
    rw [right]
    simp only [preRet,List.map_append,List.map_cons,return_letters,coreRead]
    rfl
  have outEdge : edgeValue rows out = letter := rfl
  have retEdge : edgeValue rows ret = letter⁻¹ := by
    unfold edgeValue
    rw [retLetter]
    exact inv
  have fromRows : freeValue ((rows.take (atPosition rows out).row).flatMap (fun r => based r.1 r.2)) = base :=
    congrArg freeValue baseRead.symm
  dsimp only
  rw [fromRows,perimeter,leave,comeBack,outEdge,retEdge]
  constructor <;> group


/-- The prefix before a core letter reads the preceding rows, its
own stem, and exactly the characters before its recorded slot. -/
theorem core_prefix_readout {rows : Rows} (x : Position rows)
    (corePart : (atPosition rows x).part = .core) :
    ∃ r : Word × Word, (r,(atPosition rows x).row) ∈ rows.zipIdx ∧
      prefixValue rows x =
        freeValue (((rows.take (atPosition rows x).row).flatMap (fun r => based r.1 r.2))) *
          freeValue r.1 * freeValue (r.2.take (atPosition rows x).slot) := by
  let m := atPosition rows x
  let id := m.row
  obtain ⟨r,member,inRow⟩ := mark_has_row rows x
  change (r,id) ∈ rows.zipIdx at member
  change m.part = .core at corePart
  let run := markRun id .core r.2
  have inRun : m ∈ run := by
    change m ∈ markRow id r.1 r.2 at inRow
    rcases List.mem_append.mp inRow with front | back
    · rcases List.mem_append.mp front with out | inside
      · obtain ⟨_,_,read⟩ := List.mem_map.mp out
        rw [← read] at corePart
        contradiction
      · exact inside
    · obtain ⟨_,_,read⟩ := List.mem_map.mp back
      rw [← read] at corePart
      contradiction
  obtain ⟨earlier,later,layout,baseRead⟩ := split_row_marks member
  obtain ⟨pre,post,word⟩ := List.append_of_mem inRun
  have bound : pre.length < run.length := by rw [word]; simp
  have atIdx : run[pre.length] = m := get_at_split word bound
  have index : m.slot = pre.length := by
    have eq := congrArg Mark.slot atIdx
    simp only [run, markRun, List.getElem_map,List.getElem_zipIdx,Nat.zero_add] at eq
    exact eq.symm
  have early : pre = run.take m.slot := by rw [index,word,List.take_append_length]
  have letters (w : Word) (part : BoundaryPart) :
      (markRun id part w).map Mark.letter = w := by
    simpa only [markRun,List.map_map,Function.comp_def] using List.zipIdx_map_fst 0 w
  have beforeCore : pre.map Mark.letter = r.2.take m.slot := by
    rw [early,List.map_take,letters]
  have split : marks rows = (earlier ++ markRun id .outwardStem r.1 ++ pre) ++ m ::
      (post ++ (markRun id .outwardStem r.1).reverse.map Mark.returnMark ++ later) := by
    rw [layout,markRow,show markRun id .core r.2 = _ from word]
    simp only [List.append_assoc,List.cons_append]
  refine ⟨r,member,?_⟩
  rw [prefix_at_mark x _ _ split,List.map_append,List.map_append, letters, baseRead, beforeCore,
    read_append, read_append]

end AK3.SSeven.QfLongCurvatureSewing
