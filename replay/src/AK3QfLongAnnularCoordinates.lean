import AK3QfLongAnnularRows

namespace AK3.SSeven.QfLongAnnularCoordinates

open Equiv QfLongAnnularRows QfLongAnnularInput QfLongAnnularFactor
open QfLongCancellation QfLongCancellation.FirstReturn QfLongCurvatureSewing
open QfLongCurvatureFreeBoundary (Word)
open QfLongAnnularCertificate (Row rowSize factor exponent)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 26000

def rowBlock (f : Row) : Word := (rowWord f).reverse

/-- Index of the last letter of one syllable in the reversed literal row. -/
def turnOffset (f : Row) (j : ℕ) : ℕ :=
  ((QfLongAnnularData.digits[f.val]!.toList.reverse.take (j + 1)).sum) - 1

def originalSyllable (f : Row) (j : Fin (rowSize f)) : ℕ := rowSize f - 1 - j.val

def factorLetter (b : Bool) : Fin 2 := if b then 1 else 0

private def nextGap (f : Row) (j : Fin (rowSize f)) : ℕ :=
  exponent f (originalSyllable f (cyclicNext j))

private def BaseLaws (f : Row) : Prop :=
  0 < (rowBlock f).length ∧
  (∀ j : Fin (rowSize f), turnOffset f j < (rowBlock f).length) ∧
  Function.Injective (fun j : Fin (rowSize f) => turnOffset f j) ∧
  (∀ i : Fin (rowBlock f).length, literalTurn (rowBlock f) i ↔
    ∃ j : Fin (rowSize f), i.val = turnOffset f j) ∧
  (∀ j : Fin (rowSize f), (rowBlock f)[turnOffset f j]? =
    some (factorLetter (factor f (originalSyllable f j)),true)) ∧
  (∀ j : Fin (rowSize f),
    0 < nextGap f j ∧
    turnOffset f j + nextGap f j =
      (if j.val + 1 < rowSize f then 0 else (rowBlock f).length) +
        turnOffset f (cyclicNext j) ∧
    ∀ h : Fin (nextGap f j), 0 < h.val →
      ¬ ∃ k : Fin (rowSize f),
        (turnOffset f j + h.val) % (rowBlock f).length = turnOffset f k)

set_option maxHeartbeats 0 in
private theorem base_laws (f : Row) : BaseLaws f := by
  -- The finite check only concerns the fixed literal row blocks.
  unfold BaseLaws Function.Injective
  fin_cases f <;> decide +kernel

abbrev RowTurn (f : Row) (count : ℕ) := Fin count × Fin (rowSize f)

def rowTurnNext {f : Row} {count : ℕ} (x : RowTurn f count) : RowTurn f count :=
  (if x.2.val + 1 < rowSize f then x.1 else cyclicNext x.1, cyclicNext x.2)

def rawOffset (f : Row) {count : ℕ} (x : RowTurn f count) : ℕ :=
  (rowBlock f).length * x.1.val + turnOffset f x.2

private theorem rawOffset_bound (f : Row) {count : ℕ} (x : RowTurn f count) :
    rawOffset f x < (copies (rowBlock f) count).length := by
  have cut := (base_laws f).2.1 x.2
  have block := Nat.mul_le_mul_left (rowBlock f).length x.1.isLt
  rw [copies_length,Nat.mul_succ] at *
  unfold rawOffset
  omega

private theorem rawOffset_mod (f : Row) {count : ℕ} (x : RowTurn f count) :
    rawOffset f x % (rowBlock f).length = turnOffset f x.2 := by
  rw [rawOffset,Nat.mul_add_mod,Nat.mod_eq_of_lt ((base_laws f).2.1 x.2)]

private theorem rawOffset_div (f : Row) {count : ℕ} (x : RowTurn f count) :
    rawOffset f x / (rowBlock f).length = x.1.val := by
  have pos := (base_laws f).1
  rw [rawOffset, Nat.mul_add_div pos, Nat.div_eq_of_lt ((base_laws f).2.1 x.2),Nat.add_zero]

/-- Absolute reversed syllable occurrence coordinates, with all target
periods distinguished. -/
noncomputable def copyTurns (f : Row) (count : ℕ) :
    RowTurn f count ≃ LiteralTurns (copies (rowBlock f) count) := by
  let lay (x : RowTurn f count) : LiteralTurns (copies (rowBlock f) count) :=
    ⟨⟨rawOffset f x,rawOffset_bound f x⟩,
      (copies_turn_iff _ _ (base_laws f).1 _).mpr
        (((base_laws f).2.2.2.1 _).mpr ⟨x.2,rawOffset_mod f x⟩)⟩
  refine Equiv.ofBijective lay ⟨?_,?_⟩
  · intro x y eq
    have off := congrArg (fun t : LiteralTurns (copies (rowBlock f) count) => t.val.val) eq
    change rawOffset f x = rawOffset f y at off
    apply Prod.ext
    · apply Fin.ext
      rw [← rawOffset_div f x,← rawOffset_div f y,off]
    · apply (base_laws f).2.2.1
      change turnOffset f x.2 = turnOffset f y.2
      rw [← rawOffset_mod f x,← rawOffset_mod f y,off]
  · intro x
    have pos := (base_laws f).1
    obtain ⟨j,hj⟩ := ((base_laws f).2.2.2.1 _).mp
      ((copies_turn_iff _ _ pos x.val).mp x.property)
    have bound : x.val.val / (rowBlock f).length < count := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      simpa only [copies_length,Nat.mul_comm] using x.val.isLt
    refine ⟨(⟨x.val.val / (rowBlock f).length,bound⟩,j), Subtype.ext (Fin.ext ?_)⟩
    change (rowBlock f).length * (x.val.val / (rowBlock f).length) + turnOffset f j = x.val.val
    rw [← hj,Nat.add_comm]
    exact Nat.mod_add_div _ _

theorem copyTurns_read (f : Row) {count : ℕ} (x : RowTurn f count) :
    (copies (rowBlock f) count)[(copyTurns f count x).val] =
      (factorLetter (factor f (originalSyllable f x.2)),true) := by
  have read := copies_read (rowBlock f) count _ (rawOffset_bound f x)
  rw [rawOffset_mod f x, (base_laws f).2.2.2.2.1 x.2,
    List.getElem?_eq_getElem (rawOffset_bound f x), Option.some.injEq] at read
  exact read

private theorem rawOffset_next (f : Row) {count : ℕ} (x : RowTurn f count) :
    (rawOffset f x + nextGap f x.2) % (copies (rowBlock f) count).length =
      rawOffset f (rowTurnNext x) := by
  let size := (rowBlock f).length
  have seam := ((base_laws f).2.2.2.2.2 x.2).2.1
  by_cases inside : x.2.val + 1 < rowSize f
  · have next : (rowTurnNext x).1 = x.1 := by simp only [rowTurnNext,ite_eq_left inside]
    have eq : rawOffset f x + nextGap f x.2 = rawOffset f (rowTurnNext x) := by
      simp only [rawOffset,rowTurnNext,ite_eq_left inside,Nat.zero_add] at seam ⊢
      omega
    rw [eq,Nat.mod_eq_of_lt (rawOffset_bound f (rowTurnNext x))]
  · have step : rawOffset f x + nextGap f x.2 =
        size * (x.1.val + 1) + turnOffset f (cyclicNext x.2) := by
      simp only [rawOffset,ite_eq_right inside] at seam ⊢
      rw [show size = (rowBlock f).length from rfl,Nat.mul_succ]
      omega
    rw [step]
    by_cases last : x.1.val + 1 < count
    · have eq : size * (x.1.val + 1) + turnOffset f (cyclicNext x.2) =
          rawOffset f (rowTurnNext x) := by
        simp only [rawOffset,rowTurnNext,ite_eq_right inside,cyclicNext,Nat.mod_eq_of_lt last,size]
      rw [eq,Nat.mod_eq_of_lt (rawOffset_bound f (rowTurnNext x))]
    · have endWord : x.1.val + 1 = count := by have := x.1.isLt; omega
      rw [endWord,copies_length]
      change (size * count + turnOffset f (cyclicNext x.2)) % (size * count) = _
      have next : (cyclicNext x.1).val = 0 := by simp only [cyclicNext,endWord,Nat.mod_self]
      have lt := rawOffset_bound f (rowTurnNext x)
      have atStart : rawOffset f (rowTurnNext x) = turnOffset f (cyclicNext x.2) := by
        simp only [rawOffset,rowTurnNext,ite_eq_right inside,next,Nat.mul_zero,Nat.zero_add]
      rw [atStart,copies_length] at lt
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt lt,atStart]

private theorem no_turn_inside (f : Row) {count : ℕ} (x : RowTurn f count) (h : ℕ)
    (pos : 0 < h) (lt : h < nextGap f x.2) :
    ¬literalTurn (copies (rowBlock f) count) (advance (copyTurns f count x).val h) := by
  intro turn
  have localTurn := (copies_turn_iff _ _ (base_laws f).1 _).mp turn
  obtain ⟨j,found⟩ := ((base_laws f).2.2.2.1 _).mp localTurn
  change (rawOffset f x + h) % (copies (rowBlock f) count).length %
    (rowBlock f).length = turnOffset f j at found
  rw [copies_length,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),rawOffset,Nat.add_assoc,
    Nat.mul_add_mod] at found
  exact (((base_laws f).2.2.2.2.2 x.2).2.2 ⟨h,lt⟩ pos) ⟨j,found⟩

variable {p q : Word} {h : Qf} {s : Presentation p q h}

/-- Occurrence coordinates for one actual sewn boundary. Rotation on
factor turns runs forward in the reversed coordinates. -/
structure CertifiedRow (c : Chart s) (id : ℕ) (f : Row) (count : ℕ) where
  turn : RowTurn f count ≃ {x : c.FactorSite // rowOfTurn x = id}
  positiveLetters : ∀ x : Chart.CoreSite (s := s), rowOfLetter x = id → (forward s.rows x.val).2 = true
  reads : ∀ x, Chart.coreFactor (turn x).val.val = factorLetter (factor f (originalSyllable f x.2))
  moves : ∀ x, c.factorRotation (turn x).val = (turn (rowTurnNext x)).val
  gap : ∀ x, len (Chart.coreRotation (s := s)) (FactorSites.Changes c.factorWalk Chart.coreFactor) (turn x).val =
    exponent f (originalSyllable f (rowTurnNext x).2)

  /-- The literal ordering and the original letter at each turn. -/
  literal : ∃ slot : Fin (copies (rowBlock f) count).length ≃
      {x : Chart.CoreSite (s := s) // rowOfLetter x = id},
    (∀ j, forward s.rows (slot j).val.val = (copies (rowBlock f) count)[j]) ∧
    (∀ j, Chart.coreRotation (s := s) (slot j).val = (slot (cyclicNext j)).val) ∧
    (∀ x, (slot (copyTurns f count x).val).val = (turn x).val.val) ∧
    (∀ j, (atPosition s.rows (slot j).val.val).slot = (copies (rowBlock f) count).length - 1 - j.val)

private structure OrderedCore (c : Chart s) (id : ℕ) (l : Word) where
  slot : Fin l.length ≃ {x : Chart.CoreSite (s := s) // rowOfLetter x = id}
  reads : ∀ j, forward s.rows (slot j).val.val = l[j]
  moves : ∀ j, Chart.coreRotation (s := s) (slot j).val = (slot (cyclicNext j)).val
  originalIndex : ∀ j, (atPosition s.rows (slot j).val.val).slot = l.length - 1 - j.val

private theorem OrderedCore.track {c : Chart s} {id : ℕ} {l : Word}
    (order : OrderedCore c id l) (j : Fin l.length) (h : ℕ) :
    (Chart.coreRotation (s := s)^h) (order.slot j).val = (order.slot (advance j h)).val := by
  induction h with
  | zero => rw [pow_zero,Perm.one_apply,advance_zero]
  | succ h ih => rw [pow_succ',Perm.mul_apply,ih,order.moves,advance_succ]

private theorem OrderedCore.isTurn {c : Chart s} {id : ℕ} {l : Word}
    (order : OrderedCore c id l) (j : Fin l.length) :
    FactorSites.Changes c.factorWalk Chart.coreFactor (order.slot j).val ↔ literalTurn l j := by
  rw [c.factorSite_iff,order.moves]
  change (forward s.rows (order.slot (cyclicNext j)).val.val).1 ≠
    (forward s.rows (order.slot j).val.val).1 ↔ literalTurn l j
  rw [order.reads,order.reads]
  rfl

private noncomputable def OrderedCore.certify {c : Chart s} {id : ℕ}
    {f : Row} {count : ℕ} (order : OrderedCore c id (copies (rowBlock f) count)) :
    CertifiedRow c id f count := by
  let l := copies (rowBlock f) count
  let regroup : {y : {x : Chart.CoreSite (s := s) // rowOfLetter x = id} //
      FactorSites.Changes c.factorWalk Chart.coreFactor y.val} ≃
      {x : c.FactorSite // rowOfTurn x = id} :=
    ⟨fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,
     fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩,fun _ => rfl,fun _ => rfl⟩
  let each : LiteralTurns l ≃ {x : c.FactorSite // rowOfTurn x = id} :=
    (Equiv.subtypeEquiv order.slot (fun j => (order.isTurn j).symm)).trans regroup
  let turn := (copyTurns f count).trans each
  have arrived (x : RowTurn f count) :
      (Chart.coreRotation (s := s) ^ nextGap f x.2) (turn x).val.val =
        (turn (rowTurnNext x)).val.val := by
    change (Chart.coreRotation (s := s) ^ nextGap f x.2) (order.slot (copyTurns f count x).val).val =
      (order.slot (copyTurns f count (rowTurnNext x)).val).val
    rw [order.track]
    congr 2
    exact Fin.ext (rawOffset_next f x)
  have first (x : RowTurn f count) :
      First (Chart.coreRotation (s := s)) (FactorSites.Changes c.factorWalk Chart.coreFactor)
        (turn x).val.val (nextGap f x.2) := by
    refine ⟨((base_laws f).2.2.2.2.2 x.2).1,?_,?_⟩
    · rw [arrived]
      exact (turn (rowTurnNext x)).val.property
    · intro h pos lt
      change ¬ FactorSites.Changes c.factorWalk Chart.coreFactor
        ((Chart.coreRotation (s := s)^h) (order.slot (copyTurns f count x).val).val)
      rw [order.track,order.isTurn]
      exact no_turn_inside f x h pos lt
  have gap (x : RowTurn f count) :
      len (Chart.coreRotation (s := s)) (FactorSites.Changes c.factorWalk Chart.coreFactor) (turn x).val =
        nextGap f x.2 := first_length_unique _ (len_spec _ _ _) (first x)
  have positive (w : Word) (h : ∀ a ∈ w, a.2 = true) (m : ℕ) :
      ∀ a ∈ copies w m, a.2 = true := by
    induction m with
    | zero => simp [copies]
    | succ m ih =>
      intro a ha
      rcases List.mem_append.mp ha with here | later
      · exact h a here
      · exact ih a later
  have basePositive (a : Fin 2 × Bool) (ha : a ∈ rowBlock f) : a.2 = true := by
    rw [rowBlock,List.mem_reverse,rowWord,expand] at ha
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp ha
    have eq := List.eq_of_mem_replicate hd
    exact congrArg Prod.snd eq
  refine ⟨turn,?_,?_,?_,gap,⟨order.slot,order.reads,order.moves,fun _ => rfl,order.originalIndex⟩⟩
  · intro x same
    obtain ⟨j,eq⟩ := order.slot.surjective ⟨x,same⟩
    have actual : (order.slot j).val = x := congrArg Subtype.val eq
    rw [← actual,order.reads]
    exact positive _ basePositive count _ (List.getElem_mem j.isLt)
  · intro x
    change (forward s.rows (order.slot (copyTurns f count x).val).val.val).1 = _
    rw [order.reads,copyTurns_read]
  · intro x
    apply Subtype.ext
    change (prune (Chart.coreRotation (s := s)) _ (turn x).val).val = _
    rw [prune_spec,gap]
    exact arrived x

theorem certified {c : Chart s} {w : Word} {id : ℕ}
    (order : LiteralBoundaryOrder s.sewn w id) (f : Row) (count : ℕ)
    (eq : w.reverse = copies (rowBlock f) count) : Nonempty (CertifiedRow c id f count) := by
  have literal : OrderedCore c id w.reverse := by
    refine ⟨order.slot,order.reads,order.moves,?_⟩
    intro j
    exact (order.originalIndex j).trans (congrArg (fun n => n - 1 - j.val) (show w.reverse.length = w.length from List.length_reverse).symm)
  exact ⟨(eq ▸ literal : OrderedCore c id (copies (rowBlock f) count)).certify⟩

private theorem copies_replicate (w : Word) (n : ℕ) :
    copies w n = (List.replicate n w).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [copies,List.replicate_succ,List.flatten_cons,ih]

theorem power_copies (a : ℤ) :
    (powerWord a).reverse = copies (rowBlock (powerRow a)) a.natAbs := by
  rw [powerWord,List.reverse_flatten,List.map_replicate,List.reverse_replicate,copies_replicate,rowBlock]

theorem certified_centralizer {h : Qf} {s : Presentation (rowWord 14) (rowWord 15) h}
    (c : Chart s) :
    Nonempty (CertifiedRow c 0 14 1) ∧ Nonempty (CertifiedRow c 1 15 1) := by
  have first : (s.rows.map Prod.snd)[0]? = some (rowWord 14) := by rw [s.core_words]; rfl
  have second : (s.rows.map Prod.snd)[1]? = some (rowWord 15) := by rw [s.core_words]; rfl
  obtain ⟨a⟩ := literal_order_of_read 0 _ first
  obtain ⟨b⟩ := literal_order_of_read 1 _ second
  exact ⟨certified a 14 1 (by simp [copies,rowBlock]),certified b 15 1 (by simp [copies,rowBlock])⟩

theorem certified_comparison (a : ℤ) {h : Qf} {s : Presentation (powerWord a) (rowWord 16) h}
    (c : Chart s) :
    Nonempty (CertifiedRow c 0 (powerRow a) a.natAbs) ∧ Nonempty (CertifiedRow c 1 16 1) := by
  have first : (s.rows.map Prod.snd)[0]? = some (powerWord a) := by rw [s.core_words]; rfl
  have second : (s.rows.map Prod.snd)[1]? = some (rowWord 16) := by rw [s.core_words]; rfl
  obtain ⟨left⟩ := literal_order_of_read 0 _ first
  obtain ⟨right⟩ := literal_order_of_read 1 _ second
  exact ⟨certified left _ _ (power_copies a),certified right 16 1 (by simp [copies,rowBlock])⟩

theorem certified_marked (c : Chart s) (id : Fin s.faces.length) :
    Nonempty (CertifiedRow c (id.val + 2) (markRow s.faces[id].2) 1) := by
  have found : (s.rows.map Prod.snd)[id.val + 2]? = some (markedWord s.faces[id].2) := by
    rw [s.core_words]
    simp only [List.getElem?_cons_succ,List.getElem?_append_left
      (show id.val < (s.faces.map (fun f => markedWord f.2)).length by simp),
      List.getElem?_map,List.getElem?_eq_getElem id.isLt,Option.map_some,Fin.getElem_fin]
  obtain ⟨order⟩ := literal_order_of_read _ _ found
  exact certified order _ 1 (by simp [copies,rowBlock,markedWord])

def boundaryProfile (s : Presentation p q h) (first second : Row × ℕ)
    (i : Fin (s.faces.length+2)) : Row × ℕ :=
  if zero : i.val = 0 then first else if one : i.val = 1 then second else
    (markRow (s.faces[i.val-2]'(by have := i.isLt; omega)).2,1)

theorem certified_profile (c : Chart s) (first second : Row × ℕ)
    (a : Nonempty (CertifiedRow c 0 first.1 first.2))
    (b : Nonempty (CertifiedRow c 1 second.1 second.2))
    (i : Fin (s.faces.length+2)) :
    Nonempty (CertifiedRow c i.val (boundaryProfile s first second i).1
      (boundaryProfile s first second i).2) := by
  by_cases zero : i.val = 0
  · simpa [boundaryProfile,zero] using a
  by_cases one : i.val = 1
  · simpa [boundaryProfile,zero,one] using b
  let j : Fin s.faces.length := ⟨i.val-2,by have := i.isLt; omega⟩
  have idx : j.val+2 = i.val := by dsimp [j]; omega
  have marked := certified_marked c j
  rw [idx] at marked
  simpa [boundaryProfile,zero,one,j] using marked

noncomputable def profileRow (c : Chart s) (first second : Row × ℕ)
    (a : Nonempty (CertifiedRow c 0 first.1 first.2))
    (b : Nonempty (CertifiedRow c 1 second.1 second.2)) (i : Fin (s.faces.length+2)) :
    CertifiedRow c i.val (boundaryProfile s first second i).1
      (boundaryProfile s first second i).2 :=
  Classical.choice (certified_profile c first second a b i)

/-- All factor sites are covered exactly once by their boundary,
period, and phase. This is the occurrence ledger before suppression. -/
noncomputable def factorCoordinates (c : Chart s) (first second : Row × ℕ)
    (a : Nonempty (CertifiedRow c 0 first.1 first.2))
    (b : Nonempty (CertifiedRow c 1 second.1 second.2)) :
    (Σ i : Fin (s.faces.length+2), RowTurn (boundaryProfile s first second i).1
      (boundaryProfile s first second i).2) ≃ c.FactorSite := by
  let atRow := profileRow c first second a b
  let f (x : Σ i, RowTurn (boundaryProfile s first second i).1
      (boundaryProfile s first second i).2) := ((atRow x.1).turn x.2).val
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have left : rowOfTurn (f ⟨i,x⟩) = i.val := ((atRow i).turn x).property
    have right : rowOfTurn (f ⟨j,y⟩) = j.val := ((atRow j).turn y).property
    have same : i = j := Fin.ext (left.symm.trans ((congrArg rowOfTurn eq).trans right))
    subst j
    exact congrArg (Sigma.mk i) ((atRow i).turn.injective (Subtype.ext eq))
  · intro x
    let i : Fin (s.faces.length+2) := ⟨rowOfTurn x,rowOfTurn_lt c x⟩
    obtain ⟨y,eq⟩ := (atRow i).turn.surjective ⟨x,rfl⟩
    exact ⟨⟨i,y⟩,congrArg Subtype.val eq⟩

structure BoundaryData (c : Chart s) where
  pBoth : BothFactors p
  qAllowed : q = [] ∨ BothFactors q
  first : Row × ℕ
  second : Row × ℕ
  firstRow : Nonempty (CertifiedRow c 0 first.1 first.2)
  secondRow : Nonempty (CertifiedRow c 1 second.1 second.2)

namespace BoundaryData

def centralizer {h : Qf} {s : Presentation (rowWord 14) (rowWord 15) h}
    (c : Chart s) : BoundaryData c :=
  ⟨rowWord_both _,.inr (rowWord_both _),(14,1),(15,1),
    (certified_centralizer c).1,(certified_centralizer c).2⟩

def comparison (a : ℤ) (nonzero : a ≠ 0) {h : Qf}
    {s : Presentation (powerWord a) (rowWord 16) h} (c : Chart s) : BoundaryData c :=
  ⟨powerWord_both nonzero,.inr (rowWord_both _),(powerRow a,a.natAbs),(16,1),
    (certified_comparison a c).1,(certified_comparison a c).2⟩

/-- The disk is represented by a single comparison boundary and an
empty second row. Its zero copies contribute no literal positions. -/
def disk {h : Qf} {s : Presentation (rowWord 16) [] h} (c : Chart s) : BoundaryData c := by
  refine ⟨rowWord_both _,.inl rfl,(16,1),(14,0),?_,?_⟩
  · obtain ⟨order⟩ := literal_order_of_read (s := s) 0 (rowWord 16) (by rw [s.core_words]; rfl)
    exact certified order 16 1 (by simp [copies,rowBlock])
  · obtain ⟨order⟩ := literal_order_of_read (s := s) 1 [] (by rw [s.core_words]; rfl)
    exact certified order 14 0 rfl

variable {c : Chart s} (d : BoundaryData c)

noncomputable def certifiedRow (i : Fin (s.faces.length+2)) :=
  profileRow c d.first d.second d.firstRow d.secondRow i

noncomputable def coordinates :=
  factorCoordinates c d.first d.second d.firstRow d.secondRow

theorem coordinates_apply (i : Fin (s.faces.length+2))
    (u : RowTurn (boundaryProfile s d.first d.second i).1 (boundaryProfile s d.first d.second i).2) :
    d.coordinates ⟨i,u⟩ = ((d.certifiedRow i).turn u).val := rfl

/-- The certificate row and the original syllable index of a turn. -/
noncomputable def turnCorner (x : c.FactorSite) : Row × ℕ :=
  let z := d.coordinates.symm x
  let f := (boundaryProfile s d.first d.second z.1).1
  (f,originalSyllable f z.2.2)

end BoundaryData

section Runs

variable (c : Chart s)

local notation "rot" => Chart.coreRotation (s := s)
local notation "keep" => FactorSites.Changes c.factorWalk Chart.coreFactor

noncomputable abbrev runLength (x : c.FactorSite) : ℕ := len rot keep x

/-- The letters after a turn through the next turn, in the same
literal occurrence. -/
noncomputable def runLetter (x : c.FactorSite) (i : Fin (runLength c x)) :
    Chart.CoreSite (s := s) :=
  (rot^(i.val+1)) x.val

private theorem orbit_runLetter (x : c.FactorSite) (i : Fin (runLength c x)) :
    orbitRep rot (runLetter c x i) = orbitRep rot x.val :=
  (Quotient.sound (show Perm.SameCycle rot x.val (runLetter c x i) from
    ⟨((i.val+1 : ℕ) : ℤ),by rw [zpow_natCast]; rfl⟩)).symm

theorem runInvariant {R : Type} (value : Chart.CoreSite (s := s) → R)
    (step : ∀ z, Chart.coreFactor (rot z) = Chart.coreFactor z → value (rot z) = value z)
    (x : c.FactorSite) (i : Fin (runLength c x)) :
    value (runLetter c x i) = value (c.factorRotation x).val := by
  let m := runLength c x
  have first := len_spec rot keep x
  have constant (j : ℕ) (pos : 0 < j) (within : j ≤ m) :
      value ((rot^j) x.val) = value (rot x.val) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases firstStep : j = 0
      · subst j; simp
      · have before : j < len rot keep x := Nat.lt_of_succ_le within
        have noTurn := first.2.2 j (Nat.pos_of_ne_zero firstStep) before
        have same := not_not.mp (fun neq => noTurn ((c.factorSite_iff _).mpr neq))
        rw [pow_succ',Perm.mul_apply,step _ same]
        exact ih (Nat.pos_of_ne_zero firstStep) (Nat.le_of_lt before)
  rw [show (c.factorRotation x).val = (rot^m) x.val from prune_spec _ _ _]
  exact (constant (i.val+1) (by omega) (Nat.succ_le_of_lt i.isLt)).trans
    ((constant m first.1 le_rfl).symm)

theorem runFactor (x : c.FactorSite) (i : Fin (runLength c x)) :
    Chart.coreFactor (runLetter c x i) = Chart.coreFactor (c.factorRotation x).val :=
  runInvariant c Chart.coreFactor (fun _ equal => equal) x i

theorem runRegion (x : c.FactorSite) (i : Fin (runLength c x)) :
    c.regionAt (runLetter c x i) = c.regionAt (c.factorRotation x).val :=
  runInvariant c c.regionAt c.step_same_region x i

noncomputable def runCharge (g : Fin 2) (x : c.FactorSite) : ZMod 5 :=
  ∑ i : Fin (runLength c x), letterCharge g (forward s.rows (runLetter c x i).val)

end Runs

/-- A run contributes its actual certificate exponent in its own factor
and zero in the other. This also holds across the join of two copies. -/
theorem CertifiedRow.run_charge {c : Chart s} {id : ℕ} {f : Row} {m : ℕ}
    (row : CertifiedRow c id f m) (g : Fin 2) (x : RowTurn f m) :
    runCharge c g (row.turn x).val =
      if factorLetter (factor f (originalSyllable f (rowTurnNext x).2)) = g
      then (exponent f (originalSyllable f (rowTurnNext x).2) : ZMod 5) else 0 := by
  let u := (row.turn x).val
  let f' := factorLetter (factor f (originalSyllable f (rowTurnNext x).2))
  have sign (i : Fin (runLength c u)) : (forward s.rows (runLetter c u i).val).2 = true := by
    apply row.positiveLetters
    exact ((orbit_same_row u.val (runLetter c u i)).mp (orbit_runLetter c u i)).trans
      (row.turn x).property
  have color (i : Fin (runLength c u)) : (forward s.rows (runLetter c u i).val).1 = f' := by
    change Chart.coreFactor (runLetter c u i) = f'
    rw [runFactor,show c.factorRotation u = (row.turn (rowTurnNext x)).val from row.moves x]
    exact row.reads _
  have letter (i : Fin (runLength c u)) : forward s.rows (runLetter c u i).val = (f',true) :=
    Prod.ext (color i) (sign i)
  change (∑ i : Fin (runLength c u), letterCharge g (forward s.rows (runLetter c u i).val)) =
    if f' = g then (exponent f (originalSyllable f (rowTurnNext x).2) : ZMod 5) else 0
  simp only [letter,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  by_cases eq : f' = g
  · have gap : runLength c u = exponent f (originalSyllable f (rowTurnNext x).2) := row.gap x
    simp [letterCharge,eq,gap]
  · simp [letterCharge,eq]

#print axioms copyTurns
#print axioms certified
#print axioms certified_centralizer
#print axioms certified_comparison
#print axioms certified_marked
#print axioms CertifiedRow.run_charge

end AK3.SSeven.QfLongAnnularCoordinates
