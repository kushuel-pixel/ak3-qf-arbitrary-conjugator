import AK3QfLongAnnularFactor
import AK3QfLongCurvatureWordRotation
import AK3QfLongCancellationFactorOrbits

namespace AK3.SSeven.QfLongAnnularRows

open Equiv QfLongAnnularInput QfLongAnnularFactor QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureFreeBoundary (Word)
open QfLongCurvatureSewing

set_option autoImplicit false
set_option maxRecDepth 20000

variable {p q : Word} {h : Qf} {s : Presentation p q h}

def rowOfLetter (x : Chart.CoreSite (s := s)) : ℕ := (atPosition s.rows x.val).row

def rowOfTurn {c : Chart s} (x : c.FactorSite) : ℕ := rowOfLetter x.val

theorem literal_order (r : Word × Word) (id : ℕ) (member : (r,id) ∈ s.rows.zipIdx) :
    Nonempty (LiteralBoundaryOrder s.sewn r.2 id) :=
  s.sewn.literal_order r id member (s.stems_nonempty (List.fst_mem_of_mem_zipIdx member))

theorem row_orbit (r : Word × Word) (id : ℕ)
    (member : (r,id) ∈ s.rows.zipIdx) (positive : r.2 ≠ []) :
    ∃ o : Orbits (Chart.coreRotation (s := s)),
      (∀ x : Chart.CoreSite (s := s), orbitRep Chart.coreRotation x = o ↔ rowOfLetter x = id) ∧
      (∀ x : Chart.CoreSite (s := s), orbitRep Chart.coreRotation x = o → forward s.rows x.val ∈ r.2) ∧
      (∀ letter ∈ r.2, ∃ x : Chart.CoreSite (s := s),
        orbitRep Chart.coreRotation x = o ∧ forward s.rows x.val = letter) :=
  s.sewn.row_orbit r id member (s.stems_nonempty (List.fst_mem_of_mem_zipIdx member)) positive

theorem orbit_same_row (x y : Chart.CoreSite (s := s)) :
    orbitRep Chart.coreRotation y = orbitRep Chart.coreRotation x ↔ rowOfLetter y = rowOfLetter x := by
  obtain ⟨r,member,_⟩ := mark_has_row s.rows x.val
  obtain ⟨sites⟩ := row_sites s.rows r (rowOfLetter x) member
  have mem := (sites.core_complete member x.val).mpr ⟨rfl,(coreSites_iff _ _).mp x.property⟩
  have positive : r.2 ≠ [] := by
    have read := List.mem_map_of_mem (f := forward s.rows) mem
    rw [sites.core_letters,List.mem_reverse] at read
    exact List.ne_nil_of_mem read
  obtain ⟨o,owner,_,_⟩ := row_orbit (s := s) r (rowOfLetter x) member positive
  rw [(owner x).mpr rfl]
  exact owner y

theorem factor_same_row (c : Chart s) (x y : c.FactorSite) :
    c.factorRotation.SameCycle x y ↔ rowOfTurn y = rowOfTurn x := by
  rw [show c.factorRotation.SameCycle x y ↔ Chart.coreRotation.SameCycle x.val y.val from
    project_same Chart.coreRotation _ x y]
  change _ ↔ rowOfLetter y.val = rowOfLetter x.val
  rw [← orbit_same_row x.val y.val]
  exact ⟨fun hc => Quotient.sound hc.symm, fun hc =>
    (show Chart.coreRotation.SameCycle y.val x.val from Quotient.exact hc).symm⟩

theorem turn_iff (c : Chart s) {w : Word} {id : ℕ}
    (order : LiteralBoundaryOrder s.sewn w id) (j : Fin w.reverse.length) :
    FactorSites.Changes c.factorWalk Chart.coreFactor (order.slot j).val ↔ literalTurn w.reverse j := by
  rw [c.factorSite_iff, show Chart.coreRotation (order.slot j).val =
    (order.slot (cyclicNext j)).val from order.moves j]
  change (forward s.rows (order.slot (cyclicNext j)).val.val).1 ≠
    (forward s.rows (order.slot j).val.val).1 ↔ _
  rw [order.reads,order.reads]
  rfl

/-- Literal turns and factor-change positions correspond as occurrences,
even when the literal boundary repeats a period. -/
noncomputable def turns (c : Chart s) {w : Word} {id : ℕ}
    (order : LiteralBoundaryOrder s.sewn w id) :
    LiteralTurns w.reverse ≃ {x : c.FactorSite // rowOfTurn x = id} := by
  let f (j : LiteralTurns w.reverse) : {x : c.FactorSite // rowOfTurn x = id} :=
    ⟨⟨(order.slot j.val).val,(turn_iff c order j.val).mpr j.property⟩,(order.slot j.val).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    apply Subtype.ext
    apply order.slot.injective
    exact Subtype.ext (congrArg (fun x : {x : c.FactorSite // rowOfTurn x = id} => x.val.val) eq)
  · intro x
    obtain ⟨j,hit⟩ := order.slot.surjective ⟨x.val.val,x.property⟩
    have hx : (order.slot j).val = x.val.val := congrArg Subtype.val hit
    exact ⟨⟨j,(turn_iff c order j).mp (hx.symm ▸ x.val.property)⟩,Subtype.ext (Subtype.ext hx)⟩

def BothFactors (w : Word) : Prop := (0,true) ∈ w ∧ (1,true) ∈ w

theorem rowWord_both : ∀ f : QfLongAnnularCertificate.Row, BothFactors (rowWord f) := by
  unfold BothFactors
  decide +kernel

theorem powerWord_both {a : ℤ} (nonzero : a ≠ 0) : BothFactors (powerWord a) := by
  unfold powerWord
  have positive := Int.natAbs_pos.mpr nonzero
  cases n : a.natAbs with
  | zero => omega
  | succ m =>
    simp only [List.replicate_succ,List.flatten_cons,BothFactors,List.mem_append]
    exact ⟨Or.inl (rowWord_both _).1,Or.inl (rowWord_both _).2⟩

private def originalWords (s : Presentation p q h) : List Word :=
  p :: q :: s.faces.map (fun f => markedWord f.2)

private def auxWords (s : Presentation p q h) : List Word :=
  s.auxiliary.map (fun f => fifthWord f.2)

private theorem core_words (s : Presentation p q h) :
    s.rows.map Prod.snd = originalWords s ++ auxWords s := s.core_words

theorem length_rows (s : Presentation p q h) :
    s.rows.length = s.faces.length + 2 + s.auxiliary.length := by
  have len := congrArg List.length (core_words s)
  simp only [originalWords,auxWords,List.length_map,List.length_append,List.length_cons] at len
  omega

private theorem indexed_row (s : Presentation p q h) {j : ℕ} (lt : j < s.rows.length) :
    (s.rows[j],j) ∈ s.rows.zipIdx := by
  have ld : j < s.rows.zipIdx.length := by simpa using lt
  simpa only [List.getElem_zipIdx,Nat.zero_add] using List.getElem_mem (l := s.rows.zipIdx) ld

theorem literal_order_of_read (id : ℕ) (w : Word)
    (found : (s.rows.map Prod.snd)[id]? = some w) :
    Nonempty (LiteralBoundaryOrder s.sewn w id) := by
  have bound : id < (s.rows.map Prod.snd).length := List.getElem?_eq_some_iff.mp found |>.choose
  have inRows : id < s.rows.length := by simpa only [List.length_map] using bound
  let r := s.rows[id]
  rw [List.getElem?_map,List.getElem?_eq_getElem inRows,Option.map_some] at found
  rw [← Option.some.inj found]
  exact literal_order r id (indexed_row s inRows)

private noncomputable def orbitRow (s : Presentation p q h) : Orbits (Chart.coreRotation (s := s)) → ℕ :=
  Quotient.lift rowOfLetter (fun a b same => (orbit_same_row (s := s) b a).mp (Quotient.sound same))

private theorem orbitRow_injective : Function.Injective (orbitRow s) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h x =>
    induction y using Quotient.inductionOn with
    | h y => exact (orbit_same_row y x).mpr

private theorem orbitRow_bound (o : Orbits (Chart.coreRotation (s := s))) :
    orbitRow s o < s.rows.length := by
  induction o using Quotient.inductionOn with
  | h x =>
    obtain ⟨r,mem,_⟩ := mark_has_row s.rows x.val
    exact (List.mem_zipIdx' mem).1

theorem auxiliary_read (j : Fin s.auxiliary.length) :
    (s.rows.map Prod.snd)[s.faces.length + 2 + j.val]? = some (fifthWord s.auxiliary[j].2) := by
  rw [core_words]
  let id := s.faces.length + 2 + j.val
  change (originalWords s ++ auxWords s)[id]? = _
  have ge : (originalWords s).length ≤ id := by simp [id,originalWords]
  have off : id - (originalWords s).length = j.val := by simp [id,originalWords]
  rw [List.getElem?_append_right ge,off]
  simp only [auxWords,List.getElem?_map,List.getElem?_eq_getElem j.isLt,Option.map_some,Fin.getElem_fin]

theorem auxiliary_monochrome (j : Fin s.auxiliary.length) :
    ∃ o : Orbits (Chart.coreRotation (s := s)),
      (∀ x : Chart.CoreSite (s := s), orbitRep Chart.coreRotation x = o ↔
        rowOfLetter x = s.faces.length + 2 + j.val) ∧
      FactorSites.Monochrome Chart.coreRotation Chart.coreFactor o := by
  let id := s.faces.length + 2 + j.val
  have lt : id < s.rows.length := by rw [length_rows]; exact Nat.add_lt_add_left j.isLt _
  let r := s.rows[id]
  have atPos := auxiliary_read j
  change (s.rows.map Prod.snd)[id]? = _ at atPos
  have read : r.2 = fifthWord s.auxiliary[j].2 := by
    rw [List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some] at atPos
    exact Option.some.inj atPos
  obtain ⟨o,owner,letters,_⟩ := row_orbit (s := s) r id (indexed_row s lt) (by simp [read,fifthWord])
  refine ⟨o,owner,?_⟩
  intro x y hx hy
  have lx := letters x hx
  have ly := letters y hy
  rw [read,fifthWord] at lx ly
  exact congrArg Prod.fst ((List.mem_replicate.mp lx).2.trans (List.mem_replicate.mp ly).2.symm)

theorem rowOfTurn_lt (c : Chart s) (x : c.FactorSite) :
    rowOfTurn x < s.faces.length + 2 := by
  by_contra! beyond
  have bound := orbitRow_bound (s := s) (orbitRep Chart.coreRotation x.val)
  change rowOfTurn x < s.rows.length at bound
  rw [length_rows s] at bound
  let j : Fin s.auxiliary.length := ⟨rowOfTurn x - (s.faces.length+2),by omega⟩
  obtain ⟨o, owner, mono⟩ := auxiliary_monochrome (s := s) j
  have id : rowOfTurn x = s.faces.length + 2 + j.val := by dsimp [j]; omega
  have here := (owner x.val).mpr id
  have next := (orbit_step Chart.coreRotation x.val).symm.trans here
  exact ((c.factorSite_iff x.val).mp x.property) (mono _ _ next here)

private abbrev ActiveRows (s : Presentation p q h) :=
  {i : Fin (s.faces.length + 2) // i.val ≠ 1 ∨ q ≠ []}

private theorem core_not_empty_second (x : Chart.CoreSite (s := s)) (empty : q = []) :
    rowOfLetter x ≠ 1 := by
  intro row
  have read : (s.rows.map Prod.snd)[1]? = some ([] : Word) := by
    rw [s.core_words]
    exact congrArg some empty
  obtain ⟨order⟩ := literal_order_of_read 1 [] read
  obtain ⟨j,_⟩ := order.slot.surjective ⟨x,row⟩
  exact Fin.elim0 j

private theorem original_orbit (pBoth : BothFactors p) (qAllowed : q = [] ∨ BothFactors q)
    (i : ActiveRows s) :
    ∃ o : Orbits (Chart.coreRotation (s := s)),
      (∀ x : Chart.CoreSite (s := s), orbitRep Chart.coreRotation x = o ↔ rowOfLetter x = i.val.val) ∧
      ¬ FactorSites.Monochrome Chart.coreRotation Chart.coreFactor o := by
  let j := i.val.val
  have jlt : j < s.rows.length := by have := i.val.isLt; rw [length_rows s]; omega
  let r := s.rows[j]
  have book : (originalWords s)[j]? = some r.2 := by
    have pair := congrArg (fun w : List Word => w[j]?) (core_words s)
    have bound : j < (originalWords s).length := by
      simpa only [j,originalWords,List.length_cons,List.length_map] using
        (show j < s.faces.length + 1 + 1 by have := i.val.isLt; omega)
    rw [List.getElem?_map,List.getElem?_eq_getElem jlt,Option.map_some,
      List.getElem?_append_left bound] at pair
    exact pair.symm
  have colors : BothFactors r.2 := by
    have live := i.property
    change j ≠ 1 ∨ q ≠ [] at live
    cases hit : j with
    | zero =>
      rw [hit] at book
      exact Option.some.inj book ▸ pBoth
    | succ k =>
      cases k with
      | zero =>
        have positive : q ≠ [] := live.resolve_left (by simp [hit])
        obtain both := qAllowed.resolve_left positive
        rw [hit] at book
        exact Option.some.inj book ▸ both
      | succ k =>
        have lt : k < s.faces.length := by have := i.val.isLt; omega
        rw [hit] at book
        simp only [originalWords,List.getElem?_cons_succ,List.getElem?_map,
          List.getElem?_eq_getElem lt,Option.map_some,Option.some.injEq] at book
        exact book ▸ rowWord_both _
  obtain ⟨o,own,_,hasLetter⟩ := row_orbit (s := s) r j (indexed_row s jlt) (List.ne_nil_of_mem colors.1)
  obtain ⟨x,hx,ex⟩ := hasLetter _ colors.1
  obtain ⟨y,hy,ey⟩ := hasLetter _ colors.2
  refine ⟨o,own,fun constant => ?_⟩
  have same := constant x y hx hy
  change (forward s.rows x.val).1 = (forward s.rows y.val).1 at same
  rw [ex,ey] at same
  exact (by decide : (0 : Fin 2) ≠ 1) same

theorem hits_iff_original (c : Chart s) (pBoth : BothFactors p) (qAllowed : q = [] ∨ BothFactors q)
    (x : Chart.CoreSite (s := s)) :
    Hits Chart.coreRotation (FactorSites.Changes c.factorWalk Chart.coreFactor)
      (orbitRep Chart.coreRotation x) ↔ rowOfLetter x < s.faces.length + 2 := by
  constructor
  · rintro ⟨y,eq⟩
    have row := (orbit_same_row x y.val).mp eq
    exact row ▸ rowOfTurn_lt c y
  · intro below
    let i : ActiveRows s := ⟨⟨rowOfLetter x,below⟩,by
      by_cases blank : q = []
      · exact Or.inl (core_not_empty_second x blank)
      · exact Or.inr blank⟩
    obtain ⟨o,own,retained⟩ := original_orbit (s := s) pBoth qAllowed i
    rw [(own x).mpr rfl]
    exact not_not.mp (fun missing => retained
      ((FactorSites.missing_iff_monochrome _ _ _ c.coreMate_factor o).mp missing))

/-- The factor chart retains the first boundary, the second when it is
nonempty, and every marked relator occurrence. -/
private noncomputable def activeFactorRows (c : Chart s) (pBoth : BothFactors p)
    (qAllowed : q = [] ∨ BothFactors q) : Orbits c.factorRotation ≃ ActiveRows s := by
  classical
  let Retained := {o : Orbits (Chart.coreRotation (s := s)) //
    ¬ FactorSites.Monochrome Chart.coreRotation Chart.coreFactor o}
  let id (o : Retained) : Fin (s.faces.length + 2) := ⟨orbitRow s o.val,by
    by_contra! beyond
    have upper := orbitRow_bound o.val
    rw [length_rows s] at upper
    let j : Fin s.auxiliary.length := ⟨orbitRow s o.val - (s.faces.length + 2),by omega⟩
    obtain ⟨aux,owner,mono⟩ := auxiliary_monochrome (s := s) j
    have eq : orbitRow s o.val = s.faces.length + 2 + j.val := by dsimp [j]; omega
    obtain ⟨x,hx⟩ := Quotient.exists_rep o.val
    have row : rowOfLetter x = s.faces.length + 2 + j.val := (congrArg (orbitRow s) hx).trans eq
    have same := hx.symm.trans ((owner x).mpr row)
    apply o.property
    rw [same]
    exact mono⟩
  let ix (o : Retained) : ActiveRows s := ⟨id o,by
    by_cases blank : q = []
    · left
      obtain ⟨x,eq⟩ := Quotient.exists_rep o.val
      exact fun one => core_not_empty_second x blank ((congrArg (orbitRow s) eq).trans one)
    · exact Or.inr blank⟩
  have injective : Function.Injective ix := fun _ _ eq =>
    Subtype.ext (orbitRow_injective (congrArg (fun z : ActiveRows s => z.val.val) eq))
  have surjective : Function.Surjective ix := by
    intro i
    obtain ⟨o,own,kept⟩ := original_orbit (s := s) pBoth qAllowed i
    obtain ⟨x,hx⟩ := Quotient.exists_rep o
    refine ⟨⟨o,kept⟩,Subtype.ext (Fin.ext ?_)⟩
    change orbitRow s o = i.val.val
    rw [← hx]
    exact (own x).mp hx
  exact (FactorSites.chartVertexEquiv _ _ _ c.coreMate_factor).trans (Equiv.ofBijective ix ⟨injective,surjective⟩)

theorem factor_site_nonempty (c : Chart s) (pBoth : BothFactors p)
    (qAllowed : q = [] ∨ BothFactors q) : Nonempty c.FactorSite := by
  let i : ActiveRows s := ⟨⟨0,by omega⟩,.inl (by change 0 ≠ 1; decide)⟩
  obtain ⟨o,_⟩ := (activeFactorRows c pBoth qAllowed).surjective i
  obtain ⟨x,_⟩ := Quotient.exists_rep o
  exact ⟨x⟩

noncomputable def factorRows (c : Chart s) (pBoth : BothFactors p) (qBoth : BothFactors q) :
    Orbits c.factorRotation ≃ Fin (s.faces.length + 2) :=
  (activeFactorRows c pBoth (.inr qBoth)).trans
    ⟨Subtype.val, fun i => ⟨i,.inr (List.ne_nil_of_mem qBoth.1)⟩, fun _ => rfl, fun _ => rfl⟩

/-- An empty second boundary has no factor vertices. The disk therefore
has exactly one fewer boundary vertex than the annular chart. -/
theorem factor_vertex_count_disk (c : Chart s) (pBoth : BothFactors p) (empty : q = []) :
    Nat.card (Orbits c.factorRotation) = s.faces.length + 1 := by
  rw [Nat.card_congr (activeFactorRows c pBoth (.inl empty))]
  let other := {i : Fin (s.faces.length+2) // ¬ (i.val ≠ 1 ∨ q ≠ [])}
  let one : other := ⟨⟨1,by omega⟩,by simp [empty]⟩
  let : Unique other :=
    ⟨⟨one⟩,fun x => Subtype.ext (Fin.ext (not_not.mp (fun ne => x.property (.inl ne))))⟩
  have split := Nat.card_congr (Equiv.sumCompl (fun i : Fin (s.faces.length+2) => i.val ≠ 1 ∨ q ≠ []))
  rw [Nat.card_sum,Nat.card_fin] at split
  change Nat.card (ActiveRows s) + Nat.card other = _ at split
  rw [show Nat.card other = 1 from Nat.card_unique] at split
  omega

theorem factor_vertex_count (c : Chart s) (pBoth : BothFactors p) (qBoth : BothFactors q) :
    Nat.card (Orbits c.factorRotation) = s.faces.length + 2 :=
  (Nat.card_congr (factorRows c pBoth qBoth)).trans (Nat.card_fin _)

theorem factor_euler_relation (c : Chart s) (pBoth : BothFactors p) (qBoth : BothFactors q) :
    Nat.card (Orbits (QfLongCancellation.faces c.factorRotation c.factorPairs)) + s.faces.length + 2 =
      c.factorPairs.length + 2 * Nat.card (Components c.factorRotation c.factorPairs) := by
  have euler := c.factor_euler
  unfold eulerDefect deficit at euler
  rw [factor_vertex_count c pBoth qBoth] at euler
  unfold Components
  omega

#print axioms turns
#print axioms factor_vertex_count
#print axioms factor_euler_relation

end AK3.SSeven.QfLongAnnularRows
