import AK3QfLongAnnularCutPaths

namespace AK3.SSeven.QfLongAnnularSeamPaths

open Equiv QfLongAnnularInput QfLongAnnularFactor QfLongAnnularCoordinates
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureSewing
open QfLongCurvatureFreeBoundary (Word freeValue based padStem padStem_value)
set_option autoImplicit false
set_option maxRecDepth 26000

variable {p q : Word} {h : Qf}

private abbrev castPath := project.comp model

/-- Left multiplication by powers of the first distinguished boundary.
The second distinguished boundary is represented at the outer base point. -/
def BoundaryPowers {G : Type} [Group G] (a : G) : Setoid G where
  r x y := ∃ n : ℤ, x = a ^ n * y
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨n, eq⟩
      refine ⟨-n,?_⟩
      rw [eq, zpow_neg]
      group
    · rintro x y z ⟨m, left⟩ ⟨n, right⟩
      exact ⟨m+n,by rw [left,right,zpow_add,mul_assoc]⟩

private theorem projected_marked (i : Fin 14) : project (markedValue i) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i,rfl⟩)

private theorem projected_faces (fs : List (Ambient × Fin 14)) :
    project (facesValue markedValue fs) = 1 := by
  induction fs with
  | nil => exact map_one project
  | cons f fs ih =>
    change project (faceValue markedValue f * facesValue markedValue fs) = 1
    simp [map_mul, ih, faceValue, QfLongAnnularInput.conj, projected_marked]

private theorem projected_perimeter (s : Presentation p q h) :
    castPath (freeValue p) * QfLongAnnularInput.conj (castPath (freeValue s.transversal)) (castPath (freeValue q)) = 1 := by
  have read := congrArg project s.equation
  rw [projected_faces,perimeter,map_inv,map_mul] at read
  exact inv_eq_one.mp (by simpa [QfLongAnnularInput.conj] using read.symm)

private theorem projected_based (stem core : Word) :
    castPath (freeValue (based stem core)) =
      QfLongAnnularInput.conj (castPath (freeValue stem)) (castPath (freeValue core)) := by
  rw [show freeValue (based stem core) =
    freeValue stem * freeValue core * (freeValue stem)⁻¹ from rfl]
  simp only [map_mul, map_inv, QfLongAnnularInput.conj]

private theorem core_killed (s : Presentation p q h) (id : ℕ) (r : Word × Word)
    (member : (r,id) ∈ s.rows.zipIdx) (interior : 2 ≤ id) :
    castPath (freeValue r.2) = 1 := by
  have bound := (List.mem_zipIdx' member).1
  have located := (List.mem_zipIdx' member).2
  have atCore : (s.rows.map Prod.snd)[id]? = some r.2 := by
    rw [List.getElem?_map,List.getElem?_eq_getElem bound, ← located]
    rfl
  rw [s.core_words] at atCore
  let k := id - 2
  have eq : id = k+2 := by omega
  rw [eq,List.getElem?_cons_succ,List.getElem?_cons_succ] at atCore
  have tail := List.mem_of_getElem? atCore
  rcases List.mem_append.mp tail with marked | auxiliary
  · obtain ⟨f,_,label⟩ := List.mem_map.mp marked
    rw [← label]
    change project (model (freeValue (rowWord (QfLongAnnularInput.markRow f.2)))) = 1
    rw [model_row]
    exact projected_marked _
  · obtain ⟨f,_,label⟩ := List.mem_map.mp auxiliary
    rw [← label]
    change project (model (fifthValue f.2)) = 1
    rw [fifth_model,map_one]

private theorem row_power (s : Presentation p q h) (id : ℕ) (r : Word × Word)
    (member : (r,id) ∈ s.rows.zipIdx) :
    let base := freeValue ((s.rows.take id).flatMap (fun r => based r.1 r.2))
    ∃ i : ℤ, castPath (base * freeValue (based r.1 r.2) * base⁻¹) =
      (castPath (freeValue p)) ^ i := by
  let base := freeValue ((s.rows.take id).flatMap (fun r => based r.1 r.2))
  have located := (List.mem_zipIdx' member).2
  have projected (stem core : Word) :
      castPath (freeValue (based (padStem stem) core)) =
        QfLongAnnularInput.conj (castPath (freeValue stem)) (castPath (freeValue core)) := by
    rw [projected_based,padStem_value]
  by_cases first : id = 0
  · subst id
    have rEq : r = (padStem [],p) := located.trans rfl
    subst r
    refine ⟨1,?_⟩
    change castPath (1 * freeValue (based (padStem []) p) * 1⁻¹) = _
    simp [projected,QfLongAnnularInput.conj,show freeValue ([] : Word) = 1 from rfl]
  by_cases second : id = 1
  · subst id
    have rEq : r = (padStem s.transversal,q) := located.trans rfl
    subst r
    have begin : base = freeValue (based (padStem []) p) := by
      change freeValue (based (padStem []) p ++ []) = _
      rw [List.append_nil]
    have baseProj : castPath base = castPath (freeValue p) := by
      rw [begin, projected]
      simp [QfLongAnnularInput.conj,show freeValue ([] : Word) = 1 from rfl]
    refine ⟨-1,?_⟩
    change castPath (base * freeValue (based (padStem s.transversal) q) * base⁻¹) = _
    rw [map_mul,map_mul,map_inv,baseProj,projected,projected_perimeter s]
    simp
  · have dead := core_killed s id r member (by omega)
    refine ⟨0,?_⟩
    change castPath (base * freeValue (based r.1 r.2) * base⁻¹) = _
    simp [map_mul, map_inv, projected_based, QfLongAnnularInput.conj, dead]

abbrev BoundaryCosets (p : Word) := Quotient (BoundaryPowers (castPath (freeValue p)))

/-- Endpoint values at the literal boundary, projected to Qf and
taken up to powers of the first distinguished boundary. -/
def before (s : Presentation p q h) (x : Position s.rows) : BoundaryCosets p :=
  Quotient.mk _ (castPath (prefixValue s.rows x))

def after (s : Presentation p q h) (x : Position s.rows) : BoundaryCosets p :=
  Quotient.mk _ (castPath (prefixValue s.rows x * edgeValue s.rows x))

theorem outer_endpoints (s : Presentation p q h)
    (e : Position s.rows × Position s.rows) (mem : e ∈ s.sewn.outer) :
    before s e.1 = after s e.2 ∧ before s e.2 = after s e.1 := by
  obtain ⟨ab,ba⟩ := s.sewn.outer_prefix_endpoints e mem
  exact ⟨congrArg (fun w => Quotient.mk _ (castPath w)) ba.symm,
    congrArg (fun w => Quotient.mk _ (castPath w)) ab.symm⟩

private theorem oriented_stem (s : Presentation p q h) {out ret : Position s.rows}
    (outPart : (atPosition s.rows out).part = .outwardStem)
    (retPart : (atPosition s.rows ret).part = .returnStem)
    (sameRow : (atPosition s.rows out).row = (atPosition s.rows ret).row)
    (sameSlot : (atPosition s.rows out).slot = (atPosition s.rows ret).slot) :
    before s ret = after s out ∧ after s ret = before s out := by
  obtain ⟨r,member,front,back⟩ := stem_prefix_transport outPart retPart sameRow sameSlot
  obtain ⟨n,around⟩ := row_power s _ r member
  constructor
  · apply Quotient.sound
    refine ⟨n,?_⟩
    rw [front,map_mul,around]
  · apply Quotient.sound
    refine ⟨n,?_⟩
    rw [back,map_mul,around]

/-- Stem sewing preserves the same endpoints after allowing a power
of the distinguished boundary in the quotient. -/
theorem stem_endpoints (s : Presentation p q h)
    (e : Position s.rows × Position s.rows) (mem : e ∈ s.sewn.seams) :
    before s e.1 = after s e.2 ∧ before s e.2 = after s e.1 := by
  obtain ⟨row,slot,parts⟩ := s.sewn.seam_coordinates mem
  rcases parts with ⟨out,ret⟩ | ⟨ret,out⟩
  · obtain ⟨first,second⟩ := oriented_stem s out ret row slot
    exact ⟨second.symm,first⟩
  · obtain ⟨first,second⟩ := oriented_stem s out ret row.symm slot.symm
    exact ⟨first,second.symm⟩


private def EndpointsAgree {D R : Type} (before after : D → R) (a b : D) : Prop :=
  before a = after b ∧ before b = after a

private theorem EndpointsAgree.symm {D R : Type} {before after : D → R} {a b : D}
    (read : EndpointsAgree before after a b) : EndpointsAgree before after b a :=
  ⟨read.2,read.1⟩

private theorem peel_reading {D R : Type} {before after : D → R} {a b : D}
    {old new : List (D × D)} (step : Peel a b old new)
    (read : ∀ e ∈ old, EndpointsAgree before after e.1 e.2) :
    EndpointsAgree before after a b ∧ ∀ e ∈ new, EndpointsAgree before after e.1 e.2 := by
  induction step with
  | left => exact ⟨read _ List.mem_cons_self,fun e m => read e (List.mem_cons_of_mem _ m)⟩
  | right => exact ⟨(read _ List.mem_cons_self).symm,fun e m => read e (List.mem_cons_of_mem _ m)⟩
  | skip e _ ih =>
    obtain ⟨pair,rest⟩ := ih (fun f m => read f (List.mem_cons_of_mem _ m))
    exact ⟨pair, fun f m => (List.mem_cons.mp m).elim
      (fun eq => eq.symm ▸ read e List.mem_cons_self) (rest f)⟩

private theorem splice_reading {D R : Type} {before after : D → R}
    {old seams final : List (D × D)} (run : SpliceRun old seams final)
    (read : ∀ e ∈ old, EndpointsAgree before after e.1 e.2)
    (glue : ∀ e ∈ seams, EndpointsAgree before after e.1 e.2) :
    ∀ e ∈ final, EndpointsAgree before after e.1 e.2 := by
  induction run with
  | done => exact read
  | @step a b old new seams final step _ ih =>
    apply ih _ (fun e mem => glue e (List.mem_cons_of_mem _ mem))
    cases step with
    | close step => exact (peel_reading step read).2
    | @join x y _ _ _ first second =>
      obtain ⟨ax,remaining⟩ := peel_reading first read
      obtain ⟨byPair,rest⟩ := peel_reading second remaining
      have ab := glue (a,b) List.mem_cons_self
      intro e mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨ax.2.trans (ab.2.symm.trans byPair.1),
          byPair.2.trans (ab.1.symm.trans ax.1)⟩
      · exact rest e tail

variable {s : Presentation p q h}

theorem sewn_endpoints (c : Chart s) (e : Position s.rows × Position s.rows) (member : e ∈ c.pairs) :
    before s e.1 = after s e.2 ∧ before s e.2 = after s e.1 :=
  splice_reading c.splices (outer_endpoints s) (stem_endpoints s) e member

private theorem rotated_endpoints (s : Presentation p q h) (x : Position s.rows) :
    after s ((indices s.rows).reverse.formPerm x) = before s x := by
  let y := (indices s.rows).reverse.formPerm x
  have next : (indices s.rows).formPerm y = x := by
    change (indices s.rows).formPerm ((indices s.rows).reverse.formPerm x) = x
    rw [List.formPerm_reverse]
    exact ((indices s.rows).formPerm).apply_symm_apply x
  have eq := s.sewn.next_prefix y
  rw [next] at eq
  exact congrArg (fun g => Quotient.mk _ (castPath g)) eq.symm

private theorem inner_step (s : Presentation p q h) (x : Position s.rows) :
    after s (rotation s.sewn.innerCycles x) = before s (switches s.sewn.seams x) := by
  rw [s.sewn.interior, Perm.mul_apply]
  exact rotated_endpoints s _

private theorem stem_mate (s : Presentation p q h) (x : Position s.rows) (mem : x ∈ ends s.sewn.seams) :
    before s (switches s.sewn.seams x) = after s x := by
  obtain ⟨⟨u,v⟩,yes,atEnd⟩ := List.mem_flatMap.mp mem
  have mate := partners s.sewn.seams_nodup yes
  have reads := stem_endpoints s (u,v) yes
  rcases (show x = u ∨ x = v by simpa using atEnd) with rfl | rfl
  · rw [mate.1]
    exact reads.2
  · rw [mate.2]
    exact reads.1

/-- Advancing across a literal core row reads the next corner at the
same endpoint, including first return past its attached stem. -/
theorem core_rotation_endpoints (s : Presentation p q h) (x : Chart.CoreSite (s := s)) :
    after s (Chart.coreRotation x).val = before s x.val := by
  let rot := rotation s.sewn.innerCycles
  let keep := (· ∈ coreSites s.rows)
  let n := len rot keep x
  have first := len_spec rot keep x
  have starts : after s (rot x.val) = before s x.val := by
    have core := (coreSites_iff _ _).mp x.property
    have off : x.val ∉ ends s.sewn.seams := fun mem => (s.sewn.seam_iff_stem _).mp mem core
    rw [inner_step, switches_fixed off]
  have stride (j : ℕ) (pos : 0 < j) (short : j ≤ n) :
      after s ((rot^j) x.val) = before s x.val := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases start : j = 0
      · subst j
        simpa only [Nat.zero_add,pow_one] using starts
      · let v := (rot^j) x.val
        have off : ¬ keep v := first.2.2 j (Nat.pos_of_ne_zero start) (by omega)
        have onStem : v ∈ ends s.sewn.seams := (s.sewn.seam_iff_stem _).mpr
          (fun eq => off ((coreSites_iff _ _).mpr eq))
        rw [pow_succ',Perm.mul_apply]
        exact (inner_step s v).trans ((stem_mate s v onStem).trans
          (ih (Nat.pos_of_ne_zero start) (by omega)))
  have actual : (Chart.coreRotation x).val = (rot^n) x.val := prune_spec _ _ _
  rw [actual]
  exact stride n first.1 le_rfl

private theorem core_mate (c : Chart s) (x : Chart.CoreSite (s := s)) :
    before s (switches c.corePairs x).val = after s x.val := by
  obtain ⟨⟨u,v⟩,yes,atEnd⟩ := List.mem_flatMap.mp (c.corePairs_cover x)
  have mate := partners c.corePairs_nodup yes
  have actual : (u.val,v.val) ∈ c.pairs := by
    have listEq : onPairs Subtype.val c.corePairs = c.pairs := restrictPairs_val _ _ _
    rw [← listEq]
    exact List.mem_map_of_mem yes
  have reads := sewn_endpoints c (u.val,v.val) actual
  rcases (show x = u ∨ x = v by simpa using atEnd) with rfl | rfl
  · rw [mate.1]
    exact reads.2
  · rw [mate.2]
    exact reads.1

private theorem factor_walk_prefix (c : Chart s) (x : Chart.CoreSite (s := s)) :
    before s (c.factorWalk x).val = before s x.val :=
  (core_mate c (Chart.coreRotation x)).trans (core_rotation_endpoints s x)

theorem factor_pair_endpoints (c : Chart s) (e : c.FactorSite × c.FactorSite) (member : e ∈ c.factorPairs) :
    before s e.1.val.val = before s e.2.val.val := by
  have actual : (e.1.val,e.2.val) ∈ onPairs Subtype.val c.factorPairs := List.mem_map_of_mem member
  obtain ⟨n,_,reaches⟩ := FactorSites.pairs_first c.factorWalk Chart.coreFactor actual
  have step (i : ℕ) : before s ((c.factorWalk^i) e.1.val).val = before s e.1.val.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, factor_walk_prefix, ih]
  have read := step n
  rw [reaches] at read
  exact read.symm

/-- The literal cut before each of the two matched syllables has the
same projected value up to powers of the distinguished boundary. -/
theorem factor_seam_prefix (c : Chart s) (x : c.FactorSite) :
    ∃ n : ℤ, castPath (prefixValue s.rows (switches c.factorPairs x).val.val) =
      (castPath (freeValue p)) ^ n * castPath (prefixValue s.rows x.val.val) := by
  obtain ⟨⟨u,v⟩,edge,atEnd⟩ := List.mem_flatMap.mp (c.factorPairs_cover x)
  have mate := partners c.factorPairs_nodup edge
  have reads := factor_pair_endpoints c (u,v) edge
  have eq : before s (switches c.factorPairs x).val.val = before s x.val.val := by
    rcases (show x = u ∨ x = v by simpa using atEnd) with rfl | rfl
    · rw [mate.1]
      exact reads.symm
    · rw [mate.2]
      exact reads
  exact Quotient.exact eq

#print axioms factor_seam_prefix


open QfLongAnnularCertificate (Row rowSize marked)
open QfLongAnnularDipole (cutStem cutTape cutStem_of_literal)
open QfLongAnnularRows (rowOfTurn)

private theorem projected_row_prefix (s : Presentation p q h) (n : ℕ) (lo : 2 ≤ n)
    (hi : n ≤ s.rows.length) : castPath (rowProduct (s.rows.take n)) = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction k with
  | zero =>
    have base : s.rows.take 2 = [(padStem [],p),(padStem s.transversal,q)] := rfl
    rw [base,rowProduct_cons,rowProduct_cons]
    simp only [QfLongAnnularInput.conj, map_mul,map_inv,padStem_value,
      show freeValue ([] : Word) = 1 from rfl,inv_one,one_mul,mul_one,
      show rowProduct ([] : Rows) = 1 from rfl]
    exact projected_perimeter s
  | succ k ih =>
    have bound : 2+k < s.rows.length := by omega
    rw [Nat.add_succ, List.take_succ_eq_append_getElem bound, rowProduct_append,map_mul,
      ih (by omega),one_mul]
    have zipBound : 2+k < s.rows.zipIdx.length := by simpa using bound
    have member : (s.rows[2+k],2+k) ∈ s.rows.zipIdx := by
      simpa only [List.getElem_zipIdx,Nat.zero_add] using List.getElem_mem (l := s.rows.zipIdx) zipBound
    have dead := core_killed s (2+k) s.rows[2+k] member (by omega)
    have row : castPath (freeValue (based s.rows[2+k].1 s.rows[2+k].2)) = 1 := by
      rw [projected_based,dead]
      simp [QfLongAnnularInput.conj]
    simpa only [rowProduct,List.flatMap_cons,List.flatMap_nil,List.append_nil] using row

private theorem marked_row_read (s : Presentation p q h) (i : Fin s.faces.length) :
    s.rows[i.val+2]? =
      some (padStem (s.stems[i.val]'(by rw [s.markedCount]; exact i.isLt)),markedWord s.faces[i].2) := by
  have stemBound : i.val < s.stems.length := by rw [s.markedCount]; exact i.isLt
  have stems : s.stems[i.val]? = some (s.stems[i.val]'stemBound) :=
    List.getElem?_eq_getElem stemBound
  have face : s.faces[i.val]? = some s.faces[i] := List.getElem?_eq_getElem i.isLt
  have atZip : (s.stems.zip s.faces)[i.val]? = some (s.stems[i.val]'stemBound,s.faces[i]) :=
    List.getElem?_zip_eq_some.mpr ⟨stems,face⟩
  have count : i.val < (markedRows s.stems s.faces).length := by
    simp [markedRows,literalFaces,s.markedCount,i.isLt]
  change (paddedRows (annularRows p q s.transversal s.stems s.faces
    (literalFaces fifthWord s.auxiliaryStems s.auxiliary)))[i.val+2]? = _
  simp only [paddedRows,annularRows,List.getElem?_map,List.getElem?_cons_succ]
  rw [List.getElem?_append_left count]
  simp only [markedRows,literalFaces,List.getElem?_map,atZip,Option.map_some]

set_option maxHeartbeats 0 in
private theorem marked_letter_prefix (f : Fin 14)
    (i : Fin (rowSize (QfLongAnnularInput.markRow f))) :
    (rowWord (QfLongAnnularInput.markRow f)).take ((rowWord (QfLongAnnularInput.markRow f)).length - 1 - turnOffset (QfLongAnnularInput.markRow f) i.val) =
      expand ((tape (QfLongAnnularInput.markRow f)).take (originalSyllable (QfLongAnnularInput.markRow f) i)) := by
  revert i
  fin_cases f <;> decide +kernel

private theorem marked_turn_readout {c : Chart s} (d : BoundaryData c)
    (x : c.FactorSite) (i : Fin s.faces.length) (hit : rowOfTurn x = i.val+2) :
    model (prefixValue s.rows x.val.val) =
      model (rowProduct (s.rows.take (i.val+2))) * cutStem s.faces[i] (d.turnCorner x).2 := by
  obtain ⟨⟨j,u⟩,rfl⟩ := d.coordinates.surjective x
  have row : rowOfTurn (d.coordinates ⟨j,u⟩) = j.val := ((d.certifiedRow j).turn u).property
  have idx : j.val = i.val+2 := row.symm.trans hit
  let f := (boundaryProfile s d.first d.second j).1
  let count := (boundaryProfile s d.first d.second j).2
  have profile : boundaryProfile s d.first d.second j = (QfLongAnnularInput.markRow s.faces[i].2,1) := by
    unfold boundaryProfile
    simp [idx,show i.val+2 ≠ 1 by omega]
  have sameF : f = QfLongAnnularInput.markRow s.faces[i].2 := congrArg Prod.fst profile
  have one : count = 1 := congrArg Prod.snd profile
  obtain ⟨slot,_,_,corner,position⟩ := (d.certifiedRow j).literal
  have literal : (slot (copyTurns f count u).val).val = (d.coordinates ⟨j,u⟩).val := corner u
  have number : (atPosition s.rows (d.coordinates ⟨j,u⟩).val.val).slot =
      (rowWord f).length - 1 - turnOffset f u.2.val := by
    rw [← literal, position]
    have initial : u.1.val = 0 := by have bound := u.1.isLt; exact Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le bound one.le)
    change (copies (rowBlock f) count).length - 1 - rawOffset f u = _
    simp [one,copies,rowBlock,rawOffset,initial]
  let x := d.coordinates ⟨j,u⟩
  have corePart := (coreSites_iff _ _).mp x.val.property
  obtain ⟨r,member,read⟩ := core_prefix_readout x.val.val corePart
  have rowId : (atPosition s.rows x.val.val).row = i.val+2 := hit
  rw [rowId] at member read
  have located := (List.mem_zipIdx' member).2
  have readRow := marked_row_read s i
  rw [List.getElem?_eq_getElem (List.mem_zipIdx' member).1, ← located] at readRow
  have rEq := Option.some.inj readRow
  change model (prefixValue s.rows x.val.val) = _
  rw [read, map_mul, map_mul, rEq]
  let initial := originalSyllable f u.2
  have phase : (d.turnCorner x).2 = initial := by
    unfold BoundaryData.turnCorner x
    rw [Equiv.symm_apply_apply]
  have cut : (markedWord s.faces[i].2).take (atPosition s.rows x.val.val).slot =
      expand ((tape f).take initial) := by
    unfold markedWord
    rw [← sameF,show (atPosition s.rows x.val.val).slot = _ from number]
    have transport (g : Row) (eq : g = QfLongAnnularInput.markRow s.faces[i].2)
        (j : Fin (rowSize g)) :
        (rowWord g).take ((rowWord g).length - 1 - turnOffset g j.val) =
          expand ((tape g).take (originalSyllable g j)) := by
      subst g
      exact marked_letter_prefix s.faces[i].2 j
    exact transport f sameF u.2
  rw [phase,cut,mul_assoc]
  have exactCut := cutStem_of_literal s i initial
  have pos : initial < rowSize f := originalSyllable_lt _ _
  rw [← sameF] at exactCut
  dsimp only at exactCut
  rw [Nat.mod_eq_of_lt pos] at exactCut
  rw [← exactCut]
  congr 1
  exact (map_mul model _ _).symm

private theorem projected_marked_turn {c : Chart s} (d : BoundaryData c)
    (x : c.FactorSite) (i : Fin s.faces.length) (hit : rowOfTurn x = i.val+2) :
    castPath (prefixValue s.rows x.val.val) =
      project (cutStem s.faces[i] (d.turnCorner x).2) := by
  have bound := (List.getElem?_eq_some_iff.mp (marked_row_read s i)).choose
  have earlier := projected_row_prefix s (i.val+2) (by omega) bound.le
  change project (model (prefixValue s.rows x.val.val)) = _
  rw [marked_turn_readout d x i hit, map_mul]
  change castPath (rowProduct (s.rows.take (i.val+2))) * _ = _
  rw [earlier,one_mul]

/-- At a rejected factor seam the two actual marked cuts have
projected values differing by a power of the first boundary. -/
theorem rejected_seam_projected_cuts (c : Chart s) (d : BoundaryData c)
    (comparison : Bool) (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (x : c.FactorSite) (reject : c.InverseFactorSeam d x = true) :
    let y := switches c.factorPairs x
    ∃ i j : Fin s.faces.length, i ≠ j ∧ rowOfTurn y = i.val+2 ∧ rowOfTurn x = j.val+2 ∧
      s.faces[j].2 = flip s.faces[i].2 ∧
      readTape (cutTape (QfLongAnnularInput.markRow s.faces[i].2) (d.turnCorner y).2) *
        readTape (cutTape (QfLongAnnularInput.markRow s.faces[j].2) (d.turnCorner x).2) = 1 ∧
      ∃ n : ℤ, project (cutStem s.faces[i] (d.turnCorner y).2) =
        (castPath (freeValue p)) ^ n * project (cutStem s.faces[j] (d.turnCorner x).2) := by
  obtain ⟨i,j,ne,left,right,_,_,opposite,neutral⟩ :=
    c.inverse_factor_seam_faces d comparison first second x reject
  obtain ⟨n,turns⟩ := factor_seam_prefix c x
  rw [projected_marked_turn d _ i left, projected_marked_turn d _ j right] at turns
  exact ⟨i,j,ne,left,right,opposite,neutral,n,turns⟩

private theorem ambient_marked_prefix (s : Presentation p q h) (n : ℕ) (bound : n ≤ s.faces.length) :
    model (rowProduct (s.rows.take (n+2))) =
      (model (freeValue p) * QfLongAnnularInput.conj (model (freeValue s.transversal)) (model (freeValue q))) *
        facesValue markedValue (s.faces.take n) := by
  induction n with
  | zero =>
    have base : s.rows.take (0+2) = [(padStem [],p),(padStem s.transversal,q)] := rfl
    rw [base,rowProduct_cons,rowProduct_cons]
    simp only [QfLongAnnularInput.conj,map_mul,map_inv,padStem_value,
      show freeValue ([] : Word) = 1 from rfl,inv_one,one_mul,mul_one,
      show rowProduct ([] : Rows) = 1 from rfl,List.take_zero,
      show facesValue markedValue [] = 1 from rfl]
  | succ n ih =>
    let i : Fin s.faces.length := ⟨n,by omega⟩
    have location := marked_row_read s i
    have stop := (List.getElem?_eq_some_iff.mp location).choose
    rw [List.getElem?_eq_getElem stop] at location
    have actual := Option.some.inj location
    have listed : model (rowProduct [s.rows[n+2]'stop]) = faceValue markedValue s.faces[i] := by
      rw [show s.rows[n+2]'stop = _ from actual,rowProduct_cons]
      simp only [map_mul, show rowProduct ([] : Rows) = 1 from rfl,mul_one,
        QfLongAnnularInput.conj,map_inv,padStem_value,s.markedStem_value,
        show model (freeValue (markedWord s.faces[i].2)) = markedValue s.faces[i].2 from
          model_row (QfLongAnnularInput.markRow s.faces[i].2),faceValue]
    have join (l r : List (Ambient × Fin 14)) :
        facesValue markedValue (l ++ r) = facesValue markedValue l * facesValue markedValue r := by
      simp [facesValue]
    have nextFace : s.faces.take (n+1) = s.faces.take n ++ [s.faces[i]] :=
      List.take_succ_eq_append_getElem i.isLt
    rw [show n+1+2 = n+2+1 by omega,List.take_succ_eq_append_getElem stop,rowProduct_append,map_mul,
      ih (by omega),listed,nextFace,join,← mul_assoc]
    simp [facesValue]

/-- In a minimal presentation a rejected seam cannot have equal
original ambient prefix values. Equality would let the two occurrences
cancel while reading the very same transversal. -/
theorem rejected_seam_ambient_prefix_ne (c : Chart s) (d : BoundaryData c)
    (comparison : Bool) (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (x : c.FactorSite) (reject : c.InverseFactorSeam d x = true) :
    model (prefixValue s.rows (switches c.factorPairs x).val.val) ≠
      model (prefixValue s.rows x.val.val) := by
  intro same
  obtain ⟨i,j,distinct,left,right,_,_,_,neutral⟩ :=
    c.inverse_factor_seam_faces d comparison first second x reject
  rw [marked_turn_readout d _ i left, marked_turn_readout d _ j right,
    ambient_marked_prefix s i.val i.isLt.le, ambient_marked_prefix s j.val j.isLt.le] at same
  have aligned : facesValue markedValue (s.faces.take i.val) * cutStem s.faces[i] (d.turnCorner (switches c.factorPairs x)).2 =
      facesValue markedValue (s.faces.take j.val) * cutStem s.faces[j] (d.turnCorner x).2 := by
    apply mul_left_cancel (a := model (freeValue p) *
      QfLongAnnularInput.conj (model (freeValue s.transversal)) (model (freeValue q)))
    simpa only [mul_assoc] using same
  exact QfLongAnnularDipole.no_neutral_at_equal_prefix s i j distinct _ _ aligned neutral

#print axioms rejected_seam_ambient_prefix_ne

#print axioms rejected_seam_projected_cuts

end AK3.SSeven.QfLongAnnularSeamPaths
