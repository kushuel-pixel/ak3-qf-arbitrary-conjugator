import AK3QfLongAnnularSeamRelabel

namespace AK3.SSeven.QfLongAnnularSeamCycles

open Equiv hiding conj
open QfLongAnnularInput QfLongAnnularFactor QfLongAnnularCoordinates QfLongAnnularRows
open QfLongAnnularSeamPaths QfLongAnnularSeamRelabel QfLongAnnularDipole
open QfLongCancellation QfLongCurvatureSewing QfLongCurvatureReconstruction
open QfLongAnnularCertificate (Row rowSize marked)
open QfLongCurvatureFreeBoundary (Word freeValue)
open private rotation_on from AK3QfLongCancellationOrbits
open private projected_perimeter from AK3QfLongAnnularSeamPaths
open private perimeter_append from AK3QfLongCurvaturePlanarReadout

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

variable {p q : Word} {h : Qf} {s : Presentation p q h}

private structure Circuit (id : ℕ) (word : Word) where
  sites : List (Chart.CoreSite (s := s))
  distinct : sites.Nodup
  member : ∀ x, x ∈ sites ↔ rowOfLetter x = id
  moves : ∀ x ∈ sites, Chart.coreRotation x = sites.formPerm x
  reads : sites.map (forward s.rows ∘ Subtype.val) = word

private def enumerate {word : Word} {id : ℕ}
    (slot : Fin word.length ≃ {x : Chart.CoreSite (s := s) // rowOfLetter x = id})
    (letter : ∀ j, forward s.rows (slot j).val.val = word[j])
    (next : ∀ j, Chart.coreRotation (slot j).val = (slot (cyclicNext j)).val) :
    Circuit (s := s) id word := by
  let sites := List.ofFn (fun j => (slot j).val)
  have inject : Function.Injective (fun j => (slot j).val) :=
    fun a b eq => slot.injective (Subtype.ext eq)
  have nodup := List.nodup_ofFn_ofInjective inject
  refine ⟨sites,nodup,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
      exact (slot j).property
    · intro h
      obtain ⟨j,eq⟩ := slot.surjective ⟨x,h⟩
      exact List.mem_ofFn.mpr ⟨j,congrArg Subtype.val eq⟩
  · intro x mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have bound : j.val < sites.length := by simpa only [sites,List.length_ofFn] using j.isLt
    have pos : sites[j.val]'bound = (slot j).val := by simp [sites]
    have eq := List.formPerm_apply_getElem sites nodup j.val bound
    have nextPos : (j.val+1) % sites.length < sites.length := Nat.mod_lt _ (by omega)
    have point : sites[(j.val+1) % sites.length]'nextPos = (slot (cyclicNext j)).val := by
      simp only [sites,List.length_ofFn,List.getElem_ofFn]
      rfl
    exact (next j).trans ((pos ▸ eq).trans point).symm
  · apply List.ext_getElem
    · simp [sites]
    · intro j _ bound
      simp only [sites,List.getElem_map,List.getElem_ofFn,Function.comp_apply]
      exact letter ⟨j,bound⟩

private def Circuit.rebase {id : ℕ} {word : Word}
    (data : Circuit (s := s) id word) (k : ℕ) : Circuit (s := s) id (word.rotate k) := by
  have rot : data.sites ~r data.sites.rotate k := ⟨k,rfl⟩
  refine ⟨data.sites.rotate k,rot.perm.nodup_iff.mp data.distinct,
    fun x => rot.perm.mem_iff.symm.trans (data.member x),?_,?_⟩
  · intro x hx
    rw [data.moves x (rot.perm.mem_iff.mpr hx),List.formPerm_eq_of_isRotated data.distinct rot]
  · rw [List.map_rotate,data.reads]

private theorem reverse_read (l : List (Chart.CoreSite (s := s))) :
    perimeterValue reversedLetter l =
      (model (freeValue ((l.map (forward s.rows ∘ Subtype.val)).reverse)))⁻¹ := by
  induction l with
  | nil => simp [perimeterValue,show freeValue [] = 1 by rfl]
  | cons x l ih =>
    change reversedLetter x * perimeterValue reversedLetter l = _
    simp only [List.map_cons,List.reverse_cons,Function.comp_def]
    have mul (a b : Word) : freeValue (a++b) = freeValue a * freeValue b := rfl
    rw [ih,mul,map_mul,mul_inv_rev]
    rfl

private theorem Circuit.value {id : ℕ} {word : Word} (data : Circuit (s := s) id word) :
    perimeterValue reversedLetter data.sites = (model (freeValue word.reverse))⁻¹ :=
  (reverse_read _).trans (congrArg (fun l : Word => (model (freeValue l.reverse))⁻¹) data.reads)

private theorem rotate_ends_at {D : Type} (l : List D) (k : Fin l.length) :
    ∃ u : List D, l.rotate (k.val+1) = u ++ [l[k]] := by
  let shifted := l.rotate (k.val+1)
  have size : shifted.length = l.length := List.length_rotate _ _
  have positive : 0 < shifted.length := by rw [size]; exact Nat.zero_lt_of_lt k.isLt
  have last : shifted[shifted.length-1]'(by omega) = l[k] := by
    have idx : (shifted.length - 1 + (k.val+1)) % l.length = k.val := by
      rw [size, show l.length-1+(k.val+1) = k.val+l.length by have := k.isLt; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt k.isLt]
    change (l.rotate (k.val+1))[shifted.length-1]'(by exact Nat.sub_lt positive (by decide)) = _
    rw [List.getElem_rotate]
    congr 1
  have ne : shifted ≠ [] := fun e => by simp [e] at positive
  have raw : shifted.getLast ne = l[k] := by rw [List.getLast_eq_getElem]; exact last
  exact ⟨shifted.dropLast,by rw [← raw]; exact (List.dropLast_append_getLast _).symm⟩

set_option maxHeartbeats 0 in
private theorem marked_cut_word (f : Fin 14) (j : Fin (rowSize (QfLongAnnularInput.markRow f))) :
    ((rowBlock (QfLongAnnularInput.markRow f)).rotate (turnOffset (QfLongAnnularInput.markRow f) j.val+1)).reverse =
      expand (cutTape (QfLongAnnularInput.markRow f) (originalSyllable (QfLongAnnularInput.markRow f) j)) := by
  revert j
  fin_cases f <;> decide +kernel

private theorem marked_cut_circuit {c : Chart s} (d : BoundaryData c)
    (x : c.FactorSite) (i : Fin s.faces.length) (hit : rowOfTurn x = i.val+2) :
    ∃ (sites : List (Chart.CoreSite (s := s)))
      (data : Circuit (s := s) (i.val+2)
        (expand (cutTape (QfLongAnnularInput.markRow s.faces[i].2) (d.turnCorner x).2)).reverse),
      data.sites = sites ∧ ∃ u, sites = u ++ [x.val] := by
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
  obtain ⟨slot,reads,moves,corner,_⟩ := (d.certifiedRow j).literal
  let x := d.coordinates ⟨j,u⟩
  let k := (copyTurns f count u).val
  have loc : (slot k).val = x.val := corner u
  let base := enumerate slot reads moves
  let rebased := base.rebase (k.val+1)
  have offset : k.val = turnOffset f u.2.val := by
    have head : u.1.val = 0 := by have bound := u.1.isLt; exact Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le bound one.le)
    change rawOffset f u = _
    simp [rawOffset,head]
  have cut : (d.turnCorner x).2 = originalSyllable f u.2 := by
    unfold BoundaryData.turnCorner x
    rw [Equiv.symm_apply_apply]
  have word : (copies (rowBlock f) count).rotate (k.val+1) =
      (expand (cutTape (QfLongAnnularInput.markRow s.faces[i].2) (d.turnCorner x).2)).reverse := by
    rw [offset,cut,one]
    simp only [copies,List.append_nil]
    have transport (g : Row) (eq : g = QfLongAnnularInput.markRow s.faces[i].2) (v : Fin (rowSize g)) :
        ((rowBlock g).rotate (turnOffset g v.val+1)).reverse =
          expand (cutTape (QfLongAnnularInput.markRow s.faces[i].2) (originalSyllable g v)) := by
      subst g
      exact marked_cut_word s.faces[i].2 v
    exact (List.reverse_reverse _).symm.trans (congrArg List.reverse (transport f sameF u.2))
  have last : ∃ u, rebased.sites = u ++ [x.val] := by
    have len : base.sites.length = (copies (rowBlock f) count).length := List.length_ofFn
    let index : Fin base.sites.length := ⟨k.val,len.symm ▸ k.isLt⟩
    have item : base.sites[index] = x.val := by
      change (List.ofFn (fun j => (slot j).val))[index.val]'index.isLt = _
      exact (List.getElem_ofFn (f := fun j => (slot j).val) index.isLt).trans loc
    obtain ⟨before,eq⟩ := rotate_ends_at base.sites index
    exact ⟨before,eq.trans (congrArg (fun z => before ++ [z]) item)⟩
  have cast_sites {m n : ℕ} {v w : Word} (same : m=n) (word : v=w)
      (data : Circuit (s := s) m v) :
      (same ▸ word ▸ data : Circuit (s := s) n w).sites = data.sites := by
    subst n; subst w; rfl
  exact ⟨rebased.sites,idx ▸ word ▸ rebased,cast_sites idx word rebased,last⟩

private abbrev RowKey (s : Presentation p q h) := Bool ⊕ (Fin s.faces.length ⊕ Fin s.auxiliary.length)
private def firstKey : RowKey s := .inl false
private def secondKey : RowKey s := .inl true
private def faceKey (i : Fin s.faces.length) : RowKey s := .inr (.inl i)
private def fifthKey (i : Fin s.auxiliary.length) : RowKey s := .inr (.inr i)

private def rowId : RowKey s → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr (.inl i) => i.val+2
  | .inr (.inr i) => s.faces.length+2+i.val

private def rowCore : RowKey s → Word
  | .inl false => p
  | .inl true => q
  | .inr (.inl i) => markedWord s.faces[i].2
  | .inr (.inr i) => fifthWord s.auxiliary[i].2

private def allKeys (s : Presentation p q h) : List (RowKey s) :=
  firstKey :: secondKey :: (List.finRange s.faces.length).map faceKey ++
    (List.finRange s.auxiliary.length).map fifthKey

private theorem allKeys_mem (i : RowKey s) : i ∈ allKeys s := by
  rcases i with (_|_) | (_|_) <;> simp [allKeys,firstKey,secondKey,faceKey,fifthKey]

private theorem allKeys_nodup : (allKeys s).Nodup := by
  have fa : Function.Injective (faceKey (s := s)) := fun _ _ h => Sum.inl.inj (Sum.inr.inj h)
  have fi : Function.Injective (fifthKey (s := s)) := fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  refine List.nodup_cons.mpr ⟨by simp [firstKey,secondKey,faceKey,fifthKey], ?_⟩
  refine List.nodup_cons.mpr ⟨by simp [secondKey,faceKey,fifthKey], ?_⟩
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map fa,(List.nodup_finRange _).map fi,?_⟩
  intro a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  simp [faceKey,fifthKey] at eq

private theorem rowId_injective : Function.Injective (rowId (s := s)) := by
  rintro ((_ | _) | (i | i)) ((_ | _) | (j | j)) h <;> simp [rowId] at h ⊢
  all_goals first | exact Fin.ext (by omega) | omega

private theorem some_row_key (x : Chart.CoreSite (s := s)) : ∃ i : RowKey s, rowId i = rowOfLetter x := by
  obtain ⟨r,here,_⟩ := mark_has_row s.rows x.val
  have bound := (List.mem_zipIdx' here).1
  change rowOfLetter x < s.rows.length at bound
  rw [length_rows] at bound
  let k := rowOfLetter x
  by_cases first : k = 0
  · exact ⟨firstKey,first.symm⟩
  by_cases second : k = 1
  · exact ⟨secondKey,second.symm⟩
  by_cases interior : k < s.faces.length+2
  · exact ⟨faceKey ⟨k-2,by omega⟩,by change k-2+2=k; omega⟩
  · exact ⟨fifthKey ⟨k-(s.faces.length+2),by omega⟩,by
      change s.faces.length+2+(k-(s.faces.length+2))=k
      omega⟩

private theorem core_at_key (k : RowKey s) : (s.rows.map Prod.snd)[rowId k]? = some (rowCore k) := by
  rw [s.core_words]
  rcases k with (_|_) | (i|i)
  · rfl
  · rfl
  · simp only [rowId,rowCore,show i.val+2 = (i.val+1)+1 by omega,List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simp)]
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,Fin.getElem_fin]
  · simp only [rowId,rowCore,show s.faces.length+2+i.val = (s.faces.length+i.val)+1+1 by omega,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
      Option.map_some,Fin.getElem_fin]

private noncomputable def defaultOrder (k : RowKey s) :
    LiteralBoundaryOrder s.sewn (rowCore k) (rowId k) :=
  Classical.choice (literal_order_of_read _ _ (core_at_key k))

private noncomputable def defaultCircuit (k : RowKey s) : Circuit (s := s) (rowId k) (rowCore k).reverse :=
  let d := defaultOrder k
  enumerate d.slot d.reads d.moves

private theorem cycle_layout (order : List (RowKey s)) (perm : order.Perm (allKeys s))
    (sites : RowKey s → List (Chart.CoreSite (s := s))) (localNd : ∀ k, (sites k).Nodup)
    (member : ∀ k x, x ∈ sites k ↔ rowOfLetter x = rowId k)
    (moves : ∀ k x, x ∈ sites k → Chart.coreRotation x = (sites k).formPerm x) :
    ((order.map sites).flatten).Nodup ∧
      (∀ x : Chart.CoreSite (s := s), x ∈ (order.map sites).flatten) ∧
      rotation (order.map sites) = Chart.coreRotation := by
  have once : order.Nodup := perm.nodup_iff.mpr allKeys_nodup
  have nd : ((order.map sites).flatten).Nodup := by
    rw [← List.flatMap_id,List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨fun i _ => localNd i,?_⟩
    apply once.imp_of_mem
    intro i j _ _ ne
    change List.Disjoint (sites i) (sites j)
    rw [List.disjoint_left]
    exact fun x a b => ne (rowId_injective (((member i x).mp a).symm.trans ((member j x).mp b)))
  have atKey (x : Chart.CoreSite (s := s)) : ∃ i ∈ order, x ∈ sites i := by
    obtain ⟨i,own⟩ := some_row_key x
    exact ⟨i,perm.mem_iff.mpr (allKeys_mem i),(member i x).mpr own.symm⟩
  refine ⟨nd,fun x => ?_, Equiv.ext (fun x => ?_)⟩
  · obtain ⟨i,inList,atRow⟩ := atKey x
    exact List.mem_flatten.mpr ⟨sites i,List.mem_map_of_mem inList,atRow⟩
  · obtain ⟨i,inList,atRow⟩ := atKey x
    exact (rotation_on nd (List.mem_map_of_mem inList) atRow).trans (moves i x atRow).symm

private theorem perm_front_two {X : Type} {l : List X} {i j : X}
    (here : i ∈ l) (there : j ∈ l) (different : i ≠ j) :
    ∃ rest, (j::i::rest).Perm l := by
  obtain ⟨before,after,place⟩ := List.append_of_mem there
  have head : l.Perm (j::before++after) := place ▸ List.perm_middle
  have inner : i ∈ before++after := (List.mem_cons.mp (head.mem_iff.mp here)).resolve_left different
  obtain ⟨pre,post,eq⟩ := List.append_of_mem inner
  have moved : (before++after).Perm (i::pre++post) := eq ▸ List.perm_middle
  exact ⟨pre++post, (moved.cons j).symm.trans head.symm⟩

private noncomputable def defaultBase (k : RowKey s) : Ambient :=
  ((defaultCircuit k).sites.head?).elim 1 (fun x => representative (after s x.val))

private noncomputable def defaultValue (k : RowKey s) : boundarySubgroup p :=
  (perimeterValue subgroupLetter (defaultCircuit k).sites)⁻¹

private theorem default_value (k : RowKey s) :
    (defaultValue k : Ambient) = conj (defaultBase k) (model (freeValue (rowCore k))) := by
  generalize hc : defaultCircuit k = d
  have raw := d.value
  rw [List.reverse_reverse] at raw
  change ((perimeterValue subgroupLetter (defaultCircuit k).sites : boundarySubgroup p) : Ambient)⁻¹ = _
  rw [hc]
  unfold defaultBase
  rw [hc]
  cases sites : d.sites with
  | nil =>
    have unit : rowCore k = [] := by
      have eq := d.reads
      rw [sites,List.map_nil] at eq
      simpa using congrArg List.reverse eq.symm
    simp [perimeterValue,unit,show freeValue [] = 1 by rfl,conj]
  | cons x xs =>
    have nd : (x::xs).Nodup := sites ▸ d.distinct
    have glue (z : Chart.CoreSite (s := s)) (hz : z ∈ x :: xs) :
        after s (((x::xs).formPerm z).val) = before s z.val := by
      have here : z ∈ d.sites := sites.symm ▸ hz
      rw [← sites,← d.moves z here]
      exact core_rotation_endpoints s z
    have read := transported_cycle x xs nd glue
    rw [sites] at raw
    rw [read,raw]
    simp [conj,mul_inv_rev,mul_assoc]

private theorem prefix_at_last_letter (r : Word × Word) (id : ℕ)
    (member : (r,id) ∈ s.rows.zipIdx) (d : LiteralBoundaryOrder s.sewn r.2 id)
    (j : Fin r.2.reverse.length) (zero : j.val = 0) :
    prefixValue s.rows (d.slot j).val.val * edgeValue s.rows (d.slot j).val.val =
      rowProduct (s.rows.take id) * freeValue r.1 * freeValue r.2 := by
  let x := (d.slot j).val
  have row : (atPosition s.rows x.val).row = id := (d.slot j).property
  obtain ⟨other,found,read⟩ := core_prefix_readout x.val ((coreSites_iff _ _).mp x.property)
  rw [row] at found read
  have same : other = r := ((List.mem_zipIdx' found).2).trans (List.mem_zipIdx' member).2.symm
  subst other
  have slot : (atPosition s.rows x.val).slot = r.2.length - 1 := by
    rw [d.originalIndex j,zero,Nat.sub_zero]
  have pos : 0 < r.2.length := by have bound := j.isLt; simpa [zero] using bound
  have bounded : r.2.length-1 < r.2.length := by omega
  have letter : forward s.rows x.val = r.2[r.2.length-1]'bounded := by
    rw [d.reads]
    change r.2.reverse[j.val]'j.isLt = _
    rw [List.getElem_reverse j.isLt]
    simp only [zero,Nat.sub_zero]
  have full : (r.2.take (r.2.length-1)) ++ [r.2[r.2.length-1]] = r.2 := by
    rw [← List.take_succ_eq_append_getElem bounded, Nat.sub_add_cancel pos,List.take_length]
  change prefixValue s.rows x.val * freeValue [forward s.rows x.val] = _
  rw [read,slot,letter,mul_assoc (_ * _)]
  change _ * freeValue (r.2.take (r.2.length-1) ++ [r.2[r.2.length-1]]) = _
  rw [full]
  rfl

private theorem default_base_project (k : RowKey s) (r : Word × Word)
    (member : (r,rowId k) ∈ s.rows.zipIdx) (core : r.2 = rowCore k) (nonempty : rowCore k ≠ []) :
    ∃ n : ℤ, project (defaultBase k) = project (model (freeValue p)) ^ n *
      project (model (rowProduct (s.rows.take (rowId k)) * freeValue r.1 * freeValue r.2)) := by
  let d := defaultOrder k
  have pos : 0 < (rowCore k).reverse.length := by
    simpa only [List.length_reverse,List.length_pos_iff] using nonempty
  let j : Fin (rowCore k).reverse.length := ⟨0,pos⟩
  let x := (d.slot j).val
  have first : (defaultCircuit k).sites.head? = some x := by
    change (List.ofFn fun u => (d.slot u).val).head? = some x
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using pos),List.getElem_ofFn]
  have literalPath : prefixValue s.rows x.val * edgeValue s.rows x.val =
      rowProduct (s.rows.take (rowId k)) * freeValue r.1 * freeValue r.2 := by
    cases r with
    | mk stem w =>
      change w = rowCore k at core
      subst w
      exact prefix_at_last_letter _ _ member d j rfl
  unfold defaultBase
  rw [first]
  obtain ⟨n,repr⟩ := representative_project (p := p) (model (prefixValue s.rows x.val * edgeValue s.rows x.val))
  change project (representative (after s x.val)) = _ at repr
  exact ⟨n,by rw [← literalPath]; exact repr⟩

private theorem first_base (positive : p ≠ []) : defaultBase (firstKey (s := s)) ∈ boundarySubgroup p := by
  let r := (QfLongCurvatureFreeBoundary.padStem [],p)
  have member : (r,rowId (firstKey (s := s))) ∈ s.rows.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rfl)
  obtain ⟨n,value⟩ := default_base_project firstKey r member rfl positive
  change project (defaultBase (firstKey (s := s))) ∈ Subgroup.zpowers _
  rw [value]
  have unit : rowProduct (s.rows.take (rowId (firstKey (s := s)))) = 1 := rfl
  rw [unit,one_mul]
  change _ * project (model (freeValue (QfLongCurvatureFreeBoundary.padStem []) * freeValue p)) ∈ _
  rw [QfLongCurvatureFreeBoundary.padStem_value,show freeValue [] = 1 from rfl,one_mul]
  exact (Subgroup.zpowers _).mul_mem (Subgroup.zpow_mem_zpowers _ _) (Subgroup.mem_zpowers _)

private theorem second_base (positive : q ≠ []) :
    ∃ j : ℤ, project (defaultBase (secondKey (s := s))) = project (model (freeValue p)) ^ j * h := by
  let r := (QfLongCurvatureFreeBoundary.padStem s.transversal,q)
  have member : (r,rowId (secondKey (s := s))) ∈ s.rows.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by rfl)
  obtain ⟨n,value⟩ := default_base_project secondKey r member rfl positive
  refine ⟨n,?_⟩
  have firstRows : s.rows.take (rowId (secondKey (s := s))) = [(QfLongCurvatureFreeBoundary.padStem [],p)] := rfl
  have firstWord : rowProduct (s.rows.take (rowId (secondKey (s := s)))) = freeValue p := by
    rw [firstRows,rowProduct_cons]
    simp [QfLongCurvatureFreeBoundary.padStem_value,conj,
      show freeValue [] = 1 by rfl,show rowProduct [] = 1 by rfl]
  have projected : project (model (freeValue p)) * h * project (model (freeValue q)) = h := by
    have whole := projected_perimeter s
    change project (model (freeValue p)) *
      conj (project (model (freeValue s.transversal))) (project (model (freeValue q))) = 1 at whole
    rw [s.projected] at whole
    calc
      _ = (project (model (freeValue p)) * conj h (project (model (freeValue q)))) * h := by
        unfold conj
        group
      _ = h := by rw [whole,one_mul]
  rw [value,firstWord]
  change _ * project (model (freeValue p * freeValue (QfLongCurvatureFreeBoundary.padStem s.transversal) * freeValue q)) = _
  rw [QfLongCurvatureFreeBoundary.padStem_value,map_mul,map_mul,map_mul,map_mul,s.projected,projected]

private theorem marked_default (i : Fin s.faces.length) :
    defaultValue (faceKey i) = gaugedFace p (defaultBase (faceKey i),s.faces[i].2) := by
  apply Subtype.ext
  rw [default_value]
  change conj (defaultBase (faceKey i)) (model (freeValue (markedWord s.faces[i].2))) =
    conj (defaultBase (faceKey i)) (markedValue s.faces[i].2)
  rw [show markedWord s.faces[i].2 = rowWord (QfLongAnnularInput.markRow s.faces[i].2) from rfl,
    model_row]
  rfl

private theorem fifth_default (i : Fin s.auxiliary.length) : defaultValue (fifthKey i) = 1 := by
  apply Subtype.ext
  rw [default_value]
  change conj (defaultBase (fifthKey i)) (model (fifthValue s.auxiliary[i].2)) = 1
  rw [fifth_model]
  simp [conj]

private theorem no_inverse_seam_with_base (c : Chart s) (d : BoundaryData c) (comparison : Bool)
    (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (nonemptyP : p ≠ [])
    (base : ∃ j : ℤ, project (defaultBase (secondKey (s := s))) = project (model (freeValue p)) ^ j * h)
    (x : c.FactorSite) (reject : c.InverseFactorSeam d x = true) : False := by
  let y := switches c.factorPairs x
  obtain ⟨j,i,diff,left,right,_,_,_,neutral⟩ := c.inverse_factor_seam_faces d comparison first second x reject
  obtain ⟨A,dataA,readA,u,cutA⟩ := marked_cut_circuit d x i right
  obtain ⟨B,dataB,readB,v,cutB⟩ := marked_cut_circuit d y j left
  obtain ⟨remain,markedOrder⟩ := perm_front_two (List.mem_finRange i) (List.mem_finRange j) diff.symm
  let ai := faceKey i
  let bi := faceKey j
  have keyDiff : ai ≠ bi := fun h => diff.symm (Sum.inl.inj (Sum.inr.inj h))
  let rest := firstKey :: secondKey :: remain.map (faceKey (s := s)) ++
    (List.finRange s.auxiliary.length).map fifthKey
  let order := bi :: ai :: rest
  have orderPerm : order.Perm (allKeys s) := by
    change (bi :: ai :: firstKey :: secondKey :: _).Perm _
    have swap : (bi :: ai :: firstKey :: secondKey :: remain.map (faceKey (s := s)) ++
        (List.finRange s.auxiliary.length).map fifthKey).Perm
        (firstKey :: secondKey :: bi :: ai :: remain.map (faceKey (s := s)) ++
        (List.finRange s.auxiliary.length).map fifthKey) := by
      simpa using (List.perm_append_comm (l₁ := [bi,ai]) (l₂ := [firstKey,secondKey])).append_right
        (remain.map (faceKey (s := s)) ++ (List.finRange s.auxiliary.length).map fifthKey)
    exact swap.trans ((((markedOrder.map (faceKey (s := s))).append_right _).cons secondKey).cons firstKey)
  classical
  let chosen (k : RowKey s) : List (Chart.CoreSite (s := s)) :=
    if k = ai then A else if k = bi then B else (defaultCircuit k).sites
  have aChosen : chosen ai = A := by simp [chosen]
  have bChosen : chosen bi = B := by simp [chosen,keyDiff.symm]
  have nd (k : RowKey s) : (chosen k).Nodup := by
    by_cases a : k = ai
    · rw [a,aChosen,← readA]
      exact dataA.distinct
    by_cases b : k = bi
    · rw [b,bChosen,← readB]
      exact dataB.distinct
    simpa only [chosen,ite_eq_right a,ite_eq_right b] using (defaultCircuit k).distinct
  have owns (k : RowKey s) (z : Chart.CoreSite (s := s)) :
      z ∈ chosen k ↔ rowOfLetter z = rowId k := by
    by_cases a : k = ai
    · rw [a,aChosen,← readA]
      exact dataA.member z
    by_cases b : k = bi
    · rw [b,bChosen,← readB]
      exact dataB.member z
    simpa only [chosen,ite_eq_right a,ite_eq_right b] using (defaultCircuit k).member z
  have turns (k : RowKey s) (z : Chart.CoreSite (s := s)) (mem : z ∈ chosen k) :
      Chart.coreRotation z = (chosen k).formPerm z := by
    by_cases a : k = ai
    · rw [a,aChosen,← readA] at mem ⊢
      exact dataA.moves z mem
    by_cases b : k = bi
    · rw [b,bChosen,← readB] at mem ⊢
      exact dataB.moves z mem
    simp only [chosen,ite_eq_right a,ite_eq_right b] at mem ⊢
    exact (defaultCircuit k).moves z mem
  obtain ⟨distinct,cover,rotor⟩ := cycle_layout order orderPerm chosen nd owns turns
  have cycles : order.map chosen = (v ++ [y.val]) :: (u ++ [x.val]) :: rest.map chosen := by
    simp only [order,List.map_cons,bChosen,aChosen,cutA,cutB]
  rw [cycles] at distinct cover rotor
  have neutralWord : perimeterValue reversedLetter (u ++ x.val :: v ++ [y.val]) = 1 := by
    rw [show u ++ x.val :: v ++ [y.val] = A ++ B by rw [cutA,cutB]; simp,
      perimeter_append,← readA,← readB,dataA.value,dataB.value,
      List.reverse_reverse,List.reverse_reverse,model_expand,model_expand,
      ← mul_inv_rev,neutral,inv_one]
  have read := readout_after_fusion c x u v (rest.map chosen) distinct cover rotor neutralWord
  have allRest : ∀ k ∈ rest, chosen k = (defaultCircuit k).sites := by
    intro k atRest
    have noJ : j ∉ remain := (List.nodup_cons.mp
      (markedOrder.nodup_iff.mpr (List.nodup_finRange _))).1 ∘ List.mem_cons_of_mem _
    have noI : i ∉ remain := (List.nodup_cons.mp (List.nodup_cons.mp
      (markedOrder.nodup_iff.mpr (List.nodup_finRange _))).2).1
    have absent (idx : Fin s.faces.length) (off : idx ∉ remain) : faceKey idx ∉ rest := by
      intro seen
      change faceKey idx ∈ firstKey :: secondKey :: remain.map (faceKey (s := s)) ++
        (List.finRange s.auxiliary.length).map fifthKey at seen
      rcases List.mem_cons.mp seen with eq | later
      · cases eq
      rcases List.mem_cons.mp later with eq | inner
      · cases eq
      rcases List.mem_append.mp inner with inside | inside
      · obtain ⟨k,mem,eq⟩ := List.mem_map.mp inside
        exact off (Sum.inl.inj (Sum.inr.inj eq) ▸ mem)
      · obtain ⟨k,_,eq⟩ := List.mem_map.mp inside
        cases eq
    have neI : k ≠ ai := fun same => absent i noI (by change ai ∈ rest; rwa [← same])
    have neJ : k ≠ bi := fun same => absent j noJ (by change bi ∈ rest; rwa [← same])
    simp only [chosen,ite_eq_right neI,ite_eq_right neJ]
  have sameCircuits := List.map_congr_left allRest
  rw [sameCircuits] at read
  let faces := remain.map fun k => (defaultBase (faceKey k),s.faces[k].2)
  have markedValues : remain.map (fun k => defaultValue (faceKey k)) = faces.map (gaugedFace p) := by
    rw [List.map_map]
    exact List.map_congr_left (fun k _ => marked_default k)
  have auxiliaryValues : (List.finRange s.auxiliary.length).map (fun k => defaultValue (fifthKey k)) =
      List.replicate s.auxiliary.length 1 := by
    have eq := List.map_congr_left (l := List.finRange s.auxiliary.length) (fun k _ => fifth_default k)
    rw [eq]
    change (List.finRange s.auxiliary.length).map (Function.const _ 1) = _
    rw [List.map_const,List.length_finRange]
  have assembled : (rest.map (fun k => defaultValue k)) =
      defaultValue (firstKey (s := s)) :: defaultValue (secondKey (s := s)) :: faces.map (gaugedFace p) ++
        List.replicate s.auxiliary.length 1 := by
    simp only [rest,List.map_cons,List.map_append,List.map_map,Function.comp_def]
    rw [markedValues,auxiliaryValues]
  simp only [List.map_map,Function.comp_def] at read
  change ContractionReadout (rest.map (fun k => defaultValue k)) at read
  rw [assembled] at read
  have balanced := read.based.perm (List.perm_append_comm
    (l₁ := defaultValue (firstKey (s := s)) :: defaultValue (secondKey (s := s)) :: faces.map (gaugedFace p)))
  have shorter : faces.length < s.faces.length := by
    have len := markedOrder.length_eq
    simp only [List.length_cons,List.length_finRange] at len
    simp only [faces,List.length_map]
    omega
  exact no_shorter_readout s (defaultBase (firstKey (s := s))) (defaultBase (secondKey (s := s)))
    (first_base nonemptyP) base (defaultValue (firstKey (s := s))) (defaultValue (secondKey (s := s)))
    (default_value (firstKey (s := s))) (default_value (secondKey (s := s))) faces shorter
    (balanced.omit_neutrals s.auxiliary.length)

/-- An inverse marked seam in either annular mode can be fused and read
with two fewer marked faces and the same projected transversal up to winding. -/
theorem no_inverse_seam (c : Chart s) (d : BoundaryData c) (comparison : Bool)
    (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (nonemptyP : p ≠ []) (nonemptyQ : q ≠ [])
    (x : c.FactorSite) (reject : c.InverseFactorSeam d x = true) : False :=
  no_inverse_seam_with_base c d comparison first second nonemptyP (second_base nonemptyQ) x reject

theorem noInverseFactorSeams (c : Chart s) (d : BoundaryData c) (comparison : Bool)
    (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (nonemptyP : p ≠ []) (nonemptyQ : q ≠ []) : c.NoInverseFactorSeams d := by
  intro x
  exact Bool.eq_false_iff.mpr (no_inverse_seam c d comparison first second nonemptyP nonemptyQ x)

/-- A disk has no second boundary path. Its empty row can use the
identity base point in the seam cancellation readout. -/
theorem noInverseFactorSeams_disk {s : Presentation (rowWord 16) [] 1} (c : Chart s) :
    c.NoInverseFactorSeams (BoundaryData.disk c) := by
  intro x
  apply Bool.eq_false_iff.mpr
  have sites : (defaultCircuit (secondKey (s := s))).sites = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [List.length_map, List.length_reverse, rowCore, secondKey, List.length_nil] using
      congrArg List.length (defaultCircuit (secondKey (s := s))).reads
  have base : defaultBase (secondKey (s := s)) = 1 := by
    simp only [defaultBase,sites,List.head?_nil,Option.elim_none]
  exact no_inverse_seam_with_base c (BoundaryData.disk c) true rfl rfl
    (List.ne_nil_of_mem (rowWord_both (16 : Row)).1) ⟨0,by simp [base]⟩ x

#print axioms noInverseFactorSeams_disk
#print axioms no_inverse_seam
#print axioms noInverseFactorSeams

end AK3.SSeven.QfLongAnnularSeamCycles
