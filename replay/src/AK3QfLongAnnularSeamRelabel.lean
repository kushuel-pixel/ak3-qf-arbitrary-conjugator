import AK3QfLongAnnularSeamPaths
import AK3QfLongCurvaturePlanarReadout
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

namespace AK3.SSeven.QfLongAnnularSeamRelabel

open Equiv hiding conj
open QfLongAnnularInput QfLongAnnularFactor QfLongAnnularSeamPaths
open QfLongCancellation QfLongCurvatureSewing QfLongCurvatureReconstruction
open QfLongCurvatureFreeBoundary (Word freeValue)
open private rotation_on from AK3QfLongCancellationOrbits
open private join_rotation split_slots from AK3QfLongCurvaturePlanarReadout

set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {p q : Word} {h : Qf} {s : Presentation p q h}

/-- Products in this subgroup project to powers of the first boundary. -/
def boundarySubgroup (p : Word) : Subgroup Ambient :=
  (Subgroup.zpowers (project (model (freeValue p)))).comap project

private theorem exists_representative (z : BoundaryCosets p) :
    ∃ a : Ambient, Quotient.mk _ (project a) = z := by
  induction z using Quotient.inductionOn with
  | h g =>
    obtain ⟨a,eq⟩ := QuotientGroup.mk'_surjective relatorKernel g
    exact ⟨a,congrArg (Quotient.mk _) eq⟩

/-- Choose one lift for each orbit under left multiplication by boundary powers. -/
noncomputable def representative (z : BoundaryCosets p) : Ambient :=
  Classical.choose (exists_representative z)

theorem representative_project (a : Ambient) :
    ∃ k : ℤ, project (representative (p := p) (Quotient.mk _ (project a))) =
      (project (model (freeValue p))) ^ k * project a :=
  Quotient.exact (Classical.choose_spec (exists_representative (Quotient.mk _ (project a))))

/-- Core cycles read literal letters in reverse order and direction. -/
def reversedLetter (x : Chart.CoreSite (s := s)) : Ambient :=
  (model (edgeValue s.rows x.val))⁻¹

/-- Relabel a reversed edge using the lifts of its entrance and exit cosets. -/
noncomputable def transportedLetter (x : Chart.CoreSite (s := s)) : Ambient :=
  representative (after s x.val) * reversedLetter x * (representative (before s x.val))⁻¹

theorem transportedLetter_mem (x : Chart.CoreSite (s := s)) :
    transportedLetter x ∈ boundarySubgroup p := by
  obtain ⟨i,input⟩ := representative_project (p := p) (model (prefixValue s.rows x.val * edgeValue s.rows x.val))
  obtain ⟨j,output⟩ := representative_project (p := p) (model (prefixValue s.rows x.val))
  change project (representative (after s x.val)) = _ at input
  change project (representative (before s x.val)) = _ at output
  change project (transportedLetter x) ∈ Subgroup.zpowers _
  refine Subgroup.mem_zpowers_iff.mpr ⟨i-j,?_⟩
  simp only [transportedLetter,reversedLetter,map_mul,map_inv,input,output,zpow_sub]
  group

noncomputable def subgroupLetter (x : Chart.CoreSite (s := s)) : boundarySubgroup p :=
  ⟨transportedLetter x,transportedLetter_mem x⟩

private theorem reverse_mates (c : Chart s) (x y : Chart.CoreSite (s := s))
    (paired : (x,y) ∈ c.corePairs) :
    reversedLetter y = (reversedLetter x)⁻¹ := by
  unfold reversedLetter edgeValue
  have turn := c.corePairs_labels paired
  change forward s.rows y.val = ((forward s.rows x.val).1, !(forward s.rows x.val).2) at turn
  rw [turn]
  obtain ⟨i,b⟩ := forward s.rows x.val
  have cancel : freeValue ([(i,b)] ++ [(i,!b)]) = 1 :=
    FreeGroup.Red.exact.mpr ⟨[],FreeGroup.Red.Step.cons_not.to_red,.refl⟩
  have reverse : freeValue [(i,!b)] = (freeValue [(i,b)])⁻¹ :=
    eq_inv_of_mul_eq_one_right cancel
  rw [reverse, map_inv]

/-- The relabelled paired edges are inverse in the subgroup itself. -/
theorem subgroupLetter_mates (c : Chart s) (x y : Chart.CoreSite (s := s))
    (paired : (x,y) ∈ c.corePairs) : subgroupLetter y = (subgroupLetter x)⁻¹ := by
  have val := restrictPairs_val (· ∈ coreSites s.rows) c.pairs (fun _ hx => c.cover.mem_iff.mp hx)
  have actual : (x.val,y.val) ∈ c.pairs := by
    rw [← val]
    exact List.mem_map_of_mem paired
  obtain ⟨a,b⟩ := sewn_endpoints c _ actual
  apply Subtype.ext
  change transportedLetter y = (transportedLetter x)⁻¹
  unfold transportedLetter
  rw [reverse_mates c x y paired,← a,b]
  group

/-- Endpoint cosets match after twisting along an actual factor seam. -/
theorem twisted_endpoints (c : Chart s) (x : c.FactorSite) (z : Chart.CoreSite (s := s)) :
    after s ((twist Chart.coreRotation x.val (switches c.factorPairs x).val) z).val =
      before s z.val := by
  let y := (switches c.factorPairs x).val
  change after s (Chart.coreRotation (swap x.val y z)).val = before s z.val
  rw [core_rotation_endpoints]
  have sameness : before s y.val = before s x.val := by
    obtain ⟨n,eq⟩ := factor_seam_prefix c x
    exact Quotient.sound ⟨n,eq⟩
  by_cases left : z = x.val
  · rw [left,swap_apply_left]
    exact sameness
  by_cases right : z = y
  · rw [right,swap_apply_right]
    exact sameness.symm
  rw [swap_apply_of_ne_of_ne left right]

private theorem telescope {D G : Type} [Group G] (enter exit letter : D → G)
    (xs : List D) (z : D)
    (chain : (xs ++ [z]).IsChain (fun u v => exit u = enter v)) :
    perimeterValue (fun x => enter x * letter x * (exit x)⁻¹) xs =
      enter (xs.headD z) * perimeterValue letter xs * (enter z)⁻¹ := by
  induction xs with
  | nil => simp [perimeterValue]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.isChain_cons.mp chain
    have next : exit x = enter (xs.headD z) :=
      first _ (by cases xs <;> simp)
    change (enter x * letter x * (exit x)⁻¹) *
      perimeterValue (fun x => enter x * letter x * (exit x)⁻¹) xs =
      enter x * (letter x * perimeterValue letter xs) * (enter z)⁻¹
    rw [ih tail,next]
    simp [mul_assoc]

private theorem coe_readout (xs : List (Chart.CoreSite (s := s))) :
    ((perimeterValue (subgroupLetter (s := s)) xs : boundarySubgroup p) : Ambient) = perimeterValue transportedLetter xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change transportedLetter x * ((perimeterValue subgroupLetter xs : boundarySubgroup p) : Ambient) = _
    rw [ih]
    rfl

/-- On each circuit the relabelling telescopes to a single change of base point. -/
theorem transported_cycle (first : Chart.CoreSite (s := s)) (tail : List (Chart.CoreSite (s := s)))
    (nd : (first :: tail).Nodup)
    (glue : ∀ x ∈ first :: tail, after s (((first :: tail).formPerm x).val) = before s x.val) :
    ((perimeterValue subgroupLetter (first :: tail) : boundarySubgroup p) : Ambient) =
      conj (representative (after s first.val)) (perimeterValue reversedLetter (first :: tail)) := by
  let xs := first :: tail
  have chain : (xs ++ [first]).IsChain
      (fun (u v : Chart.CoreSite (s := s)) =>
        representative (before s u.val) = representative (after s v.val)) := by
    rw [List.isChain_iff_getElem]
    intro i next
    have atI : i < xs.length := by simpa using next
    have edge := glue xs[i] (List.getElem_mem atI)
    change after s ((xs.formPerm xs[i]).val) = _ at edge
    rw [List.formPerm_apply_getElem xs nd i atI] at edge
    rw [List.getElem_append_left atI]
    apply congrArg representative
    by_cases inner : i+1 < xs.length
    · rw [List.getElem_append_left inner]
      simpa only [Nat.mod_eq_of_lt inner] using edge.symm
    · have last : i+1 = xs.length := by omega
      have wrap : (xs ++ [first])[i+1]'next = first := by
        rw [List.getElem_append_right (show xs.length ≤ i+1 by omega)]
        simp only [last,Nat.sub_self,List.getElem_cons_zero]
      let spot : Fin xs.length := ⟨(i+1) % xs.length,Nat.mod_lt _ (by simp [xs])⟩
      let zero : Fin xs.length := ⟨0,by simp [xs]⟩
      have eq : spot = zero := Fin.ext (by change (i+1) % xs.length = 0; rw [last,Nat.mod_self])
      have head : xs[spot] = first := congrArg (fun j : Fin xs.length => xs[j]) eq
      rw [wrap]
      exact (congrArg (fun z : Chart.CoreSite (s := s) => after s z.val) head).symm.trans edge |>.symm
  refine (coe_readout (s := s) xs).trans ?_
  let enter (x : Chart.CoreSite (s := s)) : Ambient := representative (after s x.val)
  let exit (x : Chart.CoreSite (s := s)) : Ambient := representative (before s x.val)
  change perimeterValue (fun x => enter x * reversedLetter (s := s) x * (exit x)⁻¹) xs =
    enter first * perimeterValue (reversedLetter (s := s)) xs * (enter first)⁻¹
  exact telescope enter exit (reversedLetter (s := s)) xs first chain

/-- Twisting the rotation at a factor seam keeps the letter matching planar. -/
theorem factor_seam_euler (c : Chart s) (x : c.FactorSite) :
    eulerDefect (twist Chart.coreRotation x.val (switches c.factorPairs x).val) c.corePairs = 0 := by
  obtain ⟨⟨u,v⟩,edge,atEnd⟩ := List.mem_flatMap.mp (c.factorPairs_cover x)
  have mates := partners c.factorPairs_nodup edge
  have euler := FactorSites.contract_seam Chart.coreRotation c.corePairs Chart.coreFactor
    c.corePairs_nodup c.core_euler edge
  rcases (by simpa using atEnd : x = u ∨ x = v) with rfl | rfl
  · rwa [mates.1]
  · rw [mates.2,twist,swap_comm]
    exact euler

/-- Fuse two circuits at an actual factor seam. If the fused perimeter is
neutral, the reread product contains only the remaining circuits. -/
theorem readout_after_fusion (c : Chart s) (x : c.FactorSite)
    (u v : List (Chart.CoreSite (s := s))) (rest : List (List (Chart.CoreSite (s := s))))
    (nd : ((v ++ [(switches c.factorPairs x).val]) :: (u ++ [x.val]) :: rest).flatten.Nodup)
    (cover : ∀ z : Chart.CoreSite (s := s), z ∈
      ((v ++ [(switches c.factorPairs x).val]) :: (u ++ [x.val]) :: rest).flatten)
    (layout : rotation ((v ++ [(switches c.factorPairs x).val]) :: (u ++ [x.val]) :: rest) =
      Chart.coreRotation)
    (neutral : perimeterValue reversedLetter (u ++ x.val :: v ++ [(switches c.factorPairs x).val]) = 1) :
    ContractionReadout ((rest.map (perimeterValue subgroupLetter)).map Inv.inv) := by
  let y := (switches c.factorPairs x).val
  let fused := u ++ x.val :: v ++ [y]
  have beforeNd : (fused :: rest).flatten.Nodup :=
    (split_slots u v x.val y rest).nodup_iff.mpr nd
  have fusedCover : ∀ z, z ∈ (fused :: rest).flatten := fun z =>
    (split_slots u v x.val y rest).mem_iff.mpr (cover z)
  have rotor : rotation (fused :: rest) = twist Chart.coreRotation x.val y := by
    rw [← layout]
    exact join_rotation u v x.val y rest beforeNd
  have euler : eulerDefect (rotation (fused :: rest)) c.corePairs = 0 := by
    rw [rotor]
    exact factor_seam_euler c x
  have read := planar_readout (fused :: rest) subgroupLetter c.corePairs beforeNd fusedCover
    c.corePairs_nodup euler (subgroupLetter_mates c) (fun z absent => (absent (c.corePairs_cover z)).elim)
  have trivial : perimeterValue subgroupLetter fused = 1 := by
    have nonempty : fused ≠ [] := by simp [fused]
    cases contents : fused with
    | nil => exact (nonempty contents).elim
    | cons a tail =>
      apply Subtype.ext
      have d : (a :: tail).Nodup := by rw [← contents]; exact (List.nodup_append.mp beforeNd).1
      have next (z : Chart.CoreSite (s := s)) (inFused : z ∈ a :: tail) :
          after s (((a :: tail).formPerm z).val) = before s z.val := by
        rw [← contents] at inFused ⊢
        have move := rotation_on beforeNd (List.mem_cons_self (l := rest)) inFused
        rw [← move,rotor]
        exact twisted_endpoints c x z
      have telescope := transported_cycle a tail d next
      rw [← contents,neutral] at telescope
      rw [← contents]
      simpa [conj] using telescope
  change ContractionReadout (perimeterValue subgroupLetter fused :: _) at read
  rw [trivial] at read
  exact read.drop_neutral.inverse

private theorem gaugedFace_mem (f : Ambient × Fin 14) : faceValue markedValue f ∈ boundarySubgroup p := by
  have killed : project (markedValue f.2) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨f.2,rfl⟩)
  change project (faceValue markedValue f) ∈ Subgroup.zpowers _
  rw [show project (faceValue markedValue f) = 1 by simp [faceValue,conj,killed]]
  exact (Subgroup.zpowers _).one_mem

/-- A change of base point for a marked row still projects to one. -/
def gaugedFace (p : Word) (f : Ambient × Fin 14) : boundarySubgroup p :=
  ⟨faceValue markedValue f, gaugedFace_mem f⟩

private def ambientFaces (words : List (boundarySubgroup p × (Ambient × Fin 14))) :
    List (Ambient × Fin 14) :=
  words.map fun f => ((f.1 : Ambient) * f.2.1, f.2.2)

private theorem ambientFaces_value (words : List (boundarySubgroup p × (Ambient × Fin 14))) :
    facesValue markedValue (ambientFaces words) =
      ((basedValue (words.map fun f => (f.1,gaugedFace p f.2)) : boundarySubgroup p) : Ambient) := by
  induction words with
  | nil => rfl
  | cons f rest ih =>
    change faceValue markedValue ((f.1 : Ambient) * f.2.1,f.2.2) *
      facesValue markedValue (ambientFaces rest) =
      ((readoutConj f.1 (gaugedFace p f.2) : boundarySubgroup p) : Ambient) *
      ((basedValue (rest.map fun g => (g.1,gaugedFace p g.2)) : boundarySubgroup p) : Ambient)
    rw [ih]
    change conj ((f.1 : Ambient) * f.2.1) (markedValue f.2.2) * _ =
      conj (f.1 : Ambient) (conj f.2.1 (markedValue f.2.2)) * _
    simp [conj,mul_assoc]

/-- A subgroup readout recovers an ambient face product and an admissible
transversal. Each marked occurrence provides exactly one factor. -/
theorem recover_transversal (tA tB : Ambient) (baseA : tA ∈ boundarySubgroup p)
    (baseB : ∃ j : ℤ, project tB = project (model (freeValue p)) ^ j * h)
    (a b : boundarySubgroup p)
    (aValue : (a : Ambient) = conj tA (model (freeValue p)))
    (bValue : (b : Ambient) = conj tB (model (freeValue q)))
    (faces : List (Ambient × Fin 14))
    (read : BasedProduct (a :: b :: faces.map (gaugedFace p)) 1) :
    ∃ (L : Ambient) (fs : List (Ambient × Fin 14)) (m : ℤ),
      project (model (freeValue p)) ^ m * project L = h ∧
      facesValue markedValue fs = perimeter (model (freeValue p)) (model (freeValue q)) L ∧
      (fs.map Prod.snd).Perm (faces.map Prod.snd) := by
  obtain ⟨stem,words,types,product⟩ := read.two_boundaries
  obtain ⟨labelled,order,values⟩ := label_factors (gaugedFace p) words faces types
  let L := tA⁻¹ * (stem : Ambient) * tB
  let fs := (ambientFaces labelled).map fun f => (tA⁻¹ * f.1,f.2)
  have allowed : tA⁻¹ * (stem : Ambient) ∈ boundarySubgroup p :=
    (boundarySubgroup p).mul_mem ((boundarySubgroup p).inv_mem baseA) stem.property
  obtain ⟨i,winding⟩ := Subgroup.mem_zpowers_iff.mp allowed
  obtain ⟨j,original⟩ := baseB
  have proj : project L = project (model (freeValue p)) ^ (i+j) * h := by
    change project ((tA⁻¹ * (stem : Ambient)) * tB) = _
    rw [map_mul, ← winding, original, zpow_add, mul_assoc]
  refine ⟨L,fs,-(i+j),by rw [proj,zpow_neg,inv_mul_cancel_left],?_,?_⟩
  have productInAmbient := congrArg (fun z : boundarySubgroup p => (z : Ambient))
    ((congrArg basedValue values).trans product)
  · change facesValue markedValue ((ambientFaces labelled).map fun f => (tA⁻¹ * f.1,f.2)) = _
    rw [QfLongAnnularTransversal.conjugated_faces,ambientFaces_value,productInAmbient]
    change conj tA⁻¹ (((a : Ambient) * conj (stem : Ambient) (b : Ambient))⁻¹) = _
    rw [aValue,bValue]
    unfold perimeter conj L
    group
  · simpa only [fs,ambientFaces,List.map_map,Function.comp_def] using order.map (Prod.snd : Ambient × Fin 14 → Fin 14)

/-- A successful rereading with fewer marked occurrences contradicts
minimality of the original annular presentation. -/
theorem no_shorter_readout (s : Presentation p q h) (tA tB : Ambient)
    (baseA : tA ∈ boundarySubgroup p)
    (baseB : ∃ j : ℤ, project tB = project (model (freeValue p)) ^ j * h)
    (a b : boundarySubgroup p)
    (aValue : (a : Ambient) = conj tA (model (freeValue p)))
    (bValue : (b : Ambient) = conj tB (model (freeValue q)))
    (faces : List (Ambient × Fin 14)) (shorter : faces.length < s.faces.length)
    (read : BasedProduct (a :: b :: faces.map (gaugedFace p)) 1) : False := by
  obtain ⟨L,fs,m,projected,product,order⟩ :=
    recover_transversal tA tB baseA baseB a b aValue bValue faces read
  have cost := QfLongAnnularTransversal.minimal_of_boundary_powers s L fs m 0
    (by simpa using projected) product
  have same : fs.length = faces.length := by simpa using order.length_eq
  omega

#print axioms transportedLetter_mem
#print axioms transported_cycle
#print axioms readout_after_fusion
#print axioms recover_transversal
#print axioms no_shorter_readout
#print axioms subgroupLetter_mates
#print axioms twisted_endpoints

end AK3.SSeven.QfLongAnnularSeamRelabel
