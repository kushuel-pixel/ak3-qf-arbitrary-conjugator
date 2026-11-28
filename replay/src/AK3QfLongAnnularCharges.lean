import AK3QfLongAnnularCoordinates
import AK3QfLongCancellationIntervals

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open Equiv QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularRows
open QfLongCancellation QfLongCancellation.FirstReturn
open QfLongCurvatureSewing (forward letterCharge mark_has_row)
open QfLongCurvatureFreeBoundary (Word)
open scoped BigOperators
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s)

local notation "D" => Chart.CoreSite (s := s)
local notation "rot" => Chart.coreRotation (s := s)
local notation "K" => FactorSites.Changes c.factorWalk Chart.coreFactor

/-- The shifted first-return intervals partition the letters of the
non-monochromatic orbits into literal syllables. -/
noncomputable def runCover :
    IntervalPosition rot K ≃ {x : D // Hits rot K (orbitRep rot x)} :=
  (intervalCover rot K).trans
    (Equiv.subtypeEquiv rot (fun x => by rw [← orbit_step rot x]))

theorem runCover_apply (x : c.FactorSite) (i : Fin (runLength c x)) :
    (c.runCover ⟨x,i⟩).val = runLetter c x i := by
  change rot ((rot^i.val) x.val) = (rot^(i.val+1)) x.val
  rw [pow_succ',Perm.mul_apply]

private theorem row_bound (x : D) :
    rowOfLetter x < s.faces.length + 2 + s.auxiliary.length := by
  obtain ⟨r,inRows,_⟩ := mark_has_row s.rows x.val
  exact (length_rows s) ▸ (List.mem_zipIdx' inRows).1

private noncomputable def fifthOrder (j : Fin s.auxiliary.length) :=
  Classical.choice (literal_order_of_read _ _ (auxiliary_read j))

private noncomputable def fifthSlot (j : Fin s.auxiliary.length) :
    Fin 5 ≃ {x : D // rowOfLetter x = s.faces.length + 2 + j.val} :=
  (finCongr (by simp : 5 =
    (List.replicate 5 s.auxiliary[j].2).reverse.length)).trans
    (fifthOrder j).slot

private theorem fifthSlot_read (j : Fin s.auxiliary.length) (i : Fin 5) :
    forward s.rows (fifthSlot j i).val.val = s.auxiliary[j].2 := by
  let k : Fin (List.replicate 5 s.auxiliary[j].2).reverse.length :=
    finCongr (by simp) i
  change forward s.rows ((fifthOrder j).slot k).val.val = _
  rw [(fifthOrder j).reads k]
  apply List.eq_of_mem_replicate
  apply List.mem_reverse.mp
  exact List.getElem_mem _

private abbrev Active (x : D) : Prop := Hits rot K (orbitRep rot x)

/-- The omitted letter occurrences are exactly the five positions
of each recorded auxiliary disc. -/
private noncomputable def fifthCover (pBoth : BothFactors p) (qAllowed : q = [] ∨ BothFactors q) :
    (Fin s.auxiliary.length × Fin 5) ≃ {x : D // ¬ Active c x} := by
  let send (ij : Fin s.auxiliary.length × Fin 5) : {x : D // ¬ Active c x} :=
    ⟨(fifthSlot ij.1 ij.2).val,fun hit => by
      have lt := (hits_iff_original c pBoth qAllowed _).mp hit
      rw [(fifthSlot ij.1 ij.2).property] at lt
      omega⟩
  apply Equiv.ofBijective send
  constructor
  · intro x y eq
    have same := congrArg (fun v : {x : D // ¬ Active c x} => rowOfLetter v.val) eq
    change rowOfLetter (fifthSlot x.1 x.2).val =
      rowOfLetter (fifthSlot y.1 y.2).val at same
    rw [(fifthSlot x.1 x.2).property,(fifthSlot y.1 y.2).property] at same
    have ij : x.1 = y.1 := Fin.ext (by omega)
    rcases x with ⟨j,i⟩
    rcases y with ⟨k,l⟩
    change j = k at ij
    subst k
    have point : (fifthSlot j i).val = (fifthSlot j l).val :=
      congrArg (fun x : {x : D // ¬ Active c x} => x.val) eq
    exact Prod.ext rfl ((fifthSlot j).injective (Subtype.ext point))
  · intro x
    have lo : s.faces.length+2 ≤ rowOfLetter x.val := by
      by_contra! below
      exact x.property ((hits_iff_original c pBoth qAllowed _).mpr below)
    have hi := row_bound x.val
    let j : Fin s.auxiliary.length := ⟨rowOfLetter x.val - (s.faces.length+2),by omega⟩
    have id : rowOfLetter x.val = s.faces.length+2+j.val := by dsimp [j]; omega
    obtain ⟨i,eq⟩ := (fifthSlot j).surjective ⟨x.val,id⟩
    have point : (fifthSlot j i).val = x.val := congrArg Subtype.val eq
    exact ⟨(j,i),Subtype.ext point⟩

/-- A set of coefficient letters is admissible if it contains both
mates and is constant on each same-factor boundary run. -/
structure RunRegion (keep : D → Prop) : Prop where
  paired : ∀ e ∈ c.corePairs, keep e.1 ↔ keep e.2
  along : ∀ x, Chart.coreFactor (rot x) = Chart.coreFactor x → (keep (rot x) ↔ keep x)

private noncomputable def selectedLetter (keep : D → Prop) (g : Fin 2)
    (x : D) : ZMod 5 :=
  @ite (ZMod 5) (keep x) (Classical.propDecidable _)
    (letterCharge g (forward s.rows x.val)) 0

private theorem selectedLetter_pair (keep : D → Prop) (region : RunRegion c keep)
    (g : Fin 2) (x : D) :
    selectedLetter keep g ((switches c.corePairs) x) = - selectedLetter keep g x := by
  classical
  obtain ⟨⟨a,b⟩,he,side⟩ := List.mem_flatMap.mp (c.corePairs_cover x)
  have mate := partners c.corePairs_nodup he
  have opp := c.corePairs_labels he
  have parts (y z : D) (label : Opposite (fun x => forward s.rows x.val) y z)
      (agree : keep y ↔ keep z) :
      selectedLetter keep g z = - selectedLetter keep g y := by
    unfold selectedLetter
    rw [← agree]
    change forward s.rows z.val = ((forward s.rows y.val).1,!(forward s.rows y.val).2) at label
    rw [label]
    rcases value : forward s.rows y.val with ⟨f,s⟩
    by_cases hk : keep y <;> by_cases same : f = g <;> cases s <;>
      simp [hk,same,letterCharge]
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using side : x = a ∨ x = b)
    with rfl | rfl
  · rw [mate.1]
    exact parts _ _ opp (region.paired _ he)
  · rw [mate.2]
    exact parts _ _ opp.symm (region.paired _ he).symm

private theorem selectedLetter_sum (keep : D → Prop) (region : RunRegion c keep)
    (g : Fin 2) [Fintype D] : ∑ x, selectedLetter keep g x = 0 := by
  classical
  let total := ∑ x, selectedLetter keep g x
  have opposite : total = -total := by
    calc
      total = ∑ x, selectedLetter keep g ((switches c.corePairs) x) :=
        (Equiv.sum_comp (switches c.corePairs) (selectedLetter keep g)).symm
      _ = -total := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun x _ => selectedLetter_pair c keep region g x)
  have twice : (2 : ZMod 5) * total = 0 := by
    rw [two_mul,show total+total = (-total)+total from congrArg (·+total) opposite,neg_add_cancel]
  calc
    total = (3 * (2 : ZMod 5)) * total := by rw [show 3 * (2 : ZMod 5) = 1 by decide,one_mul]
    _ = 0 := by rw [mul_assoc,twice,mul_zero]

private theorem fifth_selected (keep : D → Prop) (region : RunRegion c keep)
    (j : Fin s.auxiliary.length) (i : Fin 5) :
    keep (fifthSlot j i).val ↔ keep (fifthSlot j 0).val := by
  let a := (fifthSlot j 0).val
  let b := (fifthSlot j i).val
  have row : rowOfLetter b = rowOfLetter a :=
    (fifthSlot j i).property.trans (fifthSlot j 0).property.symm
  have h : Perm.SameCycle rot a b := (Quotient.exact ((orbit_same_row a b).mpr row)).symm
  obtain ⟨k,_,hit⟩ := h.exists_pow_eq'
  have allColor (m : ℕ) : Chart.coreFactor ((rot^m) a) = s.auxiliary[j].2.1 := by
    have onRow : rowOfLetter ((rot^m) a) = rowOfLetter a :=
      (orbit_same_row a _).mp ((Quotient.sound
        (show Perm.SameCycle rot a ((rot^m) a) from ⟨(m : ℤ),by rw [zpow_natCast]⟩)).symm)
    obtain ⟨l,eq⟩ := (fifthSlot j).surjective ⟨(rot^m) a,onRow.trans (fifthSlot j 0).property⟩
    have site : (fifthSlot j l).val = (rot^m) a := congrArg Subtype.val eq
    rw [← site]
    exact congrArg Prod.fst (fifthSlot_read j l)
  have same (m : ℕ) : keep ((rot^m) a) ↔ keep a := by
    induction m with
    | zero => simp
    | succ m ih =>
      have color := (allColor (m+1)).trans (allColor m).symm
      rw [pow_succ',Perm.mul_apply] at color ⊢
      exact (region.along _ color).trans ih
  change keep b ↔ keep a
  rw [← hit]
  exact same k

private theorem fifth_sum (pBoth : BothFactors p) (qAllowed : q = [] ∨ BothFactors q) (keep : D → Prop) (region : RunRegion c keep)
    (g : Fin 2) [Fintype {x : D // ¬ Active c x}] :
    ∑ x : {x : D // ¬ Active c x}, selectedLetter keep g x.val = 0 := by
  classical
  rw [← Equiv.sum_comp (fifthCover c pBoth qAllowed) (fun x => selectedLetter keep g x.val),
    Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  change (∑ i : Fin 5, selectedLetter keep g (fifthSlot j i).val) = 0
  have eq (i : Fin 5) :
      selectedLetter keep g (fifthSlot j i).val =
        selectedLetter keep g (fifthSlot j 0).val := by
    unfold selectedLetter
    simp only [fifth_selected c keep region j i,fifthSlot_read]
  rw [Finset.sum_congr rfl (fun i _ => eq i)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (show (5 : ZMod 5) = 0 from ZMod.natCast_self 5) ▸ zero_mul _

/-- Modular charge after erasing the fifths and summing each syllable.
This applies to any selection of the actual literal positions that is
closed under the original pairing and the same-factor successors. -/
theorem selected_run_charges (pBoth : BothFactors p) (qAllowed : q = [] ∨ BothFactors q) (keep : D → Prop)
    (region : RunRegion c keep) (g : Fin 2) [Fintype c.FactorSite] :
    (∑ x : c.FactorSite, @ite (ZMod 5) (keep (c.factorRotation x).val)
      (Classical.propDecidable _) (runCharge c g x) 0) = 0 := by
  classical
  let : Fintype D := Fintype.ofFinite _
  let : Fintype {x : D // Active c x} := Fintype.ofFinite _
  let : Fintype {x : D // ¬ Active c x} := Fintype.ofFinite _
  let sum := selectedLetter keep g
  have split := Equiv.sum_comp (Equiv.sumCompl (Active c)) sum
  rw [Fintype.sum_sum_type] at split
  change (∑ x : {x : D // Active c x}, sum x.val) +
    (∑ x : {x : D // ¬ Active c x}, sum x.val) = (∑ x, sum x) at split
  have lost : ∑ x : {x : D // ¬ Active c x}, sum x.val = 0 :=
    fifth_sum c pBoth qAllowed keep region g
  have all : ∑ x, sum x = 0 := selectedLetter_sum c keep region g
  have active : ∑ x : {x : D // Active c x}, sum x.val = 0 := by
    rwa [lost,add_zero,all] at split
  let : Fintype (IntervalPosition rot K) := inferInstance
  have shift := Equiv.sum_comp c.runCover (fun x => sum x.val)
  rw [active,Fintype.sum_sigma] at shift
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans shift
  have caseAt (i : Fin (runLength c x)) :
      keep (runLetter c x i) ↔ keep (c.factorRotation x).val :=
    Iff.of_eq (runInvariant c keep (fun y eq => propext (region.along y eq)) x i)
  by_cases h : keep (c.factorRotation x).val
  · simp only [h,ite_true,c.runCover_apply,sum,selectedLetter,caseAt]
    rfl
  · simp only [h,ite_false,c.runCover_apply,sum,selectedLetter,caseAt,Finset.sum_const_zero]

end AK3.SSeven.QfLongAnnularFactor.Chart
