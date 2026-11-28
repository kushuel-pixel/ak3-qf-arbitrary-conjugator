import AK3QfLongCancellationReconstruction

namespace AK3.SSeven.QfLongCurvatureReconstruction

set_option autoImplicit false

def readoutConj {G : Type} [Group G] (c g : G) : G := c * g * c⁻¹

variable {G : Type} [Group G]

def basedValue (l : List (G × G)) : G := (l.map (fun x => readoutConj x.1 x.2)).prod

/-- The list records every boundary occurrence with its multiplicity.
Each occurrence may be conjugated independently and the order may change. -/
def BasedProduct (l : List G) (g : G) : Prop :=
  ∃ words : List (G × G), (words.map Prod.snd).Perm l ∧ basedValue words = g

omit [Group G] in
theorem label_factors {I : Type} (value : I → G) (words : List (G × G)) (labels : List I)
    (types : (words.map Prod.snd).Perm (labels.map value)) :
    ∃ fs : List (G × I), (fs.map Prod.snd).Perm labels ∧
      fs.map (fun a => (a.1,value a.2)) = words := by
  induction words generalizing labels with
  | nil =>
    have empty : labels = [] := List.length_eq_zero_iff.mp (by simpa using types.length_eq.symm)
    exact ⟨[],by simp [empty],rfl⟩
  | cons w words ih =>
    obtain ⟨i,found,typeEq⟩ := List.mem_map.mp (types.mem_iff.mp List.mem_cons_self)
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem found
    have reorder : (pre ++ i :: post).Perm (i :: (pre++post)) := List.perm_middle
    have remaining : (words.map Prod.snd).Perm ((pre++post).map value) := by
      have head := types.trans (reorder.map value)
      exact List.Perm.cons_inv (by simpa only [List.map_cons,typeEq] using head)
    obtain ⟨fs,order,read⟩ := ih _ remaining
    exact ⟨(w.1,i)::fs,(order.cons i).trans reorder.symm,
      by simp only [List.map_cons,typeEq,read,Prod.mk.eta]⟩

namespace BasedProduct

private theorem mul_value (a b : List (G × G)) :
    basedValue (a++b) = basedValue a * basedValue b := by
  simp [basedValue]

private theorem conj_value (x : G) (l : List (G × G)) :
    basedValue (l.map (fun y => (x*y.1,y.2))) = readoutConj x (basedValue l) := by
  induction l with
  | nil => simp [basedValue,readoutConj]
  | cons a l ih =>
    change readoutConj (x*a.1) a.2 * basedValue (l.map (fun y => (x*y.1,y.2))) =
      readoutConj x (readoutConj a.1 a.2 * basedValue l)
    rw [ih]
    simp [readoutConj,mul_assoc]

theorem perm {l k : List G} {g : G} (proof : BasedProduct l g) (order : l.Perm k) :
    BasedProduct k g := by
  obtain ⟨words,types,value⟩ := proof
  exact ⟨words,types.trans order,value⟩

theorem mul {l k : List G} {g h : G} (left : BasedProduct l g) (right : BasedProduct k h) :
    BasedProduct (l++k) (g*h) := by
  obtain ⟨a,typesA,valA⟩ := left
  obtain ⟨b,typesB,valB⟩ := right
  exact ⟨a++b,by simpa only [List.map_append] using typesA.append typesB,
    (mul_value a b).trans (congrArg₂ (· * ·) valA valB)⟩

theorem conjugate {l : List G} {g : G} (proof : BasedProduct l g) (stem : G) :
    BasedProduct l (readoutConj stem g) := by
  obtain ⟨words,types,value⟩ := proof
  refine ⟨words.map (fun a => (stem*a.1,a.2)),?_,(conj_value stem words).trans (congrArg _ value)⟩
  simpa only [List.map_map,Function.comp_def] using types

theorem single (g : G) : BasedProduct [g] g :=
  ⟨[(1,g)],List.Perm.refl _,by simp [basedValue,readoutConj]⟩

theorem nil : BasedProduct [] (1 : G) :=
  ⟨[],List.Perm.refl _,rfl⟩

private theorem select_occurrence {g u : G} {l : List G} (proof : BasedProduct (u::l) g) :
    ∃ (stem : G) (pre post : List (G × G)), ((pre++post).map Prod.snd).Perm l ∧
      basedValue pre * readoutConj stem u * basedValue post = g := by
  obtain ⟨words,types,value⟩ := proof
  obtain ⟨⟨stem,read⟩,here,eq⟩ := List.mem_map.mp (types.mem_iff.mpr List.mem_cons_self)
  change read = u at eq
  subst read
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem here
  have order : ((pre ++ (stem,u) :: post).map Prod.snd).Perm
      (u :: (pre ++ post).map Prod.snd) :=
    List.perm_middle.map Prod.snd
  refine ⟨stem,pre,post,List.Perm.cons_inv (order.symm.trans types),?_⟩
  rw [mul_value] at value
  simpa only [basedValue,List.map_cons,List.prod_cons,mul_assoc] using value

/-- Isolate the value at a specified boundary in a readout of value one. -/
theorem root {u : G} {l : List G} (proof : BasedProduct (u::l) 1) :
    BasedProduct l u⁻¹ := by
  obtain ⟨stem,pre,post,types,eq⟩ := select_occurrence proof
  let base := basedValue pre
  let rest := basedValue post
  have moved : readoutConj (base*stem) u * (base*rest) = 1 := by
    simpa [base,rest,readoutConj,mul_assoc] using eq
  have other : base*rest = (readoutConj (base*stem) u)⁻¹ := eq_inv_of_mul_eq_one_right moved
  have unbased : BasedProduct l (base*rest) := ⟨pre++post,types,mul_value _ _⟩
  have result := unbased.conjugate (base*stem)⁻¹
  rw [other] at result
  simpa [readoutConj,mul_assoc] using result

/-- Read two distinguished boundaries against the other factors.
The recovered stem lies in the same group as the readout. -/
theorem two_boundaries {a b : G} {l : List G} (read : BasedProduct (a :: b :: l) 1) :
    ∃ stem : G, BasedProduct l ((a * readoutConj stem b)⁻¹) := by
  obtain ⟨stem,pre,post,types,eq⟩ := select_occurrence read.root
  let t := basedValue pre * stem
  refine ⟨t,pre++post,types,?_⟩
  have read : readoutConj t b * (basedValue pre * basedValue post) = a⁻¹ := by
    simpa [t,readoutConj,mul_assoc] using eq
  rw [mul_value, mul_inv_rev, ← read]
  simp

/-- Reverse a contraction joining two different boundary cycles. -/
theorem undo_join {u v g : G} {l : List G} (proof : BasedProduct ((u*v)::l) g) :
    BasedProduct (u::v::l) g := by
  obtain ⟨stem,pre,post,types,eq⟩ := select_occurrence proof
  refine ⟨pre ++ (stem,u) :: (stem,v) :: post,?_,?_⟩
  · have first : (pre ++ (stem,u) :: (stem,v) :: post).Perm
        ((stem,u) :: (pre ++ (stem,v) :: post)) := List.perm_middle
    exact (first.map Prod.snd).trans
      (.cons u ((List.perm_middle.map Prod.snd).trans (.cons v types)))
  · rw [mul_value]
    change basedValue pre * (readoutConj stem u * (readoutConj stem v * basedValue post)) = g
    simpa only [readoutConj,mul_assoc,inv_mul_cancel_left] using eq

/-- Reverse a contraction splitting one perimeter. The two new
components can be read independently, and the original edge transports
the second readout back to the first. -/
theorem undo_split {u v seam : G} {a b : List G}
    (left : BasedProduct (u::a) 1) (right : BasedProduct (v::b) 1) :
    BasedProduct ((u * seam * v * seam⁻¹)::(b++a)) 1 := by
  have tails := (right.root.conjugate seam).mul left.root
  have restored := (single (u * seam * v * seam⁻¹)).mul tails
  simpa [readoutConj,mul_assoc] using restored

/-- A neutral fused boundary contributes no factor to the recovered
presentation. Removing it leaves every other boundary occurrence. -/
theorem omit_neutral {g : G} {l : List G} (proof : BasedProduct (1::l) g) :
    BasedProduct l g := by
  obtain ⟨_,pre,post,types,eq⟩ := select_occurrence proof
  exact ⟨pre++post,types,by simpa [mul_value,readoutConj] using eq⟩

theorem omit_neutrals {g : G} {l : List G} (count : ℕ)
    (proof : BasedProduct (List.replicate count 1 ++ l) g) : BasedProduct l g := by
  induction count with
  | zero => exact proof
  | succ k ih => exact ih (omit_neutral proof)

end BasedProduct

/-- The reverse algebra of an exhausted planar contraction. The split
rule has separate subtrees for the two components created by a loop
edge. The join rule simply expands the joined perimeter. -/
inductive ContractionReadout : List G → Prop where
  | empty : ContractionReadout []
  | neutral {l : List G} : ContractionReadout l → ContractionReadout (1::l)
  | perm {a b : List G} : a.Perm b → ContractionReadout a → ContractionReadout b
  | rotate {g : G} {l : List G} (stem : G) :
      ContractionReadout (g::l) → ContractionReadout (readoutConj stem g :: l)
  | join {a b : G} {l : List G} :
      ContractionReadout ((a*b)::l) → ContractionReadout (a::b::l)
  | split {u v : G} {a b : List G} (seam : G) :
      ContractionReadout (u::a) → ContractionReadout (v::b) →
        ContractionReadout ((u * seam * v * seam⁻¹)::(b++a))
  | union {a b : List G} : ContractionReadout a → ContractionReadout b → ContractionReadout (a++b)

theorem ContractionReadout.based {l : List G} (proof : ContractionReadout l) : BasedProduct l 1 := by
  induction proof with
  | empty => exact BasedProduct.nil
  | neutral _ ih => simpa only [List.singleton_append,one_mul] using (BasedProduct.single (1 : G)).mul ih
  | perm order _ ih => exact ih.perm order
  | @rotate g l stem _ ih =>
    have h := (BasedProduct.single (readoutConj stem g)).mul (ih.root.conjugate stem)
    simpa [readoutConj,mul_assoc] using h
  | join _ ih => exact ih.undo_join
  | split _ _ _ left right => exact left.undo_split right
  | union _ _ left right => simpa only [mul_one] using left.mul right

section Perimeters

variable {D : Type} [DecidableEq D]

def perimeterValue (label : D → G) (slots : List D) : G := (slots.map label).prod

def clearSeam (label : D → G) (a b : D) (x : D) : G :=
  if x = a ∨ x = b then 1 else label x

private theorem clear_off (label : D → G) (a b : D) (slots : List D)
    (off : a ∉ slots ∧ b ∉ slots) :
    perimeterValue (clearSeam label a b) slots = perimeterValue label slots := by
  unfold perimeterValue
  congr 1
  apply List.map_congr_left
  intro x mem
  have na : x ≠ a := fun h => off.1 (h ▸ mem)
  have nb : x ≠ b := fun h => off.2 (h ▸ mem)
  simp [clearSeam,na,nb]

/-- A joined boundary can be expanded at the two matched positions.
The seams are still present as identity slots in the new circuit. -/
theorem ContractionReadout.of_joined_perimeter (label : D → G) (a b : D)
    (u v : List D) (rest : List G) (outside : (a ∉ u ∧ b ∉ u) ∧ (a ∉ v ∧ b ∉ v))
    (inverse : label b = (label a)⁻¹)
    (read : ContractionReadout (perimeterValue (clearSeam label a b) (u ++ a :: v ++ [b]) :: rest)) :
    ContractionReadout (perimeterValue label (u++[a]) :: perimeterValue label (b::v) :: rest) := by
  have value : perimeterValue (clearSeam label a b) (u ++ a :: v ++ [b]) =
      perimeterValue label (u++[a]) * perimeterValue label (b::v) := by
    have U := clear_off label a b u outside.1
    have V := clear_off label a b v outside.2
    unfold perimeterValue at U V ⊢
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one] at *
    rw [U,V,inverse]
    simp [clearSeam,mul_assoc]
  rw [value] at read
  exact .join read

/-- In the split case the two new circuits have independent readouts.
Putting them back uses precisely the original label on the first end. -/
theorem ContractionReadout.of_split_perimeter (label : D → G) (a b : D) (u v : List D)
    (left right : List G) (outside : (a ∉ u ∧ b ∉ u) ∧ (a ∉ v ∧ b ∉ v))
    (inverse : label b = (label a)⁻¹)
    (A : ContractionReadout (perimeterValue (clearSeam label a b) (u++[a]) :: left))
    (B : ContractionReadout (perimeterValue (clearSeam label a b) (v++[b]) :: right)) :
    ContractionReadout (perimeterValue label (u ++ a :: v ++ [b]) :: (right++left)) := by
  have U := clear_off label a b u outside.1
  have V := clear_off label a b v outside.2
  unfold perimeterValue at U V A B ⊢
  simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
    List.prod_nil,mul_one] at A B ⊢
  simp [clearSeam,U,V] at A B
  rw [inverse]
  simpa only [mul_assoc] using ContractionReadout.split (label a) A B

end Perimeters

end AK3.SSeven.QfLongCurvatureReconstruction
