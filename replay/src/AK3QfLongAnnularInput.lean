import AK3QfLongAnnularCertificate
import AK3QfLongCurvatureWordCore
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

namespace AK3.SSeven.QfLongAnnularInput

open QfLongAnnularCertificate (Row factor)
open QfLongCurvatureFreeBoundary (Word freeValue based padStem padded_rows_value)
open QfLongCurvatureSewing (Rows Sewing Mark marks marks_letters sew)

set_option autoImplicit false
set_option maxRecDepth 20000

abbrev C5 := Multiplicative (ZMod 5)
abbrev Ambient := Monoid.Coprod C5 C5
abbrev Free := FreeGroup (Fin 2)
abbrev Tape := List (Bool × ℕ)

def embed (b : Bool) : C5 →* Ambient :=
  if b then Monoid.Coprod.inr else Monoid.Coprod.inl

def gen (b : Bool) : Ambient := embed b (Multiplicative.ofAdd 1)

theorem gen_five (b : Bool) : gen b ^ 5 = 1 := by
  rw [gen, ← map_pow]
  exact map_one _

theorem gen_pow (b : Bool) (n : ℕ) :
    gen b ^ n = embed b (Multiplicative.ofAdd (n : ZMod 5)) := by
  rw [gen, ← map_pow]
  congr 1
  change n • (1 : ZMod 5) = (n : ZMod 5)
  simp

def cyclicHom {G : Type*} [Group G] (x : G) (h : x ^ 5 = 1) : C5 →* G where
  toFun a := x ^ (Multiplicative.toAdd a).val
  map_one' := pow_zero _
  map_mul' a b := by
    change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
      x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h]

theorem cyclicHom_one {G : Type*} [Group G] (x : G) (h : x ^ 5 = 1) :
    cyclicHom x h (Multiplicative.ofAdd 1) = x := pow_one _

def tape (f : Row) : Tape :=
  (QfLongAnnularData.digits[f.val]!.toList.zipIdx).map fun (e,i) => (factor f i,e)

def readTape (xs : Tape) : Ambient := (xs.map fun (b,e) => gen b ^ e).prod

def expand (xs : Tape) : Word :=
  xs.flatMap fun (b,e) => List.replicate e (if b then 1 else 0, true)

def rowWord (f : Row) : Word := expand (tape f)
def rowValue (f : Row) : Ambient := readTape (tape f)
def markRow (i : Fin 14) : Row := ⟨i.val,i.isLt.trans (by decide)⟩
def flip (i : Fin 14) : Fin 14 := ![1,0,3,2,5,4,7,6,9,8,11,10,13,12] i
def markedValue (i : Fin 14) : Ambient := rowValue (markRow i)

def P : Ambient := rowValue 14
def W : Ambient := (rowValue 16)⁻¹
def vStem : Ambient := readTape [(false,4),(true,3),(false,2)]
def V : Ambient := vStem * W * vStem⁻¹

def invTape (xs : Tape) : Tape := xs.reverse.map fun (b,e) => (b,5-e)

private theorem inv_gen_pow (b : Bool) {n : ℕ} (h : n ≤ 5) : gen b ^ (5-n) = (gen b ^ n)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel h, gen_five]

theorem readTape_inv (xs : Tape) (small : ∀ x ∈ xs, x.2 ≤ 5) :
    readTape (invTape xs) = (readTape xs)⁻¹ := by
  induction xs with
  | nil => simp [readTape,invTape]
  | cons x xs ih =>
    have exp := inv_gen_pow x.1 (small x (by simp))
    have tail := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    simp only [readTape,invTape,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one,mul_inv_rev] at tail ⊢
    change _ * gen x.1 ^ (5-x.2) = _
    rw [tail, exp]

private theorem tape_small : ∀ f : Row, ∀ x ∈ tape f, x.2 ≤ 5 := by
  decide +kernel

private theorem flip_tape : ∀ i : Fin 14, tape (markRow (flip i)) = invTape (tape (markRow i)) := by
  decide +kernel

theorem marked_inverse (i : Fin 14) : markedValue (flip i) = (markedValue i)⁻¹ := by
  simp only [markedValue, rowValue, flip_tape, readTape_inv _ (tape_small _)]

theorem negativeP : rowValue 15 = P⁻¹ := by
  have h : tape 15 = invTape (tape 14) := by decide +kernel
  simp only [rowValue, P, h, readTape_inv _ (tape_small _)]

theorem P_eq : P = gen true ^ 2 * gen false ^ 3 := by
  have row : tape 14 = [(true,2),(false,3)] := by decide +kernel
  simp [P, rowValue, row, readTape]

def rawV : Tape :=
  [(false,4),(true,3),(false,2),(true,4),(false,1),(true,3),(false,1),(true,2),
   (false,3),(true,3),(false,1),(true,3),(false,1),(true,2),(false,1),(true,3),
   (false,2),(true,4),(false,4),(true,2),(false,1)]

theorem readTape_append (xs ys : Tape) : readTape (xs ++ ys) = readTape xs * readTape ys := by
  simp [readTape]

/-- The conjugated cyclic row represents the original shortA3_2 tape. -/
theorem V_eq : V = readTape rawV := by
  let stem : Tape := [(false,4),(true,3),(false,2)]
  let middle := (invTape (tape 16)).dropLast
  have last : invTape (tape 16) = middle ++ [(false,1)] := by decide +kernel
  have invStem : invTape stem = [(false,3),(true,2),(false,1)] := by decide +kernel
  have raw : rawV = stem ++ middle ++ [(false,4),(true,2),(false,1)] := by decide +kernel
  have small : ∀ x ∈ stem, x.2 ≤ 5 := by decide +kernel
  change readTape stem * (readTape (tape 16))⁻¹ * (readTape stem)⁻¹ = readTape rawV
  rw [← readTape_inv _ (tape_small 16), ← readTape_inv stem small, last, invStem, raw]
  simp only [readTape_append, mul_assoc]
  simp only [readTape, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, pow_one]
  rw [← mul_assoc (gen false) (gen false ^ 3)]
  exact congrArg (fun x : Ambient =>
    (List.map (fun s : Bool × ℕ => gen s.1 ^ s.2) stem).prod *
    ((List.map (fun s : Bool × ℕ => gen s.1 ^ s.2) middle).prod *
      (x * (gen true ^ 2 * gen false)))) (pow_succ' (gen false) 3).symm

def relatorKernel : Subgroup Ambient := Subgroup.normalClosure (Set.range markedValue)
instance : relatorKernel.Normal := Subgroup.normalClosure_normal

def positiveRow (i : Fin 7) : Fin 14 := ⟨2*i.val, by omega⟩

theorem relatorKernel_eq_positive :
    relatorKernel = Subgroup.normalClosure (Set.range (markedValue ∘ positiveRow)) := by
  have classify : ∀ i : Fin 14, ∃ j : Fin 7, i = positiveRow j ∨ i = flip (positiveRow j) := by
    decide +kernel
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,same | same⟩ := classify i
    · subst i
      exact Subgroup.subset_normalClosure ⟨j,rfl⟩
    · subst i
      rw [marked_inverse]
      exact inv_mem (Subgroup.subset_normalClosure ⟨j,rfl⟩)
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    exact Subgroup.subset_normalClosure ⟨positiveRow i,rfl⟩

abbrev Qf := Ambient ⧸ relatorKernel
def project : Ambient →* Qf := QuotientGroup.mk' relatorKernel

def conj {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹

def faceValue {G I : Type*} [Group G] (r : I → G) (f : G × I) : G := conj f.1 (r f.2)
def facesValue {G I : Type*} [Group G] (r : I → G) (fs : List (G × I)) : G :=
  (fs.map (faceValue r)).prod

private theorem faces_append {G I : Type*} [Group G] (r : I → G) (fs gs : List (G × I)) :
    facesValue r (fs ++ gs) = facesValue r fs * facesValue r gs := by
  simp [facesValue]

private theorem faces_inv {G I : Type*} [Group G] (r : I → G) (flip : I → I)
    (inv : ∀ i, r (flip i) = (r i)⁻¹) (fs : List (G × I)) :
    facesValue r (fs.reverse.map fun f => (f.1,flip f.2)) = (facesValue r fs)⁻¹ := by
  induction fs with
  | nil => simp [facesValue]
  | cons f fs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_singleton,faces_append,ih]
    simp [facesValue,faceValue,conj,inv,mul_assoc]

theorem finite_faces {G I : Type*} [Group G] (r : I → G) (flip : I → I)
    (inv : ∀ i, r (flip i) = (r i)⁻¹) {x : G}
    (h : x ∈ Subgroup.normalClosure (Set.range r)) :
    ∃ fs : List (G × I), facesValue r fs = x := by
  apply Subgroup.closure_induction (k := Group.conjugatesOfSet (Set.range r)) (x := x)
    (p := fun g _ => ∃ fs : List (G × I), facesValue r fs = g) _ _ _ _ h
  · intro g hg
    obtain ⟨_,⟨i,rfl⟩,hg⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨c,eq⟩ := isConj_iff.mp hg
    exact ⟨[(c,i)], by simpa [facesValue,faceValue,conj] using eq⟩
  · exact ⟨[],rfl⟩
  · rintro a b _ _ ⟨as,rfl⟩ ⟨bs,rfl⟩
    exact ⟨as++bs, faces_append r as bs⟩
  · rintro a _ ⟨fs,rfl⟩
    exact ⟨_, faces_inv r flip inv fs⟩

def perimeter (p q H : Ambient) : Ambient := (p * conj H q)⁻¹

/-- Open an annulus at a lift of its chosen transversal. Each occurrence
of an extra relator appears as one separate signed face. -/
theorem faces_of_relation {p q H : Ambient}
    (relation : project p * conj (project H) (project q) = 1) :
    ∃ fs : List (Ambient × Fin 14), facesValue markedValue fs = perimeter p q H := by
  apply finite_faces markedValue flip marked_inverse
  apply (QuotientGroup.eq_one_iff _).mp
  change project (perimeter p q H) = 1
  simpa [perimeter,conj] using congrArg (fun x : Qf => x⁻¹) relation

theorem least_faces_of_relation {p q : Ambient} {h : Qf}
    (relation : project p * conj h (project q) = 1) :
    ∃ (H : Ambient) (fs : List (Ambient × Fin 14)),
      project H = h ∧ facesValue markedValue fs = perimeter p q H ∧
      ∀ L other, project L = h → facesValue markedValue other = perimeter p q L →
        fs.length ≤ other.length := by
  classical
  obtain ⟨H,lift⟩ := QuotientGroup.mk'_surjective relatorKernel h
  change project H = h at lift
  obtain ⟨fs,eq⟩ := faces_of_relation (p := p) (q := q) (H := H) (by rwa [lift])
  have existsCount : ∃ n, ∃ (L : Ambient) (fs : List (Ambient × Fin 14)),
      fs.length = n ∧ project L = h ∧ facesValue markedValue fs = perimeter p q L :=
    ⟨fs.length,H,fs,rfl,lift,eq⟩
  obtain ⟨L,least,count,rep,eq⟩ := Nat.find_spec existsCount
  refine ⟨L,least,rep,eq,?_⟩
  intro otherLift other sameLift same
  rw [count]
  exact Nat.find_min' existsCount ⟨otherLift,other,rfl,sameLift,same⟩

def model : Free →* Ambient :=
  FreeGroup.lift fun i => gen (i == 1)

@[simp] theorem model_generator (i : Fin 2) : model (FreeGroup.of i) = gen (i == 1) := by
  simp [model]

abbrev FifthTag := Fin 2 × Bool
def fifthWord (i : FifthTag) : Word := List.replicate 5 i
def fifthValue (i : FifthTag) : Free := freeValue (fifthWord i)
def fifthFlip (i : FifthTag) : FifthTag := (i.1,!i.2)

private theorem free_append (a b : Word) :
    freeValue (a ++ b) = freeValue a * freeValue b := rfl

private theorem based_value (stem core : Word) :
    freeValue (based stem core) = conj (freeValue stem) (freeValue core) := rfl

private theorem replicate_value (i : FifthTag) (n : ℕ) :
    freeValue (List.replicate n i) = (freeValue [i]) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change freeValue ([i] ++ List.replicate n i) = _
    rw [free_append, ih, pow_succ']

private theorem fifth_inverse (i : FifthTag) :
    fifthValue (fifthFlip i) = (fifthValue i)⁻¹ := by
  change freeValue (List.replicate 5 (i.1,!i.2)) = (freeValue (List.replicate 5 i))⁻¹
  rw [replicate_value, replicate_value, ← inv_pow]
  rfl

theorem fifth_model (i : FifthTag) : model (fifthValue i) = 1 := by
  rw [fifthValue, fifthWord, replicate_value, map_pow]
  rcases i with ⟨i, sign⟩
  cases sign
  · change model ((FreeGroup.of i)⁻¹) ^ 5 = 1
    rw [map_inv, inv_pow, model_generator, gen_five, inv_one]
  · change model (FreeGroup.of i) ^ 5 = 1
    rw [model_generator, gen_five]

def fifthKernel : Subgroup Free := Subgroup.normalClosure (Set.range fifthValue)
instance : fifthKernel.Normal := Subgroup.normalClosure_normal
abbrev FifthQuotient := Free ⧸ fifthKernel
def fifthProject : Free →* FifthQuotient := QuotientGroup.mk' fifthKernel

private theorem fifth_project_generator (i : Fin 2) : fifthProject (FreeGroup.of i) ^ 5 = 1 := by
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).2
  apply Subgroup.subset_normalClosure
  refine ⟨(i,true), ?_⟩
  rw [fifthValue,fifthWord,replicate_value]
  rfl

def toFifth : Ambient →* FifthQuotient :=
  Monoid.Coprod.lift (cyclicHom (fifthProject (FreeGroup.of 0)) (fifth_project_generator 0))
    (cyclicHom (fifthProject (FreeGroup.of 1)) (fifth_project_generator 1))

private theorem toFifth_embed (b : Bool) (a : C5) :
    toFifth (embed b a) =
      fifthProject (FreeGroup.of (if b then 1 else 0)) ^ (Multiplicative.toAdd a).val := by
  cases b <;> simp [toFifth,embed] <;> rfl

theorem toFifth_model (x : Free) : toFifth (model x) = fifthProject x := by
  have hom : toFifth.comp model = fifthProject := by
    apply FreeGroup.ext_hom
    intro i
    change toFifth (model (FreeGroup.of i)) = fifthProject (FreeGroup.of i)
    have valOne : (1 : ZMod 5).val = 1 := by decide +kernel
    fin_cases i <;> simp [gen,toFifth_embed,valOne]
  exact DFunLike.congr_fun hom x

def fromFifth : FifthQuotient →* Ambient :=
  QuotientGroup.lift fifthKernel model (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨i,rfl⟩
    exact fifth_model i))

private theorem fromFifth_toFifth (g : Ambient) : fromFifth (toFifth g) = g := by
  have recover (b : Bool) (x : C5) : fromFifth (toFifth (embed b x)) = embed b x := by
    rw [toFifth_embed, map_pow]
    change (model (FreeGroup.of (if b then 1 else 0))) ^ (Multiplicative.toAdd x).val = _
    cases b <;> simp [gen_pow]
  have hom : fromFifth.comp toFifth = MonoidHom.id Ambient := by
    apply Monoid.Coprod.hom_ext
    · ext x
      exact recover false x
    · ext x
      exact recover true x
  exact DFunLike.congr_fun hom g

theorem literal_lift (g : Ambient) : ∃ w : Word, model (freeValue w) = g := by
  obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective fifthKernel (toFifth g)
  obtain ⟨w,hw⟩ := Quot.exists_rep z
  refine ⟨w, ?_⟩
  change freeValue w = z at hw
  rw [hw, ← fromFifth_toFifth g, ← hz]
  rfl

theorem model_expand (xs : Tape) : model (freeValue (expand xs)) = readTape xs := by
  induction xs with
  | nil => exact map_one _
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    change model (freeValue (List.replicate e ((if b then 1 else 0),true) ++ expand xs)) =
      gen b ^ e * readTape xs
    rw [free_append, map_mul, ih, replicate_value, map_pow]
    change model (FreeGroup.of (if b then 1 else 0)) ^ e * readTape xs = _
    cases b <;> simp

theorem model_row (f : Row) : model (freeValue (rowWord f)) = rowValue f := model_expand _

def rowProduct (rows : Rows) : Free :=
  freeValue (rows.flatMap fun r => based r.1 r.2)

theorem rowProduct_cons (r : Word × Word) (rows : Rows) :
    rowProduct (r::rows) = conj (freeValue r.1) (freeValue r.2) * rowProduct rows := by
  simp only [rowProduct,List.flatMap_cons,free_append,based_value]

theorem rowProduct_append (a b : Rows) :
    rowProduct (a++b) = rowProduct a * rowProduct b := by
  simp only [rowProduct,List.flatMap_append,free_append]

private theorem map_conj {G K : Type*} [Group G] [Group K] (φ : G →* K) (a b : G) :
    φ (conj a b) = conj (φ a) (φ b) := by
  simp [conj]

def literalFaces {G I : Type*} (word : I → Word) (stems : List Word) (faces : List (G × I)) :
    Rows := (stems.zip faces).map fun (s,f) => (s,word f.2)

private theorem lift_faces {G I : Type*} [Group G] (φ : Free →* G)
    (lift : ∀ g : G, ∃ w : Word, φ (freeValue w) = g)
    (word : I → Word) (r : I → G) (read : ∀ i, φ (freeValue (word i)) = r i)
    (faces : List (G × I)) :
    ∃ stems : List Word, stems.length = faces.length ∧
      stems.map (fun w => φ (freeValue w)) = faces.map Prod.fst ∧
      φ (rowProduct (literalFaces word stems faces)) = facesValue r faces := by
  induction faces with
  | nil => exact ⟨[],rfl,rfl,map_one _⟩
  | cons f fs ih =>
    obtain ⟨ss,len,stems,eq⟩ := ih
    obtain ⟨s,hs⟩ := lift f.1
    refine ⟨s::ss,by simp [len],by simp only [List.map_cons,hs,stems],?_⟩
    change φ (rowProduct ((s,word f.2)::literalFaces word ss fs)) =
      conj f.1 (r f.2) * facesValue r fs
    rw [rowProduct_cons,map_mul,eq,map_conj,hs,read]

def markedWord (i : Fin 14) : Word := rowWord (markRow i)

private theorem model_marked (i : Fin 14) : model (freeValue (markedWord i)) = markedValue i :=
  model_expand _

def markedRows (stems : List Word) (faces : List (Ambient × Fin 14)) : Rows :=
  literalFaces markedWord stems faces

def annularRows (p q H : Word) (stems : List Word) (faces : List (Ambient × Fin 14))
    (fifths : Rows) : Rows :=
  ([],p)::(H,q)::(markedRows stems faces ++ fifths)

def paddedRows (rows : Rows) : Rows := rows.map (fun r => (padStem r.1,r.2))

theorem padded_rows_cores (rows : Rows) : (paddedRows rows).map Prod.snd = rows.map Prod.snd := by
  rw [paddedRows,List.map_map]
  rfl

theorem annular_rows_core (p q H : Word) (stems : List Word) (faces : List (Ambient × Fin 14))
    (fifths : Rows) (count : stems.length = faces.length) :
    (annularRows p q H stems faces fifths).map Prod.snd =
      p :: q :: (faces.map (fun f => markedWord f.2) ++ fifths.map Prod.snd) := by
  simp only [annularRows, List.map_cons,List.map_append,markedRows,literalFaces,List.map_map,
    Function.comp_def]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun fs : List (Ambient × Fin 14) =>
      p :: q :: (fs.map (fun f => markedWord f.2) ++ fifths.map Prod.snd))
      (List.map_snd_zip (l₁ := stems) (l₂ := faces) (by rw [count]))

/-- Two distinguished literal rows, preserving the chosen transversal.
The only other rows are the signed relation occurrences and fifth-power
correction discs. -/
theorem sewn_of_faces (p q H : Word) (p_nonempty : p ≠ [])
    (faces : List (Ambient × Fin 14))
    (equation : facesValue markedValue faces =
      perimeter (model (freeValue p)) (model (freeValue q)) (model (freeValue H))) :
    ∃ (stems : List Word) (aux : List (Free × FifthTag)) (auxStems : List Word),
      stems.length = faces.length ∧ auxStems.length = aux.length ∧
      stems.map (fun w => model (freeValue w)) = faces.map Prod.fst ∧
      Nonempty (Sewing (paddedRows (annularRows p q H stems faces (literalFaces fifthWord auxStems aux)))) := by
  obtain ⟨stems,len,stemValues,markedEq⟩ := lift_faces model literal_lift markedWord markedValue model_marked faces
  let pre := annularRows p q H stems faces []
  have neutral : model (rowProduct pre) = 1 := by
    simp only [pre,annularRows,List.append_nil,rowProduct_cons, map_mul,map_conj]
    change conj (model 1) (model (freeValue p)) *
      (conj (model (freeValue H)) (model (freeValue q)) *
        model (rowProduct (markedRows stems faces))) = 1
    change model (rowProduct (markedRows stems faces)) = _ at markedEq
    rw [markedEq,equation,perimeter,map_one]
    simp only [conj,one_mul,inv_one,mul_one]
    rw [← mul_assoc,mul_inv_cancel]
  have fifth : (rowProduct pre)⁻¹ ∈ fifthKernel := by
    apply (QuotientGroup.eq_one_iff _).1
    change fifthProject (rowProduct pre)⁻¹ = 1
    rw [map_inv, ← toFifth_model, neutral, map_one, inv_one]
  obtain ⟨aux,auxEq⟩ := finite_faces fifthValue fifthFlip fifth_inverse fifth
  obtain ⟨auxStems,auxLen,_,readAux⟩ := lift_faces (MonoidHom.id Free)
    (fun g => Quot.exists_rep g) fifthWord fifthValue (fun _ => rfl) aux
  let chart := annularRows p q H stems faces (literalFaces fifthWord auxStems aux)
  have chartEq : rowProduct chart = 1 := by
    have shape : chart = pre ++ literalFaces fifthWord auxStems aux := by
      simp [chart, pre, annularRows]
    rw [shape]
    rw [rowProduct_append]
    change rowProduct (literalFaces fifthWord auxStems aux) = _ at readAux
    rw [readAux,auxEq,mul_inv_cancel]
  have positive : marks (paddedRows chart) ≠ [] := by
    intro empty
    have v := marks_letters (paddedRows chart)
    rw [empty] at v
    change [] = based (padStem []) p ++ _ at v
    have inner := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp v.symm).1).1
    exact p_nonempty ((List.append_eq_nil_iff.mp inner).2)
  have eq : freeValue ((marks (paddedRows chart)).map Mark.letter) = freeValue [] := by
    rw [marks_letters, paddedRows,List.flatMap_map]
    rw [padded_rows_value]
    exact chartEq
  obtain ⟨_,red,done⟩ := FreeGroup.Red.exact.mp eq
  exact ⟨stems,aux,auxStems,len,auxLen,stemValues,sew _ positive ((FreeGroup.Red.nil_iff.mp done) ▸ red)⟩

/-- The input to the annular compression. Minimality is among all
lifts of the specified quotient transversal. -/
structure Presentation (p q : Word) (h : Qf) where
  transversal : Word
  faces : List (Ambient × Fin 14)
  stems : List Word
  auxiliary : List (Free × FifthTag)
  auxiliaryStems : List Word
  projected : project (model (freeValue transversal)) = h
  equation : facesValue markedValue faces =
    perimeter (model (freeValue p)) (model (freeValue q)) (model (freeValue transversal))
  minimal : ∀ H fs, project H = h →
    facesValue markedValue fs = perimeter (model (freeValue p)) (model (freeValue q)) H →
    faces.length ≤ fs.length
  markedCount : stems.length = faces.length
  auxiliaryCount : auxiliaryStems.length = auxiliary.length
  stemValues : stems.map (fun w => model (freeValue w)) = faces.map Prod.fst
  sewn : Sewing (paddedRows (annularRows p q transversal stems faces
    (literalFaces fifthWord auxiliaryStems auxiliary)))

theorem presentation (p q : Word) (h : Qf) (p_nonempty : p ≠ [])
    (relation : project (model (freeValue p)) * conj h (project (model (freeValue q))) = 1) :
    Nonempty (Presentation p q h) := by
  obtain ⟨H,fs,lift,eq,least⟩ := least_faces_of_relation relation
  obtain ⟨w,read⟩ := literal_lift H
  rw [← read] at lift eq
  obtain ⟨stems, aux, auxStems, count, auxCount, stemValues, ⟨s⟩⟩ := sewn_of_faces p q w p_nonempty fs eq
  exact ⟨⟨w,fs,stems,aux,auxStems,lift,eq,least,count,auxCount,stemValues,s⟩⟩

/-- The literal stem of each marked occurrence represents that
occurrence's original conjugator in the ambient free product. -/
theorem Presentation.markedStem_value {p q : Word} {h : Qf} (s : Presentation p q h)
    (i : Fin s.faces.length) :
    model (freeValue (s.stems[i.val]'(by rw [s.markedCount]; exact i.isLt))) = s.faces[i].1 := by
  have bound : i.val < s.stems.length := by rw [s.markedCount]; exact i.isLt
  have same := congrArg (fun l : List Ambient => l[i.val]?) s.stemValues
  simpa only [List.getElem?_map, List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq, Fin.getElem_fin] using same

def powerRow (a : ℤ) : Row := if a < 0 then 15 else 14

def powerWord (a : ℤ) : Word := (List.replicate a.natAbs (rowWord (powerRow a))).flatten

private theorem model_repeat (w : Word) (n : ℕ) :
    model (freeValue ((List.replicate n w).flatten)) = (model (freeValue w)) ^ n := by
  induction n with
  | zero => exact (map_one _).trans (pow_zero _).symm
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons, free_append,map_mul,ih,pow_succ']

theorem model_power (a : ℤ) : model (freeValue (powerWord a)) = P ^ a := by
  rw [powerWord, model_repeat, model_row]
  cases a with
  | ofNat n =>
    have h : ¬ (n : ℤ) < 0 := not_lt.mpr (Int.natCast_nonneg n)
    simp [powerRow, P, h]
  | negSucc n =>
    rw [powerRow, ite_eq_left (by omega), negativeP, inv_pow]
    rfl

private theorem wordP_nonempty : rowWord 14 ≠ [] := by decide +kernel

private theorem power_nonempty {a : ℤ} (nonzero : a ≠ 0) : powerWord a ≠ [] := by
  have n := Int.natAbs_pos.mpr nonzero
  have word_nonempty : rowWord (powerRow a) ≠ [] := by
    unfold powerRow
    split <;> decide +kernel
  unfold powerWord
  cases h : a.natAbs with
  | zero => omega
  | succ m =>
    rw [List.replicate_succ,List.flatten_cons]
    intro empty
    exact word_nonempty (List.append_eq_nil_iff.mp empty).1

theorem centralizer_presentation (h : Qf) (comm : Commute (project P) h) :
    Nonempty (Presentation (rowWord 14) (rowWord 15) h) := by
  apply presentation _ _ h wordP_nonempty
  rw [model_row, model_row, negativeP, map_inv]
  change project P * (h * (project P)⁻¹ * h⁻¹) = 1
  calc
    _ = (project P * h) * (project P)⁻¹ * h⁻¹ := by group
    _ = 1 := by rw [comm.eq]; group

theorem comparison_presentation (a : ℤ) (h : Qf) (a_ne_zero : a ≠ 0)
    (comparison : conj h (project V) = (project P) ^ a) :
    Nonempty (Presentation (powerWord a) (rowWord 16) (h * project vStem)) := by
  apply presentation _ _ _ (power_nonempty a_ne_zero)
  rw [model_power, model_row, map_zpow, ← comparison]
  have row : project (rowValue 16) = (project W)⁻¹ := by simp [W]
  rw [row]
  simp only [V, conj, map_mul,map_inv]
  group

abbrev Presentation.rows {p q : Word} {h : Qf} (s : Presentation p q h) : Rows :=
  paddedRows (annularRows p q s.transversal s.stems s.faces
    (literalFaces fifthWord s.auxiliaryStems s.auxiliary))

theorem Presentation.stems_nonempty {p q : Word} {h : Qf} (s : Presentation p q h)
    {r : Word × Word} (member : r ∈ s.rows) : r.1 ≠ [] := by
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  simp [padStem]

theorem Presentation.core_words {p q : Word} {h : Qf} (s : Presentation p q h) :
    s.rows.map Prod.snd =
      p :: q :: (s.faces.map (fun f => markedWord f.2) ++
        s.auxiliary.map (fun f => fifthWord f.2)) := by
  change (paddedRows _).map Prod.snd = _
  rw [padded_rows_cores,annular_rows_core _ _ _ _ _ _ s.markedCount]
  simp only [literalFaces,List.map_map,Function.comp_def]
  have zip := List.map_snd_zip (l₁ := s.auxiliaryStems) (l₂ := s.auxiliary)
    (by rw [s.auxiliaryCount])
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun fs : List (Free × FifthTag) => p :: q ::
      (s.faces.map (fun f => markedWord f.2) ++ fs.map (fun f => fifthWord f.2))) zip

open QfLongCancellation
open QfLongCurvatureSewing (Position coreSites forward)

/-- Sewn matching on the original and auxiliary core rows, with zero
Euler defect and both specified boundary occurrences still present. -/
theorem Presentation.core_matching {p q : Word} {h : Qf} (s : Presentation p q h) :
    ∃ pairs : List (Position s.rows × Position s.rows),
      SpliceRun s.sewn.outer s.sewn.seams pairs ∧
      (ends pairs).Perm (coreSites s.rows) ∧
      (∀ e ∈ pairs, Opposite (forward s.rows) e.1 e.2) ∧
      eulerDefect (rotation s.sewn.innerCycles) pairs = 0 := by
  obtain ⟨pairs,run,cover,labels⟩ := s.sewn.core_matching
  exact ⟨pairs,run,cover,labels,s.sewn.splice_euler_zero run⟩

#print axioms faces_of_relation
#print axioms least_faces_of_relation
#print axioms sewn_of_faces
#print axioms centralizer_presentation
#print axioms comparison_presentation
#print axioms Presentation.core_matching

end AK3.SSeven.QfLongAnnularInput
