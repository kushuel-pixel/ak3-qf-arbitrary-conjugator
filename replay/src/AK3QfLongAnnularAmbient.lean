import AK3QfLongAnnularInput
import Mathlib.GroupTheory.CoprodI

namespace AK3.SSeven.QfLongAnnularAmbient

open QfLongAnnularInput
set_option autoImplicit false
set_option maxRecDepth 20000

private def yPerm : Equiv.Perm (Fin 5) where
  toFun := ![1,2,3,4,0]
  invFun := ![4,0,1,2,3]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def uPerm : Equiv.Perm (Fin 5) where
  toFun := ![1,2,4,0,3]
  invFun := ![3,0,1,4,2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def perm (b : Bool) : Equiv.Perm (Fin 5) := if b then uPerm else yPerm

private theorem perm_five (b : Bool) : perm b ^ 5 = 1 := by
  cases b <;> decide +kernel

private def observe : Ambient →* Equiv.Perm (Fin 5) :=
  Monoid.Coprod.lift (cyclicHom (perm false) (perm_five false))
    (cyclicHom (perm true) (perm_five true))

private theorem observe_gen (b : Bool) : observe (gen b) = perm b := by
  cases b <;> simp [observe,gen,embed,cyclicHom_one]

private theorem observe_tape (w : Tape) :
    observe (readTape w) = (w.map fun (b,e) => perm b ^ e).prod := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    change observe (gen x.1 ^ x.2 * readTape w) = perm x.1 ^ x.2 *
      (w.map fun (b,e) => perm b ^ e).prod
    rw [map_mul, map_pow, observe_gen, ih]

private theorem observe_P_square : (observe P) ^ 2 = 1 := by
  rw [P_eq, map_mul, map_pow, map_pow, observe_gen, observe_gen]
  decide +kernel

private theorem observe_V_square : (observe V) ^ 2 ≠ 1 := by
  rw [V_eq, observe_tape]
  decide +kernel

/-- The image of every power of P has square one, while the image of V
has a nontrivial square. -/
theorem comparison_ne (a : ℤ) (h : Ambient) : conj h V ≠ P ^ a := by
  intro equation
  have h1 : (observe P ^ a) ^ 2 = 1 := by
    calc
      (observe P ^ a) ^ 2 = (observe P ^ (2 : ℕ)) ^ a := by
        rw [← zpow_natCast (observe P ^ a), ← zpow_natCast (observe P), ← zpow_mul, ← zpow_mul, mul_comm a]
      _ = 1 := by rw [observe_P_square, one_zpow]
  have h2 := congrArg (fun g => (observe g) ^ 2) equation
  have conj_square : (conj (observe h) (observe V)) ^ 2 =
      conj (observe h) ((observe V) ^ 2) := by simp only [conj,pow_two]; group
  change (observe (conj h V)) ^ 2 = (observe (P ^ a)) ^ 2 at h2
  rw [show observe (conj h V) = conj (observe h) (observe V) by simp [conj],
    conj_square, map_zpow, h1] at h2
  have eq := congrArg (fun g => (observe h)⁻¹ * g * observe h) h2
  exact observe_V_square (by simpa [conj, mul_assoc] using eq)

abbrev Syl := Bool × ZMod 5
abbrev Factors (_ : Bool) := C5
abbrev Indexed := Monoid.CoprodI Factors
abbrev IndexedWord := Monoid.CoprodI.Word Factors

private def into : Ambient →* Indexed :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (M := Factors) (i := false))
    (Monoid.CoprodI.of (M := Factors) (i := true))

private def out : Indexed →* Ambient := Monoid.CoprodI.lift embed

private theorem out_into (g : Ambient) : out (into g) = g := by
  have eq : out.comp into = MonoidHom.id Ambient := by
    apply Monoid.Coprod.hom_ext <;> ext x <;> simp [into,out,embed,Monoid.CoprodI.lift_of]
  exact DFunLike.congr_fun eq g

private def pack (s : Syl) : (Σ b, Factors b) := ⟨s.1, Multiplicative.ofAdd s.2⟩
private def unpack (s : Σ b, Factors b) : Syl := (s.1, Multiplicative.toAdd s.2)

private def read (w : List Syl) : Ambient :=
  (w.map fun x => embed x.1 (Multiplicative.ofAdd x.2)).prod

private def Reduced (w : List Syl) : Prop :=
  w.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ w, a.2 ≠ 0

private def toWord (w : List Syl) (h : Reduced w) : IndexedWord where
  toList := w.map pack
  ne_one := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact h.2 a ha
  chain_ne := (List.isChain_map pack).mpr h.1

private theorem word_read (w : List Syl) (h : Reduced w) : (toWord w h).prod = into (read w) := by
  unfold Monoid.CoprodI.Word.prod read toWord
  simp only [List.map_map,map_list_prod, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro x _
  rcases x with ⟨b,e⟩
  cases b <;> simp [pack, into, embed]

private theorem read_injective {u v : List Syl} (uReduced : Reduced u) (vReduced : Reduced v)
    (eq : read u = read v) : u = v := by
  have same : toWord u uReduced = toWord v vReduced :=
    (Monoid.CoprodI.Word.equiv (M := Factors)).symm.injective
      (show (toWord u uReduced).prod = (toWord v vReduced).prod by rw [word_read,word_read,eq])
  have words := congrArg (fun w : IndexedWord => w.toList.map unpack) same
  have unpackPack : unpack ∘ pack = id := funext fun a => rfl
  have simplify (w : List Syl) (h : Reduced w) :
      (toWord w h).toList.map unpack = w := by
    change (w.map pack).map unpack = w
    rw [List.map_map,unpackPack,List.map_id]
  exact (simplify u uReduced).symm.trans (words.trans (simplify v vReduced))

private theorem exists_reduced (g : Ambient) : ∃ w : List Syl, Reduced w ∧ read w = g := by
  let iw := Monoid.CoprodI.Word.equiv (M := Factors) (into g)
  refine ⟨iw.toList.map unpack, ⟨(List.isChain_map unpack).mpr iw.chain_ne, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact iw.ne_one a ha
  · have roundtrip : out iw.prod = g := by
      rw [show iw.prod = into g from (Monoid.CoprodI.Word.equiv (M := Factors)).symm_apply_apply _,
        out_into]
    rw [← roundtrip]
    unfold read Monoid.CoprodI.Word.prod
    simp only [List.map_map,map_list_prod,Function.comp_def]
    simp [out,unpack,Monoid.CoprodI.lift_of]

private theorem read_append (w v : List Syl) : read (w ++ v) = read w * read v := by
  simp [read]

private theorem read_cons (a : Syl) (w : List Syl) :
    read (a::w) = embed a.1 (Multiplicative.ofAdd a.2) * read w := rfl

private theorem merge (x y : Syl) (same : x.1 = y.1) (w : List Syl) :
    read (x::y::w) = read ((x.1,x.2+y.2)::w) := by
  simp only [read_cons, ← same, ← mul_assoc, ← map_mul]
  rfl

private theorem ignore_zero (x : Syl) (zero : x.2 = 0) (w : List Syl) :
    read (x::w) = read w := by
  rw [read_cons,zero,show Multiplicative.ofAdd (0 : ZMod 5) = 1 from rfl,map_one,one_mul]

/-- Every list of syllables has a reduced representative no longer
than the list it starts from. -/
private theorem reduce_le (w : List Syl) : ∃ r : List Syl,
    Reduced r ∧ read r = read w ∧ r.length ≤ w.length := by
  induction w with
  | nil => exact ⟨[], ⟨by simp,by simp⟩, rfl, by simp⟩
  | cons a w ih =>
    obtain ⟨r,red,eq,len⟩ := ih
    have one : read (a::r) = read (a::w) := by rw [read_cons,read_cons,eq]
    by_cases a0 : a.2 = 0
    · exact ⟨r,red, (ignore_zero a a0 r).symm.trans one, by simp; omega⟩
    cases r with
    | nil =>
      exact ⟨[a],⟨by simp, by simpa using a0⟩,one,by simp⟩
    | cons b tail =>
      have rest : Reduced tail :=
        ⟨(List.isChain_cons.mp red.1).2, fun x hx => red.2 x (List.mem_cons_of_mem _ hx)⟩
      by_cases same : a.1 = b.1
      · let c : Syl := (a.1,a.2+b.2)
        have step : read (c::tail) = read (a::w) := (merge a b same tail).symm.trans one
        by_cases c0 : c.2 = 0
        · exact ⟨tail,rest,(ignore_zero c c0 tail).symm.trans step,by simp at len ⊢; omega⟩
        · refine ⟨c::tail,⟨?_,?_⟩,step,by simp at len ⊢; omega⟩
          · have h := (List.isChain_cons.mp red.1).1
            exact List.isChain_cons.mpr ⟨fun x hx => by simpa [c,same] using h x hx, rest.1⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | inTail
            · exact c0
            · exact rest.2 x inTail
      · exact ⟨a::b::tail,⟨List.isChain_cons_cons.mpr ⟨same,red.1⟩,
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ a0) (red.2 x)⟩,one,
          Nat.succ_le_succ len⟩

private theorem reduced_append {u v : List Syl} (hu : Reduced u) (hv : Reduced v)
    (seam : ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a.1 ≠ b.1) : Reduced (u++v) :=
  ⟨List.isChain_append.mpr ⟨hu.1,hv.1,seam⟩, fun x hx =>
    (List.mem_append.mp hx).elim (hu.2 x) (hv.2 x)⟩

private theorem list_commutes_pair {A : Type} (x y : A) (different : x ≠ y) (w : List A)
    (eq : [x,y] ++ w = w ++ [x,y]) : ∃ n, w = (List.replicate n [x,y]).flatten := by
  induction w using List.twoStepInduction with
  | nil => exact ⟨0,rfl⟩
  | singleton z =>
    change x :: y :: z :: [] = z :: x :: y :: [] at eq
    exact (different (List.cons.inj (List.cons.inj eq).2).1.symm).elim
  | cons_cons a b tail ih _ =>
    change x :: y :: a :: b :: tail = a :: b :: (tail ++ [x,y]) at eq
    have first := (List.cons.inj eq).1
    have second := (List.cons.inj (List.cons.inj eq).2).1
    subst a
    subst b
    obtain ⟨n,hn⟩ := ih (List.cons.inj (List.cons.inj eq).2).2
    exact ⟨n+1, by rw [List.replicate_succ,List.flatten_cons]; exact congrArg ([x,y] ++ ·) hn⟩

private theorem read_replicate (w : List Syl) (n : ℕ) :
    read ((List.replicate n w).flatten) = (read w) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,read_append,ih,pow_succ']

private theorem begins_cycle (x y : Syl) (opposite : x.1 ≠ y.1)
    (x0 : x.2 ≠ 0) (y0 : y.2 ≠ 0) (a : Syl) (w : List Syl) (start : a.1 = x.1)
    (red : Reduced (a::w)) (comm : Commute (read [x,y]) (read (a::w))) :
    ∃ n : ℕ, read (a::w) = (read [x,y]) ^ n := by
  have base : Reduced [x,y] := ⟨by simpa using opposite, by simp [x0,y0]⟩
  have left : Reduced ([x,y] ++ a::w) := reduced_append base red (by
    simp [start,Ne.symm opposite])
  have reads : read ([x,y] ++ a::w) = read ((a::w) ++ [x,y]) := by
    rw [read_append,read_append]
    exact comm.eq
  let l := a::w
  have nonempty : l ≠ [] := by simp [l]
  let b := l.getLast nonempty
  have split : l.dropLast ++ [b] = l := List.dropLast_append_getLast nonempty
  have last : b.1 ≠ x.1 := by
    intro same
    let short := l.dropLast ++ (b.1,b.2+x.2) :: [y]
    have shortEq : read short = read (l ++ [x,y]) := by
      rw [← split, List.append_assoc, read_append, read_append]
      exact congrArg (read l.dropLast * ·) (merge b x same [y]).symm
    obtain ⟨r,rr,eq,bound⟩ := reduce_le short
    have all : ([x,y] ++ a::w) = r :=
      read_injective left rr (reads.trans (shortEq.symm.trans eq.symm))
    have lengths := congrArg List.length all
    simp [short, l] at bound lengths
    omega
  have right : Reduced ((a::w) ++ [x,y]) := reduced_append red base (by
    change ∀ c ∈ l.getLast?, ∀ d ∈ ([x,y] : List Syl).head?, c.1 ≠ d.1
    simpa [List.getLast?_eq_some_getLast nonempty,b] using last)
  obtain ⟨n,hn⟩ := list_commutes_pair x y (fun eq => opposite (congrArg Prod.fst eq)) (a::w)
    (read_injective left right reads)
  exact ⟨n,by rw [hn,read_replicate]⟩

private theorem read_P : read [(true,2),(false,3)] = P := by
  rw [P_eq]
  simp only [read,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,gen_pow]
  rfl

private theorem read_P_inverse : read [(false,2),(true,3)] = P⁻¹ := by
  rw [← negativeP]
  have tape15 : tape 15 = [(false,2),(true,3)] := by decide +kernel
  simp [rowValue,tape15,read,readTape,gen_pow]

/-- A reduced commuting word is a power of the two-syllable word in
the orientation selected by its first factor. -/
theorem centralizer_power (h : Ambient) (comm : Commute P h) :
    ∃ a : ℤ, P ^ a = h := by
  obtain ⟨w,red,rfl⟩ := exists_reduced h
  cases w with
  | nil => exact ⟨0, rfl⟩
  | cons s w =>
    cases first : s.1
    · have rotates : Commute (read [(false,2),(true,3)]) (read (s::w)) := by
        rw [read_P_inverse]
        exact comm.inv_left
      obtain ⟨n,power⟩ := begins_cycle (false,2) (true,3) (by decide) (by decide) (by decide)
        s w first red rotates
      rw [read_P_inverse,inv_pow] at power
      exact ⟨-(n : ℤ),by simpa only [zpow_neg,zpow_natCast] using power.symm⟩
    · have rotates : Commute (read [(true,2),(false,3)]) (read (s::w)) := by
        rw [read_P]
        exact comm
      obtain ⟨n,power⟩ := begins_cycle (true,2) (false,3) (by decide) (by decide) (by decide)
        s w first red rotates
      rw [read_P] at power
      exact ⟨n,by simpa only [zpow_natCast] using power.symm⟩

#print axioms comparison_ne
#print axioms centralizer_power

end AK3.SSeven.QfLongAnnularAmbient
