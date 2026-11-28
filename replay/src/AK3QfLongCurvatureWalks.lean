import AK3QfLongEndpointCurvature

namespace AK3.SSeven.QfLongCurvatureWalks

set_option autoImplicit false

structure Graph (n : ℕ) where
  charge : Vector (ZMod 5) n
  edge : Vector (Vector ℤ n) n

def Graph.residue {n : ℕ} (g : Graph n) (a : Fin n) : ZMod 5 := g.charge[a]
def Graph.weight {n : ℕ} (g : Graph n) (a b : Fin n) : ℤ := g.edge[a][b]

abbrev Table (n : ℕ) := Vector (Vector (Vector ℤ n) n) 5

private def tabulate {n : ℕ} (f : ZMod 5 → Fin n → Fin n → ℤ) : Table n :=
  Vector.ofFn (fun i : Fin 5 => Vector.ofFn (fun a => Vector.ofFn (f (i.val : ZMod 5) a)))

def read {n : ℕ} (t : Table n) (q : ZMod 5) (a b : Fin n) : ℤ :=
  (t[q.val]'(ZMod.val_lt q))[a][b]

@[simp] private theorem read_tabulate {n : ℕ} (f : ZMod 5 → Fin n → Fin n → ℤ)
    (q : ZMod 5) (a b : Fin n) : read (tabulate f) q a b = f q a b := by
  simp [read, tabulate]

def floorWeight : ℤ := -1000000000000

/-- The matrix stores upper bounds, so a finite floor can stand for a missing path. -/
def initial (n : ℕ) : Table n :=
  tabulate (fun q a b => if q = 0 ∧ a = b then 0 else floorWeight)

def advance {n : ℕ} (g : Graph n) (table : Table n) : Table n :=
  let corners := List.finRange n
  Vector.ofFn (fun q : Fin 5 => Vector.ofFn (fun a : Fin n =>
    let partials := Vector.ofFn (fun b : Fin n => read table ((q.val : ZMod 5) - g.residue b) a b)
    Vector.ofFn (fun c : Fin n =>
      corners.foldl (fun best b => max best (partials[b] + g.weight b c)) floorWeight)))

@[simp] private theorem read_advance {n : ℕ} (g : Graph n) (table : Table n)
    (q : ZMod 5) (a c : Fin n) :
    read (advance g table) q a c = (List.finRange n).foldl
      (fun best b => max best (read table (q - g.residue b) a b + g.weight b c)) floorWeight := by
  simp [read, advance]

def oneStep {n : ℕ} (g : Graph n) : Table n :=
  tabulate (fun q a b => if q = g.residue a then g.weight a b else floorWeight)

def tableAt {n : ℕ} (g : Graph n) : ℕ → Table n
  | 0 => initial n
  | 1 => oneStep g
  | k+2 => advance g (tableAt g (k+1))

/-- Actual edge weights are allowed to be smaller than the stored maximum. -/
inductive Walk {n : ℕ} (g : Graph n) : ℕ → Fin n → Fin n → ZMod 5 → ℤ → Prop where
  | nil (a : Fin n) : Walk g 0 a a 0 0
  | snoc {k : ℕ} {a b c : Fin n} {q : ZMod 5} {w v : ℤ}
      (prior : Walk g k a b q w) (edgeLe : v ≤ g.weight b c) :
      Walk g (k+1) a c (q + g.residue b) (w+v)

theorem le_max_fold {α : Type} (f : α → ℤ) (xs : List α) (base : ℤ)
    {x : α} (member : x ∈ xs) : f x ≤ xs.foldl (fun a q => max a (f q)) base := by
  have base_le (ys : List α) (a : ℤ) :
      a ≤ ys.foldl (fun b q => max b (f q)) a := by
    induction ys generalizing a with
    | nil => exact le_rfl
    | cons y ys ih => exact (le_max_left _ _).trans (ih _)
  induction xs generalizing base with
  | nil => cases member
  | cons y ys ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact (le_max_right _ _).trans (base_le ys _)
    · exact ih _ inTail

theorem Walk.bounded {n : ℕ} {g : Graph n} {k : ℕ}
    {a b : Fin n} {q : ZMod 5} {w : ℤ} (path : Walk g k a b q w) :
    w ≤ read (tableAt g k) q a b := by
  induction path with
  | nil a => simp [tableAt, initial]
  | @snoc k a b c q w v path edgeLe ih =>
    cases k with
    | zero => cases path; simpa [tableAt, oneStep] using edgeLe
    | succ k =>
      rw [tableAt, read_advance]
      have bound := le_max_fold
        (fun j => read (tableAt g (k+1)) (q + g.residue b - g.residue j) a j + g.weight j c)
        (List.finRange n) floorWeight (List.mem_finRange b)
      rw [add_sub_cancel_right] at bound
      exact (add_le_add ih edgeLe).trans bound

theorem Walk.split {n : ℕ} {g : Graph n} {l r : ℕ} {a c : Fin n}
    {q : ZMod 5} {w : ℤ} (path : Walk g (l+r) a c q w) :
    ∃ (b : Fin n) (u v : ZMod 5) (x y : ℤ),
      Walk g l a b u x ∧ Walk g r b c v y ∧ q = u + v ∧ w = x + y := by
  induction r generalizing c q w with
  | zero => exact ⟨c,q,0,w,0,path,.nil c,by simp,by simp⟩
  | succ r ih =>
    cases path with
    | @snoc k a b c q w v prior edgeLe =>
      obtain ⟨middle,u,t,x,y,left,right,charges,weights⟩ := ih prior
      exact ⟨middle,u,t+g.residue b,x,y+v,left,.snoc right edgeLe,
        by rw [charges,add_assoc],by rw [weights,add_assoc]⟩

def combined {n : ℕ} (left right : Table n) (bound : ℤ) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => (List.finRange 5).all
    fun q => let r : ZMod 5 := (q.val : ℕ)
             decide (read left r a b + read right (-r) b a ≤ bound)

def check {n : ℕ} (g : Graph n) (D : ℤ) : Bool :=
  let edges := (List.finRange n).all fun a =>
    (List.finRange n).all fun b => decide (3 * g.weight a b ≤ 2 * D)
  let one := oneStep g
  let two := advance g one
  let three := advance g two
  edges && combined one two D && combined two two (2*D) && combined two three (3*D)

theorem edge_bound {n : ℕ} {g : Graph n} {D : ℤ} (checked : check g D = true)
    (a b : Fin n) : 3 * g.weight a b ≤ 2 * D := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  exact checked.1.1.1 a (List.mem_finRange a) b (List.mem_finRange b)

private theorem concat_bound {n : ℕ} {g : Graph n} {l r : ℕ} {D w : ℤ}
    {a : Fin n} (checked : combined (tableAt g l) (tableAt g r) D = true)
    (path : Walk g (l+r) a a 0 w) : w ≤ D := by
  obtain ⟨b,u,v,x,y,left,right,hq,hw⟩ := path.split
  have hv : v = -u := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hq.symm
  rw [hv] at right
  have h : read (tableAt g l) u a b + read (tableAt g r) (-u) b a ≤ D := by
    simp only [combined, List.all_eq_true, decide_eq_true_eq] at checked
    let i : Fin 5 := ⟨u.val,ZMod.val_lt u⟩
    simpa [i] using checked a (List.mem_finRange a) b (List.mem_finRange b) i (List.mem_finRange i)
  rw [hw]
  exact (add_le_add left.bounded right.bounded).trans h

theorem closed_bound {n : ℕ} {g : Graph n} {D : ℤ} (checked : check g D = true)
    {k : ℕ} (low : 3 ≤ k) (high : k ≤ 5) {a : Fin n} {w : ℤ}
    (path : Walk g k a a 0 w) : w ≤ ((k : ℤ) - 2) * D := by
  simp only [check, Bool.and_eq_true] at checked
  have h : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with rfl | rfl | rfl
  · norm_num
    exact concat_bound (l := 1) (r := 2) checked.1.1.2 path
  · norm_num
    exact concat_bound (l := 2) (r := 2) checked.1.2 path
  · norm_num
    exact concat_bound (l := 2) (r := 3) checked.2 path

end AK3.SSeven.QfLongCurvatureWalks
