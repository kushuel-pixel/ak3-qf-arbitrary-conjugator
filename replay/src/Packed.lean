import Anchored

namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks

set_option autoImplicit false

/-- Integers in the certificate are encoded in fixed-width fields.
An external generator supplies these candidates. The Lean checks decode
and check each value using the kernel. -/
def unpack (row k : ℕ) : ℤ :=
  Int.ofNat ((row >>> (41*k)) % 2199023255552) - 1000000000000

structure PackedGraph (n : ℕ) where
  rows : Vector ℕ n
  charges : ℕ

def PackedGraph.score {n : ℕ} (g : PackedGraph n) (a b : Fin n) : ℤ :=
  unpack g.rows[a] b.val

def PackedGraph.residue {n : ℕ} (g : PackedGraph n) (a : Fin n) : ZMod 5 :=
  (((g.charges >>> (3*a.val)) % 8) : ℕ)

def PackedGraph.graph {n : ℕ} (g : PackedGraph n) : Graph n :=
  ⟨Vector.ofFn g.residue, Vector.ofFn (fun a => Vector.ofFn (g.score a))⟩

@[simp] theorem PackedGraph.weight_eq {n : ℕ} (g : PackedGraph n) (a b : Fin n) :
    g.graph.weight a b = g.score a b := by simp [PackedGraph.graph, Graph.weight]

@[simp] theorem PackedGraph.residue_eq {n : ℕ} (g : PackedGraph n) (a : Fin n) :
    g.graph.residue a = g.residue a := by simp [PackedGraph.graph, Graph.residue]

structure PackedSteps (n : ℕ) where
  forward : Vector ℕ n
  backward : Vector ℕ n

def PackedSteps.out {n : ℕ} (t : PackedSteps n) (b : Fin n) (q : ZMod 5) : ℤ :=
  unpack t.forward[b] q.val

def PackedSteps.back {n : ℕ} (t : PackedSteps n) (b : Fin n) (q : ZMod 5) : ℤ :=
  unpack t.backward[b] q.val

def PackedSteps.steps {n : ℕ} (t : PackedSteps n) : TwoStep n :=
  ⟨Vector.ofFn (fun b => Vector.ofFn fun i : Fin 5 => unpack t.forward[b] i.val),
   Vector.ofFn (fun b => Vector.ofFn fun i : Fin 5 => unpack t.backward[b] i.val)⟩

@[simp] theorem PackedSteps.out_eq {n : ℕ} (t : PackedSteps n) (b : Fin n) (q : ZMod 5) :
    t.steps.out b q = t.out b q := by simp [PackedSteps.steps, TwoStep.out, PackedSteps.out]

@[simp] theorem PackedSteps.back_eq {n : ℕ} (t : PackedSteps n) (b : Fin n) (q : ZMod 5) :
    t.steps.back b q = t.back b q := by simp [PackedSteps.steps, TwoStep.back, PackedSteps.back]

def middleChecked {n : ℕ} (g : PackedGraph n) (a b : Fin n) (t : PackedSteps n) : Bool :=
  (List.finRange n).all fun c =>
    decide (g.score a b + g.score b c ≤ t.out c (g.residue a + g.residue b)) &&
    decide (g.score c b + g.score b a ≤ t.back c (g.residue c + g.residue b))

theorem twoChecked_packed {n : ℕ} {g : PackedGraph n} {a : Fin n} {t : PackedSteps n}
    (mids : ∀ b : Fin n, middleChecked g a b t = true) :
    twoChecked g.graph a t.steps = true := by
  simp only [twoChecked, PackedGraph.weight_eq, PackedGraph.residue_eq, PackedSteps.out_eq,
    PackedSteps.back_eq, List.all_eq_true]
  intro b _
  simpa only [middleChecked, List.all_eq_true] using mids b

def packed3 {n : ℕ} (g : PackedGraph n) (a : Fin n) (t : PackedSteps n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => decide (t.out b (-g.residue b) + g.score b a ≤ D)

def packed4 {n : ℕ} (t : PackedSteps n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => (List.finRange 5).all fun q =>
    let q : ZMod 5 := (q.val : ℕ)
    decide (t.out b q + t.back b (-q) ≤ 2 * D)

def packed5 {n : ℕ} (g : PackedGraph n) (t : PackedSteps n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c =>
    (List.finRange 5).all fun q =>
      let q : ZMod 5 := (q.val : ℕ)
      decide (t.out b q + g.score b c + t.back c (-(q + g.residue b)) ≤ 3 * D)

theorem closed_packed {n : ℕ} {g : PackedGraph n} {a : Fin n} {t : PackedSteps n} {D : ℤ}
    (mids : ∀ b : Fin n, middleChecked g a b t = true)
    (three : packed3 g a t D = true) (four : packed4 t D = true)
    (five : packed5 g t D = true) {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) {w : ℤ}
    (path : Walk g.graph k a a 0 w) : w ≤ ((k : ℤ) - 2) * D := by
  refine closed_of_checks (twoChecked_packed mids) ?_ ?_ ?_ lo hi path
  · simpa [packed3,closes3] using three
  · simpa [packed4,closes4] using four
  · simpa [packed5,closes5] using five

#print axioms closed_packed
end AK3.KernelTrial

