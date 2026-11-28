import Fields
import Pruned
import Transfer

namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks
set_option autoImplicit false

def clippedWeight {n : ℕ} (g transpose : PackedGraph n) (cap : ℤ) (a b : Fin n) : ℤ :=
  min cap (min (g.score a b) (transpose.score b a))

def clipped {n : ℕ} (g transpose : PackedGraph n) (cap : ℤ) : Graph n :=
  ⟨Vector.ofFn g.residue, Vector.ofFn (fun a => Vector.ofFn (clippedWeight g transpose cap a))⟩

@[simp] theorem clipped_residue {n : ℕ} (g transpose : PackedGraph n) (cap : ℤ) (a : Fin n) :
    (clipped g transpose cap).residue a = g.residue a := by simp [clipped, Graph.residue]

@[simp] theorem clipped_weight {n : ℕ} (g transpose : PackedGraph n) (cap : ℤ) (a b : Fin n) :
    (clipped g transpose cap).weight a b = clippedWeight g transpose cap a b := by
  simp [clipped, Graph.weight]

def indexed {n : ℕ} (g : PackedGraph n) (out back : Vector ℕ 5) : TwoStep n :=
  ⟨Vector.ofFn (fun c => Vector.ofFn fun j : Fin 5 => unpack (out.get j) c.val),
   Vector.ofFn (fun c => Vector.ofFn fun j : Fin 5 =>
     let r := ((j.val : ℕ) : ZMod 5) - g.residue c
     unpack (back.get ⟨r.val, ZMod.val_lt r⟩) c.val)⟩

@[simp] theorem indexed_out {n : ℕ} (g : PackedGraph n) (out back : Vector ℕ 5)
    (c : Fin n) (q : ZMod 5) :
    (indexed g out back).out c q = unpack (out.get ⟨q.val, ZMod.val_lt q⟩) c.val := by
  simp [indexed, TwoStep.out]

@[simp] theorem indexed_back {n : ℕ} (g : PackedGraph n) (out back : Vector ℕ 5)
    (c : Fin n) (q : ZMod 5) :
    (indexed g out back).back c q =
      unpack (back.get ⟨(q - g.residue c).val, ZMod.val_lt _⟩) c.val := by
  simp [indexed, TwoStep.back]

def backwardRow {n : ℕ} (g transpose : PackedGraph n) (a b : Fin n)
    (table : Vector ℕ 5) : Bool :=
  let r := g.residue b
  compareFields (transpose.score a b) n transpose.rows[b] (table.get ⟨r.val,ZMod.val_lt r⟩)

private theorem two_from_rows {n : ℕ} {g transpose : PackedGraph n} {cap : ℤ} {a : Fin n}
    {out back : Vector ℕ 5}
    (allOut : ∀ b : Fin n, forwardRow g a b out = true)
    (allBack : ∀ b : Fin n, backwardRow g transpose a b back = true) :
    twoChecked (clipped g transpose cap) a (indexed g out back) = true := by
  simp only [twoChecked, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    clipped_residue, clipped_weight, indexed_out, indexed_back]
  intro b _ c _
  have outA (x y : Fin n) : clippedWeight g transpose cap x y ≤ g.score x y :=
    (min_le_right _ _).trans (min_le_left _ _)
  have backA (x y : Fin n) : clippedWeight g transpose cap x y ≤ transpose.score y x :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(add_le_add (outA a b) (outA b c)).trans (forwardRow_correct (allOut b) c), ?_⟩
  rw [add_sub_cancel_left]
  let r := g.residue b
  have h := compareFields_correct (a := transpose.rows[b])
    (b := back.get ⟨r.val,ZMod.val_lt r⟩) (allBack b) c
  exact (add_le_add (backA c b) (backA b a)).trans h

theorem closed_from_rows {n : ℕ} {g transpose : PackedGraph n} {cap D : ℤ} {a : Fin n}
    {out back : Vector ℕ 5} {maxima : Vector ℤ 5}
    (allOut : ∀ b : Fin n, forwardRow g a b out = true)
    (allBack : ∀ b : Fin n, backwardRow g transpose a b back = true)
    (three : closes3 (clipped g transpose cap) a (indexed g out back) D = true)
    (four : closes4 (indexed g out back) D = true)
    (peak : peakChecked (indexed g out back) maxima = true)
    (five : pruned5 (clipped g transpose cap) (indexed g out back) D cap maxima = true)
    {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 5) {w : ℤ}
    (path : Walk (clipped g transpose cap) k a a 0 w) : w ≤ ((k : ℤ) - 2) * D :=
  closed_of_checks (two_from_rows allOut allBack) three four
    (closes5_from_pruned (fun b c => by rw [clipped_weight]; exact min_le_left _ _) peak five) lo hi path

#print axioms closed_from_rows
end AK3.KernelTrial

