import Packed

namespace AK3.KernelTrial

set_option autoImplicit false

private def base : ℕ := 2199023255552

private theorem unpack_eq (row i : ℕ) :
    unpack row i = Int.ofNat ((row / base^i) % base) - 1000000000000 := by
  rw [unpack,Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem unpack_succ (row i : ℕ) :
    unpack row (i+1) = unpack (row / base) i := by
  rw [unpack_eq, unpack_eq, Nat.div_div_eq_div_mul, pow_succ']

def compareFields (offset : ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, a, b => decide (unpack a 0 + offset ≤ unpack b 0) &&
      compareFields offset k (a / base) (b / base)

theorem compareFields_correct {offset : ℤ} {n a b : ℕ}
    (yes : compareFields offset n a b = true) (i : Fin n) :
    unpack a i + offset ≤ unpack b i := by
  induction n generalizing a b with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨front, tail⟩ := Bool.and_eq_true_iff.mp yes
    refine Fin.cases ?_ (fun j => ?_) i
    · exact decide_eq_true_eq.mp front
    · change unpack a (j.val+1) + offset ≤ unpack b (j.val+1)
      rw [unpack_succ, unpack_succ]
      exact ih tail j

def forwardRow {n : ℕ} (g : PackedGraph n) (a b : Fin n) (table : Vector ℕ 5) : Bool :=
  let q := g.residue a + g.residue b
  compareFields (g.score a b) n g.rows[b] (table.get ⟨q.val,ZMod.val_lt q⟩)

theorem forwardRow_correct {n : ℕ} {g : PackedGraph n} {a b : Fin n} {table : Vector ℕ 5}
    (yes : forwardRow g a b table = true) (c : Fin n) :
    let q := g.residue a + g.residue b
    g.score a b + g.score b c ≤ unpack (table.get ⟨q.val,ZMod.val_lt q⟩) c := by
  let q := g.residue a + g.residue b
  have h := compareFields_correct (a := g.rows[b]) (b := table.get ⟨q.val,ZMod.val_lt q⟩) yes c
  simpa [PackedGraph.score, q, add_comm] using h

#print axioms forwardRow_correct
end AK3.KernelTrial

