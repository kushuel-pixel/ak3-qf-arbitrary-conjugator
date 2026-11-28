import CheckedSeed
import Batteries.Tactic.OpenPrivate
namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks
open private oneWeight two_bounds from Anchored
open private two_from_rows from CheckedSeed
theorem closed34_of_checks {n : ℕ} {g : Graph n} {a : Fin n} {t : TwoStep n} {D : ℤ}
    (step : twoChecked g a t = true) (three : closes3 g a t D = true) (four : closes4 t D = true)
    {k : ℕ} (low : 3 ≤ k) (high : k ≤ 4)
    {w : ℤ} (path : Walk g k a a 0 w) : w ≤ ((k : ℤ) - 2) * D := by
  obtain ⟨out,back⟩ := two_bounds step
  have sizes : k = 3 ∨ k = 4 := by omega
  rcases sizes with rfl | rfl
  · norm_num
    obtain ⟨b,q,r,x,y,l,m,charge,total⟩ := path.split (l := 2) (r := 1)
    obtain ⟨rq,ry⟩ := oneWeight m
    rw [rq] at charge
    have qEq : q = -g.residue b := eq_neg_iff_add_eq_zero.mpr charge.symm
    simp only [closes3, List.all_eq_true, decide_eq_true_eq] at three
    rw [total]
    have bx := out l
    rw [qEq] at bx
    exact (add_le_add bx ry).trans (three b (List.mem_finRange b))
  · norm_num
    obtain ⟨b,q,r,x,y,l,m,charge,total⟩ := path.split (l := 2) (r := 2)
    have rq : r = -q := eq_neg_iff_add_eq_zero.mpr (by rw [add_comm, ← charge])
    simp only [closes4, List.all_eq_true, decide_eq_true_eq] at four
    let i : Fin 5 := ⟨q.val,ZMod.val_lt q⟩
    have bnd : t.out b q + t.back b (-q) ≤ 2 * D := by
      simpa [i] using four b (List.mem_finRange b) i (List.mem_finRange i)
    rw [total]
    have by' := back m
    rw [rq] at by'
    exact (add_le_add (out l) by').trans bnd
theorem closed34_from_rows {n : ℕ} {g transpose : PackedGraph n} {cap D : ℤ} {a : Fin n}
    {out back : Vector ℕ 5}
    (allOut : ∀ b : Fin n, forwardRow g a b out = true)
    (allBack : ∀ b : Fin n, backwardRow g transpose a b back = true)
    (three : closes3 (clipped g transpose cap) a (indexed g out back) D = true)
    (four : closes4 (indexed g out back) D = true)
    {k : ℕ} (lo : 3 ≤ k) (hi : k ≤ 4) {w : ℤ}
    (path : Walk (clipped g transpose cap) k a a 0 w) : w ≤ ((k : ℤ) - 2) * D :=
  closed34_of_checks (two_from_rows allOut allBack) three four lo hi path
#print axioms closed34_from_rows
end AK3.KernelTrial
