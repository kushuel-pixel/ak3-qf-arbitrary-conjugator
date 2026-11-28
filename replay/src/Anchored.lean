import AK3QfLongCurvatureWalks

namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks

structure TwoStep (n : ℕ) where
  outbound : Vector (Vector ℤ 5) n
  inbound : Vector (Vector ℤ 5) n

def TwoStep.out {n : ℕ} (t : TwoStep n) (b : Fin n) (q : ZMod 5) : ℤ :=
  t.outbound[b][q.val]'(ZMod.val_lt q)

def TwoStep.back {n : ℕ} (t : TwoStep n) (b : Fin n) (q : ZMod 5) : ℤ :=
  t.inbound[b][q.val]'(ZMod.val_lt q)

def twoChecked {n : ℕ} (g : Graph n) (a : Fin n) (t : TwoStep n) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c =>
    decide (g.weight a b + g.weight b c ≤ t.out c (g.residue a + g.residue b)) &&
    decide (g.weight c b + g.weight b a ≤ t.back c (g.residue c + g.residue b))

def closes3 {n : ℕ} (g : Graph n) (a : Fin n) (t : TwoStep n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => decide (t.out b (-g.residue b) + g.weight b a ≤ D)

def closes4 {n : ℕ} (t : TwoStep n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => (List.finRange 5).all fun q =>
    let q : ZMod 5 := (q.val : ℕ)
    decide (t.out b q + t.back b (-q) ≤ 2 * D)

def closes5 {n : ℕ} (g : Graph n) (t : TwoStep n) (D : ℤ) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c =>
    (List.finRange 5).all fun q =>
      let q : ZMod 5 := (q.val : ℕ)
      decide (t.out b q + g.weight b c + t.back c (-(q + g.residue b)) ≤ 3 * D)

private theorem oneWeight {n : ℕ} {g : Graph n} {a b : Fin n} {w : ℤ} {q : ZMod 5}
    (path : Walk g 1 a b q w) : q = g.residue a ∧ w ≤ g.weight a b := by
  cases path with
  | snoc prior bound => cases prior; simpa using bound

private theorem twoWeight {n : ℕ} {g : Graph n} {a b : Fin n} {w : ℤ} {q : ZMod 5}
    (path : Walk g 2 a b q w) :
    ∃ c : Fin n, q = g.residue a + g.residue c ∧ w ≤ g.weight a c + g.weight c b := by
  cases path with
  | snoc prior bound =>
    obtain ⟨charge,weight⟩ := oneWeight prior
    exact ⟨_, by rw [charge], add_le_add weight bound⟩

private theorem two_bounds {n : ℕ} {g : Graph n} {a : Fin n} {t : TwoStep n}
    (step : twoChecked g a t = true) :
    (∀ {b : Fin n} {w : ℤ} {q : ZMod 5}, Walk g 2 a b q w → w ≤ t.out b q) ∧
    (∀ {b : Fin n} {w : ℤ} {q : ZMod 5}, Walk g 2 b a q w → w ≤ t.back b q) := by
  simp only [twoChecked, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at step
  constructor
  · intro b w q path
    obtain ⟨c,hq,hw⟩ := twoWeight path
    rw [hq]
    exact hw.trans (step c (List.mem_finRange c) b (List.mem_finRange b)).1
  · intro b w q path
    obtain ⟨c,hq,hw⟩ := twoWeight path
    rw [hq]
    exact hw.trans (step c (List.mem_finRange c) b (List.mem_finRange b)).2

theorem closed_of_checks {n : ℕ} {g : Graph n} {a : Fin n} {t : TwoStep n} {D : ℤ}
    (step : twoChecked g a t = true) (three : closes3 g a t D = true) (four : closes4 t D = true)
    (five : closes5 g t D = true) {k : ℕ} (low : 3 ≤ k) (high : k ≤ 5)
    {w : ℤ} (path : Walk g k a a 0 w) : w ≤ ((k : ℤ) - 2) * D := by
  obtain ⟨out,back⟩ := two_bounds step
  have sizes : k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases sizes with rfl | rfl | rfl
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
  · norm_num
    obtain ⟨b,q,r,x,y,l,m,charge,total⟩ := path.split (l := 2) (r := 3)
    obtain ⟨c,u,v,z,h,e,bw,rs,ys⟩ := m.split (l := 1) (r := 2)
    obtain ⟨uq,zLe⟩ := oneWeight e
    have vr : v = -(q + g.residue b) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [rs,uq] at charge
      calc
        v + (q + g.residue b) = q + (g.residue b + v) := by ac_rfl
        _ = 0 := charge.symm
    simp only [closes5, List.all_eq_true, decide_eq_true_eq] at five
    let i : Fin 5 := ⟨q.val,ZMod.val_lt q⟩
    have bnd : t.out b q + g.weight b c + t.back c (-(q + g.residue b)) ≤ 3 * D := by
      simpa [i] using five b (List.mem_finRange b) c (List.mem_finRange c) i (List.mem_finRange i)
    rw [total,ys,← add_assoc]
    have bwd := back bw
    rw [vr] at bwd
    exact (add_le_add (add_le_add (out l) zLe) bwd).trans bnd

#print axioms closed_of_checks

end AK3.KernelTrial

