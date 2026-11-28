import Anchored

namespace AK3.KernelTrial
open AK3.SSeven.QfLongCurvatureWalks
set_option autoImplicit false

private def peakAt (peaks : Vector ℤ 5) (q : ZMod 5) : ℤ :=
  peaks[q.val]'(ZMod.val_lt q)

def peakChecked {n : ℕ} (t : TwoStep n) (peaks : Vector ℤ 5) : Bool :=
  (List.finRange n).all fun c => (List.finRange 5).all fun j =>
    let q : ZMod 5 := (j.val : ℕ)
    decide (t.back c q ≤ peakAt peaks q)

def pruned5 {n : ℕ} (g : Graph n) (t : TwoStep n) (D cap : ℤ) (peaks : Vector ℤ 5) : Bool :=
  (List.finRange n).all fun b => (List.finRange 5).all fun j =>
    let q : ZMod 5 := (j.val : ℕ)
    let r := -(q + g.residue b)
    if t.out b q + cap + peakAt peaks r ≤ 3 * D then true else
      (List.finRange n).all fun c => decide (t.out b q + g.weight b c + t.back c r ≤ 3 * D)

theorem closes5_from_pruned {n : ℕ} {g : Graph n} {t : TwoStep n} {D cap : ℤ} {peaks : Vector ℤ 5}
    (caps : ∀ b c, g.weight b c ≤ cap)
    (peak : peakChecked t peaks = true)
    (pruned : pruned5 g t D cap peaks = true) : closes5 g t D = true := by
  simp only [closes5, List.all_eq_true, decide_eq_true_eq]
  intro b hb c hc j hj
  let q : ZMod 5 := (j.val : ℕ)
  let r := -(q + g.residue b)
  let i : Fin 5 := ⟨r.val,ZMod.val_lt r⟩
  have bound : t.back c r ≤ peakAt peaks r := by
    simp only [peakChecked, List.all_eq_true, decide_eq_true_eq] at peak
    simpa [i] using peak c hc i (List.mem_finRange i)
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp pruned) b hb)) j hj
  change (if t.out b q + cap + peakAt peaks r ≤ 3 * D then true else
      (List.finRange n).all fun c => decide (t.out b q + g.weight b c + t.back c r ≤ 3 * D)) = true at h
  change t.out b q + g.weight b c + t.back c r ≤ 3 * D
  by_cases easy : t.out b q + cap + peakAt peaks r ≤ 3 * D
  · exact (add_le_add (add_le_add (le_refl _) (caps b c)) bound).trans easy
  · rw [ite_eq_right easy, List.all_eq_true] at h
    exact decide_eq_true_eq.mp (h c hc)

#print axioms closes5_from_pruned
end AK3.KernelTrial

