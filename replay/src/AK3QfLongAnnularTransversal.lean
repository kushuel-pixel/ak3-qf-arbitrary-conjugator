import AK3QfLongAnnularInput

namespace AK3.SSeven.QfLongAnnularTransversal

open QfLongAnnularInput
open QfLongCurvatureFreeBoundary (Word freeValue)

set_option autoImplicit false

theorem conjugated_faces {G I : Type*} [Group G] (r : I → G) (c : G)
    (fs : List (G × I)) :
    facesValue r (fs.map fun f => (c*f.1,f.2)) = conj c (facesValue r fs) := by
  induction fs with
  | nil => simp [facesValue,conj]
  | cons f fs ih =>
    change faceValue r (c*f.1,f.2) * facesValue r (fs.map fun f => (c*f.1,f.2)) =
      conj c (faceValue r f * facesValue r fs)
    rw [ih]
    simp only [faceValue,conj]
    group

private theorem perimeter_twist (a b L : Ambient) (i j : ℤ) :
    perimeter a b (a^i * L * b^j) = conj (a^i) (perimeter a b L) := by
  let x := a^i
  let y := b^j
  have ax : a*x = x*a := ((Commute.refl a).zpow_right i).eq
  have yb : y*b = b*y := ((Commute.refl b).zpow_left j).eq
  have inner : conj (x*L*y) b = conj x (conj L b) := by
    simp only [conj]
    calc
      (x*L*y)*b*(x*L*y)⁻¹ = x*L*(y*b)*y⁻¹*L⁻¹*x⁻¹ := by group
      _ = x*(L*b*L⁻¹)*x⁻¹ := by rw [yb]; group
  have outer : a * conj (x*L*y) b = conj x (a * conj L b) := by
    rw [inner]
    simp only [conj]
    calc
      a * (x*(L*b*L⁻¹)*x⁻¹) = (a*x)*(L*b*L⁻¹)*x⁻¹ := by group
      _ = x*(a*(L*b*L⁻¹))*x⁻¹ := by rw [ax]; group
  unfold perimeter
  change (a * conj (x*L*y) b)⁻¹ = conj x ((a*conj L b)⁻¹)
  rw [outer]
  simp [conj,mul_inv_rev,mul_assoc]

/-- A new transversal may differ by winds around either distinguished
boundary. The winds can be undone at the same marked-face cost to recover
the original prescribed element of Q_f. -/
theorem minimal_of_boundary_powers {p q : Word} {h : Qf} (s : Presentation p q h)
    (L : Ambient) (fs : List (Ambient × Fin 14)) (i j : ℤ)
    (same : project (model (freeValue p)) ^ i * project L *
      project (model (freeValue q)) ^ j = h)
    (readout : facesValue markedValue fs =
      perimeter (model (freeValue p)) (model (freeValue q)) L) :
    s.faces.length ≤ fs.length := by
  let a := model (freeValue p)
  let b := model (freeValue q)
  let H := a^i * L * b^j
  let changed := fs.map fun f => (a^i * f.1,f.2)
  have represented : project H = h := by
    simpa [H,a,b] using same
  have read : facesValue markedValue changed = perimeter a b H := by
    dsimp only [changed,H]
    rw [conjugated_faces,readout,perimeter_twist]
  simpa [changed] using s.minimal H changed represented read

#print axioms minimal_of_boundary_powers

end AK3.SSeven.QfLongAnnularTransversal
