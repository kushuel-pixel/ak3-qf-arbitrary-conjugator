import AK3QfLongAnnularAssembly
import AK3QfLongAnnularSeamCycles

namespace AK3.SSeven.QfLongAnnularDisk

open QfLongAnnularInput QfLongAnnularFactor QfLongAnnularCoordinates
open QfLongAnnularCertificate (Row isP marked)
open QfLongAnnularDiagram (rowSlots)
open QfLongAnnularRows (rowWord_both)
open QfLongCurvatureFreeBoundary (freeValue)
set_option autoImplicit false

private theorem disk_presentation (trivial : project V = 1) :
    Nonempty (Presentation (rowWord 16) [] 1) := by
  have unbased := congrArg (fun g : Qf => (project vStem)⁻¹ * g * project vStem) trivial
  have cyclic : project W = 1 := by simpa [V,mul_assoc] using unbased
  have reversed : project (rowValue 16) = 1 := by
    simpa [W] using congrArg Inv.inv cyclic
  apply presentation _ _ 1 (List.ne_nil_of_mem (rowWord_both (16 : Row)).1)
  rw [model_row,reversed]
  simp [conj,show freeValue [] = 1 from rfl]

variable {s : Presentation (rowWord 16) [] 1} (c : Chart s)

private theorem disk_profiles :
    Chart.BoundaryData.TableProfiles (BoundaryData.disk c) true := by
  refine ⟨rfl,rfl,fun _ => rfl,?_⟩
  change isP (14 : Row) = false → (0 : ℕ) = 1
  decide +kernel

private theorem disk_uniqueW : c.UniqueW (BoundaryData.disk c) := by
  let d := BoundaryData.disk c
  have only (i : Fin (s.faces.length + 2)) (label : (boundaryProfile s d.first d.second i).1 = 16) :
      i.val = 0 := by
    unfold boundaryProfile at label
    split at label
    · assumption
    split at label
    · change (14 : Row) = 16 at label
      contradiction
    · have columns := congrArg Fin.val label
      have lt := (s.faces[i.val - 2]'(by omega)).2.isLt
      change (s.faces[i.val - 2]'(by omega)).2.val = 16 at columns
      omega
  exact fun i j hi hj => Fin.ext ((only i hi).trans (only j hj).symm)

private theorem disk_noP (x : c.FactorSite) : isP ((BoundaryData.disk c).turnCorner x).1 = false := by
  let d := BoundaryData.disk c
  obtain ⟨⟨i,u⟩, rfl⟩ := d.coordinates.surjective x
  change isP ((d.turnCorner (d.coordinates ⟨i,u⟩)).1) = false
  unfold QfLongAnnularCoordinates.BoundaryData.turnCorner
  rw [Equiv.symm_apply_apply]
  change isP (boundaryProfile s d.first d.second i).1 = false
  have pos : 0 < (boundaryProfile s d.first d.second i).2 := Nat.zero_lt_of_lt u.1.isLt
  by_cases first : i.val = 0
  · simp only [boundaryProfile,dite_eq_left first]
    rfl
  by_cases second : i.val = 1
  · simp only [boundaryProfile,dite_eq_right first,dite_eq_left second] at pos
    change 0 < 0 at pos
    omega
  · simp only [boundaryProfile,dite_eq_right first,dite_eq_right second]
    have lt := (s.faces[i.val - 2]'(by omega)).2.isLt
    simp [isP,markRow,show (s.faces[i.val - 2]'(by omega)).2.val ≠ 14 by omega,
      show (s.faces[i.val - 2]'(by omega)).2.val ≠ 15 by omega]

private theorem disk_noClosedBands (seams : c.NoInverseFactorSeams (BoundaryData.disk c)) :
    c.NoClosedBands := by
  intro x
  by_contra noStop
  let d := BoundaryData.disk c
  rcases c.closed_band_classification d (disk_profiles c) (disk_uniqueW c) x noStop with
    inverse | ⟨pRow,_,_⟩
  · rw [seams x] at inverse
    contradiction
  · rw [disk_noP c] at pRow
    contradiction

/-- The one-boundary comparison disk is impossible, so the image of V
survives in the seven-relator quotient. -/
theorem v_ne_one : project V ≠ 1 := by
  intro trivial
  obtain ⟨s⟩ := disk_presentation trivial
  obtain ⟨c⟩ := exists_chart s
  let d := BoundaryData.disk c
  have seams := QfLongAnnularSeamCycles.noInverseFactorSeams_disk c
  have allowed := c.band_admitted d (disk_profiles c) (disk_uniqueW c)
    (c.noInverseMarkedSeams_of_factorSeams d seams) (by
      intro _ x _ px _
      rw [disk_noP c x] at px
      contradiction)
  have closed := disk_noClosedBands c seams
  have boundary : Chart.profileSlots true d.first ++ Chart.profileSlots true d.second = rowSlots true 16 := by
    simp [d,BoundaryData.disk,Chart.profileSlots]
  have euler := c.diagram_of_bands_disk_euler d (disk_profiles c) allowed closed boundary rfl
  apply (c.diagram_of_bands d (disk_profiles c) allowed closed boundary).disk_impossible
  simpa only [List.length_map] using euler

#print axioms v_ne_one

end AK3.SSeven.QfLongAnnularDisk
