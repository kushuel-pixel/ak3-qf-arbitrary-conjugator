import AK3QfLongAnnularAmbient
import AK3QfLongAnnularTransport
import AK3QfLongAnnularDisk

namespace AK3.SSeven.QfLongAnnularFactor.Chart

open QfLongAnnularInput QfLongAnnularCoordinates QfLongAnnularCertificate
open QfLongAnnularDipole (cutTape)
open QfLongCancellation
open QfLongCurvatureFreeBoundary (Word)
set_option autoImplicit false

variable {p q : Word} {h : Qf} {s : Presentation p q h} (c : Chart s) (d : BoundaryData c)

/-- A rejected seam on the actual compressed chart identifies two
distinct marked face occurrences with inverse words at the two cuts. -/
theorem inverse_marked_seam_faces (comparison : Bool)
    (first : marked d.first.1 = false) (second : marked d.second.1 = false)
    (u : Subtype (BivalentSelection.Keep c.digonSelection)) (rejected : c.InverseMarkedSeam d u = true) :
    let a := d.turnCorner (faces c.factorRotation c.factorPairs u.val)
    let b := d.turnCorner u.val
    ∃ i j : Fin s.faces.length, i ≠ j ∧
      a.1 = markRow s.faces[i].2 ∧ b.1 = markRow s.faces[j].2 ∧
      s.faces[j].2 = flip s.faces[i].2 ∧
      readTape (cutTape (markRow s.faces[i].2) (startsAfter a)) *
        readTape (cutTape (markRow s.faces[j].2) b.2) = 1 := by
  let a := d.turnCorner (faces c.factorRotation c.factorPairs u.val)
  let y := switches c.factorPairs u.val
  have reject := (c.inverseMarkedSeam_eq d u).symm.trans rejected
  obtain ⟨i,j,distinct,_,_,left,right,flip,neutral⟩ :=
    c.inverse_factor_seam_faces d comparison first second u.val reject
  have same : (a.1, startsAfter a) = d.turnCorner y :=
    (c.bandStart_after_corner d u).symm.trans (c.bandStart_at_seam d u)
  have row := congrArg Prod.fst same
  refine ⟨i,j,distinct,row.trans left,right,flip,?_⟩
  have value := congrArg (fun z : Corner =>
    readTape (cutTape (markRow s.faces[i].2) z.2) *
      readTape (cutTape (markRow s.faces[j].2) (d.turnCorner u.val).2)) same
  exact value.trans neutral

end AK3.SSeven.QfLongAnnularFactor.Chart

namespace AK3.SSeven.QfLongAnnularReduction

open QfLongAnnularInput QfLongAnnularFactor QfLongAnnularCoordinates
open QfLongAnnularRows (rowWord_both)
open QfLongAnnularDiagram (Diagram centralizerSlots comparisonSlots)
open QfLongCurvatureFreeBoundary (Word freeValue)
open scoped commutatorElement

set_option autoImplicit false

def Presentation.labels {p q : Word} {h : Qf} (s : Presentation p q h) :
    List QfLongAnnularCertificate.Row :=
  s.faces.map (fun f => markRow f.2)

private theorem empty_boundary {p q : Word} {h : Qf} (s : Presentation p q h)
    (empty : s.faces = []) :
    model (freeValue p) * conj (model (freeValue s.transversal)) (model (freeValue q)) = 1 := by
  have eq := s.equation
  rw [empty] at eq
  change 1 = (_ : Ambient)⁻¹ at eq
  simpa using congrArg (fun g : Ambient => g⁻¹) eq.symm

theorem centralizer_of_empty {h : Qf} (s : Presentation (rowWord 14) (rowWord 15) h)
    (empty : s.faces = []) : ∃ a : ℤ, (project P) ^ a = h := by
  let H := model (freeValue s.transversal)
  have relation := empty_boundary s empty
  rw [model_row, model_row, negativeP] at relation
  change P * conj H P⁻¹ = 1 at relation
  have commute : Commute P H := by
    show P * H = H * P
    calc
      _ = (P * conj H P⁻¹) * (H * P) := by unfold conj; group
      _ = _ := by rw [relation, one_mul]
  obtain ⟨a, power⟩ := QfLongAnnularAmbient.centralizer_power H commute
  refine ⟨a,?_⟩
  rw [← map_zpow, power]
  exact s.projected

theorem comparison_faces_nonempty (a : ℤ) {h : Qf}
    (s : Presentation (powerWord a) (rowWord 16) h) : s.faces ≠ [] := by
  intro empty
  let H := model (freeValue s.transversal)
  have relation := empty_boundary s empty
  rw [model_power, model_row, show rowValue 16 = W⁻¹ by simp [W]] at relation
  change P ^ a * conj H W⁻¹ = 1 at relation
  have eq : P ^ a = conj H W := by
    have h1 := eq_inv_of_mul_eq_one_left relation
    simpa only [conj,mul_inv_rev,inv_inv,mul_assoc] using h1
  apply QfLongAnnularAmbient.comparison_ne a (H * vStem⁻¹)
  rw [eq]
  unfold V conj
  group

/-- The passage from sewn presentations to compressed diagrams. Every supplied presentation already has its minimal face
count over lifts of the same quotient transversal. -/
structure Compression : Prop where
  centralizer : ∀ {h : Qf} (s : Presentation (rowWord 14) (rowWord 15) h),
    s.faces ≠ [] → Nonempty (Diagram false (Presentation.labels s) centralizerSlots)
  comparison : ∀ (a : ℤ) {h : Qf} (s : Presentation (powerWord a) (rowWord 16) h),
    a ≠ 0 → s.faces ≠ [] →
      Nonempty (Diagram true (Presentation.labels s) (comparisonSlots (powerRow a) a.natAbs))

/-- The two geometric conditions needed on the occurrence charts of
minimal presentations. The resulting weighted diagrams are constructed
by the same boundary readout for both table modes. -/
structure ReducedCharts : Prop where
  centralizer : ∀ {h : Qf} (s : Presentation (rowWord 14) (rowWord 15) h), s.faces ≠ [] →
    ∃ c : Chart s, c.NoClosedBands ∧ c.NoInverseMarkedSeams (BoundaryData.centralizer c)
  comparison : ∀ (a : ℤ) (nz : a ≠ 0) {h : Qf}
    (s : Presentation (powerWord a) (rowWord 16) h), s.faces ≠ [] →
    ∃ c : Chart s, c.NoClosedBands ∧ c.NoInverseMarkedSeams (BoundaryData.comparison a nz c)

theorem compression_of_reducedCharts (reduced : ReducedCharts) : Compression := by
  constructor
  · intro h s positive
    obtain ⟨c,hits,seams⟩ := reduced.centralizer s positive
    refine ⟨c.diagram_of_bands (BoundaryData.centralizer c) (Chart.BoundaryData.centralizer_profiles c)
      (c.centralizer_band_admitted seams) hits ?_⟩
    simp [Chart.profileSlots, BoundaryData.centralizer, centralizerSlots]
  · intro a h s nz positive
    obtain ⟨c,hits,seams⟩ := reduced.comparison a nz s positive
    refine ⟨c.diagram_of_bands (BoundaryData.comparison a nz c) (Chart.BoundaryData.comparison_profiles a nz c)
      (c.comparison_band_admitted a nz seams) hits ?_⟩
    simp [Chart.profileSlots, BoundaryData.comparison, comparisonSlots]

/-- A chart for each minimal presentation whose original factor matches
have no inverse marked seam. Closed P bands contribute zero weight and
the comparison has no closed bands under this condition. -/
structure FactorSeams : Prop where
  centralizer : ∀ {h : Qf} (s : Presentation (rowWord 14) (rowWord 15) h), s.faces ≠ [] →
    ∃ c : Chart s, c.NoInverseFactorSeams (BoundaryData.centralizer c)
  comparison : ∀ (a : ℤ) (nz : a ≠ 0) {h : Qf}
    (s : Presentation (powerWord a) (rowWord 16) h), s.faces ≠ [] →
    ∃ c : Chart s, c.NoInverseFactorSeams (BoundaryData.comparison a nz c)

/-- The original letter matching can be used in both modes. An inverse
marked seam would give a shorter readout with the same transversal class. -/
theorem factorSeams : FactorSeams := by
  constructor
  · intro h s _
    obtain ⟨c⟩ := exists_chart s
    let d := BoundaryData.centralizer c
    exact ⟨c,QfLongAnnularSeamCycles.noInverseFactorSeams c d false rfl rfl
      (List.ne_nil_of_mem d.pBoth.1) (List.ne_nil_of_mem (rowWord_both _).1)⟩
  · intro a nz h s _
    obtain ⟨c⟩ := exists_chart s
    let d := BoundaryData.comparison a nz c
    have first : QfLongAnnularCertificate.marked d.first.1 = false := by
      change QfLongAnnularCertificate.marked (powerRow a) = false
      unfold powerRow
      split <;> decide +kernel
    exact ⟨c,QfLongAnnularSeamCycles.noInverseFactorSeams c d true first rfl
      (List.ne_nil_of_mem d.pBoth.1) (List.ne_nil_of_mem (rowWord_both _).1)⟩

theorem compression_of_factorSeams (reduced : FactorSeams) : Compression := by
  constructor
  · intro h s positive
    obtain ⟨c,seams⟩ := reduced.centralizer s positive
    let d := BoundaryData.centralizer c
    have allowed := c.centralizer_band_admitted (c.noInverseMarkedSeams_of_factorSeams d seams)
    refine ⟨c.diagram_of_weighted_bands d (Chart.BoundaryData.centralizer_profiles c)
      allowed (c.centralizer_unread_zero seams) ?_⟩
    simp [d, Chart.profileSlots, BoundaryData.centralizer, centralizerSlots]
  · intro a h s nz positive
    obtain ⟨c,seams⟩ := reduced.comparison a nz s positive
    let d := BoundaryData.comparison a nz c
    have allowed := c.comparison_band_admitted a nz (c.noInverseMarkedSeams_of_factorSeams d seams)
    refine ⟨c.diagram_of_bands d (Chart.BoundaryData.comparison_profiles a nz c)
      allowed (c.comparison_noClosedBands a nz seams) ?_⟩
    simp [d, Chart.profileSlots, BoundaryData.comparison, comparisonSlots]

theorem compression : Compression := compression_of_factorSeams factorSeams

theorem transport_of_compression (compressed : Compression) :
    QfLongAnnularTransport.AnnularTransport (project P) (project V) := by
  constructor
  · intro h commute
    obtain ⟨s⟩ := centralizer_presentation h commute
    by_cases empty : s.faces = []
    · exact Or.inl (centralizer_of_empty s empty)
    · refine Or.inr ⟨Presentation.labels s, ?_, compressed.centralizer s empty⟩
      simpa [Presentation.labels] using empty
  · intro a h nonzero comparison
    obtain ⟨s⟩ := comparison_presentation a h nonzero comparison
    refine ⟨Presentation.labels s, powerRow a, ?_, compressed.comparison a s nonzero
      (comparison_faces_nonempty a s)⟩
    unfold powerRow
    split <;> decide +kernel

theorem arbitrary_commutator_ne_one_of_compression (compressed : Compression)
    (v_ne_one : project V ≠ 1) (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ ≠ 1 :=
  QfLongAnnularTransport.arbitrary_commutator_ne_one
    (transport_of_compression compressed) v_ne_one k

theorem arbitrary_commutator_ne_one_of_reducedCharts (reduced : ReducedCharts)
    (v_ne_one : project V ≠ 1) (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ ≠ 1 :=
  arbitrary_commutator_ne_one_of_compression (compression_of_reducedCharts reduced) v_ne_one k

theorem arbitrary_commutator_ne_one_of_factorSeams (seams : FactorSeams)
    (v_ne_one : project V ≠ 1) (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ ≠ 1 :=
  arbitrary_commutator_ne_one_of_compression (compression_of_factorSeams seams) v_ne_one k

/-- The arbitrary conjugator theorem with the geometric compression discharged. -/
theorem arbitrary_commutator_ne_one (v_ne_one : project V ≠ 1) (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ ≠ 1 :=
  arbitrary_commutator_ne_one_of_compression compression v_ne_one k

/-- The geometric proof reduces all conjugators to the single question
of whether the chosen element survives in the quotient. -/
theorem arbitrary_commutator_eq_one_iff_v_eq_one (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ = 1 ↔ project V = 1 := by
  constructor
  · intro equation
    by_contra v_ne_one
    exact arbitrary_commutator_ne_one v_ne_one k equation
  · intro trivial
    simp [trivial]

/-- There is no finite marked filling for any conjugator in Q_f. -/
theorem arbitrary_commutator_ne_one_unconditional (k : Qf) :
    ⁅project P,k * project V * k⁻¹⁆ ≠ 1 :=
  arbitrary_commutator_ne_one QfLongAnnularDisk.v_ne_one k

#print axioms arbitrary_commutator_ne_one_unconditional
#print axioms arbitrary_commutator_eq_one_iff_v_eq_one
#print axioms factorSeams
#print axioms compression
#print axioms arbitrary_commutator_ne_one
#print axioms compression_of_factorSeams
#print axioms arbitrary_commutator_ne_one_of_factorSeams
#print axioms QfLongAnnularFactor.Chart.inverse_marked_seam_faces
#print axioms compression_of_reducedCharts
#print axioms arbitrary_commutator_ne_one_of_reducedCharts
#print axioms centralizer_of_empty
#print axioms comparison_faces_nonempty
#print axioms arbitrary_commutator_ne_one_of_compression

end AK3.SSeven.QfLongAnnularReduction
