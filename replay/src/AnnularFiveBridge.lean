import AnnularFiveAudit

namespace AK3.SSeven.QfLongAnnularCertificate
open QfLongCurvatureWalks

theorem kernel_five_walk (comparison factorU : Bool) {a : Site comparison} {q : ZMod 5}
    {w : ℤ} (h : Walk (graph comparison factorU) 5 a a q w) :
    w ≤ 3 * scale comparison := by
  cases h with
  | @snoc _ a e _ _ _ _ rest le5 =>
    cases rest with
    | @snoc _ _ d _ _ _ _ rest le4 =>
      cases rest with
      | @snoc _ _ c _ _ _ _ rest le3 =>
        cases rest with
        | @snoc _ _ b _ _ _ _ first le2 =>
          cases first with
          | @snoc _ _ _ _ _ _ _ nil le1 =>
            cases nil
            have bound := kernel_five comparison factorU a b c d e
            dsimp only at bound
            omega

open Lean in
run_cmd do
  for decl in [``kernel_five_walk] do
    unless (← collectAxioms decl).all #[``propext,``Classical.choice,``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}"
#print axioms kernel_five_walk
end AK3.SSeven.QfLongAnnularCertificate
