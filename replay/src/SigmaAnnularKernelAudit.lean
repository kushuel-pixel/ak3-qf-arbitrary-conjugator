import AK3QfLongAnnularReduction
open AK3.SSeven
open Lean in
run_cmd do
  for decl in [``QfLongAnnularCertificate.checked_ends, ``QfLongAnnularCertificate.checked_walks,
      ``QfLongAnnularCertificate.periodic_length_le_of_positions,
      ``QfLongAnnularReduction.arbitrary_commutator_ne_one_unconditional] do
    let actual ← collectAxioms decl
    unless actual.all #[``propext,``Classical.choice,``Quot.sound].contains do
      throwError m!"Unexpected axiom in {decl}: {actual}"
#print axioms QfLongAnnularReduction.arbitrary_commutator_ne_one_unconditional
