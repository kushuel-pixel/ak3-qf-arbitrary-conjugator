# A Noncommutation Obstruction for Arbitrary Conjugators in an AK(3) Quotient

**Hiromu Yasuno**

In the explicitly presented group `Q_f`, this Lean development proves that
`[P̄, kV̄k⁻¹] ≠ 1` for every `k ∈ Q_f`. Here `P = u²y³` and `V = shortA3_2`.
The Lean generators `gen false` and `gen true` correspond to `y` and `u`, respectively.

- [English manuscript summary](DRAFT_en.md) · [日本語の案内](START_HERE_ja.md)
- [Final Lean theorem](replay/src/AK3QfLongAnnularReduction.lean) · [Axiom audit](replay/src/SigmaAnnularKernelAudit.lean)
- [Rebuild instructions](replay/README.md) · [Build and audit logs](replay/evidence/)
- [Review scope (Japanese)](REVIEW_SCOPE_ja.md)

The author-side source rebuild started from an empty project output directory and passed all 2,506 modules with Lean 4.35.0 and pinned, precompiled external dependencies. The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The separate source-and-log review did not rebuild the Lean project.

The derivation of the relators from the index-seven subgroup of the common quotient `C` is outside this formalization. The result does not settle reachability and is separate from the right-multiplication lower bound of ACC-P000040.

Run `sha256sum -c SHA256SUMS` from this directory to verify the published files.
