# A Noncommutation Obstruction for Arbitrary Conjugators in an AK(3) Quotient

**Hiromu Yasuno**

This is the compact supporting material for the SAIR submission. It contains the [statement and proof outline](DRAFT_en.md), the key Lean source files as reading copies, and the [recorded source build and axiom audit](evidence/). These reading copies are not a standalone Lean project.

**[Full Lean project and reproduction instructions](https://github.com/kushuel-pixel/ak3-qf-arbitrary-conjugator/tree/56f1a4e2d5ca151a7c9e4e9a9461c849fa3594a8)**  
Full-source commit: `56f1a4e2d5ca151a7c9e4e9a9461c849fa3594a8`.

For a source rebuild, use [the full project's instructions](https://github.com/kushuel-pixel/ak3-qf-arbitrary-conjugator/blob/56f1a4e2d5ca151a7c9e4e9a9461c849fa3594a8/replay/README.md). The full project includes all 2,506 modules in the dependency closure and pinned external dependencies; the full source archive is intentionally not duplicated here. The [final theorem](https://github.com/kushuel-pixel/ak3-qf-arbitrary-conjugator/blob/56f1a4e2d5ca151a7c9e4e9a9461c849fa3594a8/replay/src/AK3QfLongAnnularReduction.lean) proves noncommutation for every conjugator in the explicit presentation of Q_f. The quotient map from the index-seven subgroup of C and the derivation of the seven relators are outside this formalization.

The saved logs are from the author's successful empty-output build using precompiled external dependency caches. The separate source-and-log review did not rebuild the source. Run `sha256sum -c SHA256SUMS` here for a file integrity check.
