# Reproduce the AK(3) arbitrary-conjugator theorem

The final declaration is `AK3.SSeven.QfLongAnnularReduction.arbitrary_commutator_ne_one_unconditional`. Its exact statement is in `src/AK3QfLongAnnularReduction.lean`. The independent import and transitive-axiom check for the theorem is `src/SigmaAnnularKernelAudit.lean`. The logs in `evidence/` record the HOME build from empty project output and its post-build readback.

In the source, `gen false` is `y` and `gen true` is `u`. The audit proves the theorem in the explicitly presented group. It does not certify the provenance of the relator data from the index-seven subgroup of the common quotient `C`.

## Linux, Lean 4.35.0, Python 3.10+, Git

1. Use a fresh extracted copy of this directory. With Elan installed, `lean --version` should select Lean 4.35.0 using `lean-toolchain`.
2. With network enabled, run `lake exe cache get` here to fetch the pinned dependencies and their Mathlib caches; do **not** run `lake update` to replace the supplied `lake-manifest.json`. If you already have a checkout set with all those revisions and the package build caches, use `--packages /path/to/.lake/packages` below instead. The runner checks each Git revision, tracked files, and direct cached imports. This reuses external library caches rather than rebuilding the external libraries from source.
3. Run the following command. The output directory must be new or empty. The runner overrides `LEAN_PATH` to admit only the new project objects and the explicit external package caches.
   
   ~~~sh
   python3 -B reproduce.py --out ./replay-001 --jobs 1
   ~~~

   On a machine with enough RAM, `--jobs 3` reduces wall time. This is a multi-hour replay; the graph batches contain many finite certificates. The runner requires about 20 GB available before launching another stage, and caps each Lean process at 12,000 MB. It waits before starting another module if available memory is low. Use a machine with at least 20 GB of available RAM. An interrupted run can be resumed with the same command plus `--resume` and the same paths; modules are resumed only after rechecking source, output and log hashes in dependency order.
4. Successful replay ends with `PASS_CLEAN_PROJECT_SOURCE_CLOSURE`; the axiom audit should list exactly `propext`, `Classical.choice`, `Quot.sound`. The log is `replay-001/logs/SigmaAnnularKernelAudit.log`.

`src/` contains the 2,506-module closure of the final audit, including the generated certificate sources. Search programs used to find weights are not required by the replay. The compiled objects from the prior research run are not included.
