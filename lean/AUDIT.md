# Verification Audit — RiemannianVarifoldRegularity

## Frozen Statement Lock Manifest (`FROZEN_STATEMENTS_SHA256SUMS`)

- Manifest SHA-256: `b2b55c320eb2b6f6aea75a9b0c5153b22c5ec8bc5707b38e8bcceee58f15af1d` (`6/6 OK`)
- `lean/RiemannianVarifoldRegularity/Defs/Core.lean`: `9b3d5fd7a43d1e142f3f1337a6f60e9869e983af440653063fc43f197ee0195e`
- `comparator/Challenge.lean`: `2654521de999953f0264d1a26169697e0e8b7b6e0ab573c2462ba6e0fe63cbf6`
- `comparator/comparator.json`: `5fc2fa8203e97acafdad71c3f6a42ec8f8823d46632ac56b9ab466e7df47968e`
- `lean/CLAIM_MAP.tsv`: `a96e2ed6d48ec8102d36b3bf48350ea58c4cda9a05e2a30d9ad2fd48a09973c9`
- `lean/lakefile.toml`: `f09e1afb26437b168b844fc2c5887cb2d52a4ad3bd05b5df970020e58d718b71`
- `comparator/lakefile.toml`: `67be301c216406c30d9e9b8495c086d86529a95b65555939f3cf25dcae839d9e`
- Pre-proof frozen statement stub `lean/RiemannianVarifoldRegularity/Paper/Statements.lean`: `46bba3fb2f249e13b0a5aba315db1c916bf93d2dc645b4024a502c3dab4eb835` (`16/16` exact signature parity against proved `Statements.lean` and `comparator/Challenge.lean` via `stmt_diff.py`).

## Build and Axiom Receipts

- **Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **Full Library Build (`lake build RiemannianVarifoldRegularity`):** `PASS` (`2888` jobs, `0` errors, `0` `sorry`, `0` custom axioms, `0` forbidden constructs; `3322` lines across `lean/` `.lean` files, `3785` lines including `comparator/Challenge.lean`).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `16/16` mapped declarations have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Independent Verification:** Full cold rebuild from empty, native `leanchecker`, concurrent external kernel replay (`lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, standalone `nanoda 0.4.32`, Lean default and paranoid), and sandboxed `lake comparator` (standard, `--paranoid`, and standalone `nanoda 0.4.32`) are recorded in the independent cold verification receipt.

## Source File SHA-256 Manifest

- `comparator/Challenge.lean` (`463` lines): `2654521de999953f0264d1a26169697e0e8b7b6e0ab573c2462ba6e0fe63cbf6`
- `lean/PrintAxioms.lean` (`42` lines): `a7b77df4553a39b8863856d74173ee5a3ee0d86b170b8238328e7c7c7eb464e7`
- `lean/RiemannianVarifoldRegularity/Defs/Core.lean` (`405` lines): `9b3d5fd7a43d1e142f3f1337a6f60e9869e983af440653063fc43f197ee0195e`
- `lean/RiemannianVarifoldRegularity/Paper/Statements.lean` (`474` lines): `484becfdf152064665a24b3c79ea07d15ac27803b2aa19f1479f6394a9f4e75a`
- `lean/RiemannianVarifoldRegularity/Proofs/BlockProjectionAndS2.lean` (`592` lines): `553264f8d14a900d0f6d1de45d742476baaede8579f7640cc29609cb4c6290c0`
- `lean/RiemannianVarifoldRegularity/Proofs/ConformalAndSolitons.lean` (`210` lines): `6b10088cf09838abe92ce836e1b0728a349f84ff9bfd0019aa8cab1434d43fda`
- `lean/RiemannianVarifoldRegularity/Proofs/ConsistencyWitnesses.lean` (`160` lines): `b6297445a87869c11a912dd9bee59d1bfd82792c041941e7c8093de5bb60f2b1`
- `lean/RiemannianVarifoldRegularity/Proofs/CurvatureCancellation.lean` (`188` lines): `f939ca067730f03a6db281e4df09cbca0678891a8c414157c3099150a2dfb7cc`
- `lean/RiemannianVarifoldRegularity/Proofs/FrequencyAndHeight.lean` (`219` lines): `cf5391031158b2db9391163a7cd0c6f8b34373ac4852ccc0eaff60646de5502d`
- `lean/RiemannianVarifoldRegularity/Proofs/HausdorffFrostmanSharpness.lean` (`209` lines): `5efd56d5c63534efa27957f8558e2346c4e45510ccf90dd248617c62c62fa2e8`
- `lean/RiemannianVarifoldRegularity/Proofs/MainAssemblies.lean` (`235` lines): `2f5bad1307957b778b38424bd2fa31c62a7c496a7645137768aa88cb361d4dfc`
- `lean/RiemannianVarifoldRegularity/Proofs/MonotonicityODE.lean` (`224` lines): `3e2bc911b804ce6827cfa8993df692aed51b5a944265f6c6d0e5eade86725ec6`
- `lean/RiemannianVarifoldRegularity/Proofs/NonCircularHierarchy.lean` (`210` lines): `a179dfbfdc5c1a458c48458c21605d016d909615b8d7e44d80e63ba7e860852c`
- `lean/RiemannianVarifoldRegularity/Proofs/RadialTestCentersFubini.lean` (`149` lines): `2de2de2e353801c12a2d8f4ad4ce8121fe90a822a1226d18596369b201bad6c8`
- `lean/RiemannianVarifoldRegularity.lean` (`5` lines): `66a0e79961949bf592121fa0f1de795ab53b9ddce08d62daac8ba0fe9a603d2c`

## Scope Summary

- **`8` `UNCONDITIONAL-CORE` declarations:** Proved directly in pure Mathlib with zero custom axioms across `Proofs/NonCircularHierarchy.lean`, `Proofs/MonotonicityODE.lean`, `Proofs/HausdorffFrostmanSharpness.lean`, `Proofs/ConformalAndSolitons.lean`, `Proofs/BlockProjectionAndS2.lean`, `Proofs/CurvatureCancellation.lean`, `Proofs/FrequencyAndHeight.lean`, and `Proofs/RadialTestCentersFubini.lean`.
- **`2` `CONSISTENCY-WITNESS` declarations (`nv_individual_varifold_interfaces`, `nv_joint_varifold_interface`):** Constructive inhabitance witnesses on a regular flat-sheet model (`Proofs/ConsistencyWitnesses.lean`).
- **`6` `CONDITIONAL-DEDUCTION` declarations (`PROVED GIVEN`):** Top-level assemblies for Theorems 1.1–1.4 and Sections 4–6 (`Proofs/MainAssemblies.lean`, re-exported by `Paper/Statements.lean`) over explicit typed interfaces in `Defs/Core.lean`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
