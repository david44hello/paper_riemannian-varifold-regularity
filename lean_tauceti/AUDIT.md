# Verification Audit — RiemannianVarifoldRegularityTauCeti

## Build and Axiom Receipts

- **Toolchain & Pinned Dependency:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files), pinned `TauCeti` rev `040e460d13a512f97280ca701265d75f71114490`.
- **Full Library Build (`lake build RiemannianVarifoldRegularityTauCeti`):** `PASS` (`3285` jobs, `0` errors, `0` warnings, `0` `sorry`, `0` custom axioms; `6` `.lean` files = `849` lines).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `23/23` mapped declarations report `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Independent Verification:** Fresh isolated offline build, native `leanchecker` replay on all modules, and independent axiom probes are recorded in the independent cold verification receipt.

## Tracked File SHA-256 Manifest

- `LICENSE` (`202` lines): `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`
- `README.md` (`18` lines): `a731a76ad2633468eb5b6dd31638bf29842b00b2c5bd92f2c6a5af541eed73fa`
- `lean_tauceti/.gitignore` (`5` lines): `58f799424d1c04d5ab8529a1eb8daaf236e97a2d037cb1152385059a0da5acc5`
- `lean_tauceti/CLAIM_MAP.tsv` (`24` lines): `a8c4cc68e8f412845e985f74e8a248f2a8d8e1b1954b8454ec6aec41ff56e861`
- `lean_tauceti/LICENSE` (`202` lines): `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`
- `lean_tauceti/PrintAxioms.lean` (`35` lines): `a408a2043e1e86ac612aedb254ebe3cd905ca55f855a057dde5e3622b10a0cc4`
- `lean_tauceti/README.md` (`17` lines): `39b9e9c32972ef0094bfd8aeada56d95e1458b8fa83a29c4122df1b4d3e1f081`
- `lean_tauceti/RiemannianVarifoldRegularityTauCeti/GeodesicNormalAndGradient.lean` (`102` lines): `17b9186fb25a67ac5e46e548fa6ea9845579829bb7a7397a79695871e9ffdc46`
- `lean_tauceti/RiemannianVarifoldRegularityTauCeti/RiemannianConformalTransfer.lean` (`221` lines): `163c2391816457637eaab55ec89774eb1e9036e8315ec1634c3a6691074b0453`
- `lean_tauceti/RiemannianVarifoldRegularityTauCeti/SmoothCurvatureCancellations.lean` (`231` lines): `9faea698ae7717bbd187f7b45621b0fbf03318c00f7174bd821548d928611d58`
- `lean_tauceti/RiemannianVarifoldRegularityTauCeti/VitaliDensityTransfer.lean` (`253` lines): `d3b14c855ac8cb20f88b23eb2af0fbef7b4a8d4b21bcc1a662c06225106534c8`
- `lean_tauceti/RiemannianVarifoldRegularityTauCeti.lean` (`7` lines): `cd1a6c2d8e83c38cbf29953f4ef996e5c48a3bd45d68c82161ecce6f63a237db`
- `lean_tauceti/lake-manifest.json` (`129` lines): `f341946f7b27ac85974cd522b9d4d4b978cc0d921a474424b4abfff6ec93e66a`
- `lean_tauceti/lakefile.toml` (`18` lines): `665c88a8d33df0c57e02c76260dd1f9ad13d5ac10a17d2742568ea8720a02dde`
- `lean_tauceti/lean-toolchain` (`1` lines): `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
