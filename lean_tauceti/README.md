# RiemannianVarifoldRegularityTauCeti (Lean 4 + TauCeti)

Additive Step-2 deepening companion (`Lean v4.35.0`, `module` mode, pinned `TauCeti` `040e460d`) for *Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension*.

All 23 declarations across 4 modules (`VitaliDensityTransfer`, `RiemannianConformalTransfer`, `SmoothCurvatureCancellations`, `GeodesicNormalAndGradient`) are proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## How to Verify

From `lean_tauceti/` (with Lean `v4.35.0` and `TauCeti` `040e460d` available):

```sh
lake build RiemannianVarifoldRegularityTauCeti && lake env lean PrintAxioms.lean
```

See `CLAIM_MAP.tsv` for the 23-row declaration map and `AUDIT.md` for the verification record and SHA-256 manifest.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
