# RiemannianVarifoldRegularity (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional geometric, analytic, curvature-cancellation, Hausdorff-dimension, and Frostman core engines together with the conditional main-theorem assemblies for *Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension*.

All 8 unconditional core engines (`noncircular_regularity_hierarchy_and_slow_dilation`, `lem_2_1_monotonicity_ode_and_mvi_core`, `hausdorff_dimension_frostman_bilipschitz_and_sharpness`, `prop_2_2_conformal_f_stationarity_and_solitons`, `sec_3_block_projection_polar_frame_and_s2_witness`, `prop_3_1_riemann_bianchi_codazzi_cancellation`, `prop_5_2_frequency_inequality_and_height_contradiction`, `prop_6_3_adapted_radial_test_centers_and_fubini`) and 2 consistency witnesses are proved from Lean's three standard axioms alone; the 6 top-level assemblies for Theorems 1.1–1.4 and Sections 4–6 are proved conditional on explicit typed geometric-measure-theory interfaces (`Defs/Core.lean`) with zero custom axioms.

See `WHAT_TO_READ.md` for the full scope guide, cited external sources, and verification record, and `CLAIM_MAP.tsv` for the declaration-to-paper table.

## How to Verify

Install Lean `v4.35.0` (via `elan`) and Mathlib `v4.35.0` cache, then run from `lean/`:

```sh
lake build RiemannianVarifoldRegularity && lake env lean PrintAxioms.lean
```

A clean run completes with exit code `0`, zero warnings, zero `sorry`, and prints only subsets of `[propext, Classical.choice, Quot.sound]` for all 16 declarations.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
