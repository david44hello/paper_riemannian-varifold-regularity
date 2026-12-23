# Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/HJTWP.UYRJP  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550603  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25230903  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02328

## Abstract

Allard's 1972 regularity theorem shows that a stationary integral $`m`$-varifold is smooth on an open dense set, yet whether its interior singular set can have positive $`m`$-dimensional measure in a curved manifold has remained open without stability or minimizing assumptions. We prove that in any smooth Riemannian manifold $`(M^{m+n}, g)`$, every stationary integral $`m`$-varifold satisfies $`\dim_{\mathcal{H}_g}(\mathrm{Sing}\,V) \le m - 1`$ and hence $`\mathcal{H}^m_g(\mathrm{Sing}\,V) = 0`$, with no stability, minimizing, orientability, density, or codimension hypotheses. We also prove the Riemannian multiplicity-$`Q`$ local regularity criterion. By conformal equivalence, the same codimension-one bound follows for every smoothly weighted ($`f`$-stationary) integral varifold (including higher-codimension mean curvature flow self-shrinkers, solitons, and negative-time slices of Brakke tangent flows) and for higher-codimension Almgren–Pitts min-max minimal varifolds.

## Files

- `goel_riemannian_varifold_regularity_v3.pdf` — preprint PDF (`v3`, 39 pages)
- `goel_riemannian_varifold_regularity_v3.tex` — LaTeX source (`v3`, compiles with `pdflatex` next to the two figures)
- `fig1_singular_dim_landscape.pdf` — Figure 1 vector graphic.
- `fig2_fermi_nonorthogonality.pdf` — Figure 2 vector graphic.
- `lean/` — Lean 4 formalization (Mathlib); see `lean/WHAT_TO_READ.md`.
- `comparator/` — `lake comparator` challenge for the statements formalized in `lean/`.
- `lean_tauceti/` — Companion Lean 4 development built on the TauCeti Riemannian-geometry library; see `lean_tauceti/README.md`.

Earlier versions remain available at the tags [`v1`](https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v1) and [`v2`](https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 16 checked statements are proved unconditionally (identities and estimates behind Lemma 2.1 and Propositions 2.2, 3.1, 3.2, 5.2, and 6.3, the projection algebra of Section 3, the choice of the regularity orders, facts on Hausdorff dimension for Theorem 1.1, and two consistency checks of the inputs on a flat model), and 6 (abstract versions of Theorems 1.1–1.4 and the chain of Sections 4–6) are proved from cited results and steps that this paper proves by hand, which already contain the main reductions of Sections 5 and 6, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.4 and 4.1 are not formalized as stated.

The companion development in `lean_tauceti/` proves 23 further statements outright. It uses no custom axioms and is checked with Lean's kernel checker, outside the comparison above. See `lean_tauceti/README.md`.

## Rights

Paper (PDF, LaTeX source, and figures): All rights reserved.  
Lean code in `lean/`, `comparator/`, and `lean_tauceti/`: Apache License 2.0 (see `LICENSE` and `LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:24:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
