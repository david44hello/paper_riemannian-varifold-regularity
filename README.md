# Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**First version:** December 14, 2026  
**This version (v2):** December 17, 2026

## Abstract

Allard's 1972 regularity theorem shows that a stationary integral $`m`$-varifold is smooth on an open dense set, yet whether its interior singular set can have positive $`m`$-dimensional measure in a curved manifold has remained open without stability or minimizing assumptions. We prove that in any smooth Riemannian manifold $`(M^{m+n}, g)`$, every stationary integral $`m`$-varifold satisfies $`\dim_{\mathcal{H}_g}(\mathrm{Sing}\,V) \le m - 1`$ and hence $`\mathcal{H}^m_g(\mathrm{Sing}\,V) = 0`$, with no stability, minimizing, orientability, density, or codimension hypotheses. We also prove the Riemannian multiplicity-$`Q`$ local regularity criterion. By conformal equivalence, the same codimension-one bound follows for every smoothly weighted ($`f`$-stationary) integral varifold (including higher-codimension mean curvature flow self-shrinkers, solitons, and negative-time slices of Brakke tangent flows) and for higher-codimension Almgren–Pitts min-max minimal varifolds. Core structural steps of the proofs are verified in Lean.

## Files

- `goel_riemannian_varifold_regularity_v2_6e7025b5.pdf` — Preprint manuscript (v2, 39 pages).
- `goel_riemannian_varifold_regularity_v2.tex` — Complete standalone LaTeX source (compiles directly with `pdflatex` alongside the two vector figure PDFs).
- `fig1_singular_dim_landscape.pdf` — Figure 1 vector graphic.
- `fig2_fermi_nonorthogonality.pdf` — Figure 2 vector graphic.
- `lean/` — Lean 4 formalization (Mathlib); see `lean/WHAT_TO_READ.md`.
- `comparator/` — `lake comparator` challenge for the statements formalized in `lean/`.
- `lean_tauceti/` — Companion Lean 4 development built on the TauCeti Riemannian-geometry library; see `lean_tauceti/README.md`.

Version v1 remains available at tag [`v1`](https://github.com/david44hello/paper_riemannian-varifold-regularity/tree/v1).

## Formalization

Core structural steps of the proofs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). The companion development in `lean_tauceti/` uses zero custom axioms and is checked with Lean's kernel checker. Paper page 1 (Footnote 2) states the exact scope.

## Rights

Paper (PDF, LaTeX source, and figures): All rights reserved.  
Lean code in `lean/`, `comparator/`, and `lean_tauceti/`: Apache License 2.0 (see `LICENSE` and `LICENSE-APACHE`).
