# What to Read — `RiemannianVarifoldRegularity`

This guide describes the Lean `v4.35.0` (`module` mode, Mathlib `v4.35.0`) formalization accompanying *Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension*.

## 1. What Is Proved Unconditionally (8 Core Engines, Lean Standard Axioms Alone)

All 8 declarations below are proved directly in Pure Mathlib with zero external interfaces and zero custom axioms:

1. **`noncircular_regularity_hierarchy_and_slow_dilation`** (`Proofs/NonCircularHierarchy.lean`; Sections 2.1, 5.1, 6.2 Eqs. (2.2), (6.10)–(6.11), 7.2):
   - Parameterized non-circular regularity tower `JmetOf Jse jCoeff m n Q ≥ 16` for arbitrary auxiliary thresholds `(Jse, jCoeff)` with strict inequalities for `(p, J₀, β₁, ζ, κ, j_center, j_fit, q, s, k₀)` and monotonicity in `Q`.
   - Failed-fit dilation exponent positivity `2 J_met − σ(2 + k) > 0` for all `0 < σ < 1` and `0 ≤ k ≤ J_met`, driving `m₀^{2 J_met − σ(2 + k)} → 0` as `m₀ ↓ 0`.
   - Simultaneous slow physical dilation `d'_i ↓ 0` dominating finitely many null sequences with positive exponents, plus exact rate-independent curvature-height decoupling `(L_i / d'_i)² · (d'_i)² |z_i|² = L_i² |z_i|² = o(a_i²)`.
2. **`lem_2_1_monotonicity_ode_and_mvi_core`** (`Proofs/MonotonicityODE.lean`; Section 2.2, Lemma 2.1 Eqs. (2.3)–(2.5)):
   - Weighted Riemannian monotonicity ODE proving `r ↦ exp(C₀ Λ₀ r²) I(r)` nondecreasing and explicit lower density bound `I(r) ≥ exp(−C₀ Λ₀ r²) ω_m ≥ (1/2) ω_m`.
   - Quasi-subharmonic mean-value ODE proving `r ↦ exp((C₀ Λ₀ + κ₀/4) r²) J(r)` nondecreasing and Eq. (2.4).
   - Radial cutoff primitive `F_r(t) = ∫_t^r s f(s/r) ds` obeying `F_r'(t) = −t f(t/r)` and `0 ≤ F_r(t) ≤ (1/2) r² f(t/r)`.
3. **`hausdorff_dimension_frostman_bilipschitz_and_sharpness`** (`Proofs/HausdorffFrostmanSharpness.lean`; Sections 1, 2.3 Prop. 2.2(3), 6.3, 7.3(1)):
   - Genuine Mathlib `dimH S ≤ m − 1 ⇒ μH[m] S = 0` (`m ≥ 1`).
   - Countable-cover local bi-Lipschitz invariance of `dimH` and `μH[m]`-nullity (`LocalBiLipschitzEquiv`, valid on noncompact conformal weights such as `e^{−|x|²/(2m)}` on `ℝ^{m+n}`).
   - Frostman's Lemma on second-countable metric spaces: `σ ≠ 0` and `σ(B_r(x)) ≤ C r^s ⇒ ENNReal.ofReal s ≤ dimH σ.support`.
   - Explicit sharpness witness in every dimension `m ≥ 1` and codimension `n ≥ 1`: two distinct `m`-planes `coordMPlane1 m n ≠ coordMPlane2 m n` in `ℝ^{m+n}` meeting along an `(m − 1)`-plane with exact `dimH = m − 1`.
4. **`prop_2_2_conformal_f_stationarity_and_solitons`** (`Proofs/ConformalAndSolitons.lean`; Section 2.3 Prop. 2.2 Eqs. (2.6)–(2.7), Section 7.1 Thm. 1.3(1)–(2)):
   - Conformal `m`-volume scaling `(e^{2f/m})^{m/2} = e^f` and exact algebraic first-variation splitting under `Y = e^f X`.
   - Exact Mathlib Fréchet gradients of the self-shrinker `−(1/4)‖x‖²`, translating soliton `⟨v, x⟩`, and expanding soliton `+(1/4)‖x‖²` potentials in `ℝ^d`.
   - Backward heat-kernel `∂_τ` and `D_x` derivatives, Huisken completion-of-squares identity, annulus exponential decay as `τ ↓ 0`, and self-similar negative-time slice rescaling.
5. **`sec_3_block_projection_polar_frame_and_s2_witness`** (`Proofs/BlockProjectionAndS2.lean`; Sections 3.1–3.2, Prop. 3.2(1)):
   - Orthogonal block-projection algebra on `E = H ⊕ V`: `B = I_H − P_hh` self-adjoint with `0 ≤ B ≤ I`, `tr P_vv = e ∈ [0, m]`, `P_hv P_vh = B − B²`, `‖P_vh a‖² = ⟨Ba, a⟩ − ‖Ba‖² ≤ ⟨Ba, a⟩`, `‖P_vh a‖ ≤ √e ‖a‖`, and deficient-rank tilt lower bound `e ≥ 15/16`.
   - Uniformly small Fermi-tube polar-projection lower bound `≥ 15/16` for orthonormal frames.
   - Exact `S² × ℝ` fiber non-orthogonality witness `⟨J(t), D(t)⟩ = (sin t cos t / t − 1) / 2` obeying `|⟨J(t), D(t)⟩ + t²/3| ≤ t⁴/15` for all `t ≠ 0` and `< 0` on `(0, π/2]`.
6. **`prop_3_1_riemann_bianchi_codazzi_cancellation`** (`Proofs/CurvatureCancellation.lean`; Section 3.3 Prop. 3.1, Section 3.4 Prop. 3.2(1)):
   - Algebraic Riemann curvature cancellations: 3-parameter vertical First-Bianchi identity `−(R(X, v₀) z₀ + R(X, z₀) v₀) + R(z₀, v₀) X = −2 R(X, z₀) v₀`, skew-symmetry killing symmetric vertical-vertical contraction `tr(S ∘ R(X, z₀)) = 0`, and exact Cartan–Codazzi–Jacobi horizontal trace cancellation.
   - Young scaling absorption `|z|² √e ≤ (1/2) γ (|z|² + e) ≤ γ (e + λ)`.
   - Projection Jacobian eigenvalue bounds `1 − ∏ √(1 − b_i) ≤ e` and `2(1 − ∏ √(1 − b_i)) − e ≤ 2 e²` for `e ≤ 1/2`.
7. **`prop_5_2_frequency_inequality_and_height_contradiction`** (`Proofs/FrequencyAndHeight.lean`; Section 5.2 Prop. 5.2 Eqs. (5.9)–(5.12)):
   - Exact full-gradient frequency formulation: `1 − h_r = b / ‖w‖²`, `‖P_T w − h_r w‖² = b · h_r`, sharp constant-1 inequality `⟨Z, P_T w⟩² ≤ ‖Z‖² b h_r`, integrated Cauchy–Schwarz inequality, horizontal product-rule identity Eq. (5.10), and height-derivative identity `⟨Y, P_T w⟩ = ρ h_r`.
   - Real-integral `L^q` (`q > 2`) cutoff contradiction on shrinking exceptional sets `A_i`.
8. **`prop_6_3_adapted_radial_test_centers_and_fubini`** (`Proofs/RadialTestCentersFubini.lean`; Section 6.3 Prop. 6.3 Eqs. (6.13), (6.17)–(6.23)):
   - Exact zero-curvature-error adapted radial identity `⟨Y, G⟩ = ‖U‖² + ‖Z‖² = d²` and radial normal projection lower bound.
   - Fubini–Fatou radial integrability `∫_0^l t^{s − m} dt = l^{s − m + 1} / (s − m + 1)` for `s > m − 1`.
   - Averaged-to-pointwise positivity on compact measure supports `σ.support` (Eq. (6.13)) and quadratic Fermi-normal shift height expansion.

## 2. Constructive Non-Vacuity Witnesses (2 Declarations)

- `nv_individual_varifold_interfaces` and `nv_joint_varifold_interface` (`Proofs/ConsistencyWitnesses.lean`) constructively inhabit every typed interface structure in `Defs/Core.lean` simultaneously on a concrete smooth regular flat-sheet model (`m = 2, n = 1` in `ℝ³`), demonstrating logical consistency (non-vacuity) of all hypotheses.

## 3. Conditional Main-Theorem & Section-Pipeline Assemblies (6 Declarations, `PROVED GIVEN`)

All 6 top-level assemblies (`Proofs/MainAssemblies.lean`, re-exported by `Paper/Statements.lean`) use zero custom axioms; external differential-geometry and geometric-measure-theory inputs enter solely as explicit fields of typed structures in `Defs/Core.lean`:

- **`thm_1_1_riemannian_singular_dim_and_ae_regularity`** (`PROVED GIVEN RiemannianDimReductionInput`): combines the curved blow-up and Euclidean measure-theoretic dimension reduction (Brena–Decio–De Lellis `[BDD25]`, `[Ope26b]` Proposition 8.1) with Lean's proved Frostman's Lemma, `dimH ≤ m − 1 ⇒ μH[m] = 0`, and explicit two-plane sharpness in `ℝ^{m+n}`.
- **`thm_1_2_riemannian_mult_q_local_regularity`** (`PROVED GIVEN MultQLocalRegularityInput`): takes the Section 5 dichotomy (`[Ope26a]` Propositions 8.3–8.4) together with rectifiable almost-everywhere typicality (`[BDD25]`, `[NV20]`) and Lemma 2.1 Vitali absolute continuity; Lean eliminates the positive-height `L^q` (`q > 2`) branch via `prop_5_2_frequency_inequality_and_height_contradiction`.
- **`thm_1_3_f_stationary_and_mcf_solitons`** (`PROVED GIVEN ConformalFStationaryInput`): transfers Theorem 1.1 across noncompact conformal weights `g̃ = e^{2f/m} g` via Lean's proved countable-cover local bi-Lipschitz invariance, and pairs it with Lean's proved exact Fréchet gradients of the self-shrinker, translating soliton, and expanding soliton potentials.
- **`thm_1_3_part2_brakke_tangent_flows`** (`PROVED GIVEN BrakkeTangentFlowInput`): applies Theorem 1.3 Part (1) and self-similar dilation (`[Ilm95]` Lemma 8 / `[ST22]` Definition 2.1 / localized Huisken monotonicity) to prove `dimH (Sing ν_t) ≤ m − 1` and `μH[m] (Sing ν_t) = 0` for every negative time `t < 0`.
- **`thm_1_4_minmax_and_noncircular_finite_metric_regularity`** (`PROVED GIVEN MinMaxAndFiniteMetricInput`): applies Theorem 1.1 to Almgren–Pitts min-max stationary integral varifolds (`[GT26]`, `[LMN18]`), instantiates Lean's explicit non-circular `J_met = JmetOf JseReq jCoeffReq m n Q ≥ 16`, and combines Theorem 1.1 and Theorem 1.2 with interior Schauder bootstrapping. *(Implementation note: in `MinMaxAndFiniteMetricInput`, `finiteRegInput.ctx` models the multiplicity-bounded locus `{Θ ≤ Q}` with `Sing_{≤ Q} V = Spt_{≤ Q} V \ Reg_{≤ Q} V`, and `finiteMultQInput.HasSmoothMultQSheet` represents the Proposition 5.2 local `C^{j_center}` minimal sheet prior to `schauder_upgrade` to `C^{J_met + 2, α}`.)*
- **`sec_4_to_6_signed_excess_and_blowup_pipeline`** (`PROVED GIVEN Sections4To6PipelineInput`): chains Theorem 4.1, Proposition 5.1, Propositions 6.1–6.3, Lean's proved averaged-to-pointwise passage on `σ.support`, `[Ope26b]` Proposition 8.1, and Lean's proved Frostman's Lemma into `dimH (Sing V) ≤ m − 1` and `μH[m] (Sing V) = 0`.

## 4. Explicit Scope Boundary

Riemannian Fermi exponential maps, Jacobi-field Taylor expansions along normal geodesics, intrinsic rectifiable varifold first-variation calculus, Sobolev/Neumann elliptic inversion for local `g`-minimal graphs, Whitney center-manifold gluing, parabolic heat-semigroup contact charging (`[Ope26a]` Sections 4–6), Euclidean measure-theoretic dimension reduction (`[Ope26b]` Proposition 8.1), and integral Brakke-flow compactness (`[Ilm95]`, `[ST22]`) remain in the paper and enter the 6 conditional assemblies solely through the explicit typed interfaces in `Defs/Core.lean`.

## 5. Verification Record

Verification covers a clean offline build from empty (`lake build RiemannianVarifoldRegularity`), `#print axioms` on all 16 declarations (`PrintAxioms.lean`), native `leanchecker` replay, concurrent external kernel replay (`lean4lean`, `con-leche`, `con-ron`, bundled NanoDa, standalone `nanoda 0.4.32`, Lean default and paranoid), and sandboxed `lake comparator` in standard, `--paranoid`, and standalone `nanoda 0.4.32` modes against `comparator/Challenge.lean`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
