-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Core Definitions and Typed Conditional Interfaces for `RiemannianVarifoldRegularity`

Pure-Mathlib definitions and typed conditional-implication interfaces accompanying
*Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension*.

## Scope Architecture

- **8 Unconditional Pure-Mathlib Core Engines (`UNCONDITIONAL-CORE`, zero external interfaces):**
  1. `noncircular_regularity_hierarchy_and_slow_dilation` (Section 2.1, Section 5.1, Section 6.2 Eqs. (2.2), (6.10)--(6.11), Section 7.2)
  2. `lem_2_1_monotonicity_ode_and_mvi_core` (Section 2.2, Lemma 2.1 Eqs. (2.3)--(2.5))
  3. `hausdorff_dimension_frostman_bilipschitz_and_sharpness` (Section 1, Section 2.3 Prop. 2.2(3), Section 6.3, Section 7.3(1))
  4. `prop_2_2_conformal_f_stationarity_and_solitons` (Section 2.3 Prop. 2.2 Eqs. (2.6)--(2.7), Section 7.1 Thm. 1.3(1)--(2))
  5. `sec_3_block_projection_polar_frame_and_s2_witness` (Section 3.1--3.2, Prop. 3.2(1))
  6. `prop_3_1_riemann_bianchi_codazzi_cancellation` (Section 3.3 Prop. 3.1, Section 3.4 Prop. 3.2(1))
  7. `prop_5_2_frequency_inequality_and_height_contradiction` (Section 5.2 Prop. 5.2 Eqs. (5.9)--(5.12) & final `L^q` (`q > 2`) height contradiction)
  8. `prop_6_3_adapted_radial_test_centers_and_fubini` (Section 6.3 Prop. 6.3 Eqs. (6.13), (6.17)--(6.23))
- **2 Structural Non-Vacuity Witnesses (`CONSISTENCY-WITNESS`):**
  `nv_individual_varifold_interfaces`, `nv_joint_varifold_interface` constructively witnessing
  inhabitance of every typed interface structure below on a regular model.
- **6 Conditional Main-Theorem & Pipeline Assemblies (`CONDITIONAL-DEDUCTION`, `PROVED GIVEN`):**
  `thm_1_1_riemannian_singular_dim_and_ae_regularity`,
  `thm_1_2_riemannian_mult_q_local_regularity`,
  `thm_1_3_f_stationary_and_mcf_solitons`,
  `thm_1_3_part2_brakke_tangent_flows`,
  `thm_1_4_minmax_and_noncircular_finite_metric_regularity`,
  `sec_4_to_6_signed_excess_and_blowup_pipeline`.
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace RiemannianVarifoldRegularity

/-! ### Part 1: Pure-Mathlib Definitions for the Unconditional Core Engines -/

/-! #### 1.1 Non-Circular Regularity Hierarchy (Section 2.1, Section 5.1, Section 7.2) -/

/-- Kernel exponent `p = 4` (satisfying `p ≥ 4`, Section 2.1(1)). -/
@[expose] public def pKernel : ℕ := 4

/-- Height-exponent order `J₀(m) = m + p + 4` (Section 2.1(1)). -/
@[expose] public def J0Order (m : ℕ) : ℕ := m + pKernel + 4

/-- Explicit parameter `β₁ = 1/8` satisfying `0 < β₁ < 1/4` (Section 2.1(1)). -/
@[expose] public noncomputable def beta1Param : ℝ := 1 / 8

/-- Explicit parameter `ζ(m) = 1 / (2m + 2)` satisfying `0 < ζ < min(1, 1/m)` (Section 2.1(1)). -/
@[expose] public noncomputable def zetaParam (m : ℕ) : ℝ := 1 / (2 * (m : ℝ) + 2)

/-- Explicit parameter `κ(m)` satisfying `0 < κ`, `3κ < ζ(m)`, and `κ(2 J₀(m) + 4) < 2 β₁`
(Section 2.1(1)). -/
@[expose] public noncomputable def kappaParam (m : ℕ) : ℝ :=
  1 / (8 * ((J0Order m : ℝ) + 2) + 6 * (m : ℝ) + 6)

/-- Center-manifold order `j_center > max(J_se, m/2 + 6)` built from any prescribed
signed-excess threshold `J_se` (Section 2.1(3)). -/
@[expose] public def jCenterOf (Jse : ℕ → ℕ → ℕ → ℕ) (m n q' : ℕ) : ℕ :=
  max (max 6 (Jse m n q')) (m / 2 + 6) + 2

/-- Local-fit order `j_fit = j_center + 1` (Section 2.1(3)). -/
@[expose] public def jFitOf (Jse : ℕ → ℕ → ℕ → ℕ) (m n q' : ℕ) : ℕ :=
  jCenterOf Jse m n q' + 1

/-- Sobolev order `q(m) > m/2 + 1` (Section 2.1(4)). -/
@[expose] public def qSobOrder (m : ℕ) : ℕ := m / 2 + 2

/-- Elliptic inversion order `s > m/2 + j_fit + 3` (Section 2.1(4)). -/
@[expose] public def sSobOf (Jse : ℕ → ℕ → ℕ → ℕ) (m n q' : ℕ) : ℕ :=
  m / 2 + jFitOf Jse m n q' + 4

/-- Local fitting exponent `k₀ > j_fit + 4` (Section 2.1(4)). -/
@[expose] public def k0Of (Jse : ℕ → ℕ → ℕ → ℕ) (m n q' : ℕ) : ℕ :=
  jFitOf Jse m n q' + 5

/-- Single-count ambient metric regularity step built from arbitrary prescribed auxiliary
thresholds `(J_se, j_coeff)` (Section 2.1(5)). -/
@[expose] public def JmetStepOf (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n q' : ℕ) : ℕ :=
  max (jFitOf Jse m n q')
    (max (k0Of Jse m n q')
      (max (qSobOrder m + 2)
        (max (sSobOf Jse m n q' + 2) (jCoeff m n q')))) + 10

/-- Non-circular ambient metric regularity integer `J_met(m, n, Q)` selected strictly last
for arbitrary prescribed auxiliary thresholds `(J_se, j_coeff)` (Section 2.1(5), Theorem 1.4(2)). -/
@[expose] public def JmetOf (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n Q : ℕ) : ℕ :=
  (Finset.Icc 1 Q).sup (fun q' => JmetStepOf Jse jCoeff m n q')

/-! #### 1.2 Cutoff Primitive for Lemma 2.1(2) (Section 2.2) -/

/-- Radial primitive `F_r(t) = ∫_t^r s f(s/r) ds` used in Lemma 2.1(2) (Section 2.2). -/
@[expose] public noncomputable def radialCutoffPrimitive (f : ℝ → ℝ) (r t : ℝ) : ℝ :=
  ∫ s in t..r, s * f (s / r)

/-! #### 1.3 Intersecting `m`-Planes Sharpness Witness in `ℝ^{m+n}` (Section 7.3(1)) -/

/-- First coordinate `m`-plane `Π₁ = {x ∈ ℝ^{m+n} : x_j = 0 for all j ≥ m}` (Section 7.3(1)). -/
@[expose] public def coordMPlane1 (m n : ℕ) : Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {x | ∀ j : Fin (m + n), m ≤ j.val → x j = 0}

/-- Second `m`-plane `Π₂ = {x ∈ ℝ^{m+n} : x_j = 0 for j ≥ m+1 and x_{m-1} = x_m}` meeting `Π₁`
transversely along the `(m-1)`-plane `L = Π₁ ∩ Π₂` (Section 7.3(1)). -/
@[expose] public def coordMPlane2 (m n : ℕ) : Set (EuclideanSpace ℝ (Fin (m + n))) :=
  {x | (∀ j : Fin (m + n), m + 1 ≤ j.val → x j = 0) ∧
    ∀ i j : Fin (m + n), i.val + 1 = m → j.val = m → x i = x j}

/-! #### 1.4 MCF Soliton Potentials and Backward Heat Kernel (Section 2.3 & Section 7.1) -/

/-- Self-shrinker conformal weight `f(x) = -(1/4) ‖x‖²` (Theorem 1.3(1), Section 7.1). -/
@[expose] public noncomputable def shrinkerPotential {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / 4 : ℝ) * ‖x‖ ^ 2

/-- Translating soliton conformal weight `f(x) = ⟨v, x⟩` (Theorem 1.3(1), Section 7.1). -/
@[expose] public noncomputable def translatorPotential {d : ℕ}
    (v x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  inner ℝ v x

/-- Expanding soliton conformal weight `f(x) = +(1/4) ‖x‖²` (Theorem 1.3(1), Section 7.1). -/
@[expose] public noncomputable def expanderPotential {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 2

/-- `m`-dimensional backward heat kernel `G(x, τ) = (4πτ)^{-m/2} exp(-‖x‖² / (4τ))`
with `τ = -t > 0` (Section 7.1, Case B). -/
@[expose] public noncomputable def backwardHeatKernel {d : ℕ} (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  (4 * Real.pi * τ) ^ (-(m : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * τ))

/-! #### 1.5 `S² × ℝ` Fiber Non-Orthogonality Witness (Section 3.2(2)) -/

/-- Horizontal Jacobi field `J(t) = (cos t · e₁ + e₃) / √2` on unit `S² × ℝ` (Section 3.2(2)). -/
@[expose] public noncomputable def s2CrossR_J (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i =>
    match i.val with
    | 0 => Real.cos t / Real.sqrt 2
    | 1 => 0
    | _ => 1 / Real.sqrt 2)

/-- Vertical fiber differential `D(t) = ((sin t / t) · e₁ - e₃) / √2` on unit `S² × ℝ`
(Section 3.2(2)). -/
@[expose] public noncomputable def s2CrossR_D (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i =>
    match i.val with
    | 0 => Real.sin t / (t * Real.sqrt 2)
    | 1 => 0
    | _ => -(1 / Real.sqrt 2))

/-! #### 1.6 Algebraic Riemann Curvature Tensor (Section 2.1 & Section 3.3) -/

/-- Algebraic Riemann curvature tensor on a real inner product space `E`, obeying antisymmetry
in `(1, 2)` and `(3, 4)`, pair symmetry, and the First Bianchi identity (Section 2.1, Section 3.3). -/
structure AlgCurvTensor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- Curvature endomorphism `(X, Y, Z) ↦ R(X, Y)Z`. -/
  R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E
  /-- Skew-symmetry in the first pair: `R(X, Y)Z = -R(Y, X)Z`. -/
  antisymm_12 : ∀ x y z : E, R x y z = -R y x z
  /-- Skew-symmetry in the second pair: `⟨R(X, Y)Z, W⟩ = -⟨R(X, Y)W, Z⟩`. -/
  antisymm_34 : ∀ x y z w : E, inner ℝ (R x y z) w = -inner ℝ (R x y w) z
  /-- Pair symmetry: `⟨R(X, Y)Z, W⟩ = ⟨R(Z, W)X, Y⟩`. -/
  pair_symm : ∀ x y z w : E, inner ℝ (R x y z) w = inner ℝ (R z w x) y
  /-- First Bianchi identity: `R(X, Y)Z + R(Y, Z)X + R(Z, X)Y = 0`. -/
  first_bianchi : ∀ x y z : E, R x y z + R y z x + R z x y = 0

/-! #### 1.7 Countable-Cover Local Bi-Lipschitz Equivalence (Section 2.3 Proposition 2.2) -/

/-- A map `f : X → Y` is locally bi-Lipschitz on a countable cover `{U_k}_{k : ℕ}` of `X`
(covering noncompact conformal weights such as `e^{-|x|²/(2m)}` on `ℝ^{m+n}`). -/
structure LocalBiLipschitzEquiv (X Y : Type*) [EMetricSpace X] [EMetricSpace Y] where
  toFun : X → Y
  cover : ℕ → Set X
  cover_univ : (⋃ k : ℕ, cover k) = Set.univ
  K_lip : ℕ → NNReal
  K_antilip : ℕ → NNReal
  hK_antilip : ∀ k, K_antilip k ≠ 0
  lip_on : ∀ k, LipschitzOnWith (K_lip k) toFun (cover k)
  antilip_on : ∀ k, ∀ x ∈ cover k, ∀ y ∈ cover k,
    edist x y ≤ (K_antilip k : ℝ≥0∞) * edist (toFun x) (toFun y)

/-! ### Part 2: Typed Conditional-Implication Interfaces for Main Theorems 1.1--1.4 -/

/-- Ambient metric-space context for a stationary integral `m`-varifold `V` in an open subset `U`
of an `(m + n)`-dimensional smooth Riemannian manifold `(M, g)` (Section 1). -/
structure RiemannianVarifoldContext where
  /-- Ambient manifold carrier type equipped with its Riemannian distance metric `g`. -/
  M : Type
  /-- Extended metric structure induced by `g` (supplying Mathlib's `dimH` and `μH[m]`). -/
  instEMetric : EMetricSpace M
  /-- Borel measurable space on `(M, g)`. -/
  instMeas : MeasurableSpace M
  /-- Compatibility of the measurable space with the Riemannian topology. -/
  instBorel : BorelSpace M
  /-- Varifold dimension `m ≥ 1`. -/
  m : ℕ
  /-- Codimension `n ≥ 1`. -/
  n : ℕ
  hm : 1 ≤ m
  hn : 1 ≤ n
  /-- Interior singular set `Sing V ⊆ U`. -/
  SingV : Set M
  /-- Interior regular set `Reg V ⊆ U`. -/
  RegV : Set M
  /-- Support of the weight measure `spt ‖V‖_g ∩ U`. -/
  SptV : Set M
  /-- Partition relation `Sing V = Spt V \ Reg V` (Section 1). -/
  sing_eq_diff : SingV = SptV \ RegV

attribute [instance] RiemannianVarifoldContext.instEMetric
attribute [instance] RiemannianVarifoldContext.instMeas
attribute [instance] RiemannianVarifoldContext.instBorel

/-- Typed interface for Theorem 1.1 (Sections 3--6): if `m - 1 < s < dimH (Sing V)`,
Propositions 6.1--6.3 together with `[Ope26b]` Proposition 8.1 produce a nonzero center Radon
measure `σ` on `ℝ^m` obeying the Frostman ball-growth bound `σ(B_r(x)) ≤ C r^s` whose support
satisfies the Euclidean dimension-reduction upper bound `dimH σ.support ≤ m - 1`.
Frostman's lower bound `s ≤ dimH σ.support` and the resulting contradiction are proved in Lean. -/
structure RiemannianDimReductionInput where
  ctx : RiemannianVarifoldContext
  blowup_dim_reduction :
    ∀ s : ℝ, ((ctx.m - 1 : ℕ) : ℝ) < s →
      ENNReal.ofReal s < dimH ctx.SingV →
      ∃ (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin ctx.m))) (C : ℝ≥0∞),
        σ ≠ 0 ∧ 0 < C ∧ C ≠ ∞ ∧
        (∀ x : EuclideanSpace ℝ (Fin ctx.m), ∀ r : ℝ, 0 < r →
          σ (Metric.ball x r) ≤ C * ENNReal.ofReal r ^ s) ∧
        dimH σ.support ≤ ((ctx.m - 1 : ℕ) : ℝ≥0∞)

/-- Typed interface for Theorem 1.2 (Section 5, Proposition 5.2): at every typical multiplicity-`Q`
point, the Section 5 local `g`-minimal fit, glued `C^{j_center}` center manifold, and inward
frequency bootstrap (`[Ope26a]` Propositions 8.3--8.4) yield EITHER a smooth embedded
multiplicity-`Q` minimal sheet OR a positive-height sequence with uniformly bounded real
`L^q` (`q > 2`) moment on shrinking exceptional sets `A_i` and uniformly positive `L^2` moment.
Lean eliminates the positive-height alternative via real-integral `L^q` cutoff estimates. -/
structure MultQLocalRegularityInput where
  ctx : RiemannianVarifoldContext
  /-- Predicate: `p ∈ spt ‖V‖_g ∩ U` admits a unique flat tangent varifold `Q|Π|` and
  vanishing relative multiplicity-defect density `r^{-m} ‖V‖_g(B_r(p) ∩ {θ ≠ Q}) → 0`. -/
  IsTypicalMultQPoint : ctx.M → ℕ → Prop
  /-- Predicate: `p` admits an open neighborhood `W` and smooth embedded `g`-minimal sheet `Σ`
  with `V ⌞ W = Q|Σ|`. -/
  HasSmoothMultQSheet : ctx.M → ℕ → Prop
  /-- Smooth multiplicity-`Q` sheet membership implies regularity (`p ∈ Reg V`). -/
  sheet_implies_reg : ∀ p Q, HasSmoothMultQSheet p Q → p ∈ ctx.RegV
  /-- Section 5 dichotomy (`[Ope26a]` Props. 8.3--8.4): either `V ⌞ W = Q|Σ|` on a neighborhood
  of `p`, or normalized heights on quarter-balls have uniformly bounded `L^q` (`q > 2`) moment
  supported on shrinking sets `A_i` with uniformly positive `L^2` moment. -/
  frequency_bootstrap_dichotomy :
    ∀ p Q, p ∈ ctx.SptV → 1 ≤ Q → IsTypicalMultQPoint p Q →
      HasSmoothMultQSheet p Q ∨
        ∃ (μ : ℕ → MeasureTheory.Measure ctx.M) (A : ℕ → Set ctx.M) (f : ℕ → ctx.M → ℝ)
          (q c C : ℝ),
          (∀ i, MeasureTheory.IsFiniteMeasure (μ i)) ∧ 2 < q ∧ 0 < c ∧
          (∀ i, MeasurableSet (A i)) ∧ (∀ i, ∀ᵐ x ∂μ i, x ∉ A i → f i x = 0) ∧
          (∀ i, MeasureTheory.Integrable (fun x => |f i x| ^ q) (μ i)) ∧
          Filter.Tendsto (fun i => (μ i).real (A i)) Filter.atTop (𝓝 0) ∧
          (∀ i, (∫ x, |f i x| ^ q ∂μ i) ≤ C) ∧ (∀ i, c ≤ ∫ x, (f i x) ^ 2 ∂μ i)
  /-- Rectifiable differentiation (`[BDD25]`, `[NV20]`) + Lemma 2.1 Vitali covering: if every
  typical multiplicity-`Q` point lies in `Reg V`, then `μH[m] (Sing V) = 0`. -/
  ae_typicality_to_null_sing :
    (∀ p Q, p ∈ ctx.SptV → 1 ≤ Q → IsTypicalMultQPoint p Q → p ∈ ctx.RegV) →
    μH[(ctx.m : ℝ)] ctx.SingV = 0

/-- Typed interface for Theorem 1.3 general `f`-stationary varifolds and Part (1) MCF solitons
(Section 2.3 Proposition 2.2 and Section 7.1): links `(U, g)` to `(U, g̃)` (`g̃ = e^{2f/m} g`)
via a countable-cover local bi-Lipschitz equivalence (valid even for noncompact conformal weights
such as the self-shrinker `e^{-|x|²/(2m)}` on `ℝ^{m+n}`) and supplies the stationary Theorem 1.1
reduction in `(U, g̃)`. -/
structure ConformalFStationaryInput where
  /-- Original ambient context `(U, g)` with singular set `Sing_g V`. -/
  baseCtx : RiemannianVarifoldContext
  /-- Conformally rescaled context `(U, g̃)` with `g̃ = e^{2f/m} g` and same dimensions `m, n`. -/
  confInput : RiemannianDimReductionInput
  same_m : confInput.ctx.m = baseCtx.m
  same_n : confInput.ctx.n = baseCtx.n
  /-- Countable-cover local bi-Lipschitz equivalence between `(U, g)` and `(U, g̃)` preserving
  the singular set (Proposition 2.2(3)). -/
  equiv : LocalBiLipschitzEquiv baseCtx.M confInput.ctx.M
  image_sing : equiv.toFun '' baseCtx.SingV = confInput.ctx.SingV

/-- Typed interface for Theorem 1.3 Part (2) (Section 7.1): negative-time slices `{ν_t}_{t < 0}`
of a tangent flow to an `m`-dimensional integral Brakke flow in `ℝ^{m+n}`, under either Ilmanen's
global initial area-ratio bound (`[Ilm95]` eq. (6)) or a uniform local backward area-ratio bound. -/
structure BrakkeTangentFlowInput where
  m : ℕ
  n : ℕ
  hm : 1 ≤ m
  hn : 1 ≤ n
  /-- Singular set `Sing ν_t ⊆ ℝ^{m+n}` of the tangent-flow slice at negative time `t < 0`. -/
  SingSlice : ℝ → Set (EuclideanSpace ℝ (Fin (m + n)))
  /-- Case A: Ilmanen's global initial area-ratio bound (`[Ilm95]` eq. (6)). -/
  hasGlobalAreaRatioBound : Prop
  /-- Case B: Uniform local backward area-ratio bound in a backward parabolic neighborhood. -/
  hasLocalBackwardAreaRatioBound : Prop
  /-- Either Case A or Case B holds. -/
  area_ratio_hyp : hasGlobalAreaRatioBound ∨ hasLocalBackwardAreaRatioBound
  /-- Self-similar dilation relation `Sing ν_t = √(-t) · Sing ν_{-1}` for all `t < 0`
  (obtained from `[Ilm95]` Lemma 8 in Case A, or localized Huisken monotonicity in Case B). -/
  self_similar_slices :
    (hasGlobalAreaRatioBound ∨ hasLocalBackwardAreaRatioBound) →
    ∀ t : ℝ, t < 0 → SingSlice t = (fun x => Real.sqrt (-t) • x) '' SingSlice (-1)
  /-- Normalized `t = -1` slice is an integral self-shrinker `H + (1/2) x^⊥ = 0` whose
  conformal stationary metric `g̃ = e^{-|x|²/(2m)} g_Eucl` admits the Theorem 1.1 reduction. -/
  shrinker_slice_reduction :
    (hasGlobalAreaRatioBound ∨ hasLocalBackwardAreaRatioBound) →
    ∃ ci : ConformalFStationaryInput,
      ci.baseCtx.m = m ∧ ci.baseCtx.n = n ∧
      ∃ e : LocalBiLipschitzEquiv (EuclideanSpace ℝ (Fin (m + n))) ci.baseCtx.M,
        e.toFun '' SingSlice (-1) = ci.baseCtx.SingV

/-- Typed interface for Theorem 1.4 (Section 7.2): Part (1) Almgren--Pitts min-max stationary
integral varifolds (`[GT26]`, `[LMN18]`) and Part (2) non-circular finite metric regularity
`g ∈ C^{J_met(m, n, Q) + 2}(U)` for any prescribed auxiliary regularity thresholds `(J_se, j_coeff)`
on the multiplicity-bounded singular locus `Sing_{≤ Q} V`. -/
structure MinMaxAndFiniteMetricInput where
  /-- Part (1): stationary integral min-max realization `S ∈ IV_m(M)` in closed `(M, g)`. -/
  minmaxInput : RiemannianDimReductionInput
  /-- Part (2): ambient dimensions `m, n ≥ 1` and multiplicity bound `Q ≥ 1`. -/
  m : ℕ
  n : ℕ
  Q : ℕ
  hm : 1 ≤ m
  hn : 1 ≤ n
  hQ : 1 ≤ Q
  /-- Auxiliary signed-excess and graph-operator coefficient order requirements (Section 2.1). -/
  JseReq : ℕ → ℕ → ℕ → ℕ
  jCoeffReq : ℕ → ℕ → ℕ → ℕ
  /-- Finite-regularity metric context `g ∈ C^{J_met + 2}(U)` restricted to `Sing_{≤ Q} V`. -/
  finiteRegInput : RiemannianDimReductionInput
  finiteReg_m : finiteRegInput.ctx.m = m
  finiteReg_n : finiteRegInput.ctx.n = n
  /-- Density-`Q` local regularity interface yielding `C^{J_met + 2, α}` sheets for `0 < α < 1`. -/
  finiteMultQInput : MultQLocalRegularityInput
  finiteMultQ_ctx : finiteMultQInput.ctx = finiteRegInput.ctx
  /-- Interior Schauder bootstrap upgrading local `C^{j_center}` minimal sheets to
  `C^{J_met + 2, α}` for every `0 < α < 1` whenever `g ∈ C^{J_met + 2}(U)`. -/
  HasSchauderSheet : finiteMultQInput.ctx.M → ℕ → ℝ → Prop
  schauder_upgrade :
    ∀ (J_met : ℕ), J_met = JmetOf JseReq jCoeffReq m n Q →
      ∀ p α, 0 < α → α < 1 →
        finiteMultQInput.HasSmoothMultQSheet p Q → HasSchauderSheet p J_met α

/-- Typed interface for the Sections 4--6 structural pipeline chaining Riemannian Signed-Excess
(Theorem 4.1), Local `g`-Minimal Fits (Proposition 5.1), Prescribed Flat Scales (Proposition 6.1),
Linearized Measures (Proposition 6.2), averaged-to-pointwise Fermi-normal shift comparison
(Proposition 6.3 Eq. (6.13)), `[Ope26b]` Proposition 8.1, and Frostman's Lemma into
`dimH (Sing V) ≤ m - 1`. -/
structure Sections4To6PipelineInput where
  ctx : RiemannianVarifoldContext
  /-- Signed-excess estimate holds on curved Fermi tubes (Theorem 4.1). -/
  SignedExcessHolds : Prop
  /-- Local `g`-minimal fits and failed-fit separation hold (Proposition 5.1). -/
  LocalFitsHold : Prop
  /-- Prescribed flat scales & centered height blow-up exist when `m - 1 < s < dimH Sing V`
  (Proposition 6.1). -/
  FlatScalesExist : ℝ → Prop
  /-- Linearized Radon measures satisfy Eqs. (6.6)--(6.7) via slow dilation `L_i / d'_i → 0`
  (Proposition 6.2). -/
  LinearizedMeasuresHold : ℝ → Prop
  hSignedExcess : SignedExcessHolds
  hLocalFits : SignedExcessHolds → LocalFitsHold
  hFlatScales :
    LocalFitsHold → ∀ s : ℝ, ((ctx.m - 1 : ℕ) : ℝ) < s →
      ENNReal.ofReal s < dimH ctx.SingV → FlatScalesExist s
  hLinearized :
    SignedExcessHolds → ∀ s, FlatScalesExist s → LinearizedMeasuresHold s
  /-- Proposition 6.3 averaged comparison (6.19) + continuous discrepancy profiles `F_l`
  and `[Ope26b]` Proposition 8.1 dimension reduction from pointwise positivity on `σ.support`. -/
  hFermiShiftAndDimReduction :
    ∀ s : ℝ, LinearizedMeasuresHold s →
      ∃ (σ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin ctx.m))) (C : ℝ≥0∞)
        (l_star : ℝ) (F : ℝ → EuclideanSpace ℝ (Fin ctx.m) → ℝ),
        MeasureTheory.IsFiniteMeasure σ ∧
        IsCompact σ.support ∧
        σ ≠ 0 ∧ 0 < C ∧ C ≠ ∞ ∧ 0 < l_star ∧
        (∀ x : EuclideanSpace ℝ (Fin ctx.m), ∀ r : ℝ, 0 < r →
          σ (Metric.ball x r) ≤ C * ENNReal.ofReal r ^ s) ∧
        (∀ l : ℝ, 0 < l → l < l_star → Continuous (F l)) ∧
        (∀ l : ℝ, 0 < l → l < l_star →
          ∀ g : EuclideanSpace ℝ (Fin ctx.m) → ℝ,
            Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
            0 ≤ ∫ x, g x * F l x ∂σ) ∧
        ((∀ l : ℝ, 0 < l → l < l_star → ∀ x ∈ σ.support, 0 ≤ F l x) →
          dimH σ.support ≤ ((ctx.m - 1 : ℕ) : ℝ≥0∞))

end RiemannianVarifoldRegularity
