-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import RiemannianVarifoldRegularity.Proofs.NonCircularHierarchy
import RiemannianVarifoldRegularity.Proofs.MonotonicityODE
import RiemannianVarifoldRegularity.Proofs.HausdorffFrostmanSharpness
import RiemannianVarifoldRegularity.Proofs.ConformalAndSolitons
import RiemannianVarifoldRegularity.Proofs.BlockProjectionAndS2
import RiemannianVarifoldRegularity.Proofs.CurvatureCancellation
import RiemannianVarifoldRegularity.Proofs.FrequencyAndHeight
import RiemannianVarifoldRegularity.Proofs.RadialTestCentersFubini
import RiemannianVarifoldRegularity.Proofs.ConsistencyWitnesses
import RiemannianVarifoldRegularity.Proofs.MainAssemblies

/-!
# Frozen Statements for `RiemannianVarifoldRegularity`

Top-level theorem declarations (`16` targets: `8` unconditional Pure-Mathlib core engines,
`2` constructive consistency witnesses, `6` conditional main-theorem & pipeline assemblies)
for *Generalized Minimal Surfaces Are Smooth Almost Everywhere in Every Curved Space and Dimension*.
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace RiemannianVarifoldRegularity

/-! ### Part 1: 8 Unconditional Pure-Mathlib Core Engines -/

/-- Section 2.1, Section 5.1, Section 6.2 Eqs. (2.2), (6.10)--(6.11), and Section 7.2:
Non-circular finite regularity hierarchy `J_met(m, n, Q) ≥ 16` for arbitrary auxiliary thresholds
`(J_se, j_coeff)`, monotonicity in `Q`, failed-fit dilation exponent positivity
`2 J_met - σ(2 + k) > 0`, slow physical dilation selection `d'_i ↓ 0` simultaneously dominating
finitely many null sequences, and rate-independent curvature-height decoupling
`(L_i / d'_i)² · (d'_i)² |z_i|² = L_i² |z_i|² = o(a_i²)`. -/
theorem noncircular_regularity_hierarchy_and_slow_dilation :
    (∀ (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n Q : ℕ), 1 ≤ m → 1 ≤ n → 1 ≤ Q →
      4 ≤ pKernel ∧
      J0Order m = m + pKernel + 4 ∧
      0 < beta1Param ∧ beta1Param < 1 / 4 ∧
      0 < zetaParam m ∧ zetaParam m < min 1 (1 / (m : ℝ)) ∧
      0 < kappaParam m ∧ 3 * kappaParam m < zetaParam m ∧
      kappaParam m * (2 * (J0Order m : ℝ) + 4) < 2 * beta1Param ∧
      16 ≤ JmetOf Jse jCoeff m n Q ∧
      (∀ q' : ℕ, 1 ≤ q' → q' ≤ Q →
        max (max 6 (Jse m n q')) (m / 2 + 6) < jCenterOf Jse m n q' ∧
        jFitOf Jse m n q' = jCenterOf Jse m n q' + 1 ∧
        m / 2 + 1 < qSobOrder m ∧
        m / 2 + jFitOf Jse m n q' + 3 < sSobOf Jse m n q' ∧
        jFitOf Jse m n q' + 4 < k0Of Jse m n q' ∧
        max (jFitOf Jse m n q')
          (max (k0Of Jse m n q')
            (max (qSobOrder m + 2)
              (max (sSobOf Jse m n q' + 2) (jCoeff m n q')))) + 10 ≤
          JmetOf Jse jCoeff m n Q)) ∧
    (∀ (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n Q₁ Q₂ : ℕ),
      Q₁ ≤ Q₂ → JmetOf Jse jCoeff m n Q₁ ≤ JmetOf Jse jCoeff m n Q₂) ∧
    (∀ (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n Q : ℕ), 1 ≤ m → 1 ≤ n → 1 ≤ Q →
      ∀ σ : ℝ, 0 < σ → σ < 1 →
      ∀ k : ℕ, k ≤ JmetOf Jse jCoeff m n Q →
        0 < 2 * (JmetOf Jse jCoeff m n Q : ℝ) - σ * ((2 + k : ℕ) : ℝ) ∧
        Filter.Tendsto
          (fun m₀ : ℝ => m₀ ^ (2 * (JmetOf Jse jCoeff m n Q : ℝ) - σ * ((2 + k : ℕ) : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ (r : ℕ) (α : Fin r → ℕ → ℝ) (e : Fin r → ℝ),
      (∀ j i, 0 ≤ α j i) →
      (∀ j, Filter.Tendsto (α j) Filter.atTop (𝓝 0)) →
      (∀ j, 0 < e j) →
      ∃ d' : ℕ → ℝ,
        (∀ i, 0 < d' i) ∧
        Filter.Tendsto d' Filter.atTop (𝓝 0) ∧
        (∀ j, Filter.Tendsto (fun i => α j i / (d' i) ^ (e j)) Filter.atTop (𝓝 0))) ∧
    (∀ (L d' a z : ℕ → ℝ) (C : ℝ),
      (∀ i, 0 < d' i) →
      (∀ i, 0 < a i) →
      (∀ i, |z i| ≤ C * a i) →
      Filter.Tendsto L Filter.atTop (𝓝 0) →
      (∀ i, (L i / d' i) ^ 2 * ((d' i) ^ 2 * (z i) ^ 2) = (L i) ^ 2 * (z i) ^ 2) ∧
      Filter.Tendsto (fun i => (L i) ^ 2 * (z i) ^ 2 / (a i) ^ 2) Filter.atTop (𝓝 0)) :=
  noncircular_regularity_hierarchy_and_slow_dilation_proved

/-- Section 2.2, Lemma 2.1 Eqs. (2.3)--(2.5): Weighted Riemannian monotonicity ODE yielding
`e^{C₀ Λ₀ r²} I(r)` nondecreasing and lower density bound `I(r) ≥ e^{-C₀ Λ₀ r²} ω_m ≥ (1/2) ω_m`;
quasi-subharmonic mean-value ODE yielding `e^{(C₀ Λ₀ + κ₀/4) r²} J(r)` nondecreasing and Eq. (2.4);
and radial cutoff primitive `F_r(t) = ∫_t^r s f(s/r) ds` obeying `F_r'(t) = -t f(t/r)` and
`0 ≤ F_r(t) ≤ (1/2) r² f(t/r)`. -/
theorem lem_2_1_monotonicity_ode_and_mvi_core :
    (∀ (r₀ C₀ Λ₀ ω_m : ℝ) (I I' : ℝ → ℝ),
      0 < r₀ → 0 ≤ C₀ → 0 ≤ Λ₀ → 0 < ω_m → C₀ * Λ₀ * r₀ ^ 2 ≤ Real.log 2 →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), HasDerivAt I (I' r) r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), 0 ≤ I r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), -(2 * C₀ * Λ₀ * r ^ 2 * I r) ≤ r * I' r) →
      MonotoneOn (fun r => Real.exp (C₀ * Λ₀ * r ^ 2) * I r) (Set.Ioo (0 : ℝ) (r₀ / 2)) ∧
      ((∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), ∀ ε : ℝ, 0 < ε →
          ∃ r₁ ∈ Set.Ioo (0 : ℝ) r, ω_m - ε ≤ I r₁) →
        ∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2),
          Real.exp (-(C₀ * Λ₀ * r ^ 2)) * ω_m ≤ I r ∧ (1 / 2 : ℝ) * ω_m ≤ I r)) ∧
    (∀ (r₀ C₀ Λ₀ κ₀ ω_m G₀ : ℝ) (J J' : ℝ → ℝ),
      0 < r₀ → 0 ≤ C₀ → 0 ≤ Λ₀ → 0 ≤ κ₀ → 0 < ω_m → 0 ≤ G₀ →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), HasDerivAt J (J' r) r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), 0 ≤ J r) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2),
        -((2 * C₀ * Λ₀ + (1 / 2 : ℝ) * κ₀) * r ^ 2 * J r) ≤ r * J' r) →
      MonotoneOn (fun r => Real.exp ((C₀ * Λ₀ + (1 / 4 : ℝ) * κ₀) * r ^ 2) * J r)
        (Set.Ioo (0 : ℝ) (r₀ / 2)) ∧
      ((∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2), ∀ ε : ℝ, 0 < ε →
          ∃ r₁ ∈ Set.Ioo (0 : ℝ) r, ω_m * G₀ - ε ≤ J r₁) →
        ∀ r ∈ Set.Ioo (0 : ℝ) (r₀ / 2),
          G₀ ≤ Real.exp ((C₀ * Λ₀ + κ₀) * r ^ 2) / ω_m * J r)) ∧
    (∀ (r : ℝ) (f : ℝ → ℝ),
      0 < r → ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f u) →
      AntitoneOn f (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) r,
        HasDerivAt (radialCutoffPrimitive f r) (-(t * f (t / r))) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) r,
        0 ≤ radialCutoffPrimitive f r t ∧
        radialCutoffPrimitive f r t ≤ (1 / 2 : ℝ) * r ^ 2 * f (t / r))) :=
  lem_2_1_monotonicity_ode_and_mvi_core_proved

/-- Section 1, Section 2.3 Proposition 2.2(3), Section 6.3, and Section 7.3(1):
Genuine Mathlib Hausdorff dimension, Frostman's Lemma, local bi-Lipschitz invariance, and
sharpness: `dimH S ≤ m - 1 ⇒ μH[m] S = 0`; countable-cover local bi-Lipschitz invariance of
`dimH` and `μH[m]`-nullity (covering noncompact conformal weights); Frostman's Lemma
(`σ ≠ 0` and `σ(B_r(x)) ≤ C r^s ⇒ s ≤ dimH σ.support`); and sharp attainment
`dimH (Π₁ ∩ Π₂) = m - 1` for two distinct `m`-planes in `ℝ^{m+n}` for every `m, n ≥ 1`. -/
theorem hausdorff_dimension_frostman_bilipschitz_and_sharpness :
    (∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (m : ℕ) (S : Set X),
      1 ≤ m → dimH S ≤ ((m - 1 : ℕ) : ℝ≥0∞) → μH[(m : ℝ)] S = 0) ∧
    (∀ {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (e : LocalBiLipschitzEquiv X Y) (m : ℕ) (S : Set X),
      dimH (e.toFun '' S) = dimH S ∧ (μH[(m : ℝ)] (e.toFun '' S) = 0 ↔ μH[(m : ℝ)] S = 0)) ∧
    (∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
      (σ : MeasureTheory.Measure X) (s : ℝ) (C : ℝ≥0∞),
      0 ≤ s → σ ≠ 0 → 0 < C → C ≠ ∞ →
      (∀ x : X, ∀ r : ℝ, 0 < r → σ (Metric.ball x r) ≤ C * ENNReal.ofReal r ^ s) →
      ENNReal.ofReal s ≤ dimH σ.support) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      coordMPlane1 m n ≠ coordMPlane2 m n ∧
      dimH (coordMPlane1 m n ∩ coordMPlane2 m n) = ((m - 1 : ℕ) : ℝ≥0∞)) :=
  hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved

/-- Section 2.3 Proposition 2.2 Eqs. (2.6)--(2.7) and Section 7.1 Theorem 1.3(1)--(2):
Exact conformal `m`-volume scaling `(e^{2f/m})^{m/2} = e^f`, algebraic `f`-stationarity
first-variation splitting `Y = e^f X`, exact Mathlib Fréchet gradients of the self-shrinker
`-(1/4)‖x‖²`, translating soliton `⟨v, x⟩`, and expanding soliton `+(1/4)‖x‖²` potentials in `ℝ^d`,
backward heat-kernel derivatives and Huisken completion-of-squares identity, annulus exponential
decay as `τ ↓ 0`, and self-similar negative-time slice rescaling. -/
theorem prop_2_2_conformal_f_stationarity_and_solitons :
    (∀ (m : ℕ) (f : ℝ), 1 ≤ m →
      (Real.exp (2 * f / (m : ℝ))) ^ ((m : ℝ) / 2) = Real.exp f) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f divX : ℝ) (gradTop gradPerp X : E),
      (divX + inner ℝ (gradTop + gradPerp) X) * Real.exp f =
        Real.exp f * (divX + inner ℝ gradTop X) + inner ℝ gradPerp (Real.exp f • X)) ∧
    (∀ {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (shrinkerPotential (d := d))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (-(1 / 2 : ℝ) • x)) x ∧
      HasFDerivAt (translatorPotential v)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v) x ∧
      HasFDerivAt (expanderPotential (d := d))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((1 / 2 : ℝ) • x)) x) ∧
    (∀ {d : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ), 0 < τ →
      HasDerivAt (fun s => backwardHeatKernel m x s)
        (backwardHeatKernel m x τ * (-(m : ℝ) / (2 * τ) + ‖x‖ ^ 2 / (4 * τ ^ 2))) τ ∧
      HasFDerivAt (fun y => backwardHeatKernel m y τ)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
          ((-(1 / (2 * τ)) * backwardHeatKernel m x τ) • x)) x) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (H xPerp : E) (τ : ℝ), τ ≠ 0 →
      -‖H‖ ^ 2 - (1 / τ) * inner ℝ H xPerp - ‖xPerp‖ ^ 2 / (4 * τ ^ 2) =
        -‖H + (1 / (2 * τ)) • xPerp‖ ^ 2) ∧
    (∀ (m : ℕ) (r₁ : ℝ), 0 < r₁ →
      Filter.Tendsto
        (fun τ : ℝ => τ ^ (-(m : ℝ) / 2) * Real.exp (-(r₁ ^ 2) / (64 * τ)))
        (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (τ₀ : ℝ) (H xPerp : E), 0 < τ₀ →
      H + (1 / (2 * τ₀)) • xPerp = 0 →
      (Real.sqrt τ₀ • H) + (1 / 2 : ℝ) • ((1 / Real.sqrt τ₀) • xPerp) = 0) :=
  prop_2_2_conformal_f_stationarity_and_solitons_proved

/-- Section 3.1--3.2 and Proposition 3.2(1):
Orthogonal block-projection algebra on `E = H ⊕ V` (`B = I_H - P_hh`, `e = tr B = tr P_vv`,
`P_hv P_vh = B - B²`, `‖P_vh a‖² ≤ ⟨Ba, a⟩`, `‖P_vh a‖ ≤ √e ‖a‖`), uniformly small Fermi-tube
polar-projection Gram lower bound `≥ 15/16` and deficient-rank tilt lower bound `e ≥ 15/16`,
and exact `S² × ℝ` fiber non-orthogonality witness `⟨J(t), D(t)⟩ = (sin t cos t / t - 1) / 2`
obeying `|⟨J(t), D(t)⟩ + t²/3| ≤ t⁴/15` and `< 0` on `(0, π/2]`. -/
theorem sec_3_block_projection_polar_frame_and_s2_witness :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (H T : Submodule ℝ E),
      Module.finrank ℝ H = Module.finrank ℝ T →
      let P_H : E →ₗ[ℝ] H := H.orthogonalProjectionOnto.toLinearMap
      let P_V : E →ₗ[ℝ] Hᗮ := Hᗮ.orthogonalProjectionOnto.toLinearMap
      let P_T : E →ₗ[ℝ] E := T.subtype.comp T.orthogonalProjectionOnto.toLinearMap
      let P_hh : H →ₗ[ℝ] H := P_H.comp (P_T.comp H.subtype)
      let P_vh : H →ₗ[ℝ] Hᗮ := P_V.comp (P_T.comp H.subtype)
      let P_hv : Hᗮ →ₗ[ℝ] H := P_H.comp (P_T.comp Hᗮ.subtype)
      let P_vv : Hᗮ →ₗ[ℝ] Hᗮ := P_V.comp (P_T.comp Hᗮ.subtype)
      let B : H →ₗ[ℝ] H := LinearMap.id - P_hh
      let e : ℝ := LinearMap.trace ℝ H B
      (∀ a b : H, inner ℝ (B a) b = inner ℝ a (B b)) ∧
      (∀ a : H, 0 ≤ inner ℝ (B a) a ∧ inner ℝ (B a) a ≤ ‖a‖ ^ 2) ∧
      LinearMap.trace ℝ Hᗮ P_vv = e ∧
      0 ≤ e ∧ e ≤ (Module.finrank ℝ H : ℝ) ∧
      P_hv.comp P_vh = B - B.comp B ∧
      (∀ a : H, ‖P_vh a‖ ^ 2 = inner ℝ (B a) a - ‖B a‖ ^ 2 ∧
        ‖P_vh a‖ ^ 2 ≤ inner ℝ (B a) a ∧
        ‖P_vh a‖ ≤ Real.sqrt e * ‖a‖) ∧
      (∀ u₀ : E, u₀ ∈ T → ‖u₀‖ = 1 → ‖H.orthogonalProjectionOnto u₀‖ ≤ 1 / 4 →
        (15 / 16 : ℝ) ≤ LinearMap.trace ℝ Hᗮ P_vv)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (H : Submodule ℝ E) [H.HasOrthogonalProjection] (v : E),
      ‖H.orthogonalProjectionOnto v‖ ≤ (1 / 4 : ℝ) * ‖v‖ →
      (15 / 16 : ℝ) * ‖v‖ ^ 2 ≤ ‖Hᗮ.orthogonalProjectionOnto v‖ ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (H : Submodule ℝ E) [H.HasOrthogonalProjection] {n : ℕ} (Etilde : Fin n → E),
      Orthonormal ℝ Etilde →
      (∀ v ∈ Submodule.span ℝ (Set.range Etilde),
        ‖H.orthogonalProjectionOnto v‖ ≤ (1 / 4 : ℝ) * ‖v‖) →
      ∀ c : Fin n → ℝ,
        (15 / 16 : ℝ) * (∑ j : Fin n, (c j) ^ 2) ≤
          ‖Hᗮ.orthogonalProjectionOnto (∑ j : Fin n, c j • Etilde j)‖ ^ 2) ∧
    (∀ t : ℝ, t ≠ 0 →
      inner ℝ (s2CrossR_J t) (s2CrossR_D t) = (Real.sin t * Real.cos t / t - 1) / 2 ∧
      |inner ℝ (s2CrossR_J t) (s2CrossR_D t) + t ^ 2 / 3| ≤ t ^ 4 / 15) ∧
    (∀ t : ℝ, 0 < t → t ≤ Real.pi / 2 →
      inner ℝ (s2CrossR_J t) (s2CrossR_D t) < 0) :=
  sec_3_block_projection_polar_frame_and_s2_witness_proved

/-- Section 3.3 Proposition 3.1 and Section 3.4 Proposition 3.2(1):
Algebraic Riemann curvature cancellations (3-parameter vertical First-Bianchi identity,
skew-symmetry killing symmetric vertical-vertical contraction `tr(S ∘ R(X, z₀)) = 0`,
exact Cartan--Codazzi--Jacobi horizontal trace cancellation), Young scaling absorption
`|z|² √e ≤ (1/2) γ (|z|² + e) ≤ γ (e + λ)`, and projection Jacobian eigenvalue bounds
`1 - ∏ √(1 - b_i) ≤ e` and `2(1 - ∏ √(1 - b_i)) - e ≤ 2 e²` for `e ≤ 1/2`. -/
theorem prop_3_1_riemann_bianchi_codazzi_cancellation :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : AlgCurvTensor E),
      (∀ X v₀ z₀ : E,
        -(R.R X v₀ z₀ + R.R X z₀ v₀) + R.R z₀ v₀ X = (-2 : ℝ) • R.R X z₀ v₀) ∧
      (∀ (X z₀ : E) (S : E →ₗ[ℝ] E),
        (∀ v w : E, inner ℝ (S v) w = inner ℝ v (S w)) →
        LinearMap.trace ℝ E (S.comp (R.R X z₀)) = 0) ∧
      (∀ {ι : Type*} (s : Finset ι) (e_basis : ι → E) (X z₀ : E),
        -(∑ α ∈ s, inner ℝ (R.R (e_basis α) X (e_basis α)) z₀) +
        (∑ α ∈ s, inner ℝ (R.R z₀ (e_basis α) X) (e_basis α)) = 0)) ∧
    (∀ z e lam gamma : ℝ,
      0 ≤ z → 0 ≤ e → z ≤ gamma → z ^ 2 ≤ lam →
      z ^ 2 * Real.sqrt e ≤ (1 / 2 : ℝ) * gamma * (z ^ 2 + e) ∧
      z ^ 2 * Real.sqrt e ≤ gamma * (e + lam)) ∧
    (∀ (m : ℕ) (b : Fin m → ℝ),
      (∀ i, 0 ≤ b i ∧ b i ≤ 1) →
      1 - ∏ i : Fin m, Real.sqrt (1 - b i) ≤ ∑ i : Fin m, b i ∧
      ((∑ i : Fin m, b i) ≤ 1 / 2 →
        2 * (1 - ∏ i : Fin m, Real.sqrt (1 - b i)) - (∑ i : Fin m, b i) ≤
          2 * (∑ i : Fin m, b i) ^ 2)) :=
  prop_3_1_riemann_bianchi_codazzi_cancellation_proved

/-- Section 5.2 Proposition 5.2 Eqs. (5.9)--(5.12) and final positive-height contradiction:
Exact full-gradient frequency formulation (`‖P_T w - h_r w‖² = b · h_r`, sharp constant-`1`
bound `⟨Z, P_T w⟩² ≤ ‖Z‖² · b · h_r`, integrated Cauchy--Schwarz inequality, horizontal
product-rule Eq. (5.10), height-derivative identity `⟨Y, P_T w⟩ = ρ h_r`), together with the
real-integral `L^q` (`q > 2`) cutoff contradiction on shrinking exceptional sets `A_i`. -/
theorem prop_5_2_frequency_inequality_and_height_contradiction :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (T : Submodule ℝ E) [T.HasOrthogonalProjection] (w Z : E),
      w ≠ 0 → inner ℝ Z w = 0 →
      let b : ℝ := ‖(Tᗮ.orthogonalProjectionOnto w : E)‖ ^ 2
      let h_r : ℝ := ‖(T.orthogonalProjectionOnto w : E)‖ ^ 2 / ‖w‖ ^ 2
      0 ≤ h_r ∧ h_r ≤ 1 ∧ 1 - h_r = b / ‖w‖ ^ 2 ∧
      ‖(T.orthogonalProjectionOnto w : E) - h_r • w‖ ^ 2 = b * h_r ∧
      (inner ℝ Z (T.orthogonalProjectionOnto w : E)) ^ 2 ≤ ‖Z‖ ^ 2 * b * h_r) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (ρ ψ zNorm b hr flux : Ω → ℝ),
      (∀ x, 0 ≤ ρ x) → (∀ x, 0 ≤ ψ x) → (∀ x, 0 ≤ zNorm x) →
      (∀ x, 0 ≤ b x) → (∀ x, 0 ≤ hr x) →
      (∀ x, (flux x) ^ 2 ≤ (zNorm x) ^ 2 * b x * hr x) →
      MeasureTheory.Integrable (fun x => (ρ x) ^ 2 * ψ x * b x) μ →
      MeasureTheory.Integrable (fun x => ψ x * (zNorm x) ^ 2 * hr x) μ →
      MeasureTheory.Integrable (fun x => ρ x * ψ x * flux x) μ →
      (∫ x, ρ x * ψ x * flux x ∂μ) ^ 2 ≤
        (∫ x, (ρ x) ^ 2 * ψ x * b x ∂μ) * (∫ x, ψ x * (zNorm x) ^ 2 * hr x ∂μ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (T : Submodule ℝ E) [T.HasOrthogonalProjection] (w Jzu : E) (ρ : ℝ),
      (inner ℝ w Jzu = 1 →
        inner ℝ (T.orthogonalProjectionOnto w : E) Jzu =
          1 - inner ℝ (Tᗮ.orthogonalProjectionOnto w : E) Jzu) ∧
      (w ≠ 0 →
        inner ℝ ((ρ / ‖w‖ ^ 2) • w) (T.orthogonalProjectionOnto w : E) =
          ρ * (‖(T.orthogonalProjectionOnto w : E)‖ ^ 2 / ‖w‖ ^ 2))) ∧
    (∀ {X : Type*} [MeasurableSpace X]
      (μ : ℕ → MeasureTheory.Measure X) (A : ℕ → Set X) (f : ℕ → X → ℝ) (q c C : ℝ),
      (∀ i, MeasureTheory.IsFiniteMeasure (μ i)) → 2 < q → 0 < c →
      (∀ i, MeasurableSet (A i)) →
      (∀ i, ∀ᵐ x ∂μ i, x ∉ A i → f i x = 0) →
      (∀ i, MeasureTheory.Integrable (fun x => |f i x| ^ q) (μ i)) →
      Filter.Tendsto (fun i => (μ i).real (A i)) Filter.atTop (𝓝 0) →
      (∀ i, (∫ x, |f i x| ^ q ∂μ i) ≤ C) →
      (∀ i, c ≤ ∫ x, (f i x) ^ 2 ∂μ i) →
      False) :=
  prop_5_2_frequency_inequality_and_height_contradiction_proved

/-- Section 6.3 Proposition 6.3 Eqs. (6.13), (6.17)--(6.23):
Exact zero-curvature-error adapted radial identity `⟨Y, G⟩ = ‖U‖² + ‖Z‖² = d²` for
`G = dπ^* U + Z` and `Y = J_z U + Z`, radial normal projection lower bound
`‖Z‖ ≤ ‖P_T^c G‖ + ‖G‖ · ‖P_T(Z/‖Z‖)‖`, Fubini--Fatou radial integrability
`∫_0^l t^{s - m} dt = l^{s - m + 1} / (s - m + 1) < ∞` for `s > m - 1`, averaged-to-pointwise
positivity on compact measure supports `σ.support` (Eq. (6.13)), and quadratic Fermi-normal
shift height expansion with nonpositive-square discard. -/
theorem prop_6_3_adapted_radial_test_centers_and_fubini :
    (∀ {E_S E : Type*} [NormedAddCommGroup E_S] [InnerProductSpace ℝ E_S]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (dπ : E →ₗ[ℝ] E_S) (J_z dπ_star : E_S →ₗ[ℝ] E)
      (T : Submodule ℝ E) [T.HasOrthogonalProjection]
      (U : E_S) (Z : E),
      (∀ u v, inner ℝ (dπ_star u) v = inner ℝ u (dπ v)) →
      (∀ u, dπ (J_z u) = u) →
      dπ Z = 0 →
      (∀ u, inner ℝ (J_z u) Z = 0) →
      let G : E := dπ_star U + Z
      let Y : E := J_z U + Z
      inner ℝ Y G = ‖U‖ ^ 2 + ‖Z‖ ^ 2 ∧
      (Z ≠ 0 →
        ‖Z‖ = inner ℝ G ((1 / ‖Z‖) • Z) ∧
        ‖Z‖ ≤ ‖(Tᗮ.orthogonalProjectionOnto G : E)‖ +
          ‖G‖ * ‖(T.orthogonalProjectionOnto ((1 / ‖Z‖) • Z) : E)‖)) ∧
    (∀ (m : ℕ) (s l : ℝ),
      1 ≤ m → ((m - 1 : ℕ) : ℝ) < s → 0 < l →
      IntervalIntegrable (fun t : ℝ => t ^ (s - (m : ℝ))) MeasureTheory.volume 0 l ∧
      ∫ t in (0 : ℝ)..l, t ^ (s - (m : ℝ)) =
        l ^ (s - (m : ℝ) + 1) / (s - (m : ℝ) + 1)) ∧
    (∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (σ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure σ]
      (hcompact : IsCompact σ.support) (F : X → ℝ),
      Continuous F →
      (∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
        0 ≤ ∫ x, g x * F x ∂σ) →
      ∀ x ∈ σ.support, 0 ≤ F x) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (z_i w_tilde : E) (qPsi : ℝ), 0 ≤ qPsi →
      qPsi * ‖z_i - w_tilde‖ ^ 2 =
        qPsi * (‖z_i‖ ^ 2 + ‖w_tilde‖ ^ 2 - 2 * inner ℝ z_i w_tilde) ∧
      -(qPsi * ‖z_i - w_tilde‖ ^ 2) ≤
        -(qPsi * ‖z_i‖ ^ 2) + 2 * qPsi * inner ℝ z_i w_tilde) :=
  prop_6_3_adapted_radial_test_centers_and_fubini_proved

/-! ### Part 2: 2 Constructive Non-Vacuity / Consistency Witnesses -/

/-- Structural consistency witness: every typed interface structure in `Defs/Core.lean` is
constructively inhabited on a regular model (non-vacuous). -/
theorem nv_individual_varifold_interfaces :
    Nonempty RiemannianVarifoldContext ∧
    Nonempty RiemannianDimReductionInput ∧
    Nonempty MultQLocalRegularityInput ∧
    Nonempty ConformalFStationaryInput ∧
    Nonempty BrakkeTangentFlowInput ∧
    Nonempty MinMaxAndFiniteMetricInput ∧
    Nonempty Sections4To6PipelineInput :=
  nv_individual_varifold_interfaces_proved

/-- Joint structural consistency witness: a single regular Euclidean flat-sheet model
simultaneously satisfies all theorem interfaces with a nonempty regular sheet and explicit
`J_met ≥ 16`. -/
theorem nv_joint_varifold_interface :
    ∃ (dr : RiemannianDimReductionInput)
      (mq : MultQLocalRegularityInput)
      (cf : ConformalFStationaryInput)
      (mm : MinMaxAndFiniteMetricInput)
      (pl : Sections4To6PipelineInput),
      mq.ctx = dr.ctx ∧
      cf.baseCtx = dr.ctx ∧
      mm.minmaxInput.ctx = dr.ctx ∧
      pl.ctx = dr.ctx ∧
      dr.ctx.RegV.Nonempty ∧
      16 ≤ JmetOf mm.JseReq mm.jCoeffReq mm.m mm.n mm.Q :=
  nv_joint_varifold_interface_proved

/-! ### Part 3: 6 Conditional Main-Theorem & Section-Pipeline Assemblies -/

/-- Theorem 1.1 (Riemannian Codimension-One Singular-Set Bound and Almost-Everywhere Regularity):
Given the curved blow-up and `[Ope26b]` Proposition 8.1 center-measure interface
(`RiemannianDimReductionInput`), Frostman's Lemma yields `dimH (Sing V) ≤ m - 1` and
`μH[m] (Sing V) = 0`, and the dimension bound `m - 1` is sharp in every dimension `m ≥ 1`
and codimension `n ≥ 1`. -/
theorem thm_1_1_riemannian_singular_dim_and_ae_regularity
    (inp : RiemannianDimReductionInput) :
    dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 ∧
    (coordMPlane1 inp.ctx.m inp.ctx.n ≠ coordMPlane2 inp.ctx.m inp.ctx.n ∧
      dimH (coordMPlane1 inp.ctx.m inp.ctx.n ∩ coordMPlane2 inp.ctx.m inp.ctx.n) =
        ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞)) :=
  thm_1_1_riemannian_singular_dim_and_ae_regularity_proved inp

/-- Theorem 1.2 (Riemannian Multiplicity-`Q` Local Regularity Criterion) and Proposition 5.2:
Given the Section 5 local `g`-minimal fit, center-manifold, and inward frequency bootstrap
dichotomy (`MultQLocalRegularityInput`), Lean eliminates the positive-height `L^q` (`q > 2`)
alternative to prove that every typical multiplicity-`Q` point admits a smooth embedded
`g`-minimal multiplicity-`Q` sheet (hence lies in `Reg V`), and `μH[m] (Sing V) = 0`. -/
theorem thm_1_2_riemannian_mult_q_local_regularity
    (inp : MultQLocalRegularityInput) :
    (∀ p Q, p ∈ inp.ctx.SptV → 1 ≤ Q → inp.IsTypicalMultQPoint p Q →
      inp.HasSmoothMultQSheet p Q ∧ p ∈ inp.ctx.RegV ∧ p ∉ inp.ctx.SingV) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 :=
  thm_1_2_riemannian_mult_q_local_regularity_proved inp

/-- Theorem 1.3 (General `f`-Stationary Integral Varifolds and Part (1) Higher-Codimension MCF
Self-Shrinkers, Translating Solitons, and Expanding Solitons):
Via local bi-Lipschitz conformal equivalence `g̃ = e^{2f/m} g` (Proposition 2.2) and Theorem 1.1,
every `f`-stationary integral `m`-varifold satisfies `dimH (Sing V) ≤ m - 1` and
`μH[m] (Sing V) = 0`; moreover, the self-shrinker, translating soliton, and expanding soliton
potentials in `ℝ^{m+n}` have exact Fréchet gradients `-(1/2)x`, `v`, and `+(1/2)x` respectively. -/
theorem thm_1_3_f_stationary_and_mcf_solitons
    (inp : ConformalFStationaryInput) :
    dimH inp.baseCtx.SingV ≤ ((inp.baseCtx.m - 1 : ℕ) : ℝ≥0∞) ∧
    μH[(inp.baseCtx.m : ℝ)] inp.baseCtx.SingV = 0 ∧
    (∀ (v x : EuclideanSpace ℝ (Fin (inp.baseCtx.m + inp.baseCtx.n))),
      HasFDerivAt (shrinkerPotential (d := inp.baseCtx.m + inp.baseCtx.n))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (inp.baseCtx.m + inp.baseCtx.n))))
          (-(1 / 2 : ℝ) • x)) x ∧
      HasFDerivAt (translatorPotential v)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (inp.baseCtx.m + inp.baseCtx.n))))
          v) x ∧
      HasFDerivAt (expanderPotential (d := inp.baseCtx.m + inp.baseCtx.n))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (inp.baseCtx.m + inp.baseCtx.n))))
          ((1 / 2 : ℝ) • x)) x) :=
  thm_1_3_f_stationary_and_mcf_solitons_proved inp

/-- Theorem 1.3 Part (2) (Negative-Time Slices of Higher-Codimension Integral Brakke Tangent Flows):
Under either Ilmanen's global initial area-ratio bound or a uniform local backward area-ratio
bound (`BrakkeTangentFlowInput`), every negative-time slice `ν_t` (`t < 0`) of any tangent flow
satisfies `dimH (Sing ν_t) ≤ m - 1` and `μH[m] (Sing ν_t) = 0`. -/
theorem thm_1_3_part2_brakke_tangent_flows
    (inp : BrakkeTangentFlowInput) :
    ∀ t : ℝ, t < 0 →
      dimH (inp.SingSlice t) ≤ ((inp.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.m : ℝ)] (inp.SingSlice t) = 0 :=
  thm_1_3_part2_brakke_tangent_flows_proved inp

/-- Theorem 1.4 (Higher-Codimension Almgren--Pitts Min-Max Varifolds and Non-Circular Finite
Metric Regularity):
Part (1) proves `dimH (Sing S) ≤ m - 1` and `μH[m] (Sing S) = 0` for any stationary integral
min-max varifold `S` in closed `(M, g)`; Part (2) constructs an explicit non-circular integer
`J_met = JmetOf JseReq jCoeffReq m n Q ≥ 16` such that `dimH (Sing_{≤ Q} V) ≤ m - 1`,
`μH[m] (Sing_{≤ Q} V) = 0`, and every density-`Q` typical point admits a `C^{J_met + 2, α}`
minimal sheet for every `0 < α < 1`. -/
theorem thm_1_4_minmax_and_noncircular_finite_metric_regularity
    (inp : MinMaxAndFiniteMetricInput) :
    (dimH inp.minmaxInput.ctx.SingV ≤ ((inp.minmaxInput.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.minmaxInput.ctx.m : ℝ)] inp.minmaxInput.ctx.SingV = 0) ∧
    (∃ J_met : ℕ, 16 ≤ J_met ∧ J_met = JmetOf inp.JseReq inp.jCoeffReq inp.m inp.n inp.Q ∧
      dimH inp.finiteRegInput.ctx.SingV ≤ ((inp.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.m : ℝ)] inp.finiteRegInput.ctx.SingV = 0 ∧
      (∀ p, p ∈ inp.finiteMultQInput.ctx.SptV →
        inp.finiteMultQInput.IsTypicalMultQPoint p inp.Q →
        p ∈ inp.finiteMultQInput.ctx.RegV ∧
        ∀ α : ℝ, 0 < α → α < 1 → inp.HasSchauderSheet p J_met α)) :=
  thm_1_4_minmax_and_noncircular_finite_metric_regularity_proved inp

/-- Sections 4--6 Structural Pipeline (Theorem 4.1 → Proposition 5.1 → Propositions 6.1--6.3 →
Theorem 1.1): Chaining Riemannian Signed-Excess, local `g`-minimal fits, prescribed flat scales,
slow-dilation linearized measures, averaged-to-pointwise Fermi-normal shift comparison Eq. (6.13),
`[Ope26b]` Proposition 8.1, and Frostman's Lemma yields `dimH (Sing V) ≤ m - 1` and
`μH[m] (Sing V) = 0`. -/
theorem sec_4_to_6_signed_excess_and_blowup_pipeline
    (inp : Sections4To6PipelineInput) :
    dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 :=
  sec_4_to_6_signed_excess_and_blowup_pipeline_proved inp

end RiemannianVarifoldRegularity
