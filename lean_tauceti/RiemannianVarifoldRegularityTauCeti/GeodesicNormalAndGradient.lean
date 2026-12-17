-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Smooth Geodesic Normal Balls and Conformal Riemannian Gradient Identities

Unconditional `TauCeti` formalization grounding Section 2.1 (geodesic normal coordinate balls
`B_{r_*}^g(p₀)` and exponential local diffeomorphism at `0`) and Section 2.3 Proposition 2.2
Eqs. (2.6)--(2.7) (intrinsic Riemannian gradient orthogonal splitting and conformal factor
gradient `∇^g(e^f) = e^f ∇^g f`) directly on smooth Riemannian manifolds `(M, I)`:
1. `exists_geodesic_normal_ball`: existence of a positive-radius normal ball at every interior point.
2. `riemannianExp_local_diffeo_and_deriv_zero`: `riemannianExp` is a local diffeomorphism at `0`
   with differential `id`.
3. `smooth_mgradient_orthogonal_splitting`: `⟨∇^g f(x), X⟩ = ⟨P_T(∇^g f(x)), X⟩ + ⟨P_T^⊥(∇^g f(x)), X⟩`.
4. `smooth_mgradient_exp_conformal`: `∇^g(e^f)(x) = e^{f(x)} ∇^g f(x)`.
5. `smooth_conformal_first_variation_integrand`: exact pointwise Eq. (2.7) splitting directly
   with `TauCeti.Manifold.mgradient`.
-/

open scoped Manifold ContDiff Bundle
open Bundle TauCeti.Manifold

public section
namespace RiemannianVarifoldRegularityTauCeti

section GeodesicNormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]

/-- Section 2.1: Every point `p₀` in a smooth boundaryless Riemannian manifold `(M, g)` admits a
geodesic normal coordinate ball `Metric.ball 0 r_*` of positive radius `r_* > 0` on which
`riemannianExp I M p₀` defines a normal neighborhood (with compact closed-ball image). -/
theorem exists_geodesic_normal_ball (p₀ : M) :
    ∃ r : ℝ, 0 < r ∧ IsNormalDomain I M p₀ (Metric.ball (0 : TangentSpace I p₀) r) :=
  exists_isNormalDomain_ball (I := I) (M := M) p₀

/-- Section 2.1: At every point `p₀`, the Riemannian exponential map `riemannianExp I M p₀` is a
smooth local diffeomorphism at `0 ∈ T_{p₀} M` whose manifold derivative at `0` equals
`NormedSpace.fromTangentSpace 0`. -/
theorem riemannianExp_local_diffeo_and_deriv_zero (p₀ : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p₀) I ∞ (riemannianExp I M p₀) 0 ∧
    mfderiv 𝓘(ℝ, TangentSpace I p₀) I (riemannianExp I M p₀) 0 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : TangentSpace I p₀)).toContinuousLinearMap :=
  ⟨isLocalDiffeomorphAt_riemannianExp_zero (I := I) (M := M) p₀,
    mfderiv_riemannianExp_zero (I := I) (M := M) p₀⟩

end GeodesicNormal

section SmoothGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- Section 2.3 Proposition 2.2 Eq. (2.7): Orthogonal decomposition of the intrinsic Riemannian
gradient `∇^g f(x) = mgradient I f x` along any approximate tangent `m`-plane
`T ≤ TangentSpace I x`. -/
theorem smooth_mgradient_orthogonal_splitting
    (f : M → ℝ) (x : M) (T : Submodule ℝ (TangentSpace I x)) (X : TangentSpace I x) :
    inner ℝ (mgradient I f x) X =
      inner ℝ ((T.orthogonalProjectionOnto (mgradient I f x) : T) : TangentSpace I x) X +
      inner ℝ ((Tᗮ.orthogonalProjectionOnto (mgradient I f x) : Tᗮ) : TangentSpace I x) X := by
  have hsum := T.starProjection_add_starProjection_orthogonal (mgradient I f x)
  rw [Submodule.starProjection_apply, Submodule.starProjection_apply] at hsum
  conv_lhs => rw [← hsum]
  exact inner_add_left _ _ X

/-- Section 2.3 Proposition 2.2: Exact Riemannian gradient chain rule for the conformal weight
`x ↦ exp(f x)` on any smooth Riemannian manifold `(M, g)`. -/
theorem smooth_mgradient_exp_conformal
    (f : M → ℝ) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mgradient I (fun y => Real.exp (f y)) x = Real.exp (f x) • mgradient I f x :=
  mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (f x)) hf

/-- Section 2.3 Proposition 2.2 Eqs. (2.6)--(2.7): Exact pointwise `f`-stationarity integrand
identity directly for `mgradient I f x` under the conformal test bijection `Y = e^{f(x)} X`. -/
theorem smooth_conformal_first_variation_integrand
    (f : M → ℝ) (x : M) (T : Submodule ℝ (TangentSpace I x))
    (divX : ℝ) (X : TangentSpace I x) :
    (divX + inner ℝ (mgradient I f x) X) * Real.exp (f x) =
      Real.exp (f x) *
        (divX + inner ℝ ((T.orthogonalProjectionOnto (mgradient I f x) : T) : TangentSpace I x) X) +
      inner ℝ ((Tᗮ.orthogonalProjectionOnto (mgradient I f x) : Tᗮ) : TangentSpace I x)
        (Real.exp (f x) • X) := by
  rw [smooth_mgradient_orthogonal_splitting I f x T X, real_inner_smul_right]
  ring

end SmoothGradient

end RiemannianVarifoldRegularityTauCeti
