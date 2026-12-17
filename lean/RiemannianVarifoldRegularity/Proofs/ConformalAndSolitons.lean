-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof Leaf: Conformal `f`-Stationarity, MCF Soliton Gradients, and Localized Huisken Algebra

Proves `prop_2_2_conformal_f_stationarity_and_solitons_proved`
(Section 2.3 Proposition 2.2 Eqs. (2.6)--(2.7) and Section 7.1 Theorem 1.3(1)--(2)).
-/

public section

open scoped Topology
open Filter

namespace RiemannianVarifoldRegularity

private lemma hasFDerivAt_norm_sq_euclid {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hEq : (fun h : EuclideanSpace ℝ (Fin d) =>
      ‖x + h‖ ^ 2 - ‖x‖ ^ 2 -
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x)) h) =
      fun h => ‖h‖ ^ 2 := by
    ext h
    rw [norm_add_sq_real, InnerProductSpace.toDual_apply_apply, inner_smul_left]
    simp only [conj_trivial]
    ring
  rw [hEq]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

theorem prop_2_2_conformal_f_stationarity_and_solitons_proved :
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
      (Real.sqrt τ₀ • H) + (1 / 2 : ℝ) • ((1 / Real.sqrt τ₀) • xPerp) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m f hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [← Real.exp_mul]
    congr 1
    field_simp
  · intro E _ _ f divX gradTop gradPerp X
    rw [inner_add_left, real_inner_smul_right]
    ring
  · intro d v x
    have hsq := hasFDerivAt_norm_sq_euclid x
    refine ⟨?_, ?_, ?_⟩
    · have h := hsq.const_mul (-(1 / 4 : ℝ))
      refine h.congr_fderiv ?_
      ext y
      simp only [smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
      ring
    · have heq : translatorPotential v =
          ⇑((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v) := by
        ext y
        simp [translatorPotential, InnerProductSpace.toDual_apply_apply]
      rw [heq]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) v).hasFDerivAt
    · have h := hsq.const_mul (1 / 4 : ℝ)
      refine h.congr_fderiv ?_
      ext y
      simp only [smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
      ring
  · intro d m x τ hτ
    have h4pi : 0 < 4 * Real.pi := by positivity
    have h4piτ : 0 < 4 * Real.pi * τ := by positivity
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) τ := by
        simpa using (hasDerivAt_id τ).const_mul (4 * Real.pi)
      have h2 : HasDerivAt (fun s : ℝ => (4 * Real.pi * s) ^ (-(m : ℝ) / 2))
          ((-(m : ℝ) / 2) * (4 * Real.pi * τ) ^ (-(m : ℝ) / 2 - 1) * (4 * Real.pi)) τ := by
        convert h1.rpow_const (p := -(m : ℝ) / 2) (Or.inl h4piτ.ne') using 1
        ring
      have h3 : HasDerivAt (fun s : ℝ => -‖x‖ ^ 2 / (4 * s))
          (-‖x‖ ^ 2 * (-(4 : ℝ) / (4 * τ) ^ 2)) τ := by
        have hden : HasDerivAt (fun s : ℝ => 4 * s) 4 τ := by
          simpa using (hasDerivAt_id τ).const_mul (4 : ℝ)
        have hinv : HasDerivAt (fun s : ℝ => (4 * s)⁻¹) (-(4 : ℝ) / (4 * τ) ^ 2) τ :=
          hden.inv (by positivity)
        have hmul := hinv.const_mul (-‖x‖ ^ 2)
        simpa [div_eq_mul_inv] using hmul
      have h4 : HasDerivAt (fun s : ℝ => Real.exp (-‖x‖ ^ 2 / (4 * s)))
          (Real.exp (-‖x‖ ^ 2 / (4 * τ)) * (-‖x‖ ^ 2 * (-(4 : ℝ) / (4 * τ) ^ 2))) τ :=
        h3.exp
      have hprod := h2.mul h4
      refine hprod.congr_deriv ?_
      unfold backwardHeatKernel
      have hrpow : (4 * Real.pi * τ) ^ (-(m : ℝ) / 2 - 1) =
          (4 * Real.pi * τ) ^ (-(m : ℝ) / 2) / (4 * Real.pi * τ) := by
        rw [Real.rpow_sub h4piτ, Real.rpow_one]
      rw [hrpow]
      have hτne : τ ≠ 0 := hτ.ne'
      have hpine : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    · have hsq := hasFDerivAt_norm_sq_euclid x
      have hexp_arg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2 / (4 * τ))
          ((-(1 / (4 * τ))) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x))) x := by
        have h := hsq.const_mul (-(1 / (4 * τ)))
        have hfun : (fun y : EuclideanSpace ℝ (Fin d) => -‖y‖ ^ 2 / (4 * τ)) =
            (fun y => -(1 / (4 * τ)) * ‖y‖ ^ 2) := by
          ext y; ring
        rw [hfun]
        exact h
      have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2 / (4 * τ)))
          (Real.exp (-‖x‖ ^ 2 / (4 * τ)) •
            ((-(1 / (4 * τ))) •
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ((2 : ℝ) • x)))) x :=
        (Real.hasDerivAt_exp _).comp_hasFDerivAt x hexp_arg
      have hfull := hexp.const_mul ((4 * Real.pi * τ) ^ (-(m : ℝ) / 2))
      refine hfull.congr_fderiv ?_
      ext y
      unfold backwardHeatKernel
      simp only [smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
      ring
  · intro E _ _ H xPerp τ hτ
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  · intro m r₁ hr₁
    let c : ℝ := r₁ ^ 2 / 64
    have hc : 0 < c := by positivity
    have hinv : Tendsto (fun τ : ℝ => c / τ) (𝓝[>] (0 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        (Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero)
    have hexp_lim : Tendsto (fun u : ℝ => u ^ ((m : ℝ) / 2) * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / 2) 1 zero_lt_one
    have hcomp := hexp_lim.comp hinv
    have hscaled := hcomp.const_mul (c ^ (-(m : ℝ) / 2))
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    change c ^ (-(m : ℝ) / 2) * ((c / τ) ^ ((m : ℝ) / 2) * Real.exp (-(c / τ))) =
      τ ^ (-(m : ℝ) / 2) * Real.exp (-(r₁ ^ 2) / (64 * τ))
    have h1 : (c / τ) ^ ((m : ℝ) / 2) = c ^ ((m : ℝ) / 2) / τ ^ ((m : ℝ) / 2) :=
      Real.div_rpow hc.le hτ.le _
    have h2 : c ^ (-(m : ℝ) / 2) * c ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hc]
      have hzero : -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero]
    have h3 : -(c / τ) = -(r₁ ^ 2) / (64 * τ) := by
      dsimp [c]
      field_simp
    have hτneg : τ ^ (-(m : ℝ) / 2) = (τ ^ ((m : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg hτ.le]
    rw [h1, h3, hτneg]
    have hτpow : (τ ^ ((m : ℝ) / 2))⁻¹ = 1 / τ ^ ((m : ℝ) / 2) := (one_div _).symm
    rw [hτpow]
    calc c ^ (-(m : ℝ) / 2) * (c ^ ((m : ℝ) / 2) / τ ^ ((m : ℝ) / 2) * Real.exp (-(r₁ ^ 2) / (64 * τ)))
        = (c ^ (-(m : ℝ) / 2) * c ^ ((m : ℝ) / 2)) * (1 / τ ^ ((m : ℝ) / 2) * Real.exp (-(r₁ ^ 2) / (64 * τ))) := by
          ring
      _ = 1 / τ ^ ((m : ℝ) / 2) * Real.exp (-(r₁ ^ 2) / (64 * τ)) := by rw [h2, one_mul]
  · intro E _ _ τ₀ H xPerp hτ₀ hEq
    have hsq : Real.sqrt τ₀ ≠ 0 := (Real.sqrt_pos.mpr hτ₀).ne'
    have hscaled : Real.sqrt τ₀ • (H + (1 / (2 * τ₀)) • xPerp) = 0 := by
      rw [hEq, smul_zero]
    rw [smul_add, smul_smul] at hscaled
    convert hscaled using 2
    rw [smul_smul]
    congr 1
    have hsq_eq : Real.sqrt τ₀ * Real.sqrt τ₀ = τ₀ := Real.mul_self_sqrt hτ₀.le
    field_simp [hsq, hτ₀.ne']
    linarith [hsq_eq]

end RiemannianVarifoldRegularity
