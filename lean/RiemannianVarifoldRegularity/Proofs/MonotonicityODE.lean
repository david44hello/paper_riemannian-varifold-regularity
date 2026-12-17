-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof Leaf: Riemannian Monotonicity ODE, Mean-Value Inequality, and Cutoff Primitive

Proves `lem_2_1_monotonicity_ode_and_mvi_core_proved` (Section 2.2, Lemma 2.1 Eqs. (2.3)--(2.5)).
-/

public section

open scoped Topology
open MeasureTheory Set

namespace RiemannianVarifoldRegularity

private lemma exp_quad_mul_monotoneOn {r₀ α : ℝ}
    {F F' : ℝ → ℝ}
    (hderiv : ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), HasDerivAt F (F' r) r)
    (hineq : ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), -(2 * α * r ^ 2 * F r) ≤ r * F' r) :
    MonotoneOn (fun r => Real.exp (α * r ^ 2) * F r) (Ioo (0 : ℝ) (r₀ / 2)) := by
  have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2),
      HasDerivAt (fun t => Real.exp (α * t ^ 2) * F t)
        (Real.exp (α * r ^ 2) * (2 * α * r * F r + F' r)) r := by
    intro r hr
    have h1 : HasDerivAt (fun t : ℝ => α * t ^ 2) (α * (2 * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_pow 2 r).const_mul α)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (α * t ^ 2))
        (Real.exp (α * r ^ 2) * (α * (2 * r))) r := h1.exp
    have h3 := h2.mul (hderiv r hr)
    convert h3 using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo (0 : ℝ) (r₀ / 2))
  · intro r hr
    exact (hg_deriv r hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hg_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) (r₀ / 2) := interior_subset hr
    rw [(hg_deriv r hr').deriv]
    refine mul_nonneg (Real.exp_pos _).le ?_
    have hrpos : 0 < r := hr'.1
    have hmul : 0 ≤ r * (2 * α * r * F r + F' r) := by
      have h := hineq r hr'
      linarith
    exact nonneg_of_mul_nonneg_right hmul hrpos

private lemma lower_bound_of_exp_quad_monotone {r₀ α L : ℝ} (hα : 0 ≤ α)
    {F : ℝ → ℝ}
    (hmono : MonotoneOn (fun r => Real.exp (α * r ^ 2) * F r) (Ioo (0 : ℝ) (r₀ / 2)))
    (hnn : ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), 0 ≤ F r)
    (hlim : ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), ∀ ε : ℝ, 0 < ε →
      ∃ r₁ ∈ Ioo (0 : ℝ) r, L - ε ≤ F r₁) :
    ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), L ≤ Real.exp (α * r ^ 2) * F r := by
  intro r hr
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r₁, hr₁, hFr₁⟩ := hlim r hr ε hε
  have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) (r₀ / 2) := ⟨hr₁.1, hr₁.2.trans hr.2⟩
  have hexp_ge_one : 1 ≤ Real.exp (α * r₁ ^ 2) :=
    Real.one_le_exp (mul_nonneg hα (sq_nonneg r₁))
  have h1 : F r₁ ≤ Real.exp (α * r₁ ^ 2) * F r₁ := by
    nlinarith [hnn r₁ hr₁_mem]
  have h2 : Real.exp (α * r₁ ^ 2) * F r₁ ≤ Real.exp (α * r ^ 2) * F r :=
    hmono hr₁_mem hr hr₁.2.le
  linarith

theorem lem_2_1_monotonicity_ode_and_mvi_core_proved :
    (∀ (r₀ C₀ Λ₀ ω_m : ℝ) (I I' : ℝ → ℝ),
      0 < r₀ → 0 ≤ C₀ → 0 ≤ Λ₀ → 0 < ω_m → C₀ * Λ₀ * r₀ ^ 2 ≤ Real.log 2 →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), HasDerivAt I (I' r) r) →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), 0 ≤ I r) →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), -(2 * C₀ * Λ₀ * r ^ 2 * I r) ≤ r * I' r) →
      MonotoneOn (fun r => Real.exp (C₀ * Λ₀ * r ^ 2) * I r) (Ioo (0 : ℝ) (r₀ / 2)) ∧
      ((∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), ∀ ε : ℝ, 0 < ε →
          ∃ r₁ ∈ Ioo (0 : ℝ) r, ω_m - ε ≤ I r₁) →
        ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2),
          Real.exp (-(C₀ * Λ₀ * r ^ 2)) * ω_m ≤ I r ∧ (1 / 2 : ℝ) * ω_m ≤ I r)) ∧
    (∀ (r₀ C₀ Λ₀ κ₀ ω_m G₀ : ℝ) (J J' : ℝ → ℝ),
      0 < r₀ → 0 ≤ C₀ → 0 ≤ Λ₀ → 0 ≤ κ₀ → 0 < ω_m → 0 ≤ G₀ →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), HasDerivAt J (J' r) r) →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), 0 ≤ J r) →
      (∀ r ∈ Ioo (0 : ℝ) (r₀ / 2),
        -((2 * C₀ * Λ₀ + (1 / 2 : ℝ) * κ₀) * r ^ 2 * J r) ≤ r * J' r) →
      MonotoneOn (fun r => Real.exp ((C₀ * Λ₀ + (1 / 4 : ℝ) * κ₀) * r ^ 2) * J r)
        (Ioo (0 : ℝ) (r₀ / 2)) ∧
      ((∀ r ∈ Ioo (0 : ℝ) (r₀ / 2), ∀ ε : ℝ, 0 < ε →
          ∃ r₁ ∈ Ioo (0 : ℝ) r, ω_m * G₀ - ε ≤ J r₁) →
        ∀ r ∈ Ioo (0 : ℝ) (r₀ / 2),
          G₀ ≤ Real.exp ((C₀ * Λ₀ + κ₀) * r ^ 2) / ω_m * J r)) ∧
    (∀ (r : ℝ) (f : ℝ → ℝ),
      0 < r → ContinuousOn f (Icc (0 : ℝ) 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u) →
      AntitoneOn f (Icc (0 : ℝ) 1) →
      (∀ t ∈ Ioo (0 : ℝ) r,
        HasDerivAt (radialCutoffPrimitive f r) (-(t * f (t / r))) t) ∧
      (∀ t ∈ Icc (0 : ℝ) r,
        0 ≤ radialCutoffPrimitive f r t ∧
        radialCutoffPrimitive f r t ≤ (1 / 2 : ℝ) * r ^ 2 * f (t / r))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₀ C₀ Λ₀ ω_m I I' hr₀ hC₀ hΛ₀ hω hlog hderiv hnn hineq
    have hα : 0 ≤ C₀ * Λ₀ := mul_nonneg hC₀ hΛ₀
    have hmono : MonotoneOn (fun r => Real.exp (C₀ * Λ₀ * r ^ 2) * I r) (Ioo (0 : ℝ) (r₀ / 2)) := by
      refine exp_quad_mul_monotoneOn hderiv ?_
      intro r hr
      have h := hineq r hr
      linarith
    refine ⟨hmono, fun hlim r hr => ?_⟩
    have hlb := lower_bound_of_exp_quad_monotone hα hmono hnn hlim r hr
    have h1 : Real.exp (-(C₀ * Λ₀ * r ^ 2)) * ω_m ≤ I r := by
      have hpos := Real.exp_pos (-(C₀ * Λ₀ * r ^ 2))
      have hmul := mul_le_mul_of_nonneg_left hlb hpos.le
      calc Real.exp (-(C₀ * Λ₀ * r ^ 2)) * ω_m
          ≤ Real.exp (-(C₀ * Λ₀ * r ^ 2)) * (Real.exp (C₀ * Λ₀ * r ^ 2) * I r) := hmul
        _ = (Real.exp (-(C₀ * Λ₀ * r ^ 2)) * Real.exp (C₀ * Λ₀ * r ^ 2)) * I r := by ring
        _ = 1 * I r := by rw [← Real.exp_add]; simp
        _ = I r := one_mul _
    refine ⟨h1, ?_⟩
    have hr_lt : r < r₀ := by linarith [hr.2]
    have hsq : r ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [hr.1]) hr_lt.le
    have hle_log : C₀ * Λ₀ * r ^ 2 ≤ Real.log 2 := by
      calc C₀ * Λ₀ * r ^ 2 ≤ C₀ * Λ₀ * r₀ ^ 2 := mul_le_mul_of_nonneg_left hsq hα
        _ ≤ Real.log 2 := hlog
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(C₀ * Λ₀ * r ^ 2)) := by
      have h2 : Real.exp (C₀ * Λ₀ * r ^ 2) ≤ 2 := by
        calc Real.exp (C₀ * Λ₀ * r ^ 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hle_log
          _ = 2 := Real.exp_log (by norm_num)
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp (C₀ * Λ₀ * r ^ 2) := Real.exp_pos _
      rw [one_div]
      exact (inv_anti₀ hpos h2)
    have hhalf : (1 / 2 : ℝ) * ω_m ≤ Real.exp (-(C₀ * Λ₀ * r ^ 2)) * ω_m :=
      mul_le_mul_of_nonneg_right hexp_ge hω.le
    exact hhalf.trans h1
  · intro r₀ C₀ Λ₀ κ₀ ω_m G₀ J J' hr₀ hC₀ hΛ₀ hκ₀ hω hG₀ hderiv hnn hineq
    have hα : 0 ≤ C₀ * Λ₀ + (1 / 4 : ℝ) * κ₀ := by positivity
    have hmono : MonotoneOn (fun r => Real.exp ((C₀ * Λ₀ + (1 / 4 : ℝ) * κ₀) * r ^ 2) * J r)
        (Ioo (0 : ℝ) (r₀ / 2)) := by
      refine exp_quad_mul_monotoneOn hderiv ?_
      intro r hr
      have h := hineq r hr
      linarith
    refine ⟨hmono, fun hlim r hr => ?_⟩
    have hlb := lower_bound_of_exp_quad_monotone hα hmono hnn hlim r hr
    have hexp_le : Real.exp ((C₀ * Λ₀ + (1 / 4 : ℝ) * κ₀) * r ^ 2) ≤
        Real.exp ((C₀ * Λ₀ + κ₀) * r ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith
    have hbound : ω_m * G₀ ≤ Real.exp ((C₀ * Λ₀ + κ₀) * r ^ 2) * J r :=
      hlb.trans (mul_le_mul_of_nonneg_right hexp_le (hnn r hr))
    rw [div_mul_eq_mul_div, le_div_iff₀ hω]
    linarith
  · intro r f hr hcont hnn hanti
    have hg_cont : ContinuousOn (fun s : ℝ => s * f (s / r)) (Icc (0 : ℝ) r) := by
      refine continuousOn_id.mul (hcont.comp (continuousOn_id.div_const r) ?_)
      intro s hs
      exact ⟨div_nonneg hs.1 hr.le, (div_le_one hr).mpr hs.2⟩
    refine ⟨?_, ?_⟩
    · intro t ht
      have hsymm : radialCutoffPrimitive f r = fun u => -(∫ s in r..u, s * f (s / r)) := by
        ext u
        unfold radialCutoffPrimitive
        rw [intervalIntegral.integral_symm]
      rw [hsymm]
      have hnhds : Icc (0 : ℝ) r ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hint : IntervalIntegrable (fun s : ℝ => s * f (s / r)) volume r t := by
        refine (hg_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_ge ht.2.le]
        exact Icc_subset_Icc ht.1.le le_rfl
      have hmeas : StronglyMeasurableAtFilter (fun s : ℝ => s * f (s / r)) (𝓝 t) volume := by
        rw [← nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds ht.1 ht.2)]
        exact (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
          isOpen_Ioo.measurableSet t
      have hcat : ContinuousAt (fun s : ℝ => s * f (s / r)) t := hg_cont.continuousAt hnhds
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcat).neg
    · intro t ht
      have ht_div : t / r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hr.le, (div_le_one hr).mpr ht.2⟩
      have hsub : Icc t r ⊆ Icc (0 : ℝ) r := Icc_subset_Icc ht.1 le_rfl
      have hint_g : IntervalIntegrable (fun s : ℝ => s * f (s / r)) volume t r := by
        refine (hg_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_le ht.2]
        exact hsub
      have hint_lin : IntervalIntegrable (fun s : ℝ => s * f (t / r)) volume t r :=
        (continuous_id.mul continuous_const).intervalIntegrable t r
      refine ⟨?_, ?_⟩
      · unfold radialCutoffPrimitive
        apply intervalIntegral.integral_nonneg ht.2
        intro s hs
        have hs_div : s / r ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (ht.1.trans hs.1) hr.le, (div_le_one hr).mpr hs.2⟩
        exact mul_nonneg (ht.1.trans hs.1) (hnn (s / r) hs_div)
      · unfold radialCutoffPrimitive
        have hle : ∫ s in t..r, s * f (s / r) ≤ ∫ s in t..r, s * f (t / r) := by
          apply intervalIntegral.integral_mono_on ht.2 hint_g hint_lin
          intro s hs
          have hs_div : s / r ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (ht.1.trans hs.1) hr.le, (div_le_one hr).mpr hs.2⟩
          have hf_le : f (s / r) ≤ f (t / r) := hanti ht_div hs_div (div_le_div_of_nonneg_right hs.1 hr.le)
          exact mul_le_mul_of_nonneg_left hf_le (ht.1.trans hs.1)
        have heval : ∫ s in t..r, s * f (t / r) = ((r ^ 2 - t ^ 2) / 2) * f (t / r) := by
          rw [intervalIntegral.integral_mul_const]
          have hid : ∫ s in t..r, s = (r ^ 2 - t ^ 2) / 2 := by
            have hderiv : ∀ s ∈ uIcc t r, HasDerivAt (fun u : ℝ => u ^ 2 / 2) s s := by
              intro s _
              have h := (hasDerivAt_pow 2 s).div_const 2
              convert h using 1
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable t r)]
            ring
          rw [hid]
        have hstep : ((r ^ 2 - t ^ 2) / 2) * f (t / r) ≤ (1 / 2 : ℝ) * r ^ 2 * f (t / r) := by
          have hft : 0 ≤ f (t / r) := hnn (t / r) ht_div
          have hsq : (r ^ 2 - t ^ 2) / 2 ≤ (1 / 2 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg t]
          exact mul_le_mul_of_nonneg_right hsq hft
        exact hle.trans (heval.le.trans hstep)

end RiemannianVarifoldRegularity
