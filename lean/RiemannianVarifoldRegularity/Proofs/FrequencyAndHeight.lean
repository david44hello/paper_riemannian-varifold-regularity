-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.QuadraticDiscriminant

/-! Integrated normal flux and the exact radial identities in Proposition 5.2. -/

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

public section
namespace RiemannianVarifoldRegularity

variable {X : Type*} [MeasurableSpace X]

/-- Split normalized height at a fixed threshold R. This works for arbitrary real
moment order p > 2, including the small gains in high dimensions. -/
theorem height_cutoff {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (hA : MeasurableSet A)
    (f : X → ℝ) (hsupp : ∀ᵐ x ∂μ, x ∉ A → f x = 0)
    (hint : Integrable (fun x => |f x| ^ p) μ) :
    (∫ x, f x ^ 2 ∂μ) ≤ R ^ 2 * μ.real A + R ^ (-(p - 2)) * ∫ x, |f x| ^ p ∂μ := by
  have h₁ := ((integrable_const (μ := μ) (1 : ℝ)).indicator hA).const_mul (R ^ 2)
  have h₂ := hint.const_mul (R ^ (-(p - 2)))
  refine le_trans (integral_mono_of_nonneg (ae_of_all μ fun x => sq_nonneg (f x))
    (h₁.add h₂) ?_) ?_
  · filter_upwards [hsupp] with x hx
    simp only [Pi.add_apply]
    have hnn := mul_nonneg (Real.rpow_nonneg hR.le (-(p - 2)))
      (Real.rpow_nonneg (abs_nonneg (f x)) p)
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h, mul_one]
      rcases le_or_gt |f x| R with hle | hgt
      · rw [← sq_abs]
        exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (abs_nonneg _) hle _) hnn
      · apply le_add_of_nonneg_of_le (sq_nonneg _)
        rw [Real.rpow_neg hR.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
        calc
          _ ≤ f x ^ 2 * |f x| ^ (p - 2) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hR.le hgt.le (sub_nonneg.mpr hp.le)) (sq_nonneg _)
          _ = _ := by
            rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (hR.trans hgt), add_sub_cancel]
    · rw [Set.indicator_of_notMem h, mul_zero, zero_add]
      simpa only [hx h, sq, zero_mul] using hnn
  · simp only [Pi.add_apply, integral_add h₁ h₂, integral_const_mul, integral_indicator_const _ hA,
      smul_eq_mul, mul_one, le_refl]

/-- Put f = height / sqrt(H) and take μ to be the rescaled mass on the inner
quarter-ball. A uniform higher moment and vanishing exceptional mass rule out
a fixed positive lower second moment, even if the measures vary with scale. -/
theorem no_positive_height (μ : ℕ → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (A : ℕ → Set X) (f : ℕ → X → ℝ) {p c C : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hA : ∀ i, MeasurableSet (A i)) (hsupp : ∀ i, ∀ᵐ x ∂μ i, x ∉ A i → f i x = 0)
    (hint : ∀ i, Integrable (fun x => |f i x| ^ p) (μ i))
    (hsmall : Tendsto (fun i => (μ i).real (A i)) atTop (𝓝 0))
    (hhigh : ∀ i, (∫ x, |f i x| ^ p ∂μ i) ≤ C)
    (hlow : ∀ i, c ≤ ∫ x, f i x ^ 2 ∂μ i) : False := by
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).mul_const C
  rw [zero_mul] at hlim
  refine hc.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h := (hsmall.const_mul (R ^ 2)).add_const (R ^ (-(p - 2)) * C)
  rw [mul_zero, zero_add] at h
  apply ge_of_tendsto h
  filter_upwards with i
  exact (hlow i).trans ((height_cutoff hp hR (μ i) (A i) (hA i) (f i) (hsupp i)
    (hint i)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hhigh i)
      (Real.rpow_nonneg hR.le _))))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant-one estimate following (5.9). Here p is the projected vector.
Subtracting its radial component before Cauchy-Schwarz retains both tilt factors. -/
theorem sharp_flux (z w p : E) (hz : ⟪z, w⟫ = 0) (hp : ⟪w - p, p⟫ = 0) :
    ⟪z, p⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖w - p‖ ^ 2 * (‖p‖ ^ 2 / ‖w‖ ^ 2) := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hp
  by_cases hw : w = 0
  · subst w
    simp at hp
    have hp0 : p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp.symm)
    simp [hp0]
  let h := ‖p‖ ^ 2 / ‖w‖ ^ 2
  have hflux := real_inner_mul_inner_self_le z (p - h • w)
  rw [inner_sub_right, real_inner_smul_right, hz, mul_zero, sub_zero,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq] at hflux
  refine hflux.trans_eq ?_
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w p, hp,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hp]
  have hn := norm_ne_zero_iff.mpr hw
  dsimp [h]
  field_simp

/-- The inequality for the actual tangential orthogonal projection, including w = 0. -/
theorem projection_flux (T : Submodule ℝ E) [T.HasOrthogonalProjection] (z w : E)
    (hz : ⟪z, w⟫ = 0) :
    ⟪z, T.starProjection w⟫ ^ 2 ≤
      ‖z‖ ^ 2 * ‖w - T.starProjection w‖ ^ 2 * (‖T.starProjection w‖ ^ 2 / ‖w‖ ^ 2) :=
  sharp_flux z w _ hz (Submodule.starProjection_inner_eq_zero _ _ (T.starProjection_apply_mem w))

/-- Integrating the nonnegative two-variable quadratic form avoids dividing by either
moment. In particular this includes vanishing radial defect and vanishing height. -/
theorem integral_cross_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B F : Ω → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (hF : Integrable F μ)
    (ha : ∀ x, 0 ≤ A x) (hb : ∀ x, 0 ≤ B x) (hf : ∀ x, F x ^ 2 ≤ A x * B x) :
    (∫ x, F x ∂μ) ^ 2 ≤ (∫ x, A x ∂μ) * (∫ x, B x ∂μ) := by
  have h (t : ℝ) : 0 ≤ (∫ x, A x ∂μ) * (t * t) + 2 * (∫ x, F x ∂μ) * t + ∫ x, B x ∂μ := by
    have hpt (x : Ω) : 0 ≤ A x * (t * t) + 2 * F x * t + B x := by
      rcases (ha x).eq_or_lt with he | hpos
      · have he' : F x = 0 := by
          have hsq := hf x
          rw [← he, zero_mul] at hsq
          exact sq_eq_zero_iff.mp (hsq.antisymm (sq_nonneg _))
        simpa only [← he, he', zero_mul, mul_zero, zero_add] using hb x
      · apply nonneg_of_mul_nonneg_right _ hpos
        nlinarith only [sq_nonneg (A x * t + F x), hf x]
    have hi : 0 ≤ ∫ x, A x * (t * t) + 2 * F x * t + B x ∂μ := integral_nonneg hpt
    have hsum : Integrable (fun x => A x * (t*t) + 2 * F x * t) μ :=
      (hA.mul_const (t*t)).add ((hF.const_mul 2).mul_const t)
    rw [integral_add hsum hB,
      integral_add (hA.mul_const _) ((hF.const_mul _).mul_const _),
      integral_mul_const, integral_mul_const, integral_const_mul] at hi
    exact hi
  have hdisc := discrim_le_zero h
  unfold discrim at hdisc
  linarith

/-- The full gradient gives the sharp radial factor instead of a perturbed constant. -/
theorem prop_5_2_frequency_inequality_and_height_contradiction_proved :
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
      False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ T _ w Z hw hz
    let p := T.starProjection w
    have horth : ⟪w - p, p⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ (T.starProjection_apply_mem w)
    have hp := horth
    rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hp
    have hn := norm_ne_zero_iff.mpr hw
    have hpy : ‖w‖ ^ 2 = ‖p‖ ^ 2 + ‖w - p‖ ^ 2 := by
      rw [norm_sub_sq_real, hp]
      ring
    let h := ‖p‖ ^ 2 / ‖w‖ ^ 2
    have hh : 1 - h = ‖w - p‖ ^ 2 / ‖w‖ ^ 2 := by
      unfold h
      field_simp
      linarith
    have hc : (Tᗮ.orthogonalProjectionOnto w : E) = w - p :=
      Submodule.starProjection_orthogonal_val w
    dsimp only
    rw [hc]
    refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, hh, ?_, sharp_flux Z w p hz horth⟩
    · exact sub_nonneg.mp (hh.symm ▸ div_nonneg (sq_nonneg _) (sq_nonneg _))
    · change ‖p - h • w‖ ^ 2 = ‖w - p‖ ^ 2 * h
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w p, hp, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, hp]
      unfold h
      field_simp
  · intro Ω _ μ ρ ψ z b h F _ hψ _ hb hh hf hA hB hF
    refine integral_cross_sq hA hB hF (fun x => mul_nonneg (mul_nonneg (sq_nonneg _)
      (hψ x)) (hb x)) (fun x => mul_nonneg (mul_nonneg (hψ x) (sq_nonneg _)) (hh x)) ?_
    intro x
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (hf x) (sq_nonneg _)).trans_eq (by ring)
  · intro E _ _ T _ w j r
    constructor
    · intro h
      change ⟪T.starProjection w, j⟫ = 1 - ⟪Tᗮ.starProjection w, j⟫
      rw [Submodule.starProjection_orthogonal_val, inner_sub_left, h, sub_sub_cancel]
    · intro _
      have hp := Submodule.starProjection_inner_eq_zero w _ (T.starProjection_apply_mem w)
      rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at hp
      change ⟪(r / ‖w‖ ^ 2) • w, T.starProjection w⟫ =
        r * (‖T.starProjection w‖ ^ 2 / ‖w‖ ^ 2)
      rw [real_inner_smul_left, hp, div_mul_eq_mul_div, mul_div_assoc]
  · intro X _ μ A f q c C hfin
    let : ∀ i, IsFiniteMeasure (μ i) := hfin
    exact no_positive_height μ A f

end RiemannianVarifoldRegularity
