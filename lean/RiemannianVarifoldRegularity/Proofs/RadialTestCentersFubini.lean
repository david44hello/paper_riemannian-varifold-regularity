-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The adapted test, radial integral, and shift comparison in Proposition 6.3. -/

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

public section
namespace RiemannianVarifoldRegularity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- For continuous discrepancies averaged positivity gives positivity on the
whole support. Bounded nonnegative weights suffice. -/
theorem nonneg_on_centers (σ : Measure X) [IsFiniteMeasure σ]
    (hcompact : IsCompact σ.support) (F : X → ℝ) (hF : Continuous F)
    (htest : ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      0 ≤ ∫ x, g x * F x ∂σ) : ∀ x ∈ σ.support, 0 ≤ F x := by
  let g (x : X) := min 1 (max 0 (-F x))
  have hg : Continuous g := continuous_const.min (continuous_const.max hF.neg)
  have hg₀ (x : X) : 0 ≤ g x := le_min zero_le_one (le_max_left _ _)
  have hgf := htest g hg hg₀ (fun _ => min_le_left _ _)
  let f (x : X) := -(g x * F x)
  have hf : Continuous f := (hg.mul hF).neg
  have hnn : 0 ≤ f := by
    intro y
    change 0 ≤ -(g y * F y)
    rcases le_total (F y) 0 with hy | hy
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hg₀ y) hy)
    · simp [g, max_eq_left (neg_nonpos.mpr hy)]
  have hint : Integrable f σ := by
    have ht := hf.continuousOn.integrableOn_compact (μ := σ) hcompact
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := σ.support) σ.support_mem_ae] at ht
  intro x hx
  by_contra! hneg
  have hpos : 0 < g x := lt_min one_pos (lt_max_of_lt_right (neg_pos.mpr hneg))
  have hx' : 0 < f x := neg_pos.mpr (mul_neg_of_pos_of_neg hpos hneg)
  have hmem : Function.support f ∈ 𝓝 x :=
    (isOpen_ne_fun hf continuous_const).mem_nhds hx'.ne'
  have hmass := (Measure.mem_support_iff_forall x).mp hx (Function.support f) hmem
  have h := (integral_pos_iff_support_of_nonneg hnn hint).mpr hmass
  unfold f at h
  rw [integral_neg] at h
  exact (neg_nonpos.mpr hgf).not_gt h

/-- At a fixed radius take F to be the limiting mass term minus the height
term divided by twice the squared radius. For each test, I is the averaged
normalized mass discrepancy, U its limiting-profile integral against the
approximating center measure. The errors may depend on the test. -/
theorem comparison_from_averages (σ : Measure X) [IsFiniteMeasure σ]
    (hcompact : IsCompact σ.support) (F : X → ℝ) (hF : Continuous F)
    (hbounds : ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
      ∃ I U a b : ℕ → ℝ, Tendsto U atTop (𝓝 (∫ x, g x * F x ∂σ)) ∧
        Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
        (∀ᶠ i in atTop, -a i ≤ I i) ∧ (∀ᶠ i in atTop, I i ≤ U i + b i)) :
    ∀ x ∈ σ.support, 0 ≤ F x := by
  apply nonneg_on_centers σ hcompact F hF
  intro g hg h₀ h₁
  obtain ⟨I, U, a, b, hU, ha, hb, hlow, hhigh⟩ := hbounds g hg h₀ h₁
  have h := le_of_tendsto_of_tendsto ha.neg (hU.add hb) (hlow.and hhigh |>.mono
    fun _ h => h.1.trans h.2)
  simpa using h

/-- The choice of the adjoint in the gradient is essential for the exact radial
identity. The complementary projection is handled by duality. -/
theorem prop_6_3_adapted_radial_test_centers_and_fubini_proved :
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
      (_hcompact : IsCompact σ.support) (F : X → ℝ),
      Continuous F →
      (∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
        0 ≤ ∫ x, g x * F x ∂σ) →
      ∀ x ∈ σ.support, 0 ≤ F x) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (z_i w_tilde : E) (qPsi : ℝ), 0 ≤ qPsi →
      qPsi * ‖z_i - w_tilde‖ ^ 2 =
        qPsi * (‖z_i‖ ^ 2 + ‖w_tilde‖ ^ 2 - 2 * inner ℝ z_i w_tilde) ∧
      -(qPsi * ‖z_i - w_tilde‖ ^ 2) ≤
        -(qPsi * ‖z_i‖ ^ 2) + 2 * qPsi * inner ℝ z_i w_tilde) := by
  refine ⟨?_, ?_, @nonneg_on_centers, ?_⟩
  · intro F E _ _ _ _ π J A T _ u z hadj hlift hz hvert G Y
    have horth : ⟪A u, z⟫ = 0 := by rw [hadj, hz, inner_zero_right]
    constructor
    · unfold Y G
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (A u) (J u),
        hadj, hlift, real_inner_comm (A u) z, horth, hvert,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, zero_add, add_zero]
    intro hne
    have hn := norm_ne_zero_iff.mpr hne
    let v := (1 / ‖z‖) • z
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (norm_pos_iff.mpr hne)), one_div, inv_mul_cancel₀ hn]
    have he : ‖z‖ = ⟪G, v⟫ := by
      unfold G v
      rw [real_inner_smul_right, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
      field_simp
    refine ⟨he, ?_⟩
    calc
      ‖z‖ = ⟪G, v⟫ := he
      _ = ⟪Tᗮ.starProjection G, v⟫ + ⟪G, T.starProjection v⟫ := by
        rw [← T.inner_starProjection_left_eq_right, ← inner_add_left, add_comm,
          Submodule.starProjection_add_starProjection_orthogonal]
      _ ≤ ‖Tᗮ.starProjection G‖ * ‖v‖ + ‖G‖ * ‖T.starProjection v‖ :=
        add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)
      _ = _ := by rw [hv, mul_one]; rfl
  · intro m s l hm hs _
    rw [Nat.cast_sub hm, Nat.cast_one] at hs
    have he : -1 < s - (m : ℝ) := by linarith
    refine ⟨intervalIntegral.intervalIntegrable_rpow' he, ?_⟩
    rw [integral_rpow (Or.inl he), Real.zero_rpow (by linarith : s - (m : ℝ) + 1 ≠ 0),
      sub_zero]
  · intro E _ _ z w q hq
    rw [norm_sub_sq_real]
    constructor
    · ring
    · linarith only [mul_nonneg hq (sq_nonneg ‖w‖)]

end RiemannianVarifoldRegularity
