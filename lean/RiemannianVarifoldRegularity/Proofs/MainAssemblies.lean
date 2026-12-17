-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
public import RiemannianVarifoldRegularity.Proofs.NonCircularHierarchy
public import RiemannianVarifoldRegularity.Proofs.HausdorffFrostmanSharpness
public import RiemannianVarifoldRegularity.Proofs.ConformalAndSolitons
public import RiemannianVarifoldRegularity.Proofs.FrequencyAndHeight
public import RiemannianVarifoldRegularity.Proofs.RadialTestCentersFubini
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof Leaf: Conditional Main-Theorem and Section-Pipeline Assemblies

Proves Theorems 1.1, 1.2, 1.3 (Parts 1 and 2), 1.4, and the Sections 4--6 structural pipeline
directly from the proved Pure-Mathlib core engines.
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace RiemannianVarifoldRegularity

private lemma exists_real_between_nat_lt_ennreal (k : ℕ) {d : ℝ≥0∞} (hlt : (k : ℝ≥0∞) < d) :
    ∃ s : ℝ, (k : ℝ) < s ∧ ENNReal.ofReal s < d := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hr_top : r ≠ ∞ := ne_top_of_lt hr2
  refine ⟨r.toReal, ?_, ?_⟩
  · have hcast : (k : ℝ) = ((k : ℝ≥0∞)).toReal := by simp
    rw [hcast]
    exact ENNReal.toReal_strict_mono hr_top hr1
  · rwa [ENNReal.ofReal_toReal hr_top]

private noncomputable def dilationLocalBiLipschitz {d : ℕ} {c : ℝ} (hc : 0 < c) :
    LocalBiLipschitzEquiv (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun := fun x => c • x
  cover := fun _ => Set.univ
  cover_univ := by ext x; simp
  K_lip := fun _ => ⟨c, hc.le⟩
  K_antilip := fun _ => ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  hK_antilip := fun _ => by
    intro h
    have : c⁻¹ = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr hc).ne' this
  lip_on := fun _ => by
    intro x _ y _
    rw [edist_dist, edist_dist]
    have hdist : dist (c • x) (c • y) = c * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [hdist, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_eq_coe_nnreal hc.le]
    exact le_rfl
  antilip_on := fun _ x _ y _ => by
    rw [edist_dist, edist_dist]
    have hdist : dist (c • x) (c • y) = c * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [hdist, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_eq_coe_nnreal hc.le, ← mul_assoc]
    let aNN : NNReal := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
    let bNN : NNReal := ⟨c, hc.le⟩
    have hmul : aNN * bNN = 1 := Subtype.ext (inv_mul_cancel₀ hc.ne')
    have hinv : (aNN : ℝ≥0∞) * (bNN : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, hmul, ENNReal.coe_one]
    change ENNReal.ofReal (dist x y) ≤ (aNN : ℝ≥0∞) * (bNN : ℝ≥0∞) * ENNReal.ofReal (dist x y)
    rw [hinv, one_mul]

/-- Theorem 1.1 assembly. -/
theorem thm_1_1_riemannian_singular_dim_and_ae_regularity_proved
    (inp : RiemannianDimReductionInput) :
    dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 ∧
    (coordMPlane1 inp.ctx.m inp.ctx.n ≠ coordMPlane2 inp.ctx.m inp.ctx.n ∧
      dimH (coordMPlane1 inp.ctx.m inp.ctx.n ∩ coordMPlane2 inp.ctx.m inp.ctx.n) =
        ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞)) := by
  have hdim : dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) := by
    by_contra hnot
    have hgt : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) < dimH inp.ctx.SingV := lt_of_not_ge hnot
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_real_between_nat_lt_ennreal (inp.ctx.m - 1) hgt
    obtain ⟨σ, C, hσ, hCpos, hCtop, hball, hupper⟩ := inp.blowup_dim_reduction s hs_gt hs_lt
    have hs_nn : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs_gt.le
    have hlower : ENNReal.ofReal s ≤ dimH σ.support :=
      hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.2.1
        σ s C hs_nn hσ hCpos hCtop hball
    have hle : ENNReal.ofReal s ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) := hlower.trans hupper
    have hlt_real : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) < ENNReal.ofReal s := by
      have hcast : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((inp.ctx.m - 1 : ℕ) : ℝ) := by
        simp
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg _) hs_gt)).mpr hs_gt
    exact not_lt_of_ge hle hlt_real
  exact ⟨hdim,
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.1
      inp.ctx.m inp.ctx.SingV inp.ctx.hm hdim,
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.2.2
      inp.ctx.m inp.ctx.n inp.ctx.hm inp.ctx.hn⟩

/-- Theorem 1.2 assembly. -/
theorem thm_1_2_riemannian_mult_q_local_regularity_proved
    (inp : MultQLocalRegularityInput) :
    (∀ p Q, p ∈ inp.ctx.SptV → 1 ≤ Q → inp.IsTypicalMultQPoint p Q →
      inp.HasSmoothMultQSheet p Q ∧ p ∈ inp.ctx.RegV ∧ p ∉ inp.ctx.SingV) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 := by
  have hpoint : ∀ p Q, p ∈ inp.ctx.SptV → 1 ≤ Q → inp.IsTypicalMultQPoint p Q →
      inp.HasSmoothMultQSheet p Q ∧ p ∈ inp.ctx.RegV ∧ p ∉ inp.ctx.SingV := by
    intro p Q hp hQ htyp
    rcases inp.frequency_bootstrap_dichotomy p Q hp hQ htyp with
      hsheet | ⟨μ, A, f, q, c, C, hfin, hq, hc, hA, hsupp, hint, hlim, hCq, hc2⟩
    · have hreg : p ∈ inp.ctx.RegV := inp.sheet_implies_reg p Q hsheet
      have hnotsing : p ∉ inp.ctx.SingV := by
        rw [inp.ctx.sing_eq_diff]
        exact fun h => h.2 hreg
      exact ⟨hsheet, hreg, hnotsing⟩
    · exact False.elim
        (prop_5_2_frequency_inequality_and_height_contradiction_proved.{0, 0, 0, 0}.2.2.2
          μ A f q c C hfin hq hc hA hsupp hint hlim hCq hc2)
  exact ⟨hpoint, inp.ae_typicality_to_null_sing fun p Q hp hQ htyp => (hpoint p Q hp hQ htyp).2.1⟩

/-- Theorem 1.3 (general `f`-stationary & Part (1) MCF solitons) assembly. -/
theorem thm_1_3_f_stationary_and_mcf_solitons_proved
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
          ((1 / 2 : ℝ) • x)) x) := by
  have h11 := thm_1_1_riemannian_singular_dim_and_ae_regularity_proved inp.confInput
  have hdim_conf := h11.1
  have hnull_conf := h11.2.1
  have ⟨hdim_eq, hnull_iff⟩ :=
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.1
      inp.equiv inp.baseCtx.m inp.baseCtx.SingV
  rw [inp.image_sing] at hdim_eq hnull_iff
  rw [inp.same_m] at hdim_conf hnull_conf
  refine ⟨by rwa [← hdim_eq], hnull_iff.mp hnull_conf, ?_⟩
  intro v x
  exact prop_2_2_conformal_f_stationarity_and_solitons_proved.{0, 0, 0}.2.2.1 v x

/-- Theorem 1.3 Part (2) (Brakke tangent-flow slices) assembly. -/
theorem thm_1_3_part2_brakke_tangent_flows_proved
    (inp : BrakkeTangentFlowInput) :
    ∀ t : ℝ, t < 0 →
      dimH (inp.SingSlice t) ≤ ((inp.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.m : ℝ)] (inp.SingSlice t) = 0 := by
  obtain ⟨ci, hcm, _, e, himg⟩ := inp.shrinker_slice_reduction inp.area_ratio_hyp
  have h13 := thm_1_3_f_stationary_and_mcf_solitons_proved ci
  have hdim_ci := h13.1
  have hnull_ci := h13.2.1
  rw [hcm] at hdim_ci hnull_ci
  have ⟨hdim_neg1, hnull_neg1_iff⟩ :=
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.1
      e inp.m (inp.SingSlice (-1))
  rw [himg] at hdim_neg1 hnull_neg1_iff
  have hdim_m1 : dimH (inp.SingSlice (-1)) ≤ ((inp.m - 1 : ℕ) : ℝ≥0∞) := by rwa [← hdim_neg1]
  have hnull_m1 : μH[(inp.m : ℝ)] (inp.SingSlice (-1)) = 0 := hnull_neg1_iff.mp hnull_ci
  intro t ht
  have hsqrt_pos : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (by linarith)
  have hslice := inp.self_similar_slices inp.area_ratio_hyp t ht
  have ⟨hdim_dil, hnull_dil_iff⟩ :=
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.1
      (dilationLocalBiLipschitz (d := inp.m + inp.n) hsqrt_pos) inp.m (inp.SingSlice (-1))
  change dimH ((fun x => Real.sqrt (-t) • x) '' inp.SingSlice (-1)) = dimH (inp.SingSlice (-1)) at hdim_dil
  change μH[(inp.m : ℝ)] ((fun x => Real.sqrt (-t) • x) '' inp.SingSlice (-1)) = 0 ↔
    μH[(inp.m : ℝ)] (inp.SingSlice (-1)) = 0 at hnull_dil_iff
  rw [← hslice] at hdim_dil hnull_dil_iff
  exact ⟨by rwa [hdim_dil], hnull_dil_iff.mpr hnull_m1⟩

/-- Theorem 1.4 (Almgren--Pitts min-max & non-circular finite metric regularity) assembly. -/
theorem thm_1_4_minmax_and_noncircular_finite_metric_regularity_proved
    (inp : MinMaxAndFiniteMetricInput) :
    (dimH inp.minmaxInput.ctx.SingV ≤ ((inp.minmaxInput.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.minmaxInput.ctx.m : ℝ)] inp.minmaxInput.ctx.SingV = 0) ∧
    (∃ J_met : ℕ, 16 ≤ J_met ∧ J_met = JmetOf inp.JseReq inp.jCoeffReq inp.m inp.n inp.Q ∧
      dimH inp.finiteRegInput.ctx.SingV ≤ ((inp.m - 1 : ℕ) : ℝ≥0∞) ∧
      μH[(inp.m : ℝ)] inp.finiteRegInput.ctx.SingV = 0 ∧
      (∀ p, p ∈ inp.finiteMultQInput.ctx.SptV →
        inp.finiteMultQInput.IsTypicalMultQPoint p inp.Q →
        p ∈ inp.finiteMultQInput.ctx.RegV ∧
        ∀ α : ℝ, 0 < α → α < 1 → inp.HasSchauderSheet p J_met α)) := by
  have h11_mm := thm_1_1_riemannian_singular_dim_and_ae_regularity_proved inp.minmaxInput
  refine ⟨⟨h11_mm.1, h11_mm.2.1⟩, ?_⟩
  have h11_fin := thm_1_1_riemannian_singular_dim_and_ae_regularity_proved inp.finiteRegInput
  have hdim_fin := h11_fin.1
  have hnull_fin := h11_fin.2.1
  rw [inp.finiteReg_m] at hdim_fin hnull_fin
  have hJmet := (noncircular_regularity_hierarchy_and_slow_dilation_proved.1
    inp.JseReq inp.jCoeffReq inp.m inp.n inp.Q inp.hm inp.hn inp.hQ).2.2.2.2.2.2.2.2.2.1
  refine ⟨JmetOf inp.JseReq inp.jCoeffReq inp.m inp.n inp.Q, hJmet, rfl, hdim_fin, hnull_fin, ?_⟩
  have h12 := (thm_1_2_riemannian_mult_q_local_regularity_proved inp.finiteMultQInput).1
  intro p hp htyp
  have ⟨hsheet, hreg, _⟩ := h12 p inp.Q hp inp.hQ htyp
  exact ⟨hreg, fun α hα0 hα1 => inp.schauder_upgrade _ rfl p α hα0 hα1 hsheet⟩

/-- Sections 4--6 structural pipeline assembly. -/
theorem sec_4_to_6_signed_excess_and_blowup_pipeline_proved
    (inp : Sections4To6PipelineInput) :
    dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) ∧
    μH[(inp.ctx.m : ℝ)] inp.ctx.SingV = 0 := by
  have hdim : dimH inp.ctx.SingV ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) := by
    by_contra hnot
    have hgt : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) < dimH inp.ctx.SingV := lt_of_not_ge hnot
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_real_between_nat_lt_ennreal (inp.ctx.m - 1) hgt
    have hse := inp.hSignedExcess
    have hlf := inp.hLocalFits hse
    have hfs := inp.hFlatScales hlf s hs_gt hs_lt
    have hlin := inp.hLinearized hse s hfs
    obtain ⟨σ, C, l_star, F, hfin, hcomp, hσ, hCpos, hCtop, _, hball, hFcont, hFavg, hdimRed⟩ :=
      inp.hFermiShiftAndDimReduction s hlin
    have hpt : ∀ l : ℝ, 0 < l → l < l_star → ∀ x ∈ σ.support, 0 ≤ F l x :=
      fun l hl0 hl1 =>
        @prop_6_3_adapted_radial_test_centers_and_fubini_proved.{0, 0, 0, 0}.2.2.1
          _ _ _ _ _ σ hfin hcomp (F l) (hFcont l hl0 hl1) (hFavg l hl0 hl1)
    have hupper : dimH σ.support ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) := hdimRed hpt
    have hs_nn : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs_gt.le
    have hlower : ENNReal.ofReal s ≤ dimH σ.support :=
      hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.2.2.1
        σ s C hs_nn hσ hCpos hCtop hball
    have hle : ENNReal.ofReal s ≤ ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) := hlower.trans hupper
    have hlt_real : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) < ENNReal.ofReal s := by
      have hcast : ((inp.ctx.m - 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((inp.ctx.m - 1 : ℕ) : ℝ) := by
        simp
      rw [hcast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg _) hs_gt)).mpr hs_gt
    exact not_lt_of_ge hle hlt_real
  exact ⟨hdim,
    hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved.{0, 0, 0, 0}.1
      inp.ctx.m inp.ctx.SingV inp.ctx.hm hdim⟩

end RiemannianVarifoldRegularity
