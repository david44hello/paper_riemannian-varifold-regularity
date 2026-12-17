-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Tactic.Linarith

/-!
# Quantitative Vitali Density Transfer and Proposition 5.2 Positive-Height Elimination

Unconditional pure-Mathlib deepening module discharging the Vitali absolute-continuity premise
`ae_typicality_to_null_sing` of Theorem 1.2 / Proposition 5.2 in arbitrary second-countable
extended metric spaces:
- `height_cutoff` and `no_positive_height` (real-integral `L^q` (`q > 2`) contradiction)
- `density_cover` and `hausdorff_le_mass` (`μH[m] s ≤ 6^m · C · μ s` via Vitali covering)
- `null_singular_of_typical`, `density_to_ball_estimate`, and `regularity_from_density_and_moments`.
-/

open Metric Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal MeasureTheory

public section
namespace RiemannianVarifoldRegularityTauCeti

section HeightContradiction

variable {X : Type*} [MeasurableSpace X]

/-- Split normalized height at threshold `R > 0` for arbitrary real moment order `p > 2`. -/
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

/-- Uniform `L^p` (`p > 2`) bound and vanishing exceptional mass rule out a uniform positive
`L^2` lower bound on normalized heights across scales (Proposition 5.2). -/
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

end HeightContradiction

section VitaliTransfer

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Vitali disjoint covering with `6^m` diameter budget from frequent lower ball mass bounds. -/
theorem density_cover (μ : Measure X) (s U : Set X) (hs : s ⊆ U) (ho : IsOpen U)
    (m : ℕ) (C : ℝ≥0∞)
    (hd : ∀ x ∈ s, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal r ^ m ≤ C * μ (eball x (ENNReal.ofReal r)))
    (R : ℝ) (hR : 0 < R) :
    ∃ (u : Set s) (t : s → Set X), u.Countable ∧
      (∀ i ∈ u, ediam (t i) ≤ 6 * ENNReal.ofReal R) ∧
      s ⊆ ⋃ i : u, t i ∧
      (∑' i : u, ediam (t i) ^ (m : ℝ)) ≤ 6 ^ m * C * μ U := by
  have hsmall : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt
      (s := Ioi 0) |>.tendsto
  have select (x : s) : ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ eball x.val (ENNReal.ofReal r) ⊆ U ∧
      ENNReal.ofReal r ^ m ≤ C * μ (eball x.val (ENNReal.ofReal r)) := by
    obtain ⟨δ, hδ, hsub⟩ := EMetric.mem_nhds_iff.mp (ho.mem_nhds (hs x.property))
    have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ R ∧ ENNReal.ofReal r < δ := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR),
        hsmall.eventually (gt_mem_nhds hδ)] with r hr hrR hrδ
      exact ⟨hr, le_of_lt hrR, hrδ⟩
    obtain ⟨r, h, hr, hrR, hrδ⟩ := ((hd x x.property).and_eventually ev).exists
    exact ⟨r, hr, hrR, (eball_subset_eball hrδ.le).trans hsub, h⟩
  choose r hr hR' hu hmass using select
  let B (x : s) := eball x.val (ENNReal.ofReal (r x))
  have hn (x : s) : (B x).Nonempty := ⟨x, mem_eball_self (ENNReal.ofReal_pos.mpr (hr x))⟩
  obtain ⟨u, _, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B univ r 2 (by norm_num) (fun i _ => (hr i).le) R (fun i _ => hR' i) (fun i _ => hn i)
  have hc := hdisj.countable_of_isOpen (fun _ _ => isOpen_eball) (fun i _ => hn i)
  let t (i : s) := eball i.val (3 * ENNReal.ofReal (r i))
  have diam (i : s) : ediam (t i) ≤ 6 * ENNReal.ofReal (r i) := by
    apply ediam_eball_le.trans
    rw [← mul_assoc]
    norm_num
  refine ⟨u, t, hc, fun i _ => (diam i).trans (by gcongr; exact hR' i), ?_, ?_⟩
  · intro x hx
    let a : s := ⟨x, hx⟩
    obtain ⟨b, hb, ⟨y, hya, hyb⟩, hab⟩ := hcover a (mem_univ a)
    refine mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
    have h1 := mem_eball.mp hya
    have h2 := mem_eball.mp hyb
    change edist a.val b.val < 3 * ENNReal.ofReal (r b)
    rw [edist_comm] at h1
    calc
      _ ≤ edist a.val y + edist y b.val := edist_triangle _ _ _
      _ < ENNReal.ofReal (r a) + ENNReal.ofReal (r b) := ENNReal.add_lt_add h1 h2
      _ ≤ ENNReal.ofReal (2 * r b) + ENNReal.ofReal (r b) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num; ring
  · calc
      _ ≤ ∑' i : u, 6 ^ m * C * μ (B i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [ENNReal.rpow_natCast, mul_assoc]
        exact (pow_le_pow_left₀ bot_le (diam i) m).trans (by
          rw [mul_pow]
          exact mul_le_mul_right (hmass i) _)
      _ = 6 ^ m * C * μ (⋃ i ∈ u, B i) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion hc hdisj
          (fun _ _ => isOpen_eball.measurableSet)]
      _ ≤ _ := by
        gcongr
        exact iUnion₂_subset fun i _ => hu i

/-- Quantitative Vitali transfer: frequent lower ball mass bounds force `μH[m] s ≤ 6^m · C · μ s`. -/
theorem hausdorff_le_mass (μ : Measure X) [μ.OuterRegular] (s : Set X)
    (m : ℕ) (C : ℝ≥0∞) (hc : C ≠ 0) (hfin : C ≠ ∞)
    (hd : ∀ x ∈ s, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal r ^ m ≤ C * μ (eball x (ENNReal.ofReal r))) :
    μH[(m : ℝ)] s ≤ 6 ^ m * C * μ s := by
  have h₀ : (6 : ℝ≥0∞) ^ m * C ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc
  have h₁ : (6 : ℝ≥0∞) ^ m * C ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hfin
  rw [s.measure_eq_iInf_isOpen μ]
  simp only [ENNReal.mul_iInf_of_ne h₀ h₁, le_iInf_iff]
  intro U hs ho
  let R (n : ℕ) : ℝ := 1 / (↑n + 1)
  have hr (n : ℕ) : 0 < R n := by unfold R; positivity
  have ht : Tendsto (fun n => 6 * ENNReal.ofReal (R n)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [ENNReal.ofReal_zero, mul_zero, Function.comp_def, R] using
      ((ENNReal.continuous_const_mul (by norm_num : (6 : ℝ≥0∞) ≠ ∞)).tendsto _).comp h
  choose u t hcnt hdiam hcover hsum using fun n => density_cover μ s U hs ho m C hd (R n) (hr n)
  let : ∀ n, Countable (u n) := fun n => (hcnt n).to_subtype
  refine (hausdorffMeasure_le_liminf_tsum (ι := fun n => u n) _ s _ ht
    (fun n i => t n i) (Eventually.of_forall fun n i => hdiam n i i.property)
    (Eventually.of_forall hcover)).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall hsum).frequently

/-- Absolute-continuity step at the end of Proposition 5.2: `μ`-a.e. typicality and regularity
of typical points force `μH[m] (S \ R) = 0`. -/
theorem null_singular_of_typical (μ : Measure X) [μ.OuterRegular]
    (S R : Set X) (P : X → ℕ → Prop) (m : ℕ) (C : ℝ≥0∞)
    (hc : C ≠ 0) (hfin : C ≠ ∞)
    (hd : ∀ x ∈ S, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal r ^ m ≤ C * μ (eball x (ENNReal.ofReal r)))
    (ht : ∀ᵐ x ∂μ, x ∈ S → ∃ q, 1 ≤ q ∧ P x q)
    (hr : ∀ x q, x ∈ S → 1 ≤ q → P x q → x ∈ R) :
    μH[(m : ℝ)] (S \ R) = 0 := by
  have hz : μ (S \ R) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ht] with x hx
    intro h
    obtain ⟨q, hq, hp⟩ := hx h.1
    exact h.2 (hr x q h.1 hq hp)
  apply le_zero_iff.mp
  apply (hausdorff_le_mass μ (S \ R) m C hc hfin (fun x h => hd x h.1)).trans
  rw [hz, mul_zero]

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Positive lower density limit implies the frequent ball-mass lower bound for Vitali covering. -/
theorem density_to_ball_estimate (μ : Measure X) (x : X) (m : ℕ)
    (c d : ℝ) (hc : 0 < c) (hd : c < d)
    (hlim : Tendsto (fun r : ℝ => μ.real (eball x (ENNReal.ofReal r)) / r ^ m)
      (𝓝[>] 0) (𝓝 d)) :
    ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r ^ m ≤
      (ENNReal.ofReal c)⁻¹ * μ (eball x (ENNReal.ofReal r)) := by
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (lt_mem_nhds hd)] with r hr h
  have hr' : 0 < r := hr
  have hbound := (lt_div_iff₀ (pow_pos hr' m)).mp h
  rw [← ENNReal.ofReal_pow hr'.le, ← ENNReal.ofReal_inv_of_pos hc]
  refine (ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hc).mpr hbound.le)).trans ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- Proposition 5.2 closure without assuming `ae_typicality_to_null_sing`: positive lower
density, `μ`-a.e. typicality, and the inward frequency dichotomy directly yield sheet regularity
at every typical point and `μH[m] (S \ R) = 0`. -/
theorem regularity_from_density_and_moments
    (μ : Measure X) [μ.OuterRegular] (S R : Set X) (m : ℕ)
    (typical sheet : X → ℕ → Prop)
    (c : ℝ) (hc : 0 < c)
    (hd : ∀ x ∈ S, ∃ d : ℝ, c < d ∧
      Tendsto (fun r : ℝ => μ.real (eball x (ENNReal.ofReal r)) / r ^ m)
        (𝓝[>] 0) (𝓝 d))
    (ht : ∀ᵐ x ∂μ, x ∈ S → ∃ q, 1 ≤ q ∧ typical x q)
    (hr : ∀ x q, sheet x q → x ∈ R)
    (hfreq : ∀ x q, x ∈ S → 1 ≤ q → typical x q →
      sheet x q ∨ ∃ (ν : ℕ → Measure X) (A : ℕ → Set X) (f : ℕ → X → ℝ) (p a b : ℝ),
        (∀ i, IsFiniteMeasure (ν i)) ∧ 2 < p ∧ 0 < a ∧
        (∀ i, MeasurableSet (A i)) ∧ (∀ i, ∀ᵐ y ∂ν i, y ∉ A i → f i y = 0) ∧
        (∀ i, Integrable (fun y => |f i y| ^ p) (ν i)) ∧
        Tendsto (fun i => (ν i).real (A i)) atTop (𝓝 0) ∧
        (∀ i, (∫ y, |f i y| ^ p ∂ν i) ≤ b) ∧ (∀ i, a ≤ ∫ y, (f i y) ^ 2 ∂ν i)) :
    (∀ x q, x ∈ S → 1 ≤ q → typical x q → sheet x q ∧ x ∈ R) ∧
    μH[(m : ℝ)] (S \ R) = 0 := by
  have sheets (x : X) (q : ℕ) (hx : x ∈ S) (hq : 1 ≤ q) (hp : typical x q) :
      sheet x q ∧ x ∈ R := by
    rcases hfreq x q hx hq hp with hs | ⟨ν, A, f, p, a, b, hfin, h₂, ha, hA, hf, hi, h₀, hu, hl⟩
    · exact ⟨hs, hr x q hs⟩
    · let : ∀ i, IsFiniteMeasure (ν i) := hfin
      exact False.elim (no_positive_height ν A f h₂ ha hA hf hi h₀ hu hl)
  refine ⟨sheets, null_singular_of_typical μ S R typical m (ENNReal.ofReal c)⁻¹
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne') ?_ ht
    (fun x q hx hq hp => (sheets x q hx hq hp).2)⟩
  intro x hx
  obtain ⟨d, hcd, hlim⟩ := hd x hx
  exact density_to_ball_estimate μ x m c d hc hcd hlim

end VitaliTransfer

end RiemannianVarifoldRegularityTauCeti
