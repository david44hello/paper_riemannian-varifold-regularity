-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic

/-! Order budgets and physical dilation in Sections 2, 5 and 6. -/

open Filter Topology Set

public section
namespace RiemannianVarifoldRegularity

/-- Take the upper envelope over future indices so the scale is monotone even
when the original errors oscillate. -/
theorem decreasing_envelope (b : ℕ → ℝ) (hb : ∀ i, 0 < b i)
    (hlim : Tendsto b atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Antitone u ∧ (∀ i, b i ≤ u i) ∧ Tendsto u atTop (𝓝 0) := by
  let u (i : ℕ) := sSup (b '' Ici i)
  have bdd (i : ℕ) : BddAbove (b '' Ici i) :=
    hlim.bddAbove_range.mono (image_subset_range _ _)
  have hle (i : ℕ) : b i ≤ u i := le_csSup (bdd i) (mem_image_of_mem b self_mem_Ici)
  refine ⟨u, fun i j hij => csSup_le ((nonempty_Ici.image b)) ?_, hle, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact le_csSup (bdd i) (mem_image_of_mem b (hij.trans hk))
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun i =>
    ha.trans ((hb i).trans_le (hle i))), fun a ha => ?_⟩
  obtain ⟨c, hc, hca⟩ := exists_between ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc))
  filter_upwards [eventually_ge_atTop N] with i hi
  apply lt_of_le_of_lt _ hca
  apply csSup_le (nonempty_Ici.image b)
  rintro _ ⟨j, hj, rfl⟩
  exact (hN j (hi.trans hj)).le

/-- Divide each member of a finite family by any power up to N of the same
decreasing scale. No comparison between rates is needed. -/
theorem slow_dilation {ι : Type*} [Fintype ι] (N : ℕ) (f : ι → ℕ → ℝ)
    (hf : ∀ j, Tendsto (f j) atTop (𝓝 0)) :
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ j (k : ℕ), k ≤ N → Tendsto (fun i => f j i / d i ^ k) atTop (𝓝 0) := by
  classical
  let b (i : ℕ) := 1 / ((i : ℝ) + 1) + ∑ j, |f j i|
  have hb (i : ℕ) : 0 < b i := by unfold b; positivity
  have hb0 : Tendsto b atTop (𝓝 0) := by
    have hs : Tendsto (fun i => ∑ j, |f j i|) atTop (𝓝 (∑ _j : ι, (0 : ℝ))) :=
      tendsto_finsetSum _ fun j _ => by simpa using (hf j).abs
    simpa only [Finset.sum_const_zero, add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hs
  obtain ⟨u, hu, hle, hu0⟩ := decreasing_envelope b hb hb0
  have hu' (i : ℕ) := (hb i).trans_le (hle i)
  let α := ((↑(N + 1 : ℕ) : ℝ))⁻¹
  have hα : 0 < α := by unfold α; positivity
  let d (i : ℕ) := u i ^ α
  have hd (i : ℕ) : 0 < d i := Real.rpow_pos_of_pos (hu' i) _
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hu0
    rw [Real.zero_rpow hα.ne'] at ht
    exact ht
  refine ⟨d, hd, fun i j hij => Real.rpow_le_rpow (hu' j).le (hu hij) hα.le, hd0, ?_⟩
  intro j k hk
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd0
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hd0.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hd i) k), div_le_iff₀ (pow_pos (hd i) k)]
  calc
    |f j i| ≤ ∑ l, |f l i| :=
      Finset.single_le_sum (f := fun l => |f l i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ b i := le_add_of_nonneg_left (by positivity)
    _ ≤ u i := hle i
    _ = d i ^ (N + 1) := (Real.rpow_inv_natCast_pow (hu' i).le (Nat.succ_ne_zero N)).symm
    _ ≤ d i ^ (k + 1) := pow_le_pow_of_le_one (hd i).le hi.le (Nat.succ_le_succ hk)
    _ = d i * d i ^ k := pow_succ' _ _

/-- Any finite family of real powers can be handled by the same antitone scale.
A natural upper bound suffices since the scale is eventually below one. -/
theorem slow_dilation_real {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (e : ι → ℝ)
    (hn : ∀ j i, 0 ≤ f j i) (hf : ∀ j, Tendsto (f j) atTop (𝓝 0)) :
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧ Antitone d ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun i => f j i / d i ^ e j) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := (Set.finite_range e).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  obtain ⟨d, hd, hdec, hd0, hslow⟩ := slow_dilation N f hf
  refine ⟨d, hd, hdec, hd0, fun j => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hslow j N le_rfl)
  · exact Eventually.of_forall fun i => div_nonneg (hn j i) (Real.rpow_nonneg (hd i).le _)
  filter_upwards [hd0.eventually (gt_mem_nhds zero_lt_one)] with i hi
  apply div_le_div_of_nonneg_left (hn j i) (pow_pos (hd i) _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (hd i) hi.le ((hb (Set.mem_range_self j)).trans hN.le)

theorem step_le_metric_order {Jse jCoeff : ℕ → ℕ → ℕ → ℕ} {m n q Q : ℕ} (h : 1 ≤ q) (hle : q ≤ Q) :
    JmetStepOf Jse jCoeff m n q ≤ JmetOf Jse jCoeff m n Q :=
  Finset.le_sup (f := JmetStepOf Jse jCoeff m n) (Finset.mem_Icc.mpr ⟨h, hle⟩)

theorem metric_order_lower (Jse jCoeff : ℕ → ℕ → ℕ → ℕ) (m n Q : ℕ) (hQ : 1 ≤ Q) :
    16 ≤ JmetOf Jse jCoeff m n Q := by
  refine le_trans ?_ (step_le_metric_order hQ le_rfl)
  unfold JmetStepOf jFitOf jCenterOf
  omega

theorem parameter_bounds (m : ℕ) (hm : 1 ≤ m) :
    0 < zetaParam m ∧ zetaParam m < min 1 (1 / (m : ℝ)) ∧
      0 < kappaParam m ∧ 3 * kappaParam m < zetaParam m ∧
      kappaParam m * (2 * (J0Order m : ℝ) + 4) < 2 * beta1Param := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold zetaParam kappaParam beta1Param
  refine ⟨by positivity, lt_min ?_ ?_, by positivity, ?_, ?_⟩
  all_goals
    field_simp
    linarith

/-- Physical curvature is controlled relative to height, even if the height
tends to zero arbitrarily fast compared with the original scale. -/
theorem curvature_height_limit (L a z : ℕ → ℝ) (C : ℝ) (ha : ∀ i, 0 < a i)
    (hz : ∀ i, |z i| ≤ C * a i) (hL : Tendsto L atTop (𝓝 0)) :
    Tendsto (fun i => (L i) ^ 2 * (z i) ^ 2 / (a i) ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun i => (L i) ^ 2 * C ^ 2) atTop (𝓝 0) := by
    simpa using (hL.pow 2).mul_const (C ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards with i
  rw [div_le_iff₀ (pow_pos (ha i) 2), mul_assoc, ← mul_pow C (a i)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _

/-- Numerical hierarchy for arbitrary prescribed auxiliary orders, and scale separation. -/
theorem noncircular_regularity_hierarchy_and_slow_dilation_proved :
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
      Filter.Tendsto (fun i => (L i) ^ 2 * (z i) ^ 2 / (a i) ^ 2) Filter.atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Jse jCoeff m n Q hm _ hQ
    obtain ⟨hz, hz', hk, hk', hk''⟩ := parameter_bounds m hm
    refine ⟨le_rfl, rfl, by norm_num [beta1Param], by norm_num [beta1Param], hz, hz',
      hk, hk', hk'', metric_order_lower Jse jCoeff m n Q hQ, ?_⟩
    intro q hq hle
    refine ⟨?_, rfl, ?_, ?_, ?_, step_le_metric_order hq hle⟩
    all_goals
      simp only [jCenterOf, qSobOrder, sSobOf, k0Of]
      omega
  · intro Jse jCoeff m n A B hab
    exact Finset.sup_le fun q hq =>
      step_le_metric_order (Finset.mem_Icc.mp hq).1 ((Finset.mem_Icc.mp hq).2.trans hab)
  · intro Jse jCoeff m n Q _ _ hQ σ _ hσ k hk
    have hJ : 16 ≤ (JmetOf Jse jCoeff m n Q : ℝ) := by exact_mod_cast metric_order_lower Jse jCoeff m n Q hQ
    have hk' : (k : ℝ) ≤ (JmetOf Jse jCoeff m n Q : ℝ) := by exact_mod_cast hk
    have he : 0 < 2 * (JmetOf Jse jCoeff m n Q : ℝ) - σ * ((2 + k : ℕ) : ℝ) := by
      push_cast
      nlinarith
    refine ⟨he, ?_⟩
    have ht := (Real.continuousAt_rpow_const 0 _ (Or.inr he.le)).continuousWithinAt
      (s := Set.Ioi 0) |>.tendsto
    rwa [Real.zero_rpow he.ne'] at ht
  · intro r α e hα ht _
    obtain ⟨d, hp, _, hd, h⟩ := slow_dilation_real α e hα ht
    exact ⟨d, hp, hd, h⟩
  · intro L d a z C hd ha hz hL
    refine ⟨fun i => ?_, curvature_height_limit L a z C ha hz hL⟩
    have := (hd i).ne'
    field_simp

end RiemannianVarifoldRegularity
