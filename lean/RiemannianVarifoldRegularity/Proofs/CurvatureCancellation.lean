-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof Leaf: Algebraic Riemann Curvature Cancellations, Young Scaling, and Projection Jacobian

Proves `prop_3_1_riemann_bianchi_codazzi_cancellation_proved`
(Section 3.3 Proposition 3.1 and Section 3.4 Proposition 3.2(1)).
-/

public section

open scoped BigOperators

namespace RiemannianVarifoldRegularity

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hat : ∀ i ∈ t, 0 ≤ b i ∧ b i ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ha' : 0 ≤ b a ∧ b a ≤ 1 := hb a (Finset.mem_insert_self a t)
    have hih := ih hat
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hsum_nn : 0 ≤ ∑ i ∈ t, b i := Finset.sum_nonneg (fun i hi => (hat i hi).1)
    have h1 : (1 - b a) * (1 - ∑ i ∈ t, b i) ≤ (1 - b a) * ∏ i ∈ t, (1 - b i) :=
      mul_le_mul_of_nonneg_left hih (by linarith [ha'.2])
    have h2 : 1 - (b a + ∑ i ∈ t, b i) ≤ (1 - b a) * (1 - ∑ i ∈ t, b i) := by
      have : (1 - b a) * (1 - ∑ i ∈ t, b i) - (1 - (b a + ∑ i ∈ t, b i)) = b a * ∑ i ∈ t, b i := by
        ring
      nlinarith [mul_nonneg ha'.1 hsum_nn]
    exact h2.trans h1

private lemma prod_one_sub_le_prod_sqrt {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    ∏ i ∈ s, (1 - b i) ≤ ∏ i ∈ s, Real.sqrt (1 - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hat : ∀ i ∈ t, 0 ≤ b i ∧ b i ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ha' : 0 ≤ b a ∧ b a ≤ 1 := hb a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ 1 - b a := by linarith [ha'.2]
    have h1 : 1 - b a ≤ 1 := by linarith [ha'.1]
    have hsqa : 1 - b a ≤ Real.sqrt (1 - b a) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hprod_nn : 0 ≤ ∏ i ∈ t, (1 - b i) := Finset.prod_nonneg fun i hi => by linarith [(hat i hi).2]
    exact mul_le_mul hsqa (ih hat) hprod_nn (Real.sqrt_nonneg _)

private lemma prod_sqrt_sq_eq {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) :
    (∏ i ∈ s, Real.sqrt (1 - b i)) ^ 2 = ∏ i ∈ s, (1 - b i) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i hi
  exact Real.sq_sqrt (by linarith [(hb i hi).2])

theorem prop_3_1_riemann_bianchi_codazzi_cancellation_proved :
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
          2 * (∑ i : Fin m, b i) ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ R
    refine ⟨?_, ?_, ?_⟩
    · intro X v₀ z₀
      have hb := R.first_bianchi X v₀ z₀
      have h1 := R.antisymm_12 v₀ z₀ X
      have h2 := R.antisymm_12 z₀ X v₀
      rw [h1, h2] at hb
      have hrel : R.R z₀ v₀ X - R.R X v₀ z₀ = -R.R X z₀ v₀ := by
        calc R.R z₀ v₀ X - R.R X v₀ z₀
            = -(R.R X v₀ z₀ + -R.R z₀ v₀ X + -R.R X z₀ v₀) - R.R X z₀ v₀ := by abel
          _ = -0 - R.R X z₀ v₀ := by rw [hb]
          _ = -R.R X z₀ v₀ := by abel
      calc -(R.R X v₀ z₀ + R.R X z₀ v₀) + R.R z₀ v₀ X
          = (R.R z₀ v₀ X - R.R X v₀ z₀) - R.R X z₀ v₀ := by abel
        _ = -R.R X z₀ v₀ - R.R X z₀ v₀ := by rw [hrel]
        _ = (-2 : ℝ) • R.R X z₀ v₀ := by module
    · intro X z₀ S hS
      let b := stdOrthonormalBasis ℝ E
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
        b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply]
      have hterm : ∀ i, inner ℝ (b i) (S (R.R X z₀ (b i))) =
          ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (R.R X z₀ (b i)) := by
        intro i
        rw [real_inner_comm, hS (R.R X z₀ (b i)) (b i), real_inner_comm]
        conv_lhs => rw [← b.sum_repr' (S (b i))]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_left]
      have hT : ∑ i, inner ℝ (b i) (S (R.R X z₀ (b i))) =
          ∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (R.R X z₀ (b i)) :=
        Finset.sum_congr rfl fun i _ => hterm i
      have hneg :
          (∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (R.R X z₀ (b i))) =
          -(∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (R.R X z₀ (b i))) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hSsym : inner ℝ (b i) (S (b j)) = inner ℝ (b j) (S (b i)) := by
          rw [real_inner_comm, hS (b j) (b i)]
        have hRskew : inner ℝ (b i) (R.R X z₀ (b j)) = -inner ℝ (b j) (R.R X z₀ (b i)) := by
          rw [real_inner_comm, R.antisymm_34 X z₀ (b j) (b i), real_inner_comm]
        rw [hSsym, hRskew]
        ring
      linarith
    · intro ι s e_basis X z₀
      have hterm : ∀ α, inner ℝ (R.R z₀ (e_basis α) X) (e_basis α) =
          inner ℝ (R.R (e_basis α) X (e_basis α)) z₀ := by
        intro α
        calc inner ℝ (R.R z₀ (e_basis α) X) (e_basis α)
            = inner ℝ (R.R X (e_basis α) z₀) (e_basis α) := R.pair_symm z₀ (e_basis α) X (e_basis α)
          _ = inner ℝ (-R.R (e_basis α) X z₀) (e_basis α) := by rw [R.antisymm_12 X (e_basis α) z₀]
          _ = -inner ℝ (R.R (e_basis α) X z₀) (e_basis α) := inner_neg_left _ _
          _ = inner ℝ (R.R (e_basis α) X (e_basis α)) z₀ := by
              rw [R.antisymm_34 (e_basis α) X z₀ (e_basis α), neg_neg]
      have hsum : (∑ α ∈ s, inner ℝ (R.R z₀ (e_basis α) X) (e_basis α)) =
          ∑ α ∈ s, inner ℝ (R.R (e_basis α) X (e_basis α)) z₀ :=
        Finset.sum_congr rfl fun α _ => hterm α
      linarith
  · intro z e lam gamma hz he hzg hzlam
    have hsq_sqrt : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt he
    have hyoung : z * Real.sqrt e ≤ (1 / 2 : ℝ) * (z ^ 2 + e) := by
      have h := sq_nonneg (z - Real.sqrt e)
      nlinarith
    have hgamma_nn : 0 ≤ gamma := hz.trans hzg
    have h1 : z ^ 2 * Real.sqrt e ≤ (1 / 2 : ℝ) * gamma * (z ^ 2 + e) := by
      have hstep1 : z ^ 2 * Real.sqrt e = z * (z * Real.sqrt e) := by ring
      have hstep2 : z * (z * Real.sqrt e) ≤ gamma * (z * Real.sqrt e) :=
        mul_le_mul_of_nonneg_right hzg (mul_nonneg hz (Real.sqrt_nonneg e))
      have hstep3 : gamma * (z * Real.sqrt e) ≤ gamma * ((1 / 2 : ℝ) * (z ^ 2 + e)) :=
        mul_le_mul_of_nonneg_left hyoung hgamma_nn
      linarith
    refine ⟨h1, ?_⟩
    have h2 : (1 / 2 : ℝ) * gamma * (z ^ 2 + e) ≤ gamma * (e + lam) := by
      nlinarith [hgamma_nn, he, hzlam, sq_nonneg z]
    exact h1.trans h2
  · intro m b hb
    have hbern := prod_one_sub_ge_one_sub_sum Finset.univ b (fun i _ => hb i)
    have hsqrt := prod_one_sub_le_prod_sqrt Finset.univ b (fun i _ => hb i)
    refine ⟨by linarith, fun he_le => ?_⟩
    set e : ℝ := ∑ i : Fin m, b i
    set P : ℝ := ∏ i : Fin m, Real.sqrt (1 - b i)
    have he_nn : 0 ≤ e := Finset.sum_nonneg fun i _ => (hb i).1
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    have hP_sq : P ^ 2 = ∏ i : Fin m, (1 - b i) :=
      prod_sqrt_sq_eq Finset.univ b (fun i _ => hb i)
    have hP_sq_ge : 1 - e ≤ P ^ 2 := by linarith
    have hlin_nn : 0 ≤ 1 - e / 2 - e ^ 2 := by nlinarith
    have hlin_sq : (1 - e / 2 - e ^ 2) ^ 2 ≤ 1 - e := by
      have hdiff : (1 - e) - (1 - e / 2 - e ^ 2) ^ 2 = e ^ 2 * (7 / 4 - e - e ^ 2) := by ring
      have hfac : 0 ≤ 7 / 4 - e - e ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg e) hfac]
    have hlin_le_P : 1 - e / 2 - e ^ 2 ≤ P := by
      have hsq_le : (1 - e / 2 - e ^ 2) ^ 2 ≤ P ^ 2 := hlin_sq.trans hP_sq_ge
      nlinarith
    linarith

end RiemannianVarifoldRegularity
