-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof Leaf: Orthogonal Block Projections, Fermi Polar Bounds, and `S² × ℝ` Witness

Proves `sec_3_block_projection_polar_frame_and_s2_witness_proved`
(Section 3.1--3.2 and Proposition 3.2(1)).
-/

public section

open scoped BigOperators

namespace RiemannianVarifoldRegularity

private lemma orthogonalProjection_sum_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : Submodule ℝ E) [H.HasOrthogonalProjection] (v : E) :
    ((H.orthogonalProjectionOnto v : H) : E) + ((Hᗮ.orthogonalProjectionOnto v : Hᗮ) : E) = v := by
  have h := H.starProjection_add_starProjection_orthogonal v
  rwa [Submodule.starProjection_apply, Submodule.starProjection_apply] at h

private noncomputable def combineOrthonormalBases {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (H : Submodule ℝ E) (b₁ : OrthonormalBasis ι₁ ℝ H) (b₂ : OrthonormalBasis ι₂ ℝ Hᗮ) :
    OrthonormalBasis (ι₁ ⊕ ι₂) ℝ E :=
  OrthonormalBasis.mkOfOrthogonalEqBot
    (v := Sum.elim (fun i => (b₁ i : E)) (fun j => (b₂ j : E)))
    (by
      refine ⟨?_, ?_⟩
      · rintro (i | j)
        · exact b₁.orthonormal.1 i
        · exact b₂.orthonormal.1 j
      · rintro (i | j) (i' | j') hne
        · have hij : i ≠ i' := fun h => hne (congrArg Sum.inl h)
          exact b₁.orthonormal.2 hij
        · exact (b₂ j').2 _ (b₁ i).2
        · rw [real_inner_comm]
          exact (b₂ j).2 _ (b₁ i').2
        · have hij : j ≠ j' := fun h => hne (congrArg Sum.inr h)
          exact b₂.orthonormal.2 hij)
    (by
      rw [eq_bot_iff]
      intro x hx
      have hH : H.orthogonalProjectionOnto x = 0 := by
        rw [← b₁.sum_repr' (H.orthogonalProjectionOnto x)]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : inner ℝ (b₁ i : E) x = 0 := hx _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        have h1 : inner ℝ (b₁ i) (H.orthogonalProjectionOnto x) = 0 := by
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
          exact h0
        rw [h1, zero_smul]
      have hV : Hᗮ.orthogonalProjectionOnto x = 0 := by
        rw [← b₂.sum_repr' (Hᗮ.orthogonalProjectionOnto x)]
        refine Finset.sum_eq_zero fun j _ => ?_
        have h0 : inner ℝ (b₂ j : E) x = 0 := hx _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        have h1 : inner ℝ (b₂ j) (Hᗮ.orthogonalProjectionOnto x) = 0 := by
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
          exact h0
        rw [h1, zero_smul]
      have hsum := orthogonalProjection_sum_self H x
      rw [hH, hV] at hsum
      simp only [Submodule.coe_zero, add_zero] at hsum
      exact hsum.symm)

private lemma combineOrthonormalBases_inl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (H : Submodule ℝ E) (b₁ : OrthonormalBasis ι₁ ℝ H) (b₂ : OrthonormalBasis ι₂ ℝ Hᗮ)
    (i : ι₁) : combineOrthonormalBases H b₁ b₂ (Sum.inl i) = (b₁ i : E) := by
  exact congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) (Sum.inl i)

private lemma combineOrthonormalBases_inr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (H : Submodule ℝ E) (b₁ : OrthonormalBasis ι₁ ℝ H) (b₂ : OrthonormalBasis ι₂ ℝ Hᗮ)
    (j : ι₂) : combineOrthonormalBases H b₁ b₂ (Sum.inr j) = (b₂ j : E) := by
  exact congrFun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk _ _) (Sum.inr j)

private lemma trace_ge_inner_of_nonneg_selfAdjoint {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] V) (hnn : ∀ x : V, 0 ≤ inner ℝ (A x) x) (u : V) (hu : ‖u‖ = 1) :
    inner ℝ (A u) u ≤ LinearMap.trace ℝ V A := by
  let L : Submodule ℝ V := Submodule.span ℝ ({u} : Set V)
  let bL : OrthonormalBasis (Fin 1) ℝ L :=
    OrthonormalBasis.mkOfOrthogonalEqBot
      (v := fun _ : Fin 1 => (⟨u, Submodule.mem_span_singleton_self u⟩ : L))
      (by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i; fin_cases j
        simp [hu])
      (by
        rw [eq_bot_iff]
        rintro ⟨x, hx⟩ hxp
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        have h0 : inner ℝ (⟨u, Submodule.mem_span_singleton_self u⟩ : L)
            ⟨c • u, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ = 0 :=
          hxp _ (Submodule.subset_span ⟨0, rfl⟩)
        change inner ℝ u (c • u) = 0 at h0
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h0
        have hc : c = 0 := by linarith
        subst hc
        simp)
  let bPerp := stdOrthonormalBasis ℝ Lᗮ
  let e := combineOrthonormalBases L bL bPerp
  have htr : LinearMap.trace ℝ V A =
      ∑ i : Fin 1 ⊕ Fin (Module.finrank ℝ Lᗮ), inner ℝ (e i) (A (e i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis,
      e.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [htr, Fintype.sum_sum_type, Fin.sum_univ_one]
  have hfirst : inner ℝ (e (Sum.inl 0)) (A (e (Sum.inl 0))) = inner ℝ (A u) u := by
    rw [combineOrthonormalBases_inl]
    have hb0 : (bL 0 : V) = u := by simp [bL]
    rw [hb0, real_inner_comm]
  have hrest : 0 ≤ ∑ j : Fin (Module.finrank ℝ Lᗮ), inner ℝ (e (Sum.inr j)) (A (e (Sum.inr j))) := by
    refine Finset.sum_nonneg fun j _ => ?_
    rw [real_inner_comm]
    exact hnn _
  linarith

private lemma trace_split_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : Submodule ℝ E) (A : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E A =
      LinearMap.trace ℝ H (H.orthogonalProjectionOnto.toLinearMap.comp (A.comp H.subtype)) +
      LinearMap.trace ℝ Hᗮ (Hᗮ.orthogonalProjectionOnto.toLinearMap.comp (A.comp Hᗮ.subtype)) := by
  let bH := stdOrthonormalBasis ℝ H
  let bV := stdOrthonormalBasis ℝ Hᗮ
  let e := combineOrthonormalBases H bH bV
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis,
    LinearMap.trace_eq_matrix_trace ℝ bH.toBasis,
    LinearMap.trace_eq_matrix_trace ℝ bV.toBasis,
    Matrix.trace, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    e.coe_toBasis, bH.coe_toBasis, bV.coe_toBasis,
    e.coe_toBasis_repr_apply, bH.coe_toBasis_repr_apply, bV.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply]
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [combineOrthonormalBases_inl]
    change inner ℝ ((bH i : H) : E) (A (bH i : E)) =
      inner ℝ (bH i) (H.orthogonalProjectionOnto (A (bH i : E)))
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [combineOrthonormalBases_inr]
    change inner ℝ ((bV j : Hᗮ) : E) (A (bV j : E)) =
      inner ℝ (bV j) (Hᗮ.orthogonalProjectionOnto (A (bV j : E)))
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

private lemma trace_orthogonalProjection_eq_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : Submodule ℝ E) :
    LinearMap.trace ℝ E (T.subtype.comp T.orthogonalProjectionOnto.toLinearMap) =
      (Module.finrank ℝ T : ℝ) := by
  let bT := stdOrthonormalBasis ℝ T
  let bTp := stdOrthonormalBasis ℝ Tᗮ
  let e := combineOrthonormalBases T bT bTp
  rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis,
    e.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
    Fintype.sum_sum_type]
  have h1 : ∑ i : Fin (Module.finrank ℝ T),
      inner ℝ (e (Sum.inl i)) (T.subtype (T.orthogonalProjectionOnto.toLinearMap (e (Sum.inl i)))) =
      (Module.finrank ℝ T : ℝ) := by
    have hterm : ∀ i : Fin (Module.finrank ℝ T),
        inner ℝ (e (Sum.inl i)) (T.subtype (T.orthogonalProjectionOnto.toLinearMap (e (Sum.inl i)))) = 1 := by
      intro i
      rw [combineOrthonormalBases_inl]
      change inner ℝ ((bT i : T) : E) ((T.orthogonalProjectionOnto (bT i : E) : T) : E) = 1
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (bT i)]
      change inner ℝ (bT i) (bT i) = 1
      rw [real_inner_self_eq_norm_sq, bT.orthonormal.1 i, one_pow]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  have h2 : ∑ j : Fin (Module.finrank ℝ Tᗮ),
      inner ℝ (e (Sum.inr j)) (T.subtype (T.orthogonalProjectionOnto.toLinearMap (e (Sum.inr j)))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [combineOrthonormalBases_inr]
    change inner ℝ ((bTp j : Tᗮ) : E) ((T.orthogonalProjectionOnto (bTp j : E) : T) : E) = 0
    rw [real_inner_comm]
    exact (bTp j).2 _ (T.orthogonalProjectionOnto (bTp j : E)).2
  rw [h1, h2, add_zero]

private lemma pyth_quarter_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Submodule ℝ E) [H.HasOrthogonalProjection] (v : E)
    (hv : ‖H.orthogonalProjectionOnto v‖ ≤ (1 / 4 : ℝ) * ‖v‖) :
    (15 / 16 : ℝ) * ‖v‖ ^ 2 ≤ ‖Hᗮ.orthogonalProjectionOnto v‖ ^ 2 := by
  have hdecomp := orthogonalProjection_sum_self H v
  have horth : inner ℝ ((H.orthogonalProjectionOnto v : H) : E)
      ((Hᗮ.orthogonalProjectionOnto v : Hᗮ) : E) = 0 :=
    (Hᗮ.orthogonalProjectionOnto v).2 _ (H.orthogonalProjectionOnto v).2
  have hsq : ‖v‖ ^ 2 = ‖H.orthogonalProjectionOnto v‖ ^ 2 + ‖Hᗮ.orthogonalProjectionOnto v‖ ^ 2 := by
    conv_lhs => rw [← hdecomp]
    rw [norm_add_sq_real, horth]
    simp
  have hvsq : ‖H.orthogonalProjectionOnto v‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv 2
  nlinarith

private lemma sin_taylor_nonneg_aux {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.sin u - (u - u ^ 3 / 6) ∧
    Real.sin u - (u - u ^ 3 / 6) ≤ u ^ 5 / 120 := by
  have h0 : ∀ x : ℝ, 0 ≤ 1 - Real.cos x := fun x => by linarith [Real.cos_le_one x]
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x := fun x hx => by
    have hm : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_sin).continuousOn
      · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        exact h0 t
    have := hm (le_refl (0 : ℝ)) hx hx
    simpa using this
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 2 / 2 - 1 + Real.cos x := fun x hx => by
    have hm : MonotoneOn (fun t => t ^ 2 / 2 - 1 + Real.cos t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun s => s ^ 2 / 2 - 1 + Real.cos s) (t - Real.sin t) t := by
          have h := (((hasDerivAt_pow 2 t).div_const 2).sub
            (hasDerivAt_const t (1 : ℝ))).add (Real.hasDerivAt_cos t)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        exact h1 t (interior_subset ht)
    have := hm (le_refl (0 : ℝ)) hx hx
    simpa using this
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x hx => by
    have hm : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun s => Real.sin s - (s - s ^ 3 / 6))
            (t ^ 2 / 2 - 1 + Real.cos t) t := by
          have h := (Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        exact h2 t (interior_subset ht)
    have := hm (le_refl (0 : ℝ)) hx hx
    simpa using this
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 4 / 24 - x ^ 2 / 2 + 1 - Real.cos x := fun x hx => by
    have hm : MonotoneOn (fun t => t ^ 4 / 24 - t ^ 2 / 2 + 1 - Real.cos t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun s => s ^ 4 / 24 - s ^ 2 / 2 + 1 - Real.cos s)
            (Real.sin t - (t - t ^ 3 / 6)) t := by
          have h := ((((hasDerivAt_pow 4 t).div_const 24).sub
            ((hasDerivAt_pow 2 t).div_const 2)).add
            (hasDerivAt_const t (1 : ℝ))).sub (Real.hasDerivAt_cos t)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        exact h3 t (interior_subset ht)
    have := hm (le_refl (0 : ℝ)) hx hx
    simpa using this
  have h5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x ^ 5 / 120 - x ^ 3 / 6 + x - Real.sin x := fun x hx => by
    have hm : MonotoneOn (fun t => t ^ 5 / 120 - t ^ 3 / 6 + t - Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have hd : HasDerivAt (fun s => s ^ 5 / 120 - s ^ 3 / 6 + s - Real.sin s)
            (t ^ 4 / 24 - t ^ 2 / 2 + 1 - Real.cos t) t := by
          have h := ((((hasDerivAt_pow 5 t).div_const 120).sub
            ((hasDerivAt_pow 3 t).div_const 6)).add
            (hasDerivAt_id t)).sub (Real.hasDerivAt_sin t)
          exact h.congr_deriv (by ring)
        rw [hd.deriv]
        exact h4 t (interior_subset ht)
    have := hm (le_refl (0 : ℝ)) hx hx
    simpa using this
  exact ⟨h3 u hu, by linarith [h5 u hu]⟩

private lemma abs_sin_taylor_le (u : ℝ) :
    |Real.sin u - (u - u ^ 3 / 6)| ≤ |u| ^ 5 / 120 := by
  rcases le_or_gt 0 u with hu | hu
  · obtain ⟨hlo, hhi⟩ := sin_taylor_nonneg_aux hu
    rw [abs_of_nonneg hlo, abs_of_nonneg hu]
    exact hhi
  · have hpos : 0 ≤ -u := by linarith
    obtain ⟨hlo, hhi⟩ := sin_taylor_nonneg_aux hpos
    have hEq : Real.sin (-u) - (-u - (-u) ^ 3 / 6) = -(Real.sin u - (u - u ^ 3 / 6)) := by
      rw [Real.sin_neg]
      ring
    rw [hEq] at hlo hhi
    rw [abs_of_nonpos (by linarith), abs_of_neg hu]
    exact hhi

private lemma s2CrossR_inner_formula {t : ℝ} (ht : t ≠ 0) :
    inner ℝ (s2CrossR_J t) (s2CrossR_D t) = (Real.sin t * Real.cos t / t - 1) / 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [s2CrossR_J, s2CrossR_D, WithLp.equiv_symm_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, RCLike.inner_apply, conj_trivial]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [ht, hsq2ne]
  rw [hsq2]
  ring

theorem sec_3_block_projection_polar_frame_and_s2_witness_proved :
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
      inner ℝ (s2CrossR_J t) (s2CrossR_D t) < 0) := by
  refine ⟨?_, fun H _ v hv => pyth_quarter_bound H v hv, ?_, ?_, ?_⟩
  · intro E _ _ _ H T hrank
    let P_H : E →ₗ[ℝ] H := H.orthogonalProjectionOnto.toLinearMap
    let P_V : E →ₗ[ℝ] Hᗮ := Hᗮ.orthogonalProjectionOnto.toLinearMap
    let P_T : E →ₗ[ℝ] E := T.subtype.comp T.orthogonalProjectionOnto.toLinearMap
    let P_hh : H →ₗ[ℝ] H := P_H.comp (P_T.comp H.subtype)
    let P_vh : H →ₗ[ℝ] Hᗮ := P_V.comp (P_T.comp H.subtype)
    let P_hv : Hᗮ →ₗ[ℝ] H := P_H.comp (P_T.comp Hᗮ.subtype)
    let P_vv : Hᗮ →ₗ[ℝ] Hᗮ := P_V.comp (P_T.comp Hᗮ.subtype)
    let B : H →ₗ[ℝ] H := LinearMap.id - P_hh
    let e : ℝ := LinearMap.trace ℝ H B
    have hPT_sym : ∀ x y : E, inner ℝ (P_T x) y = inner ℝ x (P_T y) := fun x y => by
      change inner ℝ ((T.orthogonalProjectionOnto x : T) : E) y =
        inner ℝ x ((T.orthogonalProjectionOnto y : T) : E)
      rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hPT_idem : ∀ x : E, P_T (P_T x) = P_T x := fun x => by
      change ((T.orthogonalProjectionOnto ((T.orthogonalProjectionOnto x : T) : E) : T) : E) =
        ((T.orthogonalProjectionOnto x : T) : E)
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    have hPhh_inner : ∀ a b : H, inner ℝ (P_hh a) b = inner ℝ (P_T a) b := fun a b => by
      change inner ℝ (H.orthogonalProjectionOnto (P_T a)) b = inner ℝ (P_T a) (b : E)
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have hPhh_sym : ∀ a b : H, inner ℝ (P_hh a) b = inner ℝ a (P_hh b) := fun a b => by
      rw [hPhh_inner, hPT_sym, real_inner_comm, ← hPhh_inner, real_inner_comm]
    have hB_sym : ∀ a b : H, inner ℝ (B a) b = inner ℝ a (B b) := fun a b => by
      change inner ℝ (a - P_hh a) b = inner ℝ a (b - P_hh b)
      rw [inner_sub_left, inner_sub_right, hPhh_sym]
    have hPhh_self : ∀ a : H, inner ℝ (P_hh a) a = ‖P_T a‖ ^ 2 := fun a => by
      rw [hPhh_inner]
      have : inner ℝ (P_T a) (a : E) = inner ℝ (P_T (P_T a)) (a : E) := by rw [hPT_idem]
      rw [this, hPT_sym, real_inner_self_eq_norm_sq]
    have hB_bounds : ∀ a : H, 0 ≤ inner ℝ (B a) a ∧ inner ℝ (B a) a ≤ ‖a‖ ^ 2 := by
      intro a
      have hBa : inner ℝ (B a) a = ‖a‖ ^ 2 - ‖P_T a‖ ^ 2 := by
        change inner ℝ (a - P_hh a) a = ‖a‖ ^ 2 - ‖P_T a‖ ^ 2
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hPhh_self]
      have hsq : ‖P_T a‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        have hdecomp := orthogonalProjection_sum_self T (a : E)
        have horth : inner ℝ ((T.orthogonalProjectionOnto (a : E) : T) : E)
            ((Tᗮ.orthogonalProjectionOnto (a : E) : Tᗮ) : E) = 0 :=
          (Tᗮ.orthogonalProjectionOnto (a : E)).2 _ (T.orthogonalProjectionOnto (a : E)).2
        have hpyth : ‖(a : E)‖ ^ 2 = ‖P_T a‖ ^ 2 + ‖(Tᗮ.orthogonalProjectionOnto (a : E) : E)‖ ^ 2 := by
          conv_lhs => rw [← hdecomp]
          rw [norm_add_sq_real, horth]
          change ‖P_T a‖ ^ 2 + 2 * 0 + ‖(Tᗮ.orthogonalProjectionOnto (a : E) : E)‖ ^ 2 = _
          ring
        have ha_norm : ‖(a : E)‖ = ‖a‖ := rfl
        rw [ha_norm] at hpyth
        nlinarith [sq_nonneg ‖(Tᗮ.orthogonalProjectionOnto (a : E) : E)‖]
      exact ⟨by linarith, by nlinarith [sq_nonneg ‖P_T a‖]⟩
    have htr_vv : LinearMap.trace ℝ Hᗮ P_vv = e := by
      have hsplit := trace_split_orthogonal H P_T
      have htrPT := trace_orthogonalProjection_eq_finrank T
      have htrB : LinearMap.trace ℝ H B = (Module.finrank ℝ H : ℝ) - LinearMap.trace ℝ H P_hh := by
        change LinearMap.trace ℝ H (LinearMap.id - P_hh) = _
        rw [map_sub, LinearMap.trace_id]
      change LinearMap.trace ℝ Hᗮ P_vv = LinearMap.trace ℝ H B
      rw [htrB, hrank]
      linarith
    have he_bounds : 0 ≤ e ∧ e ≤ (Module.finrank ℝ H : ℝ) := by
      let bH := stdOrthonormalBasis ℝ H
      have he_sum : e = ∑ i : Fin (Module.finrank ℝ H), inner ℝ (B (bH i)) (bH i) := by
        change LinearMap.trace ℝ H B = _
        rw [LinearMap.trace_eq_matrix_trace ℝ bH.toBasis, Matrix.trace]
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, bH.coe_toBasis,
          bH.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
        refine Finset.sum_congr rfl fun i _ => real_inner_comm _ _
      rw [he_sum]
      refine ⟨Finset.sum_nonneg fun i _ => (hB_bounds (bH i)).1, ?_⟩
      calc ∑ i : Fin (Module.finrank ℝ H), inner ℝ (B (bH i)) (bH i)
          ≤ ∑ i : Fin (Module.finrank ℝ H), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := (hB_bounds (bH i)).2
            rw [bH.orthonormal.1 i, one_pow] at h
            exact h
        _ = (Module.finrank ℝ H : ℝ) := by simp
    have hblock : P_hv.comp P_vh = B - B.comp B := by
      refine LinearMap.ext fun a => ?_
      have hsplit : ((P_hh a : H) : E) + ((P_vh a : Hᗮ) : E) = P_T a :=
        orthogonalProjection_sum_self H (P_T a)
      have hidem : P_hh a = P_hh (P_hh a) + P_hv (P_vh a) := by
        change P_H (P_T a) = P_H (P_T (P_hh a : E)) + P_H (P_T (P_vh a : E))
        rw [← map_add, ← map_add, hsplit, hPT_idem]
      have h1 : P_hv (P_vh a) = P_hh a - P_hh (P_hh a) := eq_sub_of_add_eq' hidem.symm
      change P_hv (P_vh a) = B a - B (B a)
      have hB_exp : B a - B (B a) = P_hh a - P_hh (P_hh a) := by
        change (a - P_hh a) - ((a - P_hh a) - P_hh (a - P_hh a)) = P_hh a - P_hh (P_hh a)
        rw [map_sub]
        abel
      rw [h1, hB_exp]
    have hPvh_norm : ∀ a : H, ‖P_vh a‖ ^ 2 = inner ℝ (B a) a - ‖B a‖ ^ 2 ∧
        ‖P_vh a‖ ^ 2 ≤ inner ℝ (B a) a ∧
        ‖P_vh a‖ ≤ Real.sqrt e * ‖a‖ := by
      intro a
      have hnorm_sq : ‖P_vh a‖ ^ 2 = inner ℝ (B a) a - ‖B a‖ ^ 2 := by
        have h1 : ‖P_vh a‖ ^ 2 = inner ℝ (P_hv (P_vh a)) a := by
          rw [← real_inner_self_eq_norm_sq]
          change inner ℝ (Hᗮ.orthogonalProjectionOnto (P_T a))
              (Hᗮ.orthogonalProjectionOnto (P_T a)) =
            inner ℝ (H.orthogonalProjectionOnto (P_T (Hᗮ.orthogonalProjectionOnto (P_T a) : E))) a
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
            Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hPT_sym, real_inner_comm]
        rw [h1]
        have h2 : P_hv (P_vh a) = B a - B (B a) := LinearMap.congr_fun hblock a
        rw [h2, inner_sub_left, hB_sym (B a) a, real_inner_self_eq_norm_sq]
      have hle_Ba : ‖P_vh a‖ ^ 2 ≤ inner ℝ (B a) a := by linarith [sq_nonneg ‖B a‖]
      refine ⟨hnorm_sq, hle_Ba, ?_⟩
      by_cases ha : a = 0
      · subst ha; simp
      · have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
        let u : H := (1 / ‖a‖) • a
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hanorm), one_div,
            inv_mul_cancel₀ hanorm.ne']
        have htr_ge := trace_ge_inner_of_nonneg_selfAdjoint B (fun x => (hB_bounds x).1) u hu
        have hBu : inner ℝ (B u) u = inner ℝ (B a) a / ‖a‖ ^ 2 := by
          simp only [u, map_smul, real_inner_smul_left, real_inner_smul_right]
          field_simp [hanorm.ne']
        have hBa_le : inner ℝ (B a) a ≤ e * ‖a‖ ^ 2 := by
          have : inner ℝ (B a) a / ‖a‖ ^ 2 ≤ e := hBu ▸ htr_ge
          rwa [div_le_iff₀ (sq_pos_of_pos hanorm)] at this
        have hsq_le : ‖P_vh a‖ ^ 2 ≤ (Real.sqrt e * ‖a‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt he_bounds.1]
          exact hle_Ba.trans hBa_le
        have hrhs_nn : 0 ≤ Real.sqrt e * ‖a‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (P_vh a)]
    have hdefic : ∀ u₀ : E, u₀ ∈ T → ‖u₀‖ = 1 → ‖H.orthogonalProjectionOnto u₀‖ ≤ 1 / 4 →
        (15 / 16 : ℝ) ≤ LinearMap.trace ℝ Hᗮ P_vv := by
      intro u₀ hu₀T hu₀norm hu₀H
      have hV_sq : (15 / 16 : ℝ) ≤ ‖Hᗮ.orthogonalProjectionOnto u₀‖ ^ 2 := by
        have := pyth_quarter_bound H u₀ (by simpa [hu₀norm] using hu₀H)
        simpa [hu₀norm] using this
      let v : Hᗮ := Hᗮ.orthogonalProjectionOnto u₀
      have hv_pos : 0 < ‖v‖ := by
        by_contra h
        push Not at h
        have hv0 : ‖v‖ = 0 := le_antisymm h (norm_nonneg v)
        rw [hv0] at hV_sq
        norm_num at hV_sq
      have hPvv_nn : ∀ w : Hᗮ, 0 ≤ inner ℝ (P_vv w) w := by
        intro w
        change 0 ≤ inner ℝ (Hᗮ.orthogonalProjectionOnto (P_T w)) w
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
        have : inner ℝ (P_T w) (w : E) = inner ℝ (P_T (P_T w)) (w : E) := by rw [hPT_idem]
        rw [this, hPT_sym, real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      have hPvv_v : ‖v‖ ^ 4 ≤ inner ℝ (P_vv v) v := by
        have hinner_eq : inner ℝ (P_vv v) v = ‖P_T (v : E)‖ ^ 2 := by
          change inner ℝ (Hᗮ.orthogonalProjectionOnto (P_T v)) v = ‖P_T (v : E)‖ ^ 2
          rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
          have : inner ℝ (P_T v) (v : E) = inner ℝ (P_T (P_T v)) (v : E) := by rw [hPT_idem]
          rw [this, hPT_sym, real_inner_self_eq_norm_sq]
        rw [hinner_eq]
        have hPTu₀ : P_T u₀ = u₀ := by
          change ((T.orthogonalProjectionOnto u₀ : T) : E) = u₀
          simpa using congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨u₀, hu₀T⟩ : T))
        have hdot : inner ℝ (P_T (v : E)) u₀ = ‖v‖ ^ 2 := by
          rw [hPT_sym, hPTu₀]
          change inner ℝ ((Hᗮ.orthogonalProjectionOnto u₀ : Hᗮ) : E) u₀ = ‖v‖ ^ 2
          rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
            real_inner_self_eq_norm_sq]
        have hcs := abs_real_inner_le_norm (P_T (v : E)) u₀
        rw [hdot, hu₀norm, mul_one, abs_of_nonneg (sq_nonneg ‖v‖)] at hcs
        have hsq := pow_le_pow_left₀ (sq_nonneg ‖v‖) hcs 2
        linarith
      let w : Hᗮ := (1 / ‖v‖) • v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv_pos), one_div,
          inv_mul_cancel₀ hv_pos.ne']
      have htr_ge := trace_ge_inner_of_nonneg_selfAdjoint P_vv hPvv_nn w hw
      have hPvv_w : inner ℝ (P_vv w) w = inner ℝ (P_vv v) v / ‖v‖ ^ 2 := by
        simp only [w, map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hv_pos.ne']
      have hge_vsq : ‖v‖ ^ 2 ≤ inner ℝ (P_vv w) w := by
        rw [hPvv_w, le_div_iff₀ (sq_pos_of_pos hv_pos)]
        linarith
      exact hV_sq.trans (hge_vsq.trans htr_ge)
    exact ⟨hB_sym, hB_bounds, htr_vv, he_bounds.1, he_bounds.2, hblock, hPvh_norm, hdefic⟩
  · intro E _ _ H _ n Etilde horth hspan c
    let v : E := ∑ j : Fin n, c j • Etilde j
    have hv_mem : v ∈ Submodule.span ℝ (Set.range Etilde) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hnorm : ‖v‖ ^ 2 = ∑ j : Fin n, (c j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, horth.1 j]
        ring
      · intro k _ hkj
        rw [horth.2 hkj]
        ring
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hbound := pyth_quarter_bound H v (hspan v hv_mem)
    rw [hnorm] at hbound
    exact hbound
  · intro t ht
    have hinner := s2CrossR_inner_formula ht
    refine ⟨hinner, ?_⟩
    rw [hinner]
    have h2t : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    have hrew : (Real.sin t * Real.cos t / t - 1) / 2 + t ^ 2 / 3 =
        (Real.sin (2 * t) - (2 * t - (2 * t) ^ 3 / 6)) / (4 * t) := by
      rw [h2t]
      field_simp [ht]
      ring
    rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htay := abs_sin_taylor_le (2 * t)
    have htabs : 0 < |t| := abs_pos.mpr ht
    rw [div_le_iff₀ (by positivity)]
    have hpow : |2 * t| ^ 5 = 32 * |t| ^ 5 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow]
      norm_num
    rw [hpow] at htay
    have h4 : t ^ 4 = |t| ^ 4 := by
      have h1 : t ^ 4 = (t ^ 2) ^ 2 := by ring
      have h2 : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      rw [h1, h2, sq_abs]
    rw [h4]
    have h5 : |t| ^ 4 * (4 * |t|) = 4 * |t| ^ 5 := by ring
    nlinarith
  · intro t ht htpi
    rw [s2CrossR_inner_formula ht.ne']
    have h2t : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    have hlt : Real.sin (2 * t) < 2 * t := Real.sin_lt (by linarith)
    have hlt2 : Real.sin t * Real.cos t / t < 1 := by
      rw [div_lt_one ht]
      linarith
    linarith

end RiemannianVarifoldRegularity
