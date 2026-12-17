-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth-Manifold Levi-Civita Curvature Cancellations (Proposition 3.1 & Lemma 5.0)

Unconditional `TauCeti` formalization proving the exact curvature cancellations of Section 3.3
(Proposition 3.1) and Section 5.1 (Lemma 5.0 / Jacobi normal Ricci symmetry) directly for ANY
smooth metric-compatible torsion-free covariant derivative `cov` (in particular the Levi-Civita
connection) on ANY smooth Riemannian manifold `(M, I)`:
1. `leviCivita_pair_symmetry`: `⟨R(u, v)w, z⟩ = ⟨R(w, z)u, v⟩` derived from `TauCeti`'s
   `curvatureTensor_antisymm`, `IsMetricCompatible.inner_curvatureTensor_eq_neg`, and
   `curvatureTensor_cyclic_eq_zero`.
2. `smooth_first_bianchi_vertical_variation`: `-(R(X, v₀)z₀ + R(X, z₀)v₀) + R(z₀, v₀)X = -2 • R(X, z₀)v₀`.
3. `smooth_vertical_skew_trace_zero`: `tr(S ∘ R(X, z₀)) = 0` for every self-adjoint `S`.
4. `smooth_cartan_codazzi_jacobi_cancellation`: `-∑_α ⟨R(e_α, X)e_α, z₀⟩ + ∑_α ⟨R(z₀, e_α)X, e_α⟩ = 0`.
5. `smooth_normal_ricci_jacobi_symm`: `∑_α ⟨R(e_α, z)v, e_α⟩ = ∑_α ⟨R(e_α, v)z, e_α⟩`
   (symmetry of the normal Jacobi Ricci operator `Ric^⊥_g` in Lemma 5.0 Eq. (5.2)).
-/

open scoped BigOperators Manifold ContDiff Bundle
open Bundle CovariantDerivative

public section
namespace RiemannianVarifoldRegularityTauCeti

section CurvatureCancellations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)]
  (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Pair symmetry `⟨R(u, v)w, z⟩ = ⟨R(w, z)u, v⟩` of any smooth metric-compatible torsion-free
connection on a smooth Riemannian manifold `(M, I)`, derived from `TauCeti`'s antisymmetry and
First Bianchi theorems. -/
theorem leviCivita_pair_symmetry
    (hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htor : cov.torsion = 0)
    (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (cov.curvatureTensor x u v w) z =
      inner ℝ (cov.curvatureTensor x w z u) v := by
  have h12 : ∀ a b c : TangentSpace I x,
      cov.curvatureTensor x a b c = -cov.curvatureTensor x b a c := fun a b c => by
    have h := cov.curvatureTensor_antisymm x a b
    exact LinearMap.congr_fun h c
  have h34 : ∀ a b c d : TangentSpace I x,
      inner ℝ (cov.curvatureTensor x a b c) d = -inner ℝ (cov.curvatureTensor x a b d) c := by
    intro a b c d
    rw [hmet.inner_curvatureTensor_eq_neg x a b c d, real_inner_comm]
  have hbi : ∀ a b c d : TangentSpace I x,
      inner ℝ (cov.curvatureTensor x a b c) d +
      inner ℝ (cov.curvatureTensor x b c a) d +
      inner ℝ (cov.curvatureTensor x c a b) d = 0 := by
    intro a b c d
    have hb := cov.curvatureTensor_cyclic_eq_zero htor x a b c
    have hi : inner ℝ (cov.curvatureTensor x a b c + cov.curvatureTensor x b c a +
        cov.curvatureTensor x c a b) d = 0 := by
      rw [hb, inner_zero_left]
    simpa only [inner_add_left] using hi
  have b1 := hbi u v w z
  have b2 := hbi v w z u
  have b3 := hbi w z u v
  have b4 := hbi z u v w
  have e1 : inner ℝ (cov.curvatureTensor x v w z) u = -inner ℝ (cov.curvatureTensor x v w u) z :=
    h34 v w z u
  have e2 : inner ℝ (cov.curvatureTensor x w z u) v = inner ℝ (cov.curvatureTensor x w z u) v := rfl
  have e3 : inner ℝ (cov.curvatureTensor x z u v) w = -inner ℝ (cov.curvatureTensor x u z v) w := by
    rw [h12 z u v, inner_neg_left]
  have e4 : inner ℝ (cov.curvatureTensor x w u v) z = -inner ℝ (cov.curvatureTensor x u w v) z := by
    rw [h12 w u v, inner_neg_left]
  have e5 : inner ℝ (cov.curvatureTensor x z v w) u = -inner ℝ (cov.curvatureTensor x v z w) u := by
    rw [h12 z v w, inner_neg_left]
  have e6 : inner ℝ (cov.curvatureTensor x u v w) z = inner ℝ (cov.curvatureTensor x u v w) z := rfl
  have e7 : inner ℝ (cov.curvatureTensor x z u v) w = -inner ℝ (cov.curvatureTensor x z u w) v :=
    h34 z u v w
  have e8 : inner ℝ (cov.curvatureTensor x u z w) v = -inner ℝ (cov.curvatureTensor x z u w) v := by
    rw [h12 u z w, inner_neg_left]
  have e9 : inner ℝ (cov.curvatureTensor x v z u) w = -inner ℝ (cov.curvatureTensor x v z w) u :=
    h34 v z u w
  have e10 : inner ℝ (cov.curvatureTensor x v w u) z = -inner ℝ (cov.curvatureTensor x w v u) z := by
    rw [h12 v w u, inner_neg_left]
  have e11 : inner ℝ (cov.curvatureTensor x u w z) v = -inner ℝ (cov.curvatureTensor x u w v) z :=
    h34 u w z v
  have e12 : inner ℝ (cov.curvatureTensor x z v u) w = -inner ℝ (cov.curvatureTensor x v z u) w := by
    rw [h12 z v u, inner_neg_left]
  have e13 : inner ℝ (cov.curvatureTensor x w v z) u = -inner ℝ (cov.curvatureTensor x v w z) u := by
    rw [h12 w v z, inner_neg_left]
  have e14 : inner ℝ (cov.curvatureTensor x v u w) z = -inner ℝ (cov.curvatureTensor x u v w) z := by
    rw [h12 v u w, inner_neg_left]
  have e15 : inner ℝ (cov.curvatureTensor x z w u) v = -inner ℝ (cov.curvatureTensor x w z u) v := by
    rw [h12 z w u, inner_neg_left]
  have e16 : inner ℝ (cov.curvatureTensor x u v z) w = -inner ℝ (cov.curvatureTensor x u v w) z :=
    h34 u v z w
  have e17 : inner ℝ (cov.curvatureTensor x w z v) u = -inner ℝ (cov.curvatureTensor x w z u) v :=
    h34 w z v u
  have e18 : inner ℝ (cov.curvatureTensor x v z w) u = -inner ℝ (cov.curvatureTensor x z v w) u := by
    rw [h12 v z w, inner_neg_left]
  linarith

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M => TangentSpace I x)] in
/-- Proposition 3.1 (Section 3.3): Exact 3-parameter vertical-variation First-Bianchi identity
for any smooth torsion-free connection on a smooth manifold `(M, I)`. -/
theorem smooth_first_bianchi_vertical_variation
    (htor : cov.torsion = 0)
    (x : M) (X v₀ z₀ : TangentSpace I x) :
    -(cov.curvatureTensor x X v₀ z₀ + cov.curvatureTensor x X z₀ v₀) +
      cov.curvatureTensor x z₀ v₀ X =
      (-2 : ℝ) • cov.curvatureTensor x X z₀ v₀ := by
  have hb := cov.curvatureTensor_cyclic_eq_zero htor x X v₀ z₀
  have h1 : cov.curvatureTensor x v₀ z₀ X = -cov.curvatureTensor x z₀ v₀ X :=
    LinearMap.congr_fun (cov.curvatureTensor_antisymm x v₀ z₀) X
  have h2 : cov.curvatureTensor x z₀ X v₀ = -cov.curvatureTensor x X z₀ v₀ :=
    LinearMap.congr_fun (cov.curvatureTensor_antisymm x z₀ X) v₀
  rw [h1, h2] at hb
  have hrel : cov.curvatureTensor x z₀ v₀ X - cov.curvatureTensor x X v₀ z₀ =
      -cov.curvatureTensor x X z₀ v₀ := by
    calc cov.curvatureTensor x z₀ v₀ X - cov.curvatureTensor x X v₀ z₀
        = -(cov.curvatureTensor x X v₀ z₀ + -cov.curvatureTensor x z₀ v₀ X +
            -cov.curvatureTensor x X z₀ v₀) - cov.curvatureTensor x X z₀ v₀ := by abel
      _ = -0 - cov.curvatureTensor x X z₀ v₀ := by rw [hb]
      _ = -cov.curvatureTensor x X z₀ v₀ := by abel
  calc -(cov.curvatureTensor x X v₀ z₀ + cov.curvatureTensor x X z₀ v₀) +
          cov.curvatureTensor x z₀ v₀ X
      = (cov.curvatureTensor x z₀ v₀ X - cov.curvatureTensor x X v₀ z₀) -
          cov.curvatureTensor x X z₀ v₀ := by abel
    _ = -cov.curvatureTensor x X z₀ v₀ - cov.curvatureTensor x X z₀ v₀ := by rw [hrel]
    _ = (-2 : ℝ) • cov.curvatureTensor x X z₀ v₀ := by module

/-- Proposition 3.1 (Section 3.3): Skew-symmetry of the smooth metric-compatible curvature
endomorphism kills its trace against every self-adjoint operator `S` on `TangentSpace I x`. -/
theorem smooth_vertical_skew_trace_zero
    (hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (x : M) (X z₀ : TangentSpace I x)
    (S : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hS : ∀ v w : TangentSpace I x, inner ℝ (S v) w = inner ℝ v (S w)) :
    LinearMap.trace ℝ (TangentSpace I x) (S.comp (cov.curvatureTensor x X z₀)) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
    b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply]
  have hterm : ∀ i, inner ℝ (b i) (S (cov.curvatureTensor x X z₀ (b i))) =
      ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (cov.curvatureTensor x X z₀ (b i)) := by
    intro i
    rw [real_inner_comm, hS (cov.curvatureTensor x X z₀ (b i)) (b i), real_inner_comm]
    conv_lhs => rw [← b.sum_repr' (S (b i))]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]
  have hT : ∑ i, inner ℝ (b i) (S (cov.curvatureTensor x X z₀ (b i))) =
      ∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (cov.curvatureTensor x X z₀ (b i)) :=
    Finset.sum_congr rfl fun i _ => hterm i
  have hneg :
      (∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (cov.curvatureTensor x X z₀ (b i))) =
      -(∑ i, ∑ j, inner ℝ (b j) (S (b i)) * inner ℝ (b j) (cov.curvatureTensor x X z₀ (b i))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hSsym : inner ℝ (b i) (S (b j)) = inner ℝ (b j) (S (b i)) := by
      rw [real_inner_comm, hS (b j) (b i)]
    have hRskew : inner ℝ (b i) (cov.curvatureTensor x X z₀ (b j)) =
        -inner ℝ (b j) (cov.curvatureTensor x X z₀ (b i)) := by
      rw [real_inner_comm, hmet.inner_curvatureTensor_eq_neg x X z₀ (b j) (b i)]
    rw [hSsym, hRskew]
    ring
  linarith

/-- Proposition 3.1 (Section 3.3): Exact Cartan--Codazzi--Jacobi horizontal trace cancellation
on any smooth Riemannian manifold `(M, I)` with Levi-Civita connection: no linear `O(K |z₀| |X|)`
curvature error survives. -/
theorem smooth_cartan_codazzi_jacobi_cancellation
    (hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htor : cov.torsion = 0)
    (x : M) {ι : Type*} (s : Finset ι) (e_basis : ι → TangentSpace I x)
    (X z₀ : TangentSpace I x) :
    -(∑ α ∈ s, inner ℝ (cov.curvatureTensor x (e_basis α) X (e_basis α)) z₀) +
      (∑ α ∈ s, inner ℝ (cov.curvatureTensor x z₀ (e_basis α) X) (e_basis α)) = 0 := by
  have hterm : ∀ α, inner ℝ (cov.curvatureTensor x z₀ (e_basis α) X) (e_basis α) =
      inner ℝ (cov.curvatureTensor x (e_basis α) X (e_basis α)) z₀ := by
    intro α
    calc inner ℝ (cov.curvatureTensor x z₀ (e_basis α) X) (e_basis α)
        = inner ℝ (cov.curvatureTensor x X (e_basis α) z₀) (e_basis α) :=
          leviCivita_pair_symmetry cov hmet htor x z₀ (e_basis α) X (e_basis α)
      _ = inner ℝ (-cov.curvatureTensor x (e_basis α) X z₀) (e_basis α) := by
          rw [LinearMap.congr_fun (cov.curvatureTensor_antisymm x X (e_basis α)) z₀,
            LinearMap.neg_apply]
      _ = -inner ℝ (cov.curvatureTensor x (e_basis α) X z₀) (e_basis α) := inner_neg_left _ _
      _ = inner ℝ (cov.curvatureTensor x (e_basis α) X (e_basis α)) z₀ := by
          rw [hmet.inner_curvatureTensor_eq_neg x (e_basis α) X z₀ (e_basis α),
            real_inner_comm, neg_neg]
  have hsum : (∑ α ∈ s, inner ℝ (cov.curvatureTensor x z₀ (e_basis α) X) (e_basis α)) =
      ∑ α ∈ s, inner ℝ (cov.curvatureTensor x (e_basis α) X (e_basis α)) z₀ :=
    Finset.sum_congr rfl fun α _ => hterm α
  linarith

/-- Lemma 5.0 & Proposition 5.1 (Section 5.1 Eq. (5.2)): Symmetry of the normal Jacobi Ricci
operator `⟨Ric^⊥_g(z), v⟩ = ∑_α ⟨R(e_α, z)v, e_α⟩` on any smooth Riemannian manifold `(M, I)`. -/
theorem smooth_normal_ricci_jacobi_symm
    (hmet : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x) cov)
    (htor : cov.torsion = 0)
    (x : M) {ι : Type*} (s : Finset ι) (e_basis : ι → TangentSpace I x)
    (z v : TangentSpace I x) :
    ∑ α ∈ s, inner ℝ (cov.curvatureTensor x (e_basis α) z v) (e_basis α) =
      ∑ α ∈ s, inner ℝ (cov.curvatureTensor x (e_basis α) v z) (e_basis α) := by
  refine Finset.sum_congr rfl fun α _ => ?_
  calc inner ℝ (cov.curvatureTensor x (e_basis α) z v) (e_basis α)
      = inner ℝ (cov.curvatureTensor x v (e_basis α) (e_basis α)) z :=
        leviCivita_pair_symmetry cov hmet htor x (e_basis α) z v (e_basis α)
    _ = -inner ℝ (cov.curvatureTensor x (e_basis α) v (e_basis α)) z := by
        rw [LinearMap.congr_fun (cov.curvatureTensor_antisymm x v (e_basis α)) (e_basis α),
          LinearMap.neg_apply, inner_neg_left]
    _ = inner ℝ (cov.curvatureTensor x (e_basis α) v z) (e_basis α) := by
        rw [hmet.inner_curvatureTensor_eq_neg x (e_basis α) v (e_basis α) z,
          real_inner_comm, neg_neg]

end CurvatureCancellations

end RiemannianVarifoldRegularityTauCeti
