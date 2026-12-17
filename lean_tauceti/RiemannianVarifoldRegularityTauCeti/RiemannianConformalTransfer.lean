-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smooth Riemannian Manifold Conformal Transfer (Proposition 2.2(3) & Theorem 1.3)

Unconditional `TauCeti` deepening module discharging `LocalBiLipschitzEquiv` directly on genuine
smooth Riemannian manifolds `(M, g)` and `(N, g̃)` with zero compactness, completeness, or global
distortion assumptions:
- `local_hausdorff_transfer`
- `countable_distortion_cover`
- `chart_distance_bound`
- `mdiff_distance_bound`
- `riemannian_transfer`
- `conformal_manifold_singular_bound`
-/

open Bundle Filter Manifold MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Bundle ENNReal Manifold NNReal Topology MeasureTheory

public section
namespace RiemannianVarifoldRegularityTauCeti

/-- Countable-cover local bi-Lipschitz equivalence between extended metric spaces. -/
structure LocalBiLipschitzCover (X Y : Type*) [EMetricSpace X] [EMetricSpace Y] where
  toFun : X → Y
  cover : ℕ → Set X
  cover_univ : (⋃ k : ℕ, cover k) = Set.univ
  K_lip : ℕ → NNReal
  K_antilip : ℕ → NNReal
  hK_antilip : ∀ k, K_antilip k ≠ 0
  lip_on : ∀ k, LipschitzOnWith (K_lip k) toFun (cover k)
  antilip_on : ∀ k, ∀ x ∈ cover k, ∀ y ∈ cover k,
    edist x y ≤ (K_antilip k : ℝ≥0∞) * edist (toFun x) (toFun y)

/-- Local bi-Lipschitz covers preserve Hausdorff dimension and `m`-dimensional nullity. -/
theorem local_hausdorff_transfer {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : LocalBiLipschitzCover X Y) (m : ℕ) (S : Set X) :
    dimH (e.toFun '' S) = dimH S ∧ (μH[(m : ℝ)] (e.toFun '' S) = 0 ↔ μH[(m : ℝ)] S = 0) := by
  let A (k : ℕ) := S ∩ e.cover k
  have hS : S = ⋃ k, A k := by
    unfold A
    rw [← inter_iUnion, e.cover_univ, inter_univ]
  have piece (k : ℕ) :
      dimH (e.toFun '' A k) = dimH (A k) ∧
      (μH[(m : ℝ)] (e.toFun '' A k) = 0 ↔ μH[(m : ℝ)] (A k) = 0) := by
    let g : A k → Y := fun x => e.toFun x
    have hl : LipschitzOnWith (e.K_lip k) e.toFun (A k) :=
      (e.lip_on k).mono inter_subset_right
    have ha : AntilipschitzWith (e.K_antilip k) g :=
      fun x y => e.antilip_on k x x.property.2 y y.property.2
    have hg : g '' univ = e.toFun '' A k := by
      ext y
      constructor
      · rintro ⟨x, _, rfl⟩
        exact ⟨x, x.property, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, mem_univ _, rfl⟩
    have hv : (Subtype.val : A k → X) '' univ = A k := by
      ext y
      exact ⟨by rintro ⟨x, _, rfl⟩; exact x.property,
        fun h => ⟨⟨y, h⟩, mem_univ _, rfl⟩⟩
    have hi : Isometry (Subtype.val : A k → X) := isometry_subtype_coe
    have hd := ha.le_dimH_image univ
    rw [hg, ← hi.dimH_image, hv] at hd
    refine ⟨hl.dimH_image_le.antisymm hd, ?_, ?_⟩
    · intro he
      have hμ := ha.le_hausdorffMeasure_image (Nat.cast_nonneg m) univ
      rw [hg, he, mul_zero, ← hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)), hv] at hμ
      exact le_zero_iff.mp hμ
    · intro he
      exact le_zero_iff.mp ((hl.hausdorffMeasure_image_le (Nat.cast_nonneg m)).trans_eq
        (by rw [he, mul_zero]))
  rw [hS, image_iUnion, dimH_iUnion, dimH_iUnion, measure_iUnion_null_iff, measure_iUnion_null_iff]
  exact ⟨iSup_congr fun k => (piece k).1, forall_congr' fun k => (piece k).2⟩

section Cover

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] [SecondCountableTopology X]

/-- Pointwise local distortion bounds assemble into a countable `LocalBiLipschitzCover`. -/
theorem countable_distortion_cover (f : X → Y)
    (h : ∀ x, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x,
      edist (f x) (f y) ≤ C * edist x y ∧ edist x y ≤ C * edist (f x) (f y)) :
    ∃ e : LocalBiLipschitzCover X Y, e.toFun = f := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  obtain ⟨U, hU⟩ := (hc.insert (∅ : Set X)).exists_eq_range (insert_nonempty _ _)
  obtain ⟨p, hp⟩ := exists_surjective_nat (ℕ × ℕ)
  let K (n : ℕ) : ℝ≥0 := ((p n).2 : ℝ≥0) + 1
  let A (n : ℕ) := {x ∈ U (p n).1 | ∀ y ∈ U (p n).1,
    edist (f x) (f y) ≤ K n * edist x y ∧ edist x y ≤ K n * edist (f x) (f y)}
  have hall : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨C, hC⟩ := h x
    obtain ⟨V, hv, hx, hsub⟩ := hb.mem_nhds_iff.mp hC
    have hV : V ∈ range U := by rw [← hU]; exact mem_insert_of_mem _ hv
    obtain ⟨i, rfl⟩ := hV
    obtain ⟨j, hj⟩ := exists_nat_gt C
    obtain ⟨n, hn⟩ := hp (i, j)
    have hK : (C : ℝ≥0∞) ≤ K n := by
      apply ENNReal.coe_le_coe.mpr
      simpa only [K, hn] using (hj.le.trans (le_add_of_nonneg_right zero_le_one))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    unfold A
    rw [hn]
    refine ⟨hx, fun y hy => ?_⟩
    obtain ⟨h₁, h₂⟩ := hsub hy
    exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩
  refine ⟨⟨f, A, hall, K, K, fun n => ?_, fun n x hx y hy => (hx.2 y hy.1).1,
    fun n x hx y hy => (hx.2 y hy.1).2⟩, rfl⟩
  unfold K
  positivity

end Cover

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- Vector chart distance bound from `TauCeti`'s scalar `MetricBridge` estimate via Hahn--Banach. -/
theorem chart_distance_bound (x : M) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, edist (extChartAt I x x) (extChartAt I x y) ≤ K * edist x y := by
  let D : TangentSpace I x →L[ℝ] E := ContinuousLinearMap.id ℝ E
  refine ⟨2 * ‖D‖₊, ?_⟩
  filter_upwards [TauCeti.Manifold.eventually_enorm_apply_extChartAt_sub_le
    (I := I) x (show (1 : ℝ) < 2 by norm_num)] with y hy
  obtain ⟨ℓ, hnorm, he⟩ := exists_dual_vector'' ℝ (extChartAt I x y - extChartAt I x x)
  have hd : ‖ℓ.comp D‖ ≤ ‖D‖ :=
    (ℓ.opNorm_comp_le D).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)
  have hv : ‖ℓ.comp D‖ₑ ≤ ‖D‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hd
  have ha := hy (ℓ.comp D)
  change ‖ℓ (extChartAt I x y - extChartAt I x x)‖ₑ ≤ _ at ha
  rw [he, RCLike.ofReal_real_eq_id, id_eq, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
    ENNReal.ofReal_ofNat] at ha
  rw [edist_comm, edist_eq_enorm_sub, ← ofReal_norm, ENNReal.coe_mul, ENNReal.coe_ofNat]
  exact ha.trans (by change _ ≤ 2 * ‖D‖ₑ * edist x y; gcongr)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  {N : Type*} [EMetricSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsRiemannianManifold J N]
  [IsContinuousRiemannianBundle F (fun y : N => TangentSpace J y)]

/-- Local intrinsic-distance comparison for any `MDifferentiableAt` map between smooth
Riemannian manifolds. -/
theorem mdiff_distance_bound {f : M → N} {x : M} (hf : MDifferentiableAt I J f x) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, edist (f x) (f y) ≤ K * edist x y := by
  obtain ⟨A, hA⟩ := chart_distance_bound I x
  obtain ⟨B, _, hB⟩ := eventually_riemannianEDist_le_edist_extChartAt J (f x)
  obtain ⟨C, hC⟩ := hf.differentiableWithinAt_writtenInExtChartAt.isBigO_sub.bound
  rw [← map_extChartAt_nhds, Filter.eventually_map] at hC
  refine ⟨B * C.toNNReal * A, ?_⟩
  filter_upwards [hA, hf.continuousAt.eventually hB, hC,
    extChartAt_source_mem_nhds (I := I) x] with y hy hy' hc hsrc
  simp only [writtenInExtChartAt_apply_extChartAt hsrc,
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x), ← dist_eq_norm] at hc
  have mid : edist (extChartAt J (f x) (f x)) (extChartAt J (f x) (f y)) ≤
      C.toNNReal * edist (extChartAt I x x) (extChartAt I x y) := by
    rw [edist_comm, edist_dist, edist_comm, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.toNNReal.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hc.trans (mul_le_mul_of_nonneg_right
      (Real.le_coe_toNNReal C) dist_nonneg))
  rw [IsRiemannianManifold.out (I := J) (f x) (f y), ENNReal.coe_mul, ENNReal.coe_mul,
    mul_assoc, mul_assoc]
  exact hy'.trans (mul_le_mul_right (mid.trans (mul_le_mul_right hy _)) _)

/-- Smooth Riemannian manifold Hausdorff dimension and `m`-nullity transfer (Proposition 2.2(3)):
holds for any `MDifferentiable` map with `MDifferentiable` left inverse between arbitrary
(possibly noncompact, incomplete) smooth Riemannian manifolds. -/
theorem riemannian_transfer [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (f : M → N) (g : N → M) (hleft : Function.LeftInverse g f)
    (hf : MDifferentiable I J f) (hg : MDifferentiable J I g)
    (m : ℕ) (S : Set M) :
    dimH (f '' S) = dimH S ∧ (μH[(m : ℝ)] (f '' S) = 0 ↔ μH[(m : ℝ)] S = 0) := by
  suffices h : ∀ x, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x,
      edist (f x) (f y) ≤ C * edist x y ∧ edist x y ≤ C * edist (f x) (f y) by
    obtain ⟨e, rfl⟩ := countable_distortion_cover f h
    exact local_hausdorff_transfer e m S
  intro x
  obtain ⟨K, hK⟩ := mdiff_distance_bound I J (hf x)
  obtain ⟨L, hL⟩ := mdiff_distance_bound J I (hg (f x))
  refine ⟨max K L, ?_⟩
  filter_upwards [hK, (hf x).continuousAt.eventually hL] with y h₁ h₂
  rw [hleft x, hleft y] at h₂
  exact ⟨h₁.trans (by gcongr; exact le_max_left K L),
    h₂.trans (by gcongr; exact le_max_right K L)⟩

/-- Direct conformal singular-set bound transfer on genuine smooth Riemannian manifolds
(Theorem 1.3): given `dimH (f '' S) ≤ m - 1` on the conformally rescaled smooth manifold `(N, g̃)`,
deduces both `dimH S ≤ m - 1` and `μH[m] S = 0` on `(M, g)` with zero `LocalBiLipschitzEquiv`
assumption. -/
theorem conformal_manifold_singular_bound [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (f : M → N) (g : N → M) (hleft : Function.LeftInverse g f)
    (hf : MDifferentiable I J f) (hg : MDifferentiable J I g)
    (m : ℕ) (hm : 1 ≤ m) (S : Set M)
    (hconf : dimH (f '' S) ≤ ((m - 1 : ℕ) : ℝ≥0∞)) :
    dimH S ≤ ((m - 1 : ℕ) : ℝ≥0∞) ∧ μH[(m : ℝ)] S = 0 := by
  have ⟨hdim_eq, _⟩ := riemannian_transfer I J f g hleft hf hg m S
  have hdim : dimH S ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by rwa [← hdim_eq]
  have hlt : dimH S < ((m : ℝ≥0) : ℝ≥0∞) :=
    hdim.trans_lt (by exact_mod_cast (show m - 1 < m by omega))
  exact ⟨hdim, by simpa using hausdorffMeasure_of_dimH_lt hlt⟩

end Chart

end RiemannianVarifoldRegularityTauCeti
