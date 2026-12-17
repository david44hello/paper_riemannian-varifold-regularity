-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core

/-! Dimension, nullity, and sharpness for two intersecting planes. -/

open Filter Topology MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal NNReal

public section
namespace RiemannianVarifoldRegularity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- An open-ball growth bound extends to sets, even when their diameter is zero. -/
theorem mass_le_diameter (μ : Measure X) (s : ℝ≥0) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (growth : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ C * ENNReal.ofReal r ^ (s : ℝ))
    (A : Set X) (hA : ediam A ≠ ∞) :
    μ A ≤ C * ediam A ^ (s : ℝ) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hlim : Tendsto (fun r : ℝ => C * ENNReal.ofReal r ^ (s : ℝ))
      (𝓝[>] (diam A)) (𝓝 (C * ediam A ^ (s : ℝ))) := by
    have hr : Tendsto ENNReal.ofReal (𝓝[>] (diam A)) (𝓝 (ediam A)) := by
      simpa only [diam, ENNReal.ofReal_toReal hA] using
        (ENNReal.continuous_ofReal.continuousAt (x := diam A)).continuousWithinAt
          (s := Ioi (diam A)) |>.tendsto
    exact ((ENNReal.continuous_const_mul hC).tendsto _).comp
      ((ENNReal.continuous_rpow_const.tendsto _).comp hr)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r (hr : diam A < r)
  apply (measure_mono _).trans (growth x r (diam_nonneg.trans_lt hr))
  intro y hy
  exact mem_ball.mpr ((dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr hA) hy hx).trans_lt hr)

variable [BorelSpace X]

/-- No Frostman lemma is assumed. The inverse growth constant normalizes the measure
for the Hausdorff covering comparison. -/
theorem frostman_dim (μ : Measure X) (s : ℝ≥0) (C : ℝ≥0∞) (hC : 0 < C) (hfin : C ≠ ∞)
    (growth : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ C * ENNReal.ofReal r ^ (s : ℝ))
    {Z : Set X} (hmass : μ Z ≠ 0) : (s : ℝ≥0∞) ≤ dimH Z := by
  have h : C⁻¹ • μ ≤ μH[(s : ℝ)] := by
    apply le_hausdorffMeasure _ _ 1 one_pos
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_le_iff hC.ne' hfin]
    exact mass_le_diameter μ s C hfin growth A ((lt_of_le_of_lt hA ENNReal.one_lt_top).ne)
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  have he := le_zero_iff.mp ((h Z).trans_eq hzero)
  rw [Measure.smul_apply, smul_eq_mul] at he
  exact (mul_ne_zero (ENNReal.inv_ne_zero.mpr hfin) hmass) he

theorem frostman_support_dim [SecondCountableTopology X] (μ : Measure X) (s : ℝ≥0)
    (C : ℝ≥0∞) (hC : 0 < C) (hfin : C ≠ ∞) (hnonzero : μ ≠ 0)
    (growth : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ C * ENNReal.ofReal r ^ (s : ℝ)) :
    (s : ℝ≥0∞) ≤ dimH μ.support := by
  apply frostman_dim μ s C hC hfin growth
  rw [measure_of_measure_compl_eq_zero μ.measure_compl_support]
  exact Measure.measure_univ_ne_zero.mpr hnonzero

/-- The coordinate plane obtained by zero extension has the expected Hausdorff
dimension, also in dimension zero. -/
theorem coordinate_dim (k d : ℕ) (hkd : k ≤ d) :
    dimH {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ i.val → x i = 0} = k := by
  let L : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin d => if h : i.val < k then x ⟨i.val,h⟩ else 0)
      map_add' := by
        intro x y
        ext i
        by_cases h : i.val < k <;> simp [h]
      map_smul' := by
        intro r x
        ext i
        by_cases h : i.val < k <;> simp [h] }
  have hL (x : Fin k → ℝ) (i : Fin d) :
      L x i = if h : i.val < k then x ⟨i.val, h⟩ else 0 := rfl
  have hinj : Function.Injective L := by
    intro x y h
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨i.val, i.isLt.trans_le hkd⟩) h
    simpa only [hL, dite_eq_left i.isLt] using hi
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, k ≤ i.val → x i = 0} =
      (fun v : LinearMap.range L => (v : EuclideanSpace ℝ (Fin d))) '' univ := by
    ext x
    change (∀ i, k ≤ (i : Fin d).val → x i = 0) ↔ ∃ y : LinearMap.range L, y ∈ univ ∧ y.val = x
    constructor
    · intro h
      refine ⟨⟨x, ?_⟩, mem_univ _, rfl⟩
      refine ⟨fun i : Fin k => x ⟨i.val, i.isLt.trans_le hkd⟩, ?_⟩
      ext i
      rw [hL]
      split
      · rfl
      · exact (h i (by omega)).symm
    · rintro ⟨⟨y, hy⟩, _, rfl⟩ i hi
      change y i = 0
      obtain ⟨z, rfl⟩ := hy
      rw [hL, dite_eq_right (not_lt.mpr hi)]
  rw [heq, isometry_subtype_coe.dimH_image, Real.dimH_univ_eq_finrank,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

theorem two_plane_sharpness (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    coordMPlane1 m n ≠ coordMPlane2 m n ∧
      dimH (coordMPlane1 m n ∩ coordMPlane2 m n) = ((m - 1 : ℕ) : ℝ≥0∞) := by
  let a : Fin (m+n) := ⟨m-1, by omega⟩
  let b : Fin (m+n) := ⟨m, by omega⟩
  have ha : a.val + 1 = m := by dsimp [a]; omega
  have hb : b.val = m := rfl
  constructor
  · let v : EuclideanSpace ℝ (Fin (m+n)) := EuclideanSpace.single a 1
    have hv : v ∈ coordMPlane1 m n := by
      intro j hj
      have hne : a ≠ j := by rintro rfl; omega
      simp [v, EuclideanSpace.single, hne]
    intro he
    rw [he] at hv
    have h := hv.2 a b ha hb
    have hne : a ≠ b := by intro h; rw [h] at ha; omega
    simp [v, EuclideanSpace.single, hne] at h
  · suffices coordMPlane1 m n ∩ coordMPlane2 m n =
        {x : EuclideanSpace ℝ (Fin (m+n)) | ∀ i : Fin (m+n), m-1 ≤ i.val → x i = 0} by
      rw [this, coordinate_dim _ _ (by omega)]
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      rcases le_or_gt m i.val with h | h
      · exact h₁ i h
      · exact (h₂.2 i b (by omega) hb).trans (h₁ b hb.ge)
    · intro h
      change ∀ i : Fin (m+n), m-1 ≤ i.val → x i = 0 at h
      refine ⟨fun i _ => h i (by omega), fun i _ => h i (by omega), ?_⟩
      intro i j hi hj
      rw [h i (by omega), h j (by omega)]

theorem codim_one_null {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) (S : Set X) (hm : 1 ≤ m) (hd : dimH S ≤ ((m - 1 : ℕ) : ℝ≥0∞)) :
    μH[(m : ℝ)] S = 0 := by
  have h : dimH S < ((m : ℝ≥0) : ℝ≥0∞) :=
    hd.trans_lt (by exact_mod_cast (show m - 1 < m by omega))
  simpa using hausdorffMeasure_of_dimH_lt h

/-- Compare the measures and dimensions separately on each chart. Restricting
the domain to a subtype allows the use of the global inverse estimate without
assuming injectivity or bounded metric distortion on the whole ambient space. -/
theorem local_hausdorff_transfer {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : LocalBiLipschitzEquiv X Y) (m : ℕ) (S : Set X) :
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

/-- Dimension, nullity, the mass-distribution principle, and the sharp example. -/
theorem hausdorff_dimension_frostman_bilipschitz_and_sharpness_proved :
    (∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (m : ℕ) (S : Set X),
      1 ≤ m → dimH S ≤ ((m - 1 : ℕ) : ℝ≥0∞) → μH[(m : ℝ)] S = 0) ∧
    (∀ {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (e : LocalBiLipschitzEquiv X Y) (m : ℕ) (S : Set X),
      dimH (e.toFun '' S) = dimH S ∧ (μH[(m : ℝ)] (e.toFun '' S) = 0 ↔ μH[(m : ℝ)] S = 0)) ∧
    (∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      [SecondCountableTopology X] (σ : MeasureTheory.Measure X) (s : ℝ) (C : ℝ≥0∞),
      0 ≤ s → σ ≠ 0 → 0 < C → C ≠ ∞ →
      (∀ x : X, ∀ r : ℝ, 0 < r → σ (Metric.ball x r) ≤ C * ENNReal.ofReal r ^ s) →
      ENNReal.ofReal s ≤ dimH σ.support) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      coordMPlane1 m n ≠ coordMPlane2 m n ∧
      dimH (coordMPlane1 m n ∩ coordMPlane2 m n) = ((m - 1 : ℕ) : ℝ≥0∞)) := by
  refine ⟨@codim_one_null, @local_hausdorff_transfer, ?_, two_plane_sharpness⟩
  intro X _ _ _ _ σ s C hs hσ hC hfin hg
  have h := frostman_support_dim σ ⟨s, hs⟩ C hC hfin hσ hg
  rwa [ENNReal.ofReal_eq_coe_nnreal hs]

end RiemannianVarifoldRegularity
