-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RiemannianVarifoldRegularity.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof Leaf: Constructive Non-Vacuity & Structural Consistency Witnesses

Proves `nv_individual_varifold_interfaces_proved` and `nv_joint_varifold_interface_proved`
on a concrete smooth flat-sheet regular model (`m = 2, n = 1` in `ℝ³`).
-/

public section

open scoped Topology ENNReal MeasureTheory

namespace RiemannianVarifoldRegularity

noncomputable section

private def regularModelCtx : RiemannianVarifoldContext where
  M := EuclideanSpace ℝ (Fin (2 + 1))
  instEMetric := inferInstance
  instMeas := inferInstance
  instBorel := inferInstance
  m := 2
  n := 1
  hm := by decide
  hn := by decide
  SingV := ∅
  RegV := coordMPlane1 2 1
  SptV := coordMPlane1 2 1
  sing_eq_diff := by simp

private def regularLocalBiLipschitzId (X : Type*) [EMetricSpace X] :
    LocalBiLipschitzEquiv X X where
  toFun := id
  cover := fun _ => Set.univ
  cover_univ := by ext x; simp
  K_lip := fun _ => 1
  K_antilip := fun _ => 1
  hK_antilip := fun _ => one_ne_zero
  lip_on := fun _ => LipschitzWith.id.lipschitzOnWith
  antilip_on := fun _ x _ y _ => by simp

private def regularDimReductionInput : RiemannianDimReductionInput where
  ctx := regularModelCtx
  blowup_dim_reduction := by
    intro s _ hlt
    change ENNReal.ofReal s < dimH (∅ : Set (EuclideanSpace ℝ (Fin (2 + 1)))) at hlt
    rw [dimH_empty] at hlt
    exact absurd hlt (not_lt_zero)

private def regularMultQInput : MultQLocalRegularityInput where
  ctx := regularModelCtx
  IsTypicalMultQPoint := fun p Q => p ∈ coordMPlane1 2 1 ∧ Q = 1
  HasSmoothMultQSheet := fun p _ => p ∈ coordMPlane1 2 1
  sheet_implies_reg := fun _ _ hp => hp
  frequency_bootstrap_dichotomy := fun _ _ hp _ _ => Or.inl hp
  ae_typicality_to_null_sing := fun _ => by
    change μH[(2 : ℝ)] (∅ : Set (EuclideanSpace ℝ (Fin (2 + 1)))) = 0
    simp

private def regularConformalInput : ConformalFStationaryInput where
  baseCtx := regularModelCtx
  confInput := regularDimReductionInput
  same_m := rfl
  same_n := rfl
  equiv := regularLocalBiLipschitzId regularModelCtx.M
  image_sing := by
    change id '' (∅ : Set (EuclideanSpace ℝ (Fin (2 + 1)))) = ∅
    simp

private def regularBrakkeInput : BrakkeTangentFlowInput where
  m := 2
  n := 1
  hm := by decide
  hn := by decide
  SingSlice := fun _ => ∅
  hasGlobalAreaRatioBound := True
  hasLocalBackwardAreaRatioBound := True
  area_ratio_hyp := Or.inl trivial
  self_similar_slices := fun _ _ _ => by simp
  shrinker_slice_reduction := fun _ =>
    ⟨regularConformalInput, rfl, rfl,
      regularLocalBiLipschitzId (EuclideanSpace ℝ (Fin (2 + 1))),
      by
        change id '' (∅ : Set (EuclideanSpace ℝ (Fin (2 + 1)))) = ∅
        simp⟩

private def regularMinMaxInput : MinMaxAndFiniteMetricInput where
  minmaxInput := regularDimReductionInput
  m := 2
  n := 1
  Q := 1
  hm := by decide
  hn := by decide
  hQ := by decide
  JseReq := fun _ _ _ => 6
  jCoeffReq := fun _ _ _ => 0
  finiteRegInput := regularDimReductionInput
  finiteReg_m := rfl
  finiteReg_n := rfl
  finiteMultQInput := regularMultQInput
  finiteMultQ_ctx := rfl
  HasSchauderSheet := fun p _ _ => p ∈ coordMPlane1 2 1
  schauder_upgrade := fun _ _ _ _ _ _ hp => hp

private def regularPipelineInput : Sections4To6PipelineInput where
  ctx := regularModelCtx
  SignedExcessHolds := True
  LocalFitsHold := True
  FlatScalesExist := fun _ => False
  LinearizedMeasuresHold := fun _ => False
  hSignedExcess := trivial
  hLocalFits := fun _ => trivial
  hFlatScales := by
    intro _ s _ hlt
    change ENNReal.ofReal s < dimH (∅ : Set (EuclideanSpace ℝ (Fin (2 + 1)))) at hlt
    rw [dimH_empty] at hlt
    exact absurd hlt (not_lt_zero)
  hLinearized := fun _ _ h => h
  hFermiShiftAndDimReduction := fun _ h => False.elim h

theorem nv_individual_varifold_interfaces_proved :
    Nonempty RiemannianVarifoldContext ∧
    Nonempty RiemannianDimReductionInput ∧
    Nonempty MultQLocalRegularityInput ∧
    Nonempty ConformalFStationaryInput ∧
    Nonempty BrakkeTangentFlowInput ∧
    Nonempty MinMaxAndFiniteMetricInput ∧
    Nonempty Sections4To6PipelineInput :=
  ⟨⟨regularModelCtx⟩, ⟨regularDimReductionInput⟩, ⟨regularMultQInput⟩,
    ⟨regularConformalInput⟩, ⟨regularBrakkeInput⟩, ⟨regularMinMaxInput⟩,
    ⟨regularPipelineInput⟩⟩

theorem nv_joint_varifold_interface_proved :
    ∃ (dr : RiemannianDimReductionInput)
      (mq : MultQLocalRegularityInput)
      (cf : ConformalFStationaryInput)
      (mm : MinMaxAndFiniteMetricInput)
      (pl : Sections4To6PipelineInput),
      mq.ctx = dr.ctx ∧
      cf.baseCtx = dr.ctx ∧
      mm.minmaxInput.ctx = dr.ctx ∧
      pl.ctx = dr.ctx ∧
      dr.ctx.RegV.Nonempty ∧
      16 ≤ JmetOf mm.JseReq mm.jCoeffReq mm.m mm.n mm.Q := by
  refine ⟨regularDimReductionInput, regularMultQInput, regularConformalInput,
    regularMinMaxInput, regularPipelineInput, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨(0 : EuclideanSpace ℝ (Fin (2 + 1))), ?_⟩
    intro j _
    rfl
  · decide

end

end RiemannianVarifoldRegularity
