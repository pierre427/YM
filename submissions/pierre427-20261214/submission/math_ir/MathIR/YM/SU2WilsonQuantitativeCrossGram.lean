import MathIR.YM.SU2SideThreePlaquetteProjectionGram

/-! Quantitative two-character tests for the stationary Wilson Gram. -/

set_option autoImplicit false

open MeasureTheory
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2WilsonConjugatedMarkEquation
open MathIR.YM.SU2NonAbelianHigherValencePolymer (abs_su2MatChar_le)
open MathIR.YM.SU2SideThreePlaquetteProjectionGram
open MathIR.YM.SU2WeylCharacter (wilsonCharRatio)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (l2Inner_sq_le_l2NormSq_mul)

namespace MathIR.YM.SU2WilsonQuantitativeCrossGram

noncomputable section

private theorem pair_cross_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a b p q : BoundedMeasurableObs Ω) :
    (l2Inner μ a p * l2Inner μ b q - l2Inner μ a q * l2Inner μ b p)^2 ≤
      4 * (l2NormSq μ p * l2NormSq μ q) *
        (l2NormSq μ a * l2NormSq μ b - (l2Inner μ a b)^2) := by
  let I := l2Inner μ
  let N := l2NormSq μ
  by_cases ha : N a = 0
  · have hzero (t : BoundedMeasurableObs Ω) : I a t = 0 := by
      have hs := l2Inner_sq_le_l2NormSq_mul μ a t
      change (I a t)^2 ≤ N a * N t at hs
      rw [ha, zero_mul] at hs
      exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))
    change (I a p * I b q - I a q * I b p)^2 ≤
      4 * (N p * N q) * (N a * N b - (I a b)^2)
    rw [hzero p, hzero q, hzero b, ha]
    norm_num
  have ha' : 0 < N a := (l2NormSq_nonneg μ a).lt_of_ne' ha
  let c := I a b / N a
  let d := b - c • a
  have hcross :
      I a p * I b q - I a q * I b p = I a p * I d q - I a q * I d p := by
    dsimp only [I, d]
    simp only [l2Inner_sub_left, l2Inner_smul_left]
    ring
  have hdet : N a * N d = N a * N b - (I a b)^2 := by
    dsimp only [N, d, I, c]
    rw [← l2Inner_self_eq_l2NormSq μ (b - (l2Inner μ a b / l2NormSq μ a) • a)]
    simp only [l2Inner_sub_left, l2Inner_sub_right, l2Inner_smul_left, l2Inner_smul_right]
    rw [l2Inner_comm μ b a, l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq]
    field_simp [show l2NormSq μ a ≠ 0 from ha]
    ring
  have hcs (s t : BoundedMeasurableObs Ω) : (I s t)^2 ≤ N s * N t :=
    l2Inner_sq_le_l2NormSq_mul μ s t
  have hn (s : BoundedMeasurableObs Ω) : 0 ≤ N s := l2NormSq_nonneg μ s
  have hl (s t : BoundedMeasurableObs Ω) :
      (I a s * I d t)^2 ≤ (N a * N s) * (N d * N t) := by
    rw [mul_pow]
    exact mul_le_mul (hcs a s) (hcs d t) (sq_nonneg _) (mul_nonneg ha'.le (hn s))
  change (I a p * I b q - I a q * I b p)^2 ≤
    4 * (N p * N q) * (N a * N b - (I a b)^2)
  rw [hcross, ← hdet]
  nlinarith only [hl p q, hl q p, sq_nonneg (I a p * I d q + I a q * I d p)]

variable (S : SpatialSlice) (β : ℝ) (E : PrincipalEigenpair S β)
local notation "Haar" => sliceHaar S
local notation "Obs" => BoundedMeasurableObs (SpatialConfig S)

/-- Real Haar test after dividing out the spatial half weight. -/
def inverseHalfWeightTest (χ : Obs) : Obs := spatialWeight S (-(β / 2)) * χ

/-- Normalization multiplier of the actual conjugated ground. -/
def conjugatedScale : ℝ := (∫ U, groundSeed S β E U ∂Haar)⁻¹

private theorem ground_moment_eq_pairing (f χ : Obs) :
    (∫ U, meanOneGround S β E U * f U * χ U ∂Haar) =
      conjugatedScale S β E * l2Inner Haar (E.ψ0 * f) (inverseHalfWeightTest S β χ) := by
  rw [conjugatedScale, l2Inner, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change ((∫ V, groundSeed S β E V ∂Haar)⁻¹ * (spatialWeight S (-(β / 2)) U * E.ψ0 U)) *
    f U * χ U = (∫ V, groundSeed S β E V ∂Haar)⁻¹ *
      ((E.ψ0 U * f U) * (spatialWeight S (-(β / 2)) U * χ U))
  ring

/-- Two exact Wilson kinetic characters bound the stationary lag-0 Gram
through squared Haar norms of their inverse-spatial-half-weight tests. -/
theorem kinetic_cross_sq_le_stationary_gram_zero (f χ₁ χ₂ : Obs) (a₁ a₂ : ℝ)
    (hχ₁ : ∀ V, (∫ U, kineticDensity S β V U * χ₁ U ∂Haar) = a₁ * χ₁ V)
    (hχ₂ : ∀ V, (∫ U, kineticDensity S β V U * χ₂ U ∂Haar) = a₂ * χ₂ V) :
    let u (χ : Obs) := ∫ U, meanOneGround S β E U * f U * χ U ∂Haar
    let v (χ : Obs) := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U * χ U ∂Haar
    let C := canonCorr E (E.ψ0 * f)
    (a₂ * v χ₂ * u χ₁ - a₁ * v χ₁ * u χ₂)^2 ≤
      4 * (normalizedGroundValue S β E * (conjugatedScale S β E)^2)^2 *
        (l2NormSq Haar (inverseHalfWeightTest S β χ₁) *
          l2NormSq Haar (inverseHalfWeightTest S β χ₂)) * (C 0 * C 2 - (C 1)^2) := by
  dsimp only
  let p := inverseHalfWeightTest S β χ₁
  let q := inverseHalfWeightTest S β χ₂
  let x := E.ψ0 * f
  let y := E.ψ0 * doobMarkovOp E f
  let r := normalizedGroundValue S β E
  let c := conjugatedScale S β E
  have h₁ := (conjugated_doob_mark_moment S β E f χ₁ a₁ hχ₁).symm
  have h₂ := (conjugated_doob_mark_moment S β E f χ₂ a₂ hχ₂).symm
  rw [h₁, h₂, ground_moment_eq_pairing, ground_moment_eq_pairing,
    ground_moment_eq_pairing, ground_moment_eq_pairing]
  change ((r * (c * l2Inner Haar y q)) * (c * l2Inner Haar x p) -
    (r * (c * l2Inner Haar y p)) * (c * l2Inner Haar x q))^2 ≤ _
  rw [show ((r * (c * l2Inner Haar y q)) * (c * l2Inner Haar x p) -
    (r * (c * l2Inner Haar y p)) * (c * l2Inner Haar x q))^2 =
    (r * c^2)^2 * (l2Inner Haar x p * l2Inner Haar y q -
      l2Inner Haar x q * l2Inner Haar y p)^2 by ring]
  have h0 : l2NormSq Haar x = canonCorr E x 0 := by
    change l2NormSq Haar (E.ψ0 * f) = canonCorr E (E.ψ0 * f) 0
    rw [canonCorr_groundState_eq_doob, Function.iterate_zero, id_eq,
      ← doobUnitary_inner, l2Inner_self_eq_l2NormSq]
  have h1 : l2Inner Haar x y = canonCorr E x 1 := by
    change l2Inner Haar (E.ψ0 * f) (E.ψ0 * doobMarkovOp E f) = canonCorr E (E.ψ0 * f) 1
    rw [canonCorr_groundState_eq_doob, Function.iterate_one, doobUnitary_inner]
  have h2 : l2NormSq Haar y = canonCorr E x 2 := by
    change l2NormSq Haar (E.ψ0 * doobMarkovOp E f) = canonCorr E (E.ψ0 * f) 2
    rw [canonCorr_groundState_eq_doob, show (2 : ℕ) = 1 + 1 by decide,
      Function.iterate_succ_apply', Function.iterate_one, doobMarkovOp_selfAdjoint,
      ← doobUnitary_inner, l2Inner_self_eq_l2NormSq]
  have h := pair_cross_sq_le Haar x y p q
  rw [h0, h1, h2] at h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg (r * c^2))).trans_eq (by
    change (r*c^2)^2 * (4 * (l2NormSq Haar p * l2NormSq Haar q) *
        (canonCorr E x 0 * canonCorr E x 2 - (canonCorr E x 1)^2)) =
      4 * (r*c^2)^2 * (l2NormSq Haar p * l2NormSq Haar q) *
        (canonCorr E x 0 * canonCorr E x 2 - (canonCorr E x 1)^2)
    ring)

private theorem kinetic_moment_sq_le_doob_norm (f χ : Obs) (a : ℝ)
    (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
    let v := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U * χ U ∂Haar
    (a * v)^2 ≤ (normalizedGroundValue S β E * conjugatedScale S β E)^2 *
      l2NormSq Haar (inverseHalfWeightTest S β χ) *
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
  let y := E.ψ0 * doobMarkovOp E f
  let t := inverseHalfWeightTest S β χ
  let r := normalizedGroundValue S β E
  let c := conjugatedScale S β E
  have hn : l2NormSq Haar y = l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
    dsimp only [y]
    rw [← l2Inner_self_eq_l2NormSq, doobUnitary_inner, l2Inner_self_eq_l2NormSq]
  dsimp only
  rw [← conjugated_doob_mark_moment S β E f χ a hχ, ground_moment_eq_pairing]
  change (r * (c * l2Inner Haar y t))^2 ≤ (r*c)^2 * l2NormSq Haar t * _
  calc
    _ = (r*c)^2 * (l2Inner Haar y t)^2 := by ring
    _ ≤ (r*c)^2 * (l2NormSq Haar y * l2NormSq Haar t) :=
      mul_le_mul_of_nonneg_left (l2Inner_sq_le_l2NormSq_mul Haar y t) (sq_nonneg _)
    _ = _ := by rw [hn]; ring

/-- The actual lag-two Gram minor is the squared norm of the once-shifted
best-fit residual, multiplied by the lag-two correlation. -/
theorem stationary_gram_two_eq_shifted_residual (f : Obs)
    (hC : 0 < canonCorr E (E.ψ0 * f) 2) :
    let C := canonCorr E (E.ψ0 * f)
    let P := doobMarkovOp E
    let e := P f - (C 3 / C 2) • f
    C 2 * C 4 - (C 3)^2 = C 2 * l2NormSq (groundStateMeasure E) (P e) := by
  dsimp only
  let C := canonCorr E (E.ψ0 * f)
  let P := doobMarkovOp E
  let μ := groundStateMeasure E
  have h2 : C 2 = l2NormSq μ (P f) := by
    dsimp only [C]
    rw [canonCorr_groundState_eq_doob]
    change l2Inner μ f (P (P f)) = _
    rw [doobMarkovOp_selfAdjoint, l2Inner_self_eq_l2NormSq]
  have h3 : C 3 = l2Inner μ (P f) (P (P f)) := by
    dsimp only [C]
    rw [canonCorr_groundState_eq_doob]
    change l2Inner μ f (P (P (P f))) = _
    rw [doobMarkovOp_selfAdjoint]
  have h4 : C 4 = l2NormSq μ (P (P f)) := by
    dsimp only [C]
    rw [canonCorr_groundState_eq_doob]
    change l2Inner μ f (P (P (P (P f)))) = _
    rw [doobMarkovOp_selfAdjoint, doobMarkovOp_selfAdjoint, l2Inner_self_eq_l2NormSq]
  change C 2 * C 4 - (C 3)^2 =
    C 2 * l2NormSq μ (P (P f - (C 3 / C 2) • f))
  rw [map_sub, map_smul, ← l2Inner_self_eq_l2NormSq]
  simp only [l2Inner_sub_left, l2Inner_sub_right, l2Inner_smul_left, l2Inner_smul_right]
  rw [l2Inner_comm μ (P (P f)) (P f), ← h3,
    l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq, ← h2, ← h4]
  field_simp [show C 2 ≠ 0 from hC.ne']
  ring

/-- A single kinetic eigenfunction gives a lower bound on the actual positive-lag
minor whenever its spatially weighted projection of the lag-two residual is
quantitatively large. The norm on the right is the same inverse half-weight
test as in the lag-zero estimate. -/
theorem kinetic_residual_sq_le_stationary_gram_two (f χ : Obs) (a : ℝ)
    (hC : 0 < canonCorr E (E.ψ0 * f) 2)
    (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
    let C := canonCorr E (E.ψ0 * f)
    let P := doobMarkovOp E
    let e := P f - (C 3 / C 2) • f
    let v := ∫ U, spatialWeight S β U * meanOneGround S β E U * e U * χ U ∂Haar
    C 2 * (a * v)^2 ≤
      (normalizedGroundValue S β E * conjugatedScale S β E)^2 *
        l2NormSq Haar (inverseHalfWeightTest S β χ) * (C 2 * C 4 - (C 3)^2) := by
  dsimp only
  let C := canonCorr E (E.ψ0 * f)
  let P := doobMarkovOp E
  let e := P f - (C 3 / C 2) • f
  have h := kinetic_moment_sq_le_doob_norm S β E e χ a hχ
  rw [stationary_gram_two_eq_shifted_residual S β E f hC]
  calc
    _ ≤ C 2 * ((normalizedGroundValue S β E * conjugatedScale S β E)^2 *
        l2NormSq Haar (inverseHalfWeightTest S β χ) *
        l2NormSq (groundStateMeasure E) (P e)) := mul_le_mul_of_nonneg_left h hC.le
    _ = _ := by ring

/-- The squared multiplier is exactly the Haar norm of the normalized ground
weighted by the full spatial Boltzmann factor. -/
theorem conjugatedScale_sq_eq :
    (conjugatedScale S β E)^2 =
      ∫ U, spatialWeight S β U * (meanOneGround S β E U)^2 ∂Haar := by
  rw [← mul_one ((conjugatedScale S β E)^2), ← E.norm_sq_eq_one]
  change (conjugatedScale S β E)^2 * (∫ U, (E.ψ0 U)^2 ∂Haar) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  have he : Real.exp (β * spatialWilsonAction S U) *
      (Real.exp (-(β / 2) * spatialWilsonAction S U))^2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, show β * spatialWilsonAction S U +
      (-(β / 2) * spatialWilsonAction S U + -(β / 2) * spatialWilsonAction S U) = 0 by ring,
      Real.exp_zero]
  change (conjugatedScale S β E)^2 * (E.ψ0 U)^2 = Real.exp (β * spatialWilsonAction S U) *
    (conjugatedScale S β E * (Real.exp (-(β / 2) * spatialWilsonAction S U) * E.ψ0 U))^2
  linear_combination -((conjugatedScale S β E)^2 * (E.ψ0 U)^2) * he

local notation "mₑ" => (Fintype.card S.Edge : ℝ)
local notation "mₚ" => (Fintype.card S.Plaq : ℝ)

private theorem exp_small_le_three {x : ℝ} (h : x ≤ 1) : Real.exp x ≤ 3 :=
  (Real.exp_le_exp.mpr h).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private theorem coupling_span_bounds (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1) :
    β*mₚ ≤ 1 ∧ 2*β*mₑ ≤ 1 := by
  constructor <;> nlinarith only [hwindow, mul_nonneg hβ (show 0 ≤ mₑ by positivity),
    mul_nonneg hβ (show 0 ≤ mₚ by positivity)]

private theorem spatialWeight_le_three (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1)
    (U : SpatialConfig S) : spatialWeight S β U ≤ 3 := by
  apply exp_small_le_three
  have h := (abs_le.mp (abs_spatialWilsonAction_le S U)).2
  exact (mul_le_mul_of_nonneg_left h hβ).trans (coupling_span_bounds S β hβ hwindow).1

private theorem meanOneGround_le_three (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1)
    (U : SpatialConfig S) : meanOneGround S β E U ≤ 3 := by
  have h := (le_abs_self _).trans (meanOneGround_sub_one_le_kineticError S β E hβ U)
  have he := exp_small_le_three (coupling_span_bounds S β hβ hwindow).2
  unfold kineticError at h
  linarith only [h, he]

private theorem normalizedGroundValue_le_three (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1) :
    normalizedGroundValue S β E ≤ 3 := by
  rw [normalizedGroundValue_eq_integral]
  have hm := (meanOneGround S β E).integrable Haar
  calc
    _ ≤ ∫ U, 3 * meanOneGround S β E U ∂Haar :=
      integral_mono ((spatialWeight S β * meanOneGround S β E).integrable Haar)
        (hm.const_mul 3) fun U => mul_le_mul_of_nonneg_right
          (spatialWeight_le_three S β hβ hwindow U) (meanOneGround_pos S β E U).le
    _ = _ := by rw [integral_const_mul, meanOneGround_integral, mul_one]

private theorem conjugatedScale_sq_le_nine (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1) :
    (conjugatedScale S β E)^2 ≤ 9 := by
  rw [conjugatedScale_sq_eq]
  have hm := (meanOneGround S β E).integrable Haar
  calc
    _ ≤ ∫ U, 9 * meanOneGround S β E U ∂Haar := by
      refine integral_mono ((spatialWeight S β * (meanOneGround S β E).pow 2).integrable Haar)
        (hm.const_mul 9) (fun U => ?_)
      change spatialWeight S β U * (meanOneGround S β E U)^2 ≤
        9 * meanOneGround S β E U
      have hw := spatialWeight_le_three S β hβ hwindow U
      have hh := meanOneGround_le_three S β E hβ hwindow U
      have hp := (meanOneGround_pos S β E U).le
      have hsq : (meanOneGround S β E U)^2 ≤ 3 * meanOneGround S β E U := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hh hp
      exact (mul_le_mul hw hsq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    _ = _ := by rw [integral_const_mul, meanOneGround_integral, mul_one]

/-- An explicit norm bound for a bounded tested character on the same slice. -/
theorem inverseHalfWeightTest_norm_sq_le (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1)
    (χ : Obs) {B : ℝ} (hχ : ∀ U, |χ U| ≤ B) :
    l2NormSq Haar (inverseHalfWeightTest S β χ) ≤ 3 * B^2 := by
  unfold l2NormSq
  have hi : Integrable (fun U => (inverseHalfWeightTest S β χ U)^2) Haar :=
    (BoundedMeasurableObs.pow (inverseHalfWeightTest S β χ) 2).integrable Haar
  refine (integral_mono hi (integrable_const (3 * B^2)) (fun U => ?_)).trans_eq (by simp)
  change (Real.exp (-(β / 2) * spatialWilsonAction S U) * χ U)^2 ≤ 3 * B^2
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  have hlocal : -(β / 2) * spatialWilsonAction S U +
      -(β / 2) * spatialWilsonAction S U ≤ β * mₚ := by
    have hs := (abs_le.mp (abs_spatialWilsonAction_le S U)).1
    nlinarith only [mul_le_mul_of_nonneg_left hs hβ]
  have hs : (χ U)^2 ≤ B^2 := by
    have hb0 := (abs_nonneg _).trans (hχ U)
    nlinarith only [(abs_le.mp (hχ U)).1, (abs_le.mp (hχ U)).2,
      mul_nonneg (show 0 ≤ B - χ U by linarith [(abs_le.mp (hχ U)).2])
        (show 0 ≤ B + χ U by linarith [(abs_le.mp (hχ U)).1])]
  exact mul_le_mul (exp_small_le_three (hlocal.trans
    (coupling_span_bounds S β hβ hwindow).1)) hs (sq_nonneg _) (by norm_num)

private theorem kinetic_test_coefficient_le (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1)
    (χ : Obs) {B : ℝ} (hbound : ∀ U, |χ U| ≤ B) :
    (normalizedGroundValue S β E * conjugatedScale S β E)^2 *
      l2NormSq Haar (inverseHalfWeightTest S β χ) ≤ 243 * B^2 := by
  have hnorm := inverseHalfWeightTest_norm_sq_le S β hβ hwindow χ hbound
  have hr := pow_le_pow_left₀ (normalizedGroundValue_pos S β E).le
    (normalizedGroundValue_le_three S β E hβ hwindow) 2
  have hc := conjugatedScale_sq_le_nine S β E hβ hwindow
  rw [mul_pow]
  calc
    _ ≤ (3 : ℝ)^2 * 9 * (3 * B^2) :=
      mul_le_mul (mul_le_mul hr hc (sq_nonneg _) (by norm_num)) hnorm
        (l2NormSq_nonneg _ _) (by norm_num)
    _ = _ := by ring

/-- The same physical kinetic test also gives a lower estimate for the
lag-two correlation, through the weighted projection of the mark itself. -/
theorem kinetic_mark_sq_le_stationary_corr_two_of_bound
    (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1) (f χ : Obs) (a : ℝ)
    {B : ℝ} (hbound : ∀ U, |χ U| ≤ B)
    (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
    let v := ∫ U, spatialWeight S β U * meanOneGround S β E U * f U * χ U ∂Haar
    (a * v)^2 ≤ 243 * B^2 * canonCorr E (E.ψ0 * f) 2 := by
  dsimp only
  have h := kinetic_moment_sq_le_doob_norm S β E f χ a hχ
  have hnorm : canonCorr E (E.ψ0 * f) 2 =
      l2NormSq (groundStateMeasure E) (doobMarkovOp E f) := by
    rw [canonCorr_groundState_eq_doob]
    change l2Inner (groundStateMeasure E) f (doobMarkovOp E (doobMarkovOp E f)) = _
    rw [doobMarkovOp_selfAdjoint, l2Inner_self_eq_l2NormSq]
  rw [hnorm]
  exact h.trans (mul_le_mul_of_nonneg_right
    (kinetic_test_coefficient_le S β E hβ hwindow χ hbound) (l2NormSq_nonneg _ _))

/-- On the explicit small-coupling window, the lag-two test coefficient is
bounded solely by the supremum bound on the tested kinetic eigenfunction. -/
theorem kinetic_residual_sq_le_stationary_gram_two_of_bound
    (hβ : 0 ≤ β) (hwindow : β * (2*mₑ+mₚ) ≤ 1) (f χ : Obs) (a : ℝ)
    (hC : 0 < canonCorr E (E.ψ0 * f) 2) {B : ℝ} (hbound : ∀ U, |χ U| ≤ B)
    (hχ : ∀ V, (∫ U, kineticDensity S β V U * χ U ∂Haar) = a * χ V) :
    let C := canonCorr E (E.ψ0 * f)
    let P := doobMarkovOp E
    let e := P f - (C 3 / C 2) • f
    let v := ∫ U, spatialWeight S β U * meanOneGround S β E U * e U * χ U ∂Haar
    C 2 * (a * v)^2 ≤ 243 * B^2 * (C 2 * C 4 - (C 3)^2) := by
  dsimp only
  refine (kinetic_residual_sq_le_stationary_gram_two S β E f χ a hC hχ).trans
    (mul_le_mul_of_nonneg_right (kinetic_test_coefficient_le S β E hβ hwindow χ hbound) ?_)
  rw [stationary_gram_two_eq_shifted_residual S β E f hC]
  exact mul_nonneg hC.le (l2NormSq_nonneg _ _)

private theorem stationary_gram_zero_nonneg (f : Obs) :
    0 ≤ canonCorr E (E.ψ0 * f) 0 * canonCorr E (E.ψ0 * f) 2 -
      (canonCorr E (E.ψ0 * f) 1)^2 := by
  rw [canonCorr_groundState_eq_doob, canonCorr_groundState_eq_doob, canonCorr_groundState_eq_doob,
    Function.iterate_zero, id_eq, show (2 : ℕ) = 1 + 1 by decide,
    Function.iterate_succ_apply', Function.iterate_one,
    doobMarkovOp_selfAdjoint E f (doobMarkovOp E f),
    l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq]
  exact sub_nonneg.mpr (l2Inner_sq_le_l2NormSq_mul (groundStateMeasure E) f (doobMarkovOp E f))

/-- An explicit fixed-volume cross-to-Gram constant for the two genuine
side-three plaquette characters and any bounded mark on their slice. -/
theorem sideThree_kinetic_cross_sq_le_stationary_gram_zero (b : ℝ)
    (e : PrincipalEigenpair (spatialTorus3D 3) b) (hb : 0 ≤ b)
    (hw : b * (2 * (Fintype.card (spatialTorus3D 3).Edge : ℝ) +
      Fintype.card (spatialTorus3D 3).Plaq) ≤ 1)
    (p : (spatialTorus3D 3).Plaq) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D 3))) :
    let T := spatialTorus3D 3
    let u (n : ℕ) := ∫ U, meanOneGround T b e U * f U * plaquetteCharacterObs p n U ∂sliceHaar T
    let v (n : ℕ) := ∫ U, spatialWeight T b U * meanOneGround T b e U * f U *
      plaquetteCharacterObs p n U ∂sliceHaar T
    let C := canonCorr e (e.ψ0 * f)
    (wilsonCharRatio b 2 ^ 4 * v 2 * u 1 - wilsonCharRatio b 1 ^ 4 * v 1 * u 2)^2 ≤
      944784 * (C 0 * C 2 - (C 1)^2) := by
  dsimp only
  let T := spatialTorus3D 3
  let r := normalizedGroundValue T b e
  let c := conjugatedScale T b e
  let N (n : ℕ) := l2NormSq (sliceHaar T) (inverseHalfWeightTest T b (plaquetteCharacterObs p n))
  have hN (n : ℕ) : N n ≤ 3 * ((n : ℝ) + 1)^2 :=
    inverseHalfWeightTest_norm_sq_le T b hb hw (plaquetteCharacterObs p n)
      (fun U => abs_su2MatChar_le n (plaqHolonomy T U p))
  have hN0 (n : ℕ) : 0 ≤ N n := l2NormSq_nonneg _ _
  have hr : r ≤ 3 := normalizedGroundValue_le_three T b e hb hw
  have hc : c^2 ≤ 9 := conjugatedScale_sq_le_nine T b e hb hw
  have hr0 : 0 ≤ r := (normalizedGroundValue_pos T b e).le
  have hrc : r * c^2 ≤ 27 := (mul_le_mul hr hc (sq_nonneg c) (by norm_num)).trans_eq (by norm_num)
  have hrc2 : (r * c^2)^2 ≤ 729 := by
    have hh := mul_le_mul hrc hrc (mul_nonneg hr0 (sq_nonneg c)) (by norm_num)
    nlinarith only [hh]
  have hn : N 1 * N 2 ≤ 324 := by
    have h₁ := hN 1
    have h₂ := hN 2
    norm_num at h₁ h₂
    exact (mul_le_mul h₁ h₂ (hN0 2) (by norm_num)).trans_eq (by norm_num)
  have hpref : 4 * (r * c^2)^2 * (N 1 * N 2) ≤ 944784 := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hrc2 (show (0 : ℝ) ≤ 4 by norm_num))
      hn (mul_nonneg (hN0 1) (hN0 2)) (by norm_num)
    exact hh.trans_eq (by norm_num)
  exact (kinetic_cross_sq_le_stationary_gram_zero T b e f
    (plaquetteCharacterObs p 1) (plaquetteCharacterObs p 2)
    (wilsonCharRatio b 1 ^ 4) (wilsonCharRatio b 2 ^ 4)
    (plaquetteCharacterObs_kinetic b p 1) (plaquetteCharacterObs_kinetic b p 2)).trans
      (mul_le_mul_of_nonneg_right hpref (stationary_gram_zero_nonneg T b e f))

end

end MathIR.YM.SU2WilsonQuantitativeCrossGram

#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.stationary_gram_two_eq_shifted_residual
#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.kinetic_residual_sq_le_stationary_gram_two

#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.kinetic_cross_sq_le_stationary_gram_zero
#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.sideThree_kinetic_cross_sq_le_stationary_gram_zero

#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.kinetic_residual_sq_le_stationary_gram_two_of_bound
#print axioms MathIR.YM.SU2WilsonQuantitativeCrossGram.kinetic_mark_sq_le_stationary_corr_two_of_bound
