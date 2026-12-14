import MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
import MathIR.YM.SU2WilsonConjugatedMarkEquation
import MathIR.YM.BridgeOneCentreEvenInvariance
import MathIR.YM.SU2ElectricFluxSeamBridge
import MathIR.YM.SU2WilsonQuantitativeCrossGram
import MathIR.YM.WilsonStrongCouplingAndOSSpectralBridge
import MathIR.YM.SU2FiberGaugeFixedPoincareBridge

/-! Quadratic kinetic mixing under the global center flip of the Wilson slice. -/

set_option autoImplicit false

open MeasureTheory Filter
open scoped BigOperators
open MathIR.YM.WilsonStrongCouplingAndOSSpectral (abs_exp_sub_taylor_le)
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.CanonicalTwoTimeWindow (canonCorr)
open MathIR.YM.SU2UnitaryTraceChessboardEscape (l2Inner_sq_le_l2NormSq_mul)
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling
open MathIR.YM.SU2WilsonConjugatedMarkEquation
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.SU2ElectricFluxSeam
open MathIR.YM.SU2FiberGaugeFixedPoincare (principalEigenpair_psi0_gauge_invariant)
open MathIR.YM.SU2HaarWeylPushforward (halfReTr)
open MathIR.YM.WilsonTimeMomentCertificate (barePlaquetteDefect centeredBarePlaquetteDefect canonCorr_groundState_eq_doob)
open MathIR.YM.SU2WilsonQuantitativeCrossGram (conjugatedScale conjugatedScale_sq_eq)

namespace MathIR.YM.SU2WilsonCenterEvenQuadratic

noncomputable section

variable (S : SpatialSlice) (β : ℝ)
local notation "Cfg" => SpatialConfig S
local notation "Haar" => sliceHaar S
local notation "Obs" => BoundedMeasurableObs Cfg
local notation "mₑ" => (Fintype.card S.Edge : ℝ)

/-- Simultaneous multiplication of every spatial link by the center element. -/
def globalFlip (U : Cfg) : Cfg := flipOn (fun _ : S.Edge => True) U

/-- Bounded observables in the invariant sector of the global flip. -/
def IsCenterEven (f : Obs) : Prop := ∀ U, f (globalFlip S U) = f U

private theorem globalFlip_plaqEven : PlaqEven S (fun _ => True) := fun _ => ⟨Iff.rfl, Iff.rfl⟩

theorem globalFlip_measurePreserving : MeasurePreserving (globalFlip S) Haar Haar :=
  measurePreserving_flipOn (fun _ : S.Edge => True)

theorem interSliceKinetic_globalFlip_right (U V : Cfg) :
    interSliceKinetic S U (globalFlip S V) = -interSliceKinetic S U V := by
  rw [globalFlip, interSliceKinetic_flipOn_right]
  simp only [if_true, neg_mul, one_mul, Finset.sum_neg_distrib, interSliceKinetic]

theorem spatialWeight_centerEven : IsCenterEven S (spatialWeight S β) := by
  intro U
  change Real.exp (β * spatialWilsonAction S (globalFlip S U)) =
    Real.exp (β * spatialWilsonAction S U)
  rw [globalFlip, spatialWilsonAction_flipOn _ (globalFlip_plaqEven S)]

theorem meanOneGround_centerEven (E : PrincipalEigenpair S β) :
    IsCenterEven S (meanOneGround S β E) := by
  intro U
  change (∫ V, groundSeed S β E V ∂Haar)⁻¹ *
      (spatialWeight S (-(β/2)) (globalFlip S U) * E.ψ0 (globalFlip S U)) =
    (∫ V, groundSeed S β E V ∂Haar)⁻¹ *
      (spatialWeight S (-(β/2)) U * E.ψ0 U)
  rw [spatialWeight_centerEven S (-(β/2)) U, globalFlip,
    psi0_flip_invariant _ (globalFlip_plaqEven S) E U]

private def rawRow (U : Cfg) : Obs :=
  contToObs S ⟨fun V => Real.exp (β * interSliceKinetic S U V),
    Real.continuous_exp.comp (continuous_const.mul (continuous_interSliceKinetic_right S U))⟩

/-- Averaging the actual Wilson row with its flipped endpoint replaces the
exponential by its even part before dividing by the same kinetic normalizer. -/
def evenRawRow (U : Cfg) : Obs :=
  (1 / 2 : ℝ) • (rawRow S β U + flipObs (fun _ : S.Edge => True) (rawRow S β U))

theorem evenRawRow_apply (U V : Cfg) :
    evenRawRow S β U V =
      (Real.exp (β * interSliceKinetic S U V) + Real.exp (-(β * interSliceKinetic S U V))) / 2 := by
  change (1 / 2 : ℝ) * (Real.exp (β * interSliceKinetic S U V) +
    Real.exp (β * interSliceKinetic S U (globalFlip S V))) = _
  rw [interSliceKinetic_globalFlip_right, mul_neg]
  ring

private theorem rawRow_globalFlip_integral (U : Cfg) (f : Obs) (hf : IsCenterEven S f) :
    (∫ V, rawRow S β U (globalFlip S V) * f V ∂Haar) =
      ∫ V, rawRow S β U V * f V ∂Haar := by
  have hmap := globalFlip_measurePreserving S
  have hi : Integrable (fun V => rawRow S β U V * f V) Haar :=
    (rawRow S β U * f).integrable Haar
  have hm := integral_map (μ := Haar) (f := fun V => rawRow S β U V * f V)
    hmap.measurable.aemeasurable (by simpa [hmap.map_eq] using hi.aestronglyMeasurable)
  rw [hmap.map_eq] at hm
  rw [hm]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  change rawRow S β U (globalFlip S V) * f V =
    rawRow S β U (globalFlip S V) * f (globalFlip S V)
  rw [hf V]

private theorem evenRawRow_mul_integral (U : Cfg) (f : Obs) (hf : IsCenterEven S f) :
    (∫ V, evenRawRow S β U V * f V ∂Haar) =
      ∫ V, rawRow S β U V * f V ∂Haar := by
  let g := rawRow S β U
  let g' := flipObs (fun _ : S.Edge => True) g
  have heq (V : Cfg) : evenRawRow S β U V * f V =
      (1 / 2 : ℝ) * (g V * f V + g' V * f V) := by
    change (1 / 2 : ℝ) * (g V + g' V) * f V = _
    ring
  simp_rw [heq]
  have hg : Integrable (fun V => g V * f V) Haar := (g * f).integrable Haar
  have hg' : Integrable (fun V => g' V * f V) Haar := (g' * f).integrable Haar
  rw [integral_const_mul, integral_add hg hg']
  change (1 / 2 : ℝ) * ((∫ V, rawRow S β U V * f V ∂Haar) +
    (∫ V, rawRow S β U (globalFlip S V) * f V ∂Haar)) = _
  rw [rawRow_globalFlip_integral S β U f hf]
  ring

theorem evenRawRow_integral (U : Cfg) : (∫ V, evenRawRow S β U V ∂Haar) = kineticZ S β := by
  have h := evenRawRow_mul_integral S β U (1 : Obs) (fun _ => rfl)
  change (∫ V, evenRawRow S β U V * 1 ∂Haar) =
    ∫ V, Real.exp (β * interSliceKinetic S U V) * 1 ∂Haar at h
  simpa only [mul_one, rawKinetic_integral] using h

private theorem abs_evenRawRow_sub_one (hβ : 0 ≤ β) (hwin : β * mₑ ≤ 1) (U V : Cfg) :
    |evenRawRow S β U V - 1| ≤ (β * mₑ)^2 := by
  let x := β * interSliceKinetic S U V
  have hx : |x| ≤ β * mₑ := by
    dsimp only [x]
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (abs_interSliceKinetic_le S U V) hβ
  have hp := Real.abs_exp_sub_one_sub_id_le (hx.trans hwin)
  have hn := Real.abs_exp_sub_one_sub_id_le (x := -x) (by simpa only [abs_neg] using hx.trans hwin)
  have hs : |x|^2 ≤ (β * mₑ)^2 := pow_le_pow_left₀ (abs_nonneg _) hx _
  rw [evenRawRow_apply, ← show x = β * interSliceKinetic S U V from rfl,
    show (Real.exp x + Real.exp (-x)) / 2 - 1 =
      (Real.exp x - 1 - x + (Real.exp (-x) - 1 - (-x))) / 2 by ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  rw [div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by
    rw [sq_abs] at hs
    nlinarith only [hp, hn, hs])

private theorem one_le_evenRawRow (U V : Cfg) : 1 ≤ evenRawRow S β U V := by
  rw [evenRawRow_apply]
  linarith only [Real.add_one_le_exp (β * interSliceKinetic S U V),
    Real.add_one_le_exp (-(β * interSliceKinetic S U V))]

private theorem one_le_kineticZ (U : Cfg) : 1 ≤ kineticZ S β := by
  rw [← evenRawRow_integral S β U]
  simpa using integral_mono (integrable_const (1 : ℝ)) ((evenRawRow S β U).integrable Haar)
    (one_le_evenRawRow S β U)

private theorem abs_kineticZ_sub_one (hβ : 0 ≤ β) (hwin : β * mₑ ≤ 1) (U : Cfg) :
    |kineticZ S β - 1| ≤ (β * mₑ)^2 := by
  rw [← evenRawRow_integral S β U,
    ← show (∫ _ : Cfg, (1 : ℝ) ∂Haar) = 1 by simp,
    ← integral_sub ((evenRawRow S β U).integrable Haar) (integrable_const (1 : ℝ))]
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono ((evenRawRow S β U - 1).integrable Haar).abs
    (integrable_const ((β * mₑ)^2)) (abs_evenRawRow_sub_one S β hβ hwin U)

private theorem abs_evenDensity_sub_one (hβ : 0 ≤ β) (hwin : β * mₑ ≤ 1) (U V : Cfg) :
    |evenRawRow S β U V / kineticZ S β - 1| ≤ 2 * (β * mₑ)^2 := by
  have hp := kineticZ_pos S β
  rw [show evenRawRow S β U V / kineticZ S β - 1 =
    ((evenRawRow S β U V - 1) - (kineticZ S β - 1)) / kineticZ S β by field_simp; ring,
    abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ (β * mₑ)^2 + (β * mₑ)^2 := (abs_sub _ _).trans
      (add_le_add (abs_evenRawRow_sub_one S β hβ hwin U V)
        (abs_kineticZ_sub_one S β hβ hwin U))
    _ = (2 * (β * mₑ)^2) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_kineticZ S β U) (by positivity)

/-- The physical normalized kinetic row differs from Haar by a quadratic
bound on every globally center-even test, with no regularity assumption. -/
theorem kineticDeviation_centerEven_le (hβ : 0 ≤ β) (hwin : β * mₑ ≤ 1)
    (U : Cfg) (f : Obs) (hf : IsCenterEven S f) :
    |(∫ V, kineticDensity S β U V * f V ∂Haar) - (∫ V, f V ∂Haar)| ≤
      2 * (β * mₑ)^2 * ∫ V, |f V| ∂Haar := by
  let H : Obs := (kineticZ S β)⁻¹ • evenRawRow S β U
  have hH (V : Cfg) : H V = evenRawRow S β U V / kineticZ S β := by
    change (kineticZ S β)⁻¹ * evenRawRow S β U V = _
    rw [div_eq_mul_inv, mul_comm]
  have hk : (∫ V, kineticDensity S β U V * f V ∂Haar) =
      ∫ V, H V * f V ∂Haar := by
    simp_rw [hH, kineticDensity, div_eq_mul_inv, mul_comm _ ((kineticZ S β)⁻¹), mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact (evenRawRow_mul_integral S β U f hf).symm
  have hHF : Integrable (fun V => H V * f V) Haar := (H * f).integrable Haar
  rw [hk, ← integral_sub hHF (f.integrable Haar), ← integral_const_mul]
  change |∫ V, H V * f V - f V ∂Haar| ≤ _
  simp_rw [show ∀ V, H V * f V - f V = (H V - 1) * f V by intro V; ring]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (((H - 1) * f).integrable Haar).abs
    ((f.integrable Haar).abs.const_mul _) (fun V => by
      rw [abs_mul, hH]
      exact mul_le_mul_of_nonneg_right (abs_evenDensity_sub_one S β hβ hwin U V) (abs_nonneg _))

/-- The quadratic part of every kinetic row pairs with this observable exactly
as its Haar mean. The row itself and its normalization use the same Haar law. -/
def HasQuadraticRowCancellation (f : Obs) : Prop :=
  ∀ U : Cfg, (∫ V, (interSliceKinetic S U V)^2 * f V ∂Haar) =
    (∫ V, (interSliceKinetic S U V)^2 ∂Haar) * ∫ V, f V ∂Haar

private theorem abs_evenExp_sub_quadratic (x : ℝ) (hx : |x| ≤ 1) :
    |(Real.exp x + Real.exp (-x)) / 2 - 1 - x^2 / 2| ≤ |x|^4 := by
  have hexp : Real.exp |x| ≤ 3 :=
    (Real.exp_le_exp.mpr hx).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  let p := 1 + x + x^2/2 + x^3/6
  let q := 1 - x + x^2/2 - x^3/6
  have hpeq : (∑ j ∈ Finset.range 4, x^j / (j.factorial : ℝ)) = p := by
    norm_num [Finset.sum_range_succ, Nat.factorial, p]
  have hqeq : (∑ j ∈ Finset.range 4, (-x)^j / (j.factorial : ℝ)) = q := by
    norm_num [Finset.sum_range_succ, Nat.factorial, q]
    ring
  have hpos := abs_exp_sub_taylor_le x 4
  have hneg := abs_exp_sub_taylor_le (-x) 4
  rw [hpeq] at hpos
  rw [hqeq, abs_neg] at hneg
  have h := mul_le_mul_of_nonneg_left hexp (show 0 ≤ |x|^4 / 24 by positivity)
  have hb : |x|^4 / (Nat.factorial 4 : ℝ) * Real.exp |x| ≤ |x|^4 / 8 := by
    norm_num [Nat.factorial]
    linarith only [h]
  have hp := hpos.trans hb
  have hn := hneg.trans hb
  rw [show (Real.exp x + Real.exp (-x)) / 2 - 1 - x^2 / 2 =
    (Real.exp x - p + (Real.exp (-x) - q)) / 2 by dsimp [p, q]; ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ (by norm_num)]
  exact (abs_add_le _ _).trans (by linarith only [hp, hn, pow_nonneg (abs_nonneg x) 4])

/-- The normalized physical kinetic deviation drops to fourth order after
the exact quadratic row moment cancels on the same center-even mark. -/
theorem kineticDeviation_quadraticNeutral_le (hβ : 0 ≤ β) (hwin : β * mₑ ≤ 1)
    (U : Cfg) (f : Obs) (hf : IsCenterEven S f) (hquad : HasQuadraticRowCancellation S f) :
    |(∫ V, kineticDensity S β U V * f V ∂Haar) - (∫ V, f V ∂Haar)| ≤
      2 * (β * mₑ)^4 * ∫ V, |f V| ∂Haar := by
  let K : Obs := contToObs S ⟨interSliceKinetic S U, continuous_interSliceKinetic_right S U⟩
  let Q : Obs := (β^2/2) • K.pow 2
  let A := evenRawRow S β U
  let R : Obs := A - 1 - Q
  let z := kineticZ S β
  let m := ∫ V, f V ∂Haar
  have hr (V : Cfg) : |R V| ≤ (β * mₑ)^4 := by
    have hx : |β * interSliceKinetic S U V| ≤ β * mₑ := by
      rw [abs_mul, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left (abs_interSliceKinetic_le S U V) hβ
    change |evenRawRow S β U V - 1 - β^2/2 * (interSliceKinetic S U V)^2| ≤ _
    rw [evenRawRow_apply, show β^2/2 * (interSliceKinetic S U V)^2 =
      (β * interSliceKinetic S U V)^2 / 2 by ring]
    exact (abs_evenExp_sub_quadratic _ (hx.trans hwin)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hx _)
  have hq : (∫ V, Q V * f V ∂Haar) = (∫ V, Q V ∂Haar) * m := by
    change (∫ V, β^2/2 * (interSliceKinetic S U V)^2 * f V ∂Haar) =
      (∫ V, β^2/2 * (interSliceKinetic S U V)^2 ∂Haar) * m
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul, hquad U, mul_assoc]
  have hrow : (∫ V, A V * f V ∂Haar) - z * m =
      (∫ V, R V * f V ∂Haar) - (∫ V, R V ∂Haar) * m := by
    have hRf : (∫ V, R V * f V ∂Haar) =
        (∫ V, A V * f V ∂Haar) - m - (∫ V, Q V * f V ∂Haar) := by
      have hpoint (V : Cfg) : R V * f V = A V * f V - f V - Q V * f V := by
        change (A V - 1 - Q V) * f V = _
        ring
      have hAf : Integrable (fun V => A V * f V) Haar := (A * f).integrable Haar
      have hQf : Integrable (fun V => Q V * f V) Haar := (Q * f).integrable Haar
      have hs : Integrable (fun V => A V * f V - f V) Haar := hAf.sub (f.integrable Haar)
      simp_rw [hpoint]
      rw [integral_sub hs hQf, integral_sub hAf (f.integrable Haar)]
    have hR : (∫ V, R V ∂Haar) = z - 1 - (∫ V, Q V ∂Haar) := by
      change (∫ V, A V - 1 - Q V ∂Haar) = _
      have hA : Integrable (fun V => A V - 1) Haar :=
        (A.integrable Haar).sub (integrable_const (1 : ℝ))
      rw [integral_sub hA (Q.integrable Haar), integral_sub (A.integrable Haar) (integrable_const (1 : ℝ))]
      simp [A, z, evenRawRow_integral]
    rw [hRf, hR, hq]
    ring
  have hpair : (∫ V, kineticDensity S β U V * f V ∂Haar) =
      z⁻¹ * ∫ V, A V * f V ∂Haar := by
    have hp (V : Cfg) : kineticDensity S β U V * f V =
        z⁻¹ * (rawRow S β U V * f V) := by
      change Real.exp (β * interSliceKinetic S U V) / z * f V =
        z⁻¹ * (Real.exp (β * interSliceKinetic S U V) * f V)
      rw [div_eq_mul_inv]
      ring
    simp_rw [hp]
    rw [integral_const_mul, evenRawRow_mul_integral S β U f hf]
  have hZ : 1 ≤ z := one_le_kineticZ S β U
  have hz0 : 0 < z := kineticZ_pos S β
  have hL : (∫ V, |R V * f V| ∂Haar) ≤ (β * mₑ)^4 * ∫ V, |f V| ∂Haar := by
    rw [← integral_const_mul]
    exact integral_mono ((R * f).integrable Haar).abs ((f.integrable Haar).abs.const_mul _)
      (fun V => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hr V) (abs_nonneg _))
  have hR : |∫ V, R V ∂Haar| ≤ (β * mₑ)^4 :=
    abs_integral_le_integral_abs.trans (by
      simpa using integral_mono (R.integrable Haar).abs (integrable_const _) hr)
  have hm : |m| ≤ ∫ V, |f V| ∂Haar := abs_integral_le_integral_abs
  rw [hpair, show z⁻¹ * (∫ V, A V * f V ∂Haar) - m =
    ((∫ V, A V * f V ∂Haar) - z * m) / z by field_simp,
    hrow, abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
  calc
    _ ≤ |∫ V, R V * f V ∂Haar| + |(∫ V, R V ∂Haar) * m| := abs_sub _ _
    _ ≤ (β * mₑ)^4 * (∫ V, |f V| ∂Haar) + (β * mₑ)^4 * ∫ V, |f V| ∂Haar := by
      rw [abs_mul]
      exact add_le_add (abs_integral_le_integral_abs.trans hL)
        (mul_le_mul hR hm (abs_nonneg _) (pow_nonneg (mul_nonneg hβ (by positivity)) _))
    _ = (2 * (β * mₑ)^4 * ∫ V, |f V| ∂Haar) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)

local notation "mₚ" => (Fintype.card S.Plaq : ℝ)

private def absObs (f : Obs) : Obs where
  toFun U := |f U|
  measurable' := f.measurable'.abs
  bounded' := by
    obtain ⟨B, hB⟩ := f.bounded'
    exact ⟨B, fun U => by change abs (abs (f.toFun U)) ≤ B; rw [abs_abs]; exact hB U⟩

private theorem spatialWeight_small_bounds (hβ : 0 ≤ β) (hwin : β * mₚ ≤ 1) (U : Cfg) :
    1 / 3 ≤ spatialWeight S β U ∧ spatialWeight S β U ≤ 3 := by
  have hA := abs_le.mp (abs_spatialWilsonAction_le S U)
  have hu := (mul_le_mul_of_nonneg_left hA.2 hβ).trans hwin
  have hl : -1 ≤ β * spatialWilsonAction S U := by
    nlinarith only [mul_le_mul_of_nonneg_left hA.1 hβ, hwin]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  change 1 / 3 ≤ Real.exp (β * spatialWilsonAction S U) ∧ _
  constructor
  · calc
      1 / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr he
      _ ≤ _ := Real.exp_le_exp.mpr hl
  · exact (Real.exp_le_exp.mpr hu).trans he

private theorem weightedGroundSq_apply (E : PrincipalEigenpair S β) (U : Cfg) :
    spatialWeight S β U * (meanOneGround S β E U)^2 =
      (conjugatedScale S β E)^2 * (E.ψ0 U)^2 := by
  have he : Real.exp (β * spatialWilsonAction S U) *
      (Real.exp (-(β / 2) * spatialWilsonAction S U))^2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, show β * spatialWilsonAction S U +
      (-(β / 2) * spatialWilsonAction S U + -(β / 2) * spatialWilsonAction S U) = 0 by ring,
      Real.exp_zero]
  change Real.exp (β * spatialWilsonAction S U) *
    (conjugatedScale S β E * (Real.exp (-(β / 2) * spatialWilsonAction S U) * E.ψ0 U))^2 = _
  linear_combination ((conjugatedScale S β E)^2 * (E.ψ0 U)^2) * he

private theorem weightedGroundSq_integral (E : PrincipalEigenpair S β) (f : Obs) :
    (∫ U, spatialWeight S β U * (meanOneGround S β E U)^2 * f U ∂Haar) =
      (conjugatedScale S β E)^2 * ∫ U, f U ∂groundStateMeasure E := by
  simp_rw [weightedGroundSq_apply S β E, mul_assoc]
  rw [integral_const_mul, integral_groundStateMeasure E f]

private theorem doobMarkovOp_abs_le_of_kineticDeviation (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hWsmall : β * mₚ ≤ 1)
    (G D : ℝ) (hsmall : G ≤ 1/2) (hD : 0 ≤ D)
    (hGround : ∀ V, |meanOneGround S β E V - 1| ≤ G)
    (f : Obs) (hmean : (∫ U, f U ∂groundStateMeasure E) = 0)
    (hKernel : ∀ U : Cfg,
      let F := spatialWeight S β * meanOneGround S β E * f
      |(∫ V, kineticDensity S β U V * F V ∂Haar) - (∫ V, F V ∂Haar)| ≤
        D * ∫ V, |F V| ∂Haar)
    (U : Cfg) :
    |doobMarkovOp E f U| ≤ 108 * (D + G) * ∫ V, |f V| ∂groundStateMeasure E := by
  let h := meanOneGround S β E
  let W := spatialWeight S β
  let r := normalizedGroundValue S β E
  let c := conjugatedScale S β E
  let F := W * h * f
  have hW (V : Cfg) : 1 / 3 ≤ W V ∧ W V ≤ 3 := spatialWeight_small_bounds S β hβ hWsmall V
  have hh (V : Cfg) : 1 / 2 ≤ h V ∧ h V ≤ 3 / 2 := by
    have hb := abs_le.mp ((hGround V).trans hsmall)
    constructor <;> linarith only [hb.1, hb.2]
  have hr : 1 / 3 ≤ r := by
    change 1 / 3 ≤ normalizedGroundValue S β E
    rw [normalizedGroundValue_eq_integral]
    calc
      _ = ∫ V, (1 / 3 : ℝ) * h V ∂Haar := by
        rw [integral_const_mul, meanOneGround_integral, mul_one]
      _ ≤ _ := integral_mono ((h.integrable Haar).const_mul (1 / 3))
        ((W * h).integrable Haar) (fun V => mul_le_mul_of_nonneg_right
          (hW V).1 (meanOneGround_pos S β E V).le)
  have hrh : 1 / 6 ≤ r * h U := by
    exact (show (1 / 6 : ℝ) = (1 / 3) * (1 / 2) by norm_num) ▸
      mul_le_mul hr (hh U).1 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans hr)
  have hc : c^2 ≤ 9 := by
    change (conjugatedScale S β E)^2 ≤ 9
    rw [conjugatedScale_sq_eq]
    have hi : Integrable (fun V => W V * (h V)^2) Haar :=
      (W * h.pow 2).integrable Haar
    simpa using integral_mono hi (integrable_const (9 : ℝ)) (fun V => by
      have hh2 := pow_le_pow_left₀ (show 0 ≤ h V from le_of_lt (meanOneGround_pos S β E V))
        (hh V).2 2
      have hmul := mul_le_mul (hW V).2 hh2 (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      change W V * (h V)^2 ≤ 9
      exact hmul.trans (by norm_num))
  have hAbsF : (∫ V, |F V| ∂Haar) ≤ 18 * ∫ V, |f V| ∂groundStateMeasure E := by
    have hi : Integrable (fun V => 2 * (W V * (h V)^2 * |f V|)) Haar :=
      (((W * h.pow 2) * absObs S f).integrable Haar).const_mul (2 : ℝ)
    calc
      _ ≤ ∫ V, 2 * (W V * (h V)^2 * |f V|) ∂Haar :=
        integral_mono (F.integrable Haar).abs hi (fun V => by
          change |W V * h V * f V| ≤ 2 * (W V * (h V)^2 * |f V|)
          have hW0 := (by norm_num : (0 : ℝ) ≤ 1 / 3).trans (hW V).1
          have hh0 := (meanOneGround_pos S β E V).le
          rw [abs_mul, abs_mul, abs_of_nonneg hW0, abs_of_nonneg hh0]
          nlinarith only [mul_nonneg
            (show 0 ≤ 2 * h V - 1 by linarith only [(hh V).1])
            (mul_nonneg (mul_nonneg hW0 hh0) (abs_nonneg (f V)))])
      _ = 2 * (c^2 * ∫ V, |f V| ∂groundStateMeasure E) := by
        rw [integral_const_mul]
        congr 1
        exact weightedGroundSq_integral S β E (absObs S f)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (integral_nonneg fun _ => abs_nonneg _)
  have hFmean : |∫ V, F V ∂Haar| ≤
      G * ∫ V, |F V| ∂Haar := by
    have hzero : (∫ V, h V * F V ∂Haar) = 0 := by
      calc
        _ = ∫ V, W V * (h V)^2 * f V ∂Haar := by
          refine integral_congr_ae (Eventually.of_forall fun V => ?_)
          change h V * (W V * h V * f V) = _
          ring
        _ = 0 := by rw [weightedGroundSq_integral S β E f, hmean, mul_zero]
    have hi : Integrable (fun V => h V * F V) Haar := (h * F).integrable Haar
    have hrew : (∫ V, F V ∂Haar) = ∫ V, (1 - h V) * F V ∂Haar := by
      simp_rw [sub_mul, one_mul]
      rw [integral_sub (F.integrable Haar) hi, hzero, sub_zero]
    rw [hrew, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans ?_
    exact integral_mono (((1 - h) * F).integrable Haar).abs
      ((F.integrable Haar).abs.const_mul _) (fun V => by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hGround V)
          (abs_nonneg _))
  have hmix : |(∫ V, kineticDensity S β U V * F V ∂Haar) - (∫ V, F V ∂Haar)| ≤
      D * ∫ V, |F V| ∂Haar := hKernel U
  rw [show (∫ V, kineticDensity S β U V * F V ∂Haar) = r * h U * doobMarkovOp E f U from
    conjugated_doob_mark S β E f U] at hmix
  have hsum : |r * h U * doobMarkovOp E f U| ≤
      (D + G) *
        ∫ V, |F V| ∂Haar := by
    rw [show r * h U * doobMarkovOp E f U =
      (r * h U * doobMarkovOp E f U - ∫ V, F V ∂Haar) + ∫ V, F V ∂Haar by ring]
    exact (abs_add_le _ _).trans ((add_le_add hmix hFmean).trans_eq (by ring))
  rw [abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 6).trans hrh)] at hsum
  have hcoef : 0 ≤ D + G := add_nonneg hD ((abs_nonneg _).trans (hGround U))
  have htotal := (mul_le_mul_of_nonneg_right hrh (abs_nonneg _)).trans
    (hsum.trans (mul_le_mul_of_nonneg_left hAbsF hcoef))
  nlinarith only [htotal]

private theorem centerEven_weightedGround_mul (E : PrincipalEigenpair S β)
    (f : Obs) (hf : IsCenterEven S f) :
    IsCenterEven S (spatialWeight S β * meanOneGround S β E * f) := by
  intro U
  change spatialWeight S β (globalFlip S U) * meanOneGround S β E (globalFlip S U) *
      f (globalFlip S U) = spatialWeight S β U * meanOneGround S β E U * f U
  rw [spatialWeight_centerEven S β U, meanOneGround_centerEven S β E U, hf U]

private theorem gaugeInvariant_weightedGround_mul (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (f : Obs) (hf : IsGaugeInvariantObs S f) :
    IsGaugeInvariantObs S (spatialWeight S β * meanOneGround S β E * f) := by
  intro g U
  have hW (b : ℝ) : spatialWeight S b (gaugeAct S g U) = spatialWeight S b U := by
    change Real.exp (b * spatialWilsonAction S (gaugeAct S g U)) =
      Real.exp (b * spatialWilsonAction S U)
    rw [spatialWilsonAction_gauge_invariant]
  have hh : meanOneGround S β E (gaugeAct S g U) = meanOneGround S β E U := by
    change (∫ V, groundSeed S β E V ∂Haar)⁻¹ *
      (spatialWeight S (-(β/2)) (gaugeAct S g U) * E.ψ0 (gaugeAct S g U)) =
      (∫ V, groundSeed S β E V ∂Haar)⁻¹ * (spatialWeight S (-(β/2)) U * E.ψ0 U)
    rw [hW, principalEigenpair_psi0_gauge_invariant hβ E g U]
  change spatialWeight S β (gaugeAct S g U) * meanOneGround S β E (gaugeAct S g U) *
      f (gaugeAct S g U) = spatialWeight S β U * meanOneGround S β E U * f U
  rw [hW, hh, hf g U]

private theorem weightedGround_centerEven (E : PrincipalEigenpair S β) :
    IsCenterEven S (spatialWeight S β * meanOneGround S β E) := by
  intro U
  change spatialWeight S β (globalFlip S U) * meanOneGround S β E (globalFlip S U) =
    spatialWeight S β U * meanOneGround S β E U
  rw [spatialWeight_centerEven, meanOneGround_centerEven]

/-- The center-even ground state inherits the same fourth-order kinetic
budget when its weighted ground satisfies the quadratic cancellation. -/
theorem meanOneGround_sub_one_le_quartic (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hKsmall : β * mₑ ≤ 1)
    (hquad : HasQuadraticRowCancellation S (spatialWeight S β * meanOneGround S β E))
    (U : Cfg) : |meanOneGround S β E U - 1| ≤ 2 * (β*mₑ)^4 := by
  let F := spatialWeight S β * meanOneGround S β E
  let r := normalizedGroundValue S β E
  have h := kineticDeviation_quadraticNeutral_le S β hβ hKsmall U F
    (weightedGround_centerEven S β E) hquad
  have hmean : (∫ V, F V ∂Haar) = r := (normalizedGroundValue_eq_integral S β E).symm
  have hpos (V : Cfg) : 0 ≤ F V := mul_nonneg (Real.exp_pos _).le (meanOneGround_pos S β E V).le
  have habs : (∫ V, |F V| ∂Haar) = r := by simpa only [abs_of_nonneg (hpos _)] using hmean
  rw [hmean, habs, show (∫ V, kineticDensity S β U V * F V ∂Haar) =
    r * meanOneGround S β E U from conjugated_groundEquation S β E U,
    show r * meanOneGround S β E U - r = r * (meanOneGround S β E U - 1) by ring,
    abs_mul, abs_of_pos (normalizedGroundValue_pos S β E)] at h
  apply le_of_mul_le_mul_left _ (normalizedGroundValue_pos S β E)
  exact h.trans_eq (by ring)


/-- Centering the weighted ground by the constant one supplies another
power of coupling once the quadratic row moment cancels. -/
theorem meanOneGround_sub_one_le_quintic (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (quad : ∀ g : Obs, IsGaugeInvariantObs S g → HasQuadraticRowCancellation S g)
    (U : Cfg) :
    |meanOneGround S β E U - 1| ≤
      (6*mₑ^4 * (mₚ + weightedGroundQuadraticCoefficient S)) * β^5 := by
  let W := spatialWeight S β
  let h := meanOneGround S β E
  let r := normalizedGroundValue S β E
  let H := W * h
  let J : Obs := H - 1
  let C := weightedGroundQuadraticCoefficient S
  let D : Obs := (kineticZ S β)⁻¹ • rawRow S β U
  have hE := mul_nonneg hβ (show 0 ≤ mₑ by positivity)
  have hP := mul_nonneg hβ (show 0 ≤ mₚ by positivity)
  have hK : β*mₑ ≤ 1 := by nlinarith only [hwin, hE, hP]
  have hWsmall : β*mₚ ≤ 1 := by nlinarith only [hwin, hE]
  have hJe : IsCenterEven S J := by
    intro V
    change H (globalFlip S V) - 1 = H V - 1
    rw [weightedGround_centerEven S β E V]
  have hJg : IsGaugeInvariantObs S J := by
    intro g V
    have hg := gaugeInvariant_weightedGround_mul S β E hβ (1 : Obs) (fun _ _ => rfl) g V
    change H (gaugeAct S g V) * 1 = H V * 1 at hg
    change H (gaugeAct S g V) - 1 = H V - 1
    rw [show H (gaugeAct S g V) = H V by simpa only [mul_one] using hg]
  have hH : (∫ V, H V ∂Haar) = r := (normalizedGroundValue_eq_integral S β E).symm
  have hD (V : Cfg) : D V = kineticDensity S β U V := by
    change (kineticZ S β)⁻¹ * Real.exp (β * interSliceKinetic S U V) = _
    rw [kineticDensity, div_eq_mul_inv, mul_comm]
  have hDJ : (∫ V, kineticDensity S β U V * J V ∂Haar) = r * h U - 1 := by
    have he (V : Cfg) : kineticDensity S β U V * J V = D V * H V - D V := by
      change kineticDensity S β U V * (H V - 1) = _
      rw [hD]
      ring
    have hi : Integrable (fun V => D V * H V) Haar := (D * H).integrable Haar
    simp_rw [he]
    rw [integral_sub hi (D.integrable Haar)]
    simp_rw [hD]
    rw [kineticDensity_integral, show (∫ V, kineticDensity S β U V * H V ∂Haar) =
      r * h U from conjugated_groundEquation S β E U]
  have hJ : (∫ V, J V ∂Haar) = r - 1 := by
    change (∫ V, H V - 1 ∂Haar) = r - 1
    rw [integral_sub (H.integrable Haar) (integrable_const _), hH]
    simp
  have hJabs : (∫ V, |J V| ∂Haar) ≤ (mₚ+C) * β := by
    have hpt (V : Cfg) : |J V| ≤ (mₚ+C) * β := by
      have ha := abs_spatialWilsonAction_le S V
      have ht := spatialWeight_mul_meanOneGround_taylor S β E hβ hwin V
      have hc : 0 ≤ C := by dsimp [C, weightedGroundQuadraticCoefficient, groundQuadraticCoefficient]; positivity
      change |H V - 1| ≤ _
      rw [show H V - 1 = (H V - 1 - β * spatialWilsonAction S V) +
        β * spatialWilsonAction S V by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hβ]
      have hb2 : β^2 ≤ β := by nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hβsmall)]
      calc
        _ ≤ C*β^2 + β*mₚ := add_le_add ht (mul_le_mul_of_nonneg_left ha hβ)
        _ ≤ C*β + β*mₚ := add_le_add (mul_le_mul_of_nonneg_left hb2 hc) le_rfl
        _ = _ := by ring
    simpa using integral_mono (J.integrable Haar).abs (integrable_const _) hpt
  have hr : 1 / 3 ≤ r := by
    rw [← hH]
    calc
      _ = ∫ V, (1 / 3 : ℝ) * h V ∂Haar := by
        rw [integral_const_mul, meanOneGround_integral, mul_one]
      _ ≤ _ := integral_mono ((h.integrable Haar).const_mul _) (H.integrable Haar)
        (fun V => mul_le_mul_of_nonneg_right (spatialWeight_small_bounds S β hβ hWsmall V).1
          (meanOneGround_pos S β E V).le)
  have hd := kineticDeviation_quadraticNeutral_le S β hβ hK U J hJe (quad J hJg)
  rw [hDJ, hJ, show r * h U - 1 - (r - 1) = r * (h U - 1) by ring,
    abs_mul, abs_of_pos (normalizedGroundValue_pos S β E)] at hd
  have hfin := (mul_le_mul_of_nonneg_right hr (abs_nonneg (h U - 1))).trans
    (hd.trans (mul_le_mul_of_nonneg_left hJabs (by positivity)))
  change |h U - 1| ≤ (6*mₑ^4 * (mₚ+C)) * β^5
  nlinarith only [hfin]

/-- An approximate conjugated equation with a constant term bounds the
actual centered mark uniformly. The stationary law cancels the constant
after testing the equation with the same weighted ground. -/
theorem centered_mark_abs_le_of_weighted_uniform_error (E : PrincipalEigenpair S β)
    (g : Obs) (hmean : (∫ U, g U ∂groundStateMeasure E) = 0)
    (a ε : ℝ)
    (herr : ∀ U, |normalizedGroundValue S β E * meanOneGround S β E U * g U - a| ≤ ε)
    (U : Cfg) :
    |g U| ≤ 2 * ε / (normalizedGroundValue S β E * meanOneGround S β E U) := by
  let W := spatialWeight S β
  let h := meanOneGround S β E
  let H := W * h
  let r := normalizedGroundValue S β E
  let R : Obs := (r • (h * g)) - a • (1 : Obs)
  have hR (V : Cfg) : R V = r * h V * g V - a := by
    change r * (h V * g V) - a * 1 = _
    ring
  have hH : (∫ V, H V ∂Haar) = r := (normalizedGroundValue_eq_integral S β E).symm
  have hH0 (V : Cfg) : 0 ≤ H V := mul_nonneg (Real.exp_pos _).le (meanOneGround_pos S β E V).le
  have hi : (∫ V, H V * R V ∂Haar) = -(a * r) := by
    let J := W * h.pow 2 * g
    have hJ : (∫ V, J V ∂Haar) = 0 := by
      change (∫ V, W V * (h V)^2 * g V ∂Haar) = 0
      rw [weightedGroundSq_integral S β E g, hmean, mul_zero]
    have he (V : Cfg) : H V * R V = r * J V - a * H V := by
      rw [hR]
      change W V * h V * (r * h V * g V - a) =
        r * (W V * (h V)^2 * g V) - a * (W V * h V)
      ring
    simp_rw [he]
    rw [integral_sub ((J.integrable Haar).const_mul _) ((H.integrable Haar).const_mul _),
      integral_const_mul, integral_const_mul, hJ, hH, mul_zero, zero_sub]
  have htwo : |a| ≤ ε := by
    have hh := abs_integral_le_integral_abs (f := fun V => H V * R V) (μ := Haar)
    have hm := integral_mono ((H * R).integrable Haar).abs ((H.integrable Haar).const_mul ε)
      (fun V => by
        show |H V * R V| ≤ ε * H V
        rw [abs_mul, abs_of_nonneg (hH0 V), hR, mul_comm ε]
        exact mul_le_mul_of_nonneg_left (herr V) (hH0 V))
    have ht := hh.trans hm
    rw [hi, integral_const_mul, hH, abs_neg, abs_mul,
      abs_of_pos (normalizedGroundValue_pos S β E)] at ht
    exact le_of_mul_le_mul_right ht (normalizedGroundValue_pos S β E)
  have ht := (abs_sub_le (r * h U * g U) a 0).trans (add_le_add (herr U) (by simpa using htwo))
  rw [sub_zero, abs_mul, abs_of_pos (mul_pos (normalizedGroundValue_pos S β E)
    (meanOneGround_pos S β E U))] at ht
  apply (le_div_iff₀ (mul_pos (normalizedGroundValue_pos S β E)
    (meanOneGround_pos S β E U))).mpr
  linarith only [ht, mul_comm (|g U|) (r * h U)]

/-- Quadratic Taylor budget for the unnormalized stationary density (Wh^2). -/
def stationaryGroundQuadraticCoefficient : ℝ :=
  weightedGroundQuadraticCoefficient S + 5 * groundQuadraticCoefficient S

private theorem weightedGroundSq_taylor (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (hsmall : groundQuadraticCoefficient S * β^2 ≤ 1/2)
    (f : Obs) {B : ℝ} (hf : ∀ U, |f U| ≤ B) :
    |(conjugatedScale S β E)^2 * (∫ U, f U ∂groundStateMeasure E) -
       (∫ U, f U ∂Haar) - β * (∫ U, spatialWilsonAction S U * f U ∂Haar)| ≤
      stationaryGroundQuadraticCoefficient S * β^2 * B := by
  let W := spatialWeight S β
  let h := meanOneGround S β E
  let A := W * h.pow 2 * f
  let D := W * h * f
  let G := groundQuadraticCoefficient S
  have hP : β*mₚ ≤ 1 := by
    nlinarith only [hwin, mul_nonneg hβ (show 0 ≤ mₑ by positivity)]
  have hG0 : 0 ≤ G := by dsimp [G, groundQuadraticCoefficient]; positivity
  have hbound (U : Cfg) : |A U - D U| ≤ 5 * (G * β^2) * B := by
    have hW := spatialWeight_small_bounds S β hβ hP U
    have hh := meanOneGround_sub_one_le_beta_sq S β E hβ hwin U
    have h0 : 0 ≤ h U := (meanOneGround_pos S β E U).le
    have hmax : h U ≤ 3/2 := by
      have ht := (le_abs_self _).trans (hh.trans hsmall)
      change h U - 1 ≤ 1/2 at ht
      linarith only [ht]
    have hW0 : 0 ≤ W U := (by norm_num : (0 : ℝ) ≤ 1/3).trans hW.1
    have hWh : W U * h U ≤ 5 := (mul_le_mul hW.2 hmax h0 (by norm_num)).trans (by norm_num)
    have hWh0 : 0 ≤ W U * h U := mul_nonneg hW0 h0
    rw [show A U - D U = (W U * h U) * (h U - 1) * f U by
      change W U * (h U)^2 * f U - W U * h U * f U =
        W U * h U * (h U - 1) * f U
      ring, abs_mul, abs_mul, abs_of_nonneg hWh0]
    exact mul_le_mul (mul_le_mul hWh hh (abs_nonneg _) (by norm_num)) (hf U) (abs_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg hG0 (sq_nonneg _)))
  have hDiff : |(∫ U, A U ∂Haar) - ∫ U, D U ∂Haar| ≤ 5 * (G * β^2) * B := by
    rw [← integral_sub (A.integrable Haar) (D.integrable Haar)]
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono ((A - D).integrable Haar).abs
      (integrable_const _) hbound
  have hA : (∫ U, A U ∂Haar) = (conjugatedScale S β E)^2 *
      (∫ U, f U ∂groundStateMeasure E) := weightedGroundSq_integral S β E f
  rw [← hA]
  let L := ∫ U, spatialWilsonAction S U * f U ∂Haar
  change |(∫ U, A U ∂Haar) - (∫ U, f U ∂Haar) - β * L| ≤ _
  rw [show (∫ U, A U ∂Haar) - (∫ U, f U ∂Haar) - β * L =
    ((∫ U, A U ∂Haar) - ∫ U, D U ∂Haar) +
    ((∫ U, D U ∂Haar) - (∫ U, f U ∂Haar) - β * L) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hDiff
    (weightedGround_integral_taylor S β E hβ hwin f hf)).trans_eq
      (by unfold stationaryGroundQuadraticCoefficient; dsimp [G]; ring))

/-- A Haar-centered unit-bounded mark has its exact spatial-action pairing
as the linear coefficient of its expectation in the actual stationary law. -/
theorem stationaryMean_taylor_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hβsmall : β ≤ 1) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (hsmall : groundQuadraticCoefficient S * β^2 ≤ 1/2)
    (f : Obs) (hf : ∀ U, |f U| ≤ 1) (hzero : (∫ U, f U ∂Haar) = 0) :
    let M := ∫ U, spatialWilsonAction S U * f U ∂Haar
    let C := stationaryGroundQuadraticCoefficient S
    |(∫ U, f U ∂groundStateMeasure E) - β * M| ≤
      6 * (C + (mₚ+C) * |M|) * β^2 := by
  let W := spatialWeight S β
  let h := meanOneGround S β E
  let Z := (conjugatedScale S β E)^2
  let M := ∫ U, spatialWilsonAction S U * f U ∂Haar
  let C := stationaryGroundQuadraticCoefficient S
  let μ := ∫ U, f U ∂groundStateMeasure E
  change |μ - β * M| ≤ 6 * (C + (mₚ+C) * |M|) * β^2
  have hP : β*mₚ ≤ 1 := by
    nlinarith only [hwin, mul_nonneg hβ (show 0 ≤ mₑ by positivity)]
  have hC0 : 0 ≤ C := by
    dsimp [C, stationaryGroundQuadraticCoefficient, weightedGroundQuadraticCoefficient,
      groundQuadraticCoefficient]
    positivity
  have hZ : 1/6 ≤ Z := by
    change 1/6 ≤ (conjugatedScale S β E)^2
    rw [conjugatedScale_sq_eq]
    have hi : Integrable (fun U => W U * (h U)^2) Haar := (W * h.pow 2).integrable Haar
    calc
      _ = ∫ U, (1/6 : ℝ) * h U ∂Haar := by
        rw [integral_const_mul, meanOneGround_integral, mul_one]
      _ ≤ _ := integral_mono ((h.integrable Haar).const_mul _) hi fun U => by
        have hW := spatialWeight_small_bounds S β hβ hP U
        have hh := abs_le.mp ((meanOneGround_sub_one_le_beta_sq S β E hβ hwin U).trans hsmall)
        have hmin : 1/2 ≤ h U := by
          have hl := hh.1
          change -(1/2) ≤ h U - 1 at hl
          linarith only [hl]
        have hh' : 0 ≤ h U := (meanOneGround_pos S β E U).le
        have hr : 1/6 ≤ W U * h U := by
          calc
            _ = (1/3 : ℝ) * (1/2) := by norm_num
            _ ≤ _ := mul_le_mul hW.1 hmin (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/3).trans hW.1)
        change (1/6 : ℝ) * h U ≤ W U * (h U)^2
        rw [sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr hh'
  have hNum := weightedGroundSq_taylor S β E hβ hwin hsmall f hf
  rw [hzero, sub_zero, mul_one] at hNum
  have hNum' : |Z * μ - β * M| ≤ C*β^2 := hNum
  have hconst : |Z - 1 - β * (∫ U, spatialWilsonAction S U ∂Haar)| ≤ C * β^2 := by
    have hon : ∀ U, |(1 : Obs) U| ≤ (1 : ℝ) := fun _ => by change |(1 : ℝ)| ≤ 1; norm_num
    have hz := weightedGroundSq_taylor S β E hβ hwin hsmall (1 : Obs) hon
    change |Z * (∫ _ : Cfg, (1 : ℝ) ∂groundStateMeasure E) -
      (∫ _ : Cfg, (1 : ℝ) ∂Haar) - β * (∫ U, spatialWilsonAction S U * 1 ∂Haar)| ≤
      C * β^2 * 1 at hz
    simpa using hz
  have hS : |∫ U, spatialWilsonAction S U ∂Haar| ≤ mₚ := by
    let A : Obs := contToObs S ⟨spatialWilsonAction S, continuous_spatialWilsonAction S⟩
    refine abs_integral_le_integral_abs.trans ?_
    have hA : Integrable (fun U => spatialWilsonAction S U) Haar := A.integrable Haar
    simpa using integral_mono hA.abs (integrable_const _) (abs_spatialWilsonAction_le S)
  have hZ1 : |Z - 1| ≤ (mₚ+C) * β := by
    let A := ∫ U, spatialWilsonAction S U ∂Haar
    have hb2 : β^2 ≤ β := by nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hβsmall)]
    rw [show Z - 1 = (Z - 1 - β*A) + β*A by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ]
    calc
      _ ≤ C*β^2 + β*mₚ := add_le_add hconst (mul_le_mul_of_nonneg_left hS hβ)
      _ ≤ C*β + β*mₚ := add_le_add (mul_le_mul_of_nonneg_left hb2 hC0) le_rfl
      _ = _ := by ring
  have hdiff : |Z * (μ - β*M)| ≤ (C + (mₚ+C)*|M|) * β^2 := by
    rw [show Z*(μ - β*M) = (Z*μ - β*M) - (β*M)*(Z-1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hβ]
    exact (add_le_add hNum' (mul_le_mul_of_nonneg_left hZ1
      (mul_nonneg hβ (abs_nonneg _)))).trans_eq (by ring)
  rw [abs_mul, abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/6).trans hZ)] at hdiff
  have hfin := (mul_le_mul_of_nonneg_right hZ (abs_nonneg (μ - β*M))).trans hdiff
  linarith only [hfin]

/-- Fourth-order pointwise contraction on actual center-even gauge-invariant
marks when the finite slice has the quadratic Haar row identity. -/
theorem doobMarkovOp_quadraticNeutral_abs_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (quad : ∀ g : Obs, IsGaugeInvariantObs S g → HasQuadraticRowCancellation S g)
    (f : Obs) (hf : IsCenterEven S f) (hfg : IsGaugeInvariantObs S f)
    (hmean : (∫ U, f U ∂groundStateMeasure E) = 0) (U : Cfg) :
    |doobMarkovOp E f U| ≤ 432 * (β*mₑ)^4 * ∫ V, |f V| ∂groundStateMeasure E := by
  let D := 2 * (β*mₑ)^4
  have hE := mul_nonneg hβ (show 0 ≤ mₑ by positivity)
  have hP := mul_nonneg hβ (show 0 ≤ mₚ by positivity)
  have hK : β*mₑ ≤ 1/2 := by nlinarith only [hwin, hP]
  have hW : β*mₚ ≤ 1 := by nlinarith only [hwin, hE]
  have hD0 : 0 ≤ D := by positivity
  have hD : D ≤ 1/2 := by
    have hs := pow_le_pow_left₀ hE hK 4
    norm_num at hs
    dsimp [D]
    linarith only [hs]
  have hground : HasQuadraticRowCancellation S (spatialWeight S β * meanOneGround S β E) := by
    have hg := quad (spatialWeight S β * meanOneGround S β E * (1 : Obs))
      (gaugeInvariant_weightedGround_mul S β E hβ 1 (fun _ _ => rfl))
    have he : (spatialWeight S β * meanOneGround S β E) * (1 : Obs) =
        spatialWeight S β * meanOneGround S β E := by
      ext U
      change (spatialWeight S β U * meanOneGround S β E U) * 1 = _
      rw [mul_one]
      rfl
    simpa only [he] using hg
  have hk (V : Cfg) := kineticDeviation_quadraticNeutral_le S β hβ (hK.trans (by norm_num)) V
    (spatialWeight S β * meanOneGround S β E * f)
    (centerEven_weightedGround_mul S β E f hf)
    (quad _ (gaugeInvariant_weightedGround_mul S β E hβ f hfg))
  have h := doobMarkovOp_abs_le_of_kineticDeviation S β E hβ hW D D hD hD0
    (meanOneGround_sub_one_le_quartic S β E hβ (hK.trans (by norm_num)) hground) f hmean hk U
  exact h.trans_eq (by dsimp [D]; ring)

/-- The actual stationary Doob operator has a quadratic pointwise bound
on every center-even stationary-centered slice observable. -/
theorem doobMarkovOp_centerEven_abs_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (hsmall : groundQuadraticCoefficient S * β^2 ≤ 1/2)
    (f : Obs) (hf : IsCenterEven S f) (hmean : (∫ U, f U ∂groundStateMeasure E) = 0)
    (U : Cfg) :
    |doobMarkovOp E f U| ≤ 108 * (2*mₑ^2 + groundQuadraticCoefficient S) * β^2 *
      ∫ V, |f V| ∂groundStateMeasure E := by
  have hE := mul_nonneg hβ (show 0 ≤ mₑ by positivity)
  have hP := mul_nonneg hβ (show 0 ≤ mₚ by positivity)
  have hWsmall : β * mₚ ≤ 1 := by nlinarith only [hwin, hE]
  have hKsmall : β * mₑ ≤ 1 := by nlinarith only [hwin, hE, hP]
  have hk (V : Cfg) := kineticDeviation_centerEven_le S β hβ hKsmall V
    (spatialWeight S β * meanOneGround S β E * f)
    (centerEven_weightedGround_mul S β E f hf)
  have h := doobMarkovOp_abs_le_of_kineticDeviation S β E hβ hWsmall
    (groundQuadraticCoefficient S * β^2) (2 * (β*mₑ)^2) hsmall (by positivity)
    (meanOneGround_sub_one_le_beta_sq S β E hβ hwin) f hmean hk U
  convert h using 1
  ring

/-- The actual stationary Doob operator preserves the center-even sector. -/
theorem doobMarkovOp_centerEven (E : PrincipalEigenpair S β) (f : Obs)
    (hf : IsCenterEven S f) : IsCenterEven S (doobMarkovOp E f) := by
  have hψ (U : Cfg) : E.ψ0 (globalFlip S U) = E.ψ0 U :=
    psi0_flip_invariant _ (globalFlip_plaqEven S) E U
  have he : flipObs (fun _ : S.Edge => True) (E.ψ0 * f) = E.ψ0 * f := by
    ext U
    change E.ψ0 (globalFlip S U) * f (globalFlip S U) = E.ψ0 U * f U
    rw [hψ U, hf U]
  have hT := transferOp_commutes_flip (fun _ : S.Edge => True) (globalFlip_plaqEven S) β (E.ψ0 * f)
  rw [he] at hT
  intro U
  have hTU := congrArg (fun g : Obs => g U) hT
  change transferOp S β (E.ψ0 * f) U =
    transferOp S β (E.ψ0 * f) (globalFlip S U) at hTU
  rw [doobMarkovOp_apply, doobMarkovOp_apply, hψ U, ← hTU]

private theorem doobMarkovOp_l2NormSq_le_of_pointwise (E : PrincipalEigenpair S β)
    (f : Obs) (ρ : ℝ)
    (hPoint : ∀ U, |doobMarkovOp E f U| ≤ ρ * ∫ V, |f V| ∂groundStateMeasure E) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      ρ^2 * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let A := ∫ U, |f U| ∂π
  have hL : A^2 ≤ l2NormSq π f := by
    have ha : Integrable (fun U => |f U| ^ 2) π := ((absObs S f).pow 2).integrable π
    have h1 : Integrable (fun _ : Cfg => (1 : ℝ)^2) π := integrable_const _
    have hp : Integrable (fun U => |f U| * (1 : ℝ)) π := (f.integrable π).abs.mul_const 1
    have hc := integral_mul_sq_le π ha h1 hp
    simpa [A, l2NormSq, sq_abs] using hc
  have hpoint (U : Cfg) : (doobMarkovOp E f U)^2 ≤ (ρ * A)^2 := by
    have hb := hPoint U
    have hp := pow_le_pow_left₀ (abs_nonneg _) hb 2
    simpa only [sq_abs] using hp
  calc
    _ ≤ ∫ _ : Cfg, (ρ * A)^2 ∂π :=
      integral_mono (((doobMarkovOp E f).pow 2).integrable π) (integrable_const _) hpoint
    _ = ρ^2 * A^2 := by simp [mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (sq_nonneg _)

/-- The squared operator norm on center-even centered marks has fourth-order
small-coupling control on the same actual stationary law. -/
theorem doobMarkovOp_centerEven_l2NormSq_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (hsmall : groundQuadraticCoefficient S * β^2 ≤ 1/2)
    (f : Obs) (hf : IsCenterEven S f) (hmean : (∫ U, f U ∂groundStateMeasure E) = 0) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      (108 * (2*mₑ^2 + groundQuadraticCoefficient S) * β^2)^2 *
        l2NormSq (groundStateMeasure E) f := by
  exact doobMarkovOp_l2NormSq_le_of_pointwise S β E f _
    (doobMarkovOp_centerEven_abs_le S β E hβ hwin hsmall f hf hmean)

/-- Fourth-order stationary contraction under the exact gauge-invariant
quadratic row identity. -/
theorem doobMarkovOp_quadraticNeutral_l2NormSq_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (quad : ∀ g : Obs, IsGaugeInvariantObs S g → HasQuadraticRowCancellation S g)
    (f : Obs) (hf : IsCenterEven S f) (hfg : IsGaugeInvariantObs S f)
    (hmean : (∫ U, f U ∂groundStateMeasure E) = 0) :
    l2NormSq (groundStateMeasure E) (doobMarkovOp E f) ≤
      (432 * (β*mₑ)^4)^2 * l2NormSq (groundStateMeasure E) f :=
  doobMarkovOp_l2NormSq_le_of_pointwise S β E f _
    (doobMarkovOp_quadraticNeutral_abs_le S β E hβ hwin quad f hf hfg hmean)

/-- The actual stationary-centered bare plaquette belongs to the even sector. -/
theorem centeredBarePlaquetteDefect_centerEven (E : PrincipalEigenpair S β) (p : S.Plaq) :
    IsCenterEven S (centeredBarePlaquetteDefect E p) := by
  intro U
  let a := ∫ V, barePlaquetteDefect p V ∂groundStateMeasure E
  change (1 - halfReTr (plaqHolonomy S (globalFlip S U) p)) - a * 1 =
    (1 - halfReTr (plaqHolonomy S U p)) - a * 1
  rw [globalFlip, plaqHolonomy_flipOn _ (globalFlip_plaqEven S)]

private theorem lagOptimalCoefficient_abs_le_of_normSq (E : PrincipalEigenpair S β)
    (f : Obs) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hP : l2NormSq (groundStateMeasure E) (doobMarkovOp E (doobMarkovOp E f)) ≤
      ρ^2 * l2NormSq (groundStateMeasure E) (doobMarkovOp E f))
    (hC₂ : 0 < canonCorr E (E.ψ0 * f) 2) :
    |canonCorr E (E.ψ0 * f) 3 / canonCorr E (E.ψ0 * f) 2| ≤ ρ := by
  let π := groundStateMeasure E
  let P := doobMarkovOp E
  let C := canonCorr E (E.ψ0 * f)
  have h2 : C 2 = l2NormSq π (P f) := by
    change canonCorr E (E.ψ0 * f) 2 = _
    rw [canonCorr_groundState_eq_doob, show (doobMarkovOp E)^[2] f = P (P f) from rfl,
      show P (P f) = doobMarkovOp E (P f) from rfl, doobMarkovOp_selfAdjoint,
      l2Inner_self_eq_l2NormSq]
  have h3 : C 3 = l2Inner π (P f) (P (P f)) := by
    change canonCorr E (E.ψ0 * f) 3 = _
    rw [canonCorr_groundState_eq_doob, show (doobMarkovOp E)^[3] f = P (P (P f)) from rfl,
      show P (P (P f)) = doobMarkovOp E (P (P f)) from rfl, doobMarkovOp_selfAdjoint]
  have hnorm : 0 < l2NormSq π (P f) := h2 ▸ hC₂
  have hs : (C 3 / C 2)^2 ≤ ρ^2 := by
    rw [h2, h3, div_pow, div_le_iff₀ (sq_pos_of_pos hnorm)]
    calc
      _ ≤ l2NormSq π (P f) * l2NormSq π (P (P f)) :=
        l2Inner_sq_le_l2NormSq_mul π (P f) (P (P f))
      _ ≤ l2NormSq π (P f) * (ρ^2 * l2NormSq π (P f)) :=
        mul_le_mul_of_nonneg_left hP hnorm.le
      _ = _ := by ring
  change |C 3 / C 2| ≤ ρ
  rw [← sq_abs] at hs
  by_contra! hn
  have hs' : 0 < |C 3 / C 2| + ρ := by linarith only [hn, hρ]
  nlinarith only [hs, mul_pos (sub_pos.mpr hn) hs']

private theorem doob_centered_integral (E : PrincipalEigenpair S β) (f : Obs)
    (hmean : (∫ U, f U ∂groundStateMeasure E) = 0) :
    (∫ U, doobMarkovOp E f U ∂groundStateMeasure E) = 0 := by
  let π := groundStateMeasure E
  let P := doobMarkovOp E
  have hz' : l2Inner π (1 : Obs) (doobMarkovOp E f) = 0 := by
    rw [doobMarkovOp_selfAdjoint, doobMarkovOp_one]
    change (∫ U, (1 : ℝ) * f U ∂π) = 0
    simpa only [one_mul] using hmean
  change (∫ U, (1 : ℝ) * P f U ∂π) = 0 at hz'
  simpa only [one_mul] using hz'

/-- The minimizer of the positive-lag Gram residual is itself quadratic
in the coupling on center-even stationary-centered marks. -/
theorem lagOptimalCoefficient_abs_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (hsmall : groundQuadraticCoefficient S * β^2 ≤ 1/2)
    (f : Obs) (hf : IsCenterEven S f) (hmean : (∫ U, f U ∂groundStateMeasure E) = 0)
    (hC₂ : 0 < canonCorr E (E.ψ0 * f) 2) :
    |canonCorr E (E.ψ0 * f) 3 / canonCorr E (E.ψ0 * f) 2| ≤
      108 * (2*mₑ^2 + groundQuadraticCoefficient S) * β^2 := by
  apply lagOptimalCoefficient_abs_le_of_normSq S β E f _
    (by unfold groundQuadraticCoefficient; positivity) _ hC₂
  exact doobMarkovOp_centerEven_l2NormSq_le S β E hβ hwin hsmall (doobMarkovOp E f)
    (doobMarkovOp_centerEven S β E f hf) (doob_centered_integral S β E f hmean)

/-- The actual positive-lag Gram minimizer inherits the fourth-order bound
after quadratic cancellation on the gauge-invariant slice. -/
theorem lagOptimalCoefficient_quadraticNeutral_abs_le (E : PrincipalEigenpair S β)
    (hβ : 0 ≤ β) (hwin : β * (2*mₑ+mₚ) ≤ 1)
    (quad : ∀ g : Obs, IsGaugeInvariantObs S g → HasQuadraticRowCancellation S g)
    (f : Obs) (hf : IsCenterEven S f) (hfg : IsGaugeInvariantObs S f)
    (hmean : (∫ U, f U ∂groundStateMeasure E) = 0)
    (hC₂ : 0 < canonCorr E (E.ψ0 * f) 2) :
    |canonCorr E (E.ψ0 * f) 3 / canonCorr E (E.ψ0 * f) 2| ≤ 432 * (β*mₑ)^4 := by
  have hg : IsGaugeInvariantObs S (doobMarkovOp E f) := by
    have hψ := principalEigenpair_psi0_gauge_invariant hβ E
    have hfψ : IsGaugeInvariantObs S (E.ψ0 * f) := by
      intro g U
      change E.ψ0 (gaugeAct S g U) * f (gaugeAct S g U) = E.ψ0 U * f U
      rw [hψ g U, hfg g U]
    have ht := transferOp_preserves_gaugeInvariant S β (E.ψ0 * f) hfψ
    intro g U
    rw [doobMarkovOp_apply, doobMarkovOp_apply, hψ g U, ht g U]
  apply lagOptimalCoefficient_abs_le_of_normSq S β E f _ (by positivity) _ hC₂
  exact doobMarkovOp_quadraticNeutral_l2NormSq_le S β E hβ hwin quad (doobMarkovOp E f)
    (doobMarkovOp_centerEven S β E f hf) hg (doob_centered_integral S β E f hmean)

end

end MathIR.YM.SU2WilsonCenterEvenQuadratic

#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.meanOneGround_centerEven
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.kineticDeviation_centerEven_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.doobMarkovOp_centerEven_abs_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.doobMarkovOp_centerEven_l2NormSq_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.lagOptimalCoefficient_abs_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.kineticDeviation_quadraticNeutral_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.lagOptimalCoefficient_quadraticNeutral_abs_le
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.meanOneGround_sub_one_le_quintic
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.centered_mark_abs_le_of_weighted_uniform_error
#print axioms MathIR.YM.SU2WilsonCenterEvenQuadratic.stationaryMean_taylor_le
