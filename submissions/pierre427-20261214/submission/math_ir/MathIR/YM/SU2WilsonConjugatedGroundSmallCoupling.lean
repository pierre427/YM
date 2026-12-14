import MathIR.YM.SU2PhysicalTransferOperatorTraceBridge
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination

/-!
# Small-coupling control of the conjugated Wilson ground state

The kinetic kernel is the actual product of temporal-gauge one-link weights.
Conjugating by the spatial half weight and using the kinetic row and column
normalizations allows the constant to cancel in the second ground-state estimate.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Filter
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward

namespace MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling

noncomputable section

variable (S : SpatialSlice) (β : ℝ)
local notation "Cfg" => SpatialConfig S
local notation "Haar" => sliceHaar S
local notation "mₑ" => (Fintype.card S.Edge : ℝ)
local notation "mₚ" => (Fintype.card S.Plaq : ℝ)

/-- One-link Wilson normalizer on normalized matrix-group Haar. -/
def kineticLinkZ : ℝ := ∫ U : SU2Mat, Real.exp (β * halfReTr U) ∂su2Haar

/-- Product normalizer of the entire temporal kinetic row. -/
def kineticZ : ℝ := kineticLinkZ β ^ Fintype.card S.Edge

private def rawKineticRow (U : Cfg) : BoundedMeasurableObs Cfg :=
  contToObs S ⟨fun V => Real.exp (β * interSliceKinetic S U V),
    Real.continuous_exp.comp (continuous_const.mul (continuous_interSliceKinetic_right S U))⟩

/-- The actual raw kinetic row integrates to the product of single-link normalizers. -/
theorem rawKinetic_integral (U : Cfg) :
    (∫ V, Real.exp (β * interSliceKinetic S U V) ∂Haar) = kineticZ S β := by
  have hprod (V : Cfg) : Real.exp (β * interSliceKinetic S U V) =
      ∏ e : S.Edge, Real.exp (β * halfReTr (V e * (U e)⁻¹)) := by
    rw [interSliceKinetic_symm S U V, interSliceKinetic, Finset.mul_sum, Real.exp_sum]
  simp_rw [hprod]
  unfold sliceHaar kineticZ
  rw [integral_fintype_prod_eq_prod (μ := fun _ : S.Edge => su2Haar)
    (fun e (V : SU2Mat) => Real.exp (β * halfReTr (V * (U e)⁻¹)))]
  simp_rw [integral_mul_right_eq_self (μ := su2Haar)
    (fun Z : SU2Mat => Real.exp (β * halfReTr Z))]
  simp [kineticLinkZ]

theorem kineticZ_pos : 0 < kineticZ S β := by
  rw [← rawKinetic_integral S β (fun _ => 1)]
  exact integral_exp_pos ((rawKineticRow S β (fun _ => 1)).integrable Haar)

/-- Symmetric normalized temporal kinetic density. -/
def kineticDensity (U V : Cfg) : ℝ :=
  Real.exp (β * interSliceKinetic S U V) / kineticZ S β

theorem kineticDensity_integral (U : Cfg) :
    (∫ V, kineticDensity S β U V ∂Haar) = 1 := by
  unfold kineticDensity
  rw [integral_div, rawKinetic_integral, div_self (kineticZ_pos S β).ne']

theorem kineticDensity_symm (U V : Cfg) :
    kineticDensity S β U V = kineticDensity S β V U := by
  unfold kineticDensity
  rw [interSliceKinetic_symm]

private theorem kineticZ_bounds (hβ : 0 ≤ β) :
    Real.exp (-β * mₑ) ≤ kineticZ S β ∧ kineticZ S β ≤ Real.exp (β * mₑ) := by
  let U : Cfg := fun _ => 1
  have h (V : Cfg) :=
    (abs_le.mp (abs_interSliceKinetic_le S U V))
  have hp : Integrable (fun V => Real.exp (β * interSliceKinetic S U V)) Haar :=
    (rawKineticRow S β U).integrable Haar
  rw [← rawKinetic_integral S β U]
  constructor
  · simpa using integral_mono (integrable_const (Real.exp (-β * mₑ))) hp
      (fun V => Real.exp_le_exp.mpr (by nlinarith [(h V).1]))
  · simpa using integral_mono hp (integrable_const (Real.exp (β * mₑ)))
      (fun V => Real.exp_le_exp.mpr (by nlinarith [(h V).2]))

/-- Actual kinetic departures from the Haar projection are bounded pointwise
by the volume-explicit small-coupling factor. -/
theorem abs_kineticDensity_sub_one (hβ : 0 ≤ β) (U V : Cfg) :
    |kineticDensity S β U V - 1| ≤ Real.exp (2 * β * mₑ) - 1 := by
  have hz := kineticZ_bounds S β hβ
  have hK := abs_le.mp (abs_interSliceKinetic_le S U V)
  have hmin : Real.exp (-β * mₑ) ≤ Real.exp (β * interSliceKinetic S U V) :=
    Real.exp_le_exp.mpr (by nlinarith [hK.1])
  have hmax : Real.exp (β * interSliceKinetic S U V) ≤ Real.exp (β * mₑ) :=
    Real.exp_le_exp.mpr (by nlinarith [hK.2])
  have hu : kineticDensity S β U V ≤ Real.exp (2 * β * mₑ) := by
    unfold kineticDensity
    apply (div_le_iff₀ (kineticZ_pos S β)).mpr
    calc
      _ ≤ Real.exp (β * mₑ) := hmax
      _ = Real.exp (2 * β * mₑ) * Real.exp (-β * mₑ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz.1 (Real.exp_pos _).le
  have hl : Real.exp (-(2 * β * mₑ)) ≤ kineticDensity S β U V := by
    unfold kineticDensity
    apply (le_div_iff₀ (kineticZ_pos S β)).mpr
    calc
      _ ≤ Real.exp (-(2 * β * mₑ)) * Real.exp (β * mₑ) :=
        mul_le_mul_of_nonneg_left hz.2 (Real.exp_pos _).le
      _ = Real.exp (-β * mₑ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hmin
  have hsum : 2 ≤ Real.exp (2 * β * mₑ) + Real.exp (-(2 * β * mₑ)) := by
    linarith [Real.add_one_le_exp (2 * β * mₑ), Real.add_one_le_exp (-(2 * β * mₑ))]
  rw [abs_le]
  constructor <;> linarith

/-- Spatial Boltzmann factor at any specified coefficient. -/
def spatialWeight : BoundedMeasurableObs Cfg :=
  contToObs S ⟨fun U => Real.exp (β * spatialWilsonAction S U),
    Real.continuous_exp.comp (continuous_const.mul (continuous_spatialWilsonAction S))⟩

private def kineticRow (U : Cfg) : BoundedMeasurableObs Cfg :=
  (kineticZ S β)⁻¹ • rawKineticRow S β U

private theorem kineticRow_apply (U V : Cfg) :
    kineticRow S β U V = kineticDensity S β U V := by
  change (kineticZ S β)⁻¹ * Real.exp (β * interSliceKinetic S U V) = _
  unfold kineticDensity
  ring

variable (E : PrincipalEigenpair S β)

/-- The original positive Wilson ground function divided by the spatial half
weight, before fixing its Haar mean. -/
def groundSeed : BoundedMeasurableObs Cfg :=
  spatialWeight S (-(β / 2)) * E.ψ0

theorem groundSeed_pos (U : Cfg) : 0 < groundSeed S β E U := by
  exact mul_pos (Real.exp_pos _) (E.ψ0_pos U)

/-- The same conjugated ground function rescaled to normalized Haar mean one. -/
def meanOneGround : BoundedMeasurableObs Cfg :=
  (∫ U, groundSeed S β E U ∂Haar)⁻¹ • groundSeed S β E

private theorem groundSeed_mean_pos : 0 < ∫ U, groundSeed S β E U ∂Haar := by
  rw [integral_pos_iff_support_of_nonneg (fun U => (groundSeed_pos S β E U).le)
    ((groundSeed S β E).integrable Haar)]
  have h : Function.support (fun U => groundSeed S β E U) = Set.univ := by
    ext U
    simp [(groundSeed_pos S β E U).ne']
  rw [h, measure_univ]
  exact zero_lt_one

theorem meanOneGround_pos (U : Cfg) : 0 < meanOneGround S β E U :=
  mul_pos (inv_pos.mpr (groundSeed_mean_pos S β E)) (groundSeed_pos S β E U)

theorem meanOneGround_integral : (∫ U, meanOneGround S β E U ∂Haar) = 1 := by
  change (∫ U, (∫ V, groundSeed S β E V ∂Haar)⁻¹ * groundSeed S β E U ∂Haar) = 1
  rw [integral_const_mul, inv_mul_cancel₀ (groundSeed_mean_pos S β E).ne']

/-- The actual principal eigenvalue in the kinetic-row normalization. -/
def normalizedGroundValue : ℝ := E.r0 / kineticZ S β

theorem normalizedGroundValue_pos : 0 < normalizedGroundValue S β E :=
  div_pos E.r0_pos (kineticZ_pos S β)

/-- The canonical Wilson ground-state eigen-equation after conjugation, with
the actual normalized kinetic operator and the full spatial weight. -/
theorem conjugated_groundEquation (U : Cfg) :
    (∫ V, kineticDensity S β U V * (spatialWeight S β V * meanOneGround S β E V) ∂Haar) =
      normalizedGroundValue S β E * meanOneGround S β E U := by
  let c := (∫ V, groundSeed S β E V ∂Haar)⁻¹
  let mu := Real.exp (-(β / 2) * spatialWilsonAction S U)
  have hpoint (V : Cfg) :
      kineticDensity S β U V * (spatialWeight S β V * meanOneGround S β E V) =
      c * mu / kineticZ S β * (wilsonTransferKernel S β U V * E.ψ0 V) := by
    have h (x : ℝ) :
        Real.exp (β * x) * Real.exp (-(β / 2) * x) = Real.exp ((β / 2) * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hz : mu * Real.exp ((β / 2) * spatialWilsonAction S U) = 1 := by
      dsimp [mu]
      rw [← Real.exp_add, show -(β / 2) * spatialWilsonAction S U +
        β / 2 * spatialWilsonAction S U = 0 by ring, Real.exp_zero]
    change Real.exp (β * interSliceKinetic S U V) / kineticZ S β *
      (Real.exp (β * spatialWilsonAction S V) *
        (c * (Real.exp (-(β / 2) * spatialWilsonAction S V) * E.ψ0 V))) = _
    unfold wilsonTransferKernel
    calc
      _ = Real.exp (β * interSliceKinetic S U V) / kineticZ S β *
        (c * ((Real.exp (β * spatialWilsonAction S V) *
          Real.exp (-(β / 2) * spatialWilsonAction S V)) * E.ψ0 V)) := by ring
      _ = _ := by
        rw [h]
        linear_combination -(c * Real.exp (β * interSliceKinetic S U V) *
          Real.exp ((β / 2) * spatialWilsonAction S V) * E.ψ0 V / kineticZ S β) * hz
  simp_rw [hpoint]
  rw [integral_const_mul, ← transferOp_apply, E.eigen]
  change c * mu / kineticZ S β * (E.r0 * E.ψ0 U) =
    (E.r0 / kineticZ S β) * (c * (mu * E.ψ0 U))
  ring

/-- The conjugated principal value equals the stationary kinetic mean of the
spatially weighted ground state. -/
theorem normalizedGroundValue_eq_integral :
    normalizedGroundValue S β E =
      ∫ V, spatialWeight S β V * meanOneGround S β E V ∂Haar := by
  let F := spatialWeight S β * meanOneGround S β E
  have hKC : Continuous (fun p : Cfg × Cfg => kineticDensity S β p.1 p.2) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_interSliceKinetic S))).div_const _
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hKC.continuousOn
  obtain ⟨B, hB⟩ := F.bounded'
  have hB0 := (abs_nonneg _).trans (hB (fun _ => 1))
  have hInt : Integrable (fun p : Cfg × Cfg => kineticDensity S β p.1 p.2 * F p.2)
      (Measure.prod Haar Haar) := by
    refine Integrable.of_bound (hKC.measurable.mul (F.measurable'.comp measurable_snd)).aestronglyMeasurable
      (K * B) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (F p.2)]
    exact mul_le_mul (hK p (Set.mem_univ _)) (hB p.2) (abs_nonneg _) ((norm_nonneg _).trans
      (hK p (Set.mem_univ _)))
  calc
    normalizedGroundValue S β E =
        ∫ U, normalizedGroundValue S β E * meanOneGround S β E U ∂Haar := by
      rw [integral_const_mul, meanOneGround_integral, mul_one]
    _ = ∫ U, ∫ V, kineticDensity S β U V * F V ∂Haar ∂Haar := by
      exact integral_congr_ae (Eventually.of_forall fun U => (conjugated_groundEquation S β E U).symm)
    _ = ∫ V, ∫ U, kineticDensity S β U V * F V ∂Haar ∂Haar :=
      integral_integral_swap hInt
    _ = ∫ V, F V ∂Haar := by
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      simp_rw [kineticDensity_symm S β _ V]
      rw [integral_mul_const, kineticDensity_integral, one_mul]

/-- Pointwise kinetic error budget in the small-coupling ground estimate. -/
def kineticError : ℝ := Real.exp (2 * β * mₑ) - 1

/-- Uniform upper bound for the full spatial Boltzmann factor. -/
def spatialMax : ℝ := Real.exp (β * mₚ)

private theorem spatialWeight_bounds (hβ : 0 ≤ β) (U : Cfg) :
    (spatialMax S β)⁻¹ ≤ spatialWeight S β U ∧ spatialWeight S β U ≤ spatialMax S β := by
  have h := abs_le.mp (abs_spatialWilsonAction_le S U)
  change (Real.exp (β * mₚ))⁻¹ ≤ Real.exp (β * spatialWilsonAction S U) ∧
    Real.exp (β * spatialWilsonAction S U) ≤ Real.exp (β * mₚ)
  rw [← Real.exp_neg]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith [h.1]), Real.exp_le_exp.mpr (by nlinarith [h.2])⟩

private theorem spatialWeight_sub_one_le (hβ : 0 ≤ β) (U : Cfg) :
    |spatialWeight S β U - 1| ≤ spatialMax S β - 1 := by
  have h := spatialWeight_bounds S β hβ U
  have hh : 2 ≤ spatialMax S β + (spatialMax S β)⁻¹ := by
    unfold spatialMax
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (β * mₚ), Real.add_one_le_exp (-(β * mₚ))]
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

private theorem normalizedGroundValue_ge_inv (hβ : 0 ≤ β) :
    (spatialMax S β)⁻¹ ≤ normalizedGroundValue S β E := by
  rw [normalizedGroundValue_eq_integral]
  let h := meanOneGround S β E
  calc
    _ = ∫ V, (spatialMax S β)⁻¹ * h V ∂Haar := by
      rw [integral_const_mul, meanOneGround_integral, mul_one]
    _ ≤ _ := integral_mono ((h.integrable Haar).const_mul _)
      ((spatialWeight S β * h).integrable Haar) (fun V =>
        mul_le_mul_of_nonneg_right (spatialWeight_bounds S β hβ V).1
          (meanOneGround_pos S β E V).le)

private theorem kinetic_deviation_identity (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    (∫ V, kineticDensity S β U V * f V ∂Haar) - (∫ V, f V ∂Haar) =
      ∫ V, (kineticDensity S β U V - 1) * f V ∂Haar := by
  have hI : Integrable (fun V => kineticDensity S β U V * f V) Haar := by
    simp_rw [← kineticRow_apply]
    exact (kineticRow S β U * f).integrable Haar
  rw [← integral_sub hI (f.integrable Haar)]
  exact integral_congr_ae (Eventually.of_forall fun V => by ring)

private theorem kinetic_deviation_centering (U : Cfg) (f : BoundedMeasurableObs Cfg) :
    (∫ V, (kineticDensity S β U V - 1) * f V ∂Haar) =
      ∫ V, (kineticDensity S β U V - 1) * (f V - 1) ∂Haar := by
  have hI : Integrable (fun V => kineticDensity S β U V - 1) Haar := by
    simp_rw [← kineticRow_apply]
    exact (kineticRow S β U - (1 : BoundedMeasurableObs Cfg)).integrable Haar
  have hF : Integrable (fun V => (kineticDensity S β U V - 1) * f V) Haar := by
    simp_rw [← kineticRow_apply]
    exact ((kineticRow S β U - (1 : BoundedMeasurableObs Cfg)) * f).integrable Haar
  have hzero : (∫ V, kineticDensity S β U V - 1 ∂Haar) = 0 := by
    have hz : Integrable (fun V => kineticDensity S β U V) Haar := by
      simp_rw [← kineticRow_apply]
      exact (kineticRow S β U).integrable Haar
    rw [integral_sub hz (integrable_const _), kineticDensity_integral]
    simp
  have hp (V : Cfg) : (kineticDensity S β U V - 1) * (f V - 1) =
      ((kineticDensity S β U V - 1) * f V) - (kineticDensity S β U V - 1) := by ring
  simp_rw [hp]
  rw [integral_sub hF hI, hzero, sub_zero]

private theorem abs_kinetic_deviation_le (hβ : 0 ≤ β) (U : Cfg)
    (f : BoundedMeasurableObs Cfg) :
    |∫ V, (kineticDensity S β U V - 1) * f V ∂Haar| ≤
      kineticError S β * ∫ V, |f V| ∂Haar := by
  have hF : Integrable (fun V => (kineticDensity S β U V - 1) * f V) Haar := by
    simp_rw [← kineticRow_apply]
    exact ((kineticRow S β U - (1 : BoundedMeasurableObs Cfg)) * f).integrable Haar
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono hF.abs ((f.integrable Haar).abs.const_mul _) fun V => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_kineticDensity_sub_one S β hβ U V) (abs_nonneg _)

/-- First use of the actual conjugated equation. Positivity gives a pointwise
linear estimate without any assumptions on how the ground state depends on beta. -/
theorem meanOneGround_sub_one_le_kineticError (hβ : 0 ≤ β) (U : Cfg) :
    |meanOneGround S β E U - 1| ≤ kineticError S β := by
  let F := spatialWeight S β * meanOneGround S β E
  let r := normalizedGroundValue S β E
  have hF (V : Cfg) : 0 ≤ F V :=
    mul_nonneg (Real.exp_pos _).le (meanOneGround_pos S β E V).le
  have h := abs_kinetic_deviation_le S β hβ U F
  rw [← kinetic_deviation_identity,
    show (∫ V, kineticDensity S β U V * F V ∂Haar) = _ from conjugated_groundEquation S β E U,
    show (∫ V, F V ∂Haar) = r from (normalizedGroundValue_eq_integral S β E).symm] at h
  have hAbs : (∫ V, |F V| ∂Haar) = r := by
    simp_rw [abs_of_nonneg (hF _)]
    exact (normalizedGroundValue_eq_integral S β E).symm
  rw [hAbs, show r * meanOneGround S β E U - r = (meanOneGround S β E U - 1) * r by ring,
    abs_mul, abs_of_pos (normalizedGroundValue_pos S β E)] at h
  exact le_of_mul_le_mul_right h (normalizedGroundValue_pos S β E)

/-- Second use of the actual eigen-equation. The row-mean cancellation replaces
the positive input by its centered remainder, leaving a quadratic error. -/
theorem meanOneGround_sub_one_le_quadratic_budget (hβ : 0 ≤ β) (U : Cfg) :
    |meanOneGround S β E U - 1| ≤ spatialMax S β * kineticError S β *
      (spatialMax S β * kineticError S β + (spatialMax S β - 1)) := by
  let F := spatialWeight S β * meanOneGround S β E
  let r := normalizedGroundValue S β E
  let w := spatialMax S β
  let δ := kineticError S β
  let D := w * δ + (w - 1)
  have hw : 0 < w := Real.exp_pos _
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hF (V : Cfg) : |F V - 1| ≤ D := by
    change |spatialWeight S β V * meanOneGround S β E V - 1| ≤ D
    rw [show spatialWeight S β V * meanOneGround S β E V - 1 =
      spatialWeight S β V * (meanOneGround S β E V - 1) + (spatialWeight S β V - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    have hp : 0 < spatialWeight S β V := Real.exp_pos _
    rw [abs_mul, abs_of_pos hp]
    exact add_le_add (mul_le_mul (spatialWeight_bounds S β hβ V).2
      (meanOneGround_sub_one_le_kineticError S β E hβ V) (abs_nonneg _) hw.le)
      (spatialWeight_sub_one_le S β hβ V)
  have hIntD : (∫ V, |F V - 1| ∂Haar) ≤ D := by
    have hI : Integrable (fun V => F V - 1) Haar :=
      (F - (1 : BoundedMeasurableObs Cfg)).integrable Haar
    simpa using integral_mono hI.abs (integrable_const D) hF
  have h := abs_kinetic_deviation_le S β hβ U (F - (1 : BoundedMeasurableObs Cfg))
  change |∫ V, (kineticDensity S β U V - 1) * (F V - 1) ∂Haar| ≤
    δ * (∫ V, |F V - 1| ∂Haar) at h
  rw [← kinetic_deviation_centering S β U F, ← kinetic_deviation_identity,
    show (∫ V, kineticDensity S β U V * F V ∂Haar) = _ from conjugated_groundEquation S β E U,
    show (∫ V, F V ∂Haar) = r from (normalizedGroundValue_eq_integral S β E).symm,
    show r * meanOneGround S β E U - r = (meanOneGround S β E U - 1) * r by ring,
    abs_mul, abs_of_pos (normalizedGroundValue_pos S β E)] at h
  have h' := (mul_le_mul_of_nonneg_left (normalizedGroundValue_ge_inv S β E hβ)
      (abs_nonneg (meanOneGround S β E U - 1))).trans
    (h.trans (mul_le_mul_of_nonneg_left hIntD hδ))
  have hw' := mul_le_mul_of_nonneg_right h' hw.le
  change |meanOneGround S β E U - 1| * w⁻¹ * w ≤ δ * D * w at hw'
  rw [mul_assoc, inv_mul_cancel₀ hw.ne', mul_one] at hw'
  exact hw'.trans_eq (by ring)

private theorem kineticError_le_linear (hβ : 0 ≤ β) (hwindow : β * (2 * mₑ + mₚ) ≤ 1) :
    kineticError S β ≤ 4 * β * mₑ := by
  have hn : 0 ≤ 2 * β * mₑ := by positivity
  have h1 : 2 * β * mₑ ≤ 1 := by nlinarith [mul_nonneg hβ (show 0 ≤ mₚ by positivity)]
  have h := Real.abs_exp_sub_one_le (x := 2 * β * mₑ) (by simpa [abs_of_nonneg hn] using h1)
  have hh := (le_abs_self _).trans h
  rw [abs_of_nonneg hn] at hh
  unfold kineticError
  linarith

private theorem spatialMax_sub_one_le_linear (hβ : 0 ≤ β)
    (hwindow : β * (2 * mₑ + mₚ) ≤ 1) :
    spatialMax S β - 1 ≤ 2 * β * mₚ := by
  have hn : 0 ≤ β * mₚ := by positivity
  have h1 : β * mₚ ≤ 1 := by nlinarith [mul_nonneg hβ (show 0 ≤ mₑ by positivity)]
  have h := Real.abs_exp_sub_one_le (x := β * mₚ) (by simpa [abs_of_nonneg hn] using h1)
  have hh := (le_abs_self _).trans h
  rw [abs_of_nonneg hn] at hh
  simpa [spatialMax, mul_assoc] using hh

private theorem spatialMax_le_three (hβ : 0 ≤ β) (hwindow : β * (2 * mₑ + mₚ) ≤ 1) :
    spatialMax S β ≤ 3 := by
  have h1 : β * mₚ ≤ 1 := by nlinarith [mul_nonneg hβ (show 0 ≤ mₑ by positivity)]
  linarith [spatialMax_sub_one_le_linear S β hβ hwindow]

/-- Explicit polynomial coefficient for the mean-one conjugated ground state. -/
def groundQuadraticCoefficient : ℝ := 24 * mₑ * (6 * mₑ + mₚ)

/-- Quadratic error with an explicit constant on a volume-explicit coupling window. -/
theorem meanOneGround_sub_one_le_beta_sq (hβ : 0 ≤ β)
    (hwindow : β * (2 * mₑ + mₚ) ≤ 1) (U : Cfg) :
    |meanOneGround S β E U - 1| ≤ groundQuadraticCoefficient S * β^2 := by
  let w := spatialMax S β
  let δ := kineticError S β
  have hδ : 0 ≤ δ := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hB : w * δ ≤ 3 * (4 * β * mₑ) :=
    mul_le_mul (spatialMax_le_three S β hβ hwindow) (kineticError_le_linear S β hβ hwindow)
      hδ (by norm_num)
  have h1 : 1 ≤ w := Real.one_le_exp (by positivity)
  have hb : 0 ≤ w * δ + (w - 1) := add_nonneg (mul_nonneg hw hδ) (sub_nonneg.mpr h1)
  have hcompare : w * δ * (w * δ + (w-1)) ≤
      (3 * (4 * β * mₑ)) * ((3 * (4 * β * mₑ)) + (2 * β * mₚ)) :=
    mul_le_mul hB (add_le_add hB (spatialMax_sub_one_le_linear S β hβ hwindow)) hb (by positivity)
  exact (meanOneGround_sub_one_le_quadratic_budget S β E hβ U).trans
    (hcompare.trans_eq (by unfold groundQuadraticCoefficient; ring))

/-- Taylor remainder constant for the spatial weight times the mean-one ground. -/
def weightedGroundQuadraticCoefficient : ℝ := 3 * groundQuadraticCoefficient S + mₚ^2

/-- First-order expansion of the actual (Wh) needed for the Wilson
character moments, with a fully justified quadratic remainder. -/
theorem spatialWeight_mul_meanOneGround_taylor (hβ : 0 ≤ β)
    (hwindow : β * (2 * mₑ + mₚ) ≤ 1) (U : Cfg) :
    |spatialWeight S β U * meanOneGround S β E U - 1 - β * spatialWilsonAction S U| ≤
      weightedGroundQuadraticCoefficient S * β^2 := by
  have ha : |β * spatialWilsonAction S U| ≤ β * mₚ := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le S U) hβ
  have h1 : β * mₚ ≤ 1 := by nlinarith [mul_nonneg hβ (show 0 ≤ mₑ by positivity)]
  have hx : |spatialWeight S β U - 1 - β * spatialWilsonAction S U| ≤ (β * mₚ)^2 := by
    change |Real.exp (β * spatialWilsonAction S U) - 1 - β * spatialWilsonAction S U| ≤ _
    exact (Real.abs_exp_sub_one_sub_id_le (ha.trans h1)).trans (by
      rw [← sq_abs (β * spatialWilsonAction S U)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha 2)
  have hw : spatialWeight S β U ≤ 3 :=
    (spatialWeight_bounds S β hβ U).2.trans (spatialMax_le_three S β hβ hwindow)
  have hp : 0 < spatialWeight S β U := Real.exp_pos _
  rw [show spatialWeight S β U * meanOneGround S β E U - 1 - β * spatialWilsonAction S U =
    spatialWeight S β U * (meanOneGround S β E U - 1) +
      (spatialWeight S β U - 1 - β * spatialWilsonAction S U) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hp]
  exact (add_le_add (mul_le_mul hw (meanOneGround_sub_one_le_beta_sq S β E hβ hwindow U)
    (abs_nonneg _) (by norm_num)) hx).trans_eq (by unfold weightedGroundQuadraticCoefficient; ring)

/-- Transfer the same uniform Taylor remainder to a bounded Haar test.
For a Wilson character this uses its actual supremum bound. -/
theorem weightedGround_integral_taylor (hβ : 0 ≤ β)
    (hwindow : β * (2 * mₑ + mₚ) ≤ 1) (g : BoundedMeasurableObs Cfg)
    {B : ℝ} (hB : ∀ U, |g U| ≤ B) :
    |(∫ U, spatialWeight S β U * meanOneGround S β E U * g U ∂Haar) -
        (∫ U, g U ∂Haar) - β * (∫ U, spatialWilsonAction S U * g U ∂Haar)| ≤
      weightedGroundQuadraticCoefficient S * β^2 * B := by
  let A : BoundedMeasurableObs Cfg :=
    contToObs S ⟨spatialWilsonAction S, continuous_spatialWilsonAction S⟩
  let F := spatialWeight S β * meanOneGround S β E
  let R : BoundedMeasurableObs Cfg := (F - 1 - β • A) * g
  have hF : Integrable (fun U => F U * g U) Haar := (F * g).integrable Haar
  have hA : Integrable (fun U => spatialWilsonAction S U * g U) Haar :=
    (A * g).integrable Haar
  change |(∫ U, F U * g U ∂Haar) - (∫ U, g U ∂Haar) -
    β * (∫ U, spatialWilsonAction S U * g U ∂Haar)| ≤ _
  have hFsub : Integrable (fun U => F U * g U - g U) Haar := hF.sub (g.integrable Haar)
  rw [← integral_const_mul, ← integral_sub hF (g.integrable Haar),
    ← integral_sub hFsub (hA.const_mul β)]
  have hpoint (U : Cfg) :
      F U * g U - g U - β * (spatialWilsonAction S U * g U) = R U := by
    change F U * g U - g U - β * (spatialWilsonAction S U * g U) =
      (F U - 1 - β * spatialWilsonAction S U) * g U
    ring
  have heq : (fun U => F U * g U - g U - β * (spatialWilsonAction S U * g U)) =
      fun U => R U := funext hpoint
  change |∫ U, F U * g U - g U - β * (spatialWilsonAction S U * g U) ∂Haar| ≤ _
  rw [heq]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (R.integrable Haar).abs
    (integrable_const (weightedGroundQuadraticCoefficient S * β^2 * B))
    (fun U => ?_)).trans_eq ?_
  · change |(spatialWeight S β U * meanOneGround S β E U - 1 -
      β * spatialWilsonAction S U) * g U| ≤ _
    rw [abs_mul]
    exact mul_le_mul (spatialWeight_mul_meanOneGround_taylor S β E hβ hwindow U)
      (hB U) (abs_nonneg _) ((abs_nonneg _).trans
        (spatialWeight_mul_meanOneGround_taylor S β E hβ hwindow U))
  · simp

/-- Expansion of the original eigenvalue after kinetic normalization. -/
theorem normalizedGroundValue_taylor (hβ : 0 ≤ β)
    (hwindow : β * (2 * mₑ + mₚ) ≤ 1) :
    |normalizedGroundValue S β E - 1 - β * (∫ U, spatialWilsonAction S U ∂Haar)| ≤
      weightedGroundQuadraticCoefficient S * β^2 := by
  have h := weightedGround_integral_taylor S β E hβ hwindow (1 : BoundedMeasurableObs Cfg)
    (B := 1) (fun U => by change |(1 : ℝ)| ≤ 1; norm_num)
  change |(∫ U, spatialWeight S β U * meanOneGround S β E U * 1 ∂Haar) -
        (∫ _ : Cfg, (1 : ℝ) ∂Haar) -
        β * (∫ U, spatialWilsonAction S U * 1 ∂Haar)| ≤
      weightedGroundQuadraticCoefficient S * β^2 * 1 at h
  rw [normalizedGroundValue_eq_integral]
  simpa using h

end

end MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling

#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.rawKinetic_integral
#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.abs_kineticDensity_sub_one

#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.conjugated_groundEquation
#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.normalizedGroundValue_eq_integral

#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.meanOneGround_sub_one_le_quadratic_budget

#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.meanOneGround_sub_one_le_beta_sq
#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.spatialWeight_mul_meanOneGround_taylor

#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.weightedGround_integral_taylor
#print axioms MathIR.YM.SU2WilsonConjugatedGroundSmallCoupling.normalizedGroundValue_taylor
