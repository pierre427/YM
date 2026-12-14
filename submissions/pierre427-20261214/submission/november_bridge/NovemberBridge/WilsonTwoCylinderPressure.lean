import NovemberBridge.WilsonBareCylinderRatio

/-!
# Pressure from the same two Wilson cylinders

The power ratio of the all-links partitions at the two marked periods
cancels the principal transfer eigenvalue. It bounds the normalized
partition ratio needed by the positive incoming energy estimate.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonTwoCylinderPressure

open Filter Topology
open ReflectedSlabTransferTrace WilsonMarkedShorterPeriod WilsonThermalTransitionWindow
open WilsonMeshFirstThermalPressure WilsonMarkedRectangularPressure WilsonBareCylinderRatio
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2BareMarkedCylinderComparison
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ
local notation "P" => full4DPeriodicWilsonPartition S β

/-- Power ratio of bare all-links partitions at two periods on one spatial
slice and coupling. The exponent cancels the principal eigenvalue. -/
def cylinderPartitionRatio (R T : ℕ) [NeZero R] [NeZero T] : ℝ :=
  P R / (P T) ^ ((R : ℝ) / (T : ℝ))

/-- The excess factor in the measured ratio is entirely the longer-period
normalized partition to the remaining fractional power. -/
theorem cylinderPartitionRatio_eq_normPartition_ratio
    {R T : ℕ} [NeZero R] [NeZero T] (hR : 2 ≤ R) (hT : 2 ≤ T) :
    cylinderPartitionRatio l (β := β) R T =
      (Z R / Z T) * (Z T) ^ (1 - (R : ℝ) / (T : ℝ)) := by
  let V := canonicalPrincipalEigenpair S β
  let u : ℝ := (R : ℝ) / (T : ℝ)
  have hTZ : 0 < Z T := zero_lt_one.trans_le (one_le_normPartition_at l hβ hT)
  have hscale (n : ℕ) [NeZero n] (hn : 2 ≤ n) : P n = V.r0 ^ n * Z n := by
    rw [normPartition_eq_normalizedCylinder l hβ n hn]
    exact (mul_div_cancel₀ _ (pow_pos V.r0_pos n).ne').symm
  have hTreal : (T : ℝ) ≠ 0 := by positivity
  have hexponent : (T : ℝ) * u = (R : ℝ) := by
    dsimp only [u]
    field_simp
  have hpow : (V.r0 ^ T) ^ u = V.r0 ^ R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul V.r0_pos.le, hexponent, Real.rpow_natCast]
  change P R / (P T) ^ u = (Z R / Z T) * (Z T) ^ (1 - u)
  rw [hscale R hR, hscale T hT, Real.mul_rpow (pow_nonneg V.r0_pos.le _) hTZ.le,
    hpow, mul_div_mul_left _ _ (pow_pos V.r0_pos _).ne',
    Real.rpow_sub hTZ, Real.rpow_one]
  field_simp [hTZ.ne', (Real.rpow_pos_of_pos hTZ u).ne']

/-- The normalization weight of the shortened marked cylinder is bounded
by the two bare partitions at the same periods. -/
theorem normPartition_ratio_le_cylinderPartitionRatio
    {R T : ℕ} [NeZero R] [NeZero T] (hR : 2 ≤ R) (hRT : R ≤ T) :
    Z R / Z T ≤ cylinderPartitionRatio l (β := β) R T := by
  have hT := hR.trans hRT
  rw [cylinderPartitionRatio_eq_normPartition_ratio l hβ hR hT]
  have hTZ := one_le_normPartition_at l hβ hT
  have hRZ := one_le_normPartition_at l hβ hR
  have hTreal : 0 < (T : ℝ) := by positivity
  have hu : (R : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTreal).mpr (by exact_mod_cast hRT)
  exact le_mul_of_one_le_right
    (div_nonneg (zero_le_one.trans hRZ) (zero_le_one.trans hTZ))
    (Real.one_le_rpow hTZ (sub_nonneg.mpr hu))

/-- For a half-period shortening, the measured ratio is exactly the
inverse square root of the bare two-copy cylinder purity. -/
theorem cylinderPartitionRatio_half_sq (R : ℕ+) :
    letI : NeZero R.val := ⟨R.ne_zero⟩
    letI : NeZero (2 * R.val) := ⟨Nat.mul_ne_zero (by decide) R.ne_zero⟩
    cylinderPartitionRatio l (β := β) R.val (2 * R.val) ^ 2 =
      (cylinderPurity l (β := β) R)⁻¹ := by
  dsimp only [cylinderPartitionRatio, cylinderPurity]
  have hRpos : (0 : ℝ) < R.val := by exact_mod_cast R.pos
  have hexponent : (R.val : ℝ) / ((2 * R.val : ℕ) : ℝ) * (2 : ℝ) = 1 := by
    push_cast
    field_simp
  haveI : NeZero (2 * R.val) := ⟨Nat.mul_ne_zero (by decide) R.ne_zero⟩
  have hP := full4DPeriodicWilsonPartition_pos S β (2 * R.val)
  have hpow : ((P (2 * R.val)) ^ ((R.val : ℝ) / ((2 * R.val : ℕ) : ℝ))) ^ (2 : ℕ) =
      P (2 * R.val) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num only [Nat.cast_ofNat, hexponent, Real.rpow_one]
  rw [div_pow, hpow, inv_div]

/-- At a half-period shortening the pressure exponent is half the exponent
in the lower bound for the measured purity. -/
theorem cylinderPartitionRatio_half_le_exp (R : ℕ+) (c : ℝ)
    (hpur : Real.exp (-(2 * c)) ≤ cylinderPurity l (β := β) R) :
    letI : NeZero R.val := ⟨R.ne_zero⟩
    letI : NeZero (2 * R.val) := ⟨Nat.mul_ne_zero (by decide) R.ne_zero⟩
    cylinderPartitionRatio l (β := β) R.val (2 * R.val) ≤ Real.exp c := by
  letI : NeZero R.val := ⟨R.ne_zero⟩
  letI : NeZero (2 * R.val) := ⟨Nat.mul_ne_zero (by decide) R.ne_zero⟩
  change cylinderPartitionRatio l (β := β) R.val (2 * R.val) ≤ Real.exp c
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.exp_pos c).le
  rw [cylinderPartitionRatio_half_sq l R, ← Real.exp_nat_mul]
  push_cast
  have hinv := (inv_le_inv₀ ((Real.exp_pos _).trans_le hpur) (Real.exp_pos _)).2 hpur
  rwa [← Real.exp_neg, neg_neg] at hinv

local instance : NeZero l.val := ⟨l.ne_zero⟩

/-- The high incoming term on the native Wilson ray is controlled by bare
partitions and reflected moments at the same two temporal periods. -/
theorem complexThermalReference_le_lowIncoming_add_twoCylinderPressure
    {w : ℕ} (F : ComplexSlabMark S w) {μ : ℝ} (hμ : 0 < μ)
    {R p d m : ℕ} [NeZero R] (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 0 < m)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d μ +
      (cylinderPartitionRatio l (β := β) R l.val *
        complexCylinderPair l (β := β) F R d (by omega) -
        complexCylinderPair l (β := β) F l.val d (by omega)) /
        (Real.exp (μ * (m : ℝ)) - 1) := by
  have hratio := normPartition_ratio_le_cylinderPartitionRatio l hβ
    (show 2 ≤ R by omega) (show R ≤ l.val by omega)
  have hpos := complexCylinderPair_nonneg l hβ F (show 2 * w + d + 2 ≤ R by omega) hd
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hμ.le hmreal.le))
  exact (complexThermalReference_le_lowIncoming_add_cylinderDifference l hβ F hμ hp hd hm hR hT).trans
    (add_le_add_right (div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hratio hpos) _) hden) _)

/-- The signed difference of the actual native reflected ray uses the
same two-period pressure bound. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_twoCylinderPressure
    {w : ℕ} (F : ComplexSlabMark S w) {μ : ℝ} (hμ : 0 < μ)
    {R p d m step i : ℕ} [NeZero R] (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 0 < m)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val)
    (hi : 0 < i) (hL : 2 * w + (d + i * step) + step + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d step i - nativeComplexSlabRay l β F d step (i + 1) ≤
      complexVacuumLaunch l hβ F (d + i * step) -
        complexVacuumLaunch l hβ F (d + (i + 1) * step) +
        (complexLowIncoming l hβ F d μ +
          (cylinderPartitionRatio l (β := β) R l.val *
            complexCylinderPair l (β := β) F R d (by omega) -
            complexCylinderPair l (β := β) F l.val d (by omega)) /
            (Real.exp (μ * (m : ℝ)) - 1)) / (i : ℝ) := by
  exact (nativeComplexSlabRay_firstDiff_le_vac_add_thermal l hβ (by omega) F hd hi hL).trans
    (add_le_add_right (div_le_div_of_nonneg_right
      (complexThermalReference_le_lowIncoming_add_twoCylinderPressure l hβ F hμ hp hd hm hR hT)
      (Nat.cast_nonneg i)) _)

/-- The actual bare plaquette pair is eventually bounded away from zero
uniformly over the spatial size, cylinder length and insertion time. -/
theorem barePlaquetteCylinderPair_eventually_half_le :
    ∀ᶠ β : ℝ in atTop, ∀ (l : ℕ+) (q : (NovSpatialTorus l).Plaq) (R d : ℕ)
      (hd : d < R),
      1 / 2 ≤ complexCylinderPair l (β := β) (barePlaquetteSlabMark l q) R d (by omega) := by
  have hlim : Tendsto (fun β => 12 * uvPlaqDefectBound (2 / 3) β) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_uvPlaqDefectBound_atTop (2 / 3)).const_mul 12
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually_lt_const (show 0 < (1 / 2 : ℝ) by norm_num)]
    with β hβ hsmall l q R d hd
  haveI : NeZero R := ⟨by omega⟩
  rw [complexCylinderPair_barePlaquette l q hd]
  have h := (periodicObservation_plaquetteMark_bounds hβ q (⟨d, hd⟩ : Fin R)).1
  linarith only [h, hsmall]

#print axioms cylinderPartitionRatio_eq_normPartition_ratio
#print axioms normPartition_ratio_le_cylinderPartitionRatio
#print axioms cylinderPartitionRatio_half_sq
#print axioms cylinderPartitionRatio_half_le_exp
#print axioms nativeComplexSlabRay_firstDiff_le_vac_add_twoCylinderPressure
#print axioms barePlaquetteCylinderPair_eventually_half_le

end NovemberBridge.WilsonTwoCylinderPressure
