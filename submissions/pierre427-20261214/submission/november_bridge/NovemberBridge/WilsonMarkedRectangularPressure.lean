import NovemberBridge.WilsonMarkedPressureIncrement
import NovemberBridge.WilsonMeshFirstThermalPressure

/-!
# Actual rectangular Wilson measurements for the shortened marked pressure

The reflected complex mark and the spatial torus stay fixed as the temporal
period changes. Both the shorter and the longer marked numerators come from
their own all-links Wilson cylinder.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonMarkedRectangularPressure

open scoped RealInnerProductSpace
open ReflectedSlabTransferTrace WilsonMarkedPressureIncrement WilsonMarkedShorterPeriod
open WilsonMeshFirstThermalPressure WilsonThermalTransitionWindow
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

private theorem reflectedSlabCylinderIntegral_eq_numer
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {R d : ℕ} [NeZero R] (hR : 3 ≤ R) (hd : 1 ≤ d) (hfit : 2 * w + d < R) :
    reflectedSlabCylinderIntegral S β M hM R d hfit =
      (physEigenval S hβ 0) ^ R * (unitCapSpecData l hβ M hM).numer (R - 2 * w - d) d := by
  rw [reflectedSlabCylinderIntegral_eq_spectral S hβ M hM hR hd hfit]
  let r := physEigenval S hβ 0
  have hr : 0 < r := physEigenval_zero_pos l hβ
  have hcoef (i j : physPosIdx S hβ) :
      ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2 =
      r ^ (2 * w) * normCoef l hβ M hM i j := by
    change _ = r ^ (2 * w) * (_ / r ^ (2 * w))
    rw [mul_div_cancel₀ _ (pow_pos hr _).ne']
  simp_rw [normEig_mul l hβ, hcoef]
  change (∑' i, (r * normEig l hβ i) ^ (R - 2 * w - d) *
      ∑' j, (r * normEig l hβ j) ^ d * (r ^ (2 * w) * normCoef l hβ M hM i j)) =
    r ^ R * ∑' i, normEig l hβ i ^ (R - 2 * w - d) *
      ∑' j, normEig l hβ j ^ d * normCoef l hβ M hM i j
  have hinner (i : physPosIdx S hβ) :
      (∑' j, (r * normEig l hβ j) ^ d * (r ^ (2 * w) * normCoef l hβ M hM i j)) =
        r ^ (d + 2 * w) * ∑' j, normEig l hβ j ^ d * normCoef l hβ M hM i j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, pow_add]
    ring
  simp_rw [hinner]
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have hpow : r ^ R = r ^ (R - 2 * w - d) * r ^ (d + 2 * w) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, mul_pow]
  ring

/-- The normalized rectangular Wilson moment for the real and imaginary
components of the same reflected complex slab mark. -/
def complexCylinderPair (F : ComplexSlabMark S w) (R d : ℕ) (hfit : 2 * w + d < R) : ℝ :=
  letI : NeZero R := ⟨by omega⟩
  (reflectedSlabCylinderIntegral S β F.rePart F.re_gaugeInvariant R d hfit +
   reflectedSlabCylinderIntegral S β F.imPart F.im_gaugeInvariant R d hfit) /
    full4DPeriodicWilsonPartition S β R

theorem complexCylinderPair_eq_numer
    (F : ComplexSlabMark S w) {R d : ℕ} (hR : 3 ≤ R) (hd : 1 ≤ d) (hfit : 2 * w + d < R) :
    complexCylinderPair l (β := β) F R d hfit =
      ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).numer (R - 2 * w - d) d +
       (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).numer (R - 2 * w - d) d) / Z R := by
  letI : NeZero R := ⟨by omega⟩
  unfold complexCylinderPair
  rw [reflectedSlabCylinderIntegral_eq_numer l hβ _ _ hR hd hfit,
    reflectedSlabCylinderIntegral_eq_numer l hβ _ _ hR hd hfit, ← mul_add,
    normPartition_eq_normalizedCylinder l hβ R (by omega),
    ← (physEigenval_zero_eq_r0 S hβ (canonicalPrincipalEigenpair S β)).1]
  rw [div_div_eq_mul_div, mul_comm]

include hβ in
/-- Positivity of the reflected moment when both transfer legs are positive
and the incoming leg has at least two steps. -/
theorem complexCylinderPair_nonneg
    (F : ComplexSlabMark S w) {R d : ℕ} (hR : 2 * w + d + 2 ≤ R) (hd : 1 ≤ d) :
    0 ≤ complexCylinderPair l (β := β) F R d (by omega) := by
  rw [complexCylinderPair_eq_numer l hβ F (by omega) hd]
  exact div_nonneg (add_nonneg
    ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).numer_nonneg (by omega) d)
    ((unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).numer_nonneg (by omega) d))
    (zero_le_one.trans (one_le_normPartition_at l hβ (by omega)))

/-- The shortened marked trace keeps the original bare denominator. On
normalizing each actual cylinder separately, the bare trace ratio is the
required conversion factor. -/
theorem complexShorterMarked_eq_cylinderPair
    (F : ComplexSlabMark S w) {R p d : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hR : R = 2 * w + d + p) :
    complexShorterMarked l hβ F p d =
      (Z R / Z l.val) * complexCylinderPair l (β := β) F R d (by omega) := by
  unfold complexShorterMarked
  rw [complexCylinderPair_eq_numer l hβ F (by omega) hd,
    show R - 2 * w - d = p by omega]
  have hZ : 0 < Z R := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  rw [div_mul_div_comm]
  rw [mul_comm (Z R), mul_div_mul_right _ _ hZ.ne']


/-- On extending the actual native cylinder the relative loss is read by
the original marked moment and the longer marked moment, with both
numerators referred to the original physical partition. -/
theorem relativeComplexMarkedExtensionLoss_eq_cylinderPairs
    (F : ComplexSlabMark S w) {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : l.val = 2*w+d+p) :
    relativeComplexMarkedTraceIncrement l hβ F p d m =
      complexCylinderPair l (β := β) F l.val d (by omega) -
        (Z (l.val+m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+m) d (by omega) := by
  unfold relativeComplexMarkedTraceIncrement
  rw [complexShorterMarked_eq_cylinderPair l hβ F hp hd hR,
    complexShorterMarked_eq_cylinderPair l hβ F (p := p+m) (by omega) hd
      (show l.val+m = 2*w+d+(p+m) by omega)]
  rw [div_self (zero_lt_one.trans_le (one_le_normPartition_at l hβ (R := l.val) (by omega))).ne',
    one_mul]

/-- The direct marked extension loss is nonnegative and no larger than
the original periodic marked return, independently of the bare trace
at the extended period. -/
theorem relativeComplexMarkedExtensionLoss_bounds
    (F : ComplexSlabMark S w) {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : l.val = 2*w+d+p) :
    0 ≤ relativeComplexMarkedTraceIncrement l hβ F p d m ∧
      relativeComplexMarkedTraceIncrement l hβ F p d m ≤
        complexCylinderPair l (β := β) F l.val d (by omega) := by
  have hZ : 0 ≤ Z l.val := zero_le_one.trans (one_le_normPartition_at l hβ (by omega))
  have hRe := markedExtensionLoss_bounds
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) (d := d) (m := m) hp hZ
  have hIm := markedExtensionLoss_bounds
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) (d := d) (m := m) hp hZ
  constructor
  · have h := add_nonneg hRe.1 hIm.1
    unfold relativeComplexMarkedTraceIncrement complexShorterMarked
    unfold markedShorteningExcess at h
    convert h using 1 <;> first | rfl | ring
  · rw [relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd hR]
    exact sub_le_self _ (mul_nonneg (div_nonneg
      (zero_le_one.trans (one_le_normPartition_at l hβ (R := l.val+m) (by omega))) hZ)
      (complexCylinderPair_nonneg l hβ F (by omega) hd))


/-- Three actual cylinder moments form the marked quadratic loss. The
bare ratios refer the two extended moments to the native denominator. -/
theorem relativeComplexMarkedQuadraticExtensionLoss_eq_cylinderPairs
    (F : ComplexSlabMark S w) {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : l.val = 2*w+d+p) :
    relativeComplexMarkedQuadraticExtensionLoss l hβ F p d m =
      complexCylinderPair l (β := β) F l.val d (by omega) -
        2 * (Z (l.val+m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+m) d (by omega) +
        (Z (l.val+2*m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+2*m) d (by omega) := by
  unfold relativeComplexMarkedQuadraticExtensionLoss
  rw [relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd (m := m) hR,
    relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd (m := 2*m) hR]
  ring

#print axioms relativeComplexMarkedQuadraticExtensionLoss_eq_cylinderPairs

/-- Read the centered loss at four actual periods for the same native
mark and spatial slice. Each extended return uses the original partition. -/
theorem relativeComplexMarkedCenteredExtensionLoss_eq_cylinderPairs
    (F : ComplexSlabMark S w) {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : l.val = 2*w+d+p) (center : ℝ) :
    relativeComplexMarkedCenteredExtensionLoss l hβ F p d m center =
      center^2 * complexCylinderPair l (β := β) F l.val d (by omega) -
        (center^2+2*center) * (Z (l.val+m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+m) d (by omega) +
        (1+2*center) * (Z (l.val+2*m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+2*m) d (by omega) -
        (Z (l.val+3*m) / Z l.val) *
          complexCylinderPair l (β := β) F (l.val+3*m) d (by omega) := by
  unfold relativeComplexMarkedCenteredExtensionLoss
  rw [relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd (m := m) hR,
    relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd (m := 2*m) hR,
    relativeComplexMarkedExtensionLoss_eq_cylinderPairs l hβ F hp hd (m := 3*m) hR]
  ring

#print axioms relativeComplexMarkedCenteredExtensionLoss_eq_cylinderPairs

/-- A bounded same-period readout lets a small quadratic loss control the
centered loss on the very same native complex mark. -/
theorem relativeComplexMarkedCenteredExtensionLoss_le_quadratic
    (F : ComplexSlabMark S w) {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : l.val = 2*w+d+p) {center ε : ℝ} (hc : 0 ≤ center) (hc₁ : center ≤ 1)
    (hε : 0 < ε) :
    relativeComplexMarkedCenteredExtensionLoss l hβ F p d m center ≤
      ε * complexCylinderPair l (β := β) F l.val d (by omega) +
        relativeComplexMarkedQuadraticExtensionLoss l hβ F p d m / (4*ε) := by
  have hZ : 0 < Z l.val := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  have hRe := markedCenteredExtensionLoss_le_quadratic
    (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) (d := d) (m := m) hp hZ.le hc hc₁ hε
  have hIm := markedCenteredExtensionLoss_le_quadratic
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) (d := d) (m := m) hp hZ.le hc hc₁ hε
  have hC := complexShorterMarked_eq_cylinderPair l hβ F hp hd hR
  rw [div_self hZ.ne', one_mul] at hC
  rw [← hC]
  unfold relativeComplexMarkedCenteredExtensionLoss relativeComplexMarkedQuadraticExtensionLoss
    relativeComplexMarkedTraceIncrement complexShorterMarked
  unfold markedCenteredExtensionLoss markedQuadraticExtensionLoss markedShorteningExcess at hRe hIm
  convert add_le_add hRe hIm using 1 <;> first | rfl | ring

#print axioms relativeComplexMarkedCenteredExtensionLoss_le_quadratic



#print axioms relativeComplexMarkedExtensionLoss_eq_cylinderPairs
#print axioms relativeComplexMarkedExtensionLoss_bounds

/-- Cylinder measurements of the same complex mark at two periods compute
the relative increment when the longer period is the native period. -/
theorem relativeComplexMarkedTraceIncrement_eq_cylinderPairs
    (F : ComplexSlabMark S w) {R p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val) :
    relativeComplexMarkedTraceIncrement l hβ F p d m =
      (Z R / Z l.val) * complexCylinderPair l (β := β) F R d (by omega) -
      complexCylinderPair l (β := β) F l.val d (by omega) := by
  unfold relativeComplexMarkedTraceIncrement
  rw [complexShorterMarked_eq_cylinderPair l hβ F hp hd hR,
    complexShorterMarked_eq_cylinderPair l hβ F (R := l.val) (by omega) hd (by omega)]
  have hZ : 0 < Z l.val := zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega))
  rw [div_self hZ.ne', one_mul]

/-- The above-cutoff incoming thermal contribution is bounded by the
difference of the two actual marked cylinder moments, with the shorter
period weighted by its bare trace ratio. -/
theorem complexThermalReference_le_lowIncoming_add_cylinderDifference
    (F : ComplexSlabMark S w) {μ : ℝ} (hμ : 0 < μ)
    {R p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 0 < m)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d μ +
      ((Z R / Z l.val) * complexCylinderPair l (β := β) F R d (by omega) -
        complexCylinderPair l (β := β) F l.val d (by omega)) /
        (Real.exp (μ * (m : ℝ)) - 1) := by
  rw [← relativeComplexMarkedTraceIncrement_eq_cylinderPairs l hβ F hp hd hR hT]
  exact complexThermalReference_le_lowIncoming_add_increment l hβ (by omega) F hμ hp hm
    (by omega)

/-- The signed native Wilson ray first difference uses the same cylinder
measurements at the reference outgoing separation. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_cylinderDifference
    (F : ComplexSlabMark S w) {μ : ℝ} (hμ : 0 < μ)
    {R p d m s r : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 0 < m)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val)
    (hr : 0 < r) (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r + 1) ≤
      complexVacuumLaunch l hβ F (d + r * s) -
        complexVacuumLaunch l hβ F (d + (r + 1) * s) +
        (complexLowIncoming l hβ F d μ +
          ((Z R / Z l.val) * complexCylinderPair l (β := β) F R d (by omega) -
            complexCylinderPair l (β := β) F l.val d (by omega)) /
            (Real.exp (μ * (m : ℝ)) - 1)) / (r : ℝ) := by
  rw [← relativeComplexMarkedTraceIncrement_eq_cylinderPairs l hβ F hp hd hR hT]
  exact nativeComplexSlabRay_firstDiff_le_vac_add_increment l hβ (by omega) F
    hμ hp hm (by omega) hd hr hL

/-- An earlier bare purity measurement supplies the weight on the shorter
marked cylinder, while the actual longer marked moment is still subtracted. -/
theorem complexThermalReference_le_lowIncoming_add_of_cylinderPurity
    (F : ComplexSlabMark S w) (r : ℕ+) {a E γ : ℝ} (hμ : 0 < a * E)
    {R p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hm : 0 < m)
    (hR : R = 2 * w + d + p) (hT : R + m = l.val)
    (hr : 2 ≤ r.val) (hrR : r.val ≤ R)
    (hpur : Real.exp (-γ * (a * ((l.val : ℝ) - r.val))) ≤ cylinderPurity l (β := β) r) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d (a * E) +
      (Real.exp (γ * (a * (m : ℝ))) * complexCylinderPair l (β := β) F R d (by omega) -
        complexCylinderPair l (β := β) F l.val d (by omega)) /
        (Real.exp (a * E * (m : ℝ)) - 1) := by
  have hcast : (R : ℝ) + (m : ℝ) = l.val := by exact_mod_cast hT
  have hremoved : (l.val : ℝ) - R = m := by linarith
  have hratio := highIncoming_le_exp_of_cylinderPurity l hβ r hr hrR
    (show R ≤ l.val by omega) (show r.val < l.val by omega) a 0 γ hpur
  rw [hremoved] at hratio
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_sub, neg_neg] at hratio
  have hpos := complexCylinderPair_nonneg l hβ F (show 2 * w + d + 2 ≤ R by omega) hd
  have hscaled := mul_le_mul_of_nonneg_right hratio hpos
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hμ.le hmreal.le))
  exact (complexThermalReference_le_lowIncoming_add_cylinderDifference l hβ F hμ hp hd hm hR hT).trans
    (add_le_add_right (div_le_div_of_nonneg_right (sub_le_sub_right hscaled _) hden) _)

#print axioms complexShorterMarked_eq_cylinderPair
#print axioms relativeComplexMarkedTraceIncrement_eq_cylinderPairs
#print axioms nativeComplexSlabRay_firstDiff_le_vac_add_cylinderDifference
#print axioms complexThermalReference_le_lowIncoming_add_of_cylinderPurity

end NovemberBridge.WilsonMarkedRectangularPressure
