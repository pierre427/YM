import NovemberBridge.WilsonMarkedRectangularPressure
import MathIR.YM.SU2BareMarkedCylinderComparison

/-!
# Bare plaquette marks in the rectangular November trace

The real bare plaquette has width zero. Its reflected cylinder pair is the
original two-point Wilson observation, so bare concentration controls the
error in extracting the normalized partition ratio from the marked trace.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonBareCylinderRatio

open MeasureTheory
open ReflectedSlabTransferTrace WilsonMarkedShorterPeriod WilsonMarkedPressureIncrement
open WilsonMarkedRectangularPressure WilsonMeshFirstThermalPressure
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2BareMarkedCylinderComparison
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson

variable (l : ℕ+) {β : ℝ}

local instance : NeZero l.val := ⟨l.ne_zero⟩
local notation "Slice" => NovSpatialTorus l

/-- The real half-trace of one spatial plaquette, embedded at width zero. -/
def barePlaquetteSlabMark (q : (NovSpatialTorus l).Plaq) : ComplexSlabMark Slice 0 where
  rePart := singleSliceToSlabMark (plaquetteMark q)
  imPart := singleSliceToSlabMark 0
  re_gaugeInvariant := singleSliceToSlabMark_gaugeInvariant _ fun g U =>
    halfReTr_plaqHolonomy_gauge_invariant Slice g U q
  im_gaugeInvariant := singleSliceToSlabMark_gaugeInvariant _ fun _ _ => rfl

/-- The width-zero reflected pair observes exactly the original bare
plaquette at times zero and `d`, with the actual rectangular denominator. -/
theorem complexCylinderPair_barePlaquette (q : (NovSpatialTorus l).Plaq)
    {R d : ℕ} [NeZero R] (hd : d < R) :
    complexCylinderPair l (β := β) (barePlaquetteSlabMark l q) R d (by omega) =
      periodicObservation Slice β (plaquetteMark q) R ⟨d, hd⟩ := by
  unfold complexCylinderPair periodicObservation reflectedSlabCylinderIntegral
    full4DMarkedPeriodicWilsonIntegral
  simp only [barePlaquetteSlabMark, SlabChain.evalAllLinks, reflectSlabMark,
    singleSliceToSlabMark, Nat.zero_add, BoundedMeasurableObs.coe_zero, zero_mul,
    integral_zero, add_zero]
  rfl

/-- For the real bare plaquette, the difference between the relative marked
increment and the pure partition-ratio increment is bounded by the bare
concentration error times that same ratio. The longer period is the native
period, and both cylinders use its spatial torus. -/
theorem abs_relativeComplexMarkedTraceIncrement_barePlaquette_sub_partitionRatio_le
    (hβ : 1 ≤ β) (q : (NovSpatialTorus l).Plaq)
    {R p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d) (hR : R = d + p) (hT : R + m = l.val) :
    let hβ₀ : 0 ≤ β := zero_le_one.trans hβ
    let r := normPartition l hβ₀ R / normPartition l hβ₀ l.val
    |relativeComplexMarkedTraceIncrement l hβ₀ (barePlaquetteSlabMark l q) p d m -
        (r - 1)| ≤ r * (12 * uvPlaqDefectBound (2 / 3) β) := by
  intro hβ₀ r
  haveI : NeZero R := ⟨by omega⟩
  have hdR : d < R := by omega
  have hdT : d < l.val := by omega
  have hZ : 0 < normPartition l hβ₀ l.val :=
    zero_lt_one.trans_le (one_le_normPartition_at l hβ₀ (by omega))
  have hAnti := normPartition_antitone l hβ₀ (show 2 ≤ R by omega) (show R ≤ l.val by omega)
  have hr : 1 ≤ r := (le_div_iff₀ hZ).2 (by simpa only [one_mul] using hAnti)
  have hs := periodicObservation_plaquetteMark_bounds hβ q (⟨d, hdR⟩ : Fin R)
  have ht := periodicObservation_plaquetteMark_bounds hβ q (⟨d, hdT⟩ : Fin l.val)
  let A := periodicObservation Slice β (plaquetteMark q) R ⟨d, hdR⟩
  let B := periodicObservation Slice β (plaquetteMark q) l.val ⟨d, hdT⟩
  let δ := 12 * uvPlaqDefectBound (2 / 3) β
  change 1 - δ ≤ A ∧ A ≤ 1 at hs
  change 1 - δ ≤ B ∧ B ≤ 1 at ht
  have hδ : 0 ≤ δ := by linarith only [hs.1, hs.2]
  rw [relativeComplexMarkedTraceIncrement_eq_cylinderPairs l hβ₀ (barePlaquetteSlabMark l q) hp hd
    (show R = 2 * 0 + d + p by omega) hT,
    complexCylinderPair_barePlaquette l q hdR, complexCylinderPair_barePlaquette l q hdT]
  change |r * A - B - (r - 1)| ≤ r * δ
  apply abs_le.mpr
  have hr₀ : 0 ≤ r := zero_lt_one.le.trans hr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs.1 hr₀, ht.2]
  · linarith only [mul_le_mul_of_nonneg_left hs.2 hr₀, ht.1,
      mul_le_mul_of_nonneg_right hr hδ]

#print axioms complexCylinderPair_barePlaquette
#print axioms abs_relativeComplexMarkedTraceIncrement_barePlaquette_sub_partitionRatio_le

end NovemberBridge.WilsonBareCylinderRatio
