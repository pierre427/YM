import NovemberBridge.NativeWardVacuumForwardBand
import NovemberBridge.WilsonMarkedRectangularPressure
import NovemberBridge.WilsonMeshFirstThermalPressure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The incoming cutoff can be applied without discarding the outgoing
transition shell. All measures keep the original periodic partition. -/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonShorterIncomingShell

open MeasureTheory Set NativeWardForwardBandMass NativeWardVacuumForwardBand
open ReflectedSlabTransferTrace WilsonClippedWindowMeasure WilsonMarkedShorterPeriod
open WilsonThermalTransitionWindow WilsonMarkedRectangularPressure WilsonMeshFirstThermalPressure
open MathIR.YM.OsterwalderSeiler MathIR.YM.SU2PhysicalTransferEigenbasis
open scoped ENNReal NNReal

/-- One marked incoming row in the clipped transition measure. -/
def clippedIncomingRow {ι : Type*} (D : SpectralPairData ι)
    (L d s : ℕ) (Z : ℝ) (i : ι) : Measure ℝ :=
  Measure.sum fun j =>
    ENNReal.ofReal (pairWeight D L d i j / Z) • Measure.dirac (clippedRatioPoint D s i j)

/-- Restrict the marked transition measure by its incoming state while
retaining the original outgoing ratio coordinate. -/
def selectedIncomingRatioMeasure {ι : Type*} (D : SpectralPairData ι)
    (select : ι → Prop) [DecidablePred select] (L d s : ℕ) (Z : ℝ) : Measure ℝ :=
  Measure.sum fun i => if select i then clippedIncomingRow D L d s Z i else 0

theorem clippedIncomingRow_vacuum {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    (L d s : ℕ) (Z : ℝ) :
    clippedIncomingRow D L d s Z D.i₀ = vacuumLaunchRatioMeasure D d s Z := by
  unfold clippedIncomingRow vacuumLaunchRatioMeasure
  congr 1
  funext j
  simp only [pairWeight, clippedRatioPoint, D.ρ_i₀, one_pow, one_mul, div_one,
    min_eq_right (D.pow_le_one' j s)]

theorem selectedIncomingRatioMeasure_le_clipped
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι) (select : ι → Prop) [DecidablePred select]
    (L d s : ℕ) (Z : ℝ) :
    selectedIncomingRatioMeasure D select L d s Z ≤ clippedRatioMeasure D L d s Z := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [selectedIncomingRatioMeasure, clippedRatioMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  exact ENNReal.tsum_le_tsum fun i => by
    by_cases h : select i
    · simp [h, clippedIncomingRow]
    · simp [h]

/-- Exact division of the incoming states into the stationary vacuum,
excited low incoming states, and excited high incoming states. -/
theorem clippedRatioMeasure_eq_vacuum_add_incoming_split
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι) (L d s : ℕ) (Z cap : ℝ) :
    clippedRatioMeasure D L d s Z =
      vacuumLaunchRatioMeasure D d s Z +
        selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ cap < D.ρ i) L d s Z +
        selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap) L d s Z := by
  have hVac : vacuumLaunchRatioMeasure D d s Z =
      Measure.sum (fun i => if i = D.i₀ then clippedIncomingRow D L d s Z i else 0) := by
    ext A hA
    rw [Measure.sum_apply _ hA]
    have hEval (i : ι) :
        (if i = D.i₀ then clippedIncomingRow D L d s Z i else 0) A =
          if i = D.i₀ then clippedIncomingRow D L d s Z i A else 0 := by
      split_ifs
      · rfl
      · simp
    simp_rw [hEval]
    rw [tsum_ite_eq, clippedIncomingRow_vacuum]
  rw [hVac, selectedIncomingRatioMeasure, selectedIncomingRatioMeasure,
    Measure.sum_add_sum, Measure.sum_add_sum]
  change (Measure.sum fun i => clippedIncomingRow D L d s Z i) = _
  congr 1
  funext i
  by_cases hi : i = D.i₀
  · simp [hi]
  by_cases hcap : cap < D.ρ i
  · simp [hi, hcap, not_le_of_gt hcap]
  · simp [hi, hcap, le_of_not_gt hcap]

private theorem selectedIncomingRatioMeasure_le_shorter
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    (select : ι → Prop) [DecidablePred select]
    {L p m d s : ℕ} (hlen : L - d = p + m)
    {cap Z : ℝ} (hcap : 0 ≤ cap) (hZ : 0 ≤ Z) (hρ : ∀ i, select i → D.ρ i ≤ cap) :
    selectedIncomingRatioMeasure D select L d s Z ≤
      ENNReal.ofReal (cap ^ m) • selectedIncomingRatioMeasure D select (p + d) d s Z := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul, selectedIncomingRatioMeasure, selectedIncomingRatioMeasure,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi : select i
  · rw [if_pos hi, if_pos hi]
    rw [clippedIncomingRow, clippedIncomingRow, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
      ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    simp only [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ bot_le
    have hWeight : pairWeight D L d i j ≤ cap ^ m * pairWeight D (p + d) d i j := by
      simp only [pairWeight, hlen, Nat.add_sub_cancel, pow_add]
      calc
        _ ≤ (D.ρ i ^ p * cap ^ m) * (D.ρ j ^ d * D.c i j) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.ρ_nonneg i) (hρ i hi) m) (D.pow_nonneg' i _))
            (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j))
        _ = _ := by ring
    rw [← ENNReal.ofReal_mul (pow_nonneg hcap _), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hWeight hZ)
  · simp [hi]

/-- The high incoming measure is dominated by the same selected measure
on the shortened incoming arm, with factor cap to the removed power.
This is a measure inequality and keeps all outgoing restrictions. -/
theorem highIncomingRatioMeasure_le_shorter
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {L p m d s : ℕ} (hlen : L - d = p + m)
    {cap Z : ℝ} (hcap : 0 ≤ cap) (hZ : 0 ≤ Z) :
    selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap) L d s Z ≤
      ENNReal.ofReal (cap ^ m) •
        selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap) (p + d) d s Z := by
  exact selectedIncomingRatioMeasure_le_shorter D _ hlen hcap hZ fun _ h => h.2

/-- The short-minus-long contrast charges only the loss from lengthening
the incoming arm. In particular the vacuum row cancels on every set. -/
theorem clippedRatioMeasure_add_highIncoming_le_shorter
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {L p m d s : ℕ} (hlen : L - d = p + m)
    {cap Z k : ℝ} (hk : 0 ≤ k) (hZ : 0 ≤ Z)
    (hpay : (1 + k) * cap ^ m ≤ 1) :
    clippedRatioMeasure D L d s Z +
      ENNReal.ofReal k •
        selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap) L d s Z ≤
      clippedRatioMeasure D (p + d) d s Z := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    selectedIncomingRatioMeasure, clippedRatioMeasure, clippedRatioMeasure]
  simp only [Measure.sum_apply _ hA]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  let c := if i ≠ D.i₀ ∧ D.ρ i ≤ cap then 1 + k else 1
  have hc : 0 ≤ c := by
    unfold c
    split_ifs <;> linarith
  have hrow : c * D.ρ i ^ m ≤ 1 := by
    unfold c
    split_ifs with hi
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.ρ_nonneg i) hi.2 m)
        (by linarith)).trans hpay
    · simpa only [one_mul] using D.pow_le_one' i m
  have hcombine :
      (∑' j, (ENNReal.ofReal (pairWeight D L d i j / Z) •
        Measure.dirac (clippedRatioPoint D s i j)) A) +
      ENNReal.ofReal k *
        (if i ≠ D.i₀ ∧ D.ρ i ≤ cap then clippedIncomingRow D L d s Z i else 0) A =
      ENNReal.ofReal c * clippedIncomingRow D L d s Z i A := by
    have hs := Measure.sum_apply (fun j =>
      ENNReal.ofReal (pairWeight D L d i j / Z) •
        Measure.dirac (clippedRatioPoint D s i j)) hA
    rw [← hs]
    change clippedIncomingRow D L d s Z i A + _ = _
    by_cases hi : i ≠ D.i₀ ∧ D.ρ i ≤ cap
    · rw [if_pos hi, show c = 1 + k by simp [c, hi],
        ENNReal.ofReal_add zero_le_one hk, ENNReal.ofReal_one, add_mul, one_mul]
    · simp [c, hi]
  rw [hcombine, clippedIncomingRow, Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [← ENNReal.ofReal_mul hc, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hZ
  simp only [pairWeight, hlen, Nat.add_sub_cancel, pow_add]
  calc
    _ = (c * D.ρ i ^ m) * (D.ρ i ^ p * (D.ρ j ^ d * D.c i j)) := by ring
    _ ≤ 1 * (D.ρ i ^ p * (D.ρ j ^ d * D.c i j)) :=
      mul_le_mul_of_nonneg_right hrow (mul_nonneg (D.pow_nonneg' i _)
        (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j)))
    _ = _ := one_mul _

/-- Adding an incoming time interval scales each whole outgoing row by
its incoming eigenvalue. The outgoing set and partition are fixed. -/
theorem clippedIncomingRow_add_incoming {ι : Type*}
    (D : SpectralPairData ι) (p m d s : ℕ) (Z : ℝ) (i : ι) :
    clippedIncomingRow D (p + m + d) d s Z i =
      ENNReal.ofReal (D.ρ i ^ m) • clippedIncomingRow D (p + d) d s Z i := by
  ext A hA
  unfold clippedIncomingRow
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hA,
    Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left]
  congr 1
  funext j
  simp only [Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [← ENNReal.ofReal_mul (D.pow_nonneg' i _)]
  congr 2
  simp only [pairWeight, Nat.add_sub_cancel, pow_add]
  ring

/-- A second difference of equally spaced incoming lengths controls
high incoming rows on any common outgoing set. The middle reading is
doubled and the original, longest reading carries the high rows. -/
theorem clippedRatioMeasure_highIncoming_le_second_difference
    {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    (p m d s : ℕ) (Z cap k : ℝ) (hcap : 0 ≤ cap) (hcap₁ : cap ≤ 1)
    (hk : 0 ≤ k) (hpay : k * (cap ^ m)^2 ≤ (1 - cap ^ m)^2) :
    2 • clippedRatioMeasure D (p + m + d) d s Z +
      ENNReal.ofReal k •
        selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap)
          (p + (m + m) + d) d s Z ≤
      clippedRatioMeasure D (p + d) d s Z +
        clippedRatioMeasure D (p + (m + m) + d) d s Z := by
  apply Measure.le_iff.mpr
  intro A hA
  have rows (L : ℕ) : clippedRatioMeasure D L d s Z A =
      ∑' i, clippedIncomingRow D L d s Z i A := by
    change (Measure.sum fun i => clippedIncomingRow D L d s Z i) A = _
    exact Measure.sum_apply _ hA
  simp only [two_nsmul, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    rows, selectedIncomingRatioMeasure, Measure.sum_apply _ hA]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [clippedIncomingRow_add_incoming D p m, clippedIncomingRow_add_incoming D p (m+m)]
  have hr := D.pow_nonneg' i m
  let r := D.ρ i ^ m
  change 0 ≤ r at hr
  have hpow : D.ρ i ^ (m + m) = r^2 := by rw [pow_add, pow_two]
  rw [hpow]
  simp only [Measure.smul_apply, smul_eq_mul]
  conv_rhs =>
    arg 1
    rw [← one_mul ((clippedIncomingRow D (p + d) d s Z i) A)]
  by_cases hi : i ≠ D.i₀ ∧ D.ρ i ≤ cap
  · rw [if_pos hi]
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hk, ← add_mul, ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_add (add_nonneg hr hr)
        (mul_nonneg hk (sq_nonneg r)), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (sq_nonneg r)]
    apply mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal _) bot_le
    have hrc : r ≤ cap^m := pow_le_pow_left₀ (D.ρ_nonneg i) hi.2 _
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrc 2) hk
    have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hcap hcap₁))
      (sub_le_sub_left hrc 1) 2
    nlinarith only [h₁, h₂, hpay]
  · rw [if_neg hi]
    simp only [Measure.coe_zero, Pi.zero_apply, mul_zero, add_zero]
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hr hr, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (1-r)]))
      bot_le

/-- The complex slab's excited low incoming measure, on the same Wilson
slice as the full clipped measure and with both mark components. -/
def nativeLowIncomingRatioMeasure (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (cap : ℝ) : Measure ℝ :=
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  selectedIncomingRatioMeasure R (fun i => i ≠ R.i₀ ∧ cap < R.ρ i) (l.val - 2 * w) d s Z +
    selectedIncomingRatioMeasure I (fun i => i ≠ I.i₀ ∧ cap < I.ρ i) (l.val - 2 * w) d s Z

/-- The excited high incoming part of the actual periodic Wilson measure. -/
def nativeHighIncomingRatioMeasure (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (cap : ℝ) : Measure ℝ :=
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  selectedIncomingRatioMeasure R (fun i => i ≠ R.i₀ ∧ R.ρ i ≤ cap) (l.val - 2 * w) d s Z +
    selectedIncomingRatioMeasure I (fun i => i ≠ I.i₀ ∧ I.ρ i ≤ cap) (l.val - 2 * w) d s Z

/-- The shorter incoming leg on the same spatial slice, with the
original period still used in the normalizing partition. -/
def nativeShorterIncomingRatioMeasure (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (p d s : ℕ) : Measure ℝ :=
  clippedRatioMeasure (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (p + d) d s (normPartition l hβ l.val) +
    clippedRatioMeasure (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (p + d) d s (normPartition l hβ l.val)

/-- At least two incoming unmarked steps make the shortened marked measure
finite, with the original positive-period normalization. -/
theorem nativeShorterIncomingRatioMeasure_isFinite
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) {p : ℕ} (hp : 2 ≤ p) (d s : ℕ) :
    IsFiniteMeasure (nativeShorterIncomingRatioMeasure l hβ F p d s) := by
  let Z := normPartition l hβ l.val
  have hZ : 0 ≤ Z :=
    tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  letI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    (show 2 ≤ p + d - d by omega) s hZ
  letI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    (show 2 ≤ p + d - d by omega) s hZ
  unfold nativeShorterIncomingRatioMeasure
  infer_instance

#print axioms clippedIncomingRow_vacuum
#print axioms clippedIncomingRow_add_incoming
#print axioms nativeShorterIncomingRatioMeasure_isFinite

/-- The three measures recover the original periodic Wilson measure exactly. -/
theorem nativeClippedRatioMeasure_eq_vacuum_add_low_add_high
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (cap : ℝ) :
    nativeClippedRatioMeasure l hβ F d s =
      nativeVacuumLaunchRatioMeasure l hβ F d s +
        nativeLowIncomingRatioMeasure l hβ F d s cap +
        nativeHighIncomingRatioMeasure l hβ F d s cap := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  let L := l.val - 2 * w
  simp only [nativeClippedRatioMeasure, nativeVacuumLaunchRatioMeasure,
    nativeLowIncomingRatioMeasure, nativeHighIncomingRatioMeasure]
  rw [clippedRatioMeasure_eq_vacuum_add_incoming_split R L d s Z cap,
    clippedRatioMeasure_eq_vacuum_add_incoming_split I L d s Z cap, add_add_add_comm,
    add_add_add_comm (vacuumLaunchRatioMeasure R d s Z)]

/-- The excess of the shorter measure over the original pays for the
high incoming rows and leaves the common vacuum row exactly canceled.
Both measures use the original periodic partition. -/
theorem nativeClippedRatioMeasure_add_highIncoming_le_shorter
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w)
    (hlen : l.val - 2 * w - d = p + m) {a E : ℝ} (ht : 0 ≤ E * (a * (m : ℝ))) :
    nativeClippedRatioMeasure l hβ F d s +
      ENNReal.ofReal (Real.exp (E * (a * (m : ℝ))) - 1) •
        nativeHighIncomingRatioMeasure l hβ F d s (Real.exp (-(a * E))) ≤
      nativeShorterIncomingRatioMeasure l hβ F p d s := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  let cap := Real.exp (-(a * E))
  let k := Real.exp (E * (a * (m : ℝ))) - 1
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => R.pow_nonneg' i _)
  have hk : 0 ≤ k := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have hpay : (1 + k) * cap ^ m ≤ 1 := by
    unfold k cap
    rw [show 1 + (Real.exp (E * (a * (m : ℝ))) - 1) = Real.exp (E * (a * (m : ℝ))) by ring,
      ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show E * (a * (m : ℝ)) + (m : ℝ) * -(a * E) = 0 by ring, Real.exp_zero]
  simp only [nativeClippedRatioMeasure, nativeHighIncomingRatioMeasure,
    nativeShorterIncomingRatioMeasure, smul_add]
  rw [add_add_add_comm]
  exact add_le_add
    (clippedRatioMeasure_add_highIncoming_le_shorter R hlen hk hZ hpay)
    (clippedRatioMeasure_add_highIncoming_le_shorter I hlen hk hZ hpay)

/-- Shorten the incoming arm by one and two equal physical intervals,
holding the outgoing arm and original Wilson partition fixed. The
second difference pays the high incoming measure on every outgoing set. -/
theorem nativeHighIncoming_le_second_difference
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + (m + m))
    {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) :
    2 • nativeShorterIncomingRatioMeasure l hβ F (p + m) d s +
      ENNReal.ofReal ((Real.exp (E * (a * (m : ℝ))) - 1)^2) •
        nativeHighIncomingRatioMeasure l hβ F d s (Real.exp (-(a * E))) ≤
      nativeShorterIncomingRatioMeasure l hβ F p d s +
        nativeClippedRatioMeasure l hβ F d s := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  let t := E * (a * (m : ℝ))
  let cap := Real.exp (-(a * E))
  let k := (Real.exp t - 1)^2
  have hcap : 0 ≤ cap := (Real.exp_pos _).le
  have hcap₁ : cap ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha hE))
  have hcapPow : cap ^ m = Real.exp (-t) := by
    unfold cap t
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpay : k * (cap ^ m)^2 ≤ (1 - cap ^ m)^2 := by
    rw [hcapPow]
    change (Real.exp t - 1)^2 * Real.exp (-t)^2 ≤ (1 - Real.exp (-t))^2
    rw [← mul_pow, sub_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hL : l.val - 2*w = p + (m+m) + d := by omega
  simp only [nativeShorterIncomingRatioMeasure, nativeHighIncomingRatioMeasure,
    nativeClippedRatioMeasure, smul_add, hL]
  rw [add_add_add_comm, add_add_add_comm (clippedRatioMeasure _ _ _ _ _)]
  exact add_le_add
    (clippedRatioMeasure_highIncoming_le_second_difference R p m d s Z cap k
      hcap hcap₁ (sq_nonneg _) hpay)
    (clippedRatioMeasure_highIncoming_le_second_difference I p m d s Z cap k
      hcap hcap₁ (sq_nonneg _) hpay)

#print axioms clippedRatioMeasure_highIncoming_le_second_difference
#print axioms nativeHighIncoming_le_second_difference

private theorem nativeLowIncomingRatioMeasure_le_nativeClipped (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (d s : ℕ) (cap : ℝ) :
    nativeLowIncomingRatioMeasure l hβ F d s cap ≤ nativeClippedRatioMeasure l hβ F d s := by
  unfold nativeLowIncomingRatioMeasure nativeClippedRatioMeasure
  exact add_le_add (selectedIncomingRatioMeasure_le_clipped _ _ _ _ _ _)
    (selectedIncomingRatioMeasure_le_clipped _ _ _ _ _ _)

/-- Split the actual normalized Wilson transition measure using a
physical incoming cutoff. High incoming states pay an exponential in the
removed incoming time and may be evaluated on the same shell of the
shortened mark, rather than using the full shortened marked mass. -/
theorem nativeClippedRatioMeasure_le_vacuum_add_lowIncoming_add_shorter
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w)
    (hlen : l.val - 2 * w - d = p + m) (mesh Ein : ℝ) :
    nativeClippedRatioMeasure l hβ F d s ≤
      nativeVacuumLaunchRatioMeasure l hβ F d s +
        nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(mesh * Ein))) +
        ENNReal.ofReal (Real.exp (-(Ein * (mesh * (m : ℝ))))) •
          nativeShorterIncomingRatioMeasure l hβ F p d s := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let cap := Real.exp (-(mesh * Ein))
  let Z := normPartition l hβ l.val
  let L := l.val - 2 * w
  have hcap : 0 ≤ cap := (Real.exp_pos _).le
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => R.pow_nonneg' i _)
  have hExp : cap ^ m = Real.exp (-(Ein * (mesh * (m : ℝ)))) := by
    dsimp [cap]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h (D : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :
      clippedRatioMeasure D L d s Z ≤
        vacuumLaunchRatioMeasure D d s Z +
          selectedIncomingRatioMeasure D (fun i => i ≠ D.i₀ ∧ cap < D.ρ i) L d s Z +
          ENNReal.ofReal (cap ^ m) • clippedRatioMeasure D (p + d) d s Z := by
    rw [clippedRatioMeasure_eq_vacuum_add_incoming_split D _ _ _ _ cap]
    refine add_le_add le_rfl ((highIncomingRatioMeasure_le_shorter D hlen hcap hZ).trans ?_)
    have hSel := selectedIncomingRatioMeasure_le_clipped D
      (fun i => i ≠ D.i₀ ∧ D.ρ i ≤ cap) (p + d) d s Z
    apply Measure.le_iff.mpr
    intro A _hA
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hSel A) bot_le
  have hSum := add_le_add (h R) (h I)
  rw [hExp] at hSum
  simp only [nativeClippedRatioMeasure, nativeVacuumLaunchRatioMeasure, nativeLowIncomingRatioMeasure,
    nativeShorterIncomingRatioMeasure] 
  rw [smul_add, add_add_add_comm (vacuumLaunchRatioMeasure R d s Z)
    (vacuumLaunchRatioMeasure I d s Z), ← add_add_add_comm]
  exact hSum

private theorem shorterClipped_measureReal_univ {ι : Type*} [DecidableEq ι]
    (D : SpectralPairData ι) {p d s : ℕ} (hp : 2 ≤ p) {Z : ℝ} (hZ : 0 ≤ Z) :
    (clippedRatioMeasure D (p + d) d s Z).real univ = D.numer p d / Z := by
  rw [measureReal_def, clippedRatioMeasure_mass D (by omega) s hZ]
  have hSum : (∑' i, ∑' j, pairWeight D (p + d) d i j) = D.numer p d := by
    unfold SpectralPairData.numer
    congr 1
    funext i
    change (∑' j, D.ρ i ^ (p + d - d) * (D.ρ j ^ d * D.c i j)) = D.ρ i ^ p * D.inner d i
    rw [Nat.add_sub_cancel, tsum_mul_left]
    rfl
  rw [hSum, ENNReal.toReal_ofReal]
  exact div_nonneg (tsum_nonneg fun i => mul_nonneg (D.pow_nonneg' i _) (D.inner_nonneg d i)) hZ

/-- The unrestricted shorter transition measure is the already measured
shorter marked partial partition in the original normalization. -/
theorem nativeShorterIncomingRatioMeasure_real_univ_eq_complexShorterMarked
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p) :
    (nativeShorterIncomingRatioMeasure l hβ F p d s).real univ = complexShorterMarked l hβ F p d := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => R.pow_nonneg' i _)
  haveI := clippedRatioMeasure_isFinite R (show 2 ≤ p + d - d by omega) s hZ
  haveI := clippedRatioMeasure_isFinite I (show 2 ≤ p + d - d by omega) s hZ
  change ((clippedRatioMeasure R (p + d) d s Z + clippedRatioMeasure I (p + d) d s Z) univ).toReal =
    (R.numer p d + I.numer p d) / Z
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change (clippedRatioMeasure R (p + d) d s Z).real univ +
    (clippedRatioMeasure I (p + d) d s Z).real univ = _
  rw [shorterClipped_measureReal_univ R hp hZ, shorterClipped_measureReal_univ I hp hZ, add_div]

/-- The original shell is bounded by the vacuum and low incoming
contributions plus the relative growth of that same shell under incoming
shortening. Every row with incoming normalized eigenvalue one cancels
from the difference on every tested set. -/
theorem nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_contrast
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w)
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m)
    {a E : ℝ} (ht : 0 < E * (a * (m : ℝ))) (A : Set ℝ) :
    (nativeClippedRatioMeasure l hβ F d s).real A ≤
      (nativeVacuumLaunchRatioMeasure l hβ F d s).real A +
        (nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(a * E)))).real A +
        ((nativeShorterIncomingRatioMeasure l hβ F p d s).real A -
          (nativeClippedRatioMeasure l hβ F d s).real A) /
            (Real.exp (E * (a * (m : ℝ))) - 1) := by
  let μ := nativeClippedRatioMeasure l hβ F d s
  let V := nativeVacuumLaunchRatioMeasure l hβ F d s
  let cap := Real.exp (-(a * E))
  let D := nativeLowIncomingRatioMeasure l hβ F d s cap
  let H := nativeHighIncomingRatioMeasure l hβ F d s cap
  let S := nativeShorterIncomingRatioMeasure l hβ F p d s
  let k := Real.exp (E * (a * (m : ℝ))) - 1
  have hk : 0 < k := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hsplit : μ = V + D + H :=
    nativeClippedRatioMeasure_eq_vacuum_add_low_add_high l hβ F d s cap
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  letI : IsFiniteMeasure V := isFiniteMeasure_of_le μ
    (nativeVacuumLaunchRatioMeasure_le_nativeClippedRatioMeasure l hβ F d s)
  letI : IsFiniteMeasure D := isFiniteMeasure_of_le μ
    (nativeLowIncomingRatioMeasure_le_nativeClipped l hβ F d s cap)
  letI : IsFiniteMeasure H := isFiniteMeasure_of_le μ (by
    apply Measure.le_iff.mpr
    intro B _hB
    rw [hsplit, Measure.add_apply]
    simpa only [zero_add] using
      (add_le_add_left (show 0 ≤ (V + D) B from bot_le) (H B)))
  letI : IsFiniteMeasure S := by
    let Z := normPartition l hβ l.val
    have hZ : 0 ≤ Z :=
      tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
    haveI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
      (show 2 ≤ p + d - d by omega) s hZ
    haveI := clippedRatioMeasure_isFinite (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
      (show 2 ≤ p + d - d by omega) s hZ
    unfold S nativeShorterIncomingRatioMeasure
    infer_instance
  have hmass : μ.real A = V.real A + D.real A + H.real A := by
    rw [measureReal_def, hsplit, Measure.add_apply, Measure.add_apply,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top V A, measure_ne_top D A⟩)
        (measure_ne_top H A),
      ENNReal.toReal_add (measure_ne_top V A) (measure_ne_top D A)]
    rfl
  have hbound : (μ + ENNReal.ofReal k • H) A ≤ S A :=
    nativeClippedRatioMeasure_add_highIncoming_le_shorter l hβ (s := s) F hlen ht.le A
  have hreal := ENNReal.toReal_mono (measure_ne_top S A) hbound
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top μ A)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top H A)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le] at hreal
  change μ.real A + k * H.real A ≤ S.real A at hreal
  have hh : H.real A ≤ (S.real A - μ.real A) / k := by
    apply (le_div_iff₀ hk).mpr
    linarith only [hreal]
  exact hmass.le.trans (add_le_add_right hh _)

/-- A relative physical growth rate γ costs at most γ/E times the
original mass. The loss is independent of how many positive incoming
steps are available to remove. This applies to the same shell on both
cylinders, with the original periodic partition. -/
theorem nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_rate
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w)
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m)
    {a E γ : ℝ} (hE : 0 < E) (ht : 0 < a * (m : ℝ)) (hγ : 0 ≤ γ) (hγE : γ ≤ E)
    (A : Set ℝ)
    (hgrowth : (nativeShorterIncomingRatioMeasure l hβ F p d s).real A ≤
      Real.exp (γ * (a * (m : ℝ))) * (nativeClippedRatioMeasure l hβ F d s).real A) :
    (nativeClippedRatioMeasure l hβ F d s).real A ≤
      (nativeVacuumLaunchRatioMeasure l hβ F d s).real A +
        (nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(a * E)))).real A +
        (γ / E) * (nativeClippedRatioMeasure l hβ F d s).real A := by
  let t := a * (m : ℝ)
  let u := γ / E
  let M := (nativeClippedRatioMeasure l hβ F d s).real A
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hu : 0 ≤ u := div_nonneg hγ hE.le
  have hu₁ : u ≤ 1 := (div_le_one hE).mpr hγE
  have hEt : 0 < E * t := mul_pos hE ht
  have hk : 0 < Real.exp (E * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hEt)
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (E * t))
    (sub_nonneg.mpr hu₁) hu (sub_add_cancel (1 : ℝ) u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have het : u * (E * t) = γ * t := by
    rw [← mul_assoc, div_mul_cancel₀ _ hE.ne']
  rw [het] at hconv
  have hcoef : (Real.exp (γ * t) - 1) / (Real.exp (E * t) - 1) ≤ u :=
    (div_le_iff₀ hk).mpr (by linarith only [hconv])
  have hcontrast : ((nativeShorterIncomingRatioMeasure l hβ F p d s).real A - M) /
        (Real.exp (E * t) - 1) ≤ u * M := by
    calc
      _ ≤ ((Real.exp (γ * t) - 1) * M) / (Real.exp (E * t) - 1) :=
        div_le_div_of_nonneg_right (by linarith only [hgrowth]) hk.le
      _ = ((Real.exp (γ * t) - 1) / (Real.exp (E * t) - 1)) * M := by
        rw [mul_div_right_comm]
      _ ≤ u * M := mul_le_mul_of_nonneg_right hcoef hM
  exact (nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_contrast
    l hβ F hp hlen hEt A).trans (add_le_add_right hcontrast _)

/-- On a chosen ratio set, use the physical mesh, threshold, and positive
step count to evaluate the same-window shortening contrast. -/
theorem nativeClippedRatioMeasure_le_vacuum_add_lowIncoming_add_growth
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p)
    (hlen : l.val - 2 * w - d = p + m) {a E : ℝ} (ha : 0 < a) (hE : 0 < E)
    (hm : 0 < m) (A : Set ℝ) :
    let V := nativeVacuumLaunchRatioMeasure l hβ F d s
    let D := nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(a * E)))
    let S := nativeShorterIncomingRatioMeasure l hβ F p d s
    let μ := nativeClippedRatioMeasure l hβ F d s
    μ.real A ≤ V.real A + D.real A +
      (S.real A - μ.real A) / (Real.exp (E * (a * (m : ℝ))) - 1) := by
  exact nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_contrast l hβ F hp
    hlen (mul_pos hE (mul_pos ha (by exact_mod_cast hm))) A

/-- For a measured outgoing shell the high incoming remainder is
controlled by the shortened mass of precisely that shell, normalized
throughout by the original full Wilson partition. -/
theorem nativeClippedRatioMeasure_shell_le_vacuum_add_lowIncoming_add_shorter
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w)
    (hp : 2 ≤ p) (hlen : l.val - 2 * w - d = p + m) (mesh Ein τ A B : ℝ) :
    let E := forwardRatioBand τ A B
    (nativeClippedRatioMeasure l hβ F d s).real E ≤
      (nativeVacuumLaunchRatioMeasure l hβ F d s).real E +
      (nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(mesh * Ein)))).real E +
      Real.exp (-(Ein * (mesh * (m : ℝ)))) *
        (nativeShorterIncomingRatioMeasure l hβ F p d s).real E := by
  let E := forwardRatioBand τ A B
  let μ := nativeClippedRatioMeasure l hβ F d s
  let V := nativeVacuumLaunchRatioMeasure l hβ F d s
  let D := nativeLowIncomingRatioMeasure l hβ F d s (Real.exp (-(mesh * Ein)))
  let S := nativeShorterIncomingRatioMeasure l hβ F p d s
  let c := Real.exp (-(Ein * (mesh * (m : ℝ))))
  let Z := normPartition l hβ l.val
  have hZ : 0 ≤ Z :=
    tsum_nonneg (fun i => (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).pow_nonneg' i _)
  letI : IsFiniteMeasure μ := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  letI : IsFiniteMeasure V := isFiniteMeasure_of_le μ
    (nativeVacuumLaunchRatioMeasure_le_nativeClippedRatioMeasure l hβ F d s)
  letI : IsFiniteMeasure D := isFiniteMeasure_of_le μ
    (nativeLowIncomingRatioMeasure_le_nativeClipped l hβ F d s _)
  have hShort (X : SpectralPairData (physPosIdx (NovSpatialTorus l) hβ)) :
      IsFiniteMeasure (clippedRatioMeasure X (p + d) d s Z) :=
    clippedRatioMeasure_isFinite X (by omega) s hZ
  letI : IsFiniteMeasure S := by
    unfold S nativeShorterIncomingRatioMeasure
    haveI := hShort (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant)
    haveI := hShort (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant)
    infer_instance
  have hmeasure : μ E ≤ V E + D E + ENNReal.ofReal c * S E := by
    have h := (nativeClippedRatioMeasure_le_vacuum_add_lowIncoming_add_shorter
      l hβ (s := s) F hlen mesh Ein) E
    simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using h
  have hfinite : V E + D E + ENNReal.ofReal c * S E ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  change (μ E).toReal ≤ (V E).toReal + (D E).toReal + c * (S E).toReal
  have h := ENNReal.toReal_mono hfinite hmeasure
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

/-- A low incoming row in a bounded forward shell has a low absolute
outgoing energy as well. Both energies refer to the same one-step
normalized transfer eigenvalues. -/
theorem lowIncoming_ratioBand_outgoing_lower {ι : Type*} (D : SpectralPairData ι)
    {s : ℕ} (hs : s ≠ 0) (i j : ι) {mesh Ein L U : ℝ}
    (hin : Real.exp (-(mesh * Ein)) < D.ρ i)
    (hBand : clippedRatioPoint D s i j ∈ forwardRatioBand ((s : ℝ) * mesh) L U) :
    Real.exp (-(mesh * (Ein + U))) < D.ρ j := by
  let q := Real.exp (-mesh * U)
  have hi : 0 < D.ρ i := (Real.exp_pos _).trans hin
  have hr : 0 ≤ D.ρ j / D.ρ i := div_nonneg (D.ρ_nonneg j) hi.le
  have hExp : Real.exp (-((s : ℝ) * mesh) * U) = q ^ s := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hqPow : q ^ s ≤ (D.ρ j / D.ρ i) ^ s :=
    (hExp ▸ hBand.1).trans (min_le_right _ _)
  have hq := (pow_le_pow_iff_left₀ (Real.exp_pos _).le hr hs).mp hqPow
  have hmul : q * D.ρ i ≤ D.ρ j := (le_div_iff₀ hi).mp hq
  calc
    _ = q * Real.exp (-(mesh * Ein)) := by
      unfold q
      rw [← Real.exp_add]
      congr 1
      ring
    _ < q * D.ρ i := mul_lt_mul_of_pos_left hin (Real.exp_pos _)
    _ ≤ _ := hmul

#print axioms nativeClippedRatioMeasure_le_vacuum_add_lowIncoming_add_growth
#print axioms lowIncoming_ratioBand_outgoing_lower
#print axioms nativeShorterIncomingRatioMeasure_real_univ_eq_complexShorterMarked
#print axioms clippedRatioMeasure_eq_vacuum_add_incoming_split
#print axioms highIncomingRatioMeasure_le_shorter
#print axioms nativeClippedRatioMeasure_shell_le_vacuum_add_lowIncoming_add_shorter
#print axioms nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_contrast
#print axioms nativeClippedRatioMeasure_real_le_vacuum_add_lowIncoming_add_rate

/-- A lower conversion factor from ordinary shorter-cylinder normalization
to the original vacuum-normalized partition. It uses bare purities only. -/
def cylinderRatioLower (l : ℕ+) (β : ℝ) (R T : ℕ+) : ℝ :=
  Real.sqrt (cylinderPurity l (β := β) T / cylinderPurity l (β := β) R)

/-- An upper conversion factor. The additional purity is at twice the
shorter period on the same spatial slice and at the same coupling. -/
def cylinderRatioUpper (l : ℕ+) (β : ℝ) (R T : ℕ+) : ℝ :=
  Real.sqrt (cylinderPurity l (β := β) T / cylinderPurity l (β := β) R *
    (cylinderPurity l (β := β) ⟨2*R.val, Nat.mul_pos (by decide) R.pos⟩)⁻¹)

theorem cylinderRatio_bounds_of_purity (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    (R T : ℕ+) (hR : 2 ≤ R.val) (hRT : R.val ≤ T.val) :
    cylinderRatioLower l β R T ≤ normPartition l hβ R.val / normPartition l hβ T.val ∧
    normPartition l hβ R.val / normPartition l hβ T.val ≤ cylinderRatioUpper l β R T := by
  let Z := normPartition l hβ
  let P := cylinderPurity l (β := β)
  let U : ℕ+ := ⟨2*R.val, Nat.mul_pos (by decide) R.pos⟩
  have pos (n : ℕ) (hn : 2 ≤ n) : 0 < Z n :=
    zero_lt_one.trans_le (one_le_normPartition_at l hβ hn)
  have hT := hR.trans hRT
  have hR₂ : 2 ≤ 2*R.val := by omega
  have hT₂ : 2 ≤ 2*T.val := by omega
  have hPr : P R = Z (2*R.val)/(Z R.val)^2 := cylinderPurity_eq_normPartition l hβ R hR
  have hPt : P T = Z (2*T.val)/(Z T.val)^2 := cylinderPurity_eq_normPartition l hβ T hT
  have hp : 0 ≤ P T / P R := by
    rw [hPr, hPt]
    exact div_nonneg (div_nonneg (pos _ hT₂).le (sq_nonneg _))
      (div_nonneg (pos _ hR₂).le (sq_nonneg _))
  have hs : (Z R.val / Z T.val)^2 =
      P T / P R * (Z (2*R.val) / Z (2*T.val)) := by
    rw [hPr, hPt]
    field_simp [(pos _ hR).ne', (pos _ hT).ne', (pos _ hR₂).ne', (pos _ hT₂).ne']
  have hlow : 1 ≤ Z (2*R.val) / Z (2*T.val) :=
    (one_le_div (pos _ hT₂)).mpr (normPartition_antitone l hβ hR₂ (by omega))
  have hhigh : Z (2*R.val) / Z (2*T.val) ≤ (P U)⁻¹ :=
    (div_le_self (pos _ hR₂).le (one_le_normPartition_at l hβ hT₂)).trans
      (normPartition_le_invCylinderPurity l hβ U hR₂)
  have hratio : 0 ≤ Z R.val / Z T.val := div_nonneg (pos _ hR).le (pos _ hT).le
  have hleft : P T / P R ≤ (Z R.val / Z T.val)^2 := by
    rw [hs]
    exact le_mul_of_one_le_right hp hlow
  have hright : (Z R.val / Z T.val)^2 ≤ P T / P R * (P U)⁻¹ := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left hhigh hp
  exact ⟨Real.sqrt_le_iff.mpr ⟨hratio, hleft⟩,
    (Real.le_sqrt hratio ((sq_nonneg _).trans hright)).mpr hright⟩

#print axioms cylinderRatio_bounds_of_purity

private theorem shorterIncoming_isFinite (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β)
    {w p d s : ℕ} (F : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p) :
    IsFiniteMeasure (nativeShorterIncomingRatioMeasure l hβ F p d s) := by
  let R := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let I := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  let Z := normPartition l hβ l.val
  have hZ : 0 ≤ Z := tsum_nonneg (fun i => R.pow_nonneg' i _)
  haveI := clippedRatioMeasure_isFinite R (show 2 ≤ p+d-d by omega) s hZ
  haveI := clippedRatioMeasure_isFinite I (show 2 ≤ p+d-d by omega) s hZ
  unfold nativeShorterIncomingRatioMeasure
  infer_instance

/-- Ordinary reflected returns on three rectangular cylinders and bare
purity ratios bound the high incoming term on every outgoing set. The
comparison relaxes the outgoing restriction on the measured contrast. -/
theorem nativeHighIncoming_le_observable_purity_contrast
    (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w p d s m : ℕ}
    (F : ComplexSlabMark (NovSpatialTorus l) w) (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hlen : l.val = 2*w+d+p+(m+m))
    {a E : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E) (A : Set ℝ) :
    let R : ℕ+ := ⟨2*w+d+p, by omega⟩
    let S : ℕ+ := ⟨2*w+d+(p+m), by omega⟩
    let k := (Real.exp (E*(a*(m:ℝ)))-1)^2
    k * (nativeHighIncomingRatioMeasure l hβ F d s (Real.exp (-(a*E)))).real A ≤
      cylinderRatioUpper l β R l * complexCylinderPair l (β := β) F R.val d (by dsimp [R]; omega) +
        complexCylinderPair l (β := β) F l.val d (by omega) -
        2 * (cylinderRatioLower l β S l *
          complexCylinderPair l (β := β) F S.val d (by dsimp [S]; omega)) := by
  intro R S k
  let W := nativeClippedRatioMeasure l hβ F d s
  let H := nativeHighIncomingRatioMeasure l hβ F d s (Real.exp (-(a*E)))
  let B := nativeShorterIncomingRatioMeasure l hβ F (p+m) d s
  let C := nativeShorterIncomingRatioMeasure l hβ F p d s
  letI : IsFiniteMeasure W := nativeClippedRatioMeasure_isFinite l hβ F (by omega) s
  letI : IsFiniteMeasure H := isFiniteMeasure_of_le W (by
    apply Measure.le_iff.mpr
    intro T _
    change H T ≤ nativeClippedRatioMeasure l hβ F d s T
    rw [nativeClippedRatioMeasure_eq_vacuum_add_low_add_high _ _ _ _ _ (Real.exp (-(a*E)))]
    simp only [Measure.add_apply]
    exact le_add_of_nonneg_left bot_le)
  letI : IsFiniteMeasure B := shorterIncoming_isFinite l hβ F (by omega)
  letI : IsFiniteMeasure C := shorterIncoming_isFinite l hβ F hp
  have hb : (B+B+ENNReal.ofReal k • H) univ ≤ (C+W) univ := by
    simpa only [two_nsmul] using
      nativeHighIncoming_le_second_difference l hβ (s := s) F hp (by omega) ha hE univ
  have hReal := ENNReal.toReal_mono (measure_ne_top (C+W) univ) hb
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_add (measure_ne_top (B+B) univ)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top H univ)),
    Measure.add_apply, ENNReal.toReal_add (measure_ne_top B _) (measure_ne_top B _),
    Measure.add_apply, ENNReal.toReal_add (measure_ne_top C _) (measure_ne_top W _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hReal
  change B.real univ + B.real univ + k * H.real univ ≤ C.real univ + W.real univ at hReal
  have hmono : H.real A ≤ H.real univ :=
    ENNReal.toReal_mono (measure_ne_top H univ) (measure_mono (subset_univ A))
  have hC : C.real univ = (normPartition l hβ R.val / normPartition l hβ l.val) *
      complexCylinderPair l (β := β) F R.val d (by dsimp [R]; omega) := by
    exact (nativeShorterIncomingRatioMeasure_real_univ_eq_complexShorterMarked l hβ F hp).trans
      (complexShorterMarked_eq_cylinderPair l hβ F hp hd rfl)
  have hB : B.real univ = (normPartition l hβ S.val / normPartition l hβ l.val) *
      complexCylinderPair l (β := β) F S.val d (by dsimp [S]; omega) := by
    exact (nativeShorterIncomingRatioMeasure_real_univ_eq_complexShorterMarked l hβ F
      (by omega : 2 ≤ p+m)).trans (complexShorterMarked_eq_cylinderPair l hβ F (by omega) hd rfl)
  have hW : W.real univ = complexCylinderPair l (β := β) F l.val d (by omega) := by
    let q := p+(m+m)
    have hq : l.val-2*w = q+d := by dsimp [q]; omega
    have hfit : l.val = 2*w+d+q := by dsimp [q]; omega
    have heq : W = nativeShorterIncomingRatioMeasure l hβ F q d s := by
      simp only [W, nativeClippedRatioMeasure, nativeShorterIncomingRatioMeasure, hq]
    rw [heq, nativeShorterIncomingRatioMeasure_real_univ_eq_complexShorterMarked l hβ F
      (show 2 ≤ q by dsimp [q]; omega),
      complexShorterMarked_eq_cylinderPair l hβ F (show 2 ≤ q by dsimp [q]; omega) hd hfit,
      div_self (show normPartition l hβ l.val ≠ 0 by
        exact ne_of_gt (zero_lt_one.trans_le (one_le_normPartition_at l hβ (by omega)))),
      one_mul]
  have hCu := mul_le_mul_of_nonneg_right
    (cylinderRatio_bounds_of_purity l hβ R l (by dsimp [R]; omega) (by dsimp [R]; omega)).2
    (complexCylinderPair_nonneg l hβ F (R := R.val) (by dsimp [R]; omega) hd)
  have hBl := mul_le_mul_of_nonneg_right
    (cylinderRatio_bounds_of_purity l hβ S l (by dsimp [S]; omega) (by dsimp [S]; omega)).1
    (complexCylinderPair_nonneg l hβ F (R := S.val) (by dsimp [S]; omega) hd)
  rw [← hC] at hCu
  rw [← hB] at hBl
  have hH := mul_le_mul_of_nonneg_left hmono (sq_nonneg _ : 0 ≤ k)
  rw [hW] at hReal
  linarith only [hReal, hCu, hBl, hH]

#print axioms nativeHighIncoming_le_observable_purity_contrast

/-- The two oriented contributions of one real self-adjoint off-diagonal
mark in a diagonal transfer basis. The multiplier is a squared matrix
element, with any shared partition denominator omitted. -/
def reciprocalPairReturn (x y c : ℝ) (period lag : ℕ) : ℝ :=
  c * (x ^ (period - lag) * y ^ lag + y ^ (period - lag) * x ^ lag)

/-- The periodic reflected pair contributes a forward difference and
its wraparound counterpart with opposite signs. -/
theorem reciprocalPairReturn_unit_first_difference (r : ℝ) {period lag : ℕ}
    (hfit : lag + 1 ≤ period) :
    reciprocalPairReturn 1 r 1 period lag - reciprocalPairReturn 1 r 1 period (lag+1) =
      (1-r) * (r^lag - r^(period-lag-1)) := by
  unfold reciprocalPairReturn
  simp only [one_pow, one_mul, mul_one]
  have hp : r^(period-lag) = r^(period-lag-1)*r := by
    nth_rw 1 [show period-lag = (period-lag-1)+1 by omega]
    exact pow_succ _ _
  rw [hp, show period-(lag+1) = period-lag-1 by omega, pow_succ r lag]
  ring

/-- At one period, every return of a mark coupling the vacuum to
the eigenvalue r equals that of a suitable mark coupling r to r².
Both marks can use the same diagonal transfer spectrum and partition.
Their common forward ratio is r, while their incoming energies differ. -/
theorem reciprocalPairReturn_vacuum_excited_ambiguous (r : ℝ)
    {period d : ℕ} (hd : d ≤ period) :
    reciprocalPairReturn 1 r (r ^ period) period d =
      reciprocalPairReturn r (r^2) 1 period d := by
  let q := period-d
  have hqd : q + d = period := by dsimp [q]; omega
  change r^period * (1^q * r^d + r^q * 1^d) =
    1 * (r^q * (r^2)^d + (r^2)^q * r^d)
  rw [← hqd, pow_add]
  simp only [one_pow, one_mul, mul_one, pow_two]
  ring

/-- One shortened reading already separates the two explanations if
the marks and the original partition normalization are held fixed. -/
theorem reciprocalPairReturn_shortening_separates {r : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) {period m d : ℕ}
    (hm : 0 < m) (hfit : m + d ≤ period) :
    reciprocalPairReturn 1 r (r^period) (period-m) d <
      reciprocalPairReturn r (r^2) 1 (period-m) d := by
  have hd : d ≤ period-m := by omega
  rw [← reciprocalPairReturn_vacuum_excited_ambiguous r hd]
  unfold reciprocalPairReturn
  simp only [one_pow, one_mul, mul_one]
  apply mul_lt_mul_of_pos_right _ (add_pos (pow_pos hr _) (pow_pos hr _))
  rw [show period = period-m+m by omega, pow_add, Nat.add_sub_cancel]
  exact mul_lt_of_lt_one_right (pow_pos hr _) (pow_lt_one₀ hr.le hr₁ hm.ne')

/-- Against the original normalization, the incoming second difference
of the forward vacuum launch is zero, while that of the ambiguous
excited row is strictly positive after a nonempty shortening. -/
theorem reciprocalPairReturn_incoming_curvature_separates
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (p m d : ℕ) (hm : 0 < m) :
    (let V := fun q : ℕ => (r^(p+(m+m)+d)) * (1:ℝ)^q * r^d
     V p - 2 * V (p+m) + V (p+(m+m)) = 0) ∧
    (let H := fun q : ℕ => r^q * (r^2)^d
     0 < H p - 2 * H (p+m) + H (p+(m+m))) := by
  constructor
  · dsimp only
    simp only [one_pow, mul_one]
    ring
  · dsimp only
    rw [pow_add r p m, pow_add r p (m+m), pow_add r m m]
    have heq : r^p * (r^2)^d -
          2 * (r^p * r^m * (r^2)^d) + r^p * (r^m * r^m) * (r^2)^d =
        (r^p * (r^2)^d) * (1-r^m)^2 := by ring
    rw [heq]
    exact mul_pos (mul_pos (pow_pos hr _) (pow_pos (sq_pos_of_pos hr) _))
      (sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hr.le hr₁ hm.ne')))

#print axioms reciprocalPairReturn_unit_first_difference
#print axioms reciprocalPairReturn_vacuum_excited_ambiguous
#print axioms reciprocalPairReturn_shortening_separates
#print axioms reciprocalPairReturn_incoming_curvature_separates

end NovemberBridge.WilsonShorterIncomingShell
