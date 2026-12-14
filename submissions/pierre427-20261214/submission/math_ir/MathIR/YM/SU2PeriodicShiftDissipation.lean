/-
scope: exploratory_research
formal_target: domination of the finite-period transfer spectral shift by the one-step
  dissipation, including asymmetric physical-to-full-spectrum coefficients, zero-spectrum
  terms, and summability under the pure-power trace bound
what_it_does_not_establish: the raw or gauge-invariant marked Wilson trace representation,
  buffer screening,
  or a positive lower bound on physical dissipation
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathIR.YM.SU2PeriodicShiftDissipation

/-- The two powers in the cyclic trace split at the time lag. Zero modes are retained. -/
def shiftTerm (period lag : ℕ) (x y : ℝ) : ℝ :=
  (x ^ lag - y ^ lag) * (x ^ (period - lag) - y ^ (period - lag))

private theorem shiftTerm_swap (period lag : ℕ) (x y : ℝ) :
    shiftTerm period lag x y = shiftTerm period lag y x := by
  unfold shiftTerm
  ring

theorem shiftTerm_nonneg (period lag : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ shiftTerm period lag x y := by
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy h _))
  · rw [shiftTerm_swap]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx h _))

private theorem shiftTerm_le_ordered {period lag : ℕ} (hlag : 1 ≤ lag) (hperiod : lag ≤ period)
    {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    shiftTerm period lag x y ≤ (lag : ℝ) * shiftTerm period 1 x y := by
  have hx := hy.trans hxy
  have hfirst := abs_pow_sub_pow_le (a := x) (b := y) (n := lag)
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy lag)),
    abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hx, abs_of_nonneg hy,
    max_eq_left hxy] at hfirst
  have hexp : lag - 1 + (period - lag) = period - 1 := by omega
  have hsecond :
      x ^ (lag - 1) * (x ^ (period - lag) - y ^ (period - lag)) ≤
        x ^ (period - 1) - y ^ (period - 1) := by
    rw [mul_sub, ← pow_add, hexp, ← show y ^ (lag - 1) * y ^ (period - lag) =
        y ^ (period - 1) by rw [← pow_add, hexp]]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy _) (pow_nonneg hy _)) _
  unfold shiftTerm
  rw [pow_one, pow_one]
  calc
    _ ≤ (x - y) * lag * x ^ (lag - 1) * (x ^ (period - lag) - y ^ (period - lag)) :=
      mul_le_mul_of_nonneg_right hfirst (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy _))
    _ = (lag : ℝ) * (x - y) *
          (x ^ (lag - 1) * (x ^ (period - lag) - y ^ (period - lag))) := by ring
    _ ≤ (lag : ℝ) * (x - y) * (x ^ (period - 1) - y ^ (period - 1)) :=
      mul_le_mul_of_nonneg_left hsecond (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy))
    _ = _ := mul_assoc ..

theorem shiftTerm_le_oneStep {period lag : ℕ} (hlag : 1 ≤ lag) (hperiod : lag ≤ period)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shiftTerm period lag x y ≤ (lag : ℝ) * shiftTerm period 1 x y := by
  rcases le_total y x with h | h
  · exact shiftTerm_le_ordered hlag hperiod hy h
  · rw [shiftTerm_swap period lag x y, shiftTerm_swap period 1 x y]
    exact shiftTerm_le_ordered hlag hperiod hx h

private theorem shiftTerm_le_pure {period lag : ℕ} (hperiod : lag ≤ period)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shiftTerm period lag x y ≤ x ^ period + y ^ period := by
  have hadd : lag + (period - lag) = period := by omega
  unfold shiftTerm
  rw [sub_mul, mul_sub, mul_sub, ← pow_add, ← pow_add, hadd]
  have hxy := mul_nonneg (pow_nonneg hx lag) (pow_nonneg hy (period - lag))
  have hyx := mul_nonneg (pow_nonneg hy lag) (pow_nonneg hx (period - lag))
  linarith

/-- Summation over pairs of transfer eigenvectors with squared mark coefficients as weights. -/
theorem spectralShift_le_oneStep {ι : Type*} (weight x y : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {period lag : ℕ} (hlag : 1 ≤ lag) (hperiod : lag ≤ period)
    (hpure : Summable fun i => weight i * (x i ^ period + y i ^ period)) :
    (∑' i, weight i * shiftTerm period lag (x i) (y i)) ≤
      (lag : ℝ) * (∑' i, weight i * shiftTerm period 1 (x i) (y i)) := by
  have hs (d : ℕ) (hd : d ≤ period) :
      Summable fun i => weight i * shiftTerm period d (x i) (y i) :=
    hpure.of_nonneg_of_le
      (fun i => mul_nonneg (hw i) (shiftTerm_nonneg period d (hx i) (hy i)))
      (fun i => mul_le_mul_of_nonneg_left (shiftTerm_le_pure hd (hx i) (hy i)) (hw i))
  rw [← tsum_mul_left]
  refine (hs lag hperiod).tsum_le_tsum (fun i => ?_) ((hs 1 (hlag.trans hperiod)).mul_left _)
  calc
    _ ≤ weight i * ((lag : ℝ) * shiftTerm period 1 (x i) (y i)) :=
      mul_le_mul_of_nonneg_left (shiftTerm_le_oneStep hlag hperiod (hx i) (hy i)) (hw i)
    _ = _ := mul_left_comm ..

/-- The seam projects the exterior trace index only. This bound allows the interior
    eigenvalue to exceed the exterior eigenvalue, with no symmetry of the weights. -/
theorem asymmetricShiftTerm_le_oneStep {period lag : ℕ} (hlag : 1 ≤ lag)
    (hperiod : lag < period) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ period - x ^ (period - lag) * y ^ lag ≤
      (lag : ℝ) * (x ^ period - x ^ (period - 1) * y) := by
  have hsum : x + (y - x) = y := by ring
  have hbase : 0 ≤ 2 * x + (y - x) := by
    rw [show 2 * x + (y - x) = x + y by ring]
    exact add_nonneg hx hy
  have htangent := pow_add_mul_le_add_pow hx hbase lag
  rw [hsum] at htangent
  have hpartial : period - lag + (lag - 1) = period - 1 := by omega
  have hpower : x ^ (period - lag) * x ^ lag = x ^ period := by
    rw [← pow_add, Nat.sub_add_cancel hperiod.le]
  have hprevious : x ^ (period - lag) * x ^ (lag - 1) = x ^ (period - 1) := by
    rw [← pow_add, hpartial]
  have hone : x ^ (period - 1) * x = x ^ period := by
    rw [← pow_succ, Nat.sub_add_cancel (hlag.trans hperiod.le)]
  calc
    _ ≤ x ^ period - x ^ (period - lag) * (x ^ lag + (lag : ℝ) * x ^ (lag - 1) * (y - x)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left htangent (pow_nonneg hx _)) _
    _ = x ^ period - (x ^ (period - lag) * x ^ lag +
        (lag : ℝ) * (x ^ (period - lag) * x ^ (lag - 1)) * (y - x)) := by ring
    _ = _ := by
      rw [hpower, hprevious, ← hone]
      ring

private theorem mixedPower_le_pure {period lag : ℕ} (h : lag ≤ period)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (period - lag) * y ^ lag ≤ x ^ period + y ^ period := by
  calc
    _ ≤ max x y ^ (period - lag) * max x y ^ lag :=
      mul_le_mul (pow_le_pow_left₀ hx (le_max_left ..) _) (pow_le_pow_left₀ hy (le_max_right ..) _)
        (pow_nonneg hy _) (pow_nonneg (hx.trans (le_max_left ..)) _)
    _ = max x y ^ period := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ _ := by
      rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]
        exact le_add_of_nonneg_left (pow_nonneg hx _)
      · rw [max_eq_left hyx]
        exact le_add_of_nonneg_right (pow_nonneg hy _)

/-- The one-step bound for a cyclic trace whose intermediate spectral index ranges over
    the full space. Each contribution may have either sign, so summability is checked
    for each nonnegative trace before subtraction. -/
theorem asymmetricSpectralShift_le_oneStep {ι : Type*} (weight x y : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {period lag : ℕ} (hlag : 1 ≤ lag) (hperiod : lag < period)
    (hpure : Summable fun i => weight i * (x i ^ period + y i ^ period)) :
    (∑' i, weight i * (x i ^ period - x i ^ (period - lag) * y i ^ lag)) ≤
      (lag : ℝ) * (∑' i, weight i * (x i ^ period - x i ^ (period - 1) * y i)) := by
  have ht : Summable fun i => weight i * x i ^ period :=
    hpure.of_nonneg_of_le (fun i => mul_nonneg (hw i) (pow_nonneg (hx i) _))
      (fun i => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (hy i) _)) (hw i))
  have hs (d : ℕ) (hd : d ≤ period) :
      Summable fun i => weight i * (x i ^ period - x i ^ (period - d) * y i ^ d) := by
    have hm : Summable fun i => weight i * (x i ^ (period - d) * y i ^ d) :=
      hpure.of_nonneg_of_le
        (fun i => mul_nonneg (hw i) (mul_nonneg (pow_nonneg (hx i) _) (pow_nonneg (hy i) _)))
        (fun i => mul_le_mul_of_nonneg_left (mixedPower_le_pure hd (hx i) (hy i)) (hw i))
    simpa only [mul_sub] using ht.sub hm
  have hstep := hs 1 (hlag.trans hperiod.le)
  simp only [pow_one] at hstep
  rw [← tsum_mul_left]
  refine (hs lag hperiod.le).tsum_le_tsum (fun i => ?_) (hstep.mul_left _)
  calc
    _ ≤ weight i * ((lag : ℝ) * (x i ^ period - x i ^ (period - 1) * y i)) :=
      mul_le_mul_of_nonneg_left (asymmetricShiftTerm_le_oneStep hlag hperiod (hx i) (hy i)) (hw i)
    _ = _ := mul_left_comm ..

#print axioms asymmetricSpectralShift_le_oneStep
#print axioms asymmetricShiftTerm_le_oneStep
#print axioms shiftTerm_le_oneStep
#print axioms spectralShift_le_oneStep

end MathIR.YM.SU2PeriodicShiftDissipation
