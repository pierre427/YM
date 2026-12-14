import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge
import MathIR.YM.SU2PeriodicShiftDissipation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Discrete thermal susceptibility for the periodic Wilson transfer

The even spectral-pair weight has a discrete Falk–Bruch bound in terms of its
time average and first difference. The proof works directly with nonnegative
transfer eigenvalues and retains zero-energy and zero-eigenvalue cases.
-/

set_option autoImplicit false

namespace MathIR.YM.WilsonDiscreteThermalSusceptibility

open Finset
open scoped BigOperators

noncomputable section

/-- The correlation of a symmetrized ordered spectral pair at a specified lag. -/
def pairCorr (N k : ℕ) (x y : ℝ) : ℝ :=
  (x ^ (N - k) * y ^ k + y ^ (N - k) * x ^ k) / 2

/-- The average over one discrete period, with the coincident mark included once. -/
def pairAverage (N : ℕ) (x y : ℝ) : ℝ :=
  (∑ k ∈ range N, pairCorr N k x y) / N

theorem pairCorr_nonneg (N k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pairCorr N k x y := by unfold pairCorr; positivity

private theorem pairCorr_zero_sub (N k : ℕ) (hk : k ≤ N) (x y : ℝ) :
    pairCorr N 0 x y - pairCorr N k x y =
      SU2PeriodicShiftDissipation.shiftTerm N k x y / 2 := by
  unfold pairCorr SU2PeriodicShiftDissipation.shiftTerm
  simp only [Nat.sub_zero, pow_zero, mul_one]
  rw [show x ^ N = x ^ k * x ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hk],
    show y ^ N = y ^ k * y ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hk]]
  ring

theorem pairCorr_le_zero (N k : ℕ) (hk : k ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairCorr N k x y ≤ pairCorr N 0 x y := by
  have h := SU2PeriodicShiftDissipation.shiftTerm_nonneg N k hx hy
  linarith only [pairCorr_zero_sub N k hk x y, h]

private theorem average_mul_sub (N : ℕ) (hN : 0 < N) (x y : ℝ) :
    (N : ℝ) * pairAverage N x y * (x - y) = (x + y) * (x ^ N - y ^ N) / 2 := by
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have hs₁ : (∑ k ∈ range N, x ^ (N - k) * y ^ k) =
      x * ∑ k ∈ range N, x ^ (N - 1 - k) * y ^ k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [show N - k = (N - 1 - k) + 1 by have := mem_range.mp hk; omega, pow_succ]
    ring
  have hs₂ : (∑ k ∈ range N, y ^ (N - k) * x ^ k) =
      y * ∑ k ∈ range N, x ^ (N - 1 - k) * y ^ k := by
    rw [← sum_range_reflect (fun k => y ^ (N - k) * x ^ k) N, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [show N - (N - 1 - k) = k + 1 by have := mem_range.mp hk; omega, pow_succ]
    ring
  have hgeom : (∑ k ∈ range N, x ^ (N - 1 - k) * y ^ k) * (x - y) =
      x ^ N - y ^ N := by
    have hrefl : (∑ k ∈ range N, x ^ (N - 1 - k) * y ^ k) =
        ∑ k ∈ range N, x ^ k * y ^ (N - 1 - k) := by
      rw [← sum_range_reflect (fun k => x ^ k * y ^ (N - 1 - k)) N]
      apply sum_congr rfl
      intro k hk
      rw [show N - 1 - (N - 1 - k) = k by have := mem_range.mp hk; omega]
    rw [hrefl]
    exact geom_sum₂_mul x y N
  unfold pairAverage pairCorr
  simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [hs₁, hs₂]
  field_simp
  linear_combination (x + y) * hgeom

private theorem pairCorr_ge_min (N k : ℕ) (hk : k ≤ N) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) : y ^ N ≤ pairCorr N k x y := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hyx (N-k)) (pow_nonneg hy k)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx k) (pow_nonneg hy (N-k))
  rw [← pow_add, Nat.sub_add_cancel hk] at h₁ h₂
  unfold pairCorr
  linarith only [h₁, h₂]

private theorem average_bounds (N : ℕ) (hN : 0 < N) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    y ^ N ≤ pairAverage N x y ∧ pairAverage N x y ≤ pairCorr N 0 x y := by
  have hNr : 0 < (N : ℝ) := by positivity
  have hx := hy.trans hyx
  unfold pairAverage
  constructor
  · apply (le_div_iff₀ hNr).2
    rw [← show (∑ _ ∈ range N, y ^ N) = y ^ N * (N : ℝ) by simp [mul_comm]]
    apply sum_le_sum
    intro k hk
    exact pairCorr_ge_min N k (mem_range.mp hk).le hy hyx
  · apply (div_le_iff₀ hNr).2
    rw [← show (∑ _ ∈ range N, pairCorr N 0 x y) = pairCorr N 0 x y * (N : ℝ) by
      simp [mul_comm]]
    exact sum_le_sum fun k hk => pairCorr_le_zero N k (mem_range.mp hk).le hx hy

/-- The sharp coefficient for an average over all N time slices, including
the coincident endpoint once. -/
def thermalFactor (N : ℕ) : ℝ := ((N : ℝ) - 1) ^ 2 / N

private theorem difference_le_endpoint_fraction (N : ℕ) (hN : 0 < N) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    pairCorr N 0 x y - pairAverage N x y ≤ ((N : ℝ) - 1) / N * ((x ^ N - y ^ N) / 2) := by
  have hN₁ : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by positivity
  have hsplit : (∑ k ∈ range N, pairCorr N k x y) =
      (∑ k ∈ range (N - 1), pairCorr N (k + 1) x y) + pairCorr N 0 x y := by
    conv_lhs => rw [show (range N) = range (N - 1 + 1) by rw [Nat.sub_add_cancel hN₁]]
    rw [sum_range_succ']
  have hsum : ((N : ℝ) - 1) * y ^ N ≤ ∑ k ∈ range (N - 1), pairCorr N (k + 1) x y := by
    rw [← Nat.cast_one, ← Nat.cast_sub hN₁]
    rw [← show (∑ _ ∈ range (N - 1), y ^ N) = ((N - 1 : ℕ) : ℝ) * y ^ N by simp]
    exact sum_le_sum fun k hk => pairCorr_ge_min N (k + 1) (by have := mem_range.mp hk; omega) hy hyx
  have hstep : ((N : ℝ) - 1) * y ^ N + pairCorr N 0 x y ≤ (N : ℝ) * pairAverage N x y := by
    unfold pairAverage
    rw [mul_div_cancel₀ _ hNr.ne', hsplit]
    exact add_le_add hsum le_rfl
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hNr).2
  simp only [pairCorr, Nat.sub_zero, pow_zero, mul_one] at hstep ⊢
  nlinarith only [hstep]

private theorem pair_susceptibility_ordered (N : ℕ) (hN : 2 ≤ N) {x y : ℝ}
    (hy : 0 ≤ y) (hyx : y ≤ x) :
    (pairCorr N 0 x y - pairAverage N x y) ^ 2 ≤
      thermalFactor N * pairAverage N x y * (pairCorr N 0 x y - pairCorr N 1 x y) := by
  have hx := hy.trans hyx
  have havg := average_bounds N (by omega) hy hyx
  have hdiff : 0 ≤ x ^ N - y ^ N := sub_nonneg.mpr (pow_le_pow_left₀ hy hyx N)
  have hNr : 0 < (N : ℝ) := by positivity
  have hu := difference_le_endpoint_fraction N (by omega) hy hyx
  have hpow : (x ^ N - y ^ N) ≤ (x + y) * (x ^ (N - 1) - y ^ (N - 1)) := by
    have h₁ : x * y ^ (N - 1) ≤ y * x ^ (N - 1) := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx (N - 2))
        (mul_nonneg hx hy)
      nlinarith only [h]
    nth_rw 1 2 [show N = N - 1 + 1 by omega]
    rw [pow_succ, pow_succ]
    nlinarith only [h₁]
  have hRaw : ((x ^ N - y ^ N) / 2) ^ 2 ≤
      (N : ℝ) * pairAverage N x y * (pairCorr N 0 x y - pairCorr N 1 x y) := by
    calc
      _ ≤ ((x ^ N - y ^ N) / 2) * ((x + y) * (x ^ (N - 1) - y ^ (N - 1)) / 2) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith only [hpow]) (by positivity)
      _ = _ := by
        rw [pairCorr_zero_sub N 1 (by omega)]
        unfold SU2PeriodicShiftDissipation.shiftTerm
        linear_combination -((x ^ (N - 1) - y ^ (N - 1)) / 2) *
          average_mul_sub N (by omega) x y
  calc
    _ ≤ (((N : ℝ) - 1) / N * ((x ^ N - y ^ N) / 2)) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr havg.2) hu 2
    _ = (((N : ℝ) - 1) / N) ^ 2 * ((x ^ N - y ^ N) / 2) ^ 2 := mul_pow ..
    _ ≤ (((N : ℝ) - 1) / N) ^ 2 *
        ((N : ℝ) * pairAverage N x y * (pairCorr N 0 x y - pairCorr N 1 x y)) :=
      mul_le_mul_of_nonneg_left hRaw (sq_nonneg _)
    _ = _ := by unfold thermalFactor; field_simp

/-- The squared discrete Falk–Bruch bound for one nonnegative spectral pair. -/
theorem pair_susceptibility (N : ℕ) (hN : 2 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (pairCorr N 0 x y - pairAverage N x y) ^ 2 ≤
      thermalFactor N * pairAverage N x y * (pairCorr N 0 x y - pairCorr N 1 x y) := by
  rcases le_total y x with h | h
  · exact pair_susceptibility_ordered N hN hy h
  · have hs (k : ℕ) : pairCorr N k y x = pairCorr N k x y := by simp [pairCorr, add_comm]
    simpa only [pairAverage, hs] using pair_susceptibility_ordered N hN hx h



/-- A pair of eigenvalues one and zero attains the coefficient for every period
with at least two slices. Dropping the zero eigenspace would miss this case. -/
theorem pair_susceptibility_sharp (N : ℕ) (hN : 2 ≤ N) :
    (pairCorr N 0 1 0 - pairAverage N 1 0) ^ 2 =
      thermalFactor N * pairAverage N 1 0 * (pairCorr N 0 1 0 - pairCorr N 1 1 0) := by
  have hzero : pairCorr N 0 1 0 = 1 / 2 := by
    simp [pairCorr, zero_pow (by omega : N ≠ 0)]
  have hnonzero (k : ℕ) (hk : k < N) (hk0 : k ≠ 0) :
      pairCorr N k 1 0 = 0 := by
    simp [pairCorr, zero_pow hk0, zero_pow (by omega : N - k ≠ 0)]
  have hsum : (∑ k ∈ range N, pairCorr N k 1 0) = 1 / 2 := by
    rw [sum_eq_single 0, hzero]
    · exact fun k hk hk0 => hnonzero k (mem_range.mp hk) hk0
    · exact fun h => (h (mem_range.mpr (by omega))).elim
  rw [pairAverage, hzero, hsum, hnonzero 1 (by omega) (by omega)]
  unfold thermalFactor
  have hNr : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

section Summation

variable {ι : Type*} (N : ℕ) (w x y : ι → ℝ)

/-- A summable collection of even spectral-pair contributions. -/
def spectralCorr (k : ℕ) : ℝ := ∑' i, w i * pairCorr N k (x i) (y i)

/-- The full-period estimate for an arbitrary summable nonnegative paired spectrum.
The only summability input is the coincident marked moment. -/
theorem spectralCorr_susceptibility (hN : 2 ≤ N)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hG : Summable (fun i => w i * pairCorr N 0 (x i) (y i))) :
    let G := spectralCorr N w x y 0
    let B := (∑ k ∈ range N, spectralCorr N w x y k) / N
    let D := G - spectralCorr N w x y 1
    0 ≤ B ∧ 0 ≤ D ∧ G ≤ B + √(thermalFactor N * B * D) := by
  let g (i : ι) := w i * pairCorr N 0 (x i) (y i)
  let b (i : ι) := w i * pairAverage N (x i) (y i)
  let d (i : ι) := w i * (pairCorr N 0 (x i) (y i) - pairCorr N 1 (x i) (y i))
  have hpoint (k : ℕ) (hk : k ≤ N) :
      Summable (fun i => w i * pairCorr N k (x i) (y i)) :=
    hG.of_nonneg_of_le (fun i => mul_nonneg (hw i) (pairCorr_nonneg N k (hx i) (hy i)))
      (fun i => mul_le_mul_of_nonneg_left (pairCorr_le_zero N k hk (hx i) (hy i)) (hw i))
  have hB₀ (i : ι) : 0 ≤ b i := by
    unfold b pairAverage
    exact mul_nonneg (hw i)
      (div_nonneg (sum_nonneg fun k _ => pairCorr_nonneg N k (hx i) (hy i)) (Nat.cast_nonneg N))
  have hB₁ (i : ι) : b i ≤ g i := by
    rcases le_total (y i) (x i) with hi | hi
    · exact mul_le_mul_of_nonneg_left (average_bounds N (by omega) (hy i) hi).2 (hw i)
    · have hs (k : ℕ) : pairCorr N k (y i) (x i) = pairCorr N k (x i) (y i) := by
        simp [pairCorr, add_comm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [pairAverage, hs] using (average_bounds N (by omega) (hx i) hi).2) (hw i)
  have hB : Summable b := hG.of_nonneg_of_le hB₀ hB₁
  have hD₀ (i : ι) : 0 ≤ d i :=
    mul_nonneg (hw i) (sub_nonneg.mpr (pairCorr_le_zero N 1 (by omega) (hx i) (hy i)))
  have hD : Summable d :=
    (hG.sub (hpoint 1 (by omega))).congr fun i => (mul_sub ..).symm
  have hS : Summable (fun i => g i - b i) := hG.sub hB
  have hscale : Summable (fun i => thermalFactor N * d i) := hD.mul_left _
  have hp (i : ι) : g i - b i ≤ √(b i) * √(thermalFactor N * d i) := by
    have hp₀ := mul_le_mul_of_nonneg_left (pair_susceptibility N hN (hx i) (hy i)) (sq_nonneg (w i))
    have hp₁ : (g i - b i) ^ 2 ≤ b i * (thermalFactor N * d i) := by
      dsimp [g, b, d]
      calc
        _ = (w i) ^ 2 * (pairCorr N 0 (x i) (y i) - pairAverage N (x i) (y i)) ^ 2 := by ring
        _ ≤ _ := hp₀.trans_eq (by ring)
    rw [← Real.sqrt_mul (hB₀ i)]
    exact Real.le_sqrt_of_sq_le hp₁
  have hfin (s : Finset ι) :
      (∑ i ∈ s, (g i - b i)) ≤
        √(∑ i ∈ s, b i) * √(∑ i ∈ s, thermalFactor N * d i) :=
    (sum_le_sum fun i _ => hp i).trans
      (Real.sum_sqrt_mul_sqrt_le s hB₀ (fun i => mul_nonneg (by unfold thermalFactor; positivity) (hD₀ i)))
  have htot : (∑' i, (g i - b i)) ≤ √(∑' i, b i) * √(∑' i, thermalFactor N * d i) :=
    le_of_tendsto_of_tendsto hS.hasSum
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hB.hasSum).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hscale.hasSum))
      (Filter.Eventually.of_forall hfin)
  have hbEq : (∑' i, b i) = (∑ k ∈ range N, spectralCorr N w x y k) / N := by
    have he (i : ι) : b i = (∑ k ∈ range N, w i * pairCorr N k (x i) (y i)) / N := by
      unfold b pairAverage
      rw [← mul_div_assoc, Finset.mul_sum]
    unfold spectralCorr
    simp_rw [he, div_eq_mul_inv]
    rw [tsum_mul_right, Summable.tsum_finsetSum]
    intro k hk
    exact hpoint k (mem_range.mp hk).le
  have hdEq : (∑' i, d i) = spectralCorr N w x y 0 - spectralCorr N w x y 1 := by
    unfold d spectralCorr
    simp_rw [mul_sub]
    exact hG.tsum_sub (hpoint 1 (by omega))
  have hgEq : (∑' i, g i) = spectralCorr N w x y 0 := rfl
  rw [hG.tsum_sub hB, tsum_mul_left, ← Real.sqrt_mul (tsum_nonneg hB₀), hbEq, hdEq, hgEq] at htot
  dsimp only
  rw [mul_left_comm, ← mul_assoc] at htot
  refine ⟨?_, ?_, by linarith only [htot]⟩
  · rw [← hbEq]
    exact tsum_nonneg hB₀
  · rw [← hdEq]
    exact tsum_nonneg hD₀

end Summation


section Wilson

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler (BoundedMeasurableObs)
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.BridgeTwoPeriodicFirstDifference (coef omega)
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (perNum)

variable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
  (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

private theorem exp_neg_nat_mul (n : ℕ) (z : ℝ) :
    Real.exp (-((n : ℝ) * z)) = Real.exp (-z) ^ n := by
  rw [← Real.exp_nat_mul, mul_neg]

/-- The actual positive-eigenvalue part is the sum of symmetrized power pairs.
The separate coincident contribution from the transfer kernel is handled below. -/
theorem wilson_positive_spectrum_pairCorr {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (k : ℕ) (hk : k < N) :
    let I := physPosIdx S hβ
    let e := physExcitationEnergy S hβ E
    let w := sliceMulWeights S hβ f hf
    spectralCorr N (fun p : I × I => w p.2 p.1)
      (fun p : I × I => Real.exp (-e p.1)) (fun p : I × I => Real.exp (-e p.2)) k =
      perNum e w (N : ℝ) (k : ℝ) := by
  intro I e w
  let v (p : I × I) := coef e w (N : ℝ) p * Real.exp (-((k : ℝ) * omega e p))
  have hv : Summable v := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [v] using sliceMul_df_summable_h0 S hβ E f hf hN
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have hplus : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ N)
      have hkR : (k : ℝ) ≤ (N : ℝ) - 1 := by linarith only [hplus]
      exact sliceMul_df_summable_interior S hβ E f hf hN hk1 hkR
  have hvEq (p : I × I) :
      v p = Real.exp (-e p.1) ^ (N - k) * Real.exp (-e p.2) ^ k * w p.2 p.1 := by
    unfold v
    rw [← BridgeTwoPeriodicFirstDifference.pair_eq e w, ← Nat.cast_sub hk.le,
      exp_neg_nat_mul, exp_neg_nat_mul, mul_assoc]
  have hvs : Summable (fun p : I × I => v p.swap) :=
    hv.comp_injective Prod.swap_injective
  have hEq (p : I × I) :
      w p.2 p.1 * pairCorr N k (Real.exp (-e p.1)) (Real.exp (-e p.2)) =
        (v p + v p.swap) / 2 := by
    rw [hvEq, hvEq]
    change _ = (_ + _ * w p.1 p.2) / 2
    rw [show w p.1 p.2 = w p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
    unfold pairCorr
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  unfold spectralCorr
  simp_rw [hEq]
  have hSwap : (∑' p : I × I, v p.swap) = ∑' p : I × I, v p :=
    (Equiv.prodComm I I).tsum_eq v
  rw [tsum_div_const, hv.tsum_add hvs, hSwap]
  rw [BridgeTwoPeriodicFirstDifference.perNum_eq_tsum_pair e w hv]
  ring

/-- The periodic Gibbs two-point function of a real gauge-invariant slice mark.
Its value outside the chosen period is set to zero. -/
def wilsonTimeCorr (N : ℕ) [NeZero N] (k : ℕ) : ℝ :=
  if hk : k < N then
    full4DMarkedPeriodicWilsonIntegral S β f N ⟨k, hk⟩ /
      full4DPeriodicWilsonPartition S β N else 0

theorem positive_weighted_pairs_summable {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    let I := physPosIdx S hβ
    let e := physExcitationEnergy S hβ E
    let w := sliceMulWeights S hβ f hf
    Summable (fun p : I × I =>
      w p.2 p.1 * pairCorr N 0 (Real.exp (-e p.1)) (Real.exp (-e p.2))) := by
  intro I e w
  let v := coef e w (N : ℝ)
  have hv : Summable v := sliceMul_df_summable_h0 S hβ E f hf hN
  have hv' : Summable (fun p : I × I => v p.swap) := hv.comp_injective Prod.swap_injective
  refine ((hv.add hv').mul_right (1 / 2 : ℝ)).congr ?_
  intro p
  change (v p + v p.swap) * (1 / 2) = _
  unfold v coef pairCorr
  simp only [Prod.fst_swap, Prod.snd_swap, exp_neg_nat_mul, Nat.sub_zero, pow_zero, mul_one]
  rw [show w p.1 p.2 = w p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
  ring


include hβ E hf in
/-- Discrete Falk–Bruch inequality for the actual all-links periodic SU(2) Wilson
measure, using a single gauge-invariant slice mark and the full physical transfer
sector. The zero-eigenvalue contribution is retained at the coincident endpoint. -/
theorem wilsonTimeCorr_susceptibility {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    let C := wilsonTimeCorr S (β := β) f N
    let G := C 0
    let B := (∑ k ∈ range N, C k) / N
    let D := G - C 1
    0 ≤ B ∧ 0 ≤ D ∧ G ≤ B + √(thermalFactor N * B * D) := by
  let I := physPosIdx S hβ × physPosIdx S hβ
  let e := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let x (p : I) := Real.exp (-e p.1)
  let y (p : I) := Real.exp (-e p.2)
  let Z := full4DPeriodicWilsonPartition S β N / E.r0 ^ N
  have hZ : 0 < Z :=
    div_pos (full4DPeriodicWilsonPartition_pos S β N) (pow_pos E.r0_pos _)
  let δ := markedSeamEndpointKernelIntegral S β f N / E.r0 ^ N -
    perNum e w (N : ℝ) 0
  obtain ⟨M, hM⟩ := f.bounded'
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
  have hδ : 0 ≤ δ := sub_nonneg.mpr
    (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker S hβ E f hf hM₀ hM N hN).2.2.1
  let W : I ⊕ Unit → ℝ := Sum.elim (fun p => w p.2 p.1 / Z) (fun _ => 2 * (δ / Z))
  let X : I ⊕ Unit → ℝ := Sum.elim x (fun _ => 1)
  let Y : I ⊕ Unit → ℝ := Sum.elim y (fun _ => 0)
  have hW (p : I ⊕ Unit) : 0 ≤ W p := by
    cases p with
    | inl p => exact div_nonneg (sliceMulWeights_nonneg S hβ f hf p.2 p.1) hZ.le
    | inr p => exact mul_nonneg (by norm_num) (div_nonneg hδ hZ.le)
  have hX (p : I ⊕ Unit) : 0 ≤ X p := by cases p <;> simp [X, x, Real.exp_nonneg]
  have hY (p : I ⊕ Unit) : 0 ≤ Y p := by cases p <;> simp [Y, y, Real.exp_nonneg]
  let F (k : ℕ) (p : I ⊕ Unit) := W p * pairCorr N k (X p) (Y p)
  have hfinc : ∀ k ≤ N, Summable (F k ∘ Sum.inl) := by
    intro k hk
    have h0 : Summable (F 0 ∘ Sum.inl) := by
      have hh := (positive_weighted_pairs_summable S hβ E f hf hN).mul_right (Z⁻¹)
      exact hh.congr fun p => by simp [F, W, X, Y, x, y, e, w, div_eq_mul_inv]; ring
    exact h0.of_nonneg_of_le
      (fun p => mul_nonneg (hW (.inl p)) (pairCorr_nonneg N k (hX _) (hY _)))
      (fun p => mul_le_mul_of_nonneg_left (pairCorr_le_zero N k hk (hX _) (hY _)) (hW _))
  have hunit (k : ℕ) : Summable (F k ∘ Sum.inr) := Summable.of_finite
  have hG : Summable (F 0) := Summable.sum (F 0) (hfinc 0 (Nat.zero_le N)) (hunit 0)
  have hsplit (k : ℕ) (hk : k < N) :
      spectralCorr N W X Y k = perNum e w (N : ℝ) (k : ℝ) / Z +
        if k = 0 then δ / Z else 0 := by
    have hleft :
        (∑' p : I, F k (.inl p)) = perNum e w (N : ℝ) (k : ℝ) / Z := by
      have heq (p : I) : F k (.inl p) = (w p.2 p.1 * pairCorr N k (x p) (y p)) / Z := by
        change w p.2 p.1 / Z * pairCorr N k (x p) (y p) = _
        simp only [div_eq_mul_inv]
        ring
      simp_rw [heq, tsum_div_const]
      exact congrArg (fun v => v / Z) (wilson_positive_spectrum_pairCorr S hβ E f hf hN k hk)
    have hright : (∑' p : Unit, F k (.inr p)) = if k = 0 then δ / Z else 0 := by
      rw [tsum_fintype, Fintype.sum_unique]
      rcases Nat.eq_zero_or_pos k with rfl | hk₀
      · simp [F, W, X, Y, pairCorr, zero_pow (by omega : N ≠ 0)]; ring
      · simp [F, W, X, Y, pairCorr, zero_pow hk₀.ne', zero_pow (by omega : N - k ≠ 0), hk₀.ne']
    change (∑' p, F k p) = _
    rw [(hfinc k hk.le).tsum_sum (hunit k), hleft, hright]
  have hmatch (k : ℕ) (hk : k < N) :
      spectralCorr N W X Y k = wilsonTimeCorr S (β := β) f N k := by
    rw [hsplit k hk, wilsonTimeCorr, dif_pos hk]
    have hnormalize (z : ℝ) : z / E.r0 ^ N / Z = z / full4DPeriodicWilsonPartition S β N := by
      unfold Z
      field_simp [(pow_pos E.r0_pos N).ne', (full4DPeriodicWilsonPartition_pos S β N).ne']
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · rw [if_pos rfl, ← add_div]
      simp only [δ, Nat.cast_zero]
      rw [add_sub_cancel, show (⟨0, hk⟩ : Fin N) = 0 from Fin.ext (by simp),
        full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β f hf N hN]
      exact hnormalize _
    · rw [if_neg hk₀.ne', add_zero,
        ← full4DMarkedPeriodicWilsonIntegral_div_r0_eq_perNum S hβ E f hf hk₀ (by omega)]
      exact hnormalize _
  have hAvg :
      (∑ k ∈ range N, spectralCorr N W X Y k) =
        ∑ k ∈ range N, wilsonTimeCorr S (β := β) f N k :=
    sum_congr rfl fun k hk => hmatch k (mem_range.mp hk)
  have h := spectralCorr_susceptibility N W X Y hN hW hX hY hG
  dsimp only at h ⊢
  rw [hAvg, hmatch 0 (by omega), hmatch 1 (by omega)] at h
  exact h


open MeasureTheory
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace (periodicSliceHaar)

/-- At zero Wilson coupling, centered marks at distinct slices are independent.
This verifies the sharp endpoint pattern on the actual periodic Haar law. -/
theorem wilsonTimeCorr_zero_centered {N : ℕ} [NeZero N] (k : ℕ) (hk : k < N)
    (hMean : ∫ U, f U ∂sliceHaar S = 0) :
    wilsonTimeCorr S (β := 0) f N k =
      if k = 0 then ∫ U, (f U) ^ 2 ∂sliceHaar S else 0 := by
  classical
  let t : Fin N := ⟨k, hk⟩
  have hPartition : full4DPeriodicWilsonPartition S 0 N = 1 := by
    simp [full4DPeriodicWilsonPartition]
  rw [wilsonTimeCorr, dif_pos hk, hPartition, div_one, full4DMarkedPeriodicWilsonIntegral]
  simp only [zero_mul, Real.exp_zero, mul_one]
  change (∫ p, f (p.1 0) * f (p.1 t) ∂full4DPeriodicHaar S N) = _
  have hprod :
      (∫ p, f (p.1 0) * f (p.1 t) ∂full4DPeriodicHaar S N) =
        ∫ U, f (U 0) * f (U t) ∂periodicSliceHaar S N := by
    simpa only [full4DPeriodicHaar, mul_one, integral_const, probReal_univ, one_smul] using
      (integral_prod_mul (μ := periodicSliceHaar S N) (ν := periodicTemporalHaar S N)
        (fun U : Fin N → SpatialConfig S => f (U 0) * f (U t)) (fun _ => (1 : ℝ)))
  rw [hprod]
  by_cases hk₀ : k = 0
  · rw [if_pos hk₀, show t = 0 from Fin.ext (by simpa [t] using hk₀)]
    simpa only [periodicSliceHaar, pow_two] using
      (integral_comp_eval (μ := fun _ : Fin N => sliceHaar S) (i := 0)
        (f := fun U => f U * f U) (f.measurable'.mul f.measurable').aestronglyMeasurable)
  · rw [if_neg hk₀]
    have ht : (0 : Fin N) ≠ t := fun h => hk₀ (congrArg Fin.val h).symm
    let g (i : Fin N) (u : SpatialConfig S) : ℝ := if i ∈ ({0, t} : Finset (Fin N)) then f u else 1
    have he (U : Fin N → SpatialConfig S) : f (U 0) * f (U t) = ∏ i, g i (U i) := by
      rw [← prod_subset (subset_univ ({0, t} : Finset (Fin N)))
        (fun i _ hi => if_neg hi), prod_pair ht]
      simp
    simp_rw [he]
    rw [periodicSliceHaar, integral_fintype_prod_eq_prod g]
    apply prod_eq_zero (mem_univ (0 : Fin N))
    simpa [g] using hMean

/-- The thermal inequality is saturated at zero Wilson coupling for every
centered mark. Positive equal-time variance makes the sharpness nondegenerate. -/
theorem wilsonTimeCorr_zero_attains {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (hMean : ∫ U, f U ∂sliceHaar S = 0) :
    let C := wilsonTimeCorr S (β := 0) f N
    let G := C 0
    let B := (∑ k ∈ range N, C k) / N
    let D := G - C 1
    (G - B) ^ 2 = thermalFactor N * B * D := by
  dsimp only
  have h1 : wilsonTimeCorr S (β := 0) f N 1 = 0 := by
    simpa using wilsonTimeCorr_zero_centered S f 1 (by omega : 1 < N) hMean
  have hsum : (∑ k ∈ range N, wilsonTimeCorr S (β := 0) f N k) =
      wilsonTimeCorr S (β := 0) f N 0 := by
    apply sum_eq_single_of_mem 0 (mem_range.mpr (by omega))
    intro k hk hk0
    simp [wilsonTimeCorr_zero_centered S f k (mem_range.mp hk) hMean, hk0]
  rw [hsum, h1]
  unfold thermalFactor
  have hNr : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end Wilson

end

end MathIR.YM.WilsonDiscreteThermalSusceptibility

#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.pair_susceptibility
#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.spectralCorr_susceptibility
#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.wilson_positive_spectrum_pairCorr
#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.wilsonTimeCorr_susceptibility
#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.pair_susceptibility_sharp
#print axioms MathIR.YM.WilsonDiscreteThermalSusceptibility.wilsonTimeCorr_zero_attains
