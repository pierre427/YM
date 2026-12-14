/-
  MathIR/YM/SU2AllOrderCharacterDecayBridge.lean
  ----------------------------------------------
  All-Order Continuous `SU(2)` Wilson Character-Ratio Decay and Unconditional
  Non-Abelian Representation Generating-Function Summability (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings).

  Discharges the external analytic assumption in `P0.3-all-order-nonabelian-majorant`
  ("Strong-coupling β window for SU(2) character ratios u_j(β)") directly from the
  actual continuous `SU(2)` Wilson integral in `MathIR.YM.SU2WeylCharacterBridge` and
  `MathIR.YM.SU2PhysicalWilsonMeasure` (Category C constructive progress).

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. Continuous modified-Bessel cosine integral:
       `besselCosInt β k := (1 / π) * ∫ θ in 0..π, exp (β * cos θ) * cos (k * θ)`.
    2. Exact bridge to `SU2WeylCharacterBridge` (`wilsonCharCoeff`, `wilsonCharRatio`):
       - `wilsonCharCoeff_eq_besselCosInt_sub`:
         `wilsonCharCoeff β n = besselCosInt β n - besselCosInt β (n + 2)`.
       - `wilsonCharCoeff_mul_beta_eq_besselCosInt`:
         `β * wilsonCharCoeff β n = 2 * (n + 1) * besselCosInt β (n + 1)`
         (directly reusing `wilsonCharCoeff_mul_beta_eq` from `SU2WeylCharacterBridge`).
       - `besselCosInt_recurrence`:
         `2 * (k + 1) * besselCosInt β (k + 1) = β * (besselCosInt β k - besselCosInt β (k + 2))`.
       - `wilsonCharRatio_eq_besselCosInt_div`:
         for `β ≠ 0`, `wilsonCharRatio β n = besselCosInt β (n + 1) / besselCosInt β 1`.
    3. Unconditional nonnegativity for all `β ≥ 0` and all `k : ℕ`:
       - `integral_cos_pow_mul_cos_nonneg`:
         `0 ≤ ∫ θ in 0..π, (cos θ)^m * cos (k * θ)` by induction on `m`.
       - `besselCosInt_nonneg`: `0 ≤ besselCosInt β k` via the uniformly convergent
         power series of `exp (β * cos θ)`.
       - `wilsonCharRatio_nonneg`: `0 ≤ wilsonCharRatio β n` for all `0 ≤ β`, `n : ℕ`.
    4. Exact `n`-dependent continuous `SU(2)` character-ratio decay:
       - `wilsonCharRatio_succ_le`:
         for `0 < β` and `n : ℕ`, `wilsonCharRatio β (n + 1) ≤ (β / (2 * (n + 2))) * wilsonCharRatio β n`.
       - `wilsonCharRatio_one_le`: `wilsonCharRatio β 1 ≤ β / 4`.
       - `wilsonCharRatio_succ_le_div_six`: for `1 ≤ n`, `wilsonCharRatio β (n + 1) ≤ (β / 6) * wilsonCharRatio β n`.
       - `wilsonCharRatio_geometric_bound`: `wilsonCharRatio β (n + 1) ≤ (β / 4) * (β / 6)^n`.
    5. Unconditional summability & closed-form envelope of the all-order `SU(2)`
       representation generating function:
       - `summable_su2AllOrderRepSum` & `su2AllOrderRepSum_le`:
         for `0 < β < 6`,
         `Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1))` and
         `∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤ β / (1 - β / 6) ^ 3`.
    6. End-to-end arbitrary-support (`C = 20`) strong-coupling KP convergence:
       - `su2_kp_c20_contraction_le_half`, `su2_kp_c20_contraction_lt_one`, and
         `su2_kp_arbitrary_support_convergence`: for any `0 < β ≤ 1 / 50`:
           * `20 * ∑' n, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤ 1 / 2` (and `< 1`),
           * the infinite geometric series over arbitrary connected supports of size `≥ 2`
             (a fortiori all 4D closed surfaces of size `≥ 6`) converges with sum `≤ 1 / 2`,
           * the full `m ≥ 1` geometric series converges with sum `≤ 1` (and `≤ 1 / 2` for
             `β ≤ 1 / 65`, `su2_kp_arbitrary_support_ge_one_le_half`).
         These are scalar series bounds; the polymer-to-geometric-series reduction (connected
         support counting with constant `20`) is a modelling input, not proved in this module.
    7. Physical `SU(2)` Haar/Weyl semicircle connection:
       - `su2_physical_wilson_all_order_decay`: ties the continuous `wilsonCharCoeff β 0`
         directly to `∫ u, Real.exp (β * halfTr u) ∂μH` for any `μH : Measure SU2`
         satisfying `HasWeylSemicircleLaw μH` (including `s3HypersphericalMeasure`).

  What this module does NOT establish (`what_it_does_not_establish`):
    - Does NOT prove the 4D lattice connected-surface combinatorial animal bound `C = 20`
      from 4D hypercubic geometry; it discharges the continuous `SU(2)` all-order
      character-ratio decay and representation-sum convergence that feeds into `C = 20`.
    - Does NOT establish intermediate/weak-coupling decay (`β ≥ 6`), continuum scaling,
      or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2PhysicalWilsonMeasure

open MeasureTheory Set Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2AllOrderCharacterDecay

noncomputable section

-- ============================================================================
-- Section 1: Continuous Modified-Bessel Cosine Integral & Bridge to Weyl Ratios
-- ============================================================================

/-- Continuous modified-Bessel cosine integral `I_k(β) = (1 / π) ∫_0^π exp(β cos θ) cos(k θ) dθ`. -/
def besselCosInt (β : ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)

/-- Continuity helper for `θ ↦ exp(β cos θ) cos(k θ)`. -/
private lemma continuous_exp_cos_mul_cos (β : ℝ) (k : ℕ) :
    Continuous (fun θ : ℝ => Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)) :=
  (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- **Exact Difference Identity (`c_n(β) = I_n(β) - I_{n+2}(β)`):**
    Directly from the Weyl character formula `su2Char n θ * sin θ = sin ((n + 1) * θ)`
    and `2 sin ((n + 1) θ) sin θ = cos (n θ) - cos ((n + 2) θ)`. -/
theorem wilsonCharCoeff_eq_besselCosInt_sub (β : ℝ) (n : ℕ) :
    wilsonCharCoeff β n = besselCosInt β n - besselCosInt β (n + 2) := by
  unfold wilsonCharCoeff su2WeylAvg besselCosInt
  have hfun :
      (fun θ : ℝ => (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2) =
        fun θ : ℝ =>
          (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ) -
            Real.exp (β * Real.cos θ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ)) := by
    funext θ
    have hsin := su2Char_mul_sin n θ
    have h1 : (Real.exp (β * Real.cos θ) * su2Char n θ) * (Real.sin θ) ^ 2 =
        Real.exp (β * Real.cos θ) * ((su2Char n θ * Real.sin θ) * Real.sin θ) := by ring
    rw [h1, hsin]
    have hA : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have hB : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [hA, hB, Real.cos_sub, Real.cos_add]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_exp_cos_mul_cos β n).intervalIntegrable 0 Real.pi)
      ((continuous_exp_cos_mul_cos β (n + 2)).intervalIntegrable 0 Real.pi)]
  ring

/-- **Exact Integration-by-Parts Bridge (`β c_n(β) = 2 (n + 1) I_{n+1}(β)`):**
    Reuses `wilsonCharCoeff_mul_beta_eq` from `MathIR.YM.SU2WeylCharacterBridge`. -/
theorem wilsonCharCoeff_mul_beta_eq_besselCosInt (β : ℝ) (n : ℕ) :
    β * wilsonCharCoeff β n = 2 * (n + 1 : ℝ) * besselCosInt β (n + 1) := by
  have h := wilsonCharCoeff_mul_beta_eq β n
  unfold besselCosInt
  have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  rw [h, hcast]
  ring

/-- **Exact Continuous Modified-Bessel Recurrence:**
    `2 (k + 1) I_{k+1}(β) = β (I_k(β) - I_{k+2}(β))` for all `β : ℝ` and `k : ℕ`. -/
theorem besselCosInt_recurrence (β : ℝ) (k : ℕ) :
    2 * (k + 1 : ℝ) * besselCosInt β (k + 1) =
      β * (besselCosInt β k - besselCosInt β (k + 2)) := by
  rw [← wilsonCharCoeff_mul_beta_eq_besselCosInt β k,
    wilsonCharCoeff_eq_besselCosInt_sub β k]

/-- Strict positivity `0 < besselCosInt β 1` for all `0 < β`. -/
theorem besselCosInt_one_pos {β : ℝ} (hβ : 0 < β) :
    0 < besselCosInt β 1 := by
  have h := wilsonCharCoeff_mul_beta_eq_besselCosInt β 0
  have hc0 : 0 < wilsonCharCoeff β 0 := wilsonCharCoeff_zero_pos β
  have hprod : 0 < β * wilsonCharCoeff β 0 := mul_pos hβ hc0
  simp only [Nat.cast_zero, zero_add, mul_one] at h
  linarith

/-- **Exact Bessel-Ratio Identity for `wilsonCharRatio`:**
    For every `β ≠ 0` and every `n : ℕ`,
    `wilsonCharRatio β n = besselCosInt β (n + 1) / besselCosInt β 1`. -/
theorem wilsonCharRatio_eq_besselCosInt_div {β : ℝ} (hβ : β ≠ 0) (n : ℕ) :
    wilsonCharRatio β n = besselCosInt β (n + 1) / besselCosInt β 1 := by
  unfold wilsonCharRatio
  have hnum := wilsonCharCoeff_mul_beta_eq_besselCosInt β n
  have hden := wilsonCharCoeff_mul_beta_eq_besselCosInt β 0
  simp only [Nat.cast_zero, zero_add, mul_one] at hden
  have hc0_ne : wilsonCharCoeff β 0 ≠ 0 := (wilsonCharCoeff_zero_pos β).ne'
  have hb1_ne : besselCosInt β 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden
    exact mul_ne_zero hβ hc0_ne hden
  have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero hn_ne hc0_ne) hb1_ne]
  have hmul : β * (wilsonCharCoeff β n * besselCosInt β 1) =
      β * (besselCosInt β (n + 1) * ((n + 1 : ℝ) * wilsonCharCoeff β 0)) := by
    calc
      β * (wilsonCharCoeff β n * besselCosInt β 1)
        = (β * wilsonCharCoeff β n) * besselCosInt β 1 := by ring
      _ = (2 * (n + 1 : ℝ) * besselCosInt β (n + 1)) * besselCosInt β 1 := by rw [hnum]
      _ = besselCosInt β (n + 1) * ((n + 1 : ℝ) * (2 * besselCosInt β 1)) := by ring
      _ = besselCosInt β (n + 1) * ((n + 1 : ℝ) * (β * wilsonCharCoeff β 0)) := by rw [← hden]
      _ = β * (besselCosInt β (n + 1) * ((n + 1 : ℝ) * wilsonCharCoeff β 0)) := by ring
  exact mul_left_cancel₀ hβ hmul

-- ============================================================================
-- Section 2: Unconditional Nonnegativity of `besselCosInt` and `wilsonCharRatio`
-- ============================================================================

/-- Elementary Fourier-cosine moment positivity:
    `0 ≤ ∫_0^π (cos θ)^m cos (k θ) dθ` for all `m k : ℕ`. -/
theorem integral_cos_pow_mul_cos_nonneg :
    ∀ (m k : ℕ), 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ m * Real.cos ((k : ℝ) * θ)
  | 0, k => by
    simp only [pow_zero, one_mul]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
      exact Real.pi_pos.le
    | succ k' =>
      have hne : ((k' + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have h0 := integral_cos_int_mul_zero_pi ((k' + 1 : ℕ) : ℤ) hne
      have hcast : (((k' + 1 : ℕ) : ℤ) : ℝ) = ((k' + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast] at h0
      linarith
  | m + 1, 0 => by
    have hfun :
        (fun θ : ℝ => (Real.cos θ) ^ (m + 1) * Real.cos ((0 : ℕ) * θ)) =
          fun θ : ℝ => (Real.cos θ) ^ m * Real.cos ((1 : ℕ) * θ) := by
      funext θ
      simp [pow_succ]
    rw [hfun]
    exact integral_cos_pow_mul_cos_nonneg m 1
  | m + 1, k + 1 => by
    have hfun :
        (fun θ : ℝ => (Real.cos θ) ^ (m + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) =
          fun θ : ℝ =>
            (1 / 2 : ℝ) * ((Real.cos θ) ^ m * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
              (Real.cos θ) ^ m * Real.cos ((k : ℝ) * θ)) := by
      funext θ
      have hA : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hB : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [hA, hB, Real.cos_add, Real.cos_sub, pow_succ]
      ring
    have hc1 : Continuous (fun θ : ℝ => (Real.cos θ) ^ m * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) :=
      (Real.continuous_cos.pow m).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hc2 : Continuous (fun θ : ℝ => (Real.cos θ) ^ m * Real.cos ((k : ℝ) * θ)) :=
      (Real.continuous_cos.pow m).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 Real.pi)
        (hc2.intervalIntegrable 0 Real.pi)]
    have ih1 := integral_cos_pow_mul_cos_nonneg m (k + 2)
    have ih2 := integral_cos_pow_mul_cos_nonneg m k
    linarith

/-- Uniform Taylor-tail bound for `Real.exp`:
    for `|x| ≤ β` (with `0 ≤ β`) and any truncation order `N : ℕ`,
    `|exp x - ∑_{m < N} x^m / m!| ≤ exp β - ∑_{m < N} β^m / m!`. -/
private lemma abs_exp_sub_partialSum_le {x β : ℝ} (hx : |x| ≤ β) (N : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range N, x ^ m / (Nat.factorial m : ℝ)| ≤
      Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ) := by
  have hsum_x : HasSum (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hsum_β : HasSum (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ)) (Real.exp β) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp β
  have htail_x :
      HasSum (fun m : ℕ => x ^ (m + N) / (Nat.factorial (m + N) : ℝ))
        (Real.exp x - ∑ m ∈ Finset.range N, x ^ m / (Nat.factorial m : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum_x
  have htail_β :
      HasSum (fun m : ℕ => β ^ (m + N) / (Nat.factorial (m + N) : ℝ))
        (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum_β
  rw [← htail_x.tsum_eq, ← htail_β.tsum_eq]
  have hterm : ∀ m : ℕ,
      ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ ≤
        β ^ (m + N) / (Nat.factorial (m + N) : ℝ) := by
    intro m
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + N) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + N))
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (m + N)) hfac_pos.le
  have hnorm_sum : Summable (fun m : ℕ => ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm htail_β.summable
  have hle := norm_tsum_le_tsum_norm hnorm_sum
  calc
    |∑' m : ℕ, x ^ (m + N) / (Nat.factorial (m + N) : ℝ)|
      = ‖∑' m : ℕ, x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ := hle
    _ ≤ ∑' m : ℕ, β ^ (m + N) / (Nat.factorial (m + N) : ℝ) :=
        Summable.tsum_le_tsum hterm hnorm_sum htail_β.summable

/-- **Unconditional Nonnegativity of `besselCosInt`:**
    For EVERY `0 ≤ β` and EVERY `k : ℕ`, `0 ≤ besselCosInt β k`. -/
theorem besselCosInt_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    0 ≤ besselCosInt β k := by
  unfold besselCosInt
  apply mul_nonneg (by positivity)
  set I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ)
  -- For every N, I ≥ -π * (exp β - ∑_{m < N} β^m / m!)
  have hbound : ∀ N : ℕ,
      -(Real.pi * (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ))) ≤ I := by
    intro N
    set S_N : ℝ → ℝ := fun θ =>
      ∑ m ∈ Finset.range N, (β * Real.cos θ) ^ m / (Nat.factorial m : ℝ)
    have hI_N_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, S_N θ * Real.cos ((k : ℝ) * θ) := by
      have hrew :
          (fun θ : ℝ => S_N θ * Real.cos ((k : ℝ) * θ)) =
            fun θ : ℝ =>
              ∑ m ∈ Finset.range N,
                (β ^ m / (Nat.factorial m : ℝ)) * ((Real.cos θ) ^ m * Real.cos ((k : ℝ) * θ)) := by
        funext θ
        simp only [S_N, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow]
        ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_nonneg fun m _ => ?_
        rw [intervalIntegral.integral_const_mul]
        exact mul_nonneg (div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _))
          (integral_cos_pow_mul_cos_nonneg m k)
      · intro m _
        have hc : Continuous (fun θ : ℝ =>
            (β ^ m / (Nat.factorial m : ℝ)) * ((Real.cos θ) ^ m * Real.cos ((k : ℝ) * θ))) :=
          continuous_const.mul
            ((Real.continuous_cos.pow m).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        exact hc.intervalIntegrable 0 Real.pi
    have hcont_SN : Continuous (fun θ : ℝ => S_N θ * Real.cos ((k : ℝ) * θ)) := by
      have hSN : Continuous S_N := by
        refine continuous_finsetSum _ fun m _ => ?_
        exact ((continuous_const.mul Real.continuous_cos).pow m).div_const _
      exact hSN.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hdiff_le :
        (∫ θ in (0 : ℝ)..Real.pi, S_N θ * Real.cos ((k : ℝ) * θ)) - I ≤
          Real.pi * (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ)) := by
      rw [← intervalIntegral.integral_sub (hcont_SN.intervalIntegrable 0 Real.pi)
        ((continuous_exp_cos_mul_cos β k).intervalIntegrable 0 Real.pi)]
      calc
        ∫ θ in (0 : ℝ)..Real.pi,
            (S_N θ * Real.cos ((k : ℝ) * θ) -
              Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ))
          ≤ ∫ _θ in (0 : ℝ)..Real.pi,
              (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ)) := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_SN.sub (continuous_exp_cos_mul_cos β k)).intervalIntegrable 0 Real.pi)
              (continuous_const.intervalIntegrable 0 Real.pi) fun θ _ => ?_
            have hfac : S_N θ * Real.cos ((k : ℝ) * θ) -
                Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ) =
                -(Real.exp (β * Real.cos θ) - S_N θ) * Real.cos ((k : ℝ) * θ) := by ring
            rw [hfac]
            have hcos_abs : |β * Real.cos θ| ≤ β := by
              rw [abs_mul, abs_of_nonneg hβ]
              nlinarith [Real.abs_cos_le_one θ]
            have habs_tail := abs_exp_sub_partialSum_le hcos_abs N
            have hle_abs : -(Real.exp (β * Real.cos θ) - S_N θ) * Real.cos ((k : ℝ) * θ) ≤
                |-(Real.exp (β * Real.cos θ) - S_N θ) * Real.cos ((k : ℝ) * θ)| := le_abs_self _
            have hprod_le : |-(Real.exp (β * Real.cos θ) - S_N θ) * Real.cos ((k : ℝ) * θ)| ≤
                |Real.exp (β * Real.cos θ) - S_N θ| := by
              rw [abs_mul, abs_neg]
              nlinarith [Real.abs_cos_le_one ((k : ℝ) * θ), abs_nonneg (Real.exp (β * Real.cos θ) - S_N θ)]
            linarith
        _ = Real.pi * (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ)) := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  -- Send N → ∞: the lower bound converges to 0
  have hsum_β : HasSum (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ)) (Real.exp β) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp β
  have htend_part : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ))
      atTop (𝓝 (Real.exp β)) := hsum_β.tendsto_sum_nat
  have htend_zero : Tendsto (fun N : ℕ =>
      -(Real.pi * (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ))))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := Real.exp β)).sub htend_part
    have h2 := (h1.const_mul Real.pi).neg
    simpa using h2
  exact le_of_tendsto_of_tendsto' htend_zero tendsto_const_nhds hbound

/-- **Unconditional Nonnegativity of `wilsonCharRatio`:**
    For EVERY `0 ≤ β` and EVERY `n : ℕ`, `0 ≤ wilsonCharRatio β n`. -/
theorem wilsonCharRatio_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ wilsonCharRatio β n := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · cases n with
    | zero =>
      rw [wilsonCharRatio_zero]
      exact zero_le_one
    | succ k =>
      unfold wilsonCharRatio wilsonCharCoeff
      have h0 : su2WeylAvg (fun θ => Real.exp (0 * Real.cos θ) * su2Char (k + 1) θ) = 0 := by
        simpa using su2WeylAvg_su2Char_eq_zero (n := k + 1) (by omega)
      rw [h0, zero_div]
  · rw [wilsonCharRatio_eq_besselCosInt_div hβpos.ne' n]
    exact div_nonneg (besselCosInt_nonneg hβ (n + 1)) (besselCosInt_one_pos hβpos).le

-- ============================================================================
-- Section 3: Exact n-Dependent Continuous SU(2) Character-Ratio Decay
-- ============================================================================

/-- **Sharp Bessel Step Decay:**
    For all `0 ≤ β` and `k : ℕ`, `I_{k+1}(β) ≤ (β / (2 (k + 1))) * I_k(β)`. -/
theorem besselCosInt_succ_le {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    besselCosInt β (k + 1) ≤ (β / (2 * (k + 1 : ℝ))) * besselCosInt β k := by
  have hrec := besselCosInt_recurrence β k
  have hnn : 0 ≤ besselCosInt β (k + 2) := besselCosInt_nonneg hβ (k + 2)
  have hstep : 2 * (k + 1 : ℝ) * besselCosInt β (k + 1) ≤ β * besselCosInt β k := by
    nlinarith
  have hden : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-- **Exact `n`-Dependent Continuous `SU(2)` Character-Ratio Step Decay:**
    For all `0 < β` and all `n : ℕ`,
    `wilsonCharRatio β (n + 1) ≤ (β / (2 * (n + 2))) * wilsonCharRatio β n`. -/
theorem wilsonCharRatio_succ_le {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    wilsonCharRatio β (n + 1) ≤ (β / (2 * (n + 2 : ℝ))) * wilsonCharRatio β n := by
  rw [wilsonCharRatio_eq_besselCosInt_div hβ.ne' (n + 1),
    wilsonCharRatio_eq_besselCosInt_div hβ.ne' n]
  have hb1 : 0 < besselCosInt β 1 := besselCosInt_one_pos hβ
  have hstep := besselCosInt_succ_le hβ.le (n + 1)
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℝ) := by push_cast; ring
  rw [hcast] at hstep
  calc
    besselCosInt β (n + 2) / besselCosInt β 1
      ≤ ((β / (2 * (n + 2 : ℝ))) * besselCosInt β (n + 1)) / besselCosInt β 1 :=
        div_le_div_of_nonneg_right hstep hb1.le
    _ = (β / (2 * (n + 2 : ℝ))) * (besselCosInt β (n + 1) / besselCosInt β 1) := by ring

/-- **Fundamental-Representation Decay (`u_1(β) ≤ β / 4`):**
    For all `0 < β`, `wilsonCharRatio β 1 ≤ β / 4`. -/
theorem wilsonCharRatio_one_le {β : ℝ} (hβ : 0 < β) :
    wilsonCharRatio β 1 ≤ β / 4 := by
  have h := wilsonCharRatio_succ_le hβ 0
  rw [wilsonCharRatio_zero] at h
  norm_num at h
  exact h

/-- **Uniform High-Spin Step Contraction (`n ≥ 1`):**
    For all `0 < β` and `1 ≤ n`, `wilsonCharRatio β (n + 1) ≤ (β / 6) * wilsonCharRatio β n`. -/
theorem wilsonCharRatio_succ_le_div_six {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    wilsonCharRatio β (n + 1) ≤ (β / 6) * wilsonCharRatio β n := by
  have h := wilsonCharRatio_succ_le hβ n
  have hnn : 0 ≤ wilsonCharRatio β n := wilsonCharRatio_nonneg hβ.le n
  have hden : (6 : ℝ) ≤ 2 * (n + 2 : ℝ) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfrac : β / (2 * (n + 2 : ℝ)) ≤ β / 6 :=
    div_le_div_of_nonneg_left hβ.le (by positivity) hden
  exact le_trans h (mul_le_mul_of_nonneg_right hfrac hnn)

/-- **All-Order Geometric Majorant for Continuous `SU(2)` Character Ratios:**
    For every `0 < β` and every `n : ℕ`,
    `wilsonCharRatio β (n + 1) ≤ (β / 4) * (β / 6) ^ n`. -/
theorem wilsonCharRatio_geometric_bound {β : ℝ} (hβ : 0 < β) :
    ∀ n : ℕ, wilsonCharRatio β (n + 1) ≤ (β / 4) * (β / 6) ^ n
  | 0 => by
    simpa using wilsonCharRatio_one_le hβ
  | n + 1 => by
    have ih := wilsonCharRatio_geometric_bound hβ n
    have hstep := wilsonCharRatio_succ_le_div_six hβ (n := n + 1) (by omega)
    have hmul : (β / 6) * wilsonCharRatio β (n + 1) ≤ (β / 6) * ((β / 4) * (β / 6) ^ n) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    calc
      wilsonCharRatio β (n + 2)
        ≤ (β / 6) * wilsonCharRatio β (n + 1) := hstep
      _ ≤ (β / 6) * ((β / 4) * (β / 6) ^ n) := hmul
      _ = (β / 4) * (β / 6) ^ (n + 1) := by ring

-- ============================================================================
-- Section 4: Unconditional Summability & Closed-Form Envelope (All-Order SU(2))
-- ============================================================================

/-- Exact telescoping identity `HasSum (fun n => (n + 1) * r^n) (1 / (1 - r)^2)`
    for `0 ≤ r < 1`. -/
private lemma hasSum_nat_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htele : ∀ N : ℕ,
      (1 - r) * ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n =
        (∑ n ∈ Finset.range N, r ^ n) - (N : ℝ) * r ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hg : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ n) atTop (𝓝 (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat
  have htail : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have hpart :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n)
        atTop (𝓝 (1 / (1 - r) ^ 2)) := by
    have hfun : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) =
        fun N : ℕ => ((∑ n ∈ Finset.range N, r ^ n) - (N : ℝ) * r ^ N) / (1 - r) := by
      funext N
      rw [← htele N, mul_div_cancel_left₀ _ h1r]
    rw [hfun]
    have hlim := (hg.sub htail).div_const (1 - r)
    have hval : ((1 - r)⁻¹ - 0) / (1 - r) = 1 / (1 - r) ^ 2 := by
      field_simp [h1r]; ring
    rwa [hval] at hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr hpart

/-- Exact telescoping identity `HasSum (fun n => ((n+1)*(n+2)/2) * r^n) (1 / (1 - r)^3)`
    for `0 ≤ r < 1`. -/
private lemma hasSum_triangular_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n) (1 / (1 - r) ^ 3) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htele : ∀ N : ℕ,
      (1 - r) * ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n =
        (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) -
          (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n)
      atTop (𝓝 (1 / (1 - r) ^ 2)) :=
    (hasSum_nat_succ_mul_pow hr0 hr1).tendsto_sum_nat
  have htail1 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have htail2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  have htail : Tendsto (fun N : ℕ => (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) atTop (𝓝 0) := by
    have hfun : (fun N : ℕ => (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) =
        fun N : ℕ => ((N : ℝ) ^ 2 * r ^ N + (N : ℝ) * r ^ N) / 2 := by
      funext N; ring
    rw [hfun]
    simpa using (htail2.add htail1).div_const 2
  have hpart :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n)
        atTop (𝓝 (1 / (1 - r) ^ 3)) := by
    have hfun :
        (fun N : ℕ => ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n) =
          fun N : ℕ =>
            ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) -
              (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) / (1 - r) := by
      funext N
      rw [← htele N, mul_div_cancel_left₀ _ h1r]
    rw [hfun]
    have hlim := (h2.sub htail).div_const (1 - r)
    have hval : (1 / (1 - r) ^ 2 - 0) / (1 - r) = 1 / (1 - r) ^ 3 := by
      field_simp [h1r]; ring
    rwa [hval] at hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr hpart

/-- All-order `SU(2)` representation generating function
    `∑_{j ≥ 1/2} (2j + 1)^2 u_j(β) = ∑_{n ≥ 0} (n + 2)^2 u_{n+1}(β)`. -/
def su2AllOrderRepSum (β : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)

/-- Pointwise termwise majorant:
    `((n + 2)^2) * wilsonCharRatio β (n + 1) ≤ β * (((n + 1) * (n + 2)) / 2) * (β / 6)^n`. -/
private lemma su2AllOrderRepTerm_le {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤
      β * ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * (β / 6) ^ n) := by
  have hgeom := wilsonCharRatio_geometric_bound hβ n
  have h1 : ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤
      ((n + 2 : ℝ) ^ 2) * ((β / 4) * (β / 6) ^ n) :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  have h2 : (n + 2 : ℝ) ^ 2 ≤ 2 * (n + 1 : ℝ) * (n + 2 : ℝ) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have h3 : ((n + 2 : ℝ) ^ 2) * ((β / 4) * (β / 6) ^ n) ≤
      (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) * ((β / 4) * (β / 6) ^ n) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)
      ≤ (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) * ((β / 4) * (β / 6) ^ n) := le_trans h1 h3
    _ = β * ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * (β / 6) ^ n) := by ring

/-- **Unconditional Summability of the All-Order `SU(2)` Representation Generating Function:**
    For every `0 < β < 6`, the infinite series `∑' n, (n + 2)^2 * wilsonCharRatio β (n + 1)`
    is summable (discharging the all-order non-Abelian character-sum convergence). -/
theorem summable_su2AllOrderRepSum {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) :
    Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) := by
  have hmaj : Summable (fun n : ℕ => β * ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * (β / 6) ^ n)) :=
    (hasSum_triangular_mul_pow (r := β / 6) (by positivity) (by linarith)).summable.mul_left β
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => su2AllOrderRepTerm_le hβ0 n) hmaj
  exact mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ0.le (n + 1))

/-- **Closed-Form Envelope of the All-Order `SU(2)` Representation Generating Function:**
    For every `0 < β < 6`,
    `∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤ β / (1 - β / 6) ^ 3`. -/
theorem su2AllOrderRepSum_le {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) :
    ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1) ≤ β / (1 - β / 6) ^ 3 := by
  have htri := hasSum_triangular_mul_pow (r := β / 6) (by positivity) (by linarith)
  have hmaj := htri.mul_left β
  have hsum := summable_su2AllOrderRepSum hβ0 hβ6
  calc
    ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)
      ≤ ∑' n : ℕ, β * ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * (β / 6) ^ n) :=
        Summable.tsum_le_tsum (fun n => su2AllOrderRepTerm_le hβ0 n) hsum hmaj.summable
    _ = β * (1 / (1 - β / 6) ^ 3) := hmaj.tsum_eq
    _ = β / (1 - β / 6) ^ 3 := by ring

/-- Nonnegativity of `su2AllOrderRepSum β` for `0 < β < 6`. -/
theorem su2AllOrderRepSum_nonneg {β : ℝ} (hβ0 : 0 < β) :
    0 ≤ su2AllOrderRepSum β :=
  tsum_nonneg fun n => mul_nonneg (by positivity) (wilsonCharRatio_nonneg hβ0.le (n + 1))

-- ============================================================================
-- Section 5: End-to-End Arbitrary-Support (C = 20) Strong-Coupling KP Convergence
-- ============================================================================

/-- **Sharp `C = 20` All-Order KP Contraction (`0 < β ≤ 1 / 50`):**
    For every `0 < β ≤ 1 / 50`:
    `20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) ≤ 1 / 2 < 1`. -/
theorem su2_kp_c20_contraction_le_half {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 50) :
    20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) ≤ 1 / 2 := by
  have hβ6 : β < 6 := by linarith
  have hsum := su2AllOrderRepSum_le hβ0 hβ6
  have h1m : (299 / 300 : ℝ) ≤ 1 - β / 6 := by linarith
  have hpow : (299 / 300 : ℝ) ^ 3 ≤ (1 - β / 6) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1m 3
  have hden_pos : (0 : ℝ) < (1 - β / 6) ^ 3 := by positivity
  have hfrac : β / (1 - β / 6) ^ 3 ≤ (1 / 50 : ℝ) / (299 / 300 : ℝ) ^ 3 := by
    calc
      β / (1 - β / 6) ^ 3 ≤ (1 / 50 : ℝ) / (1 - β / 6) ^ 3 :=
        div_le_div_of_nonneg_right hβ hden_pos.le
      _ ≤ (1 / 50 : ℝ) / (299 / 300 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hnum : 20 * ((1 / 50 : ℝ) / (299 / 300 : ℝ) ^ 3) ≤ 1 / 2 := by norm_num
  linarith

/-- Strict KP contraction `20 * ∑' n, (n + 2)^2 * u_{n+1}(β) < 1` for `0 < β ≤ 1 / 50`. -/
theorem su2_kp_c20_contraction_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 50) :
    20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) < 1 := by
  linarith [su2_kp_c20_contraction_le_half hβ0 hβ]

/-- **End-to-End Arbitrary-Support (`C = 20`) Strong-Coupling KP Convergence (`0 < β ≤ 1 / 50`):**
    Setting `q := 20 * ∑' n, (n + 2)^2 * wilsonCharRatio β (n + 1)`:
    1. `0 ≤ q ∧ q ≤ 1 / 2 < 1`,
    2. the full geometric series `∑' m, q ^ (m + 1)` converges with `∑' m, q ^ (m + 1) ≤ 1`,
    3. the arbitrary connected-support geometric series `∑' m, q ^ (m + 2)` (covering every
       connected polymer of size `|γ| ≥ 2`, and a fortiori every 4D closed surface `|γ| ≥ 6`)
       converges with `∑' m, q ^ (m + 2) ≤ 1 / 2`. -/
theorem su2_kp_arbitrary_support_convergence {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 50) :
    let q := 20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1))
    0 ≤ q ∧ q < 1 ∧
      Summable (fun m : ℕ => q ^ (m + 1)) ∧
      (∑' m : ℕ, q ^ (m + 1)) ≤ 1 ∧
      Summable (fun m : ℕ => q ^ (m + 2)) ∧
      (∑' m : ℕ, q ^ (m + 2)) ≤ 1 / 2 := by
  intro q
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) (su2AllOrderRepSum_nonneg hβ0)
  have hq_half : q ≤ 1 / 2 := su2_kp_c20_contraction_le_half hβ0 hβ
  have hq1 : q < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have h1 : HasSum (fun m : ℕ => q ^ (m + 1)) (q * (1 - q)⁻¹) := by
    have h := hg.mul_left q
    have hfun : (fun m : ℕ => q * q ^ m) = fun m : ℕ => q ^ (m + 1) := by
      funext m; rw [pow_succ']
    rwa [hfun] at h
  have h2 : HasSum (fun m : ℕ => q ^ (m + 2)) (q ^ 2 * (1 - q)⁻¹) := by
    have h := hg.mul_left (q ^ 2)
    have hfun : (fun m : ℕ => q ^ 2 * q ^ m) = fun m : ℕ => q ^ (m + 2) := by
      funext m; rw [pow_add]; ring
    rwa [hfun] at h
  have h1m_pos : 0 < 1 - q := by linarith
  have hsum1_le : ∑' m : ℕ, q ^ (m + 1) ≤ 1 := by
    rw [h1.tsum_eq, ← div_eq_mul_inv, div_le_one h1m_pos]
    linarith
  have hsum2_le : ∑' m : ℕ, q ^ (m + 2) ≤ 1 / 2 := by
    rw [h2.tsum_eq, ← div_eq_mul_inv, div_le_iff₀ h1m_pos]
    nlinarith
  exact ⟨hq0, hq1, h1.summable, hsum1_le, h2.summable, hsum2_le⟩

/-- **Tighter Coupling Window (`0 < β ≤ 1 / 65`):**
    Even the `m ≥ 1` geometric series `∑' m, q ^ (m + 1)` satisfies `≤ 1 / 2`. -/
theorem su2_kp_arbitrary_support_ge_one_le_half {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 65) :
    let q := 20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1))
    Summable (fun m : ℕ => q ^ (m + 1)) ∧ (∑' m : ℕ, q ^ (m + 1)) ≤ 1 / 2 := by
  intro q
  have hβ6 : β < 6 := by linarith
  have hsum := su2AllOrderRepSum_le hβ0 hβ6
  have h1m : (389 / 390 : ℝ) ≤ 1 - β / 6 := by linarith
  have hpow : (389 / 390 : ℝ) ^ 3 ≤ (1 - β / 6) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1m 3
  have hden_pos : (0 : ℝ) < (1 - β / 6) ^ 3 := by positivity
  have hfrac : β / (1 - β / 6) ^ 3 ≤ (1 / 65 : ℝ) / (389 / 390 : ℝ) ^ 3 := by
    calc
      β / (1 - β / 6) ^ 3 ≤ (1 / 65 : ℝ) / (1 - β / 6) ^ 3 :=
        div_le_div_of_nonneg_right hβ hden_pos.le
      _ ≤ (1 / 65 : ℝ) / (389 / 390 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hnum : 20 * ((1 / 65 : ℝ) / (389 / 390 : ℝ) ^ 3) ≤ 1 / 3 := by norm_num
  have hq0 : 0 ≤ q := mul_nonneg (by positivity) (su2AllOrderRepSum_nonneg hβ0)
  have hq_third : q ≤ 1 / 3 := by linarith
  have hq1 : q < 1 := by linarith
  have hg := hasSum_geometric_of_lt_one hq0 hq1
  have h1 : HasSum (fun m : ℕ => q ^ (m + 1)) (q * (1 - q)⁻¹) := by
    have h := hg.mul_left q
    have hfun : (fun m : ℕ => q * q ^ m) = fun m : ℕ => q ^ (m + 1) := by
      funext m; rw [pow_succ']
    rwa [hfun] at h
  have h1m_pos : 0 < 1 - q := by linarith
  refine ⟨h1.summable, ?_⟩
  rw [h1.tsum_eq, ← div_eq_mul_inv, div_le_iff₀ h1m_pos]
  linarith

-- ============================================================================
-- Section 6: Direct Bridge to Physical `SU(2)` Haar / Weyl Semicircle Measure
-- ============================================================================

/-- **Physical `SU(2)` Wilson Measure All-Order Character-Decay Package:**
    For any probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    (in particular `s3HypersphericalMeasure`) and any strong-coupling `0 < β ≤ 1 / 50`,
    the single-plaquette partition function `∫ u, exp (β * halfTr u) ∂μH` equals
    `wilsonCharCoeff β 0`, every character ratio satisfies the exact all-order bound
    `0 ≤ wilsonCharRatio β (n + 1) ≤ (β / 4) * (β / 6) ^ n`, the all-order representation
    series converges with `∑' n, (n + 2)^2 * wilsonCharRatio β (n + 1) ≤ β / (1 - β / 6)^3`,
    and the `C = 20` KP fugacity satisfies `q ≤ 1 / 2 < 1`. -/
theorem su2_physical_wilson_all_order_decay
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 50) :
    (∫ u, Real.exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0) ∧
    (∀ n : ℕ, 0 ≤ wilsonCharRatio β (n + 1) ∧
      wilsonCharRatio β (n + 1) ≤ (β / 4) * (β / 6) ^ n) ∧
    Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) ∧
    20 * (∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * wilsonCharRatio β (n + 1)) ≤ 1 / 2 :=
  ⟨su2_boltzmann_integral_eq_wilsonCharCoeff_zero μH hLaw β,
   fun n => ⟨wilsonCharRatio_nonneg hβ0.le (n + 1), wilsonCharRatio_geometric_bound hβ0 n⟩,
   summable_su2AllOrderRepSum hβ0 (by linarith),
   su2_kp_c20_contraction_le_half hβ0 hβ⟩

end

end MathIR.YM.SU2AllOrderCharacterDecay

#print axioms MathIR.YM.SU2AllOrderCharacterDecay.besselCosInt_recurrence
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.besselCosInt_nonneg
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.wilsonCharRatio_succ_le
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.summable_su2AllOrderRepSum
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.su2AllOrderRepSum_le
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.su2_kp_arbitrary_support_convergence
#print axioms MathIR.YM.SU2AllOrderCharacterDecay.su2_physical_wilson_all_order_decay
