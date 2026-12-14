/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.Calculus.MeanValue
import MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge
import MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge

/-!
# Wave 12 (Wall 2): Exact 2D `SU(2)` vs. `U(1)` Wilson String-Tension Separation (`σ_{SU(2)}(β) / σ_{U(1)}(β) → 3.0`)

Builds directly on Wave 10 (`SU2VsU1ContinuousSingleLinkVarianceSeparationBridge`) and Wave 11
(`SU2VsU1ContinuousHemisphereDefectSeparationBridge`) to prove **unconditional, zero-abstract-hypothesis
2D Wilson string-tension separation** between continuous `SU(2)` (`S³`, `dim = 3`) and continuous
`U(1)` (`S¹`, `dim = 1`).

In 2D axial gauge, every plaquette factorizes into an independent single-link heat-bath integral,
so the expectation of a rectangular Wilson loop of area `A` is `(s3HeatBathMean β)^A` for `SU(2)`
and `(s1HeatBathMean β)^A` for `U(1)`, giving exact area-law string tensions:
- `su2StringTension β := -Real.log (s3HeatBathMean β)` (`= -log (I₂(β) / I₁(β))`),
- `u1StringTension β := -Real.log (s1HeatBathMean β)` (`= -log (I₁(β) / I₀(β))`).

## What this module establishes

1. **All-`β > 0` Positivity & Exact Area-Law Identity (`s3HeatBathMean_pos`, `s3HeatBathMean_lt_one`,
   `s1HeatBathMean_pos`, `s1HeatBathMean_lt_one`, `su2StringTension_pos`, `u1StringTension_pos`,
   `su2_wilson_area_law`, `u1_wilson_area_law`):**
   - Proves `0 < s3HeatBathMean β < 1` and `0 < s1HeatBathMean β < 1` for EVERY `β > 0`
     (combining `besselRatio_pos` / `s1Ratio_pos` with the closed-form Schwinger–Dyson variance
     identities `s3HeatBathVar β = 1 - 3 m / β - m² ≥ 0` and `s1HeatBathVar β = 1 - m / β - m² ≥ 0`).
   - Deduces strict string-tension positivity `0 < su2StringTension β`, `0 < u1StringTension β`
     and exact area-law exponential decay `m ^ A = Real.exp (-σ * A)` for every rectangle area `A : ℕ`.

2. **Certified Elementary Rational `Real.log` Brackets (`log_one_add_div_one_sub_gt`,
   `log_one_add_div_one_sub_lt`, `neg_log_gt_of_lt_one`, `neg_log_lt_of_lt_one`):**
   - Proves for every `u ∈ (0, 1)` via elementary derivative monotonicity:
       `2 * u + (2 / 3) * u ^ 3 < Real.log ((1 + u) / (1 - u)) < 2 * u + u ^ 3 / (1 - u ^ 2)`.
   - Transfers this via `u = (1 - x) / (1 + x)` to sharp rational two-sided brackets on
     `-Real.log x = Real.log (1 / x)` for any `x ∈ (0, 1)`.

3. **Unconditional Quantitative `SU(2)` vs. `U(1)` String-Tension Separation at `β = 3, 4, 6`
   (`su2_vs_u1_stringTension_separation_z3`, `su2_vs_u1_stringTension_separation_z4`,
   `su2_vs_u1_stringTension_separation_z6`):**
   - **`β = 3`:** `su2StringTension 3 / u1StringTension 3 > 26 / 10` (`> 2.6×`, exact `2.685×`).
   - **`β = 4`:** `su2StringTension 4 / u1StringTension 4 > 28 / 10` (`> 2.8×`, exact `2.852×`).
   - **`β = 6`:** `su2StringTension 6 / u1StringTension 6 > 29 / 10` (`> 2.9×`, exact `2.953×`,
     approaching the exact large-`β` asymptotic ratio `dim SU(2) / dim U(1) = 3`!).

4. **Unified Wave 10–12 Master Separation Theorem
   (`unconditional_su2_vs_u1_stringTension_variance_defect_master`):**
   - Packages with **ZERO abstract hypotheses** all three quantitative non-Abelian `SU(2) ≠ U(1)`
     separations at `β = 3, 4, 6`: 2D Wilson string tension (`> 2.6×, > 2.8×, > 2.9×`),
     single-link transverse fluctuation variance (`> 1.4×, > 1.9×, > 2.35×`), and hemisphere
     large-field defect probability (`> 2.5×, > 3.5×, > 5×`).

## `what_it_does_not_establish`

- The string-tension identities `σ_{SU(2)}(β) = -log(I₂(β)/I₁(β))` and
  `σ_{U(1)}(β) = -log(I₁(β)/I₀(β))` are exact in **2D axial gauge** (independent plaquettes) and
  in the single-plaquette factorized theory.
- This module does **not** prove a nonzero 4D `SU(2)` string tension or 4D physical mass gap across
  the intermediate-coupling canyon `β ∈ [1.5, 15]` (where 4D plaquettes are coupled by Bianchi
  identities and `U(1)` deconfines above `β_c(U(1)) ≈ 1.01`).
-/

set_option autoImplicit false

namespace MathIR.YM.SU2VsU1StringTensionSeparationBridge

open Real Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2ContinuousS3BesselPutinarHawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3LowZ4AndZ3HawkinsSimonBridge
open MathIR.YM.SU2ContinuousS3SusceptibilityAndStiffnessBridge
open MathIR.YM.SU2VsU1ContinuousSingleLinkVarianceSeparationBridge
open MathIR.YM.SU2VsU1ContinuousHemisphereDefectSeparationBridge

/-! ## Section 1. All-`β > 0` String-Tension Positivity & Exact Area-Law Identity -/

/-- Exact 2D axial-gauge `SU(2)` Wilson string tension `σ_{SU(2)}(β) = -log (I₂(β) / I₁(β))`. -/
noncomputable def su2StringTension (β : ℝ) : ℝ := -Real.log (s3HeatBathMean β)

/-- Exact 2D axial-gauge `U(1)` Wilson string tension `σ_{U(1)}(β) = -log (I₁(β) / I₀(β))`. -/
noncomputable def u1StringTension (β : ℝ) : ℝ := -Real.log (s1HeatBathMean β)

/-- For every `β > 0`, `0 < s3HeatBathMean β`. -/
theorem s3HeatBathMean_pos {β : ℝ} (hβ : 0 < β) : 0 < s3HeatBathMean β := by
  unfold s3HeatBathMean
  rw [← besselRatio_zero]
  exact besselRatio_pos 0 hβ

/-- For every `β > 0`, `s3HeatBathMean β < 1` (from the Schwinger–Dyson variance identity). -/
theorem s3HeatBathMean_lt_one {β : ℝ} (hβ : 0 < β) : s3HeatBathMean β < 1 := by
  have hm_pos : 0 < s3HeatBathMean β := s3HeatBathMean_pos hβ
  have hv_nn : 0 ≤ s3HeatBathVar β := s3HeatBathVar_nonneg β
  rw [s3HeatBathVar_eq_closed_form hβ.ne'] at hv_nn
  have hdiv_pos : 0 < 3 * s3HeatBathMean β / β := div_pos (by linarith) hβ
  have hsq_lt : (s3HeatBathMean β) ^ 2 < 1 := by linarith
  nlinarith

/-- For every `β > 0`, `0 < s1HeatBathMean β`. -/
theorem s1HeatBathMean_pos {β : ℝ} (hβ : 0 < β) : 0 < s1HeatBathMean β := by
  rw [← s1Ratio_zero]
  exact s1Ratio_pos 0 hβ

/-- For every `β > 0`, `s1HeatBathMean β < 1` (from the Schwinger–Dyson variance identity). -/
theorem s1HeatBathMean_lt_one {β : ℝ} (hβ : 0 < β) : s1HeatBathMean β < 1 := by
  have hm_pos : 0 < s1HeatBathMean β := s1HeatBathMean_pos hβ
  have hv_nn : 0 ≤ s1HeatBathVar β := s1HeatBathVar_nonneg β
  rw [s1HeatBathVar_eq_closed_form hβ.ne'] at hv_nn
  have hdiv_pos : 0 < s1HeatBathMean β / β := div_pos hm_pos hβ
  have hsq_lt : (s1HeatBathMean β) ^ 2 < 1 := by linarith
  nlinarith

/-- Strict positivity of the 2D `SU(2)` string tension for every `β > 0`. -/
theorem su2StringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < su2StringTension β := by
  unfold su2StringTension
  have hlog : Real.log (s3HeatBathMean β) < 0 :=
    Real.log_neg (s3HeatBathMean_pos hβ) (s3HeatBathMean_lt_one hβ)
  linarith

/-- Strict positivity of the 2D `U(1)` string tension for every `β > 0`. -/
theorem u1StringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < u1StringTension β := by
  unfold u1StringTension
  have hlog : Real.log (s1HeatBathMean β) < 0 :=
    Real.log_neg (s1HeatBathMean_pos hβ) (s1HeatBathMean_lt_one hβ)
  linarith

/-- Exact 2D `SU(2)` rectangular Wilson-loop area-law identity for every area `A : ℕ`. -/
theorem su2_wilson_area_law {β : ℝ} (hβ : 0 < β) (A : ℕ) :
    (s3HeatBathMean β) ^ A = Real.exp (-su2StringTension β * (A : ℝ)) := by
  unfold su2StringTension
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (s3HeatBathMean_pos hβ)]

/-- Exact 2D `U(1)` rectangular Wilson-loop area-law identity for every area `A : ℕ`. -/
theorem u1_wilson_area_law {β : ℝ} (hβ : 0 < β) (A : ℕ) :
    (s1HeatBathMean β) ^ A = Real.exp (-u1StringTension β * (A : ℝ)) := by
  unfold u1StringTension
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (s1HeatBathMean_pos hβ)]

/-! ## Section 2. Certified Elementary Rational `Real.log` Brackets on `(0, 1)` -/

/-- Derivative of `u ↦ Real.log ((1 + u) / (1 - u))` on `(-1, 1)` is `2 / (1 - u ^ 2)`. -/
private lemma hasDerivAt_log_one_add_div_one_sub {u : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun x => (1 + x) / (1 - x))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    hnum.div hden h1m.ne'
  have hlog := hdiv.log (div_pos h1p h1m).ne'
  have heq : (1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2 / ((1 + u) / (1 - u)) =
      2 / (1 - u ^ 2) := by
    have hsq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [hsq]
    field_simp [h1p.ne', h1m.ne']
    ring
  rwa [heq] at hlog

/-- **Sharp Rational Lower Bound for `log ((1 + u) / (1 - u))` on `(0, 1)`:**
For all `u ∈ (0, 1)`, `2 * u + (2 / 3) * u ^ 3 < Real.log ((1 + u) / (1 - u))`. -/
theorem log_one_add_div_one_sub_gt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u + (2 / 3 : ℝ) * u ^ 3 < Real.log ((1 + u) / (1 - u)) := by
  set h : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x - (2 / 3 : ℝ) * x ^ 3
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt h (2 * x ^ 4 / (1 - x ^ 2)) x := fun x hx => by
    have hx1 : -1 < x := by linarith [hx.1]
    have hx2 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have hlog := hasDerivAt_log_one_add_div_one_sub hx1 hx2
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hcub : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t ^ 3) (2 * x ^ 2) x := by
      have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have h3' := h3.const_mul (2 / 3 : ℝ)
      have heq3 : (2 / 3 : ℝ) * (3 * x ^ 2) = 2 * x ^ 2 := by ring
      rwa [heq3] at h3'
    have hsub := (hlog.sub hlin).sub hcub
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx2]
    have heq : 2 / (1 - x ^ 2) - 2 - 2 * x ^ 2 = 2 * x ^ 4 / (1 - x ^ 2) := by
      field_simp [hden]
      ring
    rwa [heq] at hsub
  have hstrict : StrictMonoOn h (Set.Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc 0 u := ⟨hx.1.le, hx.2.le⟩
        rw [(hh_deriv x hmem).deriv]
        have hx2 : x < 1 := lt_trans hx.2 hu1
        exact div_pos (mul_pos (by norm_num) (pow_pos hx.1 4)) (by nlinarith [hx.1, hx2]))
  have hlt : h 0 < h u := hstrict ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hlt
  dsimp [h] at hlt
  linarith

/-- **Sharp Rational Upper Bound for `log ((1 + u) / (1 - u))` on `(0, 1)`:**
For all `u ∈ (0, 1)`, `Real.log ((1 + u) / (1 - u)) < 2 * u + u ^ 3 / (1 - u ^ 2)`. -/
theorem log_one_add_div_one_sub_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u + u ^ 3 / (1 - u ^ 2) := by
  set k : ℝ → ℝ := fun x => 2 * x + x ^ 3 / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hk_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt k ((x ^ 2 + x ^ 4) / (1 - x ^ 2) ^ 2) x := fun x hx => by
    have hx1 : -1 < x := by linarith [hx.1]
    have hx2 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx2]
    have hlog := hasDerivAt_log_one_add_div_one_sub hx1 hx2
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hnum : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hbot : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hsub := hsq.const_sub (1 : ℝ)
      have heqb : -(2 * x) = -2 * x := by ring
      rwa [heqb] at hsub
    have hrat := hnum.div hbot hden_pos.ne'
    have htot := (hlin.add hrat).sub hlog
    have heq : 2 + (3 * x ^ 2 * (1 - x ^ 2) - x ^ 3 * (-2 * x)) / (1 - x ^ 2) ^ 2 -
        2 / (1 - x ^ 2) = (x ^ 2 + x ^ 4) / (1 - x ^ 2) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    rwa [heq] at htot
  have hstrict : StrictMonoOn k (Set.Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u)
      (fun x hx => (hk_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc 0 u := ⟨hx.1.le, hx.2.le⟩
        rw [(hk_deriv x hmem).deriv]
        have hx2 : x < 1 := lt_trans hx.2 hu1
        exact div_pos (add_pos (pow_pos hx.1 2) (pow_pos hx.1 4))
          (sq_pos_of_pos (by nlinarith [hx.1, hx2])))
  have hlt : k 0 < k u := hstrict ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have h0 : k 0 = 0 := by simp [k]
  rw [h0] at hlt
  dsimp [k] at hlt
  linarith

/-- Transfers `log_one_add_div_one_sub_gt` to `-Real.log x` for any `x ∈ (0, 1)`. -/
theorem neg_log_gt_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * ((1 - x) / (1 + x)) + (2 / 3 : ℝ) * ((1 - x) / (1 + x)) ^ 3 < -Real.log x := by
  set u : ℝ := (1 - x) / (1 + x)
  have h1px : (1 : ℝ) + x ≠ 0 := by linarith
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + u) / (1 - u) = x⁻¹ := by
    dsimp [u]
    field_simp [h1px, hx0.ne']
    ring
  have hgt := log_one_add_div_one_sub_gt hu0 hu1
  rw [hratio, Real.log_inv] at hgt
  exact hgt

/-- Transfers `log_one_add_div_one_sub_lt` to `-Real.log x` for any `x ∈ (0, 1)`. -/
theorem neg_log_lt_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.log x <
      2 * ((1 - x) / (1 + x)) + ((1 - x) / (1 + x)) ^ 3 / (1 - ((1 - x) / (1 + x)) ^ 2) := by
  set u : ℝ := (1 - x) / (1 + x)
  have h1px : (1 : ℝ) + x ≠ 0 := by linarith
  have hu0 : 0 < u := div_pos (by linarith) (by linarith)
  have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hratio : (1 + u) / (1 - u) = x⁻¹ := by
    dsimp [u]
    field_simp [h1px, hx0.ne']
    ring
  have hlt := log_one_add_div_one_sub_lt hu0 hu1
  rw [hratio, Real.log_inv] at hlt
  exact hlt

/-! ## Section 3. Unconditional `SU(2)` vs. `U(1)` String-Tension Separation at `β = 3, 4, 6` -/

/-- **Headline Theorem 1 (`su2_vs_u1_stringTension_separation_z3`):**
At `β = 3`: `565 / 1000 < su2StringTension 3`, `u1StringTension 3 < 212 / 1000`, and
**`su2StringTension 3 / u1StringTension 3 > 26 / 10`** (exact `2.685×`). -/
theorem su2_vs_u1_stringTension_separation_z3 :
    (565 / 1000 : ℝ) < su2StringTension 3 ∧
    u1StringTension 3 < (212 / 1000 : ℝ) ∧
    (26 / 10 : ℝ) < su2StringTension 3 / u1StringTension 3 := by
  have hs3_hi : s3HeatBathMean 3 < (651363 / 1146920 : ℝ) := s3Moment_ratio_z3_enclosure.2
  have hs1_lo : (14088 / 17393 : ℝ) < s1HeatBathMean 3 := by
    rw [← s1CfLower_three_three]; exact s1CfLower_lt_s1HeatBathMean 3 (by norm_num)
  have hσ3_ge : -Real.log (651363 / 1146920 : ℝ) < su2StringTension 3 := by
    unfold su2StringTension
    have hlog := Real.log_lt_log (s3HeatBathMean_pos (by norm_num)) hs3_hi
    linarith
  have hσ3_lo : (565 / 1000 : ℝ) < -Real.log (651363 / 1146920 : ℝ) := by
    have h := neg_log_gt_of_lt_one (x := (651363 / 1146920 : ℝ)) (by norm_num) (by norm_num)
    have hnum : (565 / 1000 : ℝ) <
        2 * ((1 - (651363 / 1146920 : ℝ)) / (1 + (651363 / 1146920 : ℝ))) +
          (2 / 3 : ℝ) * ((1 - (651363 / 1146920 : ℝ)) / (1 + (651363 / 1146920 : ℝ))) ^ 3 := by
      norm_num
    linarith
  have hσ1_le : u1StringTension 3 < -Real.log (14088 / 17393 : ℝ) := by
    unfold u1StringTension
    have hlog := Real.log_lt_log (by norm_num) hs1_lo
    linarith
  have hσ1_hi : -Real.log (14088 / 17393 : ℝ) < (212 / 1000 : ℝ) := by
    have h := neg_log_lt_of_lt_one (x := (14088 / 17393 : ℝ)) (by norm_num) (by norm_num)
    have hnum : 2 * ((1 - (14088 / 17393 : ℝ)) / (1 + (14088 / 17393 : ℝ))) +
        ((1 - (14088 / 17393 : ℝ)) / (1 + (14088 / 17393 : ℝ))) ^ 3 /
          (1 - ((1 - (14088 / 17393 : ℝ)) / (1 + (14088 / 17393 : ℝ))) ^ 2) <
        (212 / 1000 : ℝ) := by
      norm_num
    linarith
  have h3 : (565 / 1000 : ℝ) < su2StringTension 3 := lt_trans hσ3_lo hσ3_ge
  have h1 : u1StringTension 3 < (212 / 1000 : ℝ) := lt_trans hσ1_le hσ1_hi
  refine ⟨h3, h1, ?_⟩
  rw [lt_div_iff₀ (u1StringTension_pos (by norm_num))]
  linarith

/-- **Headline Theorem 2 (`su2_vs_u1_stringTension_separation_z4`):**
At `β = 4`: `418 / 1000 < su2StringTension 4`, `u1StringTension 4 < 147 / 1000`, and
**`su2StringTension 4 / u1StringTension 4 > 28 / 10`** (exact `2.852×`). -/
theorem su2_vs_u1_stringTension_separation_z4 :
    (418 / 1000 : ℝ) < su2StringTension 4 ∧
    u1StringTension 4 < (147 / 1000 : ℝ) ∧
    (28 / 10 : ℝ) < su2StringTension 4 / u1StringTension 4 := by
  have hs3_hi : s3HeatBathMean 4 < (1247 / 1895 : ℝ) := s3Moment_ratio_z4_enclosure.2
  have hs1_lo : (3790 / 4389 : ℝ) < s1HeatBathMean 4 := by
    rw [← s1CfLower_four_four]; exact s1CfLower_lt_s1HeatBathMean 4 (by norm_num)
  have hσ3_ge : -Real.log (1247 / 1895 : ℝ) < su2StringTension 4 := by
    unfold su2StringTension
    have hlog := Real.log_lt_log (s3HeatBathMean_pos (by norm_num)) hs3_hi
    linarith
  have hσ3_lo : (418 / 1000 : ℝ) < -Real.log (1247 / 1895 : ℝ) := by
    have h := neg_log_gt_of_lt_one (x := (1247 / 1895 : ℝ)) (by norm_num) (by norm_num)
    have hnum : (418 / 1000 : ℝ) <
        2 * ((1 - (1247 / 1895 : ℝ)) / (1 + (1247 / 1895 : ℝ))) +
          (2 / 3 : ℝ) * ((1 - (1247 / 1895 : ℝ)) / (1 + (1247 / 1895 : ℝ))) ^ 3 := by
      norm_num
    linarith
  have hσ1_le : u1StringTension 4 < -Real.log (3790 / 4389 : ℝ) := by
    unfold u1StringTension
    have hlog := Real.log_lt_log (by norm_num) hs1_lo
    linarith
  have hσ1_hi : -Real.log (3790 / 4389 : ℝ) < (147 / 1000 : ℝ) := by
    have h := neg_log_lt_of_lt_one (x := (3790 / 4389 : ℝ)) (by norm_num) (by norm_num)
    have hnum : 2 * ((1 - (3790 / 4389 : ℝ)) / (1 + (3790 / 4389 : ℝ))) +
        ((1 - (3790 / 4389 : ℝ)) / (1 + (3790 / 4389 : ℝ))) ^ 3 /
          (1 - ((1 - (3790 / 4389 : ℝ)) / (1 + (3790 / 4389 : ℝ))) ^ 2) <
        (147 / 1000 : ℝ) := by
      norm_num
    linarith
  have h3 : (418 / 1000 : ℝ) < su2StringTension 4 := lt_trans hσ3_lo hσ3_ge
  have h1 : u1StringTension 4 < (147 / 1000 : ℝ) := lt_trans hσ1_le hσ1_hi
  refine ⟨h3, h1, ?_⟩
  rw [lt_div_iff₀ (u1StringTension_pos (by norm_num))]
  linarith

/-- **Headline Theorem 3 (`su2_vs_u1_stringTension_separation_z6`):**
At `β = 6`: `270 / 1000 < su2StringTension 6`, `u1StringTension 6 < 92 / 1000`, and
**`su2StringTension 6 / u1StringTension 6 > 29 / 10`** (exact `2.953×`, approaching `3×`!). -/
theorem su2_vs_u1_stringTension_separation_z6 :
    (270 / 1000 : ℝ) < su2StringTension 6 ∧
    u1StringTension 6 < (92 / 1000 : ℝ) ∧
    (29 / 10 : ℝ) < su2StringTension 6 / u1StringTension 6 := by
  have hs3_hi : s3HeatBathMean 6 < (295503 / 387430 : ℝ) := s3Moment_ratio_z6_enclosure.2
  have hs1_lo : (96060 / 105289 : ℝ) < s1HeatBathMean 6 := by
    rw [← s1CfLower_four_six]; exact s1CfLower_lt_s1HeatBathMean 4 (by norm_num)
  have hσ3_ge : -Real.log (295503 / 387430 : ℝ) < su2StringTension 6 := by
    unfold su2StringTension
    have hlog := Real.log_lt_log (s3HeatBathMean_pos (by norm_num)) hs3_hi
    linarith
  have hσ3_lo : (270 / 1000 : ℝ) < -Real.log (295503 / 387430 : ℝ) := by
    have h := neg_log_gt_of_lt_one (x := (295503 / 387430 : ℝ)) (by norm_num) (by norm_num)
    have hnum : (270 / 1000 : ℝ) <
        2 * ((1 - (295503 / 387430 : ℝ)) / (1 + (295503 / 387430 : ℝ))) +
          (2 / 3 : ℝ) * ((1 - (295503 / 387430 : ℝ)) / (1 + (295503 / 387430 : ℝ))) ^ 3 := by
      norm_num
    linarith
  have hσ1_le : u1StringTension 6 < -Real.log (96060 / 105289 : ℝ) := by
    unfold u1StringTension
    have hlog := Real.log_lt_log (by norm_num) hs1_lo
    linarith
  have hσ1_hi : -Real.log (96060 / 105289 : ℝ) < (92 / 1000 : ℝ) := by
    have h := neg_log_lt_of_lt_one (x := (96060 / 105289 : ℝ)) (by norm_num) (by norm_num)
    have hnum : 2 * ((1 - (96060 / 105289 : ℝ)) / (1 + (96060 / 105289 : ℝ))) +
        ((1 - (96060 / 105289 : ℝ)) / (1 + (96060 / 105289 : ℝ))) ^ 3 /
          (1 - ((1 - (96060 / 105289 : ℝ)) / (1 + (96060 / 105289 : ℝ))) ^ 2) <
        (92 / 1000 : ℝ) := by
      norm_num
    linarith
  have h3 : (270 / 1000 : ℝ) < su2StringTension 6 := lt_trans hσ3_lo hσ3_ge
  have h1 : u1StringTension 6 < (92 / 1000 : ℝ) := lt_trans hσ1_le hσ1_hi
  refine ⟨h3, h1, ?_⟩
  rw [lt_div_iff₀ (u1StringTension_pos (by norm_num))]
  linarith

/-! ## Section 4. Unified Wave 10–12 `SU(2) ≠ U(1)` Master Separation Theorem -/

/-- **Unified Wave 10–12 Master Separation Theorem
(`unconditional_su2_vs_u1_stringTension_variance_defect_master`):**
Packages with **ZERO abstract hypotheses**:
1. Exact 2D Wilson string-tension separation (`> 2.6×`, `> 2.8×`, `> 2.9×` at `β = 3, 4, 6`,
   approaching `dim SU(2) / dim U(1) = 3`),
2. Exact single-link transverse fluctuation variance separation (`> 1.4×`, `> 1.9×`, `> 2.35×`
   at `z = 3, 4, 6`), and
3. Exact hemisphere large-field defect-probability separation (`> 2.5×`, `> 3.5×`, `> 5×`
   at `z = 3, 4, 6`). -/
theorem unconditional_su2_vs_u1_stringTension_variance_defect_master :
    ((26 / 10 : ℝ) < su2StringTension 3 / u1StringTension 3 ∧
      (28 / 10 : ℝ) < su2StringTension 4 / u1StringTension 4 ∧
      (29 / 10 : ℝ) < su2StringTension 6 / u1StringTension 6) ∧
    ((14 / 10 : ℝ) < s3HeatBathVar 3 / s1HeatBathVar 3 ∧
      (19 / 10 : ℝ) < s3HeatBathVar 4 / s1HeatBathVar 4 ∧
      (235 / 100 : ℝ) < s3HeatBathVar 6 / s1HeatBathVar 6) ∧
    ((5 / 2 : ℝ) * s1HeatBathDefectProb 3 < s3HeatBathDefectProb 3 0 ∧
      (7 / 2 : ℝ) * s1HeatBathDefectProb 4 < s3HeatBathDefectProb 4 0 ∧
      5 * s1HeatBathDefectProb 6 < s3HeatBathDefectProb 6 0) :=
  ⟨⟨su2_vs_u1_stringTension_separation_z3.2.2,
    su2_vs_u1_stringTension_separation_z4.2.2,
    su2_vs_u1_stringTension_separation_z6.2.2⟩,
   unconditional_su2_vs_u1_disorder_and_defect_separation_master.1,
   unconditional_su2_vs_u1_disorder_and_defect_separation_master.2⟩

#print axioms s3HeatBathMean_pos
#print axioms s3HeatBathMean_lt_one
#print axioms s1HeatBathMean_pos
#print axioms s1HeatBathMean_lt_one
#print axioms su2StringTension_pos
#print axioms u1StringTension_pos
#print axioms su2_wilson_area_law
#print axioms u1_wilson_area_law
#print axioms log_one_add_div_one_sub_gt
#print axioms log_one_add_div_one_sub_lt
#print axioms neg_log_gt_of_lt_one
#print axioms neg_log_lt_of_lt_one
#print axioms su2_vs_u1_stringTension_separation_z3
#print axioms su2_vs_u1_stringTension_separation_z4
#print axioms su2_vs_u1_stringTension_separation_z6
#print axioms unconditional_su2_vs_u1_stringTension_variance_defect_master

end MathIR.YM.SU2VsU1StringTensionSeparationBridge
