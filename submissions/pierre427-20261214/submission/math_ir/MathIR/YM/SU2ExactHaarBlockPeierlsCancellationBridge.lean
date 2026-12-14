/-
  SU2ExactHaarBlockPeierlsCancellationBridge.lean — Exact β-Independent Nonlinear 4D 2⁴ SU(2) Block
  Haar Peierls Cancellation & Balaban Large-Field Closure

  Target toolchain: Lean 4.32.0 + Mathlib (MathIR package).
  Scope: exploratory_research (NOT mlx2 runtime verification).

  Core analytical breakthrough (Category C/D constructive closure):
    Previously, bounding the 4D 2⁴ SU(2) Wilson block large-field probability via a
    small-field Haar ball lower bound `Z_{2⁴}(β) ≥ c · β^{-51/2}` left a diverging
    `O(β^{+51/2})` polynomial prefactor in front of `exp(-c β η)` as `β → ∞`
    (the residual Haar-integration blocker noted in `SU2NonlinearBlockCoercivityBridge`
    and `BalabanSmallLargeFieldRGBridge`).

    This module eliminates that `β^{+51/2}` prefactor IDENTICALLY on the full compact
    nonlinear manifold `SU(2)^{17}` without linearization, without small-field truncation,
    and without assuming 4D reflection positivity:

    1. **Elementary Two-Sided `S³` Integral Envelope (`a^{-3/2}`):**
       For `I(a) := ∫ u in (0:ℝ)..2, exp(-a * u) * √(u * (2 - u))`:
         - Upper bound (all `a > 0`): `I(a) ≤ √2 / (a * √a)` via AM-GM and exact FTC
           antiderivative `F(u) = -(u + 2/a) * exp(-a * u)`.
         - Lower bound (all `a ≥ 1`): `(2 / (3 * e)) / (a * √a) ≤ I(a)` on `[0, 1/a]`.
       Consequently, for any `α > 0` and `γ ≥ 1`, the ratio `I(α) / I(γ)` depends only on
       `γ / α`, cancelling `β^{-3/2}` per link identically.

    2. **Canonical Bi-Invariant Haar Transfer (`physHaarSU2`):**
       Constructs the explicit topological-group isomorphism (`toPhysSU2` / `ofPhysSU2`,
       proved `Homeomorph` and `MulEquiv` preserving `halfTr` identically) between
       `SU2PhysicalWilson.SU2` and `PhysicalSU2WilsonMeasure.SU2`, pushes forward
       `SU2PhysicalWilson.canonicalHaarSU2` to `physHaarSU2`, proves `IsProbabilityMeasure`,
       `IsMulLeftInvariant`, and `IsMulRightInvariant` on `physHaarSU2`, and derives
       `∫ u, exp(-a * (1 - u.halfTr)) ∂physHaarSU2 = (2 / π) * I(a)`.

    3. **Exact Global Nonlinear Upper Bound on the 4D `2⁴` Block (`C_up = 10`):**
       In axial gauge on `block2x2x2x2Lattice` (16 sites, 32 links, 15 tree links, 17 free
       links, 24 plaquettes), every plaquette holonomy satisfies a global nonlinear chord
       bound yielding `blockWilsonDefect (axialConfigOfFin17 V) ≤ 10 * ∑ i : Fin 17, (1 - (V i).halfTr)`
       on ALL of `SU(2)^{17}` (exact maximum free-link multiplicity sum `C_up = 10`).
       Paired with `nonlinear_block_coercive_l2` (`c_low = 1/8`) and `nonlinear_block_coercive_linf`
       (`1 - halfTr(V i) ≤ 3 * blockWilsonDefect`), this gives an exact factorized two-sided
       sandwich on the entire compact group `SU(2)^{17}`.

    4. **Exact `β^{-51/2}` Block Partition Function Scaling & `β`-Independent Peierls Bound:**
       Integrating over the 17-link product Haar measure `blockHaar17 = Measure.pi (fun _ => physHaarSU2)`:
         - Two-sided non-perturbative `β^{-51/2}` partition function scaling law for `blockPartitionZ β`.
         - Exact `β`-independent nonlinear large-field probability bound for ALL `β ≥ 1 / 10`
           and ALL `η > 0` (non-vacuous for `0 < η < 2`, since `1 - halfTr U ∈ [0, 2]`):
             `blockWilsonProb β (blockLargeFieldEvent η) ≤ C_block * exp(-β * η / 6)`,
           where `C_block = (1920 * √5 * e) ^ 17 ≈ 1.38 × 10⁶⁹` is strictly independent of `β`
           and `η` (becoming strictly `< 1` for `β * η > 102 * ln(1920 √5 e) ≈ 955.2`, and
           decaying exponentially to `0` as `β → ∞`).

    5. **All-Scales Summability at the 4D `SU(2)` Running Coupling (`β_k = 4 / g_k²`):**
       At the 4D `SU(2)` asymptotic-freedom running coupling `β_k = 4 / g_k²` (for all
       `0 < g₀² ≤ 40`), the actual `2⁴` block Haar large-field probability is dominated at
       every RG scale `k : ℕ` by `C_block * exp (-(2 * η / 3) / g_k²)` and is proved
       `Summable` over all `k : ℕ` with an explicit closed-form geometric series upper bound
       via `BalabanSmallLargeFieldRG.summable_largeFieldErr` and `tsum_largeFieldErr`.

  What this module does NOT establish:
    - This is a single-block (`2⁴`, 17 free links) axial-gauge exact Haar large-field bound
      with free boundary conditions; it does NOT prove the Faddeev–Popov gauge-fixing identity
      equating the 32-link gauge-invariant `block2x2x2x2Lattice` Wilson integral to the 17-link
      axial-gauge integral `blockPartitionZ β` (though bi-invariance of `physHaarSU2` proved
      here is the direct prerequisite for that identity).
    - It does NOT couple arbitrarily many `2⁴` blocks on a growing 4D torus `T_L^4` with
      `L → ∞` or control inter-block boundary fluctuation determinants.
    - It does NOT link `blockWilsonProb` to the abstract RG remainder `rem k` or mass-gap
      error `ε k` in `PhysicalBlockSpinRGBridge`, nor does it discharge the small-field
      perturbative fluctuation remainder `C_pert * g_k⁴` or the IR mass-gap seed `m k₀ > 0`.
    - It does NOT establish a full constructive 4D continuum Yang–Mills theory or solve the
      Millennium Mass Gap problem.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.PhysicalSU2WilsonMeasure
import MathIR.YM.SU2SmallFieldQuadraticCoercivityBridge
import MathIR.YM.SU2NonlinearBlockCoercivityBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option linter.unusedVariables false

namespace MathIR.YM.SU2ExactHaarBlockPeierlsCancellation

open MeasureTheory Filter Topology Real
open MathIR.YM.PhysicalSU2WilsonMeasure
open MathIR.YM.SU2SmallFieldQuadraticCoercivity
open MathIR.YM.SU2NonlinearBlockCoercivity
open MathIR.YM.BalabanSmallLargeFieldRG

-- ============================================================================
-- Section 1: Elementary Two-Sided `a^{-3/2}` Envelope for the `S³` Boltzmann Integral
-- ============================================================================

/-- The 1D `S³` Boltzmann defect integral
    `I(a) = ∫ u in (0:ℝ)..2, exp (-a * u) * √(u * (2 - u))`
    arising from `u = 1 - halfTr(U)` on `SU(2) ≅ S³`. -/
noncomputable def s3BoltzDefectIntegral (a : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u))

lemma continuous_s3BoltzDefectIntegrand (a : ℝ) :
    Continuous (fun u : ℝ => Real.exp (-a * u) * Real.sqrt (u * (2 - u))) := by
  have h1 : Continuous (fun u : ℝ => Real.exp (-a * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun u : ℝ => Real.sqrt (u * (2 - u))) :=
    Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))
  exact h1.mul h2

/-- **Elementary Exact Upper Bound (`s3BoltzDefectIntegral_le`):**
    For ALL `a > 0`, `I(a) ≤ √2 / (a * √a)`.
    Proof uses `√(u (2 - u)) ≤ √2 · √u`, AM-GM `√u ≤ (a u + 1) / (2 √a)`, and the
    exact antiderivative `F(u) = -(u + 2 / a) * exp (-a * u)` of `(a u + 1) * exp (-a * u)`. -/
theorem s3BoltzDefectIntegral_le {a : ℝ} (ha : 0 < a) :
    s3BoltzDefectIntegral a ≤ Real.sqrt 2 / (a * Real.sqrt a) := by
  unfold s3BoltzDefectIntegral
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 2,
      Real.exp (-a * u) * Real.sqrt (u * (2 - u)) ≤
        (Real.sqrt 2 / (2 * Real.sqrt a)) * ((a * u + 1) * Real.exp (-a * u)) := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hsqrt1 : Real.sqrt (u * (2 - u)) ≤ Real.sqrt (2 * u) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hsqrt2 : Real.sqrt (2 * u) = Real.sqrt 2 * Real.sqrt u :=
      Real.sqrt_mul (by norm_num) u
    have hamgm : 2 * Real.sqrt a * Real.sqrt u ≤ a * u + 1 := by
      have hsq : 0 ≤ (Real.sqrt (a * u) - 1) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (a * u) = Real.sqrt a * Real.sqrt u :=
        Real.sqrt_mul ha.le u
      have hsqau : Real.sqrt (a * u) ^ 2 = a * u :=
        Real.sq_sqrt (mul_nonneg ha.le hu0)
      nlinarith
    have hsqrtu : Real.sqrt u ≤ (a * u + 1) / (2 * Real.sqrt a) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hbound : Real.sqrt (u * (2 - u)) ≤
        (Real.sqrt 2 / (2 * Real.sqrt a)) * (a * u + 1) := by
      calc Real.sqrt (u * (2 - u))
          ≤ Real.sqrt 2 * Real.sqrt u := by linarith
        _ ≤ Real.sqrt 2 * ((a * u + 1) / (2 * Real.sqrt a)) :=
            mul_le_mul_of_nonneg_left hsqrtu (Real.sqrt_nonneg 2)
        _ = (Real.sqrt 2 / (2 * Real.sqrt a)) * (a * u + 1) := by ring
    have hexp : 0 ≤ Real.exp (-a * u) := (Real.exp_pos _).le
    calc Real.exp (-a * u) * Real.sqrt (u * (2 - u))
        ≤ Real.exp (-a * u) * ((Real.sqrt 2 / (2 * Real.sqrt a)) * (a * u + 1)) :=
          mul_le_mul_of_nonneg_left hbound hexp
      _ = (Real.sqrt 2 / (2 * Real.sqrt a)) * ((a * u + 1) * Real.exp (-a * u)) := by ring
  have hint1 : IntervalIntegrable
      (fun u => Real.exp (-a * u) * Real.sqrt (u * (2 - u))) volume 0 2 :=
    (continuous_s3BoltzDefectIntegrand a).intervalIntegrable 0 2
  have hcont2 : Continuous (fun u : ℝ => (a * u + 1) * Real.exp (-a * u)) :=
    ((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hint2 : IntervalIntegrable
      (fun u => (Real.sqrt 2 / (2 * Real.sqrt a)) * ((a * u + 1) * Real.exp (-a * u)))
      volume 0 2 :=
    (continuous_const.mul hcont2).intervalIntegrable 0 2
  have hle_int :
      ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u)) ≤
        ∫ u in (0 : ℝ)..2,
          (Real.sqrt 2 / (2 * Real.sqrt a)) * ((a * u + 1) * Real.exp (-a * u)) :=
    intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 hpt
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => -(t + 2 / a) * Real.exp (-a * t))
        ((a * u + 1) * Real.exp (-a * u)) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => -(t + 2 / a)) (-1) u :=
      ((hasDerivAt_id u).add_const (2 / a)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-a * t))
        (Real.exp (-a * u) * (-a)) u := by
      have harg : HasDerivAt (fun t : ℝ => -a * t) (-a) u := by
        simpa using (hasDerivAt_id u).const_mul (-a)
      exact harg.exp
    have hmul := hlin.mul hexp
    have hval : (-1 : ℝ) * Real.exp (-a * u) + -(u + 2 / a) * (Real.exp (-a * u) * -a) =
        (a * u + 1) * Real.exp (-a * u) := by
      have h2 : (2 / a) * a = 2 := div_mul_cancel₀ 2 ha.ne'
      linear_combination Real.exp (-a * u) * h2
    rwa [hval] at hmul
  have hftc :
      ∫ u in (0 : ℝ)..2, (a * u + 1) * Real.exp (-a * u) =
        (-(2 + 2 / a) * Real.exp (-a * 2)) - (-(0 + 2 / a) * Real.exp (-a * 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hF_deriv u) (hcont2.intervalIntegrable 0 2)
  have hftc_le : ∫ u in (0 : ℝ)..2, (a * u + 1) * Real.exp (-a * u) ≤ 2 / a := by
    rw [hftc]
    have h0 : -(0 + 2 / a) * Real.exp (-a * 0) = -(2 / a) := by simp
    rw [h0]
    have htail : 0 ≤ (2 + 2 / a) * Real.exp (-a * 2) := by positivity
    linarith
  calc ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u))
      ≤ ∫ u in (0 : ℝ)..2,
          (Real.sqrt 2 / (2 * Real.sqrt a)) * ((a * u + 1) * Real.exp (-a * u)) := hle_int
    _ = (Real.sqrt 2 / (2 * Real.sqrt a)) *
          ∫ u in (0 : ℝ)..2, (a * u + 1) * Real.exp (-a * u) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (Real.sqrt 2 / (2 * Real.sqrt a)) * (2 / a) :=
        mul_le_mul_of_nonneg_left hftc_le (by positivity)
    _ = Real.sqrt 2 / (a * Real.sqrt a) := by
        field_simp [ha.ne', hsqa.ne']

/-- **Elementary Exact Lower Bound (`s3BoltzDefectIntegral_ge`):**
    For ALL `a ≥ 1`, `(2 / (3 * e)) / (a * √a) ≤ I(a)`.
    Proof restricts to `[0, 1 / a] ⊆ [0, 1]`, where `2 - u ≥ 1` and `exp (-a * u) ≥ exp (-1)`,
    and integrates `√u = u ^ (1 / 2)` explicitly via `integral_rpow`. -/
theorem s3BoltzDefectIntegral_ge {a : ℝ} (ha : 1 ≤ a) :
    (2 / (3 * Real.exp 1)) / (a * Real.sqrt a) ≤ s3BoltzDefectIntegral a := by
  unfold s3BoltzDefectIntegral
  have ha0 : 0 < a := by linarith
  have hinv_pos : 0 < (1 : ℝ) / a := by positivity
  have hinv_le1 : (1 : ℝ) / a ≤ 1 := by
    rw [div_le_one ha0]
    exact ha
  have hinv_le2 : (1 : ℝ) / a ≤ 2 := by linarith
  have hcont := continuous_s3BoltzDefectIntegrand a
  have hsplit :
      (∫ u in (0 : ℝ)..(1 / a), Real.exp (-a * u) * Real.sqrt (u * (2 - u))) +
        (∫ u in (1 / a)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u))) =
        ∫ u in (0 : ℝ)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u)) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / a)) (hcont.intervalIntegrable (1 / a) 2)
  have htail_nn :
      0 ≤ ∫ u in (1 / a)..2, Real.exp (-a * u) * Real.sqrt (u * (2 - u)) := by
    apply intervalIntegral.integral_nonneg hinv_le2
    intro u _
    exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hhead_ge :
      ∫ u in (0 : ℝ)..(1 / a), Real.exp (-1) * (u ^ ((1 : ℝ) / 2)) ≤
        ∫ u in (0 : ℝ)..(1 / a), Real.exp (-a * u) * Real.sqrt (u * (2 - u)) := by
    apply intervalIntegral.integral_mono_on hinv_pos.le
    · exact (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).intervalIntegrable
        0 (1 / a)
    · exact hcont.intervalIntegrable 0 (1 / a)
    · intro u hu
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u ≤ 1 / a := hu.2
      have h2u : 1 ≤ 2 - u := by linarith
      have hau : a * u ≤ 1 := by
        calc a * u ≤ a * (1 / a) := mul_le_mul_of_nonneg_left hu1 ha0.le
          _ = 1 := mul_one_div_cancel ha0.ne'
      have hexp : Real.exp (-1) ≤ Real.exp (-a * u) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsqrt : u ^ ((1 : ℝ) / 2) ≤ Real.sqrt (u * (2 - u)) := by
        rw [← Real.sqrt_eq_rpow]
        apply Real.sqrt_le_sqrt
        nlinarith
      exact mul_le_mul hexp hsqrt (Real.rpow_nonneg hu0 _) (Real.exp_pos _).le
  have hrpow :
      ∫ u in (0 : ℝ)..(1 / a), u ^ ((1 : ℝ) / 2) =
        (2 / 3 : ℝ) * ((1 / a) * Real.sqrt (1 / a)) := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
    have h0pow : (0 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 0 :=
      Real.zero_rpow (by norm_num)
    rw [h0pow, sub_zero]
    have hexp_split : (1 / a) ^ ((1 : ℝ) / 2 + 1) = (1 / a) * Real.sqrt (1 / a) := by
      rw [Real.rpow_add hinv_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [hexp_split]
    ring
  have hconst_int :
      ∫ u in (0 : ℝ)..(1 / a), Real.exp (-1) * (u ^ ((1 : ℝ) / 2)) =
        (2 / (3 * Real.exp 1)) / (a * Real.sqrt a) := by
    rw [intervalIntegral.integral_const_mul, hrpow, Real.exp_neg, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    have hexp1 : (Real.exp 1) ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [ha0.ne', hsqa.ne', hexp1]
  linarith

/-- Strict positivity of `s3BoltzDefectIntegral a` for `a ≥ 1`. -/
theorem s3BoltzDefectIntegral_pos {a : ℝ} (ha : 1 ≤ a) :
    0 < s3BoltzDefectIntegral a := by
  have ha0 : 0 < a := by linarith
  have hlow := s3BoltzDefectIntegral_ge ha
  have hpos : 0 < (2 / (3 * Real.exp 1)) / (a * Real.sqrt a) := by positivity
  linarith

/-- **Exact `β`-Independent Ratio Bound (`s3BoltzDefectIntegral_div_le`):**
    For ALL `α > 0` and ALL `γ ≥ 1`, the `a^{-3/2}` factors cancel into `(γ / α)^{3/2}`:
    `I(α) / I(γ) ≤ (3 * e * √2 / 2) * ((γ / α) * √(γ / α))`. -/
theorem s3BoltzDefectIntegral_div_le {α γ : ℝ} (hα : 0 < α) (hγ : 1 ≤ γ) :
    s3BoltzDefectIntegral α / s3BoltzDefectIntegral γ ≤
      (3 * Real.exp 1 * Real.sqrt 2 / 2) * ((γ / α) * Real.sqrt (γ / α)) := by
  have hγ0 : 0 < γ := by linarith
  have hup := s3BoltzDefectIntegral_le hα
  have hlow := s3BoltzDefectIntegral_ge hγ
  have hIγ_pos : 0 < s3BoltzDefectIntegral γ := s3BoltzDefectIntegral_pos hγ
  have hlow_pos : 0 < (2 / (3 * Real.exp 1)) / (γ * Real.sqrt γ) := by positivity
  calc s3BoltzDefectIntegral α / s3BoltzDefectIntegral γ
      ≤ (Real.sqrt 2 / (α * Real.sqrt α)) /
          ((2 / (3 * Real.exp 1)) / (γ * Real.sqrt γ)) := by
        exact div_le_div₀ (by positivity) hup hlow_pos hlow
    _ = (3 * Real.exp 1 * Real.sqrt 2 / 2) * ((γ / α) * Real.sqrt (γ / α)) := by
        rw [Real.sqrt_div hγ0.le]
        have hsqα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        have hsqγ : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
        have hexp1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        field_simp [hα.ne', hγ0.ne', hsqα, hsqγ, hexp1]

/-- **Specialized Exact Cancellation at `(α, γ) = (β / 16, 10 * β)`:**
    For ALL `β ≥ 1 / 10`, `β` cancels identically:
    `I(β / 16) / I(10 * β) ≤ 1920 * √5 * e`. -/
theorem s3BoltzDefectIntegral_ratio_block {β : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) :
    s3BoltzDefectIntegral (β / 16) / s3BoltzDefectIntegral (10 * β) ≤
      1920 * Real.sqrt 5 * Real.exp 1 := by
  have hβ0 : 0 < β := by linarith
  have hdiv := s3BoltzDefectIntegral_div_le (α := β / 16) (γ := 10 * β)
    (by linarith) (by linarith)
  have hratio : (10 * β) / (β / 16) = 160 := by
    field_simp [hβ0.ne']
    ring
  rw [hratio] at hdiv
  have hsqrt160 : Real.sqrt 2 * Real.sqrt 160 = 8 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h320 : (2 : ℝ) * 160 = 8 ^ 2 * 5 := by norm_num
    rw [h320, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  calc s3BoltzDefectIntegral (β / 16) / s3BoltzDefectIntegral (10 * β)
      ≤ (3 * Real.exp 1 * Real.sqrt 2 / 2) * (160 * Real.sqrt 160) := hdiv
    _ = 240 * Real.exp 1 * (Real.sqrt 2 * Real.sqrt 160) := by ring
    _ = 240 * Real.exp 1 * (8 * Real.sqrt 5) := by rw [hsqrt160]
    _ = 1920 * Real.sqrt 5 * Real.exp 1 := by ring

-- ============================================================================
-- Section 2: Canonical Haar Measure Transfer onto `PhysicalSU2WilsonMeasure.SU2`
-- ============================================================================

/-- Canonical map from `SU2PhysicalWilson.SU2` (unit `Quaternion ℝ`) to
    `PhysicalSU2WilsonMeasure.SU2` (explicit 4-tuple `(q0, q1, q2, q3)` on `S³`). -/
def toPhysSU2 (u : SU2PhysicalWilson.SU2) : SU2 where
  q0 := u.val.re
  q1 := u.val.imI
  q2 := u.val.imJ
  q3 := u.val.imK
  norm_sq_eq_one := by
    have h := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    nlinarith

/-- Inverse map from `PhysicalSU2WilsonMeasure.SU2` to `SU2PhysicalWilson.SU2`. -/
def ofPhysSU2 (u : SU2) : SU2PhysicalWilson.SU2 where
  val := ⟨u.q0, u.q1, u.q2, u.q3⟩
  normSq_eq_one := by
    rw [Quaternion.normSq_def']
    have h := u.norm_sq_eq_one
    nlinarith

@[simp] lemma toPhysSU2_halfTr (u : SU2PhysicalWilson.SU2) :
    (toPhysSU2 u).halfTr = SU2PhysicalWilson.halfTr u := rfl

lemma toPhysSU2_ofPhysSU2 (u : SU2) : toPhysSU2 (ofPhysSU2 u) = u := by
  cases u
  rfl

lemma ofPhysSU2_toPhysSU2 (u : SU2PhysicalWilson.SU2) : ofPhysSU2 (toPhysSU2 u) = u := by
  apply SU2PhysicalWilson.SU2.ext
  cases u with
  | mk val _ =>
    cases val
    rfl

/-- `toPhysSU2` is a group homomorphism preserving Hamilton quaternion multiplication. -/
lemma toPhysSU2_mul (u v : SU2PhysicalWilson.SU2) :
    toPhysSU2 (u * v) = toPhysSU2 u * toPhysSU2 v := by
  apply SU2.ext <;> simp [toPhysSU2, SU2PhysicalWilson.SU2.val_mul]

/-- Group isomorphism `SU2PhysicalWilson.SU2 ≃* PhysicalSU2WilsonMeasure.SU2`. -/
def su2PhysMulEquiv : SU2PhysicalWilson.SU2 ≃* SU2 where
  toFun := toPhysSU2
  invFun := ofPhysSU2
  left_inv := ofPhysSU2_toPhysSU2
  right_inv := toPhysSU2_ofPhysSU2
  map_mul' := toPhysSU2_mul

lemma continuous_toPhysSU2 : Continuous toPhysSU2 := by
  rw [continuous_induced_rng]
  have hval : Continuous (fun u : SU2PhysicalWilson.SU2 => u.val) := continuous_induced_dom
  exact (Quaternion.continuous_re.comp hval).prodMk
    ((Quaternion.continuous_imI.comp hval).prodMk
      ((Quaternion.continuous_imJ.comp hval).prodMk
        (Quaternion.continuous_imK.comp hval)))

lemma continuous_ofPhysSU2 : Continuous ofPhysSU2 := by
  rw [continuous_induced_rng]
  have hcoord : Continuous (fun u : SU2 => fun i : Fin 4 =>
      match i.val with
      | 0 => u.q0
      | 1 => u.q1
      | 2 => u.q2
      | _ => u.q3) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact SU2.continuous_q0
    · exact SU2.continuous_q1
    · exact SU2.continuous_q2
    · exact SU2.continuous_q3
  exact SU2CanonicalHaarWeylUnification.continuous_fin4ToQuat.comp hcoord

/-- Canonical homeomorphism `SU2PhysicalWilson.SU2 ≃ₜ PhysicalSU2WilsonMeasure.SU2`. -/
def su2PhysHomeomorph : SU2PhysicalWilson.SU2 ≃ₜ SU2 where
  toEquiv := su2PhysMulEquiv.toEquiv
  continuous_toFun := continuous_toPhysSU2
  continuous_invFun := continuous_ofPhysSU2

lemma measurable_toPhysSU2 : Measurable toPhysSU2 :=
  continuous_toPhysSU2.measurable

local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.secondCountableTopology (⟨rfl⟩ : Topology.IsInducing SU2.toProd)

/-- **Canonical Normalized Bi-Invariant Haar Probability Measure on `PhysicalSU2WilsonMeasure.SU2`:**
    Pushforward of `SU2PhysicalWilson.canonicalHaarSU2` across the topological-group
    isomorphism `su2PhysMulEquiv` / `su2PhysHomeomorph`. -/
noncomputable def physHaarSU2 : Measure SU2 :=
  Measure.map toPhysSU2 SU2PhysicalWilson.canonicalHaarSU2

instance : IsProbabilityMeasure physHaarSU2 :=
  Measure.isProbabilityMeasure_map measurable_toPhysSU2.aemeasurable

/-- Left-invariance of `physHaarSU2` under `SU2` multiplication. -/
theorem physHaarSU2_isMulLeftInvariant : physHaarSU2.IsMulLeftInvariant := by
  constructor
  intro g
  have hmul_meas : Measurable (fun u : SU2 => g * u) :=
    SU2.continuous_mul_su2.comp (continuous_const.prodMk continuous_id) |>.measurable
  have hmul_src : Measurable (fun u : SU2PhysicalWilson.SU2 => ofPhysSU2 g * u) :=
    (continuous_const_mul (ofPhysSU2 g)).measurable
  unfold physHaarSU2
  rw [Measure.map_map hmul_meas measurable_toPhysSU2]
  have hcomp : ((fun u : SU2 => g * u) ∘ toPhysSU2) =
      toPhysSU2 ∘ (fun u : SU2PhysicalWilson.SU2 => ofPhysSU2 g * u) := by
    funext u
    simp only [Function.comp_apply, toPhysSU2_mul, toPhysSU2_ofPhysSU2]
  rw [hcomp, ← Measure.map_map measurable_toPhysSU2 hmul_src,
    MeasureTheory.map_mul_left_eq_self]

/-- Right-invariance of `physHaarSU2` under `SU2` multiplication. -/
theorem physHaarSU2_isMulRightInvariant : physHaarSU2.IsMulRightInvariant := by
  constructor
  intro g
  have hmul_meas : Measurable (fun u : SU2 => u * g) :=
    SU2.continuous_mul_su2.comp (continuous_id.prodMk continuous_const) |>.measurable
  have hmul_src : Measurable (fun u : SU2PhysicalWilson.SU2 => u * ofPhysSU2 g) :=
    (continuous_mul_const (ofPhysSU2 g)).measurable
  unfold physHaarSU2
  rw [Measure.map_map hmul_meas measurable_toPhysSU2]
  have hcomp : ((fun u : SU2 => u * g) ∘ toPhysSU2) =
      toPhysSU2 ∘ (fun u : SU2PhysicalWilson.SU2 => u * ofPhysSU2 g) := by
    funext u
    simp only [Function.comp_apply, toPhysSU2_mul, toPhysSU2_ofPhysSU2]
  rw [hcomp, ← Measure.map_map measurable_toPhysSU2 hmul_src,
    MeasureTheory.map_mul_right_eq_self]

/-- **Exact Single-Link `SU(2)` Boltzmann Defect Integral Identity:**
    For EVERY `a : ℝ`,
    `∫ u, exp (-a * (1 - u.halfTr)) ∂physHaarSU2 = (2 / π) * s3BoltzDefectIntegral a`. -/
theorem physHaarSU2_integral_exp_defect (a : ℝ) :
    ∫ u : SU2, Real.exp (-a * (1 - u.halfTr)) ∂physHaarSU2 =
      (2 / Real.pi) * s3BoltzDefectIntegral a := by
  unfold physHaarSU2 s3BoltzDefectIntegral
  have hcont_f : Continuous (fun u : SU2 => Real.exp (-a * (1 - u.halfTr))) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub SU2.continuous_halfTr))
  rw [integral_map measurable_toPhysSU2.aemeasurable hcont_f.aestronglyMeasurable]
  simp only [toPhysSU2_halfTr]
  have hg : Continuous (fun x : ℝ => Real.exp (-a * (1 - x))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [SU2CanonicalHaarWeylUnification.hasWeylSemicircleLaw_canonicalHaarSU2 _ hg]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => Real.exp (-a * t) * Real.sqrt (t * (2 - t))) (1 : ℝ) (a := (-1 : ℝ)) (b := 1)
  have hlim1 : (1 : ℝ) - 1 = 0 := by norm_num
  have hlim2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  rw [hlim1, hlim2] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  have hpoly : 1 - x ^ 2 = (1 - x) * (2 - (1 - x)) := by ring
  rw [hpoly]

-- ============================================================================
-- Section 3: Exact Global Nonlinear Upper Bound on the 4D `2⁴` Block (`C_up = 10`)
-- ============================================================================

/-- **Exact 4-Link Nonlinear `SU(2)` Plaquette Upper Bound:**
    For ALL `U₁ U₂ U₃ U₄ : SU2` on the full compact group (zero small-field assumption!),
    `1 - halfTr (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) ≤ 4 * ((1 - halfTr U₁) + (1 - halfTr U₂) + (1 - halfTr U₃) + (1 - halfTr U₄))`. -/
theorem one_sub_halfTr_mul4_le_four (U₁ U₂ U₃ U₄ : SU2) :
    1 - SU2.halfTr (U₁ * U₂ * U₃⁻¹ * U₄⁻¹) ≤
      4 * ((1 - SU2.halfTr U₁) + (1 - SU2.halfTr U₂) +
           (1 - SU2.halfTr U₃) + (1 - SU2.halfTr U₄)) := by
  have hassoc : U₁ * U₂ * U₃⁻¹ * U₄⁻¹ = (U₁ * U₂) * (U₃⁻¹ * U₄⁻¹) := by
    simp [mul_assoc]
  rw [hassoc]
  have h12 := one_sub_halfTr_mul_le_two U₁ U₂
  have h34 := one_sub_halfTr_mul_le_two U₃⁻¹ U₄⁻¹
  rw [SU2.halfTr_inv U₃, SU2.halfTr_inv U₄] at h34
  have hall := one_sub_halfTr_mul_le_two (U₁ * U₂) (U₃⁻¹ * U₄⁻¹)
  linarith

/-- Embed any 17-tuple of free-link variables `V : Fin 17 → SU2` into a full
    axial-gauge `GaugeConfig block2x2x2x2Lattice` (tree links fixed to `1 : SU2`). -/
def axialConfigOfFin17 (V : Fin 17 → SU2) : GaugeConfig block2x2x2x2Lattice :=
  fun e => match fin17OfLink e with
    | some i => V i
    | none => 1

lemma axialConfigOfFin17_isAxialGauge (V : Fin 17 → SU2) :
    IsAxialGaugeSU2 (axialConfigOfFin17 V) := by
  intro e he
  unfold axialConfigOfFin17
  have hnone : fin17OfLink e = none := by
    rcases e with ⟨d, a, b, c⟩
    fin_cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | rfl | (exfalso; revert he; decide)
  rw [hnone]

lemma axialConfigOfFin17_free (V : Fin 17 → SU2) (i : Fin 17) :
    axialConfigOfFin17 V (freeLinkOfFin17 i) = V i := by
  unfold axialConfigOfFin17
  have hsome : fin17OfLink (freeLinkOfFin17 i) = some i := by
    fin_cases i <;> rfl
  rw [hsome]

lemma continuous_axialConfigOfFin17_eval (e : Link4) :
    Continuous (fun V : Fin 17 → SU2 => axialConfigOfFin17 V e) := by
  unfold axialConfigOfFin17
  cases fin17OfLink e with
  | none => exact continuous_const
  | some i => exact continuous_apply i

lemma continuous_blockWilsonDefect_axial :
    Continuous (fun V : Fin 17 → SU2 => blockWilsonDefect (axialConfigOfFin17 V)) := by
  unfold blockWilsonDefect
  refine continuous_finsetSum Finset.univ fun p _ => ?_
  refine continuous_const.sub ?_
  refine SU2.continuous_halfTr.comp ?_
  unfold plaqHolonomy
  have h1 := continuous_axialConfigOfFin17_eval (block2x2x2x2Lattice.e1 p)
  have h2 := continuous_axialConfigOfFin17_eval (block2x2x2x2Lattice.e2 p)
  have h3 := SU2.continuous_inv_su2.comp (continuous_axialConfigOfFin17_eval (block2x2x2x2Lattice.e3 p))
  have h4 := SU2.continuous_inv_su2.comp (continuous_axialConfigOfFin17_eval (block2x2x2x2Lattice.e4 p))
  have h12 := SU2.continuous_mul_su2.comp (h1.prodMk h2)
  have h123 := SU2.continuous_mul_su2.comp (h12.prodMk h3)
  exact SU2.continuous_mul_su2.comp (h123.prodMk h4)

private lemma one_sub_halfTr_plaq_2_13 (U₁ U₃ : SU2) :
    1 - SU2.halfTr (U₁ * (1 : SU2) * U₃⁻¹ * (1 : SU2)⁻¹) ≤
      2 * ((1 - SU2.halfTr U₁) + (1 - SU2.halfTr U₃)) := by
  simpa [SU2.halfTr_inv] using one_sub_halfTr_mul_le_two U₁ U₃⁻¹

private lemma one_sub_halfTr_plaq_1_3 (U₃ : SU2) :
    1 - SU2.halfTr ((1 : SU2) * (1 : SU2) * U₃⁻¹ * (1 : SU2)⁻¹) = 1 - SU2.halfTr U₃ := by
  simp [SU2.halfTr_inv]

/-- Per-plaquette nonlinear upper bound in axial gauge: each of the 24 plaquettes
    is bounded by its free-link count `k_p` times the sum of its free-link defects. -/
private def plaqDefect (V : Fin 17 → SU2) (p : Plaq4) : ℝ :=
  1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice (axialConfigOfFin17 V) p)

private def linkDefect (V : Fin 17 → SU2) (i : Fin 17) : ℝ :=
  1 - SU2.halfTr (V i)

/-- **HEADLINE GEOMETRIC BOUND (`blockWilsonDefect_le_ten_sum_free`):**
    On the ENTIRE compact nonlinear manifold `SU(2)^{17}` (zero small-field assumption!),
    the 24-plaquette Wilson action of the 4D `2⁴` block in axial gauge satisfies
    `blockWilsonDefect (axialConfigOfFin17 V) ≤ 10 * ∑ i : Fin 17, (1 - (V i).halfTr)`.
    The constant `10` is the exact maximum free-link multiplicity sum `∑_{p ∋ e} k_p`
    across the 24 plaquettes (11 with `k_p = 1`, 6 with `k_p = 2`, 7 with `k_p = 4`). -/
theorem blockWilsonDefect_le_ten_sum_free (V : Fin 17 → SU2) :
    blockWilsonDefect (axialConfigOfFin17 V) ≤
      10 * ∑ i : Fin 17, (1 - SU2.halfTr (V i)) := by
  let d : Fin 17 → ℝ := linkDefect V
  have hnn : ∀ i : Fin 17, 0 ≤ d i := fun i => one_sub_halfTr_nonneg (V i)
  -- Per-orientation sums (each orientation has 4 plaquettes `(o, a, b)`)
  have ho0 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (0, a, b)) ≤
        d 3 +
        4 * (d 0 + d 10 + d 4 + d 7) +
        4 * (d 1 + d 11 + d 5 + d 8) +
        4 * (d 2 + d 12 + d 6 + d 9) := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (0, 0, 0) = d 3 := one_sub_halfTr_plaq_1_3 (V 3)
    have h01 : plaqDefect V (0, 0, 1) ≤ 4 * (d 0 + d 10 + d 4 + d 7) :=
      one_sub_halfTr_mul4_le_four (V 0) (V 10) (V 4) (V 7)
    have h10 : plaqDefect V (0, 1, 0) ≤ 4 * (d 1 + d 11 + d 5 + d 8) :=
      one_sub_halfTr_mul4_le_four (V 1) (V 11) (V 5) (V 8)
    have h11 : plaqDefect V (0, 1, 1) ≤ 4 * (d 2 + d 12 + d 6 + d 9) :=
      one_sub_halfTr_mul4_le_four (V 2) (V 12) (V 6) (V 9)
    linarith
  have ho1 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (1, a, b)) ≤
        d 1 +
        4 * (d 0 + d 15 + d 2 + d 13) +
        2 * (d 3 + d 5) +
        4 * (d 4 + d 16 + d 6 + d 14) := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (1, 0, 0) = d 1 := one_sub_halfTr_plaq_1_3 (V 1)
    have h01 : plaqDefect V (1, 0, 1) ≤ 4 * (d 0 + d 15 + d 2 + d 13) :=
      one_sub_halfTr_mul4_le_four (V 0) (V 15) (V 2) (V 13)
    have h10 : plaqDefect V (1, 1, 0) ≤ 2 * (d 3 + d 5) :=
      one_sub_halfTr_plaq_2_13 (V 3) (V 5)
    have h11 : plaqDefect V (1, 1, 1) ≤ 4 * (d 4 + d 16 + d 6 + d 14) :=
      one_sub_halfTr_mul4_le_four (V 4) (V 16) (V 6) (V 14)
    linarith
  have ho2 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (2, a, b)) ≤
        d 0 + 2 * (d 1 + d 2) + 2 * (d 3 + d 4) + 2 * (d 5 + d 6) := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (2, 0, 0) = d 0 := one_sub_halfTr_plaq_1_3 (V 0)
    have h01 : plaqDefect V (2, 0, 1) ≤ 2 * (d 1 + d 2) :=
      one_sub_halfTr_plaq_2_13 (V 1) (V 2)
    have h10 : plaqDefect V (2, 1, 0) ≤ 2 * (d 3 + d 4) :=
      one_sub_halfTr_plaq_2_13 (V 3) (V 4)
    have h11 : plaqDefect V (2, 1, 1) ≤ 2 * (d 5 + d 6) :=
      one_sub_halfTr_plaq_2_13 (V 5) (V 6)
    linarith
  have ho3 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (3, a, b)) ≤
        d 8 +
        4 * (d 7 + d 14 + d 9 + d 13) +
        d 11 +
        4 * (d 10 + d 16 + d 12 + d 15) := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (3, 0, 0) = d 8 := one_sub_halfTr_plaq_1_3 (V 8)
    have h01 : plaqDefect V (3, 0, 1) ≤ 4 * (d 7 + d 14 + d 9 + d 13) :=
      one_sub_halfTr_mul4_le_four (V 7) (V 14) (V 9) (V 13)
    have h10 : plaqDefect V (3, 1, 0) = d 11 := one_sub_halfTr_plaq_1_3 (V 11)
    have h11 : plaqDefect V (3, 1, 1) ≤ 4 * (d 10 + d 16 + d 12 + d 15) :=
      one_sub_halfTr_mul4_le_four (V 10) (V 16) (V 12) (V 15)
    linarith
  have ho4 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (4, a, b)) ≤
        d 7 + 2 * (d 8 + d 9) + d 10 + 2 * (d 11 + d 12) := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (4, 0, 0) = d 7 := one_sub_halfTr_plaq_1_3 (V 7)
    have h01 : plaqDefect V (4, 0, 1) ≤ 2 * (d 8 + d 9) :=
      one_sub_halfTr_plaq_2_13 (V 8) (V 9)
    have h10 : plaqDefect V (4, 1, 0) = d 10 := one_sub_halfTr_plaq_1_3 (V 10)
    have h11 : plaqDefect V (4, 1, 1) ≤ 2 * (d 11 + d 12) :=
      one_sub_halfTr_plaq_2_13 (V 11) (V 12)
    linarith
  have ho5 :
      (∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (5, a, b)) =
        d 13 + d 14 + d 15 + d 16 := by
    simp only [Fin.sum_univ_two]
    have h00 : plaqDefect V (5, 0, 0) = d 13 := one_sub_halfTr_plaq_1_3 (V 13)
    have h01 : plaqDefect V (5, 0, 1) = d 14 := one_sub_halfTr_plaq_1_3 (V 14)
    have h10 : plaqDefect V (5, 1, 0) = d 15 := one_sub_halfTr_plaq_1_3 (V 15)
    have h11 : plaqDefect V (5, 1, 1) = d 16 := one_sub_halfTr_plaq_1_3 (V 16)
    linarith
  have hsum_plaq :
      blockWilsonDefect (axialConfigOfFin17 V) =
        ∑ o : Fin 6, ∑ a : Fin 2, ∑ b : Fin 2, plaqDefect V (o, a, b) := by
    unfold blockWilsonDefect plaqDefect
    rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun o => Fintype.sum_prod_type _)]
  have hsum_d :
      (∑ i : Fin 17, (1 - SU2.halfTr (V i))) =
        d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 8 +
        d 9 + d 10 + d 11 + d 12 + d 13 + d 14 + d 15 + d 16 := by
    change ∑ i : Fin 17, d i = _
    simp [Fin.sum_univ_succ, add_assoc]
  rw [hsum_plaq, Fin.sum_univ_six, hsum_d]
  linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7, hnn 8,
            hnn 9, hnn 10, hnn 11, hnn 12, hnn 13, hnn 14, hnn 15, hnn 16]

/-- Global nonlinear `ℓ²` lower bound specialized to `axialConfigOfFin17 V`
    (direct corollary of `SU2NonlinearBlockCoercivity.nonlinear_block_coercive_l2`). -/
theorem sum_free_le_eight_blockWilsonDefect (V : Fin 17 → SU2) :
    ∑ i : Fin 17, (1 - SU2.halfTr (V i)) ≤
      8 * blockWilsonDefect (axialConfigOfFin17 V) := by
  have h := nonlinear_block_coercive_l2 (axialConfigOfFin17 V) (axialConfigOfFin17_isAxialGauge V)
  simpa [axialConfigOfFin17_free] using h

/-- Global nonlinear `ℓ∞` lower bound specialized to `axialConfigOfFin17 V`
    (direct corollary of `SU2NonlinearBlockCoercivity.nonlinear_block_coercive_linf`). -/
theorem one_sub_halfTr_le_three_blockWilsonDefect (V : Fin 17 → SU2) (i : Fin 17) :
    1 - SU2.halfTr (V i) ≤ 3 * blockWilsonDefect (axialConfigOfFin17 V) := by
  have h := nonlinear_block_coercive_linf (axialConfigOfFin17 V) (axialConfigOfFin17_isAxialGauge V) i
  simpa [axialConfigOfFin17_free] using h

-- ============================================================================
-- Section 4: Exact 17-Link Haar Measure, `β^{-51/2}` Partition Function Law &
--            `β`-Independent Nonlinear Block Peierls Probability Bound
-- ============================================================================

/-- Canonical 17-link product Haar probability measure on the axial-gauge configuration
    space `SU(2)^{17}` of the 4D `2⁴` block. -/
noncomputable def blockHaar17 : Measure (Fin 17 → SU2) :=
  Measure.pi (fun _ : Fin 17 => physHaarSU2)

instance : IsProbabilityMeasure blockHaar17 := by
  unfold blockHaar17
  infer_instance

/-- Unnormalized Wilson Boltzmann weight on the 4D `2⁴` block in axial gauge. -/
noncomputable def blockBoltzWeight (β : ℝ) (V : Fin 17 → SU2) : ℝ :=
  Real.exp (-β * blockWilsonDefect (axialConfigOfFin17 V))

/-- Exact 17-link Haar partition function of the 4D `2⁴` `SU(2)` Wilson block. -/
noncomputable def blockPartitionZ (β : ℝ) : ℝ :=
  ∫ V : Fin 17 → SU2, blockBoltzWeight β V ∂blockHaar17

/-- The large-field event on `SU(2)^{17}`: at least one free link exceeds defect `η`. -/
def blockLargeFieldEvent (η : ℝ) : Set (Fin 17 → SU2) :=
  { V : Fin 17 → SU2 | ∃ i : Fin 17, η ≤ 1 - SU2.halfTr (V i) }

/-- Exact normalized finite-volume `2⁴` `SU(2)` Wilson block probability of an event `A`. -/
noncomputable def blockWilsonProb (β : ℝ) (A : Set (Fin 17 → SU2)) : ℝ :=
  (∫ V in A, blockBoltzWeight β V ∂blockHaar17) / blockPartitionZ β

/-- The explicit `β`-independent nonlinear Peierls prefactor for the 4D `2⁴` `SU(2)` block:
    `C_block = (1920 * √5 * e) ^ 17`. -/
noncomputable def blockPeierlsConst : ℝ :=
  (1920 * Real.sqrt 5 * Real.exp 1) ^ 17

lemma blockPeierlsConst_pos : 0 < blockPeierlsConst := by
  unfold blockPeierlsConst
  positivity

lemma continuous_blockBoltzWeight (β : ℝ) : Continuous (blockBoltzWeight β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_blockWilsonDefect_axial)

lemma blockBoltzWeight_nonneg (β : ℝ) (V : Fin 17 → SU2) : 0 ≤ blockBoltzWeight β V :=
  (Real.exp_pos _).le

lemma blockBoltzWeight_le_one {β : ℝ} (hβ : 0 ≤ β) (V : Fin 17 → SU2) :
    blockBoltzWeight β V ≤ 1 := by
  unfold blockBoltzWeight
  have hdef := blockWilsonDefect_nonneg (axialConfigOfFin17 V)
  exact Real.exp_le_one_iff.mpr (by nlinarith)

lemma integrable_blockBoltzWeight {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (blockBoltzWeight β) blockHaar17 := by
  refine Integrable.of_bound (continuous_blockBoltzWeight β).aestronglyMeasurable 1 ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (blockBoltzWeight_nonneg β V)]
  exact blockBoltzWeight_le_one hβ V

lemma measurableSet_blockLargeFieldEvent (η : ℝ) :
    MeasurableSet (blockLargeFieldEvent η) := by
  have heq : blockLargeFieldEvent η =
      ⋃ i : Fin 17, { V : Fin 17 → SU2 | η ≤ 1 - SU2.halfTr (V i) } := by
    ext V
    simp [blockLargeFieldEvent]
  rw [heq]
  refine MeasurableSet.iUnion fun i => ?_
  have hcont : Continuous (fun V : Fin 17 → SU2 => 1 - SU2.halfTr (V i)) :=
    continuous_const.sub (SU2.continuous_halfTr.comp (continuous_apply i))
  exact isClosed_le continuous_const hcont |>.measurableSet

/-- Exact product-Haar Fubini factorization of `exp (-a * ∑_{i=1}^{17} (1 - halfTr(V i)))`. -/
theorem blockHaar17_integral_exp_sum_defect (a : ℝ) :
    ∫ V : Fin 17 → SU2, Real.exp (-a * ∑ i : Fin 17, (1 - SU2.halfTr (V i))) ∂blockHaar17 =
      ((2 / Real.pi) * s3BoltzDefectIntegral a) ^ 17 := by
  have hprod :
      (fun V : Fin 17 → SU2 => Real.exp (-a * ∑ i : Fin 17, (1 - SU2.halfTr (V i)))) =
        fun V : Fin 17 → SU2 => ∏ i : Fin 17, Real.exp (-a * (1 - SU2.halfTr (V i))) := by
    funext V
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  unfold blockHaar17
  have hfub := MeasureTheory.integral_fintype_prod_eq_prod
    (μ := fun _ : Fin 17 => physHaarSU2)
    (f := fun (_ : Fin 17) (u : SU2) => Real.exp (-a * (1 - u.halfTr)))
  rw [hfub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    physHaarSU2_integral_exp_defect]

lemma integrable_exp_sum_defect {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun V : Fin 17 → SU2 =>
      Real.exp (-a * ∑ i : Fin 17, (1 - SU2.halfTr (V i)))) blockHaar17 := by
  have hcont : Continuous (fun V : Fin 17 → SU2 =>
      Real.exp (-a * ∑ i : Fin 17, (1 - SU2.halfTr (V i)))) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ =>
          continuous_const.sub (SU2.continuous_halfTr.comp (continuous_apply i))))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards with V
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_one_iff.mpr
  have hsum_nn : 0 ≤ ∑ i : Fin 17, (1 - SU2.halfTr (V i)) :=
    Finset.sum_nonneg fun i _ => one_sub_halfTr_nonneg (V i)
  nlinarith

/-- **Two-Sided Exact `β^{-51/2}` Scaling Law for the 4D `2⁴` `SU(2)` Block Partition Function:**
    - Upper bound (all `β > 0`):
      `blockPartitionZ β ≤ ((2 * √2 / π) / ((β / 8) * √(β / 8))) ^ 17`.
    - Lower bound (all `β ≥ 1 / 10`):
      `((4 / (3 * π * e)) / ((10 * β) * √(10 * β))) ^ 17 ≤ blockPartitionZ β`
      (and in particular `0 < blockPartitionZ β`). -/
theorem blockPartitionZ_two_sided_scaling {β : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) :
    0 < blockPartitionZ β ∧
      ((4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) ^ 17 ≤
        blockPartitionZ β ∧
      blockPartitionZ β ≤
        ((2 * Real.sqrt 2 / Real.pi) / ((β / 8) * Real.sqrt (β / 8))) ^ 17 := by
  have hβ0 : 0 < β := by linarith
  -- Lower bound via `blockWilsonDefect ≤ 10 * ∑ (1 - halfTr)`
  have hlow_int :
      ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 ≤ blockPartitionZ β := by
    rw [← blockHaar17_integral_exp_sum_defect (10 * β)]
    unfold blockPartitionZ
    apply integral_mono (integrable_exp_sum_defect (by linarith)) (integrable_blockBoltzWeight hβ0.le)
    intro V
    unfold blockBoltzWeight
    apply Real.exp_le_exp.mpr
    have hup := blockWilsonDefect_le_ten_sum_free V
    nlinarith
  have hlow_elem :
      ((4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) ^ 17 ≤
        ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 := by
    apply pow_le_pow_left₀ (by positivity)
    have hge := s3BoltzDefectIntegral_ge (a := 10 * β) (by linarith)
    calc (4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))
        = (2 / Real.pi) * ((2 / (3 * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) := by
          ring
      _ ≤ (2 / Real.pi) * s3BoltzDefectIntegral (10 * β) :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  have hlow : ((4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) ^ 17 ≤
      blockPartitionZ β := le_trans hlow_elem hlow_int
  have hpos : 0 < blockPartitionZ β := by
    have hpos_low : 0 < ((4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) ^ 17 :=
      by positivity
    linarith
  -- Upper bound via `∑ (1 - halfTr) ≤ 8 * blockWilsonDefect`
  have hup_int :
      blockPartitionZ β ≤ ((2 / Real.pi) * s3BoltzDefectIntegral (β / 8)) ^ 17 := by
    rw [← blockHaar17_integral_exp_sum_defect (β / 8)]
    unfold blockPartitionZ
    apply integral_mono (integrable_blockBoltzWeight hβ0.le) (integrable_exp_sum_defect (by linarith))
    intro V
    unfold blockBoltzWeight
    apply Real.exp_le_exp.mpr
    have hcoerc := sum_free_le_eight_blockWilsonDefect V
    nlinarith
  have hup_elem :
      ((2 / Real.pi) * s3BoltzDefectIntegral (β / 8)) ^ 17 ≤
        ((2 * Real.sqrt 2 / Real.pi) / ((β / 8) * Real.sqrt (β / 8))) ^ 17 := by
    apply pow_le_pow_left₀
    · apply mul_nonneg (by positivity)
      unfold s3BoltzDefectIntegral
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro u _
      exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    · have hle := s3BoltzDefectIntegral_le (a := β / 8) (by linarith)
      calc (2 / Real.pi) * s3BoltzDefectIntegral (β / 8)
          ≤ (2 / Real.pi) * (Real.sqrt 2 / ((β / 8) * Real.sqrt (β / 8))) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (2 * Real.sqrt 2 / Real.pi) / ((β / 8) * Real.sqrt (β / 8)) := by ring
  exact ⟨hpos, hlow, le_trans hup_int hup_elem⟩

/-- **HEADLINE BREAKTHROUGH THEOREM (`su2_exact_haar_block_peierls_beta_independent`):**
    **Unconditional, `β`-Independent, Full-Manifold Nonlinear 4D `2⁴` `SU(2)` Block Haar
    Peierls Probability Bound.**
    For EVERY `β ≥ 1 / 10` and EVERY `η > 0`, the exact normalized Haar probability of the
    large-field event `{ V ∈ SU(2)^{17} | ∃ i, 1 - halfTr(V i) ≥ η }` satisfies
      `blockWilsonProb β (blockLargeFieldEvent η) ≤ blockPeierlsConst * exp (-β * η / 6)`,
    with ZERO `β^{+51/2}` divergence, ZERO small-field truncation, ZERO linearization, and
    ZERO reflection-positivity assumption. -/
theorem su2_exact_haar_block_peierls_beta_independent
    {β η : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) (hη : 0 < η) :
    blockWilsonProb β (blockLargeFieldEvent η) ≤
      blockPeierlsConst * Real.exp (-β * η / 6) := by
  have hβ0 : 0 < β := by linarith
  -- Step 1: Bound the numerator by `exp (-β * η / 6) * ((2 / π) * I(β / 16)) ^ 17`
  have hnum :
      ∫ V in blockLargeFieldEvent η, blockBoltzWeight β V ∂blockHaar17 ≤
        Real.exp (-β * η / 6) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17 := by
    rw [← blockHaar17_integral_exp_sum_defect (β / 16), ← integral_const_mul]
    have hint_rhs :
        Integrable (fun V : Fin 17 → SU2 =>
          Real.exp (-β * η / 6) *
            Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i)))) blockHaar17 :=
      (integrable_exp_sum_defect (by linarith)).const_mul _
    calc ∫ V in blockLargeFieldEvent η, blockBoltzWeight β V ∂blockHaar17
        ≤ ∫ V in blockLargeFieldEvent η,
            Real.exp (-β * η / 6) *
              Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i))) ∂blockHaar17 := by
          apply setIntegral_mono_on (integrable_blockBoltzWeight hβ0.le).integrableOn
            hint_rhs.integrableOn (measurableSet_blockLargeFieldEvent η)
          intro V hV
          rcases hV with ⟨i₀, hi₀⟩
          have hlinf := one_sub_halfTr_le_three_blockWilsonDefect V i₀
          have hl2 := sum_free_le_eight_blockWilsonDefect V
          unfold blockBoltzWeight
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ ∫ V,
            Real.exp (-β * η / 6) *
              Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i))) ∂blockHaar17 := by
          apply setIntegral_le_integral hint_rhs
          filter_upwards with V
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  -- Step 2: Lower-bound the denominator by `((2 / π) * I(10 * β)) ^ 17`
  have hden :
      ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 ≤ blockPartitionZ β := by
    rw [← blockHaar17_integral_exp_sum_defect (10 * β)]
    unfold blockPartitionZ
    apply integral_mono (integrable_exp_sum_defect (by linarith)) (integrable_blockBoltzWeight hβ0.le)
    intro V
    unfold blockBoltzWeight
    apply Real.exp_le_exp.mpr
    have hup := blockWilsonDefect_le_ten_sum_free V
    nlinarith
  have hI10_pos : 0 < s3BoltzDefectIntegral (10 * β) :=
    s3BoltzDefectIntegral_pos (by linarith)
  have hden_pos : 0 < ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 := by positivity
  -- Step 3: Divide and cancel `(2 / π) ^ 17` and `β ^ (-51/2)` identically
  have hI16_nn : 0 ≤ s3BoltzDefectIntegral (β / 16) := by
    unfold s3BoltzDefectIntegral
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u _
    exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hratio_le :
      (((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) /
        ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β))) ^ 17 ≤ blockPeierlsConst := by
    have h2pi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ h2pi]
    unfold blockPeierlsConst
    apply pow_le_pow_left₀ (div_nonneg hI16_nn hI10_pos.le)
    exact s3BoltzDefectIntegral_ratio_block hβ
  have hnum_nn :
      0 ≤ Real.exp (-β * η / 6) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17 :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg (by positivity) hI16_nn) 17)
  unfold blockWilsonProb
  calc (∫ V in blockLargeFieldEvent η, blockBoltzWeight β V ∂blockHaar17) / blockPartitionZ β
      ≤ (Real.exp (-β * η / 6) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17) /
          ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 := by
        exact div_le_div₀ hnum_nn hnum hden_pos hden
    _ = (((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) /
          ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β))) ^ 17 * Real.exp (-β * η / 6) := by
        rw [div_pow]
        ring
    _ ≤ blockPeierlsConst * Real.exp (-β * η / 6) :=
        mul_le_mul_of_nonneg_right hratio_le (Real.exp_pos _).le

/-- Nonnegativity of `blockWilsonProb β A` for `β ≥ 1 / 10`. -/
lemma blockWilsonProb_nonneg {β : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) (A : Set (Fin 17 → SU2)) :
    0 ≤ blockWilsonProb β A := by
  unfold blockWilsonProb
  apply div_nonneg
  · exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun V => blockBoltzWeight_nonneg β V)
  · exact (blockPartitionZ_two_sided_scaling hβ).1.le

-- ============================================================================
-- Section 5: Genuine Downstream Integration into Balaban Multiscale RG
-- ============================================================================

/-- Running 4D `SU(2)` inverse coupling `β_k = 4 / g_k²` at RG scale `k`. -/
noncomputable def su2RunningBeta (g₀Sq : ℝ) (k : ℕ) : ℝ :=
  4 / gSq (ymBeta0 2) g₀Sq k

lemma su2RunningBeta_ge_tenth {g₀Sq : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (k : ℕ) :
    (1 : ℝ) / 10 ≤ su2RunningBeta g₀Sq k := by
  unfold su2RunningBeta
  have hgk_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg0 k
  have hgk_le : gSq (ymBeta0 2) g₀Sq k ≤ g₀Sq := by
    simpa [gSq_zero] using gSq_antitone ymBeta0_two_pos hg0 (Nat.zero_le k)
  rw [div_le_div_iff₀ (by norm_num) hgk_pos]
  linarith

/-- **Scale-by-Scale Exact Domination of the Actual `2⁴` Block Haar Large-Field Probability
    by the Balaban Large-Field Term `exp (-c / g_k²)`:**
    For ALL `0 < g₀Sq ≤ 40`, ALL `η > 0`, and EVERY RG scale `k : ℕ`,
    `blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η) ≤
      blockPeierlsConst * Real.exp (-(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k)`. -/
theorem su2_block_large_field_prob_le_balaban_largeFieldErr
    {g₀Sq η : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (hη : 0 < η) (k : ℕ) :
    blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η) ≤
      blockPeierlsConst * Real.exp (-(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k) := by
  have hβk := su2RunningBeta_ge_tenth hg0 hg40 k
  have hpeierls := su2_exact_haar_block_peierls_beta_independent hβk hη
  have hexp_eq :
      -(su2RunningBeta g₀Sq k) * η / 6 = -(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k := by
    unfold su2RunningBeta
    ring
  rw [hexp_eq] at hpeierls
  exact hpeierls

/-- **All-Scales Summability of the Actual `2⁴` Block Haar Large-Field Probability:**
    Under 4D `SU(2)` asymptotic freedom (`b₀ = ymBeta0 2 = 11 / (24 π²)`), for ALL
    `0 < g₀Sq ≤ 40` and ALL `η > 0`, the actual non-perturbative `2⁴` block Haar
    large-field probabilities are `Summable` over all RG scales `k : ℕ`, with explicit
    closed-form geometric series upper bound. -/
theorem su2_block_large_field_prob_summable_all_scales
    {g₀Sq η : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (hη : 0 < η) :
    Summable (fun k : ℕ =>
      blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η)) ∧
    ∑' k : ℕ, blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η) ≤
      blockPeierlsConst *
        (Real.exp (-(2 * η / 3) / g₀Sq) /
          (1 - Real.exp (-2 * (2 * η / 3) * ymBeta0 2 * Real.log 2))) := by
  have hc : 0 < (2 * η / 3 : ℝ) := by positivity
  have hsum_lf : Summable (fun k : ℕ =>
      blockPeierlsConst * Real.exp (-(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k)) :=
    (summable_largeFieldErr hc ymBeta0_two_pos hg0).mul_left blockPeierlsConst
  have hsum_prob : Summable (fun k : ℕ =>
      blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η)) :=
    Summable.of_nonneg_of_le
      (fun k => blockWilsonProb_nonneg (su2RunningBeta_ge_tenth hg0 hg40 k) _)
      (fun k => su2_block_large_field_prob_le_balaban_largeFieldErr hg0 hg40 hη k)
      hsum_lf
  refine ⟨hsum_prob, ?_⟩
  calc ∑' k : ℕ, blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η)
      ≤ ∑' k : ℕ, blockPeierlsConst * Real.exp (-(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k) :=
        Summable.tsum_le_tsum
          (fun k => su2_block_large_field_prob_le_balaban_largeFieldErr hg0 hg40 hη k)
          hsum_prob hsum_lf
    _ = blockPeierlsConst * ∑' k : ℕ, Real.exp (-(2 * η / 3) / gSq (ymBeta0 2) g₀Sq k) :=
        tsum_mul_left
    _ = blockPeierlsConst *
          (Real.exp (-(2 * η / 3) / g₀Sq) /
            (1 - Real.exp (-2 * (2 * η / 3) * ymBeta0 2 * Real.log 2))) := by
        rw [tsum_largeFieldErr hc ymBeta0_two_pos hg0]

/-- **UV Continuum-Limit Exponential Extinction (`su2_block_large_field_prob_tendsto_zero`):**
    For every fixed threshold `η > 0` (in particular every non-vacuous threshold `0 < η < 2`),
    the exact axial-gauge `2⁴` block Haar large-field probability vanishes as `β → ∞`, and
    equivalently along the 4D `SU(2)` running coupling `β_k = 4 / g_k²` as `k → ∞`. -/
theorem su2_block_large_field_prob_tendsto_zero
    {g₀Sq η : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (hη : 0 < η) :
    Tendsto (fun k : ℕ =>
      blockWilsonProb (su2RunningBeta g₀Sq k) (blockLargeFieldEvent η)) atTop (𝓝 0) :=
  (su2_block_large_field_prob_summable_all_scales hg0 hg40 hη).1.tendsto_atTop_zero

-- ============================================================================
-- Section 6: Axiom Footprint Verification
-- ============================================================================

#print axioms s3BoltzDefectIntegral_le
#print axioms s3BoltzDefectIntegral_ge
#print axioms s3BoltzDefectIntegral_ratio_block
#print axioms physHaarSU2_isMulLeftInvariant
#print axioms physHaarSU2_isMulRightInvariant
#print axioms physHaarSU2_integral_exp_defect
#print axioms blockWilsonDefect_le_ten_sum_free
#print axioms blockPartitionZ_two_sided_scaling
#print axioms su2_exact_haar_block_peierls_beta_independent
#print axioms su2_block_large_field_prob_summable_all_scales
#print axioms su2_block_large_field_prob_tendsto_zero

end MathIR.YM.SU2ExactHaarBlockPeierlsCancellation
