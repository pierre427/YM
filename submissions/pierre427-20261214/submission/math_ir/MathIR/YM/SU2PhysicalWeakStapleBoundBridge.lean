/-
  MathIR/YM/SU2PhysicalWeakStapleBoundBridge.lean
  -----------------------------------------------
  Exact Stochastic Monotonicity (MLR / FKG) of the Continuous Tilted `S³` Measure,
  Uniform Semi-Infinite Ray Defect Bound (`z ≥ 6`), Physical 4D `SU(2)` Interacting
  Wilson Gibbs Conditional Defect Bound (`< 26 / 1000`), and Arbitrary-Switching
  Good/Bad Lyapunov Contraction (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorryAx`, zero warnings, standard axioms only).

  Addresses `P0.4-gbd-arbitrary-switching` on the physical 4D `SU(2)` Wilson Gibbs
  measure (Categories C & D, Priorities A & B of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact Stochastic Monotonicity (MLR / FKG) of the Continuous Tilted `S³` Measure:**
     - `s3_defect_prob_antitone_in_z`: for ALL `z₁ ≤ z₂` and ALL `τ ∈ [-1, 1]`,
       `s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0`.
       Proved purely by splitting `∫_{-1}^1 = ∫_{-1}^τ + ∫_τ^1` and comparing
       `exp(z₂ x) ≤ exp((z₂ - z₁) τ) * exp(z₁ x)` on `[-1, τ]` against
       `exp((z₂ - z₁) τ) * exp(z₁ y) ≤ exp(z₂ y)` on `[τ, 1]`.
     - `s3_defect_prob_strictAnti_in_z`: strict inequality `<` whenever `z₁ < z₂`
       and `-1 < τ < 1`.
  2. **Unconditional Semi-Infinite Ray Bound (`z ≥ 6`):**
     - `s3_defect_prob_zero_lt_exact_of_ge_six`: for ALL `z ≥ 6`,
       `s3DefectMass z 0 / s3Moment z 0 < 1618653 / 63184000` (≈ `0.025618`).
     - `s3_defect_prob_zero_lt_26_1000_of_ge_six`: for ALL `z ≥ 6`,
       `s3DefectMass z 0 / s3Moment z 0 < 26 / 1000`.
  3. **Physical 4D `SU(2)` Interacting Wilson Gibbs Conditional Defect Bound
     (Boundary-Uniform, Volume-Independent):**
     - `su2_tilted_defect_integral_eq_s3DefectMass`: extends `HasWeylSemicircleLaw μH`
       from continuous functions to the half-space indicator `1_{halfTr u ≤ τ}` via
       piecewise-linear continuous upper and lower ramps `φ_ε, ψ_ε` (`ε → 0⁺`),
       proving exact equality
       `∫ u, (if halfTr u ≤ τ then 1 else 0) * exp (z * halfTr u) ∂μH = (2 / π) * s3DefectMass z τ`.
     - `su2CondDefectProb_eq_s3_ratio`: for any right-invariant finite measure `μH`
       on `SU2` satisfying `HasWeylSemicircleLaw μH`, any `β : ℝ`, any 6 physical `SU(2)`
       staples `S : Fin 6 → SU2` with `sixStapleSum S ≠ 0`, and any `τ ∈ [-1, 1]`,
       `su2CondDefectProb β S hW μH τ = s3DefectMass (β * sixStapleFieldNorm S) τ / s3Moment (β * sixStapleFieldNorm S) 0`.
     - `su2_physical_six_staple_defect_prob_lt_exact` and
       `su2_physical_six_staple_defect_prob_lt_26_1000`: whenever `6 ≤ β * sixStapleFieldNorm S`,
       the physical single-link conditional defect probability at `τ = 0` is strictly
       `< 1618653 / 63184000` and `< 26 / 1000`.
     - `su2_lattice_conditional_defect_prob_eq_six_staple` and
       `su2_lattice_conditional_defect_prob_lt_26_1000`: for ANY finite 4D lattice split
       `sp : SixStapleExternalSplit` with arbitrary external link/plaquette counts
       `(sp.E_ext, sp.P_ext)` and ANY fixed external configuration `(U_bdy, U_ext)` whose
       6 central staples satisfy `6 ≤ β * sixStapleFieldNorm (sp.staples U_bdy)`, the
       external Boltzmann factor `exp(extAction sp β U_bdy U_ext)` cancels identically and
       the full-lattice conditional defect probability is unconditionally `< 26 / 1000`,
       completely independent of the total lattice volume and external links.
  4. **Arbitrary-Switching 2-State Good/Bad Lyapunov Contraction Corollary:**
     - `su2_physical_gb_arbitrary_switching_contraction`,
       `su2_physical_gb_concrete_contraction`, and
       `su2_physical_gb_concrete_tendsto_zero`: instantiates
       `CoarseBlockHolleyStroock.arbitrary_switching_lyapunov_contraction` with any
       arbitrary sequence of physical 6-staple configurations `S : ℕ → Fin 6 → SU2`
       satisfying `6 ≤ β * sixStapleFieldNorm (S t)`, proving uniform exponential decay
       `‖(matProd As k).mulVec v‖ ≤ 4 * (9 / 10)^k * ‖v‖` (even with 3× bad-region
       amplification `γ_B = 3` and good-region contraction `γ_G = 3 / 4`).

  `what_it_does_not_establish`:
  - Inherits the `HasWeylSemicircleLaw μH` hypothesis from `SU2PhysicalWilsonMeasure`
    (equating `s3HypersphericalMeasure` with Mathlib's bi-invariant `canonicalHaarSU2`
    remains open).
  - The bound `su2_physical_six_staple_defect_prob_lt_26_1000` is conditional on the
    local strong-staple event `6 ≤ β * sixStapleFieldNorm S`; it does NOT prove that
    the unconditional Gibbs probability of the weak-staple event `β * sixStapleFieldNorm S < 6`
    is small (which requires a multi-link / Peierls-style or coarse-block estimate on the
    6-staple marginal `μ_elem + R_Λ`).
  - The 2-state Good/Bad matrix `gbStepMatrix` models the abstract Lyapunov transition
    kernel driven by the proved physical conditional defect probability `p_t < 26 / 1000`;
    it does NOT yet derive the good-region Dobrushin contraction constant `γ_G ≤ 3 / 4`
    or bad-region amplification `γ_B ≤ 3` directly from the 4D `SU(2)` Wilson Dobrushin
    interdependence matrix.
  - Does NOT establish the infinite-volume limit, continuum scaling, or mass gap of
    4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2SixStapleWilsonMarginal
import MathIR.YM.CoarseBlockHolleyStroockBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.SU2PhysicalWeakStapleBound

noncomputable section

-- ============================================================================
-- Section 1: Exact Stochastic Monotonicity (MLR / FKG) of Tilted `S³` Measure
-- ============================================================================

/-- Splitting the partition function `s3Moment z 0` at any threshold `τ ∈ [-1, 1]`:
    `s3Moment z 0 = s3DefectMass z τ + ∫ x in τ..1, s3Weight z x`. -/
lemma s3Moment_zero_eq_defect_add_tail (z τ : ℝ) :
    s3Moment z 0 = s3DefectMass z τ + ∫ x in τ..1, s3Weight z x := by
  have hrew : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by
    simp [s3Moment]
  rw [hrew, s3DefectMass]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((s3Weight_continuous z).intervalIntegrable (-1) τ)
    ((s3Weight_continuous z).intervalIntegrable τ 1)).symm

/-- Nonnegativity of `s3DefectMass z τ` for `-1 ≤ τ`. -/
lemma s3DefectMass_nonneg (z τ : ℝ) (hτ : -1 ≤ τ) : 0 ≤ s3DefectMass z τ := by
  unfold s3DefectMass
  exact intervalIntegral.integral_nonneg hτ fun x _ => s3Weight_nonneg z x

/-- Nonnegativity of the tail mass `∫ x in τ..1, s3Weight z x` for `τ ≤ 1`. -/
lemma s3TailMass_nonneg (z τ : ℝ) (hτ : τ ≤ 1) : 0 ≤ ∫ x in τ..1, s3Weight z x :=
  intervalIntegral.integral_nonneg hτ fun x _ => s3Weight_nonneg z x

/-- Strict positivity of `s3DefectMass z τ` for `τ ∈ (-1, 1]`. -/
lemma s3DefectMass_pos (z τ : ℝ) (hτ1 : -1 < τ) (hτ2 : τ ≤ 1) : 0 < s3DefectMass z τ := by
  unfold s3DefectMass
  refine intervalIntegral.integral_pos hτ1 (s3Weight_continuous z).continuousOn
    (fun x _ => s3Weight_nonneg z x) ?_
  refine ⟨(-1 + τ) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact s3Weight_pos z ((-1 + τ) / 2) ⟨by linarith, by linarith⟩

/-- Strict positivity of the tail mass `∫ x in τ..1, s3Weight z x` for `τ ∈ [-1, 1)`. -/
lemma s3TailMass_pos (z τ : ℝ) (hτ1 : -1 ≤ τ) (hτ2 : τ < 1) :
    0 < ∫ x in τ..1, s3Weight z x := by
  refine intervalIntegral.integral_pos hτ2 (s3Weight_continuous z).continuousOn
    (fun x _ => s3Weight_nonneg z x) ?_
  refine ⟨(τ + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact s3Weight_pos z ((τ + 1) / 2) ⟨by linarith, by linarith⟩

/-- Pointwise MLR comparison on `[-1, τ]`: for `z₁ ≤ z₂` and `x ≤ τ`,
    `s3Weight z₂ x ≤ exp((z₂ - z₁) * τ) * s3Weight z₁ x`. -/
private lemma s3Weight_le_mul_of_le {z₁ z₂ τ x : ℝ} (hz : z₁ ≤ z₂) (hx : x ≤ τ) :
    s3Weight z₂ x ≤ Real.exp ((z₂ - z₁) * τ) * s3Weight z₁ x := by
  unfold s3Weight
  have hexp : Real.exp (z₂ * x) ≤ Real.exp ((z₂ - z₁) * τ) * Real.exp (z₁ * x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp (z₂ * x) * Real.sqrt (1 - x ^ 2)
        ≤ (Real.exp ((z₂ - z₁) * τ) * Real.exp (z₁ * x)) * Real.sqrt (1 - x ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
    _ = Real.exp ((z₂ - z₁) * τ) * (Real.exp (z₁ * x) * Real.sqrt (1 - x ^ 2)) := by ring

/-- Pointwise MLR comparison on `[τ, 1]`: for `z₁ ≤ z₂` and `τ ≤ y`,
    `exp((z₂ - z₁) * τ) * s3Weight z₁ y ≤ s3Weight z₂ y`. -/
private lemma mul_s3Weight_le_of_le {z₁ z₂ τ y : ℝ} (hz : z₁ ≤ z₂) (hy : τ ≤ y) :
    Real.exp ((z₂ - z₁) * τ) * s3Weight z₁ y ≤ s3Weight z₂ y := by
  unfold s3Weight
  have hexp : Real.exp ((z₂ - z₁) * τ) * Real.exp (z₁ * y) ≤ Real.exp (z₂ * y) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    Real.exp ((z₂ - z₁) * τ) * (Real.exp (z₁ * y) * Real.sqrt (1 - y ^ 2))
        = (Real.exp ((z₂ - z₁) * τ) * Real.exp (z₁ * y)) * Real.sqrt (1 - y ^ 2) := by ring
    _ ≤ Real.exp (z₂ * y) * Real.sqrt (1 - y ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)

/-- **Headline Theorem 1 (`s3_defect_prob_antitone_in_z`):**
    Exact stochastic monotonicity (Monotone Likelihood Ratio / FKG) of the continuous
    tilted `S³` measure `exp(z x) √(1 - x²) dx` in the effective field `z`:
    for ALL `z₁ ≤ z₂` and ALL `τ ∈ [-1, 1]`,
    `s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0`. -/
theorem s3_defect_prob_antitone_in_z {z₁ z₂ τ : ℝ} (hz : z₁ ≤ z₂) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0 := by
  have hm1 : 0 < s3Moment z₁ 0 := s3Moment_zero_pos z₁
  have hm2 : 0 < s3Moment z₂ 0 := s3Moment_zero_pos z₂
  rw [div_le_div_iff₀ hm2 hm1]
  rw [s3Moment_zero_eq_defect_add_tail z₁ τ, s3Moment_zero_eq_defect_add_tail z₂ τ]
  set c : ℝ := Real.exp ((z₂ - z₁) * τ)
  have hc : 0 < c := Real.exp_pos _
  have hdef : s3DefectMass z₂ τ ≤ c * s3DefectMass z₁ τ := by
    unfold s3DefectMass
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.1
      ((s3Weight_continuous z₂).intervalIntegrable (-1) τ)
      (((s3Weight_continuous z₁).intervalIntegrable (-1) τ).const_mul c) ?_
    intro x hx
    exact s3Weight_le_mul_of_le hz hx.2
  have htail : c * (∫ y in τ..1, s3Weight z₁ y) ≤ ∫ y in τ..1, s3Weight z₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.2
      (((s3Weight_continuous z₁).intervalIntegrable τ 1).const_mul c)
      ((s3Weight_continuous z₂).intervalIntegrable τ 1) ?_
    intro y hy
    exact mul_s3Weight_le_of_le hz hy.1
  have hD2_nn : 0 ≤ s3DefectMass z₂ τ := s3DefectMass_nonneg z₂ τ hτ.1
  have hD1_nn : 0 ≤ s3DefectMass z₁ τ := s3DefectMass_nonneg z₁ τ hτ.1
  have hT1_nn : 0 ≤ ∫ y in τ..1, s3Weight z₁ y := s3TailMass_nonneg z₁ τ hτ.2
  have hcross_c :
      c * (s3DefectMass z₂ τ * ∫ y in τ..1, s3Weight z₁ y) ≤
        c * (s3DefectMass z₁ τ * ∫ y in τ..1, s3Weight z₂ y) := by
    calc
      c * (s3DefectMass z₂ τ * ∫ y in τ..1, s3Weight z₁ y)
          = s3DefectMass z₂ τ * (c * ∫ y in τ..1, s3Weight z₁ y) := by ring
      _ ≤ (c * s3DefectMass z₁ τ) * ∫ y in τ..1, s3Weight z₂ y :=
            mul_le_mul hdef htail (mul_nonneg hc.le hT1_nn) (mul_nonneg hc.le hD1_nn)
      _ = c * (s3DefectMass z₁ τ * ∫ y in τ..1, s3Weight z₂ y) := by ring
  have hcross :
      s3DefectMass z₂ τ * ∫ y in τ..1, s3Weight z₁ y ≤
        s3DefectMass z₁ τ * ∫ y in τ..1, s3Weight z₂ y :=
    le_of_mul_le_mul_left hcross_c hc
  linarith

/-- **Strict Stochastic Monotonicity (`s3_defect_prob_strictAnti_in_z`):**
    For ALL `z₁ < z₂` and ALL interior thresholds `τ ∈ (-1, 1)`,
    `s3DefectMass z₂ τ / s3Moment z₂ 0 < s3DefectMass z₁ τ / s3Moment z₁ 0`. -/
theorem s3_defect_prob_strictAnti_in_z {z₁ z₂ τ : ℝ} (hz : z₁ < z₂) (hτ : τ ∈ Ioo (-1 : ℝ) 1) :
    s3DefectMass z₂ τ / s3Moment z₂ 0 < s3DefectMass z₁ τ / s3Moment z₁ 0 := by
  have hm1 : 0 < s3Moment z₁ 0 := s3Moment_zero_pos z₁
  have hm2 : 0 < s3Moment z₂ 0 := s3Moment_zero_pos z₂
  rw [div_lt_div_iff₀ hm2 hm1]
  rw [s3Moment_zero_eq_defect_add_tail z₁ τ, s3Moment_zero_eq_defect_add_tail z₂ τ]
  set c : ℝ := Real.exp ((z₂ - z₁) * τ)
  have hdef_strict : s3DefectMass z₂ τ < c * s3DefectMass z₁ τ := by
    have hsub_pos : 0 < c * s3DefectMass z₁ τ - s3DefectMass z₂ τ := by
      have hrew : c * s3DefectMass z₁ τ - s3DefectMass z₂ τ =
          ∫ x in (-1 : ℝ)..τ, (c * s3Weight z₁ x - s3Weight z₂ x) := by
        unfold s3DefectMass
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub
            (((s3Weight_continuous z₁).intervalIntegrable (-1) τ).const_mul c)
            ((s3Weight_continuous z₂).intervalIntegrable (-1) τ)]
      rw [hrew]
      have hcont : Continuous (fun x => c * s3Weight z₁ x - s3Weight z₂ x) :=
        (continuous_const.mul (s3Weight_continuous z₁)).sub (s3Weight_continuous z₂)
      refine intervalIntegral.integral_pos hτ.1 hcont.continuousOn
        (fun x hx => sub_nonneg.mpr (s3Weight_le_mul_of_le hz.le hx.2)) ?_
      set x₀ : ℝ := (-1 + τ) / 2 with hx₀_def
      refine ⟨x₀, ⟨by linarith [hτ.1, hx₀_def], by linarith [hτ.1, hx₀_def]⟩, ?_⟩
      have hx₀_lt : x₀ < τ := by linarith [hτ.1, hx₀_def]
      have hsq : 0 < Real.sqrt (1 - x₀ ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hτ.1, hτ.2, hx₀_def])
      have hexp : Real.exp (z₂ * x₀) < c * Real.exp (z₁ * x₀) := by
        simp only [c]
        rw [← Real.exp_add]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hlt : s3Weight z₂ x₀ < c * s3Weight z₁ x₀ := by
        unfold s3Weight
        have hmul := mul_lt_mul_of_pos_right hexp hsq
        linarith
      linarith
    linarith
  have htail : c * (∫ y in τ..1, s3Weight z₁ y) ≤ ∫ y in τ..1, s3Weight z₂ y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.2.le
      (((s3Weight_continuous z₁).intervalIntegrable τ 1).const_mul c)
      ((s3Weight_continuous z₂).intervalIntegrable τ 1) ?_
    intro y hy
    exact mul_s3Weight_le_of_le hz.le hy.1
  have hD1_pos : 0 < s3DefectMass z₁ τ := s3DefectMass_pos z₁ τ hτ.1 hτ.2.le
  have hT1_pos : 0 < ∫ y in τ..1, s3Weight z₁ y := s3TailMass_pos z₁ τ hτ.1.le hτ.2
  have h1 : s3DefectMass z₂ τ * (∫ y in τ..1, s3Weight z₁ y) <
      (c * s3DefectMass z₁ τ) * (∫ y in τ..1, s3Weight z₁ y) :=
    mul_lt_mul_of_pos_right hdef_strict hT1_pos
  have h2 : s3DefectMass z₁ τ * (c * ∫ y in τ..1, s3Weight z₁ y) ≤
      s3DefectMass z₁ τ * (∫ y in τ..1, s3Weight z₂ y) :=
    mul_le_mul_of_nonneg_left htail hD1_pos.le
  have hcross :
      s3DefectMass z₂ τ * ∫ y in τ..1, s3Weight z₁ y <
        s3DefectMass z₁ τ * ∫ y in τ..1, s3Weight z₂ y := by
    linarith
  linarith

-- ============================================================================
-- Section 2: Unconditional Semi-Infinite Ray Defect Bound (`z ≥ 6`)
-- ============================================================================

/-- **Headline Theorem 2 (`s3_defect_prob_zero_lt_exact_of_ge_six`):**
    Upgrades the `z = 6` Putinar-SOS + Bessel-CF bound to the ENTIRE semi-infinite
    ray `z ≥ 6`: for ALL `z ≥ 6`,
    `s3DefectMass z 0 / s3Moment z 0 < 1618653 / 63184000` (≈ `0.025618`). -/
theorem s3_defect_prob_zero_lt_exact_of_ge_six {z : ℝ} (hz : 6 ≤ z) :
    s3DefectMass z 0 / s3Moment z 0 < (1618653 / 63184000 : ℝ) :=
  lt_of_le_of_lt
    (s3_defect_prob_antitone_in_z hz ⟨by norm_num, by norm_num⟩)
    house_s3_z6_deg4_continuous_defect_ratio_lt_exact

/-- **Headline Theorem 3 (`s3_defect_prob_zero_lt_26_1000_of_ge_six`):**
    Clean decimal form on the entire semi-infinite ray `z ≥ 6`:
    for ALL `z ≥ 6`, `s3DefectMass z 0 / s3Moment z 0 < 26 / 1000`. -/
theorem s3_defect_prob_zero_lt_26_1000_of_ge_six {z : ℝ} (hz : 6 ≤ z) :
    s3DefectMass z 0 / s3Moment z 0 < (26 / 1000 : ℝ) :=
  lt_trans (s3_defect_prob_zero_lt_exact_of_ge_six hz) (by norm_num)

-- ============================================================================
-- Section 3: Physical 4D `SU(2)` Conditional Weak-Staple / Defect Bound
-- ============================================================================

/-- Continuous upper ramp approximating `1_{(-∞, τ]}` from above with transition width `ε > 0`. -/
private def upperRamp (τ ε x : ℝ) : ℝ :=
  max 0 (min 1 (1 - (x - τ) / ε))

/-- Continuous lower ramp approximating `1_{(-∞, τ]}` from below with transition width `ε > 0`. -/
private def lowerRamp (τ ε x : ℝ) : ℝ :=
  max 0 (min 1 ((τ - x) / ε))

private lemma continuous_upperRamp (τ ε : ℝ) : Continuous (upperRamp τ ε) := by
  unfold upperRamp
  fun_prop

private lemma continuous_lowerRamp (τ ε : ℝ) : Continuous (lowerRamp τ ε) := by
  unfold lowerRamp
  fun_prop

private lemma upperRamp_bounds (τ ε x : ℝ) : 0 ≤ upperRamp τ ε x ∧ upperRamp τ ε x ≤ 1 := by
  unfold upperRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma lowerRamp_bounds (τ ε x : ℝ) : 0 ≤ lowerRamp τ ε x ∧ lowerRamp τ ε x ≤ 1 := by
  unfold lowerRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma upperRamp_eq_one_of_le {τ ε x : ℝ} (hε : 0 < ε) (hx : x ≤ τ) :
    upperRamp τ ε x = 1 := by
  unfold upperRamp
  have h1 : 1 ≤ 1 - (x - τ) / ε := by
    have hdiv : (x - τ) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma upperRamp_eq_zero_of_ge {τ ε x : ℝ} (hε : 0 < ε) (hx : τ + ε ≤ x) :
    upperRamp τ ε x = 0 := by
  unfold upperRamp
  have h1 : 1 - (x - τ) / ε ≤ 0 := by
    have hdiv : 1 ≤ (x - τ) / ε := (one_le_div hε).mpr (by linarith)
    linarith
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

private lemma ind_le_upperRamp {τ ε x : ℝ} (hε : 0 < ε) :
    (if x ≤ τ then (1 : ℝ) else 0) ≤ upperRamp τ ε x := by
  split_ifs with hx
  · rw [upperRamp_eq_one_of_le hε hx]
  · exact (upperRamp_bounds τ ε x).1

private lemma lowerRamp_eq_one_of_le {τ ε x : ℝ} (hε : 0 < ε) (hx : x ≤ τ - ε) :
    lowerRamp τ ε x = 1 := by
  unfold lowerRamp
  have h1 : 1 ≤ (τ - x) / ε := (one_le_div hε).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma lowerRamp_eq_zero_of_ge {τ ε x : ℝ} (hε : 0 < ε) (hx : τ ≤ x) :
    lowerRamp τ ε x = 0 := by
  unfold lowerRamp
  have h1 : (τ - x) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hε.le
  rw [min_eq_right (le_trans h1 zero_le_one), max_eq_left h1]

private lemma lowerRamp_le_ind {τ ε x : ℝ} (hε : 0 < ε) :
    lowerRamp τ ε x ≤ (if x ≤ τ then (1 : ℝ) else 0) := by
  split_ifs with hx
  · exact (lowerRamp_bounds τ ε x).2
  · rw [lowerRamp_eq_zero_of_ge hε (le_of_not_ge hx)]

private lemma s3Weight_le_exp_abs (z x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    s3Weight z x ≤ Real.exp |z| := by
  unfold s3Weight
  have hzx : z * x ≤ |z| := by
    calc
      z * x ≤ |z * x| := le_abs_self _
      _ = |z| * |x| := abs_mul z x
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg z)
      _ = |z| := mul_one _
  have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    calc
      Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
      _ = 1 := Real.sqrt_one
  calc
    Real.exp (z * x) * Real.sqrt (1 - x ^ 2)
        ≤ Real.exp |z| * 1 :=
          mul_le_mul (Real.exp_le_exp.mpr hzx) hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp |z| := mul_one _

/-- **Exact Indicator Extension of `HasWeylSemicircleLaw` (`su2_tilted_defect_integral_eq_s3DefectMass`):**
    For any finite measure `μH` on `SU2` satisfying `HasWeylSemicircleLaw μH`, any `z : ℝ`,
    and any `τ ∈ [-1, 1]`, the tilted half-space indicator integral equals `(2 / π) * s3DefectMass z τ`. -/
theorem su2_tilted_defect_integral_eq_s3DefectMass
    (μH : Measure SU2) [IsFiniteMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    (z τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    ∫ u, (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u) ∂μH =
      (2 / Real.pi) * s3DefectMass z τ := by
  have hmeas_ind : Measurable (fun u : SU2 => if halfTr u ≤ τ then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_halfTr measurable_const)
      measurable_const measurable_const
  have hcont_exp : Continuous (fun u : SU2 => Real.exp (z * halfTr u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_halfTr)
  have hbd_exp : ∀ u : SU2, Real.exp (z * halfTr u) ≤ Real.exp |z| := by
    intro u
    have hu := halfTr_mem_Icc u
    have hzx : z * halfTr u ≤ |z| := by
      calc
        z * halfTr u ≤ |z * halfTr u| := le_abs_self _
        _ = |z| * |halfTr u| := abs_mul z (halfTr u)
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr hu) (abs_nonneg z)
        _ = |z| := mul_one _
    exact Real.exp_le_exp.mpr hzx
  have hint_ind :
      Integrable (fun u : SU2 => (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u))
        μH := by
    refine Integrable.of_bound (hmeas_ind.mul hcont_exp.measurable).aestronglyMeasurable
      (Real.exp |z|) (Filter.Eventually.of_forall fun u => ?_)
    have hnn : 0 ≤ (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u) := by
      split_ifs <;> positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    split_ifs
    · simpa using hbd_exp u
    · simp [(Real.exp_pos |z|).le]
  have hpi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  have hM_pos : (0 : ℝ) < (2 / Real.pi) * Real.exp |z| := mul_pos hpi_pos (Real.exp_pos _)
  refine le_antisymm ?_ ?_
  · -- Upper bound via `upperRamp τ ε` as `ε → 0⁺`
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε : ℝ := δ / ((2 / Real.pi) * Real.exp |z|)
    have hε : 0 < ε := div_pos hδ hM_pos
    have hcont_u : Continuous (fun u : SU2 => upperRamp τ ε (halfTr u) * Real.exp (z * halfTr u)) :=
      ((continuous_upperRamp τ ε).comp continuous_halfTr).mul hcont_exp
    have hint_u : Integrable (fun u : SU2 => upperRamp τ ε (halfTr u) * Real.exp (z * halfTr u)) μH := by
      refine Integrable.of_bound hcont_u.measurable.aestronglyMeasurable (Real.exp |z|)
        (Filter.Eventually.of_forall fun u => ?_)
      have hnn : 0 ≤ upperRamp τ ε (halfTr u) * Real.exp (z * halfTr u) :=
        mul_nonneg (upperRamp_bounds τ ε _).1 (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        upperRamp τ ε (halfTr u) * Real.exp (z * halfTr u)
            ≤ 1 * Real.exp |z| :=
              mul_le_mul (upperRamp_bounds τ ε _).2 (hbd_exp u) (Real.exp_pos _).le zero_le_one
        _ = Real.exp |z| := one_mul _
    have hmono :
        ∫ u, (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u) ∂μH ≤
          ∫ u, upperRamp τ ε (halfTr u) * Real.exp (z * halfTr u) ∂μH :=
      integral_mono hint_ind hint_u fun u =>
        mul_le_mul_of_nonneg_right (ind_le_upperRamp hε) (Real.exp_pos _).le
    rw [su2_tilted_integral_eq_s3Weight μH hLaw z (upperRamp τ ε) (continuous_upperRamp τ ε)] at hmono
    have hcont_r : Continuous (fun x => upperRamp τ ε x * s3Weight z x) :=
      (continuous_upperRamp τ ε).mul (s3Weight_continuous z)
    have hsplit :
        ∫ x in (-1 : ℝ)..1, upperRamp τ ε x * s3Weight z x =
          (∫ x in (-1 : ℝ)..τ, upperRamp τ ε x * s3Weight z x) +
            (∫ x in τ..1, upperRamp τ ε x * s3Weight z x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (-1) τ) (hcont_r.intervalIntegrable τ 1)).symm
    have hleft : ∫ x in (-1 : ℝ)..τ, upperRamp τ ε x * s3Weight z x = s3DefectMass z τ := by
      unfold s3DefectMass
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hτ.1] at hx
      rw [upperRamp_eq_one_of_le hε hx.2, one_mul]
    set b : ℝ := min 1 (τ + ε)
    have hτb : τ ≤ b := le_min hτ.2 (by linarith)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hright : ∫ x in τ..1, upperRamp τ ε x * s3Weight z x ≤ Real.exp |z| * ε := by
      have hsp2 :
          ∫ x in τ..1, upperRamp τ ε x * s3Weight z x =
            (∫ x in τ..b, upperRamp τ ε x * s3Weight z x) +
              (∫ x in b..1, upperRamp τ ε x * s3Weight z x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_r.intervalIntegrable τ b) (hcont_r.intervalIntegrable b 1)).symm
      have hzero : ∫ x in b..1, upperRamp τ ε x * s3Weight z x = 0 := by
        by_cases hle : τ + ε ≤ 1
        · have hb_eq : b = τ + ε := min_eq_right hle
          rw [hb_eq]
          have h0 : ∫ x in (τ + ε)..1, upperRamp τ ε x * s3Weight z x =
              ∫ _x in (τ + ε)..1, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [uIcc_of_le hle] at hx
            rw [upperRamp_eq_zero_of_ge hε hx.1, zero_mul]
          rw [h0, intervalIntegral.integral_zero]
        · have hb_eq : b = 1 := min_eq_left (le_of_not_ge hle)
          rw [hb_eq, intervalIntegral.integral_same]
      have hmid : ∫ x in τ..b, upperRamp τ ε x * s3Weight z x ≤ (b - τ) * Real.exp |z| := by
        have hle_const :
            ∫ x in τ..b, upperRamp τ ε x * s3Weight z x ≤
              ∫ _x in τ..b, Real.exp |z| := by
          refine intervalIntegral.integral_mono_on hτb (hcont_r.intervalIntegrable τ b)
            (continuous_const.intervalIntegrable τ b) fun x hx => ?_
          have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨le_trans hτ.1 hx.1, le_trans hx.2 hb1⟩
          calc
            upperRamp τ ε x * s3Weight z x
                ≤ 1 * Real.exp |z| :=
                  mul_le_mul (upperRamp_bounds τ ε x).2 (s3Weight_le_exp_abs z x hxI)
                    (s3Weight_nonneg z x) zero_le_one
            _ = Real.exp |z| := one_mul _
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle_const
      have hb_sub : b - τ ≤ ε := by
        have : b ≤ τ + ε := min_le_right _ _
        linarith
      calc
        ∫ x in τ..1, upperRamp τ ε x * s3Weight z x
            = ∫ x in τ..b, upperRamp τ ε x * s3Weight z x := by rw [hsp2, hzero, add_zero]
        _ ≤ (b - τ) * Real.exp |z| := hmid
        _ ≤ ε * Real.exp |z| := mul_le_mul_of_nonneg_right hb_sub (Real.exp_pos _).le
        _ = Real.exp |z| * ε := by ring
    have hmul : (2 / Real.pi) * (Real.exp |z| * ε) = δ := by
      simp only [ε]
      field_simp [ne_of_gt hM_pos]
    calc
      ∫ u, (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u) ∂μH
          ≤ (2 / Real.pi) * (s3DefectMass z τ + Real.exp |z| * ε) := by
            rw [hsplit, hleft] at hmono
            exact le_trans hmono (mul_le_mul_of_nonneg_left (by linarith) hpi_pos.le)
      _ = (2 / Real.pi) * s3DefectMass z τ + δ := by linarith
  · -- Lower bound via `lowerRamp τ ε` as `ε → 0⁺`
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set ε : ℝ := δ / ((2 / Real.pi) * Real.exp |z|)
    have hε : 0 < ε := div_pos hδ hM_pos
    have hcont_l : Continuous (fun u : SU2 => lowerRamp τ ε (halfTr u) * Real.exp (z * halfTr u)) :=
      ((continuous_lowerRamp τ ε).comp continuous_halfTr).mul hcont_exp
    have hint_l : Integrable (fun u : SU2 => lowerRamp τ ε (halfTr u) * Real.exp (z * halfTr u)) μH := by
      refine Integrable.of_bound hcont_l.measurable.aestronglyMeasurable (Real.exp |z|)
        (Filter.Eventually.of_forall fun u => ?_)
      have hnn : 0 ≤ lowerRamp τ ε (halfTr u) * Real.exp (z * halfTr u) :=
        mul_nonneg (lowerRamp_bounds τ ε _).1 (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc
        lowerRamp τ ε (halfTr u) * Real.exp (z * halfTr u)
            ≤ 1 * Real.exp |z| :=
              mul_le_mul (lowerRamp_bounds τ ε _).2 (hbd_exp u) (Real.exp_pos _).le zero_le_one
        _ = Real.exp |z| := one_mul _
    have hmono :
        ∫ u, lowerRamp τ ε (halfTr u) * Real.exp (z * halfTr u) ∂μH ≤
          ∫ u, (if halfTr u ≤ τ then (1 : ℝ) else 0) * Real.exp (z * halfTr u) ∂μH :=
      integral_mono hint_l hint_ind fun u =>
        mul_le_mul_of_nonneg_right (lowerRamp_le_ind hε) (Real.exp_pos _).le
    rw [su2_tilted_integral_eq_s3Weight μH hLaw z (lowerRamp τ ε) (continuous_lowerRamp τ ε)] at hmono
    have hcont_r : Continuous (fun x => lowerRamp τ ε x * s3Weight z x) :=
      (continuous_lowerRamp τ ε).mul (s3Weight_continuous z)
    have hsplit :
        ∫ x in (-1 : ℝ)..1, lowerRamp τ ε x * s3Weight z x =
          (∫ x in (-1 : ℝ)..τ, lowerRamp τ ε x * s3Weight z x) +
            (∫ x in τ..1, lowerRamp τ ε x * s3Weight z x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable (-1) τ) (hcont_r.intervalIntegrable τ 1)).symm
    have hright0 : ∫ x in τ..1, lowerRamp τ ε x * s3Weight z x = 0 := by
      have h0 : ∫ x in τ..1, lowerRamp τ ε x * s3Weight z x = ∫ _x in τ..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le hτ.2] at hx
        rw [lowerRamp_eq_zero_of_ge hε hx.1, zero_mul]
      rw [h0, intervalIntegral.integral_zero]
    set a : ℝ := max (-1 : ℝ) (τ - ε)
    have ha1 : -1 ≤ a := le_max_left _ _
    have haτ : a ≤ τ := max_le hτ.1 (by linarith)
    have hgap :
        s3DefectMass z τ - ∫ x in (-1 : ℝ)..τ, lowerRamp τ ε x * s3Weight z x ≤
          Real.exp |z| * ε := by
      have hdiff_eq :
          s3DefectMass z τ - ∫ x in (-1 : ℝ)..τ, lowerRamp τ ε x * s3Weight z x =
            ∫ x in (-1 : ℝ)..τ, (1 - lowerRamp τ ε x) * s3Weight z x := by
        unfold s3DefectMass
        rw [← intervalIntegral.integral_sub
          ((s3Weight_continuous z).intervalIntegrable (-1) τ)
          (hcont_r.intervalIntegrable (-1) τ)]
        refine intervalIntegral.integral_congr fun x _ => by ring
      rw [hdiff_eq]
      have hcont_d : Continuous (fun x => (1 - lowerRamp τ ε x) * s3Weight z x) :=
        (continuous_const.sub (continuous_lowerRamp τ ε)).mul (s3Weight_continuous z)
      have hsp2 :
          ∫ x in (-1 : ℝ)..τ, (1 - lowerRamp τ ε x) * s3Weight z x =
            (∫ x in (-1 : ℝ)..a, (1 - lowerRamp τ ε x) * s3Weight z x) +
              (∫ x in a..τ, (1 - lowerRamp τ ε x) * s3Weight z x) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.intervalIntegrable (-1) a) (hcont_d.intervalIntegrable a τ)).symm
      have hzero : ∫ x in (-1 : ℝ)..a, (1 - lowerRamp τ ε x) * s3Weight z x = 0 := by
        by_cases hle : -1 ≤ τ - ε
        · have ha_eq : a = τ - ε := max_eq_right hle
          rw [ha_eq]
          have h0 : ∫ x in (-1 : ℝ)..(τ - ε), (1 - lowerRamp τ ε x) * s3Weight z x =
              ∫ _x in (-1 : ℝ)..(τ - ε), (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun x hx => ?_
            rw [uIcc_of_le hle] at hx
            rw [lowerRamp_eq_one_of_le hε hx.2, sub_self, zero_mul]
          rw [h0, intervalIntegral.integral_zero]
        · have ha_eq : a = -1 := max_eq_left (le_of_not_ge hle)
          rw [ha_eq, intervalIntegral.integral_same]
      have hmid : ∫ x in a..τ, (1 - lowerRamp τ ε x) * s3Weight z x ≤ (τ - a) * Real.exp |z| := by
        have hle_const :
            ∫ x in a..τ, (1 - lowerRamp τ ε x) * s3Weight z x ≤
              ∫ _x in a..τ, Real.exp |z| := by
          refine intervalIntegral.integral_mono_on haτ (hcont_d.intervalIntegrable a τ)
            (continuous_const.intervalIntegrable a τ) fun x hx => ?_
          have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨le_trans ha1 hx.1, le_trans hx.2 hτ.2⟩
          have h1m : 1 - lowerRamp τ ε x ≤ 1 := by linarith [(lowerRamp_bounds τ ε x).1]
          calc
            (1 - lowerRamp τ ε x) * s3Weight z x
                ≤ 1 * Real.exp |z| :=
                  mul_le_mul h1m (s3Weight_le_exp_abs z x hxI) (s3Weight_nonneg z x) zero_le_one
            _ = Real.exp |z| := one_mul _
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle_const
      have ha_sub : τ - a ≤ ε := by
        have : τ - ε ≤ a := le_max_right _ _
        linarith
      calc
        ∫ x in (-1 : ℝ)..τ, (1 - lowerRamp τ ε x) * s3Weight z x
            = ∫ x in a..τ, (1 - lowerRamp τ ε x) * s3Weight z x := by rw [hsp2, hzero, zero_add]
        _ ≤ (τ - a) * Real.exp |z| := hmid
        _ ≤ ε * Real.exp |z| := mul_le_mul_of_nonneg_right ha_sub (Real.exp_pos _).le
        _ = Real.exp |z| * ε := by ring
    have hmul : (2 / Real.pi) * (Real.exp |z| * ε) = δ := by
      simp only [ε]
      field_simp [ne_of_gt hM_pos]
    rw [hsplit, hright0, add_zero] at hmono
    have hstep :
        (2 / Real.pi) * s3DefectMass z τ ≤
          (2 / Real.pi) * (∫ x in (-1 : ℝ)..τ, lowerRamp τ ε x * s3Weight z x) + δ := by
      have h1 := mul_le_mul_of_nonneg_left hgap hpi_pos.le
      linarith
    linarith

/-- If `0 < β * sixStapleFieldNorm S`, then necessarily `sixStapleSum S ≠ 0`. -/
lemma sixStapleSum_ne_zero_of_pos_field {β : ℝ} {S : Fin 6 → SU2}
    (hpos : 0 < β * sixStapleFieldNorm S) : sixStapleSum S ≠ 0 := by
  intro h0
  have hfn : sixStapleFieldNorm S = 0 := by
    unfold sixStapleFieldNorm
    rw [h0]
    simp
  rw [hfn, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If `6 ≤ β * sixStapleFieldNorm S`, then necessarily `sixStapleSum S ≠ 0`. -/
lemma sixStapleSum_ne_zero_of_six_le {β : ℝ} {S : Fin 6 → SU2}
    (h6 : 6 ≤ β * sixStapleFieldNorm S) : sixStapleSum S ≠ 0 :=
  sixStapleSum_ne_zero_of_pos_field (β := β) (by linarith)

/-- Physical single-link conditional defect probability on `SU(2)` given 6 staples
    `S : Fin 6 → SU2` (`sixStapleSum S ≠ 0`) at alignment threshold `τ`:
    `P_{μ_{β,S}}(halfTr(u * V_S) ≤ τ)`. -/
noncomputable def su2CondDefectProb (β : ℝ) (S : Fin 6 → SU2) (hW : sixStapleSum S ≠ 0)
    (μH : Measure SU2) (τ : ℝ) : ℝ :=
  (∫ u, (if halfTr (u * polarUnit (sixStapleSum S) hW) ≤ τ then (1 : ℝ) else 0) *
      Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂μH) /
    (∫ u, Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂μH)

/-- **Exact Identification (`su2CondDefectProb_eq_s3_ratio`):**
    Under any right-invariant finite Haar measure `μH` on `SU2` satisfying
    `HasWeylSemicircleLaw μH`, the physical 6-staple single-link conditional defect
    probability equals `s3DefectMass (β * sixStapleFieldNorm S) τ / s3Moment (β * sixStapleFieldNorm S) 0`. -/
theorem su2CondDefectProb_eq_s3_ratio
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : Fin 6 → SU2) (hW : sixStapleSum S ≠ 0)
    (τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    su2CondDefectProb β S hW μH τ =
      s3DefectMass (β * sixStapleFieldNorm S) τ / s3Moment (β * sixStapleFieldNorm S) 0 := by
  unfold su2CondDefectProb
  have hnum_rew :
      (fun u : SU2 =>
          (if halfTr (u * polarUnit (sixStapleSum S) hW) ≤ τ then (1 : ℝ) else 0) *
            Real.exp (β * ∑ i : Fin 6, halfTr (u * S i))) =
        fun u : SU2 =>
          (fun x : ℝ => if x ≤ τ then (1 : ℝ) else 0) (halfTr (u * polarUnit (sixStapleSum S) hW)) *
            Real.exp (β * (u.val * sixStapleSum S).re) := by
    funext u
    rw [sixStaple_action_eq_re]
  rw [hnum_rew,
    su2_conditional_expect_eq_tilted μH β (sixStapleSum S) hW (fun x => if x ≤ τ then (1 : ℝ) else 0),
    su2_tilted_defect_integral_eq_s3DefectMass μH hLaw (β * Real.sqrt (sixStapleSum S).normSq) τ hτ,
    sixStaple_marginal_exact_integration μH hLaw β S]
  have hexp_veff : Real.exp (-sixStapleEffPotential β S) =
      s3Moment (β * sixStapleFieldNorm S) 0 := by
    unfold sixStapleEffPotential s3FreeEnergy
    rw [neg_neg, Real.exp_log (s3Moment_zero_pos _)]
  rw [hexp_veff]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  simpa [sixStapleFieldNorm] using mul_div_mul_left
    (s3DefectMass (β * sixStapleFieldNorm S) τ)
    (s3Moment (β * sixStapleFieldNorm S) 0) hpi

/-- Nonnegativity of `su2CondDefectProb` for `τ ∈ [-1, 1]`. -/
lemma su2CondDefectProb_nonneg
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : Fin 6 → SU2) (hW : sixStapleSum S ≠ 0)
    (τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ su2CondDefectProb β S hW μH τ := by
  rw [su2CondDefectProb_eq_s3_ratio μH hLaw β S hW τ hτ]
  exact div_nonneg (s3DefectMass_nonneg _ τ hτ.1) (s3Moment_zero_pos _).le

/-- **Headline Theorem 4 (`su2_physical_six_staple_defect_prob_lt_exact`):**
    For ANY `β : ℝ` and ANY 6 physical `SU(2)` staples `S : Fin 6 → SU2` satisfying
    `6 ≤ β * sixStapleFieldNorm S`, the physical single-link conditional defect probability
    at `τ = 0` is strictly `< 1618653 / 63184000` (≈ `0.025618`). -/
theorem su2_physical_six_staple_defect_prob_lt_exact
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : Fin 6 → SU2) (h6 : 6 ≤ β * sixStapleFieldNorm S) :
    su2CondDefectProb β S (sixStapleSum_ne_zero_of_six_le h6) μH 0 <
      (1618653 / 63184000 : ℝ) := by
  rw [su2CondDefectProb_eq_s3_ratio μH hLaw β S _ 0 ⟨by norm_num, by norm_num⟩]
  exact s3_defect_prob_zero_lt_exact_of_ge_six h6

/-- **Headline Theorem 5 (`su2_physical_six_staple_defect_prob_lt_26_1000`):**
    Clean `< 2.6%` physical single-link conditional defect bound:
    for ANY `β : ℝ` and ANY 6 physical `SU(2)` staples `S : Fin 6 → SU2` with
    `6 ≤ β * sixStapleFieldNorm S`, `su2CondDefectProb β S hW μH 0 < 26 / 1000`. -/
theorem su2_physical_six_staple_defect_prob_lt_26_1000
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : Fin 6 → SU2) (h6 : 6 ≤ β * sixStapleFieldNorm S) :
    su2CondDefectProb β S (sixStapleSum_ne_zero_of_six_le h6) μH 0 <
      (26 / 1000 : ℝ) :=
  lt_trans (su2_physical_six_staple_defect_prob_lt_exact μH hLaw β S h6) (by norm_num)

/-- Full-lattice single-link conditional defect probability given ALL external links
    `(U_bdy, U_ext)` in an arbitrary finite 4D `SU(2)` lattice split `sp : SixStapleExternalSplit`. -/
noncomputable def su2LatticeCondDefectProb
    (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (hW : sixStapleSum (sp.staples U_bdy) ≠ 0)
    (μH : Measure SU2) (τ : ℝ) : ℝ :=
  (∫ u, (if halfTr (u * polarUnit (sixStapleSum (sp.staples U_bdy)) hW) ≤ τ then (1 : ℝ) else 0) *
      Real.exp (jointWilsonAction sp β u U_bdy U_ext) ∂μH) /
    (∫ u, Real.exp (jointWilsonAction sp β u U_bdy U_ext) ∂μH)

/-- **Exact Volume & External-Link Independence (`su2_lattice_conditional_defect_prob_eq_six_staple`):**
    In ANY finite 4D `SU(2)` Wilson lattice `sp : SixStapleExternalSplit`, the external
    Boltzmann factor `exp(extAction sp β U_bdy U_ext) > 0` cancels identically from the
    single-link conditional defect probability, reducing it exactly to `su2CondDefectProb`
    with zero dependence on `sp.E_ext`, `sp.P_ext`, or `U_ext`. -/
theorem su2_lattice_conditional_defect_prob_eq_six_staple
    (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (hW : sixStapleSum (sp.staples U_bdy) ≠ 0)
    (μH : Measure SU2) (τ : ℝ) :
    su2LatticeCondDefectProb sp β U_bdy U_ext hW μH τ =
      su2CondDefectProb β (sp.staples U_bdy) hW μH τ := by
  unfold su2LatticeCondDefectProb su2CondDefectProb jointWilsonAction
  set c : ℝ := Real.exp (extAction sp β U_bdy U_ext)
  have hc : c ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hnum :
      (fun u : SU2 =>
          (if halfTr (u * polarUnit (sixStapleSum (sp.staples U_bdy)) hW) ≤ τ then (1 : ℝ) else 0) *
            Real.exp (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i) + extAction sp β U_bdy U_ext)) =
        fun u : SU2 =>
          c * ((if halfTr (u * polarUnit (sixStapleSum (sp.staples U_bdy)) hW) ≤ τ then (1 : ℝ) else 0) *
            Real.exp (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i))) := by
    funext u
    rw [Real.exp_add]
    ring
  have hden :
      (fun u : SU2 =>
          Real.exp (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i) + extAction sp β U_bdy U_ext)) =
        fun u : SU2 =>
          c * Real.exp (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i)) := by
    funext u
    rw [Real.exp_add]
    ring
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]

/-- **Headline Theorem 6 (`su2_lattice_conditional_defect_prob_lt_26_1000`):**
    Boundary-uniform, volume-independent physical 4D `SU(2)` Wilson Gibbs conditional
    defect bound: for ANY finite lattice `sp : SixStapleExternalSplit` and ANY external
    configuration `(U_bdy, U_ext)` with `6 ≤ β * sixStapleFieldNorm (sp.staples U_bdy)`,
    the full-lattice conditional defect probability at `τ = 0` is strictly `< 26 / 1000`,
    completely independent of total lattice volume `(sp.E_ext, sp.P_ext)` and `U_ext`. -/
theorem su2_lattice_conditional_defect_prob_lt_26_1000
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (h6 : 6 ≤ β * sixStapleFieldNorm (sp.staples U_bdy)) :
    su2LatticeCondDefectProb sp β U_bdy U_ext
        (sixStapleSum_ne_zero_of_six_le h6) μH 0 < (26 / 1000 : ℝ) := by
  rw [su2_lattice_conditional_defect_prob_eq_six_staple]
  exact su2_physical_six_staple_defect_prob_lt_26_1000 μH hLaw β (sp.staples U_bdy) h6

-- ============================================================================
-- Section 4: Arbitrary-Switching Good/Bad Lyapunov Contraction Corollary
-- ============================================================================

/-- 2-state Good/Bad Lyapunov step matrix driven by good-state contraction `γ_G`,
    bad-state amplification `γ_B`, and physical conditional defect probability `p`:
    row `0` (Good) = `[γ_G, p]`, row `1` (Bad) = `[γ_B, γ_B * p]`. -/
def gbStepMatrix (γ_G γ_B p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![γ_G, p; γ_B, γ_B * p]

/-- **General Arbitrary-Switching Physical Good/Bad Contraction:**
    For any arbitrary sequence of physical 6-staple configurations `S : ℕ → Fin 6 → SU2`
    satisfying `6 ≤ β * sixStapleFieldNorm (S t)` at every step `t`, let `p t` be the
    exact physical conditional defect probability `su2CondDefectProb β (S t) _ μH 0`.
    If positive Lyapunov weights `(w_G, w_B)` and contraction rate `ρ ≥ 0` satisfy the
    two algebraic inequalities with `26 / 1000`:
    `γ_G * w_G + (26 / 1000) * w_B ≤ ρ * w_G` and
    `γ_B * w_G + γ_B * (26 / 1000) * w_B ≤ ρ * w_B`,
    then the arbitrary product `matProd As k` contracts by `ρ ^ k` in `weightedLinfNorm ![w_G, w_B]`. -/
theorem su2_physical_gb_arbitrary_switching_contraction
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : ℕ → Fin 6 → SU2)
    (h6 : ∀ t : ℕ, 6 ≤ β * sixStapleFieldNorm (S t))
    {γ_G γ_B w_G w_B ρ : ℝ}
    (hγG : 0 ≤ γ_G) (hγB : 0 ≤ γ_B) (hwG : 0 < w_G) (hwB : 0 < w_B) (hρ : 0 ≤ ρ)
    (hrowG : γ_G * w_G + (26 / 1000 : ℝ) * w_B ≤ ρ * w_G)
    (hrowB : γ_B * w_G + γ_B * (26 / 1000 : ℝ) * w_B ≤ ρ * w_B)
    (k : ℕ) (v : Fin 2 → ℝ) :
    let As : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      gbStepMatrix γ_G γ_B
        (su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0)
    weightedLinfNorm ![w_G, w_B] ((matProd As k).mulVec v) ≤
      ρ ^ k * weightedLinfNorm ![w_G, w_B] v := by
  intro As
  have hp_nn : ∀ t : ℕ,
      0 ≤ su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 :=
    fun t => su2CondDefectProb_nonneg μH hLaw β (S t) _ 0 ⟨by norm_num, by norm_num⟩
  have hp_lt : ∀ t : ℕ,
      su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 <
        (26 / 1000 : ℝ) :=
    fun t => su2_physical_six_staple_defect_prob_lt_26_1000 μH hLaw β (S t) (h6 t)
  refine arbitrary_switching_lyapunov_contraction As ?_ ?_ hρ ?_ k v
  · intro t i j
    fin_cases i <;> fin_cases j <;> simp [As, gbStepMatrix]
    · exact hγG
    · exact hp_nn t
    · exact hγB
    · exact mul_nonneg hγB (hp_nn t)
  · intro i
    fin_cases i <;> simpa using ‹_›
  · intro t i
    have hpt := (hp_lt t).le
    fin_cases i
    · simp [As, gbStepMatrix, Fin.sum_univ_two]
      nlinarith
    · simp [As, gbStepMatrix, Fin.sum_univ_two]
      have hmul :
          γ_B * su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 * w_B ≤
            γ_B * (26 / 1000 : ℝ) * w_B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpt hγB) hwB.le
      linarith

/-- **Headline Theorem 7 (`su2_physical_gb_concrete_contraction`):**
    Concrete Good/Bad arbitrary-switching Lyapunov contraction witness driven by the
    proved `< 26 / 1000` physical `SU(2)` conditional defect bound:
    with good-region contraction `γ_G = 3 / 4`, bad-region amplification `γ_B = 3`,
    and common Lyapunov weight `w = ![1, 4]`, ANY arbitrary sequence of physical
    6-staple configurations with `6 ≤ β * sixStapleFieldNorm (S t)` contracts uniformly
    at rate `ρ = 9 / 10 < 1`:
    `‖(matProd As k).mulVec v‖ ≤ 4 * (9 / 10)^k * ‖v‖`. -/
theorem su2_physical_gb_concrete_contraction
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : ℕ → Fin 6 → SU2)
    (h6 : ∀ t : ℕ, 6 ≤ β * sixStapleFieldNorm (S t))
    (k : ℕ) (v : Fin 2 → ℝ) :
    let As : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      gbStepMatrix (3 / 4 : ℝ) (3 : ℝ)
        (su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0)
    ‖(matProd As k).mulVec v‖ ≤ 4 * ((9 : ℝ) / 10) ^ k * ‖v‖ := by
  intro As
  have hp_nn : ∀ t : ℕ,
      0 ≤ su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 :=
    fun t => su2CondDefectProb_nonneg μH hLaw β (S t) _ 0 ⟨by norm_num, by norm_num⟩
  have hp_lt : ∀ t : ℕ,
      su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 <
        (26 / 1000 : ℝ) :=
    fun t => su2_physical_six_staple_defect_prob_lt_26_1000 μH hLaw β (S t) (h6 t)
  have hbd := arbitrary_switching_unweighted_bound As
    (w := ![(1 : ℝ), 4]) (w_min := 1) (w_max := 4) (ρ := (9 : ℝ) / 10)
    (by
      intro t i j
      fin_cases i <;> fin_cases j <;> simp [As, gbStepMatrix] <;> first | exact hp_nn t | norm_num)
    (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num)
    (by norm_num)
    (by
      intro t i
      have hpt := (hp_lt t).le
      fin_cases i
      · simp [As, gbStepMatrix, Fin.sum_univ_two]
        linarith
      · simp [As, gbStepMatrix, Fin.sum_univ_two]
        linarith)
    k v
  simpa using hbd

/-- **Asymptotic Decay Corollary (`su2_physical_gb_concrete_tendsto_zero`):**
    Under the hypotheses of `su2_physical_gb_concrete_contraction`,
    `weightedLinfNorm ![1, 4] ((matProd As k).mulVec v) → 0` as `k → ∞`. -/
theorem su2_physical_gb_concrete_tendsto_zero
    (μH : Measure SU2) [IsFiniteMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : ℕ → Fin 6 → SU2)
    (h6 : ∀ t : ℕ, 6 ≤ β * sixStapleFieldNorm (S t))
    (v : Fin 2 → ℝ) :
    let As : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      gbStepMatrix (3 / 4 : ℝ) (3 : ℝ)
        (su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0)
    Filter.Tendsto (fun k => weightedLinfNorm ![(1 : ℝ), 4] ((matProd As k).mulVec v))
      Filter.atTop (nhds 0) := by
  intro As
  have hp_nn : ∀ t : ℕ,
      0 ≤ su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 :=
    fun t => su2CondDefectProb_nonneg μH hLaw β (S t) _ 0 ⟨by norm_num, by norm_num⟩
  have hp_lt : ∀ t : ℕ,
      su2CondDefectProb β (S t) (sixStapleSum_ne_zero_of_six_le (h6 t)) μH 0 <
        (26 / 1000 : ℝ) :=
    fun t => su2_physical_six_staple_defect_prob_lt_26_1000 μH hLaw β (S t) (h6 t)
  exact arbitrary_switching_tendsto_zero As (w := ![(1 : ℝ), 4]) (ρ := (9 : ℝ) / 10)
    (by
      intro t i j
      fin_cases i <;> fin_cases j <;> simp [As, gbStepMatrix] <;> first | exact hp_nn t | norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by norm_num)
    (by norm_num)
    (by
      intro t i
      have hpt := (hp_lt t).le
      fin_cases i
      · simp [As, gbStepMatrix, Fin.sum_univ_two]
        linarith
      · simp [As, gbStepMatrix, Fin.sum_univ_two]
        linarith)
    v

end

end MathIR.YM.SU2PhysicalWeakStapleBound

#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.s3_defect_prob_antitone_in_z
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.s3_defect_prob_strictAnti_in_z
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.s3_defect_prob_zero_lt_exact_of_ge_six
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.s3_defect_prob_zero_lt_26_1000_of_ge_six
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_tilted_defect_integral_eq_s3DefectMass
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2CondDefectProb_eq_s3_ratio
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_physical_six_staple_defect_prob_lt_exact
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_physical_six_staple_defect_prob_lt_26_1000
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_lattice_conditional_defect_prob_eq_six_staple
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_lattice_conditional_defect_prob_lt_26_1000
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_physical_gb_arbitrary_switching_contraction
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_physical_gb_concrete_contraction
#print axioms MathIR.YM.SU2PhysicalWeakStapleBound.su2_physical_gb_concrete_tendsto_zero
