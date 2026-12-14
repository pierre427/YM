/-
  MathIR/YM/ContinuumBernsteinWidderSpectralBridge.lean
  -----------------------------------------------------
  Priority F — Constructive Hausdorff–Bernstein–Widder Spectral Measure Approximation,
  Hausdorff Moment Uniqueness, and Continuum OS Spectral-Gap Bridge.

  Builds directly on:
    - `MathIR.YM.OSContinuousSemigroupAndTightnessBridge` (`laplaceCorr`,
      `ae_nonneg_of_support_nonneg`, `integrable_exp_neg_mul`),
    - `MathIR.YM.ContinuumOSSubsequenceAndMassGapReconstruction`
      (`continuum_os_hilbert_mass_gap_reconstruction`),
    - `MathIR.YM.ContinuumOSHamiltonianAndSpectralGapBridge` (`vacMass`, `osVacuum`,
      `osSemigroup`, `osHamiltonianForm`, `osHamiltonianFormDomain`,
      `continuum_semigroup_and_hamiltonian_mass_gap`,
      `laplace_exp_decay_nat_implies_spectral_gap`).

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Discrete Forward-Difference Operators & Complete Monotonicity:
       - `cmDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ` (`cmDiff 0 a n := a n`,
         `cmDiff (k + 1) a n := cmDiff k a n - cmDiff k a (n + 1)`).
       - `IsCompletelyMonotone (a : ℕ → ℝ) : Prop := ∀ k n : ℕ, 0 ≤ cmDiff k a n`.
       - Exact binomial-inversion / Pascal identity (`cmDiff_sum_choose`):
         `∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + m) = a m`
         for every `a : ℕ → ℝ` and every `N m : ℕ`.
       - `isCompletelyMonotone_moment_Icc`: every moment sequence `n ↦ ∫ x, x ^ n ∂μ`
         of a finite Borel measure `μ` supported on `[0, 1]` is completely monotone.
       - `isCompletelyMonotone_laplaceCorr`: every discrete Laplace–Stieltjes sequence
         `n ↦ laplaceCorr ν (n : ℝ)` of a finite Borel measure `ν` supported on `[0, ∞)`
         is completely monotone.
    2. Constructive Hausdorff–Bernstein Empirical Spectral Measures `μ_N` on `[0, 1]`
       & Quantitative Moment Convergence:
       - `bernsteinWeight a N k := (N.choose k : ℝ) * cmDiff (N - k) a k` and
         `bernsteinMeasure a N := ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (bernsteinWeight a N k) • Measure.dirac ((k : ℝ) / (N : ℝ))`.
       - `bernsteinWeight_nonneg`, `bernsteinWeight_sum_eq`, `bernsteinMeasure_isFiniteMeasure`,
         `bernsteinMeasure_support_Icc`, `integral_bernsteinMeasure`.
       - Exact falling-factorial moment identity (`bernstein_falling_moment_eq`):
         for all `m ≤ N`,
         `∑ k ∈ Finset.range (N + 1), ((k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) * bernsteinWeight a N k = a m`.
       - Explicit quantitative uniform moment-error bound (`bernstein_moment_error_le`):
         for any completely monotone `a` and `m < N`,
         `|∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * bernsteinWeight a N k - a m| ≤ ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * a 0`.
       - `bernstein_moment_tendsto` and `integral_pow_bernsteinMeasure_tendsto`:
         for every `m : ℕ`, `∫ x, x ^ m ∂(bernsteinMeasure a N) → a m` as `N → ∞`.
    3. Hausdorff Spectral Uniqueness (via Stone–Weierstrass on `[0, 1]`) & Continuum OS Bridge:
       - `integral_polynomial_eq_of_moments_eq`: equal power moments on `[0, 1]` imply equal
         integrals against every real polynomial `p : Polynomial ℝ`.
       - `integral_continuousOn_eq_of_moments_eq`: via Weierstrass polynomial approximation
         (`exists_polynomial_near_of_continuousOn`), equal power moments on `[0, 1]` imply
         `∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂` for every `f` continuous on `[0, 1]`.
       - `laplace_continuous_unique_of_eq_nat` and `laplaceCorr_unique_of_eq_nat`:
         for any two finite Borel measures `ν₁, ν₂` supported on `[0, ∞)` agreeing on discrete
         times `∀ n : ℕ, laplaceCorr ν₁ n = laplaceCorr ν₂ n`, their Laplace transforms agree
         on all continuous functions of `exp (-E)` AND at EVERY continuous time `t : ℝ`, `0 ≤ t`
         (`laplaceCorr ν₁ t = laplaceCorr ν₂ t`).
       - `continuum_cm_bernstein_and_mass_gap_bridge`: combines constructive Bernstein spectral
         approximants, Hausdorff uniqueness on continuous Laplace functions and all `t ≥ 0`,
         and `continuum_semigroup_and_hamiltonian_mass_gap` for any completely monotone continuum
         Schwinger function `S_cont` with exponential decay `S_cont t - c ^ 2 ≤ A * exp (-M_phys * t)`.

  `what_it_does_not_establish`:
    - Does NOT prove the Riesz–Markov–Kakutani / Prokhorov weak-* compactness step extracting
      a limiting Radon measure `μ` on `[0, 1]` from the tight sequence `bernsteinMeasure S_cont N`
      (it constructs the explicit finite approximants `bernsteinMeasure S_cont N` with exact
      moment convergence, and proves uniqueness + mass-gap extraction for any limiting spectral
      measure `ν`).
    - Does NOT prove the uniform lattice bounds or complete monotonicity directly from the
      4D `SU(2)` Wilson lattice gauge measure along a continuum trajectory `β(a)`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge
import MathIR.YM.ContinuumOSSubsequenceAndMassGapReconstruction
import MathIR.YM.ContinuumOSHamiltonianAndSpectralGapBridge

open scoped BigOperators RealInnerProductSpace ENNReal Polynomial
open MeasureTheory Filter Topology
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSSubsequenceAndMassGap
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap

namespace MathIR.YM.ContinuumBernsteinWidderSpectralBridge

private theorem integrableOn_mul_exp_neg_Ioc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s M : ℝ) : IntegrableOn (fun E : ℝ => E * Real.exp (-(s * E))) (Set.Ioc 0 M) μ :=
  (((continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
    : Continuous (fun E : ℝ => E * Real.exp (-(s * E)))).continuousOn.integrableOn_compact
    (μ := μ) (isCompact_Icc (a := (0 : ℝ)) (b := M))).mono_set Set.Ioc_subset_Icc_self

/-- A quadratic upper bound on the cumulative low-energy mass costs at
most (6B/s^3) in the first truncated Laplace moment. Only the mass up
to the cutoff is used, and a possible atom at zero is excluded. -/
theorem setIntegral_mul_exp_neg_le_of_quadratic_lower_mass
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B M M₀ s : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hM₀ : M ≤ M₀) (hs : 0 < s)
    (hmass : ∀ u : ℝ, 0 ≤ u → u ≤ M₀ → μ.real (Set.Ioc 0 u) ≤ B * u ^ 2) :
    (∫ E in Set.Ioc 0 M, E * Real.exp (-(s * E)) ∂μ) ≤ 6 * B / s ^ 3 := by
  let ν := μ.restrict (Set.Ioc 0 M)
  let τ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let w (t : ℝ) := s * t * Real.exp (-(s * t))
  let K (E t : ℝ) := (Set.Ioi E).indicator w t
  have hpint (n : ℕ) : Integrable (fun t : ℝ => t ^ n * Real.exp (-(s * t))) τ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := (n : ℝ)) (b := s)
      ((by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg n)) le_rfl hs
    simpa only [τ, IntegrableOn, Real.rpow_natCast, Real.rpow_one, neg_mul] using h
  have hwint : Integrable w τ := by
    simpa only [w, pow_one, ← mul_assoc] using (hpint 1).const_mul s
  have hK : Integrable (Function.uncurry K) (ν.prod τ) := by
    let U : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hU : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
    have hKis : Function.uncurry K = U.indicator (fun p => w p.2) := by
      funext p
      rfl
    rw [hKis]
    exact (hwint.comp_snd ν).indicator hU
  have hleft : Integrable (fun E : ℝ => E * Real.exp (-(s * E))) ν :=
    integrableOn_mul_exp_neg_Ioc s M
  have htail (E : ℝ) (hE : 0 < E) :
      E * Real.exp (-(s * E)) ≤ ∫ t, K E t ∂τ := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Set.Ioi E) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) E
    have heq : (∫ t in Set.Ioi E, Real.exp (-(s * t))) = Real.exp (-(s * E)) / s := by
      simpa only [neg_mul, div_neg, neg_div, neg_neg] using integral_exp_mul_Ioi (neg_neg_of_pos hs) E
    have hweak : IntegrableOn w (Set.Ioi E) :=
      (show IntegrableOn w (Set.Ioi 0) (volume : Measure ℝ) from hwint).mono_set
        (fun _ ht => hE.trans ht)
    change _ ≤ ∫ t, (Set.Ioi E).indicator w t ∂τ
    rw [integral_indicator measurableSet_Ioi]
    change _ ≤ ∫ t, w t ∂(volume.restrict (Set.Ioi 0)).restrict (Set.Ioi E)
    have hrestr : ((volume : Measure ℝ).restrict (Set.Ioi 0)).restrict (Set.Ioi E) =
        volume.restrict (Set.Ioi E) :=
      Measure.restrict_restrict_of_subset (show Set.Ioi E ⊆ Set.Ioi 0 from fun _ ht => hE.trans ht)
    rw [hrestr]
    calc
      E * Real.exp (-(s * E)) = ∫ t in Set.Ioi E, (s * E) * Real.exp (-(s * t)) := by
        rw [integral_const_mul, heq]
        field_simp
      _ ≤ ∫ t in Set.Ioi E, w t := by
        apply setIntegral_mono_on (hexp.const_mul _) hweak measurableSet_Ioi
        intro t ht
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hs.le)
          (Real.exp_pos _).le
  have hlow : (∫ E, E * Real.exp (-(s * E)) ∂ν) ≤ ∫ E, (∫ t, K E t ∂τ) ∂ν := by
    refine integral_mono_ae hleft hK.integral_prod_left ?_
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioc] with E hE
    exact htail E hE.1
  have hstep (t : ℝ) (ht : 0 < t) : ν.real (Set.Iio t) ≤ B * t ^ 2 := by
    by_cases htm : t ≤ M
    · change (μ.restrict (Set.Ioc 0 M)).real (Set.Iio t) ≤ _
      rw [measureReal_restrict_apply measurableSet_Iio]
      exact (measureReal_mono (show Set.Iio t ∩ Set.Ioc 0 M ⊆ Set.Ioc 0 t from
        fun _ hE => ⟨hE.2.1, hE.1.le⟩)).trans (hmass t ht.le (htm.trans hM₀))
    · calc
        ν.real (Set.Iio t) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = μ.real (Set.Ioc 0 M) := measureReal_restrict_apply_univ (Set.Ioc 0 M)
        _ ≤ B * M ^ 2 := hmass M hM hM₀
        _ ≤ B * t ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (le_of_not_ge htm) _) hB
  have hupper : (∫ t, (∫ E, K E t ∂ν) ∂τ) ≤ ∫ t, (B * s) * (t ^ 3 *
      Real.exp (-(s * t))) ∂τ := by
    refine integral_mono_ae hK.integral_prod_right ((hpint 3).const_mul _) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have heq : (fun E => K E t) = (Set.Iio t).indicator (fun _ => w t) := by
      funext E
      rfl
    rw [heq, integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
    calc
      ν.real (Set.Iio t) * w t ≤ (B * t ^ 2) * w t :=
        mul_le_mul_of_nonneg_right (hstep t ht)
          (mul_nonneg (mul_nonneg hs.le (Set.mem_Ioi.mp ht).le) (Real.exp_pos _).le)
      _ = (B * s) * (t ^ 3 * Real.exp (-(s * t))) := by dsimp [w]; ring
  change (∫ E, E * Real.exp (-(s * E)) ∂ν) ≤ _
  refine hlow.trans ((integral_integral_swap hK).le.trans (hupper.trans_eq ?_))
  rw [integral_const_mul]
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := s) (by norm_num) hs
  have hpow3 (t : ℝ) : t ^ ((4 : ℝ) - 1) = t ^ (3 : ℕ) := by
    convert Real.rpow_natCast t 3 using 2
    norm_num
  have hpow4 (t : ℝ) : t ^ (4 : ℝ) = t ^ (4 : ℕ) := by
    convert Real.rpow_natCast t 4 using 2
    norm_num
  simp only [hpow3, hpow4] at hΓ
  have hΓ₄ : Real.Gamma 4 = 6 := by
    norm_num [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [hΓ₄] at hΓ
  change (B * s) * (∫ t in Set.Ioi 0, t ^ 3 * Real.exp (-(s * t))) = _
  rw [hΓ]
  field_simp

#print axioms setIntegral_mul_exp_neg_le_of_quadratic_lower_mass

/-- The same truncated Laplace bound in nonnegative-integral form. -/
theorem setLIntegral_mul_exp_neg_le_of_quadratic_lower_mass
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B M M₀ s : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hM₀ : M ≤ M₀) (hs : 0 < s)
    (hmass : ∀ u : ℝ, 0 ≤ u → u ≤ M₀ → μ (Set.Ioc 0 u) ≤ ENNReal.ofReal (B * u ^ 2)) :
    (∫⁻ E in Set.Ioc 0 M, ENNReal.ofReal (E * Real.exp (-(s * E))) ∂μ) ≤
      ENNReal.ofReal (6 * B / s ^ 3) := by
  have hreal (u : ℝ) (hu : 0 ≤ u) (hu₀ : u ≤ M₀) : μ.real (Set.Ioc 0 u) ≤ B * u ^ 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass u hu hu₀)
    simpa only [measureReal_def, ENNReal.toReal_ofReal (mul_nonneg hB (sq_nonneg u))] using h
  have hnonneg : 0 ≤ᵐ[μ.restrict (Set.Ioc 0 M)] (fun E => E * Real.exp (-(s * E))) := by
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ioc] with E hE
    exact mul_nonneg hE.1.le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_exp_neg_Ioc s M) hnonneg]
  exact ENNReal.ofReal_le_ofReal (setIntegral_mul_exp_neg_le_of_quadratic_lower_mass hB hM hM₀ hs hreal)

#print axioms setLIntegral_mul_exp_neg_le_of_quadratic_lower_mass

-- ============================================================================
-- 1. Discrete Forward-Difference Operators & Complete Monotonicity
-- ============================================================================

section CompleteMonotonicity

/-- Iterated negated forward-difference operator `((-Δ)^k a)(n)`:
    `cmDiff 0 a n = a n`, `cmDiff (k + 1) a n = cmDiff k a n - cmDiff k a (n + 1)`. -/
def cmDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a, n => a n
  | k + 1, a, n => cmDiff k a n - cmDiff k a (n + 1)

@[simp]
lemma cmDiff_zero (a : ℕ → ℝ) (n : ℕ) : cmDiff 0 a n = a n := rfl

@[simp]
lemma cmDiff_succ (k : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    cmDiff (k + 1) a n = cmDiff k a n - cmDiff k a (n + 1) := rfl

/-- A real sequence `a : ℕ → ℝ` is completely monotone (Hausdorff) iff all iterated
    negated forward differences are nonnegative: `∀ k n : ℕ, 0 ≤ cmDiff k a n`. -/
def IsCompletelyMonotone (a : ℕ → ℝ) : Prop :=
  ∀ k n : ℕ, 0 ≤ cmDiff k a n

/-- **Exact Binomial-Inversion / Pascal Identity (`cmDiff_sum_choose`):**
    For ANY sequence `a : ℕ → ℝ` and ANY `N m : ℕ`,
    `∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + m) = a m`. -/
theorem cmDiff_sum_choose (a : ℕ → ℝ) (N m : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + m) = a m := by
  induction N generalizing m with
  | zero =>
    simp
  | succ N ih =>
    have hsplit :
        ∑ k ∈ Finset.range (N + 2), ((N + 1).choose k : ℝ) * cmDiff (N + 1 - k) a (k + m) =
          (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N + 1 - k) a (k + m)) +
          (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + 1 + m)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add]
      have hbody :
          ∑ k ∈ Finset.range (N + 1),
              ((N + 1).choose (k + 1) : ℝ) * cmDiff (N + 1 - (k + 1)) a (k + 1 + m) =
            (∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℝ) * cmDiff (N - k) a (k + 1 + m)) +
            (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + 1 + m)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hch : ((N + 1).choose (k + 1) : ℝ) = (N.choose (k + 1) : ℝ) + (N.choose k : ℝ) := by
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        have hsub : N + 1 - (k + 1) = N - k := Nat.succ_sub_succ N k
        rw [hch, hsub]
        ring
      rw [hbody]
      have hfirst :
          ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N + 1 - k) a (k + m) =
            (∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℝ) * cmDiff (N - k) a (k + 1 + m)) +
              cmDiff (N + 1) a m := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add]
        have htop :
            ∑ k ∈ Finset.range N, (N.choose (k + 1) : ℝ) * cmDiff (N + 1 - (k + 1)) a (k + 1 + m) =
              ∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℝ) * cmDiff (N - k) a (k + 1 + m) := by
          rw [Finset.sum_range_succ]
          have hzero : N.choose (N + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)
          simp only [hzero, Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.succ_sub_succ]
        rw [htop]
      linarith
    rw [hsplit, ← Finset.sum_add_distrib]
    have htele :
        ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * cmDiff (N + 1 - k) a (k + m) +
             (N.choose k : ℝ) * cmDiff (N - k) a (k + 1 + m)) =
          ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * cmDiff (N - k) a (k + m) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : N + 1 - k = (N - k) + 1 := by omega
      have hadd : k + 1 + m = (k + m) + 1 := by omega
      rw [hsub, hadd, cmDiff_succ]
      ring
    rw [htele]
    exact ih m

/-- Support on `[0, 1]` implies `x ∈ [0, 1]` almost everywhere. -/
lemma ae_mem_Icc_of_support_Icc {μ : Measure ℝ} (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  simpa [Set.compl_def] using hsupp

/-- Integrability of `x ↦ x ^ n * (1 - x) ^ k` under any finite measure supported on `[0, 1]`. -/
lemma integrable_pow_mul_one_sub_pow_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (n k : ℕ) :
    Integrable (fun x : ℝ => x ^ n * (1 - x) ^ k) μ := by
  have hcont : Continuous (fun x : ℝ => x ^ n * (1 - x) ^ k) :=
    (continuous_pow n).mul ((continuous_const.sub continuous_id).pow k)
  refine Integrable.of_bound hcont.aestronglyMeasurable (1 : ℝ) ?_
  filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hpow1 : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
  have hpow2 : (1 - x) ^ k ≤ 1 := pow_le_one₀ h1x0 h1x1
  have hnonneg : 0 ≤ x ^ n * (1 - x) ^ k := mul_nonneg (pow_nonneg hx0 n) (pow_nonneg h1x0 k)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  nlinarith [pow_nonneg hx0 n, pow_nonneg h1x0 k]

/-- Exact integral formula for `cmDiff` of a Hausdorff moment sequence on `[0, 1]`. -/
theorem cmDiff_moment_Icc_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (k n : ℕ) :
    cmDiff k (fun m => ∫ x, x ^ m ∂μ) n = ∫ x, x ^ n * (1 - x) ^ k ∂μ := by
  induction k generalizing n with
  | zero =>
    simp
  | succ k ih =>
    rw [cmDiff_succ, ih n, ih (n + 1)]
    rw [← integral_sub (integrable_pow_mul_one_sub_pow_Icc hsupp n k)
      (integrable_pow_mul_one_sub_pow_Icc hsupp (n + 1) k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring

/-- Every moment sequence `n ↦ ∫ x, x ^ n ∂μ` of a finite Borel measure supported on `[0, 1]`
    is completely monotone. -/
theorem isCompletelyMonotone_moment_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsCompletelyMonotone (fun n => ∫ x, x ^ n ∂μ) := by
  intro k n
  rw [cmDiff_moment_Icc_eq hsupp k n]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with x hx
  exact mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) k)

/-- Integrability of `E ↦ (exp (-E)) ^ n * (1 - exp (-E)) ^ k` under any finite measure
    supported on `[0, ∞)`. -/
lemma integrable_exp_neg_pow_mul_one_sub_pow {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) (n k : ℕ) :
    Integrable (fun E : ℝ => (Real.exp (-E)) ^ n * (1 - Real.exp (-E)) ^ k) ν := by
  have hcont : Continuous (fun E : ℝ => (Real.exp (-E)) ^ n * (1 - Real.exp (-E)) ^ k) :=
    ((Real.continuous_exp.comp continuous_neg).pow n).mul
      ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow k)
  refine Integrable.of_bound hcont.aestronglyMeasurable (1 : ℝ) ?_
  filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
  have hexp0 : 0 ≤ Real.exp (-E) := le_of_lt (Real.exp_pos _)
  have hexp1 : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1e0 : 0 ≤ 1 - Real.exp (-E) := sub_nonneg.mpr hexp1
  have h1e1 : 1 - Real.exp (-E) ≤ 1 := by linarith
  have hpow1 : (Real.exp (-E)) ^ n ≤ 1 := pow_le_one₀ hexp0 hexp1
  have hpow2 : (1 - Real.exp (-E)) ^ k ≤ 1 := pow_le_one₀ h1e0 h1e1
  have hnonneg : 0 ≤ (Real.exp (-E)) ^ n * (1 - Real.exp (-E)) ^ k :=
    mul_nonneg (pow_nonneg hexp0 n) (pow_nonneg h1e0 k)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  nlinarith [pow_nonneg hexp0 n, pow_nonneg h1e0 k]

/-- Exact integral formula for `cmDiff` of a discrete Laplace–Stieltjes sequence `laplaceCorr ν n`. -/
theorem cmDiff_laplaceCorr_eq {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) (k n : ℕ) :
    cmDiff k (fun m => laplaceCorr ν (m : ℝ)) n =
      ∫ E, (Real.exp (-E)) ^ n * (1 - Real.exp (-E)) ^ k ∂ν := by
  induction k generalizing n with
  | zero =>
    simp only [cmDiff_zero, pow_zero, mul_one, laplaceCorr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    dsimp only
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  | succ k ih =>
    rw [cmDiff_succ, ih n, ih (n + 1)]
    rw [← integral_sub (integrable_exp_neg_pow_mul_one_sub_pow hsupp n k)
      (integrable_exp_neg_pow_mul_one_sub_pow hsupp (n + 1) k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    ring

/-- **Complete Monotonicity of Discrete Laplace–Stieltjes Correlators
    (`isCompletelyMonotone_laplaceCorr`):**
    For any finite positive Borel measure `ν` on `ℝ` supported on `[0, ∞)` (`ν (Set.Iio 0) = 0`),
    the discrete Euclidean correlator `n ↦ laplaceCorr ν (n : ℝ)` is completely monotone. -/
theorem isCompletelyMonotone_laplaceCorr {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) :
    IsCompletelyMonotone (fun n : ℕ => laplaceCorr ν (n : ℝ)) := by
  intro k n
  rw [cmDiff_laplaceCorr_eq hsupp k n]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
  have hexp0 : 0 ≤ Real.exp (-E) := le_of_lt (Real.exp_pos _)
  have hexp1 : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact mul_nonneg (pow_nonneg hexp0 n) (pow_nonneg (sub_nonneg.mpr hexp1) k)

end CompleteMonotonicity

-- ============================================================================
-- 2. Constructive Hausdorff–Bernstein Spectral Measures & Moment Convergence
-- ============================================================================

section BernsteinApproximation

/-- Explicit Hausdorff–Bernstein weight `w_{N,k}(a) := C(N, k) * cmDiff (N - k) a k`. -/
def bernsteinWeight (a : ℕ → ℝ) (N k : ℕ) : ℝ :=
  (N.choose k : ℝ) * cmDiff (N - k) a k

/-- Explicit finite atomic Borel spectral measure `μ_N` on `[0, 1]` constructed from
    a completely monotone sequence `a : ℕ → ℝ`:
    `μ_N := ∑_{k=0}^N w_{N,k}(a) • δ_{k/N}`. -/
noncomputable def bernsteinMeasure (a : ℕ → ℝ) (N : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ENNReal.ofReal (bernsteinWeight a N k) • Measure.dirac ((k : ℝ) / (N : ℝ))

/-- Nonnegativity of every Bernstein weight for a completely monotone sequence. -/
theorem bernsteinWeight_nonneg {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a) (N k : ℕ) :
    0 ≤ bernsteinWeight a N k := by
  unfold bernsteinWeight
  exact mul_nonneg (Nat.cast_nonneg _) (hcm (N - k) k)

/-- Exact total mass identity: `∑_{k=0}^N bernsteinWeight a N k = a 0`. -/
theorem bernsteinWeight_sum_eq (a : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), bernsteinWeight a N k = a 0 := by
  unfold bernsteinWeight
  simpa using cmDiff_sum_choose a N 0

/-- `bernsteinMeasure a N` is a finite Borel measure on `ℝ` for every `N : ℕ`. -/
instance bernsteinMeasure_isFiniteMeasure (a : ℕ → ℝ) (N : ℕ) :
    IsFiniteMeasure (bernsteinMeasure a N) := by
  refine ⟨?_⟩
  unfold bernsteinMeasure
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun k _ => by
    simp [Measure.smul_apply]

/-- `bernsteinMeasure a N` is supported on `[0, 1]` for every `N : ℕ`. -/
theorem bernsteinMeasure_support_Icc (a : ℕ → ℝ) (N : ℕ) :
    bernsteinMeasure a N (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold bernsteinMeasure
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmem : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
    · by_cases hN : N = 0
      · subst hN; simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        exact (div_le_one hNpos).mpr (Nat.cast_le.mpr hkN)
  simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc.compl, hmem]

/-- Exact evaluation of the Bochner integral against `bernsteinMeasure a N` for any
    measurable function `f : ℝ → ℝ`. -/
theorem integral_bernsteinMeasure {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a) (N : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(bernsteinMeasure a N) =
      ∑ k ∈ Finset.range (N + 1), f ((k : ℝ) / (N : ℝ)) * bernsteinWeight a N k := by
  unfold bernsteinMeasure
  have hint : ∀ k ∈ Finset.range (N + 1),
      Integrable f (ENNReal.ofReal (bernsteinWeight a N k) • Measure.dirac ((k : ℝ) / (N : ℝ))) := by
    intro k _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (bernsteinWeight_nonneg hcm N k), smul_eq_mul, mul_comm]

/-- Combinatorial falling-factorial / binomial identity in `ℕ`:
    for `m ≤ k ≤ N`, `N.choose k * k.descFactorial m = N.descFactorial m * (N - m).choose (k - m)`. -/
private lemma choose_mul_descFactorial_eq (N k m : ℕ) (hmk : m ≤ k) (hkN : k ≤ N) :
    N.choose k * k.descFactorial m = N.descFactorial m * (N - m).choose (k - m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hmk' : m ≤ k := Nat.le_of_succ_le hmk
    have hih := ih hmk'
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hstep :
        (N - m).choose (k - m) * (k - m) = (N - m) * (N - (m + 1)).choose (k - (m + 1)) := by
      have h1 : N - m = (N - (m + 1)) + 1 := by omega
      have h2 : k - m = (k - (m + 1)) + 1 := by omega
      rw [h1, h2]
      have hch := Nat.add_one_mul_choose_eq (N - (m + 1)) (k - (m + 1))
      linarith
    calc
      N.choose k * ((k - m) * k.descFactorial m)
          = (N.choose k * k.descFactorial m) * (k - m) := by ring
      _ = (N.descFactorial m * (N - m).choose (k - m)) * (k - m) := by rw [hih]
      _ = N.descFactorial m * ((N - m).choose (k - m) * (k - m)) := by ring
      _ = N.descFactorial m * ((N - m) * (N - (m + 1)).choose (k - (m + 1))) := by rw [hstep]
      _ = (N - m) * N.descFactorial m * (N - (m + 1)).choose (k - (m + 1)) := by ring

/-- **Exact Falling-Factorial Moment Identity (`bernstein_falling_moment_eq`):**
    For ANY sequence `a : ℕ → ℝ` and ALL `m ≤ N`:
    `∑ k ∈ Finset.range (N + 1), ((k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) * bernsteinWeight a N k = a m`. -/
theorem bernstein_falling_moment_eq (a : ℕ → ℝ) {N m : ℕ} (hmN : m ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        ((k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) * bernsteinWeight a N k = a m := by
  have hNdesc_pos : (0 : ℝ) < (N.descFactorial m : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmN)
  have hNdesc_ne : (N.descFactorial m : ℝ) ≠ 0 := ne_of_gt hNdesc_pos
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) * bernsteinWeight a N k =
        if m ≤ k then ((N - m).choose (k - m) : ℝ) * cmDiff (N - k) a k else 0 := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hmk
    · unfold bernsteinWeight
      have hid : (N.choose k : ℝ) * (k.descFactorial m : ℝ) =
          (N.descFactorial m : ℝ) * ((N - m).choose (k - m) : ℝ) := by
        exact_mod_cast choose_mul_descFactorial_eq N k m hmk hkN
      field_simp [hNdesc_ne]
      calc
        (k.descFactorial m : ℝ) * (N.choose k : ℝ) * cmDiff (N - k) a k
            = ((N.choose k : ℝ) * (k.descFactorial m : ℝ)) * cmDiff (N - k) a k := by ring
        _ = ((N.descFactorial m : ℝ) * ((N - m).choose (k - m) : ℝ)) * cmDiff (N - k) a k := by
              rw [hid]
        _ = (N.descFactorial m : ℝ) * cmDiff (N - k) a k * ((N - m).choose (k - m) : ℝ) := by ring
    · have hlt : k < m := Nat.lt_of_not_ge hmk
      have hzero : k.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      simp [hzero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : N + 1 = m + (N - m + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hlow :
      ∑ k ∈ Finset.range m,
          (if m ≤ k then ((N - m).choose (k - m) : ℝ) * cmDiff (N - k) a k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < m := Finset.mem_range.mp hk
    simp [Nat.not_le_of_lt hlt]
  rw [hlow, zero_add]
  have hhigh :
      ∑ j ∈ Finset.range (N - m + 1),
          (if m ≤ m + j then ((N - m).choose (m + j - m) : ℝ) * cmDiff (N - (m + j)) a (m + j)
           else 0) =
        ∑ j ∈ Finset.range (N - m + 1),
          ((N - m).choose j : ℝ) * cmDiff ((N - m) - j) a (j + m) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : m ≤ m + j := Nat.le_add_right m j
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
    have hsub : N - (m + j) = (N - m) - j := by omega
    have hcomm : m + j = j + m := add_comm m j
    rw [hsub, hcomm]
  rw [hhigh]
  exact cmDiff_sum_choose a (N - m) m

/-- Elementary product-difference telescoping bound on `[0, 1]`:
    if `0 ≤ b i ≤ a i ≤ 1` and `a i - b i ≤ δ` for all `i < m`, then
    `0 ≤ ∏ i < m, a i - ∏ i < m, b i ≤ m * δ`. -/
private lemma prod_sub_prod_le_of_mem_Icc {m : ℕ} {a b : ℕ → ℝ} {δ : ℝ}
    (hb0 : ∀ i < m, 0 ≤ b i)
    (hba : ∀ i < m, b i ≤ a i)
    (ha1 : ∀ i < m, a i ≤ 1)
    (hdiff : ∀ i < m, a i - b i ≤ δ) :
    0 ≤ (∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i) ∧
    (∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i) ≤ (m : ℝ) * δ := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hih := ih (fun i hi => hb0 i (Nat.lt_succ_of_lt hi))
      (fun i hi => hba i (Nat.lt_succ_of_lt hi))
      (fun i hi => ha1 i (Nat.lt_succ_of_lt hi))
      (fun i hi => hdiff i (Nat.lt_succ_of_lt hi))
    have hbm0 : 0 ≤ b m := hb0 m (Nat.lt_succ_self m)
    have hbam : b m ≤ a m := hba m (Nat.lt_succ_self m)
    have ham1 : a m ≤ 1 := ha1 m (Nat.lt_succ_self m)
    have hdiffm : a m - b m ≤ δ := hdiff m (Nat.lt_succ_self m)
    have hPa0 : 0 ≤ ∏ i ∈ Finset.range m, a i :=
      Finset.prod_nonneg fun i hi => le_trans (hb0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        (hba i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hPb0 : 0 ≤ ∏ i ∈ Finset.range m, b i :=
      Finset.prod_nonneg fun i hi => hb0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hPa1 : ∏ i ∈ Finset.range m, a i ≤ 1 :=
      Finset.prod_le_one (fun i hi => le_trans (hb0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
        (hba i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
        (fun i hi => ha1 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hdecomp :
        (∏ i ∈ Finset.range m, a i) * a m - (∏ i ∈ Finset.range m, b i) * b m =
          (∏ i ∈ Finset.range m, a i) * (a m - b m) +
          ((∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i)) * b m := by
      ring
    rw [hdecomp]
    constructor
    · exact add_nonneg (mul_nonneg hPa0 (sub_nonneg.mpr hbam)) (mul_nonneg hih.1 hbm0)
    · have h1 : (∏ i ∈ Finset.range m, a i) * (a m - b m) ≤ δ := by
        have hδ0 : 0 ≤ δ := le_trans (sub_nonneg.mpr hbam) hdiffm
        calc
          (∏ i ∈ Finset.range m, a i) * (a m - b m) ≤ 1 * δ :=
            mul_le_mul hPa1 hdiffm (sub_nonneg.mpr hbam) zero_le_one
          _ = δ := one_mul δ
      have h2 : ((∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i)) * b m ≤ (m : ℝ) * δ := by
        have hbm1 : b m ≤ 1 := le_trans hbam ham1
        calc
          ((∏ i ∈ Finset.range m, a i) - (∏ i ∈ Finset.range m, b i)) * b m
              ≤ ((m : ℝ) * δ) * 1 := mul_le_mul hih.2 hbm1 hbm0 (le_trans hih.1 hih.2)
          _ = (m : ℝ) * δ := mul_one _
      push_cast
      linarith

/-- Product formula for `Nat.descFactorial` in `ℝ`:
    `(k.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((k : ℝ) - (i : ℝ))` whenever `m ≤ k`. -/
private lemma cast_descFactorial_eq_prod {k m : ℕ} (hmk : m ≤ k) :
    (k.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((k : ℝ) - (i : ℝ)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ]
    push_cast
    rw [ih (Nat.le_of_succ_le hmk), Nat.cast_sub (Nat.le_of_succ_le hmk), mul_comm]

/-- Uniform pointwise error bound between `((k : ℝ) / N) ^ m` and
    `(k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)` for ALL `0 ≤ k ≤ N` and `m < N`. -/
theorem pow_sub_descFactorial_ratio_abs_le {N k m : ℕ} (hkN : k ≤ N) (hmN : m < N) :
    |((k : ℝ) / (N : ℝ)) ^ m - (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)| ≤
      (m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmN)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmN)
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    by_cases hmk : m ≤ k
    · have hratio :
          (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ) =
            ∏ i ∈ Finset.range m, (((k : ℝ) - (i : ℝ)) / ((N : ℝ) - (i : ℝ))) := by
        rw [cast_descFactorial_eq_prod hmk, cast_descFactorial_eq_prod (le_of_lt hmN),
          Finset.prod_div_distrib]
      have hpow :
          ((k : ℝ) / (N : ℝ)) ^ m = ∏ _i ∈ Finset.range m, ((k : ℝ) / (N : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hratio, hpow]
      have hbound :=
        prod_sub_prod_le_of_mem_Icc
          (m := m)
          (a := fun _ => (k : ℝ) / (N : ℝ))
          (b := fun i => ((k : ℝ) - (i : ℝ)) / ((N : ℝ) - (i : ℝ)))
          (δ := (m : ℝ) / ((N : ℝ) - (m : ℝ)))
          (fun i hi => by
            have hik : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_of_lt hi) hmk)
            have hiN : (i : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_trans hi hmN)
            exact div_nonneg (sub_nonneg.mpr hik) (le_of_lt (sub_pos.mpr hiN)))
          (fun i hi => by
            have hiN : (0 : ℝ) < (N : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hi hmN))
            rw [div_le_div_iff₀ hiN hNpos]
            have hkN' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
            have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
            nlinarith)
          (fun _ _ => (div_le_one hNpos).mpr (Nat.cast_le.mpr hkN))
          (fun i hi => by
            have hiN : (0 : ℝ) < (N : ℝ) - (i : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (lt_trans hi hmN))
            have hdiff_eq :
                (k : ℝ) / (N : ℝ) - ((k : ℝ) - (i : ℝ)) / ((N : ℝ) - (i : ℝ)) =
                  (i : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) * ((N : ℝ) - (i : ℝ))) := by
              field_simp [ne_of_gt hNpos, ne_of_gt hiN]
              ring
            rw [hdiff_eq, div_le_div_iff₀ (mul_pos hNpos hiN) hNm_pos]
            have hikN : (N : ℝ) - (k : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have him : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_of_lt hi)
            have hNm_le : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) - (i : ℝ) := by linarith
            have h1 : (i : ℝ) * ((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (m : ℝ)) ≤
                (m : ℝ) * (N : ℝ) * ((N : ℝ) - (m : ℝ)) := by
              have hprod : (i : ℝ) * ((N : ℝ) - (k : ℝ)) ≤ (m : ℝ) * (N : ℝ) :=
                mul_le_mul him hikN (sub_nonneg.mpr (Nat.cast_le.mpr hkN)) (Nat.cast_nonneg m)
              exact mul_le_mul_of_nonneg_right hprod (le_of_lt hNm_pos)
            have h2 : (m : ℝ) * (N : ℝ) * ((N : ℝ) - (m : ℝ)) ≤
                (m : ℝ) * ((N : ℝ) * ((N : ℝ) - (i : ℝ))) := by
              have hmn : 0 ≤ (m : ℝ) * (N : ℝ) := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hNpos)
              nlinarith
            linarith)
      rw [abs_of_nonneg hbound.1]
      calc
        (∏ _i ∈ Finset.range m, (k : ℝ) / (N : ℝ)) -
            ∏ i ∈ Finset.range m, ((k : ℝ) - (i : ℝ)) / ((N : ℝ) - (i : ℝ))
            ≤ (m : ℝ) * ((m : ℝ) / ((N : ℝ) - (m : ℝ))) := hbound.2
        _ = (m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ)) := by ring
    · have hlt : k < m := Nat.lt_of_not_ge hmk
      have hzero : k.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [hzero, Nat.cast_zero, zero_div, sub_zero,
        abs_of_nonneg (pow_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) m)]
      have hfrac_le1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hkN)
      have hpow_le : ((k : ℝ) / (N : ℝ)) ^ m ≤ (k : ℝ) / (N : ℝ) := by
        have h1 : ((k : ℝ) / (N : ℝ)) ^ m ≤ ((k : ℝ) / (N : ℝ)) ^ 1 :=
          pow_le_pow_of_le_one (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) hfrac_le1 hm_pos
        simpa using h1
      have hkm : (k : ℝ) / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hlt)) (le_of_lt hNpos)
      have hfinal : (m : ℝ) / (N : ℝ) ≤ (m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ)) := by
        rw [div_le_div_iff₀ hNpos hNm_pos]
        have hm0' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hmle : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hNm_le_N : (N : ℝ) - (m : ℝ) ≤ (N : ℝ) := by linarith
        nlinarith
      linarith

/-- **Explicit Quantitative Bernstein Moment Error Bound (`bernstein_moment_error_le`):**
    For any completely monotone sequence `a : ℕ → ℝ` and any `m < N`:
    `|∑_{k=0}^N (k / N)^m * bernsteinWeight a N k - a m| ≤ (m^2 / (N - m)) * a 0`. -/
theorem bernstein_moment_error_le {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a)
    {N m : ℕ} (hmN : m < N) :
    |∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * bernsteinWeight a N k - a m| ≤
      ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * a 0 := by
  have hfall := bernstein_falling_moment_eq a (le_of_lt hmN)
  have hrew :
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * bernsteinWeight a N k) - a m =
        ∑ k ∈ Finset.range (N + 1),
          (((k : ℝ) / (N : ℝ)) ^ m - (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) *
            bernsteinWeight a N k := by
    rw [← hfall, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew]
  calc
    |∑ k ∈ Finset.range (N + 1),
        (((k : ℝ) / (N : ℝ)) ^ m - (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) *
          bernsteinWeight a N k|
        ≤ ∑ k ∈ Finset.range (N + 1),
            |(((k : ℝ) / (N : ℝ)) ^ m - (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)) *
              bernsteinWeight a N k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (N + 1),
            |((k : ℝ) / (N : ℝ)) ^ m - (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ)| *
              bernsteinWeight a N k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinWeight_nonneg hcm N k)]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
            ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * bernsteinWeight a N k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact mul_le_mul_of_nonneg_right (pow_sub_descFactorial_ratio_abs_le hkN hmN)
            (bernsteinWeight_nonneg hcm N k)
    _ = ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) *
          ∑ k ∈ Finset.range (N + 1), bernsteinWeight a N k := by
          rw [← Finset.mul_sum]
    _ = ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * a 0 := by
          rw [bernsteinWeight_sum_eq]

/-- **Constructive Hausdorff–Bernstein Moment Convergence (`bernstein_moment_tendsto`):**
    For any completely monotone sequence `a : ℕ → ℝ` and every `m : ℕ`,
    `∑_{k=0}^N (k / N)^m * bernsteinWeight a N k → a m` as `N → ∞`. -/
theorem bernstein_moment_tendsto {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a) (m : ℕ) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ((k : ℝ) / (N : ℝ)) ^ m * bernsteinWeight a N k)
      atTop (𝓝 (a m)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound_tendsto :
      Tendsto (fun N : ℕ => ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * a 0) atTop (𝓝 0) := by
    have hsub : Tendsto (fun N : ℕ => (N : ℝ) - (m : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ) - (m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub
    have hmul : Tendsto (fun N : ℕ => ((m : ℝ) ^ 2 * ((N : ℝ) - (m : ℝ))⁻¹) * a 0) atTop (𝓝 0) := by
      simpa using (hinv.const_mul ((m : ℝ) ^ 2)).mul_const (a 0)
    refine hmul.congr fun N => by
      rw [div_eq_mul_inv]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_tendsto
  filter_upwards [Filter.eventually_gt_atTop m] with N hN
  rw [Real.norm_eq_abs]
  exact bernstein_moment_error_le hcm hN

/-- **Integral-Form Hausdorff–Bernstein Moment Convergence
    (`integral_pow_bernsteinMeasure_tendsto`):**
    For any completely monotone sequence `a : ℕ → ℝ` and every `m : ℕ`,
    `Tendsto (fun N => ∫ x, x ^ m ∂(bernsteinMeasure a N)) atTop (𝓝 (a m))`. -/
theorem integral_pow_bernsteinMeasure_tendsto {a : ℕ → ℝ} (hcm : IsCompletelyMonotone a) (m : ℕ) :
    Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure a N)) atTop (𝓝 (a m)) := by
  refine (bernstein_moment_tendsto hcm m).congr fun N => ?_
  exact (integral_bernsteinMeasure hcm N (continuous_pow m).measurable).symm

end BernsteinApproximation

-- ============================================================================
-- 3. Hausdorff Spectral Uniqueness (Stone–Weierstrass) & Continuum OS Bridge
-- ============================================================================

section HausdorffUniquenessAndOSBridge

/-- Integrability of any function continuous on `[0, 1]` under a finite measure supported on `[0, 1]`. -/
lemma integrable_of_continuousOn_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    Integrable f μ := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf_cont
  refine Integrable.of_bound hf_meas C ?_
  filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with x hx
  exact hC x hx

/-- Integrability of every real polynomial under a finite measure supported on `[0, 1]`. -/
lemma integrable_polynomial_eval_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x) μ :=
  integrable_of_continuousOn_Icc hsupp p.continuous.aestronglyMeasurable p.continuous.continuousOn

/-- A specified open spectral interval carries at least the score of its
quadratic filter divided by the filter's maximum. Endpoint atoms contribute
zero, and the maximum is attained at the midpoint. -/
theorem quadratic_moment_score_le_interval_mass {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {a b : ℝ} (hab : a < b) :
    (a + b) * (∫ x, x ∂ν) - (∫ x, x ^ 2 ∂ν) - (a * b) * ν.real Set.univ ≤
      ((b - a) ^ 2 / 4) * ν.real (Set.Ioo a b) := by
  let C := (b - a) ^ 2 / 4
  let p (x : ℝ) := (x - a) * (b - x)
  have hx : Integrable (fun x : ℝ => x) ν :=
    integrable_of_continuousOn_Icc hsupp continuous_id.aestronglyMeasurable continuous_id.continuousOn
  have hx₂ : Integrable (fun x : ℝ => x ^ 2) ν :=
    integrable_of_continuousOn_Icc hsupp (continuous_id.pow 2).aestronglyMeasurable
      (continuous_id.pow 2).continuousOn
  have hcont : Continuous p :=
    (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have hp : Integrable p ν :=
    integrable_of_continuousOn_Icc hsupp hcont.aestronglyMeasurable hcont.continuousOn
  have hminor (x : ℝ) : p x ≤ (Set.Ioo a b).indicator (fun _ => C) x := by
    by_cases hxmem : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hxmem]
      dsimp [p, C]
      nlinarith [sq_nonneg (x - (a + b) / 2)]
    · rw [Set.indicator_of_notMem hxmem]
      rcases le_or_gt x a with hxa | hax
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxa)
          (sub_nonneg.mpr (hxa.trans hab.le))
      · have hbx : b ≤ x := le_of_not_gt fun hxb => hxmem ⟨hax, hxb⟩
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax.le) (sub_nonpos.mpr hbx)
  have hmono := integral_mono hp ((integrable_const C).indicator measurableSet_Ioo) hminor
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm] at hmono
  have hexpand : p = fun x => (a + b) * x - x ^ 2 - a * b := by
    funext x
    dsimp [p]
    ring
  have hsub : (∫ x : ℝ, (a + b) * x - x ^ 2 ∂ν) =
      (∫ x : ℝ, (a + b) * x ∂ν) - ∫ x : ℝ, x ^ 2 ∂ν :=
    integral_sub (hx.const_mul (a + b)) hx₂
  have hsub' : (∫ x : ℝ, (a + b) * x - x ^ 2 - a * b ∂ν) =
      (∫ x : ℝ, (a + b) * x - x ^ 2 ∂ν) - ∫ _x : ℝ, a * b ∂ν :=
    integral_sub ((hx.const_mul (a + b)).sub hx₂) (integrable_const (a * b))
  rw [hexpand, hsub', hsub, integral_const_mul, integral_const, smul_eq_mul] at hmono
  simpa only [C, mul_comm (ν.real Set.univ) (a * b)] using hmono

/-- A certified lower bound on the mass of a specified interval from three
approximate power moments of the same fixed spectral measure. -/
theorem approximate_quadratic_moment_score_le_interval_mass {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {m₀ m₁ m₂ ε₀ ε₁ ε₂ : ℝ}
    (h₀ : |m₀ - ν.real Set.univ| ≤ ε₀)
    (h₁ : |m₁ - ∫ x, x ∂ν| ≤ ε₁)
    (h₂ : |m₂ - ∫ x, x ^ 2 ∂ν| ≤ ε₂) :
    (a + b) * m₁ - m₂ - (a * b) * m₀ -
      ((a + b) * ε₁ + ε₂ + (a * b) * ε₀) ≤
        ((b - a) ^ 2 / 4) * ν.real (Set.Ioo a b) := by
  have hb := ha.trans hab.le
  have hM₀ := mul_le_mul_of_nonneg_left (abs_le.mp h₀).1 (mul_nonneg ha hb)
  have hM₁ := mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (add_nonneg ha hb)
  have hM₂ := (abs_le.mp h₂).1
  linarith only [quadratic_moment_score_le_interval_mass hsupp hab, hM₀, hM₁, hM₂]

#print axioms quadratic_moment_score_le_interval_mass
#print axioms approximate_quadratic_moment_score_le_interval_mass

/-- Interior mass has a uniform positive contribution to the signed
window test when the interval stays clear of both zeroes. -/
theorem interval_mass_mul_le_signed_window_integral {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {a b γ : ℝ}
    (ha : 0 ≤ a) (hγ : γ < a ^ 2) (hb : b < 1) :
    (a ^ 2 - γ) * (1 - b) * ν.real (Set.Ioo a b) ≤
      ∫ x, max 0 ((x ^ 2 - γ) * (1 - x)) ∂ν := by
  let c := (a ^ 2 - γ) * (1 - b)
  let f (x : ℝ) := max 0 ((x ^ 2 - γ) * (1 - x))
  have hf : Continuous f :=
    continuous_const.max (((continuous_id.pow 2).sub continuous_const).mul
      (continuous_const.sub continuous_id))
  have hint := integrable_of_continuousOn_Icc hsupp hf.aestronglyMeasurable hf.continuousOn
  have hpoint (x : ℝ) : (Set.Ioo a b).indicator (fun _ => c) x ≤ f x := by
    by_cases hx : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hx]
      calc
        c ≤ (x ^ 2 - γ) * (1 - x) := by
          have hsq := pow_le_pow_left₀ ha hx.1.le 2
          exact mul_le_mul (sub_le_sub_right hsq γ) (sub_le_sub_left hx.2.le 1)
            (sub_nonneg.mpr hb.le) (sub_nonneg.mpr (hγ.le.trans hsq))
        _ ≤ f x := le_max_right _ _
    · rw [Set.indicator_of_notMem hx]
      exact le_max_left _ _
  have h := integral_mono ((integrable_const c).indicator measurableSet_Ioo) hint hpoint
  rw [integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, mul_comm] at h
  exact h

/-- A positive error-adjusted three-moment score in a strictly interior
interval certifies strictly positive signed excess on the fixed law. -/
theorem signed_window_integral_pos_of_approximate_quadratic_score
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {a b γ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hγ : γ < a ^ 2) (hb : b < 1)
    {m₀ m₁ m₂ ε₀ ε₁ ε₂ : ℝ}
    (h₀ : |m₀ - ν.real Set.univ| ≤ ε₀)
    (h₁ : |m₁ - ∫ x, x ∂ν| ≤ ε₁)
    (h₂ : |m₂ - ∫ x, x ^ 2 ∂ν| ≤ ε₂)
    (hscore : 0 < (a + b) * m₁ - m₂ - (a * b) * m₀ -
      ((a + b) * ε₁ + ε₂ + (a * b) * ε₀)) :
    0 < ∫ x, max 0 ((x ^ 2 - γ) * (1 - x)) ∂ν := by
  have hmassprod := hscore.trans_le
    (approximate_quadratic_moment_score_le_interval_mass hsupp ha hab h₀ h₁ h₂)
  have hmass : 0 < ν.real (Set.Ioo a b) := by
    by_contra! hmass
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hmass)) hmassprod
  have hc := mul_pos (sub_pos.mpr hγ) (sub_pos.mpr hb)
  exact (mul_pos hc hmass).trans_le (interval_mass_mul_le_signed_window_integral hsupp ha hγ hb)

#print axioms interval_mass_mul_le_signed_window_integral
#print axioms signed_window_integral_pos_of_approximate_quadratic_score

private theorem integral_polynomial_eq_sum_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (p : ℝ[X]) :
    (∫ x, p.eval x ∂μ) = ∑ m ∈ p.support, p.coeff m * ∫ x, x ^ m ∂μ := by
  have heval : (fun x : ℝ => p.eval x) =
      fun x => ∑ m ∈ p.support, p.coeff m * x ^ m := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heval, integral_finsetSum]
  · exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
  · intro m _
    have hpow : Integrable (fun x : ℝ => x ^ m) μ := by
      simpa using integrable_pow_mul_one_sub_pow_Icc hsupp m 0
    exact hpow.const_mul _

private theorem abs_integral_sub_polynomial_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (p : ℝ[X]) {δ : ℝ} (hδ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < δ) :
    |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| ≤ δ * μ.real Set.univ := by
  have hint := (integrable_of_continuousOn_Icc hsupp hf_meas hf).sub
    (integrable_polynomial_eval_Icc hsupp p)
  rw [← integral_sub (integrable_of_continuousOn_Icc hsupp hf_meas hf)
    (integrable_polynomial_eval_Icc hsupp p)]
  calc
    |∫ x, (f x - p.eval x) ∂μ| ≤ ∫ x, |f x - p.eval x| ∂μ := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun x => f x - p.eval x))
    _ ≤ ∫ _x, δ ∂μ := by
      refine integral_mono_ae hint.abs (integrable_const _) ?_
      filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with x hx
      rw [abs_sub_comm]
      exact (hδ x hx).le
    _ = δ * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Averaged phase moments determine the average of every continuous test
on the same compact spectral interval. Zeroth-moment integrability is enough
to dominate polynomial approximation across the phases. -/
theorem integral_continuous_eq_phase_average_of_powerMoments
    {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) (μ : Θ → Measure ℝ)
    [∀ θ, IsFiniteMeasure (μ θ)] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hμ : ∀ θ, μ θ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hInt : ∀ n : ℕ, Integrable (fun θ => ∫ x, x ^ n ∂μ θ) P)
    (hMom : ∀ n : ℕ, (∫ x, x ^ n ∂ν) = ∫ θ, (∫ x, x ^ n ∂μ θ) ∂P)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun θ => ∫ x, f x ∂μ θ) P ∧
      (∫ x, f x ∂ν) = ∫ θ, (∫ x, f x ∂μ θ) ∂P := by
  classical
  let mass (θ : Θ) := (μ θ).real Set.univ
  have hmass : Integrable mass P := by
    simpa only [mass, pow_zero, integral_const, smul_eq_mul, mul_one] using hInt 0
  have hPolyPoint (p : ℝ[X]) (θ : Θ) :
      (∫ x, p.eval x ∂μ θ) = ∑ n ∈ p.support, p.coeff n * ∫ x, x ^ n ∂μ θ :=
    integral_polynomial_eq_sum_moments (hμ θ) p
  have hPolyInt (p : ℝ[X]) : Integrable (fun θ => ∫ x, p.eval x ∂μ θ) P := by
    simp_rw [hPolyPoint p]
    exact integrable_finsetSum _ (fun n _ => (hInt n).const_mul _)
  have hPolyAvg (p : ℝ[X]) : (∫ x, p.eval x ∂ν) = ∫ θ, (∫ x, p.eval x ∂μ θ) ∂P := by
    rw [integral_polynomial_eq_sum_moments hν p]
    simp_rw [hPolyPoint p]
    rw [integral_finsetSum _ (fun n _ => (hInt n).const_mul _)]
    exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, hMom]
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hApprox (n : ℕ) : ∃ p : ℝ[X], ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < δ n :=
    exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn (δ n) (hδ n)
  choose p hp using hApprox
  have hError {η : Measure ℝ} [IsFiniteMeasure η] (hη : η (Set.Icc (0 : ℝ) 1)ᶜ = 0)
      (n : ℕ) : |(∫ x, (p n).eval x ∂η) - ∫ x, f x ∂η| ≤ δ n * η.real Set.univ := by
    rw [abs_sub_comm]
    exact abs_integral_sub_polynomial_le hη hf.aestronglyMeasurable hf.continuousOn (p n) (hp n)
  have hLim {η : Measure ℝ} [IsFiniteMeasure η] (hη : η (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
      Tendsto (fun n => ∫ x, (p n).eval x ∂η) atTop (𝓝 (∫ x, f x ∂η)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall ?_) (by simpa using hδlim.mul_const (η.real Set.univ))
    intro n
    simpa only [Real.norm_eq_abs] using hError hη n
  let G (θ : Θ) := ∫ x, f x ∂μ θ
  let A (n : ℕ) (θ : Θ) := ∫ x, (p n).eval x ∂μ θ
  have hAInt (n : ℕ) : Integrable (A n) P := hPolyInt (p n)
  have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) P := (hAInt n).aestronglyMeasurable
  have hAlmostLimit : ∀ᵐ θ ∂P, Tendsto (fun n => A n θ) atTop (𝓝 (G θ)) :=
    ae_of_all _ fun θ => hLim (hμ θ)
  have hErrorMass (n : ℕ) (θ : Θ) : |A n θ - G θ| ≤ mass θ :=
    (hError (hμ θ) n).trans
      (mul_le_of_le_one_left ENNReal.toReal_nonneg (hδ₁ n))
  have hG : Integrable G P := by
    refine ((hAInt 0).abs.add hmass).mono'
      (aestronglyMeasurable_of_tendsto_ae _ hAmeas hAlmostLimit) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs]
    change |G θ| ≤ |A 0 θ| + mass θ
    calc
      |G θ| = |A 0 θ + (G θ - A 0 θ)| := by ring_nf
      _ ≤ |A 0 θ| + |G θ - A 0 θ| := abs_add_le _ _
      _ ≤ |A 0 θ| + mass θ :=
        add_le_add le_rfl (by rw [abs_sub_comm]; exact hErrorMass 0 θ)
  have hOuter : Tendsto (fun n => ∫ θ, A n θ ∂P) atTop (𝓝 (∫ θ, G θ ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun θ => |G θ| + mass θ)
      hAmeas (hG.abs.add hmass) (fun n => ae_of_all _ fun θ => ?_) hAlmostLimit
    rw [Real.norm_eq_abs]
    calc
      |A n θ| = |G θ + (A n θ - G θ)| := by ring_nf
      _ ≤ |G θ| + |A n θ - G θ| := abs_add_le _ _
      _ ≤ |G θ| + mass θ := add_le_add le_rfl (hErrorMass n θ)
  refine ⟨hG, tendsto_nhds_unique (hLim hν) ?_⟩
  exact hOuter.congr (fun n => (hPolyAvg (p n)).symm)

#print axioms integral_continuous_eq_phase_average_of_powerMoments

/-- A single finite family of power moments determines a continuous test
to any requested precision. Each approximating measure may be chosen after
the degree is fixed. This is useful when a finite Wilson cylinder fits a
given horizon, but no single cylinder has all moment readouts. -/
theorem finite_powerMoments_control_integral_Icc {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsuppν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
        (∀ m ≤ K, |(∫ x, x ^ m ∂μ) - ∫ x, x ^ m ∂ν| < δ) →
        |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| < ε := by
  let B := ν.real Set.univ + 1
  have hν₀ : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
  have hB : 0 < B := by dsimp [B]; linarith
  have hνB : ν.real Set.univ ≤ B := by dsimp [B]; linarith
  let a := ε / (4 * B)
  have ha : 0 < a := by positivity
  have haB : a * B = ε / 4 := by
    dsimp [a]
    field_simp
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn a ha
  let C := (∑ m ∈ p.support, |p.coeff m|) + 1
  have hCsum : 0 ≤ ∑ m ∈ p.support, |p.coeff m| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 < C := by dsimp [C]; linarith
  let δ := min 1 (ε / (4 * C))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨p.natDegree, δ, hδ, ?_⟩
  intro μ _ hsuppμ hmom
  have hm₀ := hmom 0 (Nat.zero_le _)
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, abs_lt] at hm₀
  have hμB : μ.real Set.univ ≤ B := by dsimp [B]; linarith [hm₀.2, min_le_left 1 (ε / (4 * C))]
  let I (m : ℕ) := (∫ x, x ^ m ∂μ) - ∫ x, x ^ m ∂ν
  have hPoly : |(∫ x, p.eval x ∂μ) - ∫ x, p.eval x ∂ν| ≤ ε / 4 := by
    rw [integral_polynomial_eq_sum_moments hsuppμ p, integral_polynomial_eq_sum_moments hsuppν p,
      ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    change |∑ m ∈ p.support, p.coeff m * I m| ≤ ε / 4
    calc
      |∑ m ∈ p.support, p.coeff m * I m| ≤
          ∑ m ∈ p.support, |p.coeff m * I m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ p.support, |p.coeff m| * δ := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hmom m (Polynomial.le_natDegree_of_mem_supp m hm)).le (abs_nonneg _)
      _ = (∑ m ∈ p.support, |p.coeff m|) * δ := by rw [Finset.sum_mul]
      _ ≤ C * (ε / (4 * C)) :=
        mul_le_mul (by dsimp [C]; linarith) (min_le_right _ _) hδ.le hC.le
      _ = ε / 4 := by field_simp
  have hμerr := abs_integral_sub_polynomial_le hsuppμ hf.aestronglyMeasurable hf.continuousOn p hp
  have hνerr := abs_integral_sub_polynomial_le hsuppν hf.aestronglyMeasurable hf.continuousOn p hp
  have hμerr' := hμerr.trans (mul_le_mul_of_nonneg_left hμB ha.le)
  have hνerr' := hνerr.trans (mul_le_mul_of_nonneg_left hνB ha.le)
  rw [haB] at hμerr' hνerr'
  calc
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
        |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| +
        |(∫ x, p.eval x ∂μ) - ∫ x, p.eval x ∂ν| +
        |(∫ x, f x ∂ν) - ∫ x, p.eval x ∂ν| := by
      let A := (∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ
      let P := (∫ x, p.eval x ∂μ) - ∫ x, p.eval x ∂ν
      let D := (∫ x, p.eval x ∂ν) - ∫ x, f x ∂ν
      have h : (∫ x, f x ∂μ) - ∫ x, f x ∂ν = A + P + D := by dsimp [A, P, D]; ring
      calc
        |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| = |A + P + D| := congrArg abs h
        _ ≤ |A + P| + |D| := abs_add_le _ _
        _ ≤ |A| + |P| + |D| := add_le_add (abs_add_le A P) le_rfl
        _ = _ := by dsimp [A, P, D]; rw [abs_sub_comm (∫ x, p.eval x ∂ν)]
    _ < ε := by linarith

#print axioms finite_powerMoments_control_integral_Icc

/-- **Polynomial Moment Uniqueness (`integral_polynomial_eq_of_moments_eq`):**
    If two finite Borel measures `μ₁, μ₂` supported on `[0, 1]` have identical power moments
    `∀ m : ℕ, ∫ x, x ^ m ∂μ₁ = ∫ x, x ^ m ∂μ₂`, then `∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂`
    for every real polynomial `p : ℝ[X]`. -/
theorem integral_polynomial_eq_of_moments_eq
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hsupp₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ₁ = ∫ x, x ^ m ∂μ₂) (p : ℝ[X]) :
    ∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂ := by
  rw [integral_polynomial_eq_sum_moments hsupp₁ p,
    integral_polynomial_eq_sum_moments hsupp₂ p]
  exact Finset.sum_congr rfl fun m _ => congrArg (p.coeff m * ·) (hmom m)

/-- **Hausdorff Moment Uniqueness on `C([0, 1])` via Weierstrass Approximation
    (`integral_continuousOn_eq_of_moments_eq`):**
    If two finite Borel measures `μ₁, μ₂` supported on `[0, 1]` have identical power moments
    `∀ m : ℕ, ∫ x, x ^ m ∂μ₁ = ∫ x, x ^ m ∂μ₂`, then `∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂`
    for EVERY measurable function `f : ℝ → ℝ` continuous on `[0, 1]`. -/
theorem integral_continuousOn_eq_of_moments_eq
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hsupp₂ : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ₁ = ∫ x, x ^ m ∂μ₂)
    {f : ℝ → ℝ} (hf₁ : AEStronglyMeasurable f μ₁) (hf₂ : AEStronglyMeasurable f μ₂)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂ := by
  have hint₁ : Integrable f μ₁ := integrable_of_continuousOn_Icc hsupp₁ hf₁ hf_cont
  have hint₂ : Integrable f μ₂ := integrable_of_continuousOn_Icc hsupp₂ hf₂ hf_cont
  let M : ℝ := (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal + 1
  have hMpos : 0 < M := by
    dsimp [M]
    linarith [ENNReal.toReal_nonneg (a := μ₁ Set.univ), ENNReal.toReal_nonneg (a := μ₂ Set.univ)]
  have hdiff_le : ∀ ε : ℝ, 0 < ε → |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤ ε := by
    intro ε hε
    have hδ : 0 < ε / M := div_pos hε hMpos
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf_cont (ε / M) hδ
    have hp_eq : ∫ x, p.eval x ∂μ₁ = ∫ x, p.eval x ∂μ₂ :=
      integral_polynomial_eq_of_moments_eq hsupp₁ hsupp₂ hmom p
    have hbound₁ : |∫ x, f x ∂μ₁ - ∫ x, p.eval x ∂μ₁| ≤ (ε / M) * (μ₁ Set.univ).toReal := by
      rw [← integral_sub hint₁ (integrable_polynomial_eval_Icc hsupp₁ p)]
      calc
        |∫ x, (f x - p.eval x) ∂μ₁|
            ≤ ∫ x, |f x - p.eval x| ∂μ₁ := by
              simpa [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun x => f x - p.eval x))
        _ ≤ ∫ _x, (ε / M) ∂μ₁ := by
              refine integral_mono_ae
                (hint₁.sub (integrable_polynomial_eval_Icc hsupp₁ p)).abs
                (integrable_const _) ?_
              filter_upwards [ae_mem_Icc_of_support_Icc hsupp₁] with x hx
              rw [abs_sub_comm]
              exact le_of_lt (hp x hx)
        _ = (ε / M) * (μ₁ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have hbound₂ : |∫ x, p.eval x ∂μ₂ - ∫ x, f x ∂μ₂| ≤ (ε / M) * (μ₂ Set.univ).toReal := by
      rw [← integral_sub (integrable_polynomial_eval_Icc hsupp₂ p) hint₂]
      calc
        |∫ x, (p.eval x - f x) ∂μ₂|
            ≤ ∫ x, |p.eval x - f x| ∂μ₂ := by
              simpa [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun x => p.eval x - f x))
        _ ≤ ∫ _x, (ε / M) ∂μ₂ := by
              refine integral_mono_ae
                ((integrable_polynomial_eval_Icc hsupp₂ p).sub hint₂).abs
                (integrable_const _) ?_
              filter_upwards [ae_mem_Icc_of_support_Icc hsupp₂] with x hx
              exact le_of_lt (hp x hx)
        _ = (ε / M) * (μ₂ Set.univ).toReal := by
              rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have htri :
        |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| ≤
          |∫ x, f x ∂μ₁ - ∫ x, p.eval x ∂μ₁| + |∫ x, p.eval x ∂μ₂ - ∫ x, f x ∂μ₂| := by
      have hrew :
          ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ =
            (∫ x, f x ∂μ₁ - ∫ x, p.eval x ∂μ₁) + (∫ x, p.eval x ∂μ₂ - ∫ x, f x ∂μ₂) := by
        linarith [hp_eq]
      rw [hrew]
      exact abs_add_le _ _
    have hsum_le : (ε / M) * (μ₁ Set.univ).toReal + (ε / M) * (μ₂ Set.univ).toReal ≤ ε := by
      have hfactor :
          (ε / M) * (μ₁ Set.univ).toReal + (ε / M) * (μ₂ Set.univ).toReal =
            (ε / M) * ((μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal) := by ring
      rw [hfactor]
      have hleM : (μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal ≤ M := by
        dsimp [M]; linarith
      calc
        (ε / M) * ((μ₁ Set.univ).toReal + (μ₂ Set.univ).toReal)
            ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hleM (le_of_lt hδ)
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hMpos)
    linarith
  have hzero : |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| = 0 := by
    by_contra hne
    have hpos : 0 < |∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have hhalf := hdiff_le (|∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂| / 2) (half_pos hpos)
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- Pushforward of a measure `ν` supported on `[0, ∞)` under `E ↦ exp (-E)` is supported on `[0, 1]`. -/
lemma map_exp_neg_support_Icc {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0) :
    (ν.map (fun E : ℝ => Real.exp (-E))) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hg : Measurable (fun E : ℝ => Real.exp (-E)) :=
    (Real.continuous_exp.comp continuous_neg).measurable
  rw [Measure.map_apply hg measurableSet_Icc.compl]
  refine measure_mono_null (fun E hE => ?_) hsupp
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hE
  simp only [Set.mem_Iio]
  rcases hE with hlt0 | hgt1
  · linarith [Real.exp_pos (-E)]
  · have hpos : 0 < -E := Real.one_lt_exp_iff.mp hgt1
    linarith

/-- **Hausdorff Spectral Uniqueness on Continuous Laplace Functions
    (`laplace_continuous_unique_of_eq_nat`):**
    If two finite positive Borel measures `ν₁, ν₂` supported on `[0, ∞)` have identical
    discrete-time Laplace correlators `∀ n : ℕ, laplaceCorr ν₁ (n : ℝ) = laplaceCorr ν₂ (n : ℝ)`,
    then for EVERY continuous function `f : ℝ → ℝ` on `[0, 1]` (measurable on `ℝ`),
    `∫ E, f (Real.exp (-E)) ∂ν₁ = ∫ E, f (Real.exp (-E)) ∂ν₂`. -/
theorem laplace_continuous_unique_of_eq_nat
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hsupp₁ : ν₁ (Set.Iio 0) = 0) (hsupp₂ : ν₂ (Set.Iio 0) = 0)
    (heq : ∀ n : ℕ, laplaceCorr ν₁ (n : ℝ) = laplaceCorr ν₂ (n : ℝ))
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    ∫ E, f (Real.exp (-E)) ∂ν₁ = ∫ E, f (Real.exp (-E)) ∂ν₂ := by
  let g : ℝ → ℝ := fun E => Real.exp (-E)
  have hg_meas : AEMeasurable g ν₁ := (Real.continuous_exp.comp continuous_neg).measurable.aemeasurable
  have hg_meas₂ : AEMeasurable g ν₂ := (Real.continuous_exp.comp continuous_neg).measurable.aemeasurable
  let μ₁ := ν₁.map g
  let μ₂ := ν₂.map g
  have hμ₁_supp : μ₁ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := map_exp_neg_support_Icc hsupp₁
  have hμ₂_supp : μ₂ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := map_exp_neg_support_Icc hsupp₂
  have hmom : ∀ m : ℕ, ∫ x, x ^ m ∂μ₁ = ∫ x, x ^ m ∂μ₂ := by
    intro m
    rw [integral_map hg_meas (continuous_pow m).aestronglyMeasurable,
      integral_map hg_meas₂ (continuous_pow m).aestronglyMeasurable]
    have h1 : ∫ E, g E ^ m ∂ν₁ = laplaceCorr ν₁ (m : ℝ) := by
      unfold laplaceCorr
      refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
      dsimp [g]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h2 : ∫ E, g E ^ m ∂ν₂ = laplaceCorr ν₂ (m : ℝ) := by
      unfold laplaceCorr
      refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
      dsimp [g]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [h1, h2, heq m]
  have hpush :=
    integral_continuousOn_eq_of_moments_eq hμ₁_supp hμ₂_supp hmom
      hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable hf_cont
  rw [integral_map hg_meas hf_meas.aestronglyMeasurable,
    integral_map hg_meas₂ hf_meas.aestronglyMeasurable] at hpush
  exact hpush

/-- **Discrete-to-Continuous Laplace Correlator Uniqueness (`laplaceCorr_unique_of_eq_nat`):**
    If two finite positive Borel measures `ν₁, ν₂` supported on `[0, ∞)` agree at all
    integer Euclidean times `n : ℕ`, then they agree at EVERY continuous Euclidean time
    `t : ℝ` with `0 ≤ t`: `laplaceCorr ν₁ t = laplaceCorr ν₂ t`. -/
theorem laplaceCorr_unique_of_eq_nat
    {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hsupp₁ : ν₁ (Set.Iio 0) = 0) (hsupp₂ : ν₂ (Set.Iio 0) = 0)
    (heq : ∀ n : ℕ, laplaceCorr ν₁ (n : ℝ) = laplaceCorr ν₂ (n : ℝ))
    {t : ℝ} (ht : 0 ≤ t) :
    laplaceCorr ν₁ t = laplaceCorr ν₂ t := by
  let f : ℝ → ℝ := fun x => x ^ t
  have hf_meas : Measurable f := measurable_id.pow_const t
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro x _
    exact (Real.continuousAt_rpow_const x t (Or.inr ht)).continuousWithinAt
  have h := laplace_continuous_unique_of_eq_nat hsupp₁ hsupp₂ heq hf_meas hf_cont
  have h1 : ∫ E, f (Real.exp (-E)) ∂ν₁ = laplaceCorr ν₁ t := by
    unfold laplaceCorr
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    dsimp [f]
    rw [← Real.exp_mul]
    congr 1
    ring
  have h2 : ∫ E, f (Real.exp (-E)) ∂ν₂ = laplaceCorr ν₂ t := by
    unfold laplaceCorr
    refine integral_congr_ae (Filter.Eventually.of_forall fun E => ?_)
    dsimp [f]
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [← h1, ← h2]
  exact h

/-- **Continuum Complete-Monotonicity, Constructive Bernstein Approximants, Uniqueness,
    and Continuous-Time Hamiltonian Mass-Gap Bridge
    (`continuum_cm_bernstein_and_mass_gap_bridge`):**
    Given any completely monotone continuum Schwinger function `S_cont : ℕ → ℝ` with
    vacuum expectation `c : ℝ` and exponential mass-gap decay
    `∀ n : ℕ, S_cont n - c ^ 2 ≤ A * exp (-M_phys * n)` (`M_phys > 0`):
    1. **Constructive Bernstein Spectral Approximants:** For every `m : ℕ`, the explicit
       finite atomic measures `bernsteinMeasure S_cont N` on `[0, 1]` have moments converging
       to `S_cont m`: `Tendsto (fun N => ∫ x, x ^ m ∂(bernsteinMeasure S_cont N)) atTop (𝓝 (S_cont m))`.
    2. **Hausdorff Spectral Uniqueness:** Any two finite Borel spectral measures `ν₁, ν₂`
       on `[0, ∞)` representing `S_cont` on `ℕ` agree on EVERY measurable function continuous
       on `[0, 1]` composed with `E ↦ exp (-E)`, and agree at EVERY continuous Euclidean time
       `t : ℝ`, `0 ≤ t` (`laplaceCorr ν₁ t = laplaceCorr ν₂ t`).
    3. **Continuous-Time Semigroup & Hamiltonian Mass Gap:** Any finite Borel spectral measure
       `ν` on `[0, ∞)` representing `S_cont` (`∀ n : ℕ, S_cont n = laplaceCorr ν n` and
       `c ^ 2 = vacMass ν`) obeys:
       - `ν (Set.Ioo 0 M_phys) = 0`,
       - `∀ f ∈ Ω⊥, ∀ t ≥ 0, ‖osSemigroup ν hsupp t ht f‖ ≤ exp (-M_phys * t) * ‖f‖`,
       - `∀ f ∈ Ω⊥ ∩ D_form(H), M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f`. -/
theorem continuum_cm_bernstein_and_mass_gap_bridge
    (S_cont : ℕ → ℝ) (c A M_phys : ℝ)
    (hcm : IsCompletelyMonotone S_cont)
    (hM : 0 < M_phys)
    (hDecay : ∀ n : ℕ, S_cont n - c ^ 2 ≤ A * Real.exp (-M_phys * (n : ℝ))) :
    (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_cont N)) atTop (𝓝 (S_cont m))) ∧
    (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
      (∀ n : ℕ, S_cont n = laplaceCorr ν₁ (n : ℝ)) →
      (∀ n : ℕ, S_cont n = laplaceCorr ν₂ (n : ℝ)) →
      (∀ (f : ℝ → ℝ), Measurable f → ContinuousOn f (Set.Icc (0 : ℝ) 1) →
        ∫ E, f (Real.exp (-E)) ∂ν₁ = ∫ E, f (Real.exp (-E)) ∂ν₂) ∧
      (∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t)) ∧
    (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
      (∀ n : ℕ, S_cont n = laplaceCorr ν (n : ℝ)) →
      c ^ 2 = vacMass ν →
      ν (Set.Ioo 0 M_phys) = 0 ∧
      (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
        ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_phys * t) * ‖f‖) ∧
      (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
        M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  refine ⟨fun m => integral_pow_bernsteinMeasure_tendsto hcm m, ?_, ?_⟩
  · intro ν₁ ν₂ _ _ hsupp₁ hsupp₂ hRep₁ hRep₂
    have heq : ∀ n : ℕ, laplaceCorr ν₁ (n : ℝ) = laplaceCorr ν₂ (n : ℝ) := fun n =>
      (hRep₁ n).symm.trans (hRep₂ n)
    exact ⟨fun f hf_meas hf_cont => laplace_continuous_unique_of_eq_nat hsupp₁ hsupp₂ heq hf_meas hf_cont,
      fun t ht => laplaceCorr_unique_of_eq_nat hsupp₁ hsupp₂ heq ht⟩
  · intro ν _ hsupp hRep hVac
    have hDecay_nat : ∀ n : ℕ,
        laplaceCorr ν (n : ℝ) - vacMass ν ≤ A * Real.exp (-M_phys * (n : ℝ)) := by
      intro n
      rw [← hRep n, ← hVac]
      exact hDecay n
    have hgap : ν (Set.Ioo 0 M_phys) = 0 :=
      laplace_exp_decay_nat_implies_spectral_gap hsupp hM hDecay_nat
    exact ⟨hgap,
      fun _f hvac _t ht => osSemigroup_norm_le_of_spectral_gap hsupp hgap hvac ht,
      fun _f hvac hdom => osHamiltonianForm_ge_of_spectral_gap hsupp hgap hvac hdom⟩

end HausdorffUniquenessAndOSBridge

end MathIR.YM.ContinuumBernsteinWidderSpectralBridge

-- Axiom audit (confirming only standard Lean axioms: propext, Classical.choice, Quot.sound)
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.cmDiff_sum_choose
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.isCompletelyMonotone_moment_Icc
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.isCompletelyMonotone_laplaceCorr
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.bernsteinWeight_sum_eq
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.bernstein_falling_moment_eq
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.bernstein_moment_error_le
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.bernstein_moment_tendsto
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.integral_pow_bernsteinMeasure_tendsto
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.integral_polynomial_eq_of_moments_eq
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.integral_continuousOn_eq_of_moments_eq
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.laplace_continuous_unique_of_eq_nat
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.laplaceCorr_unique_of_eq_nat
#print axioms MathIR.YM.ContinuumBernsteinWidderSpectralBridge.continuum_cm_bernstein_and_mass_gap_bridge
