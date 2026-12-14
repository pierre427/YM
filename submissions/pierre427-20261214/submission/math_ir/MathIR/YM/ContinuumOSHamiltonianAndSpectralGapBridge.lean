/-
  MathIR/YM/ContinuumOSHamiltonianAndSpectralGapBridge.lean
  ---------------------------------------------------------
  Priority F — Continuous-Time Osterwalder–Schrader Semigroup on `L²(ℝ, ν)`,
  Positive Self-Adjoint Hamiltonian, and Exact Laplace–Hausdorff Spectral Gap Extraction.

  Builds directly on:
    - `MathIR.YM.OSContinuousSemigroupAndTightnessBridge` (`laplaceCorr`, `OSSemigroup`,
      `ae_nonneg_of_support_nonneg`, `integrable_exp_neg_mul`),
    - `MathIR.YM.OSSpectralMeasureAndGeneratorBridge` (`HasOSGenerator`),
    - `MathIR.YM.ContinuumOSSubsequenceAndMassGapReconstruction`
      (`continuum_os_hilbert_mass_gap_reconstruction`).

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Exact Laplace–Hausdorff Spectral Gap Extraction:
       - `vacMass ν := (ν {0}).toReal` and exact excision identity
         `laplaceCorr_sub_vacMass_eq_setIntegral_Ioi`:
         `laplaceCorr ν t - vacMass ν = ∫ E in Set.Ioi 0, exp (-t * E) ∂ν` for `t ≥ 0`.
       - `laplace_exp_decay_nat_implies_spectral_gap` (discrete time `t : ℕ`) and
         `laplace_exp_decay_implies_spectral_gap` (continuous time `t : ℝ`, `t ≥ 0`):
         for ANY finite positive Borel measure `ν` on `ℝ` with `ν (Set.Iio 0) = 0`, if
         `laplaceCorr ν t - vacMass ν ≤ A * exp (-M_phys * t)` with `M_phys > 0`,
         then unconditionally `ν (Set.Ioo 0 M_phys) = 0`.
    2. Continuous-Time Self-Adjoint Contraction Semigroup `U(t) = exp(-t H)` on `L²(ℝ, ν)`:
       - `osSemigroup ν hsupp t ht : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν` acting by pointwise
         multiplication `E ↦ exp (-t * E) * f E`, and bundled `osSemigroupPack : OSSemigroup (Lp ℝ 2 ν)`.
       - `osSemigroup_zero`, `osSemigroup_add`, `osSemigroup_symm` (self-adjointness),
         `osSemigroup_nonneg` (positivity), `osSemigroup_norm_le` (contraction).
       - `osSemigroup_strongly_continuous`: strong continuity at `t = 0` via dominated
         convergence (`tendsto_integral_filter_of_dominated_convergence`).
       - `osVacuum ν` (indicator of `{0}` in `Lp ℝ 2 ν`) and `osSemigroup_vacuum_fixed`:
         `osSemigroup ν hsupp t ht (osVacuum ν) = osVacuum ν` for all `t ≥ 0`.
    3. Physical Hamiltonian `H` & Continuous-Time Gap on `Ω⊥` (conditional on the decay hypothesis `hDecay` for an arbitrary finite measure `ν`; no Yang–Mills input):
       - `osHamiltonianForm ν f := ∫ E, E * (f E) ^ 2 ∂ν`, `osHamiltonianApply ν f E := E * f E`,
         positivity `osHamiltonianForm_nonneg`, symmetry `osHamiltonianOp_symm`, and
         exact infinitesimal-generator identification `osHamiltonianOp_hasOSGenerator`.
       - `osSemigroup_norm_le_of_spectral_gap` and `osHamiltonianForm_ge_of_spectral_gap`:
         from `ν (Set.Ioo 0 M_phys) = 0` and `⟪f, osVacuum ν⟫ = 0`, unconditionally derive
         `‖osSemigroup ν hsupp t ht f‖ ≤ exp (-M_phys * t) * ‖f‖` and
         `M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f`.
       - `continuum_semigroup_and_hamiltonian_mass_gap`: combines Laplace–Hausdorff extraction
         with the continuous-time semigroup and Hamiltonian lower bounds on `Ω⊥`.
       - `continuum_subsequence_spectral_measure_mass_gap`: combines
         `continuum_os_hilbert_mass_gap_reconstruction` with Laplace–Hausdorff extraction
         to deduce `ν (Set.Ioo 0 M_phys) = 0`, non-trivial excited spectral weight
         `0 < ν (Set.Ici M_phys)`, and the full continuous-time semigroup + Hamiltonian
         mass gap on `Ω⊥` whenever the continuum limit correlator admits a spectral measure `ν`
         on `[0, ∞)`.

  `what_it_does_not_establish`:
    - Does NOT prove the Bernstein–Widder / Bochner–Hamburger theorem constructing the spectral
      measure `ν` directly from a reflection-positive continuum Schwinger function `S_cont`
      (the spectral representation `∀ t : ℕ, S_cont t = laplaceCorr ν t` is an explicit
      hypothesis in `continuum_subsequence_spectral_measure_mass_gap`).
    - Does NOT prove the uniform lattice bounds (boundedness, reflection positivity, uniform
      mass-gap decay with `M_phys > 0`, or uniform non-escape `η > 0`) for the 4D `SU(2)`
      Wilson lattice gauge measure along a continuum trajectory `β(a)`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge
import MathIR.YM.OSSpectralMeasureAndGeneratorBridge
import MathIR.YM.ContinuumOSSubsequenceAndMassGapReconstruction

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.OSSpectralMeasureAndGenerator
open MathIR.YM.ContinuumOSSubsequenceAndMassGap

namespace MathIR.YM.ContinuumOSHamiltonianAndSpectralGap

-- ============================================================================
-- 1. Exact Laplace–Hausdorff Spectral Gap Extraction
-- ============================================================================

section LaplaceSpectralGap

/-- Vacuum spectral mass `ν({0}).toReal` of a spectral measure `ν` supported on `[0, ∞)`. -/
noncomputable def vacMass (ν : Measure ℝ) : ℝ :=
  (ν ({0} : Set ℝ)).toReal

/-- Exact excision of the vacuum atom `{0}` from the Euclidean Laplace correlator:
    for any finite Borel measure `ν` supported on `[0, ∞)` and any `t ≥ 0`,
    `laplaceCorr ν t - vacMass ν = ∫ E in Set.Ioi 0, exp (-t * E) ∂ν`. -/
theorem laplaceCorr_sub_vacMass_eq_setIntegral_Ioi
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    laplaceCorr ν t - vacMass ν = ∫ E in Set.Ioi (0 : ℝ), Real.exp (-t * E) ∂ν := by
  have hint : Integrable (fun E : ℝ => Real.exp (-t * E)) ν :=
    integrable_exp_neg_mul hsupp ht
  have hcompl : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := Set.compl_Ici
  have hIci_ae : (Set.Ici (0 : ℝ)) =ᵐ[ν] Set.univ := by
    rw [ae_eq_univ, hcompl, hsupp]
  have hfull : laplaceCorr ν t = ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂ν := by
    unfold laplaceCorr
    rw [← setIntegral_univ, ← setIntegral_congr_set hIci_ae]
  have hunion : Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi (0 : ℝ) := by
    ext E
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · intro h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact le_of_lt hlt
  have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_singleton_left]
    simp
  have hsplit :
      ∫ E in Set.Ici (0 : ℝ), Real.exp (-t * E) ∂ν =
        (∫ E in ({0} : Set ℝ), Real.exp (-t * E) ∂ν) +
        (∫ E in Set.Ioi (0 : ℝ), Real.exp (-t * E) ∂ν) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hzero : ∫ E in ({0} : Set ℝ), Real.exp (-t * E) ∂ν = vacMass ν := by
    have hcongr : ∫ E in ({0} : Set ℝ), Real.exp (-t * E) ∂ν =
        ∫ _E in ({0} : Set ℝ), (1 : ℝ) ∂ν := by
      refine setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) fun E hE => ?_
      rw [Set.mem_singleton_iff.mp hE]
      simp
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rfl
  rw [hfull, hsplit, hzero]
  ring

/-- **Discrete-Time Laplace–Hausdorff Spectral Gap Extraction:**
    For any finite positive Borel measure `ν` on `ℝ` supported on `[0, ∞)` (`ν (Set.Iio 0) = 0`),
    if there exist `A : ℝ` and `M_phys > 0` such that
    `laplaceCorr ν (n : ℝ) - vacMass ν ≤ A * exp (-M_phys * (n : ℝ))` for all `n : ℕ`,
    then unconditionally `ν (Set.Ioo 0 M_phys) = 0`. -/
theorem laplace_exp_decay_nat_implies_spectral_gap
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {A M_phys : ℝ} (hM : 0 < M_phys)
    (hDecay : ∀ n : ℕ, laplaceCorr ν (n : ℝ) - vacMass ν ≤ A * Real.exp (-M_phys * (n : ℝ))) :
    ν (Set.Ioo 0 M_phys) = 0 := by
  have hIoc_zero : ∀ b : ℝ, 0 < b → b < M_phys → ν (Set.Ioc 0 b) = 0 := by
    intro b hb0 hbM
    have hbound : ∀ n : ℕ, (ν (Set.Ioc 0 b)).toReal ≤ A * Real.exp (-(M_phys - b) * (n : ℝ)) := by
      intro n
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hint : Integrable (fun E : ℝ => Real.exp (-(n : ℝ) * E)) ν :=
        integrable_exp_neg_mul hsupp hn
      have hconst : ∫ _E in Set.Ioc 0 b, Real.exp (-b * (n : ℝ)) ∂ν =
          (ν (Set.Ioc 0 b)).toReal * Real.exp (-b * (n : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      have hmono1 :
          ∫ _E in Set.Ioc 0 b, Real.exp (-b * (n : ℝ)) ∂ν ≤
            ∫ E in Set.Ioc 0 b, Real.exp (-(n : ℝ) * E) ∂ν := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _))
          hint.integrableOn measurableSet_Ioc fun E hE => ?_
        exact Real.exp_le_exp.mpr (by nlinarith [hE.2])
      have hmono2 :
          ∫ E in Set.Ioc 0 b, Real.exp (-(n : ℝ) * E) ∂ν ≤
            ∫ E in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * E) ∂ν := by
        refine setIntegral_mono_set hint.integrableOn ?_ ?_
        · exact Filter.Eventually.of_forall fun E => le_of_lt (Real.exp_pos _)
        · exact Filter.Eventually.of_forall fun E hE => hE.1
      have hstep : (ν (Set.Ioc 0 b)).toReal * Real.exp (-b * (n : ℝ)) ≤
          A * Real.exp (-M_phys * (n : ℝ)) := by
        calc
          (ν (Set.Ioc 0 b)).toReal * Real.exp (-b * (n : ℝ))
              = ∫ _E in Set.Ioc 0 b, Real.exp (-b * (n : ℝ)) ∂ν := hconst.symm
          _ ≤ ∫ E in Set.Ioc 0 b, Real.exp (-(n : ℝ) * E) ∂ν := hmono1
          _ ≤ ∫ E in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * E) ∂ν := hmono2
          _ = laplaceCorr ν (n : ℝ) - vacMass ν :=
                (laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp hn).symm
          _ ≤ A * Real.exp (-M_phys * (n : ℝ)) := hDecay n
      have hpos : 0 < Real.exp (b * (n : ℝ)) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hpos)
      have hlhs : (ν (Set.Ioc 0 b)).toReal * Real.exp (-b * (n : ℝ)) * Real.exp (b * (n : ℝ)) =
          (ν (Set.Ioc 0 b)).toReal := by
        rw [mul_assoc, ← Real.exp_add]
        have : -b * (n : ℝ) + b * (n : ℝ) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      have hrhs : A * Real.exp (-M_phys * (n : ℝ)) * Real.exp (b * (n : ℝ)) =
          A * Real.exp (-(M_phys - b) * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hlhs, hrhs] at hmul
      exact hmul
    have htend : Tendsto (fun n : ℕ => A * Real.exp (-(M_phys - b) * (n : ℝ))) atTop (𝓝 0) := by
      have hpos : 0 < M_phys - b := sub_pos.mpr hbM
      have harg : Tendsto (fun n : ℕ => -(M_phys - b) * (n : ℝ)) atTop atBot := by
        have h1 : Tendsto (fun n : ℕ => (M_phys - b) * (n : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop
        exact (tendsto_neg_atTop_atBot.comp h1).congr fun n => by
          dsimp [Function.comp]
          ring
      have hexp : Tendsto (fun n : ℕ => Real.exp (-(M_phys - b) * (n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa using hexp.const_mul A
    have hle0 : (ν (Set.Ioc 0 b)).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hbound)
    have htoReal0 : (ν (Set.Ioc 0 b)).toReal = 0 :=
      le_antisymm hle0 ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top ν _)
  have hcover : Set.Ioo (0 : ℝ) M_phys = ⋃ n : ℕ, Set.Ioc 0 (M_phys - M_phys / ((n : ℝ) + 2)) := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · rintro ⟨hx0, hxM⟩
      have hdiff : 0 < M_phys - x := sub_pos.mpr hxM
      obtain ⟨n, hn⟩ := exists_nat_gt (M_phys / (M_phys - x))
      refine ⟨n, hx0, ?_⟩
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv : M_phys / ((n : ℝ) + 2) < M_phys - x := by
        rw [div_lt_iff₀ hn2]
        have hlt : M_phys / (M_phys - x) < (n : ℝ) + 2 := by linarith
        have := (div_lt_iff₀ hdiff).mp hlt
        linarith
      linarith
    · rintro ⟨n, hx0, hxb⟩
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < M_phys / ((n : ℝ) + 2) := div_pos hM hn2
      exact ⟨hx0, by linarith⟩
  rw [hcover]
  refine measure_iUnion_null fun n => ?_
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hdiv_pos : 0 < M_phys / ((n : ℝ) + 2) := div_pos hM hn2_pos
  have hdiv_lt : M_phys / ((n : ℝ) + 2) < M_phys := by
    rw [div_lt_iff₀ hn2_pos]
    nlinarith
  exact hIoc_zero (M_phys - M_phys / ((n : ℝ) + 2)) (by linarith) (by linarith)

/-- **Unconditional Laplace–Hausdorff Spectral Gap Extraction (`laplace_exp_decay_implies_spectral_gap`):**
    For any finite positive Borel measure `ν` on `ℝ` supported on `[0, ∞)` (`ν (Set.Iio 0) = 0`),
    if there exist `A ≥ 0` and `M_phys > 0` such that for all `t : ℝ` with `0 ≤ t`,
    `laplaceCorr ν t - vacMass ν ≤ A * Real.exp (-M_phys * t)`,
    then unconditionally `ν (Set.Ioo 0 M_phys) = 0`. -/
theorem laplace_exp_decay_implies_spectral_gap
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {A M_phys : ℝ} (_hA : 0 ≤ A) (hM : 0 < M_phys)
    (hDecay : ∀ t : ℝ, 0 ≤ t → laplaceCorr ν t - vacMass ν ≤ A * Real.exp (-M_phys * t)) :
    ν (Set.Ioo 0 M_phys) = 0 :=
  laplace_exp_decay_nat_implies_spectral_gap hsupp hM (fun n => hDecay (n : ℝ) (Nat.cast_nonneg n))

end LaplaceSpectralGap

-- ============================================================================
-- 2. Continuous-Time Self-Adjoint Contraction Semigroup `U(t) = exp(-t H)` on `L²(ℝ, ν)`
-- ============================================================================

section L2OSSemigroup

private lemma real_inner_eq_mul_comm (x y : ℝ) : ⟪x, y⟫ = y * x := rfl

/-- Pointwise multiplication by `E ↦ exp (-t * E)` preserves `MemLp _ 2 ν` whenever
    `ν` is supported on `[0, ∞)` and `0 ≤ t`. -/
lemma memLp_exp_neg_mul {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    MemLp (fun E : ℝ => Real.exp (-t * E) * f E) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun E : ℝ => Real.exp (-t * E) * f E) ν :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono hmeas ?_
  filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  have hexp : Real.exp (-t * E) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [abs_nonneg (f E)]

/-- Underlying `L²` function for the Euclidean contraction semigroup `U(t) f (E) = exp (-t * E) * f E`. -/
noncomputable def osSemigroupFun (ν : Measure ℝ) (hsupp : ν (Set.Iio 0) = 0)
    (t : ℝ) (ht : 0 ≤ t) (f : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_exp_neg_mul hsupp ht f).toLp (fun E : ℝ => Real.exp (-t * E) * f E)

lemma osSemigroupFun_coeFn {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    (osSemigroupFun ν hsupp t ht f : ℝ → ℝ) =ᵐ[ν] fun E => Real.exp (-t * E) * f E :=
  MemLp.coeFn_toLp (memLp_exp_neg_mul hsupp ht f)

lemma norm_sq_eq_integral_sq {ν : Measure ℝ} (f : Lp ℝ 2 ν) :
    ‖f‖ ^ 2 = ∫ E, (f E) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext E
  rw [real_inner_eq_mul_comm, sq]

lemma integrable_sq_of_Lp {ν : Measure ℝ} (f : Lp ℝ 2 ν) :
    Integrable (fun E : ℝ => (f E) ^ 2) ν := by
  have h := L2.integrable_inner (𝕜 := ℝ) f f
  refine h.congr (Filter.Eventually.of_forall fun E => ?_)
  dsimp only
  rw [real_inner_eq_mul_comm, sq]

lemma osSemigroupFun_norm_le {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    ‖osSemigroupFun ν hsupp t ht f‖ ≤ ‖f‖ := by
  have hsq : ‖osSemigroupFun ν hsupp t ht f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq]
    refine integral_mono_ae (integrable_sq_of_Lp _) (integrable_sq_of_Lp _) ?_
    filter_upwards [osSemigroupFun_coeFn hsupp ht f, ae_nonneg_of_support_nonneg hsupp] with E hEf hE
    rw [hEf, mul_pow]
    have hexp_le : Real.exp (-t * E) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_sq : (Real.exp (-t * E)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-t * E)]
    nlinarith [sq_nonneg (f E)]
  nlinarith [norm_nonneg (osSemigroupFun ν hsupp t ht f), norm_nonneg f]

/-- **Continuous-Time Euclidean Contraction Semigroup `U(t) = exp(-t H)` on `L²(ℝ, ν)`:**
    For any Borel measure `ν` on `ℝ` supported on `[0, ∞)` and any `t ≥ 0`,
    `osSemigroup ν hsupp t ht : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν` is the bounded linear operator
    acting by `(U(t) f)(E) = exp(-t * E) * f(E)`. -/
noncomputable def osSemigroup (ν : Measure ℝ) (hsupp : ν (Set.Iio 0) = 0)
    (t : ℝ) (ht : 0 ≤ t) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := osSemigroupFun ν hsupp t ht
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [osSemigroupFun_coeFn hsupp ht (f + g),
          Lp.coeFn_add (osSemigroupFun ν hsupp t ht f) (osSemigroupFun ν hsupp t ht g),
          osSemigroupFun_coeFn hsupp ht f, osSemigroupFun_coeFn hsupp ht g,
          Lp.coeFn_add f g] with E hfg hadd hf hg hfg_coe
        simp only [Pi.add_apply] at hadd hfg_coe
        rw [hfg, hadd, hf, hg, hfg_coe]
        ring
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [osSemigroupFun_coeFn hsupp ht (c • f),
          Lp.coeFn_smul c (osSemigroupFun ν hsupp t ht f),
          osSemigroupFun_coeFn hsupp ht f, Lp.coeFn_smul c f] with E hcf hsmul hf hcf_coe
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hsmul hcf_coe ⊢
        rw [hcf, hsmul, hf, hcf_coe]
        ring }
    1
    (fun f => by simpa using osSemigroupFun_norm_le hsupp ht f)

lemma osSemigroup_coeFn {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    (osSemigroup ν hsupp t ht f : ℝ → ℝ) =ᵐ[ν] fun E => Real.exp (-t * E) * f E :=
  osSemigroupFun_coeFn hsupp ht f

/-- Identity at `t = 0`: `U(0) f = f`. -/
theorem osSemigroup_zero {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0) (f : Lp ℝ 2 ν) :
    osSemigroup ν hsupp 0 le_rfl f = f := by
  apply Lp.ext
  filter_upwards [osSemigroup_coeFn hsupp le_rfl f] with E hE
  simpa using hE

/-- Semigroup law: `U(s + t) f = U(s) (U(t) f)` for all `s, t ≥ 0`. -/
theorem osSemigroup_add {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    osSemigroup ν hsupp (s + t) (add_nonneg hs ht) f =
      osSemigroup ν hsupp s hs (osSemigroup ν hsupp t ht f) := by
  apply Lp.ext
  filter_upwards [osSemigroup_coeFn hsupp (add_nonneg hs ht) f,
    osSemigroup_coeFn hsupp hs (osSemigroup ν hsupp t ht f),
    osSemigroup_coeFn hsupp ht f] with E hst hs_coe ht_coe
  rw [hst, hs_coe, ht_coe, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Self-adjointness: `⟪U(t) f, g⟫ = ⟪f, U(t) g⟫` for all `t ≥ 0`. -/
theorem osSemigroup_symm {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f g : Lp ℝ 2 ν) :
    ⟪osSemigroup ν hsupp t ht f, g⟫ = ⟪f, osSemigroup ν hsupp t ht g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [osSemigroup_coeFn hsupp ht f, osSemigroup_coeFn hsupp ht g] with E hf hg
  rw [real_inner_eq_mul_comm, real_inner_eq_mul_comm, hf, hg]
  ring

/-- Positivity: `0 ≤ ⟪f, U(t) f⟫` for all `t ≥ 0`. -/
theorem osSemigroup_nonneg {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    0 ≤ ⟪f, osSemigroup ν hsupp t ht f⟫ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [osSemigroup_coeFn hsupp ht f] with E hf
  simp only [Pi.zero_apply]
  rw [real_inner_eq_mul_comm, hf]
  have : Real.exp (-t * E) * f E * f E = Real.exp (-t * E) * (f E) ^ 2 := by ring
  rw [this]
  exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)

/-- Contraction bound: `‖U(t) f‖ ≤ ‖f‖` for all `t ≥ 0`. -/
theorem osSemigroup_norm_le {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ν) :
    ‖osSemigroup ν hsupp t ht f‖ ≤ ‖f‖ :=
  osSemigroupFun_norm_le hsupp ht f

/-- **Strong Continuity at `t = 0` (`osSemigroup_strongly_continuous`):**
    `Tendsto (fun t : ℝ => osSemigroup ν hsupp (max t 0) (le_max_right _ _) f) (𝓝 0) (𝓝 f)`,
    proved via dominated convergence (`tendsto_integral_filter_of_dominated_convergence`). -/
theorem osSemigroup_strongly_continuous {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    (f : Lp ℝ 2 ν) :
    Tendsto (fun t : ℝ => osSemigroup ν hsupp (max t 0) (le_max_right _ _) f) (𝓝 0) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_eq : ∀ t : ℝ,
      ‖osSemigroup ν hsupp (max t 0) (le_max_right _ _) f - f‖ ^ 2 =
        ∫ E, ((Real.exp (-(max t 0) * E) - 1) * f E) ^ 2 ∂ν := by
    intro t
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (osSemigroup ν hsupp (max t 0) (le_max_right _ _) f) f,
      osSemigroup_coeFn hsupp (le_max_right t 0) f] with E hsub hU
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hU]
    ring
  have hsq_tendsto :
      Tendsto (fun t : ℝ => ‖osSemigroup ν hsupp (max t 0) (le_max_right _ _) f - f‖ ^ 2)
        (𝓝 0) (𝓝 0) := by
    simp_rw [hsq_eq]
    have hdom :
        Tendsto (fun t : ℝ => ∫ E, ((Real.exp (-(max t 0) * E) - 1) * f E) ^ 2 ∂ν)
          (𝓝 0) (𝓝 (∫ _E, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun E : ℝ => (f E) ^ 2) ?_ ?_ (integrable_sq_of_Lp f) ?_
      · refine Filter.Eventually.of_forall fun t => ?_
        have hcont : Continuous (fun E : ℝ => Real.exp (-(max t 0) * E) - 1) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
        exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).pow 2
      · refine Filter.Eventually.of_forall fun t => ?_
        filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hexp_pos : 0 < Real.exp (-(max t 0) * E) := Real.exp_pos _
        have hexp_le : Real.exp (-(max t 0) * E) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [le_max_right t 0])
        have hfactor : (Real.exp (-(max t 0) * E) - 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (f E)]
      · refine Filter.Eventually.of_forall fun E => ?_
        have hcont : Continuous (fun t : ℝ => ((Real.exp (-(max t 0) * E) - 1) * f E) ^ 2) := by
          have h1 : Continuous (fun t : ℝ => -(max t 0) * E) :=
            ((continuous_id.max continuous_const).neg).mul continuous_const
          exact (((Real.continuous_exp.comp h1).sub continuous_const).mul continuous_const).pow 2
        simpa using hcont.tendsto 0
    simpa using hdom
  have hsqrt :
      Tendsto (fun t : ℝ => Real.sqrt (‖osSemigroup ν hsupp (max t 0) (le_max_right _ _) f - f‖ ^ 2))
        (𝓝 0) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Packaged `OSSemigroup (Lp ℝ 2 ν)` compatible with `OSContinuousSemigroupAndTightnessBridge`
    and `OSSpectralMeasureAndGeneratorBridge`. -/
noncomputable def osSemigroupPack (ν : Measure ℝ) (hsupp : ν (Set.Iio 0) = 0) :
    OSSemigroup (Lp ℝ 2 ν) where
  T := fun t => osSemigroup ν hsupp (max t 0) (le_max_right _ _)
  T_zero := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.id_apply, max_self]
    exact osSemigroup_zero hsupp f
  T_add := fun s t hs ht => by
    apply ContinuousLinearMap.ext
    intro f
    simp only [ContinuousLinearMap.comp_apply]
    have hst : max (s + t) 0 = s + t := max_eq_left (add_nonneg hs ht)
    have hs' : max s 0 = s := max_eq_left hs
    have ht' : max t 0 = t := max_eq_left ht
    have h1 : osSemigroup ν hsupp (max (s + t) 0) (le_max_right _ _) f =
        osSemigroup ν hsupp (s + t) (add_nonneg hs ht) f := by
      apply Lp.ext
      filter_upwards [osSemigroup_coeFn hsupp (le_max_right (s + t) 0) f,
        osSemigroup_coeFn hsupp (add_nonneg hs ht) f] with E ha hb
      rw [ha, hb, hst]
    have h2 : osSemigroup ν hsupp (max s 0) (le_max_right _ _)
        (osSemigroup ν hsupp (max t 0) (le_max_right _ _) f) =
        osSemigroup ν hsupp s hs (osSemigroup ν hsupp t ht f) := by
      apply Lp.ext
      filter_upwards [osSemigroup_coeFn hsupp (le_max_right s 0) _,
        osSemigroup_coeFn hsupp (le_max_right t 0) f,
        osSemigroup_coeFn hsupp hs _, osSemigroup_coeFn hsupp ht f] with E h1' h2' h3' h4'
      rw [h1', h2', h3', h4', hs', ht']
    rw [h1, h2]
    exact osSemigroup_add hsupp hs ht f
  T_selfAdjoint := fun t _ht f g => osSemigroup_symm hsupp (le_max_right t 0) f g
  T_contraction := fun t _ht f => osSemigroup_norm_le hsupp (le_max_right t 0) f

/-- Vacuum vector `Ω := indicator {0} 1` in `L²(ℝ, ν)` for a finite Borel measure `ν`. -/
noncomputable def osVacuum (ν : Measure ℝ) [IsFiniteMeasure ν] : Lp ℝ 2 ν :=
  indicatorConstLp 2 (measurableSet_singleton (0 : ℝ)) (measure_ne_top ν ({0} : Set ℝ)) (1 : ℝ)

lemma osVacuum_coeFn (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (osVacuum ν : ℝ → ℝ) =ᵐ[ν] ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- **Vacuum Invariance (`osSemigroup_vacuum_fixed`):**
    `U(t) Ω = Ω` for all `t ≥ 0`. -/
theorem osSemigroup_vacuum_fixed {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    osSemigroup ν hsupp t ht (osVacuum ν) = osVacuum ν := by
  apply Lp.ext
  filter_upwards [osSemigroup_coeFn hsupp ht (osVacuum ν), osVacuum_coeFn ν] with E hU hV
  rw [hU, hV]
  by_cases hE : E = 0
  · subst hE
    simp
  · simp [Set.indicator_of_notMem, hE]

/-- Exact vacuum-orthogonality characterization in `L²(ℝ, ν)`:
    `⟪f, Ω⟫ = 0` unconditionally implies `∀ᵐ E ∂ν, E = 0 → f E = 0`. -/
theorem ae_eq_zero_at_zero_of_inner_vacuum_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : Lp ℝ 2 ν} (hvac : ⟪f, osVacuum ν⟫ = 0) :
    ∀ᵐ E ∂ν, E = 0 → f E = 0 := by
  by_cases hν0 : ν ({0} : Set ℝ) = 0
  · rw [ae_iff]
    refine measure_mono_null (fun E hE => ?_) hν0
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hE
    exact hE.1
  · have hinner : ⟪f, osVacuum ν⟫ = f 0 * (ν ({0} : Set ℝ)).toReal := by
      rw [L2.inner_def]
      have hcongr :
          ∫ E, ⟪f E, (osVacuum ν : ℝ → ℝ) E⟫ ∂ν =
            ∫ E, ({0} : Set ℝ).indicator (fun E => f E) E ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [osVacuum_coeFn ν] with E hV
        rw [real_inner_eq_mul_comm, hV]
        by_cases hE : E = 0
        · subst hE; simp
        · simp [Set.indicator_of_notMem, hE]
      rw [hcongr, integral_indicator (measurableSet_singleton (0 : ℝ))]
      have hconst : ∫ E in ({0} : Set ℝ), f E ∂ν = ∫ _E in ({0} : Set ℝ), f 0 ∂ν := by
        refine setIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) fun E hE => ?_
        rw [Set.mem_singleton_iff.mp hE]
      rw [hconst, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    rw [hinner] at hvac
    have htoReal_ne : (ν ({0} : Set ℝ)).toReal ≠ 0 := by
      intro h0
      rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
      · exact hν0 h
      · exact measure_ne_top ν _ h
    have hf0 : f 0 = 0 := (mul_eq_zero.mp hvac).resolve_right htoReal_ne
    refine Filter.Eventually.of_forall fun E hE => ?_
    rw [hE, hf0]

end L2OSSemigroup

-- ============================================================================
-- 3. Physical Hamiltonian `H` & Continuous-Time Gap (conditional on `hDecay`) on `Ω⊥`
-- ============================================================================

section PhysicalHamiltonianAndMassGap

/-- Physical Hamiltonian quadratic form `⟨f, H f⟩ := ∫ E, E * (f E)^2 ∂ν` on `L²(ℝ, ν)`. -/
noncomputable def osHamiltonianForm (ν : Measure ℝ) (f : Lp ℝ 2 ν) : ℝ :=
  ∫ E, E * (f E) ^ 2 ∂ν

/-- Quadratic-form domain of the physical Hamiltonian `H`. -/
def osHamiltonianFormDomain (ν : Measure ℝ) (f : Lp ℝ 2 ν) : Prop :=
  Integrable (fun E : ℝ => E * (f E) ^ 2) ν

/-- Pointwise Hamiltonian action `(H f)(E) := E * f(E)`. -/
noncomputable def osHamiltonianApply (ν : Measure ℝ) (f : Lp ℝ 2 ν) : ℝ → ℝ :=
  fun E => E * f E

/-- Positivity of the physical Hamiltonian quadratic form `⟨f, H f⟩ ≥ 0` on `L²(ℝ, ν)`
    when `ν` is supported on `[0, ∞)`. -/
theorem osHamiltonianForm_nonneg {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    (f : Lp ℝ 2 ν) :
    0 ≤ osHamiltonianForm ν f := by
  unfold osHamiltonianForm
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
  exact mul_nonneg hE (sq_nonneg _)

/-- Operator-domain Hamiltonian action `H f ∈ Lp ℝ 2 ν` whenever `E ↦ E * f E` lies in `L²(ℝ, ν)`. -/
noncomputable def osHamiltonianOp {ν : Measure ℝ} {f : Lp ℝ 2 ν}
    (hf : MemLp (osHamiltonianApply ν f) 2 ν) : Lp ℝ 2 ν :=
  hf.toLp (osHamiltonianApply ν f)

/-- Agreement of the operator inner product `⟪f, H f⟫` with the quadratic form `osHamiltonianForm ν f`. -/
theorem osHamiltonianOp_inner_self {ν : Measure ℝ} {f : Lp ℝ 2 ν}
    (hf : MemLp (osHamiltonianApply ν f) 2 ν) :
    ⟪f, osHamiltonianOp hf⟫ = osHamiltonianForm ν f := by
  rw [L2.inner_def]
  unfold osHamiltonianForm osHamiltonianOp
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf] with E hE
  rw [real_inner_eq_mul_comm, hE]
  unfold osHamiltonianApply
  ring

/-- Symmetry of the physical Hamiltonian `H`: `⟪H f, g⟫ = ⟪f, H g⟫` on `D(H)`. -/
theorem osHamiltonianOp_symm {ν : Measure ℝ} {f g : Lp ℝ 2 ν}
    (hf : MemLp (osHamiltonianApply ν f) 2 ν) (hg : MemLp (osHamiltonianApply ν g) 2 ν) :
    ⟪osHamiltonianOp hf, g⟫ = ⟪f, osHamiltonianOp hg⟫ := by
  rw [L2.inner_def, L2.inner_def]
  unfold osHamiltonianOp
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with E hEf hEg
  rw [real_inner_eq_mul_comm, real_inner_eq_mul_comm, hEf, hEg]
  unfold osHamiltonianApply
  ring

/-- **Infinitesimal Generator Identification (`osHamiltonianOp_hasOSGenerator`):**
    Every `f` in the operator domain `MemLp (E ↦ E * f E) 2 ν` satisfies
    `HasOSGenerator (osSemigroupPack ν hsupp) f (osHamiltonianOp hf)`:
    `t⁻¹ • (f - U(t) f) → H f` in `L²(ℝ, ν)` as `t → 0+`. -/
theorem osHamiltonianOp_hasOSGenerator {ν : Measure ℝ} (hsupp : ν (Set.Iio 0) = 0)
    {f : Lp ℝ 2 ν} (hf : MemLp (osHamiltonianApply ν f) 2 ν) :
    HasOSGenerator (osSemigroupPack ν hsupp) f (osHamiltonianOp hf) := by
  unfold HasOSGenerator
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_eq : ∀ t : ℝ, 0 < t →
      ‖t⁻¹ • (f - (osSemigroupPack ν hsupp).T t f) - osHamiltonianOp hf‖ ^ 2 =
        ∫ E, ((t⁻¹ * (1 - Real.exp (-t * E)) - E) * f E) ^ 2 ∂ν := by
    intro t ht
    rw [norm_sq_eq_integral_sq]
    have hmax : max t 0 = t := max_eq_left (le_of_lt ht)
    refine integral_congr_ae ?_
    filter_upwards [
      Lp.coeFn_sub (t⁻¹ • (f - (osSemigroupPack ν hsupp).T t f)) (osHamiltonianOp hf),
      Lp.coeFn_smul t⁻¹ (f - (osSemigroupPack ν hsupp).T t f),
      Lp.coeFn_sub f ((osSemigroupPack ν hsupp).T t f),
      osSemigroup_coeFn hsupp (le_max_right t 0) f,
      MemLp.coeFn_toLp hf] with E h1 h2 h3 hU hH
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1, h2, h3]
    have hH' : (osHamiltonianOp hf : ℝ → ℝ) E = E * f E := by
      simpa [osHamiltonianOp, osHamiltonianApply] using hH
    have hU' : ((osSemigroupPack ν hsupp).T t f : ℝ → ℝ) E = Real.exp (-t * E) * f E := by
      simpa [osSemigroupPack, hmax] using hU
    rw [hH', hU']
    ring
  have hsq_tendsto :
      Tendsto (fun t : ℝ => ‖t⁻¹ • (f - (osSemigroupPack ν hsupp).T t f) - osHamiltonianOp hf‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hcongr :
        (fun t : ℝ => ‖t⁻¹ • (f - (osSemigroupPack ν hsupp).T t f) - osHamiltonianOp hf‖ ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun t : ℝ => ∫ E, ((t⁻¹ * (1 - Real.exp (-t * E)) - E) * f E) ^ 2 ∂ν) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hsq_eq t ht
    rw [tendsto_congr' hcongr]
    have hdom_int : Integrable (fun E : ℝ => (E * f E) ^ 2) ν := by
      have h := integrable_sq_of_Lp (osHamiltonianOp hf)
      refine h.congr ?_
      filter_upwards [MemLp.coeFn_toLp hf] with E hE
      have hE' : (osHamiltonianOp hf : ℝ → ℝ) E = E * f E := by
        simpa [osHamiltonianOp, osHamiltonianApply] using hE
      rw [hE']
    have hdom :
        Tendsto (fun t : ℝ => ∫ E, ((t⁻¹ * (1 - Real.exp (-t * E)) - E) * f E) ^ 2 ∂ν)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ _E, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun E : ℝ => (E * f E) ^ 2) ?_ ?_ hdom_int ?_
      · filter_upwards [self_mem_nhdsWithin] with t _ht
        have hcont : Continuous (fun E : ℝ => t⁻¹ * (1 - Real.exp (-t * E)) - E) :=
          (continuous_const.mul (continuous_const.sub
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).sub continuous_id
        exact (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).pow 2
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_pos : 0 < t := ht
        filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow]
        have h1 : 1 - Real.exp (-t * E) ≤ t * E := by
          have h := Real.add_one_le_exp (-t * E)
          linarith
        have h2 : 0 ≤ 1 - Real.exp (-t * E) := by
          have h := Real.exp_le_one_iff.mpr (by nlinarith : -t * E ≤ 0)
          linarith
        have hlow : 0 ≤ t⁻¹ * (1 - Real.exp (-t * E)) :=
          mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) h2
        have hhigh : t⁻¹ * (1 - Real.exp (-t * E)) ≤ E := by
          calc
            t⁻¹ * (1 - Real.exp (-t * E)) ≤ t⁻¹ * (t * E) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt ht_pos))
            _ = E := by field_simp
        have hdiff_sq : (t⁻¹ * (1 - Real.exp (-t * E)) - E) ^ 2 ≤ E ^ 2 := by nlinarith
        nlinarith [sq_nonneg (f E)]
      · refine Filter.Eventually.of_forall fun E => ?_
        have hslope : Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-t * E)))
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 E) := by
          have hderiv : HasDerivAt (fun t : ℝ => Real.exp (-t * E)) (-E) 0 := by
            have hlin : HasDerivAt (fun t : ℝ => -t * E) (-E) 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const E
            simpa using hlin.exp
          rw [hasDerivAt_iff_tendsto_slope] at hderiv
          have hwithin : Tendsto (slope (fun t : ℝ => Real.exp (-t * E)) 0)
              (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-E)) :=
            hderiv.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
          have hneg := hwithin.neg
          simp only [neg_neg] at hneg
          refine hneg.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _ht
          simp only [slope_def_field, sub_zero, neg_zero, zero_mul, Real.exp_zero, div_eq_inv_mul]
          ring
        have hsub : Tendsto (fun t : ℝ => (t⁻¹ * (1 - Real.exp (-t * E)) - E) * f E)
            (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((E - E) * f E)) :=
          (hslope.sub tendsto_const_nhds).mul_const (f E)
        simpa using hsub.pow 2
    simpa using hdom
  have hsqrt :
      Tendsto (fun t : ℝ =>
          Real.sqrt (‖t⁻¹ • (f - (osSemigroupPack ν hsupp).T t f) - osHamiltonianOp hf‖ ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- A.e. spectral support dichotomy on `Ω⊥` under a spectral gap `ν (Set.Ioo 0 M_phys) = 0`:
    for a.e. `E ∂ν`, either `f E = 0` or `M_phys ≤ E`. -/
lemma ae_zero_or_ge_of_spectral_gap {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {M_phys : ℝ} (hgap : ν (Set.Ioo 0 M_phys) = 0)
    {f : Lp ℝ 2 ν} (hvac : ⟪f, osVacuum ν⟫ = 0) :
    ∀ᵐ E ∂ν, f E = 0 ∨ M_phys ≤ E := by
  have hnot_Ioo : ∀ᵐ E ∂ν, E ∉ Set.Ioo (0 : ℝ) M_phys := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ (a ∉ Set.Ioo (0 : ℝ) M_phys)} = Set.Ioo (0 : ℝ) M_phys := by
      ext a; simp
    rw [hset, hgap]
  filter_upwards [ae_nonneg_of_support_nonneg hsupp, hnot_Ioo,
    ae_eq_zero_at_zero_of_inner_vacuum_eq_zero hvac] with E hE0 hEgap hEvac
  rcases eq_or_lt_of_le hE0 with rfl | hpos
  · exact Or.inl (hEvac rfl)
  · refine Or.inr ?_
    by_contra hlt
    exact hEgap ⟨hpos, lt_of_not_ge hlt⟩

/-- Continuous-time exponential contraction on `Ω⊥` directly from a spectral gap
    `ν (Set.Ioo 0 M_phys) = 0`. -/
theorem osSemigroup_norm_le_of_spectral_gap {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {M_phys : ℝ} (hgap : ν (Set.Ioo 0 M_phys) = 0)
    {f : Lp ℝ 2 ν} (hvac : ⟪f, osVacuum ν⟫ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_phys * t) * ‖f‖ := by
  have hsq : ‖osSemigroup ν hsupp t ht f‖ ^ 2 ≤ (Real.exp (-M_phys * t) * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_integral_sq, norm_sq_eq_integral_sq, ← integral_const_mul]
    refine integral_mono_ae (integrable_sq_of_Lp _)
      ((integrable_sq_of_Lp f).const_mul _) ?_
    filter_upwards [osSemigroup_coeFn hsupp ht f,
      ae_zero_or_ge_of_spectral_gap hsupp hgap hvac] with E hU hE
    rw [hU, mul_pow]
    rcases hE with hf0 | hEM
    · simp [hf0]
    · have hexp_le : Real.exp (-t * E) ≤ Real.exp (-M_phys * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp_sq : (Real.exp (-t * E)) ^ 2 ≤ (Real.exp (-M_phys * t)) ^ 2 := by
        nlinarith [Real.exp_pos (-t * E), Real.exp_pos (-M_phys * t)]
      exact mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg (f E))
  nlinarith [norm_nonneg (osSemigroup ν hsupp t ht f),
    mul_nonneg (le_of_lt (Real.exp_pos (-M_phys * t))) (norm_nonneg f)]

/-- Physical Hamiltonian quadratic-form mass gap `M_phys * ‖f‖ ^ 2 ≤ ⟨f, H f⟩` on `Ω⊥`
    directly from a spectral gap `ν (Set.Ioo 0 M_phys) = 0`. -/
theorem osHamiltonianForm_ge_of_spectral_gap {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {M_phys : ℝ} (hgap : ν (Set.Ioo 0 M_phys) = 0)
    {f : Lp ℝ 2 ν} (hvac : ⟪f, osVacuum ν⟫ = 0) (hdom : osHamiltonianFormDomain ν f) :
    M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f := by
  rw [norm_sq_eq_integral_sq, ← integral_const_mul]
  unfold osHamiltonianForm
  refine integral_mono_ae ((integrable_sq_of_Lp f).const_mul M_phys) hdom ?_
  filter_upwards [ae_zero_or_ge_of_spectral_gap hsupp hgap hvac] with E hE
  rcases hE with hf0 | hEM
  · simp [hf0]
  · exact mul_le_mul_of_nonneg_right hEM (sq_nonneg (f E))

/-- **Continuous-Time Gap (conditional on `hDecay`; `ν` arbitrary) & Hamiltonian Spectral Lower Bound
    (`continuum_semigroup_and_hamiltonian_mass_gap`):**
    For any finite positive Borel measure `ν` on `ℝ` supported on `[0, ∞)` (`ν (Set.Iio 0) = 0`)
    satisfying the Laplace–Hausdorff decay bound
    `∀ t ≥ 0, laplaceCorr ν t - vacMass ν ≤ A * exp (-M_phys * t)` (`A ≥ 0`, `M_phys > 0`):
    1. Spectral gap: `ν (Set.Ioo 0 M_phys) = 0`.
    2. For every `f : Lp ℝ 2 ν` orthogonal to `osVacuum ν` (`⟪f, osVacuum ν⟫ = 0`) and every `t ≥ 0`:
       `‖osSemigroup ν hsupp t ht f‖ ≤ exp (-M_phys * t) * ‖f‖`.
    3. For every `f : Lp ℝ 2 ν` orthogonal to `osVacuum ν` with `Integrable (fun E => E * (f E)^2) ν`:
       `M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f`. -/
theorem continuum_semigroup_and_hamiltonian_mass_gap
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {A M_phys : ℝ} (hA : 0 ≤ A) (hM : 0 < M_phys)
    (hDecay : ∀ t : ℝ, 0 ≤ t → laplaceCorr ν t - vacMass ν ≤ A * Real.exp (-M_phys * t)) :
    ν (Set.Ioo 0 M_phys) = 0 ∧
    (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_phys * t) * ‖f‖) ∧
    (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
      M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f) := by
  have hgap : ν (Set.Ioo 0 M_phys) = 0 :=
    laplace_exp_decay_implies_spectral_gap hsupp hA hM hDecay
  exact ⟨hgap,
    fun _f hvac _t ht => osSemigroup_norm_le_of_spectral_gap hsupp hgap hvac ht,
    fun _f hvac hdom => osHamiltonianForm_ge_of_spectral_gap hsupp hgap hvac hdom⟩

/-- **End-to-End Continuum Subsequence + Spectral Measure → Continuous-Time Mass Gap:**
    Combines `continuum_os_hilbert_mass_gap_reconstruction` with Laplace–Hausdorff extraction:
    from uniformly bounded, reflection-positive, non-trivial, uniformly exponentially decaying
    lattice Schwinger functions `(S, c)`, extracts a continuum subsequence `(φ, S_cont, c_cont)`
    such that for ANY finite positive Borel spectral measure `ν` on `[0, ∞)` representing
    `S_cont` (`∀ t : ℕ, S_cont t = laplaceCorr ν t` and `c_cont ^ 2 = vacMass ν`):
    1. `ν (Set.Ioo 0 M_phys) = 0` (exact spectral gap),
    2. `0 < ν (Set.Ici M_phys)` (strictly positive excited spectral weight above `M_phys`),
    3. `∀ f ∈ Ω⊥, ∀ t ≥ 0, ‖U(t) f‖ ≤ exp (-M_phys * t) * ‖f‖`,
    4. `∀ f ∈ Ω⊥ ∩ D_form(H), M_phys * ‖f‖ ^ 2 ≤ ⟨f, H f⟩`. -/
theorem continuum_subsequence_spectral_measure_mass_gap
    (S : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (M A M_phys η : ℝ) (t₀ : ℕ)
    (hM_phys : 0 < M_phys) (hη : 0 < η)
    (hS : ∀ k t : ℕ, |S k t| ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M)
    (hRP : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * S k (i.1 + j.1))
    (hRP_conn : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * (S k (i.1 + j.1) - (c k) ^ 2))
    (hDecay : ∀ k t : ℕ, |S k t - (c k) ^ 2| ≤ A * Real.exp (-M_phys * (t : ℝ)))
    (hNonTriv : ∀ k : ℕ, η ≤ S k t₀ - (c k) ^ 2) :
    ∃ (φ : ℕ → ℕ) (S_cont : ℕ → ℝ) (c_cont : ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S (φ j) t) atTop (𝓝 (S_cont t))) ∧
      Tendsto (fun j => c (φ j)) atTop (𝓝 c_cont) ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ t : ℕ, S_cont t = laplaceCorr ν (t : ℝ)) →
        c_cont ^ 2 = vacMass ν →
        ν (Set.Ioo 0 M_phys) = 0 ∧
        0 < ν (Set.Ici M_phys) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_phys * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M_phys * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f) := by
  obtain ⟨φ, S_cont, c_cont, _F_full, _F_conn, hφ_mono, hS_lim, hc_lim,
    _hsymm_full, _hsymm_conn, _hcorr_full, hcorr_conn, _hnorm_pos, hNonTriv_cont, hDecay_cont⟩ :=
    continuum_os_hilbert_mass_gap_reconstruction S c M A M_phys η t₀ hM_phys hη
      hS hc hRP hRP_conn hDecay hNonTriv
  refine ⟨φ, S_cont, c_cont, hφ_mono, hS_lim, hc_lim, ?_⟩
  intro ν _ hsupp hRep hVac
  have hDecay_nat : ∀ n : ℕ,
      laplaceCorr ν (n : ℝ) - vacMass ν ≤ A * Real.exp (-M_phys * (n : ℝ)) := by
    intro n
    rw [← hRep n, ← hVac]
    have h := hDecay_cont n
    rw [hcorr_conn n] at h
    exact (le_abs_self _).trans h
  have hgap : ν (Set.Ioo 0 M_phys) = 0 :=
    laplace_exp_decay_nat_implies_spectral_gap hsupp hM_phys hDecay_nat
  have hpos_exc : 0 < ν (Set.Ici M_phys) := by
    by_contra hnot
    have hIci0 : ν (Set.Ici M_phys) = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hIoi0 : ν (Set.Ioi (0 : ℝ)) = 0 := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) M_phys ∪ Set.Ici M_phys := by
        ext E
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hE
          rcases lt_or_ge E M_phys with hlt | hge
          · exact Or.inl ⟨hE, hlt⟩
          · exact Or.inr hge
        · rintro (⟨hE, _⟩ | hge)
          · exact hE
          · exact lt_of_lt_of_le hM_phys hge
      rw [hunion]
      exact measure_union_null hgap hIci0
    have hsub0 : laplaceCorr ν (t₀ : ℝ) - vacMass ν = 0 := by
      rw [laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp (Nat.cast_nonneg t₀)]
      rw [Measure.restrict_eq_zero.mpr hIoi0]
      simp
    have hge : η ≤ laplaceCorr ν (t₀ : ℝ) - vacMass ν := by
      rw [← hRep t₀, ← hVac]
      simpa [hcorr_conn t₀] using hNonTriv_cont
    linarith
  exact ⟨hgap, hpos_exc,
    fun _f hvac _t ht => osSemigroup_norm_le_of_spectral_gap hsupp hgap hvac ht,
    fun _f hvac hdom => osHamiltonianForm_ge_of_spectral_gap hsupp hgap hvac hdom⟩

end PhysicalHamiltonianAndMassGap

end MathIR.YM.ContinuumOSHamiltonianAndSpectralGap

-- Axiom audit (confirming only standard Lean axioms: propext, Classical.choice, Quot.sound)
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.laplace_exp_decay_nat_implies_spectral_gap
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.laplace_exp_decay_implies_spectral_gap
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_zero
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_add
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_symm
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_nonneg
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_norm_le
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_strongly_continuous
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_vacuum_fixed
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osHamiltonianOp_symm
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osHamiltonianOp_hasOSGenerator
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osSemigroup_norm_le_of_spectral_gap
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.osHamiltonianForm_ge_of_spectral_gap
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.continuum_semigroup_and_hamiltonian_mass_gap
#print axioms MathIR.YM.ContinuumOSHamiltonianAndSpectralGap.continuum_subsequence_spectral_measure_mass_gap
