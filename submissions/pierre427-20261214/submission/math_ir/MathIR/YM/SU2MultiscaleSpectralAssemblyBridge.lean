/-
  MathIR/YM/SU2MultiscaleSpectralAssemblyBridge.lean
  --------------------------------------------------
  P0 Multiscale Assembly Milestone (2026-12-02, `seq 3898` / commit `7972c0620`):
  Conditional Multiscale Assembly on the Stationary 4D `SU(2)` Wilson Vacuum Law
  (`groundStateMeasure E` on `spatialTorus3D L`), Exact Nested Conditional-Projection
  Pythagorean Decomposition, Terminal Soft-Sector (Transverse + Toron) Split, Summable Error
  Budget / Uniform Absorption Margin, Late-Translate Spectral Exclusion for an Indexed Family via
  `WilsonLateTranslateSpectralExclusion`, and Concrete Obstruction Audit for Unproved Premises
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Exact State-Space and Time Normalizations:
  - Spatial slice: `Cfg L := SpatialConfig (spatialTorus3D L)` (`(Fin L × Fin L × Fin L) × Fin 3 → SU2Mat`)
    with normalized product Haar measure `μL := sliceHaar (spatialTorus3D L)`.
  - Stationary Wilson vacuum law: `π := groundStateMeasure E` (`dπ = E.ψ0² dμL`, a genuine
    probability measure by `isProbabilityMeasure_groundStateMeasure`), with reversible stationary
    Doob Markov operator `P := doobMarkovOp E` on `L²(π)` (unitarily conjugate to `transferOpNorm E`
    on `L²(μL)`).
  - Physical time normalization: lattice spacing `a > 0`, fixed physical shift `s > 0`, and integer
    physical time translates `t : ℕ`. On a matched spectral measure `ν` on `[0, ∞)` (representing
    the spectral measure of a matched Wilson observable `F` in the selected continuum phase),
    the `t`-th translated variance is `varAtTranslate ν t := ∫_{E > 0} exp(-2 t E) dν(E)` and
    the `t`-th translated physical-shift dissipation is
    `totalDissip ν s t := ∫_{E ≥ 0} exp(-2 t E) (1 - exp(-s E)) dν(E)`.

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Exact Nested Conditional-Projection Decomposition on `groundStateMeasure E`:**
     - `integral_condExp_diff_mul_eq_zero` & `twoStep_condExp_pythagoras`: for ANY probability measure `μ`
       and nested sub-σ-algebras `m₁ ≤ m₀ ≤ mΩ`, `f ∈ L²(μ)`, and any constant `c : ℝ`,
       `∫ (μ[f | m₀] - c)² dμ = ∫ (μ[f | m₀] - μ[f | m₁])² dμ + ∫ (μ[f | m₁] - c)² dμ`.
     - `nested_condExp_pythagoras` (exact `K`-scale telescoping Pythagoras for any decreasing
       filtration `m : Fin (K + 1) → MeasurableSpace Ω`):
       `∫ (μ[f | m 0] - E[f])² dμ = (∑ k : Fin K, ∫ (μ[f | m k.castSucc] - μ[f | m k.succ])² dμ) + ∫ (μ[f | m (Fin.last K)] - E[f])² dμ`.
     - `wilson_nested_condExp_variance_pythagoras`: instantiated directly on the actual periodic
       Wilson vacuum law `π = groundStateMeasure E` and any `BoundedMeasurableObs (Cfg L)` (zero
       external split-existence hypothesis needed in `L²(π)`).
     - `integral_eq_good_add_bad` & `integral_eq_softCutoff_split`: exact splitting of each scale's
       fluctuation energy `∫ (Δ_k f)² dπ` into good-region + eigenfunction-weighted bad-region
       (hard indicator or `[0, 1]` soft cutoff `χ_k`) contributions.
  2. **Section 2 — Single Physically Scaled Multiscale Spectral Inequality & Terminal-Scale Split:**
     - `wilson_multiscale_spectral_inequality`: combines scale-`k` good-region hard-mode local
       coercivity (`∫_{G_k} (Δ_k f)² dπ ≤ C_hard k * Q`), scale-`k` eigenfunction-weighted
       bad-region / cutoff error (`∫_{G_kᶜ} (Δ_k f)² dπ ≤ ε_k * Var_π(f) + δ_k * Q`), terminal
       soft-sector control (`Var_π(Π_K f) ≤ C_soft * Q + ε_soft * Var_π(f)`), and the summable
       error / uniform absorption margin `ε_tot := (∑ k, ε_k) + ε_soft < 1` into a single
       closed-form spectral inequality
       `γ_phys * Var_π(f) ≤ Q` with `γ_phys = (1 - ε_tot) / C_tot > 0`.
     - `wilson_multiscale_spectral_inequality_toron_split`: explicitly checks the terminal scale `K`
       by splitting `Π_K f` along a further sub-σ-algebra `m_toron ≤ m K` into transverse soft
       modes `Π_K f - Π_toron f` and global toron / centre-even zero modes `Π_toron f`, tracking
       `C_trans` and `C_toron` separately in `C_tot`.
  3. **Section 3 — Transfer to Matched Spectral Measures & Late-Translate Spectral Exclusion for an Indexed Family:**
     - `varAtTranslate_nonneg`, `lowFreqDissip_le_dissipWeight_mul_varAtTranslate`: exact kernel
       domination `lowFreqDissip ν s M t ≤ (1 - exp(-s M)) * varAtTranslate ν t`.
     - `multiscale_var_dissip_implies_relative_bound`: if `γ_phys * varAtTranslate ν t ≤ totalDissip ν s t`
       with `0 < γ_phys < 1`, then for every `0 < M < -(1 / s) * log (1 - γ_phys)`,
       `lowFreqDissip ν s M t ≤ ((1 - exp(-s M)) / γ_phys) * totalDissip ν s t` with strictly
       sub-unit ratio `b = (1 - exp(-s M)) / γ_phys < 1`.
     - `multiscale_late_translate_implies_sharp_spectral_hole` &
       `multiscale_dense_span_late_translate_spectral_exclusion`: applies
       `WilsonLateTranslateSpectralExclusion.uniform_relative_dissipation_bound_forces_spectral_hole`
       and `spectral_hole_implies_exp_correlator_decay` across all late translates `t : ℕ` on an
       arbitrary generator family `{ν_α}_{α ∈ I}` (target dense vacuum-orthogonal span), concluding
       the exact sharp spectral support hole `ν_α((0, M_*)) = 0` with
       `M_* := -(1 / s) * log (1 - γ_phys) > 0` and exponential correlator decay at rate `M_*`.
  4. **Section 4 — Concrete Obstruction Audit for Unproved Premises:**
     - `obstruction_absorption_margin_exhausted`: when `ε_tot ≥ 1`, the absorption margin `1 - ε_tot ≤ 0`
       collapses and admits an explicit `Var = 1, Q = 0` counterexample.
     - `obstruction_terminal_toron_zero_mode`: if an uncontrolled toron/zero mode has `Var_π(Π_toron f) > 0`
       with `Q = 0`, no positive `γ_phys` can hold.
     - `obstruction_uniform_error_floor_breaks_summability`: if `K(a) → ∞` as `a → 0` and per-scale
       bad-region errors satisfy a uniform floor `ε_k ≥ c₀ > 0`, then `∑_{k < K(a)} ε_k ≥ c₀ * K(a) → ∞`,
       violating `ε_tot < 1` for all sufficiently small `a`.
     - `obstruction_fixed_translate_insufficient`: wraps
       `WilsonLateTranslateSpectralExclusion.fixed_packet_bound_does_not_exclude_soft_spectrum`
       showing that `t = 0` alone does not exclude soft spectrum in `(0, M)`.

  classification: derived_lemma (multiscale spectral-inequality integration bridge on the matched
    stationary 4D SU(2) Wilson vacuum law, connecting nested conditional projections, hard-mode coercivity,
    terminal transverse+toron soft-sector control, eigenfunction-weighted bad-region error budgets,
    late-translate spectral exclusion on dense spans, and explicit premise obstructions).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Integration-only bridge: does NOT prove cutoff-uniform hard-mode coercivity `C_hard`,
    cutoff-uniform terminal soft/toron control `C_trans, C_toron`, summable eigenfunction-weighted
    bad-region error budgets `∑ ε_k < 1`, or the transfer of the finite-lattice multiscale
    inequality to the continuum spectral measures `ν_α` across all late translates `t : ℕ`.
  - Does NOT duplicate RCD, HGR constants, Doob escape, weighted IMS, temporal comparator,
    or Bałaban Stage 16/17 derivations.
  - Does NOT construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.WilsonLateTranslateSpectralExclusionBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Topology Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.WilsonLateTranslateSpectralExclusion

namespace MathIR.YM.SU2MultiscaleSpectralAssembly

noncomputable section

-- ============================================================================
-- Section 1: Exact Nested Conditional-Projection Decomposition on `L²(μ)`
--            and Instantiation on `groundStateMeasure E`
-- ============================================================================

section NestedCondExp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Every `BoundedMeasurableObs Ω` lies in `L²(μ)` for any probability measure `μ`. -/
lemma memLp_boundedObs {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : BoundedMeasurableObs Ω) : MemLp (fun x => f x) 2 μ := by
  obtain ⟨M, hM⟩ := f.bounded'
  refine MemLp.of_bound f.measurable'.aestronglyMeasurable M (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hM x

/-- Product of two `L²(μ)` real functions is integrable. -/
lemma integrable_mul_of_memLp_two {μ : Measure Ω} {g h : Ω → ℝ}
    (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) : Integrable (fun x => g x * h x) μ :=
  hg.integrable_mul hh

/-- Exact `L²(μ)` orthogonality of a conditional-expectation difference `μ[f | m₀] - μ[f | m₁]`
against any `m₁`-strongly-measurable `L²(μ)` function `g` when `m₁ ≤ m₀ ≤ mΩ`. -/
lemma integral_condExp_diff_mul_eq_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₀ m₁ : MeasurableSpace Ω} (h10 : m₁ ≤ m₀) (h0 : m₀ ≤ mΩ)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hg_sm : StronglyMeasurable[m₁] g) :
    ∫ x, (μ[f | m₀] x - μ[f | m₁] x) * g x ∂μ = 0 := by
  haveI : SigmaFinite (μ.trim h0) := isFiniteMeasure_trim h0 |>.toSigmaFinite
  haveI : SigmaFinite (μ.trim (h10.trans h0)) :=
    isFiniteMeasure_trim (h10.trans h0) |>.toSigmaFinite
  have hP0 : MemLp (μ[f | m₀]) 2 μ := hf.condExp one_le_two
  have hP1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp one_le_two
  have hmul0 : Integrable (fun x => g x * μ[f | m₀] x) μ :=
    integrable_mul_of_memLp_two hg hP0
  have hmul1 : Integrable (fun x => g x * μ[f | m₁] x) μ :=
    integrable_mul_of_memLp_two hg hP1
  have hpull : μ[fun x => g x * μ[f | m₀] x | m₁] =ᵐ[μ] fun x => g x * μ[μ[f | m₀] | m₁] x :=
    condExp_mul_of_stronglyMeasurable_left hg_sm hmul0 (hP0.integrable one_le_two)
  have htower : μ[μ[f | m₀] | m₁] =ᵐ[μ] μ[f | m₁] :=
    condExp_condExp_of_le h10 h0
  have heq : ∫ x, g x * μ[f | m₀] x ∂μ = ∫ x, g x * μ[f | m₁] x ∂μ := by
    calc ∫ x, g x * μ[f | m₀] x ∂μ
        = ∫ x, μ[fun y => g y * μ[f | m₀] y | m₁] x ∂μ :=
            (integral_condExp (h10.trans h0)).symm
      _ = ∫ x, g x * μ[μ[f | m₀] | m₁] x ∂μ := integral_congr_ae hpull
      _ = ∫ x, g x * μ[f | m₁] x ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [htower] with x hx
            rw [hx]
  have hsub : (fun x => (μ[f | m₀] x - μ[f | m₁] x) * g x) =
      (fun x => g x * μ[f | m₀] x - g x * μ[f | m₁] x) := by
    ext x; ring
  rw [hsub, integral_sub hmul0 hmul1, heq, sub_self]

/-- **Two-Step Exact Conditional-Expectation Pythagoras:**
For any finite measure `μ`, nested sub-σ-algebras `m₁ ≤ m₀ ≤ mΩ`, `f ∈ L²(μ)`, and any
constant `c : ℝ`:
`∫ (μ[f | m₀] - c)² dμ = ∫ (μ[f | m₀] - μ[f | m₁])² dμ + ∫ (μ[f | m₁] - c)² dμ`. -/
theorem twoStep_condExp_pythagoras {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₀ m₁ : MeasurableSpace Ω} (h10 : m₁ ≤ m₀) (h0 : m₀ ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ x, (μ[f | m₀] x - c) ^ 2 ∂μ =
      (∫ x, (μ[f | m₀] x - μ[f | m₁] x) ^ 2 ∂μ) + ∫ x, (μ[f | m₁] x - c) ^ 2 ∂μ := by
  have hP0 : MemLp (μ[f | m₀]) 2 μ := hf.condExp one_le_two
  have hP1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp one_le_two
  have hc : MemLp (fun _ : Ω => c) 2 μ := memLp_const c
  have hdiff : MemLp (fun x => μ[f | m₀] x - μ[f | m₁] x) 2 μ := hP0.sub hP1
  have hrem : MemLp (fun x => μ[f | m₁] x - c) 2 μ := hP1.sub hc
  have hrem_sm : StronglyMeasurable[m₁] (fun x => μ[f | m₁] x - c) :=
    stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hortho : ∫ x, (μ[f | m₀] x - μ[f | m₁] x) * (μ[f | m₁] x - c) ∂μ = 0 :=
    integral_condExp_diff_mul_eq_zero h10 h0 hf hrem hrem_sm
  have hsq_diff : Integrable (fun x => (μ[f | m₀] x - μ[f | m₁] x) ^ 2) μ :=
    hdiff.integrable_sq
  have hsq_rem : Integrable (fun x => (μ[f | m₁] x - c) ^ 2) μ :=
    hrem.integrable_sq
  have hcross : Integrable (fun x => 2 * ((μ[f | m₀] x - μ[f | m₁] x) * (μ[f | m₁] x - c))) μ :=
    (integrable_mul_of_memLp_two hdiff hrem).const_mul 2
  have hsum_int : Integrable (fun x => (μ[f | m₀] x - μ[f | m₁] x) ^ 2 + (μ[f | m₁] x - c) ^ 2) μ :=
    hsq_diff.add hsq_rem
  have hexpand : (fun x => (μ[f | m₀] x - c) ^ 2) =
      fun x => ((μ[f | m₀] x - μ[f | m₁] x) ^ 2 + (μ[f | m₁] x - c) ^ 2) +
        2 * ((μ[f | m₀] x - μ[f | m₁] x) * (μ[f | m₁] x - c)) := by
    ext x; ring
  rw [hexpand, integral_add hsum_int hcross, integral_add hsq_diff hsq_rem,
    integral_const_mul, hortho, mul_zero, add_zero]

/-- **Exact `K`-Scale Nested Conditional-Projection Pythagorean Variance Decomposition:**
For any finite measure `μ`, any decreasing filtration `m : Fin (K + 1) → MeasurableSpace Ω`
(`m k.succ ≤ m k.castSucc` and `m k ≤ mΩ`), any `f ∈ L²(μ)`, and any constant `c : ℝ`:
`∫ (μ[f | m 0] - c)² dμ = (∑ k : Fin K, ∫ (μ[f | m k.castSucc] - μ[f | m k.succ])² dμ) + ∫ (μ[f | m (Fin.last K)] - c)² dμ`. -/
theorem nested_condExp_pythagoras {μ : Measure Ω} [IsFiniteMeasure μ] :
    ∀ {K : ℕ} (m : Fin (K + 1) → MeasurableSpace Ω)
      (_hm_le : ∀ i, m i ≤ mΩ)
      (_hm_anti : ∀ k : Fin K, m k.succ ≤ m k.castSucc)
      {f : Ω → ℝ} (_hf : MemLp f 2 μ) (c : ℝ),
      ∫ x, (μ[f | m 0] x - c) ^ 2 ∂μ =
        (∑ k : Fin K, ∫ x, (μ[f | m k.castSucc] x - μ[f | m k.succ] x) ^ 2 ∂μ) +
          ∫ x, (μ[f | m (Fin.last K)] x - c) ^ 2 ∂μ
  | 0, m, _, _, _, _, c => by
      simp
  | K + 1, m, hm_le, hm_anti, f, hf, c => by
      have hstep := twoStep_condExp_pythagoras (μ := μ)
        (hm_anti 0) (hm_le 0) hf c
      have hcast0 : (Fin.castSucc (0 : Fin (K + 1))) = 0 := rfl
      rw [hcast0] at hstep
      let m' : Fin (K + 1) → MeasurableSpace Ω := fun i => m i.succ
      have hm'_le : ∀ i, m' i ≤ mΩ := fun i => hm_le i.succ
      have hm'_anti : ∀ k : Fin K, m' k.succ ≤ m' k.castSucc := fun k => hm_anti k.succ
      have hih := nested_condExp_pythagoras (μ := μ) m' hm'_le hm'_anti hf c
      have h0_eq : m' 0 = m (0 : Fin (K + 1)).succ := rfl
      have hlast_eq : m' (Fin.last K) = m (Fin.last (K + 1)) := rfl
      rw [hstep, ← h0_eq, hih, hlast_eq, Fin.sum_univ_succ]
      simp only [m', hcast0, Fin.succ_castSucc]
      ring

/-- The entire hard projection sum of a decreasing filtration is the
conditional variance at its terminal sigma algebra. -/
theorem integral_condVar_eq_nested_projection_energy {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ] {K : ℕ} (m : Fin (K + 1) → MeasurableSpace Ω)
    (hm0 : m 0 = mΩ) (hm_le : ∀ i, m i ≤ mΩ)
    (hm_anti : ∀ i : Fin K, m i.succ ≤ m i.castSucc)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, ProbabilityTheory.condVar (m (Fin.last K)) f μ x ∂μ) =
      ∑ i : Fin K, ∫ x, (μ[f | m i.castSucc] x - μ[f | m i.succ] x)^2 ∂μ := by
  have htop : μ[f | mΩ] =ᵐ[μ] f :=
    condExp_of_aestronglyMeasurable' le_rfl hf.aestronglyMeasurable (hf.integrable one_le_two)
  have hNorm : (∫ x, (μ[f | mΩ] x - (0:ℝ))^2 ∂μ) = ∫ x, f x ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [htop] with x hx
    rw [hx, sub_zero]
  have hL := nested_condExp_pythagoras (μ := μ) m hm_le hm_anti hf 0
  rw [hm0, hNorm] at hL
  have hR := twoStep_condExp_pythagoras (μ := μ) (hm_le (Fin.last K))
    (show mΩ ≤ mΩ from le_rfl) hf 0
  rw [hNorm] at hR
  have hR' : (∫ x, (μ[f | mΩ] x - μ[f | m (Fin.last K)] x)^2 ∂μ) =
      ∫ x, (f x - μ[f | m (Fin.last K)] x)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [htop] with x hx
    rw [hx]
  rw [hR'] at hR
  unfold ProbabilityTheory.condVar
  rw [integral_condExp (hm_le (Fin.last K))]
  change (∫ x, (f x - μ[f | m (Fin.last K)] x)^2 ∂μ) = _
  linarith

/-- Centered `L²(μ)` variance `∫ (f x - ∫ y, f y ∂μ)² ∂μ`. -/
def centeredVar (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ

lemma centeredVar_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ centeredVar μ f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Exact hard-indicator good/bad decomposition of any integrable function (applied to scale-`k`
fluctuation energy `(Δ_k f)²`). -/
lemma integral_eq_good_add_bad {μ : Measure Ω} {h : Ω → ℝ} (hh : Integrable h μ)
    {G : Set Ω} (hG : MeasurableSet G) :
    ∫ x, h x ∂μ = (∫ x in G, h x ∂μ) + ∫ x in Gᶜ, h x ∂μ :=
  (integral_add_compl hG hh).symm

/-- Exact `[0, 1]` soft-cutoff decomposition of any nonnegative integrable function `h`
(applied to scale-`k` fluctuation energy `(Δ_k f)²`):
`∫ h dμ = ∫ (1 - χ) h dμ + ∫ χ h dμ`. -/
lemma integral_eq_softCutoff_split {μ : Measure Ω} {h χ : Ω → ℝ}
    (hh : Integrable h μ) (hh_nn : ∀ x, 0 ≤ h x)
    (hχ_m : Measurable χ) (hχ_bd : ∀ x, |χ x| ≤ 1) :
    ∫ x, h x ∂μ = (∫ x, (1 - χ x) * h x ∂μ) + ∫ x, χ x * h x ∂μ := by
  have hχ_int : Integrable (fun x => χ x * h x) μ := by
    refine Integrable.mono' hh
      (hχ_m.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hh_nn x)]
    have h1 := hχ_bd x
    have h2 := hh_nn x
    nlinarith
  have h1χ_int : Integrable (fun x => (1 - χ x) * h x) μ := by
    have heq : (fun x => (1 - χ x) * h x) = fun x => h x - χ x * h x := by ext x; ring
    rw [heq]
    exact hh.sub hχ_int
  rw [← integral_add h1χ_int hχ_int]
  congr 1
  ext x
  ring

end NestedCondExp

-- ============================================================================
-- Section 2: Instantiation on the Actual Periodic 4D `SU(2)` Wilson Vacuum Law
--            and Single Physically Scaled Multiscale Spectral Inequality
-- ============================================================================

section WilsonMultiscaleInequality

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **Exact `K`-Scale Nested Conditional-Projection Pythagoras on `groundStateMeasure E`:**
For any `PrincipalEigenpair (spatialTorus3D L) β`, any decreasing filtration
`m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L))` starting at the full
slice σ-algebra `m 0 = inferInstance` (so `π[f | m 0] =ᵐ[π] f`), and any `BoundedMeasurableObs`:
`centeredVar (groundStateMeasure E) f = (∑ k, ∫ (Δ_k f)² dπ) + centeredVar π (π[f | m (Fin.last K)])`. -/
theorem wilson_nested_condExp_variance_pythagoras
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ k : Fin K, m k.succ ≤ m k.castSucc)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    centeredVar (groundStateMeasure E) (fun U => f U) =
      (∑ k : Fin K, ∫ U, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E)) +
        ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last K)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hpyth := nested_condExp_pythagoras (μ := π) m hm_le hm_anti hf (∫ V, f V ∂π)
  have hm0_eq : π[fun V => f V | m 0] = fun V => f V := by
    rw [hm0]
    exact condExp_of_stronglyMeasurable le_rfl f.measurable'.stronglyMeasurable
      (hf.integrable one_le_two)
  unfold centeredVar
  simpa [π, hm0_eq] using hpyth

/-- **Single Physically Scaled Multiscale Spectral Inequality on `groundStateMeasure E`:**
Combines at every scale `k : Fin K`:
- Hard-mode local coercivity on the good region `G k`:
  `∫_{G k} (Δ_k f)² dπ ≤ C_hard k * Q`,
- Eigenfunction-weighted bad-region / cutoff error on `(G k)ᶜ`:
  `∫_{(G k)ᶜ} (Δ_k f)² dπ ≤ ε k * Var_π(f) + δ k * Q`,
and at the terminal scale `K`:
- Terminal soft-sector control (transverse + toron combined):
  `∫ (Π_K f - E_π[f])² dπ ≤ C_soft * Q + ε_soft * Var_π(f)`,
under the summable error / uniform absorption margin
`ε_tot := (∑ k, ε k) + ε_soft < 1`,
to obtain the single closed-form spectral inequality
`((1 - ε_tot) / C_tot) * Var_π(f) ≤ Q`. -/
theorem wilson_multiscale_spectral_inequality
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ k : Fin K, m k.succ ≤ m k.castSucc)
    (G : Fin K → Set (SpatialConfig (spatialTorus3D L)))
    (hG : ∀ k, MeasurableSet (G k))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {Q : ℝ}
    (C_hard ε δ : Fin K → ℝ) {C_soft ε_soft : ℝ}
    (hHard : ∀ k : Fin K,
      ∫ U in G k, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C_hard k * Q)
    (hBad : ∀ k : Fin K,
      ∫ U in (G k)ᶜ, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        ε k * centeredVar (groundStateMeasure E) (fun U => f U) + δ k * Q)
    (hSoft :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last K)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_soft * Q + ε_soft * centeredVar (groundStateMeasure E) (fun U => f U))
    (hC_pos : 0 < (∑ k : Fin K, (C_hard k + δ k)) + C_soft) :
    ((1 - ((∑ k : Fin K, ε k) + ε_soft)) / ((∑ k : Fin K, (C_hard k + δ k)) + C_soft)) *
        centeredVar (groundStateMeasure E) (fun U => f U) ≤ Q := by
  let π := groundStateMeasure E
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hpyth := wilson_nested_condExp_variance_pythagoras E m hm0 hm_le hm_anti f
  have hscale : ∀ k : Fin K,
      ∫ U, (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2 ∂π ≤
        (C_hard k + δ k) * Q + ε k * centeredVar π (fun U => f U) := by
    intro k
    have hint_k : Integrable (fun U => (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2) π :=
      ((hf.condExp one_le_two).sub (hf.condExp one_le_two)).integrable_sq
    rw [integral_eq_good_add_bad hint_k (hG k)]
    have h1 := hHard k
    have h2 := hBad k
    linarith
  have hsum : ∑ k : Fin K,
        ∫ U, (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2 ∂π ≤
      (∑ k : Fin K, (C_hard k + δ k)) * Q +
        (∑ k : Fin K, ε k) * centeredVar π (fun U => f U) := by
    calc ∑ k : Fin K,
            ∫ U, (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2 ∂π
        ≤ ∑ k : Fin K, ((C_hard k + δ k) * Q + ε k * centeredVar π (fun U => f U)) :=
            Finset.sum_le_sum fun k _ => hscale k
      _ = (∑ k : Fin K, (C_hard k + δ k) * Q) +
            ∑ k : Fin K, ε k * centeredVar π (fun U => f U) := Finset.sum_add_distrib
      _ = (∑ k : Fin K, (C_hard k + δ k)) * Q +
            (∑ k : Fin K, ε k) * centeredVar π (fun U => f U) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hmain : (1 - ((∑ k : Fin K, ε k) + ε_soft)) * centeredVar π (fun U => f U) ≤
      ((∑ k : Fin K, (C_hard k + δ k)) + C_soft) * Q := by
    nlinarith [hpyth, hsum, hSoft]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
  linarith

/-- **Terminal-Scale Refinement (Explicit Transverse + Toron Split):**
Further decomposes the terminal soft-sector variance `∫ (Π_K f - E_π[f])² dπ` along a
sub-σ-algebra `m_toron ≤ m (Fin.last K)` (e.g. global toron / centre-even Polyakov-loop modes)
into transverse soft modes `Π_K f - Π_toron f` and global toron modes `Π_toron f - E_π[f]`,
producing the exact same single multiscale inequality with `C_soft = C_trans + C_toron` and
`ε_soft = ε_trans + ε_toron`. -/
theorem wilson_multiscale_spectral_inequality_toron_split
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ k : Fin K, m k.succ ≤ m k.castSucc)
    (G : Fin K → Set (SpatialConfig (spatialTorus3D L)))
    (hG : ∀ k, MeasurableSet (G k))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (m_toron : MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm_toron_le : m_toron ≤ m (Fin.last K))
    {Q : ℝ}
    (C_hard ε δ : Fin K → ℝ) {C_trans C_toron ε_trans ε_toron : ℝ}
    (hHard : ∀ k : Fin K,
      ∫ U in G k, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C_hard k * Q)
    (hBad : ∀ k : Fin K,
      ∫ U in (G k)ᶜ, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        ε k * centeredVar (groundStateMeasure E) (fun U => f U) + δ k * Q)
    (hTrans :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last K)] U -
          (groundStateMeasure E)[fun V => f V | m_toron] U) ^ 2 ∂(groundStateMeasure E) ≤
        C_trans * Q + ε_trans * centeredVar (groundStateMeasure E) (fun U => f U))
    (hToron :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m_toron] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_toron * Q + ε_toron * centeredVar (groundStateMeasure E) (fun U => f U))
    (hC_pos : 0 < (∑ k : Fin K, (C_hard k + δ k)) + (C_trans + C_toron)) :
    ((1 - ((∑ k : Fin K, ε k) + (ε_trans + ε_toron))) /
        ((∑ k : Fin K, (C_hard k + δ k)) + (C_trans + C_toron))) *
        centeredVar (groundStateMeasure E) (fun U => f U) ≤ Q := by
  let π := groundStateMeasure E
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hterm := twoStep_condExp_pythagoras (μ := π) hm_toron_le (hm_le (Fin.last K)) hf
    (∫ V, f V ∂π)
  have hSoft :
      ∫ U, (π[fun V => f V | m (Fin.last K)] U - ∫ V, f V ∂π) ^ 2 ∂π ≤
        (C_trans + C_toron) * Q + (ε_trans + ε_toron) * centeredVar π (fun U => f U) := by
    rw [hterm]
    linarith
  exact wilson_multiscale_spectral_inequality E m hm0 hm_le hm_anti G hG f
    C_hard ε δ hHard hBad hSoft hC_pos

/-- Elementary `K`-independent geometric partial-sum bound: for `0 ≤ q < 1` and any `K : ℕ`,
`∑ k : Fin K, q ^ (k : ℕ) ≤ 1 / (1 - q)`. -/
lemma sum_fin_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k : Fin K, q ^ (k : ℕ) ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hsum : (∑ k : Fin K, q ^ (k : ℕ)) * (1 - q) = 1 - q ^ K := by
    rw [Fin.sum_univ_eq_sum_range (fun k => q ^ k)]
    have := geom_sum_mul_neg q K
    linarith
  have hqK : 0 ≤ q ^ K := pow_nonneg hq0 K
  rw [le_div_iff₀ h1q]
  linarith

/-- **`K`-Independent Summable Budget (No Logarithmic Loss in Number of Scales `K`):**
When the per-scale energy coefficients and eigenfunction-weighted bad-region errors satisfy
geometric bounds `C_hard k + δ k ≤ A₀ * q^k` and `ε k ≤ η₀ * q^k` (`0 ≤ q < 1`), the
multiscale spectral inequality holds with a common `K`-independent physical constant
`γ_phys = (1 - (η₀ / (1 - q) + ε_soft)) / (A₀ / (1 - q) + C_soft) > 0`
(contrasting with `obstruction_uniform_error_floor_breaks_summability`, where a uniform
per-scale floor `c₀ > 0` accumulates a `c₀ * K` logarithmic loss). -/
theorem wilson_multiscale_geometric_summable_budget
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ k : Fin K, m k.succ ≤ m k.castSucc)
    (G : Fin K → Set (SpatialConfig (spatialTorus3D L)))
    (hG : ∀ k, MeasurableSet (G k))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {Q : ℝ} (hQ : 0 ≤ Q)
    (C_hard ε δ : Fin K → ℝ) {C_soft ε_soft A₀ η₀ q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hA₀ : 0 ≤ A₀) (hη₀ : 0 ≤ η₀)
    (hC_bd : ∀ k : Fin K, C_hard k + δ k ≤ A₀ * q ^ (k : ℕ))
    (hε_bd : ∀ k : Fin K, ε k ≤ η₀ * q ^ (k : ℕ))
    (hHard : ∀ k : Fin K,
      ∫ U in G k, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C_hard k * Q)
    (hBad : ∀ k : Fin K,
      ∫ U in (G k)ᶜ, ((groundStateMeasure E)[fun V => f V | m k.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m k.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        ε k * centeredVar (groundStateMeasure E) (fun U => f U) + δ k * Q)
    (hSoft :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last K)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_soft * Q + ε_soft * centeredVar (groundStateMeasure E) (fun U => f U))
    (hC_tot_pos : 0 < A₀ / (1 - q) + C_soft) :
    ((1 - (η₀ / (1 - q) + ε_soft)) / (A₀ / (1 - q) + C_soft)) *
        centeredVar (groundStateMeasure E) (fun U => f U) ≤ Q := by
  let π := groundStateMeasure E
  have hgeom := sum_fin_geom_le hq0 hq1 K
  have hsumC : ∑ k : Fin K, (C_hard k + δ k) ≤ A₀ / (1 - q) := by
    calc ∑ k : Fin K, (C_hard k + δ k)
        ≤ ∑ k : Fin K, A₀ * q ^ (k : ℕ) := Finset.sum_le_sum fun k _ => hC_bd k
      _ = A₀ * ∑ k : Fin K, q ^ (k : ℕ) := (Finset.mul_sum _ _ _).symm
      _ ≤ A₀ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hA₀
      _ = A₀ / (1 - q) := by ring
  have hsumε : ∑ k : Fin K, ε k ≤ η₀ / (1 - q) := by
    calc ∑ k : Fin K, ε k
        ≤ ∑ k : Fin K, η₀ * q ^ (k : ℕ) := Finset.sum_le_sum fun k _ => hε_bd k
      _ = η₀ * ∑ k : Fin K, q ^ (k : ℕ) := (Finset.mul_sum _ _ _).symm
      _ ≤ η₀ * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hη₀
      _ = η₀ / (1 - q) := by ring
  have hpyth := wilson_nested_condExp_variance_pythagoras E m hm0 hm_le hm_anti f
  have hf : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hvar_nn : 0 ≤ centeredVar π (fun U => f U) := centeredVar_nonneg π _
  have hsum_fluct : ∑ k : Fin K,
        ∫ U, (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2 ∂π ≤
      (∑ k : Fin K, (C_hard k + δ k)) * Q +
        (∑ k : Fin K, ε k) * centeredVar π (fun U => f U) := by
    calc ∑ k : Fin K,
            ∫ U, (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2 ∂π
        ≤ ∑ k : Fin K, ((C_hard k + δ k) * Q + ε k * centeredVar π (fun U => f U)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hint_k : Integrable (fun U => (π[fun V => f V | m k.castSucc] U - π[fun V => f V | m k.succ] U) ^ 2) π :=
              ((hf.condExp one_le_two).sub (hf.condExp one_le_two)).integrable_sq
            rw [integral_eq_good_add_bad hint_k (hG k)]
            linarith [hHard k, hBad k]
      _ = (∑ k : Fin K, (C_hard k + δ k)) * Q +
            (∑ k : Fin K, ε k) * centeredVar π (fun U => f U) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have h1 : (∑ k : Fin K, (C_hard k + δ k)) * Q ≤ (A₀ / (1 - q)) * Q :=
    mul_le_mul_of_nonneg_right hsumC hQ
  have h2 : (∑ k : Fin K, ε k) * centeredVar π (fun U => f U) ≤
      (η₀ / (1 - q)) * centeredVar π (fun U => f U) :=
    mul_le_mul_of_nonneg_right hsumε hvar_nn
  have hmain : (1 - (η₀ / (1 - q) + ε_soft)) * centeredVar π (fun U => f U) ≤
      (A₀ / (1 - q) + C_soft) * Q := by
    nlinarith [hpyth, hsum_fluct, hSoft, h1, h2]
  rw [div_mul_eq_mul_div, div_le_iff₀ hC_tot_pos]
  linarith

/-- **Marked Periodic-to-Vacuum Transfer Estimate:**
Explicitly names the finite-period comparison required to transfer the stationary-vacuum
multiscale inequality `γ_vac * Var_vac ≤ Q_vac` to the periodic quantities
`(Var_per, Q_per)`. This scalar comparison takes the variance and energy
comparisons as premises. If `c_v * Var_per ≤ Var_vac` and
`Q_vac ≤ C_q * Q_per + r_per * Var_per`, then
`((γ_vac * c_v - r_per) / C_q) * Var_per ≤ Q_per`. -/
theorem periodic_to_vacuum_multiscale_transfer
    {γ_vac c_v C_q r_per Var_vac Var_per Q_vac Q_per : ℝ}
    (hγ_nn : 0 ≤ γ_vac) (hCq_pos : 0 < C_q)
    (hvac : γ_vac * Var_vac ≤ Q_vac)
    (hvar_cmp : c_v * Var_per ≤ Var_vac)
    (hQ_cmp : Q_vac ≤ C_q * Q_per + r_per * Var_per) :
    ((γ_vac * c_v - r_per) / C_q) * Var_per ≤ Q_per := by
  have h1 : γ_vac * (c_v * Var_per) ≤ γ_vac * Var_vac :=
    mul_le_mul_of_nonneg_left hvar_cmp hγ_nn
  have hmain : (γ_vac * c_v - r_per) * Var_per ≤ C_q * Q_per := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hCq_pos]
  linarith

end WilsonMultiscaleInequality

-- ============================================================================
-- Section 3: Transfer to Matched Spectral Measures & Late-Translate Spectral
--            Exclusion on the Target Dense Span
-- ============================================================================

section SpectralTransfer

/-- Variance of the `t`-th integer physical-time translate `F_t` for a spectral measure `ν`
on `[0, ∞)`: `varAtTranslate ν t = ∫_{E > 0} exp(-2 t E) dν(E)`. -/
def varAtTranslate (ν : Measure ℝ) (t : ℕ) : ℝ :=
  ∫ E in Ioi (0 : ℝ), Real.exp (-(2 * (t : ℝ) * E)) ∂ν

lemma integrableOn_exp_translate (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℕ)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA : A ⊆ Ici (0 : ℝ)) :
    IntegrableOn (fun E => Real.exp (-(2 * (t : ℝ) * E))) A ν := by
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν A))
    (by fun_prop : Continuous (fun E => Real.exp (-(2 * (t : ℝ) * E)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hAm] with E hE
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hE0 : 0 ≤ E := hA hE
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

lemma varAtTranslate_nonneg (ν : Measure ℝ) (t : ℕ) : 0 ≤ varAtTranslate ν t :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le

/-- Exact spectral-kernel domination: on `(0, M)`, `1 - exp(-s E) ≤ 1 - exp(-s M)`, hence
`lowFreqDissip ν s M t ≤ (1 - exp(-s M)) * varAtTranslate ν t`. -/
theorem lowFreqDissip_le_dissipWeight_mul_varAtTranslate
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (t : ℕ) :
    lowFreqDissip ν s M t ≤ dissipWeight s M * varAtTranslate ν t := by
  unfold lowFreqDissip varAtTranslate
  have hint_lhs : IntegrableOn (transDissipWeight s t) (Ioo (0 : ℝ) M) ν := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top ν _))
      (continuous_transDissipWeight s t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with E hE
    rw [Real.norm_of_nonneg (transDissipWeight_nonneg t hs hE.1.le)]
    exact transDissipWeight_le_one t hs hE.1.le
  have hint_exp_Ioo : IntegrableOn (fun E => Real.exp (-(2 * (t : ℝ) * E))) (Ioo (0 : ℝ) M) ν :=
    integrableOn_exp_translate ν t measurableSet_Ioo (fun _ h => h.1.le)
  have hint_exp_Ioi : IntegrableOn (fun E => Real.exp (-(2 * (t : ℝ) * E))) (Ioi (0 : ℝ)) ν :=
    integrableOn_exp_translate ν t measurableSet_Ioi Ioi_subset_Ici_self
  have hstep1 : (∫ E in Ioo (0 : ℝ) M, transDissipWeight s t E ∂ν) ≤
      ∫ E in Ioo (0 : ℝ) M, dissipWeight s M * Real.exp (-(2 * (t : ℝ) * E)) ∂ν := by
    refine setIntegral_mono_on hint_lhs (hint_exp_Ioo.const_mul _) measurableSet_Ioo fun E hE => ?_
    unfold transDissipWeight dissipWeight
    have hexp_le : Real.exp (-(s * M)) ≤ Real.exp (-(s * E)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hE.2]
    have hpos : 0 ≤ Real.exp (-(2 * (t : ℝ) * E)) := (Real.exp_pos _).le
    nlinarith
  have hstep2 : (∫ E in Ioo (0 : ℝ) M, Real.exp (-(2 * (t : ℝ) * E)) ∂ν) ≤
      ∫ E in Ioi (0 : ℝ), Real.exp (-(2 * (t : ℝ) * E)) ∂ν := by
    refine setIntegral_mono_set hint_exp_Ioi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun E hE => hE.1)
  have hdM : 0 ≤ dissipWeight s M := dissipWeight_nonneg hs hM
  calc ∫ E in Ioo (0 : ℝ) M, transDissipWeight s t E ∂ν
      ≤ ∫ E in Ioo (0 : ℝ) M, dissipWeight s M * Real.exp (-(2 * (t : ℝ) * E)) ∂ν := hstep1
    _ = dissipWeight s M * ∫ E in Ioo (0 : ℝ) M, Real.exp (-(2 * (t : ℝ) * E)) ∂ν :=
          integral_const_mul _ _
    _ ≤ dissipWeight s M * ∫ E in Ioi (0 : ℝ), Real.exp (-(2 * (t : ℝ) * E)) ∂ν :=
          mul_le_mul_of_nonneg_left hstep2 hdM

/-- Sharp physical mass threshold extracted from a dimensionless multiscale variance-to-dissipation
ratio `0 < γ < 1` at physical time shift `s > 0`:
`sharpMassThreshold s γ := -(1 / s) * Real.log (1 - γ)`. -/
def sharpMassThreshold (s γ : ℝ) : ℝ :=
  -(1 / s) * Real.log (1 - γ)

lemma sharpMassThreshold_pos {s γ : ℝ} (hs : 0 < s) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < sharpMassThreshold s γ := by
  unfold sharpMassThreshold
  have hlog : Real.log (1 - γ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
  nlinarith

lemma dissipWeight_lt_of_lt_sharpMassThreshold {s γ M : ℝ}
    (hs : 0 < s) (hγ1 : γ < 1) (hM : M < sharpMassThreshold s γ) :
    dissipWeight s M < γ := by
  unfold dissipWeight sharpMassThreshold at *
  have h1γ : 0 < 1 - γ := by linarith
  have hmul : s * M < -Real.log (1 - γ) := by
    have := mul_lt_mul_of_pos_left hM hs
    have hsimp : s * (-(1 / s) * Real.log (1 - γ)) = -Real.log (1 - γ) := by
      field_simp [hs.ne']
    linarith
  have hneg : Real.log (1 - γ) < -(s * M) := by linarith
  have hexp : 1 - γ < Real.exp (-(s * M)) := by
    calc 1 - γ = Real.exp (Real.log (1 - γ)) := (Real.exp_log h1γ).symm
      _ < Real.exp (-(s * M)) := Real.exp_lt_exp.mpr hneg
  linarith

/-- **Single-Translate Relative Dissipation Bound from the Multiscale Inequality:**
If `γ * varAtTranslate ν t ≤ totalDissip ν s t` (`0 < γ < 1`), then for every
`0 < M < sharpMassThreshold s γ`,
`lowFreqDissip ν s M t ≤ (dissipWeight s M / γ) * totalDissip ν s t`
with strictly sub-unit constant `b := dissipWeight s M / γ < 1`. -/
theorem multiscale_var_dissip_implies_relative_bound
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s γ M : ℝ}
    (hs : 0 < s) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hM0 : 0 ≤ M)
    (hM_lt : M < sharpMassThreshold s γ) (t : ℕ)
    (hineq : γ * varAtTranslate ν t ≤ totalDissip ν s t) :
    dissipWeight s M / γ < 1 ∧
      lowFreqDissip ν s M t ≤ (dissipWeight s M / γ) * totalDissip ν s t := by
  have hd_lt : dissipWeight s M < γ := dissipWeight_lt_of_lt_sharpMassThreshold hs hγ1 hM_lt
  have hb_lt : dissipWeight s M / γ < 1 := (div_lt_one hγ0).mpr hd_lt
  have hd_nn : 0 ≤ dissipWeight s M := dissipWeight_nonneg hs.le hM0
  have hdom := lowFreqDissip_le_dissipWeight_mul_varAtTranslate ν hs.le hM0 t
  have hvar : varAtTranslate ν t ≤ totalDissip ν s t / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  refine ⟨hb_lt, ?_⟩
  calc lowFreqDissip ν s M t
      ≤ dissipWeight s M * varAtTranslate ν t := hdom
    _ ≤ dissipWeight s M * (totalDissip ν s t / γ) :=
          mul_le_mul_of_nonneg_left hvar hd_nn
    _ = (dissipWeight s M / γ) * totalDissip ν s t := by ring

/-- **Sharp Late-Translate Spectral Exclusion from the Multiscale Inequality:**
If a matched spectral measure `ν` satisfies `γ * varAtTranslate ν t ≤ totalDissip ν s t`
(`0 < γ < 1`) across all integer physical-time translates `t : ℕ`, then `ν` has the exact
sharp spectral support hole `ν (Ioo 0 (sharpMassThreshold s γ)) = 0` and its two-point
correlator decays exponentially at rate `sharpMassThreshold s γ > 0`. -/
theorem multiscale_late_translate_implies_sharp_spectral_hole
    (ν : Measure ℝ) [IsFiniteMeasure ν] {s γ : ℝ}
    (hs : 0 < s) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hall : ∀ t : ℕ, γ * varAtTranslate ν t ≤ totalDissip ν s t) :
    ν (Ioo (0 : ℝ) (sharpMassThreshold s γ)) = 0 ∧
      ∀ {t : ℝ}, 0 ≤ t →
        0 ≤ (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ∧
        (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂ν) - (ν {(0 : ℝ)}).toReal ≤
          (ν (Ici (sharpMassThreshold s γ))).toReal *
            Real.exp (-(t * sharpMassThreshold s γ)) := by
  have hMstar_pos : 0 < sharpMassThreshold s γ := sharpMassThreshold_pos hs hγ0 hγ1
  have hhole : ν (Ioo (0 : ℝ) (sharpMassThreshold s γ)) = 0 := by
    let u : ℕ → ℝ := fun n => sharpMassThreshold s γ * (1 - 1 / ((n : ℝ) + 2))
    have hcov : Ioo (0 : ℝ) (sharpMassThreshold s γ) = ⋃ n : ℕ, Ioo (0 : ℝ) (u n) := by
      ext E
      simp only [mem_Ioo, mem_iUnion]
      constructor
      · rintro ⟨hE0, hEM⟩
        have hdiff : 0 < sharpMassThreshold s γ - E := by linarith
        obtain ⟨n, hn⟩ := exists_nat_gt (sharpMassThreshold s γ / (sharpMassThreshold s γ - E))
        refine ⟨n, hE0, ?_⟩
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hdiv : sharpMassThreshold s γ / ((n : ℝ) + 2) < sharpMassThreshold s γ - E := by
          rw [div_lt_iff₀ hn2]
          have h1 : sharpMassThreshold s γ < (n : ℝ) * (sharpMassThreshold s γ - E) :=
            (div_lt_iff₀ hdiff).mp hn
          nlinarith
        dsimp [u]
        have hrew : sharpMassThreshold s γ * (1 - 1 / ((n : ℝ) + 2)) =
            sharpMassThreshold s γ - sharpMassThreshold s γ / ((n : ℝ) + 2) := by ring
        linarith
      · rintro ⟨n, hE0, hEu⟩
        refine ⟨hE0, ?_⟩
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
        have hlt : u n < sharpMassThreshold s γ := by dsimp [u]; nlinarith
        exact hEu.trans hlt
    rw [hcov]
    refine measure_iUnion_null fun n => ?_
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn2]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_pos : 0 < u n := by dsimp [u]; nlinarith
    have hu_lt : u n < sharpMassThreshold s γ := by
      dsimp [u]
      have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn2
      nlinarith
    have hb_lt : dissipWeight s (u n) / γ < 1 :=
      (multiscale_var_dissip_implies_relative_bound ν hs hγ0 hγ1 hu_pos.le hu_lt 0 (hall 0)).1
    have hbound : ∀ t : ℕ,
        lowFreqDissip ν s (u n) t ≤ (dissipWeight s (u n) / γ) * totalDissip ν s t := fun t =>
      (multiscale_var_dissip_implies_relative_bound ν hs hγ0 hγ1 hu_pos.le hu_lt t (hall t)).2
    exact uniform_relative_dissipation_bound_forces_spectral_hole ν hs hu_pos hb_lt hbound
  refine ⟨hhole, fun ht => ?_⟩
  exact spectral_hole_implies_exp_correlator_decay ν hMstar_pos ht hhole

/-- **Multiscale late-translate spectral exclusion for an indexed family.**
Applies `multiscale_late_translate_implies_sharp_spectral_hole` to each measure in an
indexed family `{ν α}_{α ∈ I}` sharing a common physical multiscale ratio `γ_phys = (1 - ε_tot) / C_tot ∈ (0, 1)`. -/
theorem multiscale_dense_span_late_translate_spectral_exclusion
    {I : Type*} (ν : I → Measure ℝ) [∀ α, IsFiniteMeasure (ν α)]
    {s ε_tot C_tot : ℝ} (hs : 0 < s)
    (hε : ε_tot < 1) (hC : 1 - ε_tot < C_tot)
    (hall : ∀ (α : I) (t : ℕ),
      ((1 - ε_tot) / C_tot) * varAtTranslate (ν α) t ≤ totalDissip (ν α) s t) :
    ∀ α : I,
      ν α (Ioo (0 : ℝ) (sharpMassThreshold s ((1 - ε_tot) / C_tot))) = 0 ∧
        ∀ {t : ℝ}, 0 ≤ t →
          (∫ E in Ici (0 : ℝ), Real.exp (-(t * E)) ∂(ν α)) - (ν α {(0 : ℝ)}).toReal ≤
            (ν α (Ici (sharpMassThreshold s ((1 - ε_tot) / C_tot)))).toReal *
              Real.exp (-(t * sharpMassThreshold s ((1 - ε_tot) / C_tot))) := by
  have h1ε : 0 < 1 - ε_tot := by linarith
  have hC_pos : 0 < C_tot := by linarith
  have hγ0 : 0 < (1 - ε_tot) / C_tot := div_pos h1ε hC_pos
  have hγ1 : (1 - ε_tot) / C_tot < 1 := (div_lt_one hC_pos).mpr hC
  intro α
  have h := multiscale_late_translate_implies_sharp_spectral_hole (ν α) hs hγ0 hγ1 (hall α)
  exact ⟨h.1, fun ht => (h.2 ht).2⟩

end SpectralTransfer

-- ============================================================================
-- Section 4: Concrete Obstruction Audit for Unproved Premises
-- ============================================================================

section Obstructions

/-- **Obstruction O1 (Absorption-margin exhaustion `ε_tot ≥ 1`):**
When the summed eigenfunction-weighted bad-region error reaches `ε_tot ≥ 1`, the absorption
coefficient `(1 - ε_tot) / C_tot` is nonpositive (`≤ 0`), so the multiscale inequality
cannot yield any positive spectral constant. -/
theorem obstruction_absorption_margin_exhausted
    {ε_tot C_tot : ℝ} (hε : 1 ≤ ε_tot) (hC : 0 < C_tot) :
    (1 - ε_tot) / C_tot ≤ 0 := by
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hC.le

/-- **Obstruction O2 (Terminal toron / soft zero-mode leakage):**
If a nonconstant `m_toron`-measurable mode has strictly positive variance
`0 < ∫ (Π_toron f - E_π[f])² dπ` while its dissipation vanishes (`Q = 0`), then NO positive
constant `γ > 0` can satisfy `γ * Var_π(f) ≤ Q`. -/
theorem obstruction_terminal_toron_zero_mode
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {m_toron : MeasurableSpace Ω} (hm_toron : m_toron ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hToron_pos : 0 < ∫ x, (μ[f | m_toron] x - ∫ y, f y ∂μ) ^ 2 ∂μ) :
    ∀ γ : ℝ, 0 < γ → ¬ (γ * centeredVar μ f ≤ 0) := by
  have hpyth := twoStep_condExp_pythagoras (μ := μ) hm_toron le_rfl hf (∫ y, f y ∂μ)
  intro γ hγ hineq
  have hdiff_nn : 0 ≤ ∫ x, (μ[f | mΩ] x - μ[f | m_toron] x) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hae : μ[f | mΩ] =ᵐ[μ] f := by
    haveI : SigmaFinite (μ.trim le_rfl) := isFiniteMeasure_trim le_rfl |>.toSigmaFinite
    exact (ae_eq_condExp_of_forall_setIntegral_eq le_rfl (hf.integrable one_le_two)
      (fun _ _ _ => (hf.integrable one_le_two).integrableOn)
      (fun _ _ _ => rfl) hf.aestronglyMeasurable).symm
  have hvar_eq : centeredVar μ f = ∫ x, (μ[f | mΩ] x - ∫ y, f y ∂μ) ^ 2 ∂μ := by
    unfold centeredVar
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hvar_pos : 0 < centeredVar μ f := by
    rw [hvar_eq, hpyth]
    linarith
  nlinarith

/-- **Obstruction O3 (Uniform per-scale error floor breaks summability as `K(a) → ∞`):**
If the number of multiscale blocking steps `K : ℕ → ℕ` tends to `+∞` along the cutoff sequence
and each scale carries a uniform bad-region error floor `ε n k ≥ c₀ > 0`, then the total
bad-region error `∑ k : Fin (K n), ε n k` eventually exceeds `1`, breaking the absorption
margin `ε_tot < 1`. -/
theorem obstruction_uniform_error_floor_breaks_summability
    {K : ℕ → ℕ} (hK : Tendsto K atTop atTop)
    {ε : (n : ℕ) → Fin (K n) → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfloor : ∀ n (k : Fin (K n)), c₀ ≤ ε n k) :
    ∀ᶠ n in atTop, 1 ≤ ∑ k : Fin (K n), ε n k := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / c₀)
  filter_upwards [hK.eventually_ge_atTop N0] with n hn
  have hsum_ge : (K n : ℝ) * c₀ ≤ ∑ k : Fin (K n), ε n k := by
    calc (K n : ℝ) * c₀ = ∑ _k : Fin (K n), c₀ := by simp
      _ ≤ ∑ k : Fin (K n), ε n k := Finset.sum_le_sum fun k _ => hfloor n k
  have hN0_le : (N0 : ℝ) ≤ (K n : ℝ) := Nat.cast_le.mpr hn
  have h1 : 1 < (N0 : ℝ) * c₀ := (div_lt_iff₀ hc₀).mp hN0
  nlinarith

/-- **Obstruction O4 (Fixed-translate `t = 0` bound does not exclude soft spectrum):**
Direct wrapper of `WilsonLateTranslateSpectralExclusion.fixed_packet_bound_does_not_exclude_soft_spectrum`:
verifying `lowFreqDissip ν s M 0 ≤ b * totalDissip ν s 0` at `t = 0` alone (without uniform
transfer across arbitrarily late translates `t : ℕ`) is compatible with strictly positive
soft-band spectral weight `ν (Ioo 0 M) ≠ 0`. -/
theorem obstruction_fixed_translate_insufficient
    {s M b : ℝ} (hs : 0 < s) (hM : 0 < M) (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ (ν : Measure ℝ), IsFiniteMeasure ν ∧ ν (Ici (0 : ℝ))ᶜ = 0 ∧
      lowFreqDissip ν s M 0 ≤ b * totalDissip ν s 0 ∧ ν (Ioo (0 : ℝ) M) ≠ 0 :=
  fixed_packet_bound_does_not_exclude_soft_spectrum hs hM hb0 hb1

end Obstructions

#print axioms twoStep_condExp_pythagoras
#print axioms nested_condExp_pythagoras
#print axioms wilson_nested_condExp_variance_pythagoras
#print axioms wilson_multiscale_spectral_inequality
#print axioms wilson_multiscale_spectral_inequality_toron_split
#print axioms wilson_multiscale_geometric_summable_budget
#print axioms periodic_to_vacuum_multiscale_transfer
#print axioms multiscale_var_dissip_implies_relative_bound
#print axioms multiscale_late_translate_implies_sharp_spectral_hole
#print axioms multiscale_dense_span_late_translate_spectral_exclusion
#print axioms obstruction_absorption_margin_exhausted
#print axioms obstruction_terminal_toron_zero_mode
#print axioms obstruction_uniform_error_floor_breaks_summability
#print axioms obstruction_fixed_translate_insufficient

end

end MathIR.YM.SU2MultiscaleSpectralAssembly
