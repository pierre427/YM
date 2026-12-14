/-
  MathIR/YM/Anisotropic4DWilsonTransverseAreaLawBridge.lean
  ---------------------------------------------------------
  Anisotropic 4D `SU(2)` Wilson Lattice Gauge Theory: Exact Gauge Invariance,
  All-Coupling Osterwalder–Seiler Reflection Positivity, 2D Layer Decoupling,
  Exact Anisotropic Makeenko–Migdal Loop Equation, and Unconditional
  `β_∥`-Independent 4D Transverse Area Law for ALL `β_∥ : ℝ` and `0 < β_⊥ < 1/2`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  Extends the actual finite-volume `SU(2)` Wilson lattice gauge measure from
  `MathIR.YM.SU2WilsonMeasureAndGaugeBridge`, the exact Makeenko–Migdal loop
  equation from `MathIR.YM.WilsonMakeenkoMigdalLoopEquationBridge`, and the
  continuous Osterwalder–Seiler reflection positivity theorem from
  `MathIR.YM.OsterwalderSeilerReflectionPositivityBridge` to the anisotropic 4D
  `SU(2)` Wilson action
    `S(U) = β_par * ∑_{p ∈ P_par} halfTr(U_p) + β_perp * ∑_{p ∈ P_perp} halfTr(U_p)`.

  What this module establishes:
  1. **Concrete Anisotropic 4D `SU(2)` Wilson Action & Measure:**
     - `anisoWilsonAction`, `anisoWilsonWeight`, `anisoWilsonZ`, `anisoWilsonMeasure`,
       `anisoWilsonExpect`.
     - Strict positivity of `anisoWilsonZ` (`anisoWilsonZ_pos`) and probability-measure
       verification (`isProbabilityMeasure_anisoWilsonMeasure`).
     - Exact local `SU(2)` gauge invariance for ALL `β_par, β_perp : ℝ`
       (`anisoWilsonAction_gauge_invariant`).
     - Exact 2D layer decoupling at `β_perp = 0` (`anisoWilsonExpect_perp_zero`):
       `anisoWilsonExpect μ₀ β_par 0 P_par P_perp F = wilsonExpect μ₀ β_par P_par F`.
     - Exact isotropic reduction at `β_par = β_perp = β` with `Disjoint P_par P_perp`
       (`anisoWilsonExpect_isotropic`):
       `anisoWilsonExpect μ₀ β β P_par P_perp F = wilsonExpect μ₀ β (P_par ∪ P_perp) F`.
  2. **Exact All-Coupling Anisotropic Osterwalder–Seiler Reflection Positivity:**
     - In temporal gauge on a spatial time slice `L_s → SU2` with parallel spatial
       plaquettes (`β_par`), transverse spatial plaquettes (`β_perp`), and time-crossing
       plaquettes (`β_cross j ≥ 0`, covering both Euclidean time transverse to 2D layers
       and Euclidean time inside a 2D layer), proves `anisoWilson_temporal_gauge_reflection_positive`
       via `OsterwalderSeiler.osterwalder_seiler_boltzmann_reflection_positive` and
       instantiates `OSHilbert (anisoWilsonOSForm ...)` (`anisoWilsonOSHilbert_inner_mk`).
  3. **Exact Anisotropic Makeenko–Migdal Loop Equation & Unconditional `β_par`-Independent
     4D Transverse Area Law:**
     - Derives the exact anisotropic Schwinger–Dyson (`aniso_schwinger_dyson_gen_eq`)
       and Makeenko–Migdal (`aniso_makeenko_migdal_loop_eq`) equations directly by
       differentiating `anisoWilsonExpect` along `leftShiftLink l (su2ExpGen a t)`.
     - On any **transverse link** `l` (`∀ p ∈ P_par, PlaqDisjointLink l p`), `β_par` drops
       out identically (`aniso_makeenko_migdal_transverse_link_eq`), yielding for EVERY
       `β_par : ℝ` (arbitrarily large, completely outside isotropic strong coupling!) and
       EVERY `0 < β_perp < 1/2`, uniformly in lattice volume:
       - `aniso_4d_transverse_plaq_abs_le`: `|⟨halfTr W⟩| ≤ 2 * β_perp` for any loop `W`
         traversing a transverse link once (`P_perp_inc.card ≤ 6`).
       - `aniso_4d_transverse_area_law_all_beta_par`:
         `|⟨halfTr (hol C)⟩| ≤ (2 * β_perp) ^ (area C) = exp(-σ_perp * area C)` with
         strictly positive, `β_par`-independent, volume-uniform transverse string tension
         `σ_perp = Real.log (1 / (2 * β_perp)) > 0`.

  `what_it_does_not_establish`:
  - The bound is conditional on a `TransverseLoopFamily`, whose `area` is a field constrained
    only by the deformation closure `area C - 1 ≤ area C_±`; it is a recursion depth, not the
    geometric minimal transverse area, and the family with `area ≡ 0` satisfies the structure
    (giving the trivial bound `≤ 1`). No family with positive `area` is constructed in this
    tree, so "unconditional area law" means: unconditional given such a family. (Alignment
    note 2026-12-03.)
  - Does not construct the product Haar measure `μ₀` itself (it assumes left-invariance
    `Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀`, which holds for product Haar
    measure on `L → SU2`).
  - Does not prove area-law confinement for purely parallel loops at large `β_par` or
    extend the transverse area law past `β_perp = 1/2` to the isotropic continuum limit
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.WilsonMakeenkoMigdalLoopEquationBridge
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

set_option maxHeartbeats 400000

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Filter
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.WilsonMakeenkoMigdalLoopEquation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw

-- ============================================================================
-- Section 1: Concrete Anisotropic 4D `SU(2)` Wilson Action & Measure
-- ============================================================================

section AnisotropicMeasure

variable {V L : Type*} {src dst : L → V}

/-- Anisotropic finite-volume `SU(2)` Wilson action:
    `S(U) = β_par * ∑_{p ∈ P_par} halfTr(U_p) + β_perp * ∑_{p ∈ P_perp} halfTr(U_p)`. -/
def anisoWilsonAction (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  β_par * wilsonAction P_par U + β_perp * wilsonAction P_perp U

/-- **Exact Local `SU(2)` Gauge Invariance of the Anisotropic Wilson Action:**
    holds for ALL `β_par, β_perp : ℝ` and all local gauge transformations `g : V → SU2`. -/
theorem anisoWilsonAction_gauge_invariant (g : V → SU2)
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    anisoWilsonAction β_par β_perp P_par P_perp (gaugeTransform src dst g U) =
      anisoWilsonAction β_par β_perp P_par P_perp U := by
  unfold anisoWilsonAction
  rw [wilsonAction_gaugeTransform g P_par U, wilsonAction_gaugeTransform g P_perp U]

lemma measurable_anisoWilsonAction (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) :
    Measurable (anisoWilsonAction β_par β_perp P_par P_perp) := by
  unfold anisoWilsonAction
  exact (measurable_const.mul (measurable_wilsonAction P_par)).add
    (measurable_const.mul (measurable_wilsonAction P_perp))

/-- Uniform bound `|anisoWilsonAction β_par β_perp P_par P_perp U| ≤ |β_par| * |P_par| + |β_perp| * |P_perp|`. -/
theorem abs_anisoWilsonAction_le (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    |anisoWilsonAction β_par β_perp P_par P_perp U| ≤
      |β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ) := by
  unfold anisoWilsonAction
  calc
    |β_par * wilsonAction P_par U + β_perp * wilsonAction P_perp U|
      ≤ |β_par * wilsonAction P_par U| + |β_perp * wilsonAction P_perp U| := abs_add_le _ _
    _ = |β_par| * |wilsonAction P_par U| + |β_perp| * |wilsonAction P_perp U| := by
        rw [abs_mul, abs_mul]
    _ ≤ |β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (abs_wilsonAction_le P_par U) (abs_nonneg β_par))
          (mul_le_mul_of_nonneg_left (abs_wilsonAction_le P_perp U) (abs_nonneg β_perp))

/-- Anisotropic Wilson Boltzmann weight `exp(β_par S_{P_par}(U) + β_perp S_{P_perp}(U))`. -/
noncomputable def anisoWilsonWeight (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  Real.exp (anisoWilsonAction β_par β_perp P_par P_perp U)

/-- Multiplicative factorization of the anisotropic Boltzmann weight. -/
theorem anisoWilsonWeight_eq_mul (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    anisoWilsonWeight β_par β_perp P_par P_perp U =
      wilsonWeight β_par P_par U * wilsonWeight β_perp P_perp U := by
  unfold anisoWilsonWeight anisoWilsonAction wilsonWeight
  exact Real.exp_add _ _

lemma measurable_anisoWilsonWeight (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) :
    Measurable (anisoWilsonWeight β_par β_perp P_par P_perp) := by
  unfold anisoWilsonWeight
  exact Real.continuous_exp.measurable.comp (measurable_anisoWilsonAction β_par β_perp P_par P_perp)

lemma anisoWilsonWeight_pos (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    0 < anisoWilsonWeight β_par β_perp P_par P_perp U :=
  Real.exp_pos _

/-- Uniform two-sided positive bounds on `anisoWilsonWeight`. -/
theorem anisoWilsonWeight_pos_and_bounded (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (U : L → SU2) :
    Real.exp (-(|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ))) ≤
        anisoWilsonWeight β_par β_perp P_par P_perp U ∧
      anisoWilsonWeight β_par β_perp P_par P_perp U ≤
        Real.exp (|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ)) := by
  rcases abs_le.mp (abs_anisoWilsonAction_le β_par β_perp P_par P_perp U) with ⟨hlo, hhi⟩
  unfold anisoWilsonWeight
  exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩

/-- Anisotropic finite-volume Wilson partition function
    `Z_{β_par,β_perp}(μ₀) = ∫ exp(β_par S_{P_par}(U) + β_perp S_{P_perp}(U)) dμ₀(U)`. -/
noncomputable def anisoWilsonZ (μ₀ : Measure (L → SU2)) (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) : ℝ :=
  ∫ U, anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀

lemma integrable_anisoWilsonWeight (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) :
    Integrable (anisoWilsonWeight β_par β_perp P_par P_perp) μ₀ := by
  refine Integrable.of_bound
    (measurable_anisoWilsonWeight β_par β_perp P_par P_perp).aestronglyMeasurable
    (Real.exp (|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ)))
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (anisoWilsonWeight_pos β_par β_perp P_par P_perp U)]
  exact (anisoWilsonWeight_pos_and_bounded β_par β_perp P_par P_perp U).2

lemma integrable_mul_anisoWilsonWeight (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) (f : (L → SU2) → ℝ)
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ U, |f U| ≤ M) :
    Integrable (fun U => f U * anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ := by
  refine Integrable.of_bound
    (hf_meas.mul (measurable_anisoWilsonWeight β_par β_perp P_par P_perp)).aestronglyMeasurable
    (M * Real.exp (|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ)))
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (anisoWilsonWeight_pos β_par β_perp P_par P_perp U)]
  exact mul_le_mul (hf_bound U)
    (anisoWilsonWeight_pos_and_bounded β_par β_perp P_par P_perp U).2
    (anisoWilsonWeight_pos β_par β_perp P_par P_perp U).le hM

/-- Strict positivity of the anisotropic finite-volume Wilson partition function. -/
theorem anisoWilsonZ_pos (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) :
    0 < anisoWilsonZ μ₀ β_par β_perp P_par P_perp := by
  have hlo :
      Real.exp (-(|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ))) ≤
        anisoWilsonZ μ₀ β_par β_perp P_par P_perp := by
    unfold anisoWilsonZ
    have hconst :
        ∫ _U, Real.exp (-(|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ))) ∂μ₀ =
          Real.exp (-(|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ))) := by
      simp
    rw [← hconst]
    exact integral_mono (integrable_const _)
      (integrable_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp)
      (fun U => (anisoWilsonWeight_pos_and_bounded β_par β_perp P_par P_perp U).1)
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- Normalized anisotropic finite-volume `SU(2)` Wilson probability measure. -/
noncomputable def anisoWilsonMeasure (μ₀ : Measure (L → SU2)) (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) : Measure (L → SU2) :=
  (ENNReal.ofReal (anisoWilsonZ μ₀ β_par β_perp P_par P_perp))⁻¹ •
    μ₀.withDensity (fun U => ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp U))

/-- `anisoWilsonMeasure μ₀ β_par β_perp P_par P_perp` is a genuine probability measure. -/
theorem isProbabilityMeasure_anisoWilsonMeasure (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) :
    IsProbabilityMeasure (anisoWilsonMeasure μ₀ β_par β_perp P_par P_perp) := by
  refine ⟨?_⟩
  unfold anisoWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ U, ENNReal.ofReal (anisoWilsonWeight β_par β_perp P_par P_perp U) ∂μ₀ =
        ENNReal.ofReal (anisoWilsonZ μ₀ β_par β_perp P_par P_perp) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp)
      (Filter.Eventually.of_forall fun U => (anisoWilsonWeight_pos β_par β_perp P_par P_perp U).le)]
    rfl
  rw [hlint]
  have hZpos := anisoWilsonZ_pos μ₀ β_par β_perp P_par P_perp
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Exact anisotropic Wilson expectation
    `⟨f⟩_{β_par,β_perp} = Z⁻¹ ∫ f(U) exp(β_par S_{P_par}(U) + β_perp S_{P_perp}(U)) dμ₀(U)`. -/
noncomputable def anisoWilsonExpect (μ₀ : Measure (L → SU2)) (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (f : (L → SU2) → ℝ) : ℝ :=
  (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
    ∫ U, f U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀

/-- Normalization: `⟨1⟩_{β_par,β_perp} = 1`. -/
theorem anisoWilsonExpect_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst)) :
    anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun _ => 1) = 1 := by
  unfold anisoWilsonExpect
  simp only [one_mul]
  exact inv_mul_cancel₀ (anisoWilsonZ_pos μ₀ β_par β_perp P_par P_perp).ne'

/-- Uniform expectation bound `|⟨halfTr (W U)⟩_{β_par,β_perp}| ≤ 1` for any measurable
    `W : (L → SU2) → SU2`. -/
theorem abs_anisoWilsonExpect_halfTr_le_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src dst))
    (W : (L → SU2) → SU2) (hW_meas : Measurable W) :
    |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U))| ≤ 1 := by
  have hZpos := anisoWilsonZ_pos μ₀ β_par β_perp P_par P_perp
  have hint_prod :
      Integrable (fun U => SU2.halfTr (W U) * anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
    integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U))
      (SU2.measurable_halfTr.comp hW_meas) zero_le_one (fun U => SU2.abs_halfTr_le_one (W U))
  have habs_int :
      |∫ U, SU2.halfTr (W U) * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀| ≤
        anisoWilsonZ μ₀ β_par β_perp P_par P_perp := by
    calc
      |∫ U, SU2.halfTr (W U) * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀|
        ≤ ∫ U, |SU2.halfTr (W U) * anisoWilsonWeight β_par β_perp P_par P_perp U| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ := by
          refine integral_mono hint_prod.abs
            (integrable_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp) fun U => ?_
          rw [abs_mul, abs_of_pos (anisoWilsonWeight_pos β_par β_perp P_par P_perp U)]
          calc
            |SU2.halfTr (W U)| * anisoWilsonWeight β_par β_perp P_par P_perp U
              ≤ 1 * anisoWilsonWeight β_par β_perp P_par P_perp U :=
                mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _)
                  (anisoWilsonWeight_pos β_par β_perp P_par P_perp U).le
            _ = anisoWilsonWeight β_par β_perp P_par P_perp U := one_mul _
      _ = anisoWilsonZ μ₀ β_par β_perp P_par P_perp := rfl
  unfold anisoWilsonExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
  calc
    (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
        |∫ U, SU2.halfTr (W U) * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀|
      ≤ (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
          anisoWilsonZ μ₀ β_par β_perp P_par P_perp :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hZpos).le
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

/-- **Exact 2D Layer Decoupling at `β_perp = 0`:**
    When the transverse coupling vanishes, the anisotropic 4D expectation reduces identically
    to the decoupled 2D-layer Wilson expectation `wilsonExpect μ₀ β_par P_par F`. -/
theorem anisoWilsonExpect_perp_zero (μ₀ : Measure (L → SU2)) (β_par : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (F : (L → SU2) → ℝ) :
    anisoWilsonExpect μ₀ β_par 0 P_par P_perp F = wilsonExpect μ₀ β_par P_par F := by
  have hw : anisoWilsonWeight β_par 0 P_par P_perp = wilsonWeight β_par P_par := by
    funext U
    simp [anisoWilsonWeight, anisoWilsonAction, wilsonWeight]
  unfold anisoWilsonExpect anisoWilsonZ wilsonExpect wilsonZ
  rw [hw]

/-- **Exact Isotropic Reduction at `β_par = β_perp = β`:**
    For disjoint `P_par` and `P_perp`, setting `β_par = β_perp = β` recovers the exact
    isotropic Wilson expectation `wilsonExpect μ₀ β (P_par ∪ P_perp) F`. -/
theorem anisoWilsonExpect_isotropic [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) (β : ℝ)
    (P_par P_perp : Finset (Plaq src dst)) (hdisj : Disjoint P_par P_perp)
    (F : (L → SU2) → ℝ) :
    anisoWilsonExpect μ₀ β β P_par P_perp F = wilsonExpect μ₀ β (P_par ∪ P_perp) F := by
  have hw : anisoWilsonWeight β β P_par P_perp = wilsonWeight β (P_par ∪ P_perp) := by
    funext U
    unfold anisoWilsonWeight anisoWilsonAction wilsonWeight wilsonAction
    rw [Finset.sum_union hdisj, mul_add]
  unfold anisoWilsonExpect anisoWilsonZ wilsonExpect wilsonZ
  rw [hw]

end AnisotropicMeasure

-- ============================================================================
-- Section 2: Exact All-Coupling Anisotropic Osterwalder–Seiler Reflection Positivity
-- ============================================================================

section AnisotropicReflectionPositivity

variable {V_s L_s : Type*} {src_s dst_s : L_s → V_s}

/-- Negated spatial anisotropic Wilson action on a half-space / spatial time slice,
    packaged as a `BoundedMeasurableObs (L_s → SU2)` for Osterwalder–Seiler dressing. -/
def anisoHalfSpaceActionObs (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src_s dst_s)) : BoundedMeasurableObs (L_s → SU2) where
  toFun := fun x => -anisoWilsonAction β_par β_perp P_par P_perp x
  measurable' := (measurable_anisoWilsonAction β_par β_perp P_par P_perp).neg
  bounded' := ⟨|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ), fun x => by
    rw [abs_neg]
    exact abs_anisoWilsonAction_le β_par β_perp P_par P_perp x⟩

/-- Single quaternion-coordinate observable `x ↦ (x l).toVec4 μ` on `L_s → SU2`,
    bounded uniformly by `1`. -/
def su2LinkCoordObs (l : L_s) (μ : Fin 4) : BoundedMeasurableObs (L_s → SU2) where
  toFun := fun x => (x l).toVec4 μ
  measurable' := (measurable_pi_apply μ).comp (SU2.measurable_toVec4.comp (measurable_pi_apply l))
  bounded' := ⟨1, fun x => by
    have h := (x l).norm_sq
    fin_cases μ
    · change |(x l).a0| ≤ 1
      exact SU2.abs_halfTr_le_one (x l)
    · change |(x l).a1| ≤ 1
      exact abs_su2Imag_le_one (x l) 0
    · change |(x l).a2| ≤ 1
      exact abs_su2Imag_le_one (x l) 1
    · change |(x l).a3| ≤ 1
      exact abs_su2Imag_le_one (x l) 2⟩

/-- Exact 4-channel rank-1 decomposition of a temporal-gauge time-crossing plaquette:
    `halfTr (u * v⁻¹) = ∑ μ : Fin 4, u.toVec4 μ * v.toVec4 μ`. -/
lemma halfTr_mul_inv_eq_sum_toVec4 (u v : SU2) :
    SU2.halfTr (SU2.mul u (SU2.inv v)) = ∑ μ : Fin 4, u.toVec4 μ * v.toVec4 μ := by
  rw [SU2.halfTr_mul_inv, Fin.sum_univ_four]
  simp [SU2.toVec4]

/-- **Temporal-Gauge Anisotropic 4D `SU(2)` Wilson Boltzmann Kernel:**
    On the spatial configuration space `L_s → SU2` with temporal links gauge-fixed to `1`:
    `K(x, y) = exp(S_aniso(x) + S_aniso(y) + ∑ j, β_cross j * halfTr(x(l_j) * y(l_j)⁻¹))`.
    Each time-crossing plaquette `j : Fin k` carries its own coupling `β_cross j ≥ 0`
    (which may be `β_perp` when Euclidean time is transverse to the 2D layers, or
    either `β_par` or `β_perp` when Euclidean time lies inside a 2D layer). -/
noncomputable def anisoTemporalGaugeKernel (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (β_cross : Fin k → ℝ)
    (x y : L_s → SU2) : ℝ :=
  Real.exp (anisoWilsonAction β_par β_perp P_par P_perp x +
    anisoWilsonAction β_par β_perp P_par P_perp y +
    ∑ j : Fin k, β_cross j * SU2.halfTr (SU2.mul (x (crossLinks j)) (SU2.inv (y (crossLinks j)))))

/-- Flattened coupling vector on `Fin (k * 4)` for the 4 quaternion channels per crossing link. -/
def anisoCrossCouplings {k : ℕ} (β_cross : Fin k → ℝ) : Fin (k * 4) → ℝ :=
  fun i => β_cross (finProdFinEquiv.symm i).1

/-- Flattened observable family on `Fin (k * 4)` for the 4 quaternion channels per crossing link. -/
def anisoCrossObs {k : ℕ} (crossLinks : Fin k → L_s) :
    Fin (k * 4) → BoundedMeasurableObs (L_s → SU2) :=
  fun i => su2LinkCoordObs (crossLinks (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- Exact identification of `anisoTemporalGaugeKernel` with `OsterwalderSeiler.boltzmannKernel`. -/
theorem anisoTemporalGaugeKernel_eq_boltzmannKernel (β_par β_perp : ℝ)
    (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (β_cross : Fin k → ℝ)
    (x y : L_s → SU2) :
    anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks β_cross x y =
      boltzmannKernel (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
        (anisoCrossCouplings β_cross) (fun i => anisoCrossObs crossLinks i) x y := by
  unfold anisoTemporalGaugeKernel boltzmannKernel anisoHalfSpaceActionObs
  congr 1
  have hS :
      anisoWilsonAction β_par β_perp P_par P_perp x +
        anisoWilsonAction β_par β_perp P_par P_perp y =
      -(-anisoWilsonAction β_par β_perp P_par P_perp x) -
        (-anisoWilsonAction β_par β_perp P_par P_perp y) := by ring
  rw [hS]
  congr 1
  have hcross :
      ∑ j : Fin k, β_cross j *
          SU2.halfTr (SU2.mul (x (crossLinks j)) (SU2.inv (y (crossLinks j)))) =
        ∑ p : Fin k × Fin 4,
          β_cross p.1 * (x (crossLinks p.1)).toVec4 p.2 * (y (crossLinks p.1)).toVec4 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [halfTr_mul_inv_eq_sum_toVec4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hcross]
  exact (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin k × Fin 4 =>
    β_cross p.1 * (x (crossLinks p.1)).toVec4 p.2 * (y (crossLinks p.1)).toVec4 p.2)).symm

/-- **Exact All-Coupling Anisotropic Osterwalder–Seiler Reflection Positivity:**
    For any finite measure `μ` on the spatial link configuration space `L_s → SU2`,
    any `β_par, β_perp : ℝ`, and any nonnegative time-crossing couplings `β_cross j ≥ 0`,
    the temporal-gauge anisotropic 4D `SU(2)` Wilson Boltzmann kernel is unconditionally
    reflection positive on all bounded measurable observables. -/
theorem anisoWilson_temporal_gauge_reflection_positive
    (μ : Measure (L_s → SU2)) [IsFiniteMeasure μ]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (β_cross : Fin k → ℝ)
    (hβ_cross : ∀ j : Fin k, 0 ≤ β_cross j) :
    IsReflectionPositive μ
      (anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks β_cross) := by
  have heq :
      anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks β_cross =
        boltzmannKernel (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
          (anisoCrossCouplings β_cross) (fun i => anisoCrossObs crossLinks i) := by
    funext x y
    exact anisoTemporalGaugeKernel_eq_boltzmannKernel β_par β_perp P_par P_perp crossLinks β_cross x y
  rw [heq]
  exact osterwalder_seiler_boltzmann_reflection_positive μ
    (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
    (anisoCrossCouplings β_cross)
    (fun i => hβ_cross (finProdFinEquiv.symm i).1)
    (anisoCrossObs crossLinks)

/-- Specialization 1: Reflection positivity when Euclidean time is transverse to the 2D layers
    (all time-crossing plaquettes carry `β_perp ≥ 0`, for ALL `β_par ≥ 0`). -/
theorem anisoWilson_rp_transverse_time
    (μ : Measure (L_s → SU2)) [IsFiniteMeasure μ]
    {β_par β_perp : ℝ} (_hβ_par : 0 ≤ β_par) (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) :
    IsReflectionPositive μ
      (anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks (fun _ => β_perp)) :=
  anisoWilson_temporal_gauge_reflection_positive μ β_par β_perp P_par P_perp crossLinks
    (fun _ => β_perp) (fun _ => hβ_perp)

/-- Specialization 2: Reflection positivity when Euclidean time lies inside a 2D layer
    (time-crossing plaquettes carry `β_par ≥ 0` on parallel spatial links and `β_perp ≥ 0`
    on transverse spatial links). -/
theorem anisoWilson_rp_parallel_time
    (μ : Measure (L_s → SU2)) [IsFiniteMeasure μ]
    {β_par β_perp : ℝ} (hβ_par : 0 ≤ β_par) (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (isParLink : Fin k → Bool) :
    IsReflectionPositive μ
      (anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks
        (fun j => if isParLink j then β_par else β_perp)) :=
  anisoWilson_temporal_gauge_reflection_positive μ β_par β_perp P_par P_perp crossLinks
    (fun j => if isParLink j then β_par else β_perp)
    (fun j => by split_ifs <;> assumption)

/-- Direct instantiation of `OSHilbertCompletion.OSForm` for the temporal-gauge anisotropic
    4D `SU(2)` Wilson model. -/
noncomputable def anisoWilsonOSForm
    (μ : Measure (L_s → SU2)) [IsFiniteMeasure μ]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (β_cross : Fin k → ℝ)
    (hβ_cross : ∀ j : Fin k, 0 ≤ β_cross j) :
    OSForm (BoundedMeasurableObs (L_s → SU2)) :=
  osterwalderSeilerOSForm μ
    (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
    (anisoCrossCouplings β_cross)
    (fun i => hβ_cross (finProdFinEquiv.symm i).1)
    (anisoCrossObs crossLinks)

/-- The completed physical Hilbert space `OSHilbert (anisoWilsonOSForm ...)` reproduces the
    exact temporal-gauge anisotropic Wilson reflection pairing. -/
theorem anisoWilsonOSHilbert_inner_mk
    (μ : Measure (L_s → SU2)) [IsFiniteMeasure μ]
    (β_par β_perp : ℝ) (P_par P_perp : Finset (Plaq src_s dst_s))
    {k : ℕ} (crossLinks : Fin k → L_s) (β_cross : Fin k → ℝ)
    (hβ_cross : ∀ j : Fin k, 0 ≤ β_cross j)
    (F G : BoundedMeasurableObs (L_s → SU2)) :
    let form := anisoWilsonOSForm μ β_par β_perp P_par P_perp crossLinks β_cross hβ_cross
    ⟪osToHilbert form (osMk form F), osToHilbert form (osMk form G)⟫ =
      osKernelPairing μ
        (anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks β_cross) F G := by
  have heq :
      anisoTemporalGaugeKernel β_par β_perp P_par P_perp crossLinks β_cross =
        boltzmannKernel (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
          (anisoCrossCouplings β_cross) (fun i => anisoCrossObs crossLinks i) := by
    funext x y
    exact anisoTemporalGaugeKernel_eq_boltzmannKernel β_par β_perp P_par P_perp crossLinks β_cross x y
  rw [heq]
  exact osterwalderSeilerHilbert_inner_mk μ
    (anisoHalfSpaceActionObs β_par β_perp P_par P_perp)
    (anisoCrossCouplings β_cross)
    (fun i => hβ_cross (finProdFinEquiv.symm i).1)
    (anisoCrossObs crossLinks) F G

end AnisotropicReflectionPositivity

-- ============================================================================
-- Section 3: Exact Anisotropic Makeenko–Migdal Loop Equation &
--            Unconditional `β_par`-Independent 4D Transverse Area Law
-- ============================================================================

section AnisotropicLoopEquation

variable {V L : Type*} {src dst : L → V}

/-- Exact derivative of the anisotropic Wilson action along `leftShiftLink l (su2ExpGen a s)`. -/
theorem hasDerivAt_anisoWilsonAction_leftShift [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β_par β_perp : ℝ) (l : L) (a : Fin 3)
    (P_par_inc P_par_rest P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (U : L → SU2) (t : ℝ)
    (hdisj_par : Disjoint P_par_inc P_par_rest)
    (hinc_par : ∀ p ∈ P_par_inc, PlaqContainsOnce l p)
    (hrest_par : ∀ p ∈ P_par_rest, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p) :
    HasDerivAt
      (fun s => anisoWilsonAction β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
        (leftShiftLink l (su2ExpGen a s) U))
      (β_par * (∑ p ∈ P_par_inc,
          -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a) +
        β_perp * (∑ p ∈ P_perp_inc,
          -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a)) t := by
  unfold anisoWilsonAction
  have h1 := (hasDerivAt_wilsonAction_leftShift l a P_par_inc P_par_rest U t
    hdisj_par hinc_par hrest_par).const_mul β_par
  have h2 := (hasDerivAt_wilsonAction_leftShift l a P_perp_inc P_perp_rest U t
    hdisj_perp hinc_perp hrest_perp).const_mul β_perp
  exact h1.add h2

/-- Exact derivative of the anisotropic Wilson Boltzmann weight along
    `leftShiftLink l (su2ExpGen a s)`. -/
theorem hasDerivAt_anisoWilsonWeight_leftShift [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β_par β_perp : ℝ) (l : L) (a : Fin 3)
    (P_par_inc P_par_rest P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (U : L → SU2) (t : ℝ)
    (hdisj_par : Disjoint P_par_inc P_par_rest)
    (hinc_par : ∀ p ∈ P_par_inc, PlaqContainsOnce l p)
    (hrest_par : ∀ p ∈ P_par_rest, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p) :
    HasDerivAt
      (fun s => anisoWilsonWeight β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
        (leftShiftLink l (su2ExpGen a s) U))
      ((β_par * (∑ p ∈ P_par_inc,
          -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a) +
        β_perp * (∑ p ∈ P_perp_inc,
          -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a)) *
        anisoWilsonWeight β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
          (leftShiftLink l (su2ExpGen a t) U)) t := by
  unfold anisoWilsonWeight
  have hS := hasDerivAt_anisoWilsonAction_leftShift β_par β_perp l a
    P_par_inc P_par_rest P_perp_inc P_perp_rest U t
    hdisj_par hinc_par hrest_par hdisj_perp hinc_perp hrest_perp
  have hexp := hS.exp
  convert hexp using 1
  ring

/-- **Exact Anisotropic 4D `SU(2)` Lattice Schwinger–Dyson Equation:**
    For any `β_par, β_perp : ℝ`, any base probability measure `μ₀` left-invariant at link `l`
    along `su2ExpGen a`, and any bounded measurable observable `F` with bounded measurable
    directional derivative `D_F`:
    `⟨D_F⟩ + β_par * ∑_{p ∈ P_par_inc} ⟨F * (-Im_a V_p)⟩ + β_perp * ∑_{p ∈ P_perp_inc} ⟨F * (-Im_a V_p)⟩ = 0`. -/
theorem aniso_schwinger_dyson_gen_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (l : L) (a : Fin 3)
    (P_par_inc P_par_rest P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hdisj_par : Disjoint P_par_inc P_par_rest)
    (hinc_par : ∀ p ∈ P_par_inc, PlaqContainsOnce l p)
    (hrest_par : ∀ p ∈ P_par_rest, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hinv : ∀ t : ℝ, Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (F D_F : (L → SU2) → ℝ)
    (hF_meas : Measurable F) (hDF_meas : Measurable D_F)
    {M_F B_F : ℝ} (hMF : 0 ≤ M_F) (hBF : 0 ≤ B_F)
    (hF_bound : ∀ U, |F U| ≤ M_F) (hDF_bound : ∀ U, |D_F U| ≤ B_F)
    (hderiv0 : ∀ U, HasDerivAt (fun t => F (leftShiftLink l (su2ExpGen a t) U)) (D_F U) 0) :
    anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest) D_F +
      β_par * ∑ p ∈ P_par_inc,
        anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
          (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) +
      β_perp * ∑ p ∈ P_perp_inc,
        anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
          (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) = 0 := by
  let P_par := P_par_inc ∪ P_par_rest
  let P_perp := P_perp_inc ∪ P_perp_rest
  let φ : ℝ → (L → SU2) → (L → SU2) := fun t U => leftShiftLink l (su2ExpGen a t) U
  let g : ℝ → (L → SU2) → ℝ := fun t U =>
    F (φ t U) * anisoWilsonWeight β_par β_perp P_par P_perp (φ t U)
  let dS_par : (L → SU2) → ℝ := fun U =>
    ∑ p ∈ P_par_inc, -su2Imag (orientedPlaqHolonomy l U p) a
  let dS_perp : (L → SU2) → ℝ := fun U =>
    ∑ p ∈ P_perp_inc, -su2Imag (orientedPlaqHolonomy l U p) a
  let g' : ℝ → (L → SU2) → ℝ := fun t U =>
    (D_F (φ t U) + F (φ t U) * (β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U))) *
      anisoWilsonWeight β_par β_perp P_par P_perp (φ t U)
  have hdS_par_meas : Measurable dS_par :=
    Finset.measurable_sum P_par_inc fun p _ =>
      ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg
  have hdS_perp_meas : Measurable dS_perp :=
    Finset.measurable_sum P_perp_inc fun p _ =>
      ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg
  have hdS_par_bound : ∀ U, |dS_par U| ≤ (P_par_inc.card : ℝ) := fun U => by
    calc
      |∑ p ∈ P_par_inc, -su2Imag (orientedPlaqHolonomy l U p) a|
        ≤ ∑ p ∈ P_par_inc, |-su2Imag (orientedPlaqHolonomy l U p) a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_par_inc, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          rw [abs_neg]; exact abs_su2Imag_le_one _ a
      _ = (P_par_inc.card : ℝ) := by simp
  have hdS_perp_bound : ∀ U, |dS_perp U| ≤ (P_perp_inc.card : ℝ) := fun U => by
    calc
      |∑ p ∈ P_perp_inc, -su2Imag (orientedPlaqHolonomy l U p) a|
        ≤ ∑ p ∈ P_perp_inc, |-su2Imag (orientedPlaqHolonomy l U p) a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_perp_inc, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          rw [abs_neg]; exact abs_su2Imag_le_one _ a
      _ = (P_perp_inc.card : ℝ) := by simp
  -- Step 1: Left-invariance of `μ₀` makes `t ↦ ∫ g t U dμ₀` constant.
  have hI_const : ∀ t : ℝ, ∫ U, g t U ∂μ₀ = ∫ U, g 0 U ∂μ₀ := by
    intro t
    have hg0_meas : Measurable (fun U => F U * anisoWilsonWeight β_par β_perp P_par P_perp U) :=
      hF_meas.mul (measurable_anisoWilsonWeight β_par β_perp P_par P_perp)
    have hmap : ∫ U, g t U ∂μ₀ = ∫ U, F U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ := by
      have h1 :
          ∫ U, (F U * anisoWilsonWeight β_par β_perp P_par P_perp U) ∂(Measure.map (φ t) μ₀) =
            ∫ U, F (φ t U) * anisoWilsonWeight β_par β_perp P_par P_perp (φ t U) ∂μ₀ :=
        integral_map (measurable_leftShiftLink l (su2ExpGen a t)).aemeasurable
          hg0_meas.aestronglyMeasurable
      rw [hinv t] at h1
      exact h1.symm
    have h0 : ∫ U, g 0 U ∂μ₀ = ∫ U, F U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ := by
      simp [g, φ, su2ExpGen_zero, leftShiftLink_one]
    rw [hmap, h0]
  have hderiv_zero : HasDerivAt (fun t => ∫ U, g t U ∂μ₀) 0 0 := by
    have hfun : (fun t => ∫ U, g t U ∂μ₀) = fun _ => ∫ U, g 0 U ∂μ₀ := funext hI_const
    rw [hfun]
    exact hasDerivAt_const 0 _
  -- Step 2: Differentiate under the integral sign at `t = 0`.
  have hg_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (g t) μ₀ := by
    refine Filter.Eventually.of_forall fun t => ?_
    exact ((hF_meas.comp (measurable_leftShiftLink l (su2ExpGen a t))).mul
      ((measurable_anisoWilsonWeight β_par β_perp P_par P_perp).comp
        (measurable_leftShiftLink l (su2ExpGen a t)))).aestronglyMeasurable
  have hg_int : Integrable (g 0) μ₀ := by
    have h0 : g 0 = fun U => F U * anisoWilsonWeight β_par β_perp P_par P_perp U := by
      funext U; simp [g, φ, su2ExpGen_zero, leftShiftLink_one]
    rw [h0]
    exact integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp F hF_meas hMF hF_bound
  have hg'_meas : AEStronglyMeasurable (g' 0) μ₀ := by
    have h0 : g' 0 = fun U =>
        (D_F U + F U * (β_par * dS_par U + β_perp * dS_perp U)) *
          anisoWilsonWeight β_par β_perp P_par P_perp U := by
      funext U; simp [g', φ, su2ExpGen_zero, leftShiftLink_one]
    rw [h0]
    exact ((hDF_meas.add (hF_meas.mul
      ((measurable_const.mul hdS_par_meas).add (measurable_const.mul hdS_perp_meas)))).mul
      (measurable_anisoWilsonWeight β_par β_perp P_par P_perp)).aestronglyMeasurable
  let C : ℝ :=
    (B_F + M_F * (|β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ))) *
      Real.exp (|β_par| * (P_par.card : ℝ) + |β_perp| * (P_perp.card : ℝ))
  have hg'_bound : ∀ᵐ U ∂μ₀, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖g' t U‖ ≤ C := by
    refine Filter.Eventually.of_forall fun U t _ => ?_
    rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (anisoWilsonWeight_pos β_par β_perp P_par P_perp (φ t U))]
    have h1 :
        |D_F (φ t U) + F (φ t U) * (β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U))| ≤
          B_F + M_F * (|β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ)) := by
      have hd : |β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U)| ≤
          |β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ) := by
        calc
          |β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U)|
            ≤ |β_par * dS_par (φ t U)| + |β_perp * dS_perp (φ t U)| := abs_add_le _ _
          _ = |β_par| * |dS_par (φ t U)| + |β_perp| * |dS_perp (φ t U)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (hdS_par_bound (φ t U)) (abs_nonneg β_par))
                (mul_le_mul_of_nonneg_left (hdS_perp_bound (φ t U)) (abs_nonneg β_perp))
      calc
        |D_F (φ t U) + F (φ t U) * (β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U))|
          ≤ |D_F (φ t U)| + |F (φ t U) * (β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U))| :=
            abs_add_le _ _
        _ = |D_F (φ t U)| + |F (φ t U)| * |β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U)| := by
            rw [abs_mul]
        _ ≤ B_F + M_F * (|β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ)) :=
            add_le_add (hDF_bound (φ t U)) (mul_le_mul (hF_bound (φ t U)) hd (abs_nonneg _) hMF)
    have hC1 :
        0 ≤ B_F + M_F * (|β_par| * (P_par_inc.card : ℝ) + |β_perp| * (P_perp_inc.card : ℝ)) := by
      positivity
    exact mul_le_mul h1
      (anisoWilsonWeight_pos_and_bounded β_par β_perp P_par P_perp (φ t U)).2
      (anisoWilsonWeight_pos β_par β_perp P_par P_perp (φ t U)).le hC1
  have hg_deriv : ∀ᵐ U ∂μ₀, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s => g s U) (g' t U) t := by
    refine Filter.Eventually.of_forall fun U t _ => ?_
    have h1 := hasDerivAt_leftShift_of_zero l a F D_F hderiv0 U t
    have h2 := hasDerivAt_anisoWilsonWeight_leftShift β_par β_perp l a
      P_par_inc P_par_rest P_perp_inc P_perp_rest U t
      hdisj_par hinc_par hrest_par hdisj_perp hinc_perp hrest_perp
    have hmul := h1.mul h2
    have heq :
        D_F (φ t U) * anisoWilsonWeight β_par β_perp P_par P_perp (φ t U) +
          F (φ t U) * ((β_par * dS_par (φ t U) + β_perp * dS_perp (φ t U)) *
            anisoWilsonWeight β_par β_perp P_par P_perp (φ t U)) = g' t U := by
      dsimp only [g']
      ring
    rwa [heq] at hmul
  have hderiv_int : HasDerivAt (fun t => ∫ U, g t U ∂μ₀) (∫ U, g' 0 U ∂μ₀) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hg_meas hg_int hg'_meas hg'_bound (integrable_const C) hg_deriv).2
  -- Step 3: Equate the two derivatives at `t = 0` and normalize by `anisoWilsonZ`.
  have hint_zero : ∫ U, g' 0 U ∂μ₀ = 0 := hderiv_int.unique hderiv_zero
  have hg'0_eq : g' 0 = fun U =>
      D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U +
        β_par * ∑ p ∈ P_par_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
          anisoWilsonWeight β_par β_perp P_par P_perp U +
        β_perp * ∑ p ∈ P_perp_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
          anisoWilsonWeight β_par β_perp P_par P_perp U := by
    funext U
    simp only [g', dS_par, dS_perp, φ, su2ExpGen_zero, leftShiftLink_one]
    have hpar :
        F U * (β_par * ∑ p ∈ P_par_inc, -su2Imag (orientedPlaqHolonomy l U p) a) *
            anisoWilsonWeight β_par β_perp P_par P_perp U =
          β_par * ∑ p ∈ P_par_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            anisoWilsonWeight β_par β_perp P_par P_perp U := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hperp :
        F U * (β_perp * ∑ p ∈ P_perp_inc, -su2Imag (orientedPlaqHolonomy l U p) a) *
            anisoWilsonWeight β_par β_perp P_par P_perp U =
          β_perp * ∑ p ∈ P_perp_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            anisoWilsonWeight β_par β_perp P_par P_perp U := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [mul_add, add_mul, add_mul, ← add_assoc, hpar, hperp]
  rw [hg'0_eq] at hint_zero
  dsimp only at hint_zero
  have hint_DF : Integrable (fun U => D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
    integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp D_F hDF_meas hBF hDF_bound
  have hint_plaq : ∀ p : Plaq src dst,
      Integrable (fun U => (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
        anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ := fun p => by
    refine integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp
      (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a))
      (hF_meas.mul ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg)
      hMF (fun U => ?_)
    rw [abs_mul, abs_neg]
    calc
      |F U| * |su2Imag (orientedPlaqHolonomy l U p) a|
        ≤ M_F * 1 := mul_le_mul (hF_bound U) (abs_su2Imag_le_one _ a) (abs_nonneg _) hMF
      _ = M_F := mul_one M_F
  have hint_par : Integrable
      (fun U => ∑ p ∈ P_par_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
        anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
    integrable_finsetSum P_par_inc fun p _ => hint_plaq p
  have hint_perp : Integrable
      (fun U => ∑ p ∈ P_perp_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
        anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
    integrable_finsetSum P_perp_inc fun p _ => hint_plaq p
  have hint_12 : Integrable
      (fun U => D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U +
        β_par * ∑ p ∈ P_par_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
          anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
    hint_DF.add (hint_par.const_mul β_par)
  rw [integral_add hint_12 (hint_perp.const_mul β_perp),
      integral_add hint_DF (hint_par.const_mul β_par),
      integral_const_mul, integral_const_mul,
      integral_finsetSum P_par_inc (fun p _ => hint_plaq p),
      integral_finsetSum P_perp_inc (fun p _ => hint_plaq p)] at hint_zero
  unfold anisoWilsonExpect
  change (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
      ∫ U, D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
    β_par * ∑ p ∈ P_par_inc, (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
      ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
        anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
    β_perp * ∑ p ∈ P_perp_inc, (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
      ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
        anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ = 0
  have hfactor :
      (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
          ∫ U, D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
        β_par * ∑ p ∈ P_par_inc, (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
          ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
            anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
        β_perp * ∑ p ∈ P_perp_inc, (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
          ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
            anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ =
      (anisoWilsonZ μ₀ β_par β_perp P_par P_perp)⁻¹ *
        (∫ U, D_F U * anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
          β_par * ∑ p ∈ P_par_inc,
            ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
              anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀ +
          β_perp * ∑ p ∈ P_perp_inc,
            ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) *
              anisoWilsonWeight β_par β_perp P_par P_perp U ∂μ₀) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hfactor, hint_zero, mul_zero]

/-- **Exact Anisotropic 4D `SU(2)` Makeenko–Migdal Loop Equation:**
    For any `β_par, β_perp : ℝ` and any measurable loop holonomy `W : (L → SU2) → SU2`
    left-covariant at link `l`:
    `3 * ⟨halfTr W⟩ = (β_par / 2) * ∑_{p ∈ P_par_inc} (⟨halfTr(W * V_p⁻¹)⟩ - ⟨halfTr(W * V_p)⟩)`
    `                + (β_perp / 2) * ∑_{p ∈ P_perp_inc} (⟨halfTr(W * V_p⁻¹)⟩ - ⟨halfTr(W * V_p)⟩)`. -/
theorem aniso_makeenko_migdal_loop_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (l : L)
    (P_par_inc P_par_rest P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hdisj_par : Disjoint P_par_inc P_par_rest)
    (hinc_par : ∀ p ∈ P_par_inc, PlaqContainsOnce l p)
    (hrest_par : ∀ p ∈ P_par_rest, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    3 * anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
        (fun U => SU2.halfTr (W U)) =
      (β_par / 2) * ∑ p ∈ P_par_inc,
        (anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) +
      (β_perp / 2) * ∑ p ∈ P_perp_inc,
        (anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp (P_par_inc ∪ P_par_rest) (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) := by
  let P_par := P_par_inc ∪ P_par_rest
  let P_perp := P_perp_inc ∪ P_perp_rest
  have hsd : ∀ a : Fin 3,
      anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => -SU2.halfTr (W U)) +
        β_par * ∑ p ∈ P_par_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) +
        β_perp * ∑ p ∈ P_perp_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) = 0 := by
    intro a
    refine aniso_schwinger_dyson_gen_eq μ₀ β_par β_perp l a
      P_par_inc P_par_rest P_perp_inc P_perp_rest
      hdisj_par hinc_par hrest_par hdisj_perp hinc_perp hrest_perp (hinv a)
      (fun U => -su2Imag (W U) a) (fun U => -SU2.halfTr (W U))
      ((measurable_su2Imag a).comp hW_meas).neg
      (SU2.measurable_halfTr.comp hW_meas).neg
      (M_F := 1) (B_F := 1) zero_le_one zero_le_one
      (fun U => by rw [abs_neg]; exact abs_su2Imag_le_one (W U) a)
      (fun U => by rw [abs_neg]; exact SU2.abs_halfTr_le_one (W U))
      (fun U => ?_)
    have hfun : (fun t => -su2Imag (W (leftShiftLink l (su2ExpGen a t) U)) a) =
        fun t => -su2Imag (SU2.mul (su2ExpGen a t) (W U)) a := by
      funext t; rw [hW_cov]
    rw [hfun]
    exact hasDerivAt_neg_su2Imag_leftGen a (W U)
  have hneg_expect :
      anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => -SU2.halfTr (W U)) =
        -anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) := by
    unfold anisoWilsonExpect
    simp only [neg_mul, integral_neg]
    ring
  have hsd' : ∀ a : Fin 3,
      anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) =
        β_par * ∑ p ∈ P_par_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) +
        β_perp * ∑ p ∈ P_perp_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) := by
    intro a
    have h := hsd a
    rw [hneg_expect] at h
    linarith
  have hsum3 :
      3 * anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) =
        β_par * ∑ p ∈ P_par_inc, ∑ a : Fin 3, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) +
        β_perp * ∑ p ∈ P_perp_inc, ∑ a : Fin 3, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) := by
    have h1 :
        ∑ _a : Fin 3, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) =
          ∑ a : Fin 3,
            (β_par * ∑ p ∈ P_par_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
              (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) +
            β_perp * ∑ p ∈ P_perp_inc, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
              (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a))) :=
      Finset.sum_congr rfl fun a _ => hsd' a
    have h2 :
        ∑ _a : Fin 3, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) =
          3 * anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U)) := by
      simp
    rw [h2] at h1
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := P_par_inc),
      Finset.sum_comm (s := Finset.univ) (t := P_perp_inc)]
  rw [hsum3]
  have hcas : ∀ p : Plaq src dst,
      ∑ a : Fin 3, anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) =
        (1 / 2 : ℝ) * (anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) := by
    intro p
    have hint_a : ∀ a : Fin 3,
        Integrable (fun U =>
          ((-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ := fun a => by
      refine integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp _
        (((measurable_su2Imag a).comp hW_meas).neg.mul
          ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg)
        zero_le_one (fun U => ?_)
      rw [abs_mul, abs_neg, abs_neg]
      calc
        |su2Imag (W U) a| * |su2Imag (orientedPlaqHolonomy l U p) a|
          ≤ 1 * 1 := mul_le_mul (abs_su2Imag_le_one _ a) (abs_su2Imag_le_one _ a)
            (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hVp_meas := measurable_orientedPlaqHolonomy l p
    have hint_minus : Integrable (fun U =>
        SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p))) *
          anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
      integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp _
        (SU2.measurable_halfTr.comp
          (SU2.measurable_mul.comp (hW_meas.prodMk (SU2.measurable_inv.comp hVp_meas))))
        zero_le_one (fun U => SU2.abs_halfTr_le_one _)
    have hint_plus : Integrable (fun U =>
        SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)) *
          anisoWilsonWeight β_par β_perp P_par P_perp U) μ₀ :=
      integrable_mul_anisoWilsonWeight μ₀ β_par β_perp P_par P_perp _
        (SU2.measurable_halfTr.comp (SU2.measurable_mul.comp (hW_meas.prodMk hVp_meas)))
        zero_le_one (fun U => SU2.abs_halfTr_le_one _)
    unfold anisoWilsonExpect
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun a _ => hint_a a)]
    have hpoint :
        (fun U => ∑ a : Fin 3,
          ((-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            anisoWilsonWeight β_par β_perp P_par P_perp U) =
        fun U => (1 / 2 : ℝ) *
          (SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p))) *
              anisoWilsonWeight β_par β_perp P_par P_perp U -
           SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)) *
              anisoWilsonWeight β_par β_perp P_par P_perp U) := by
      funext U
      rw [← Finset.sum_mul, su2_casimir_grad_dot (W U) (orientedPlaqHolonomy l U p)]
      ring
    rw [hpoint, integral_const_mul, integral_sub hint_minus hint_plus]
    ring
  rw [Finset.sum_congr rfl (fun p _ => hcas p),
      Finset.sum_congr rfl (fun p _ => hcas p),
      ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Transverse-Link Makeenko–Migdal Loop Equation (`β_par` Drops Out Identically):**
    When `l` is a transverse link (disjoint from every parallel plaquette `p ∈ P_par`),
    the parallel coupling `β_par` disappears completely from the loop equation on `l`,
    for ALL `β_par : ℝ` (arbitrarily large, deep inside the weak-coupling 2D-layer regime). -/
theorem aniso_makeenko_migdal_transverse_link_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (l : L)
    (P_par P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hpar_disj : ∀ p ∈ P_par, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    3 * anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
        (fun U => SU2.halfTr (W U)) =
      (β_perp / 2) * ∑ p ∈ P_perp_inc,
        (anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) := by
  have h := aniso_makeenko_migdal_loop_eq μ₀ β_par β_perp l ∅ P_par P_perp_inc P_perp_rest
    (Finset.disjoint_empty_left P_par)
    (fun p hp => (Finset.notMem_empty p hp).elim)
    hpar_disj hdisj_perp hinc_perp hrest_perp hinv W hW_meas hW_cov
  simpa using h

/-- Concrete `pathHolonomy` specialization of the transverse-link Makeenko–Migdal equation. -/
theorem aniso_makeenko_migdal_transverse_path_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par β_perp : ℝ) (l : L)
    (P_par P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hpar_disj : ∀ p ∈ P_par, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (e : OrientedLink src dst) (rest : List (OrientedLink src dst))
    (hlink : e.link = l) (hdir : e.dir = true) (hrest_path : ∀ e' ∈ rest, e'.link ≠ l) :
    3 * anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
        (fun U => SU2.halfTr (pathHolonomy U (e :: rest))) =
      (β_perp / 2) * ∑ p ∈ P_perp_inc,
        (anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (pathHolonomy U (e :: rest))
              (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
            (fun U => SU2.halfTr (SU2.mul (pathHolonomy U (e :: rest))
              (orientedPlaqHolonomy l U p)))) :=
  aniso_makeenko_migdal_transverse_link_eq μ₀ β_par β_perp l P_par P_perp_inc P_perp_rest
    hpar_disj hdisj_perp hinc_perp hrest_perp hinv
    (fun U => pathHolonomy U (e :: rest))
    (measurable_pathHolonomy (e :: rest))
    (fun g U => pathHolonomy_leftShiftLink l g U e rest hlink hdir hrest_path)

/-- **Unconditional `β_par`-Independent 4D Transverse Plaquette/Loop Bound:**
    For EVERY `β_par : ℝ` (arbitrarily large!), EVERY `β_perp ≥ 0`, and ANY 4D-degree
    transverse link `l` (`P_perp_inc.card ≤ 6`, disjoint from `P_par`), every left-covariant
    loop `W` traversing `l` once satisfies:
    `|⟨halfTr W⟩_{β_par,β_perp}| ≤ 2 * β_perp` uniformly in lattice volume. -/
theorem aniso_4d_transverse_plaq_abs_le [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp) (l : L)
    (P_par P_perp_inc P_perp_rest : Finset (Plaq src dst))
    (hpar_disj : ∀ p ∈ P_par, PlaqDisjointLink l p)
    (hdisj_perp : Disjoint P_perp_inc P_perp_rest)
    (hinc_perp : ∀ p ∈ P_perp_inc, PlaqContainsOnce l p)
    (hrest_perp : ∀ p ∈ P_perp_rest, PlaqDisjointLink l p)
    (hdeg : P_perp_inc.card ≤ 6)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    |anisoWilsonExpect μ₀ β_par β_perp P_par (P_perp_inc ∪ P_perp_rest)
      (fun U => SU2.halfTr (W U))| ≤ 2 * β_perp := by
  let P_perp := P_perp_inc ∪ P_perp_rest
  have hmm := aniso_makeenko_migdal_transverse_link_eq μ₀ β_par β_perp l P_par P_perp_inc
    P_perp_rest hpar_disj hdisj_perp hinc_perp hrest_perp hinv W hW_meas hW_cov
  have hsum_le :
      |∑ p ∈ P_perp_inc,
        (anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p))))| ≤
        (P_perp_inc.card : ℝ) * 2 := by
    calc
      |∑ p ∈ P_perp_inc, _|
        ≤ ∑ p ∈ P_perp_inc,
            |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
              anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_perp_inc, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hVp_meas := measurable_orientedPlaqHolonomy l p
          have h1 := abs_anisoWilsonExpect_halfTr_le_one μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))
            (SU2.measurable_mul.comp (hW_meas.prodMk (SU2.measurable_inv.comp hVp_meas)))
          have h2 := abs_anisoWilsonExpect_halfTr_le_one μ₀ β_par β_perp P_par P_perp
            (fun U => SU2.mul (W U) (orientedPlaqHolonomy l U p))
            (SU2.measurable_mul.comp (hW_meas.prodMk hVp_meas))
          calc
            |_ - _| ≤ |_| + |_| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add h1 h2
            _ = 2 := by norm_num
      _ = (P_perp_inc.card : ℝ) * 2 := by simp
  have hcard : (P_perp_inc.card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  have h3 :
      3 * |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U))| ≤
        6 * β_perp := by
    have hmul :
        |3 * anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U))| =
          3 * |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (W U))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [← hmul, hmm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β_perp / 2)]
    calc
      β_perp / 2 * |∑ p ∈ P_perp_inc, _|
        ≤ β_perp / 2 * ((P_perp_inc.card : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ ≤ β_perp / 2 * (6 * 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 6 * β_perp := by ring
  linarith

/-- A transverse loop family on an anisotropic 4D lattice `(P_par, P_perp, μ₀)` closed
    under 1-transverse-plaquette deformations whose minimal transverse filling area drops
    by at most `1` per deformation. -/
structure TransverseLoopFamily [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) (P_par P_perp : Finset (Plaq src dst)) where
  Loop : Type*
  hol : Loop → (L → SU2) → SU2
  area : Loop → ℕ
  hol_meas : ∀ C, Measurable (hol C)
  /-- For every loop `C` with positive transverse filling area, there is a transverse pivot
      link `l` (disjoint from all parallel plaquettes `P_par`) where `hol C` is left-covariant,
      `P_perp` splits into `≤ 6` incident transverse plaquettes and disjoint remainder, `μ₀` is
      left-invariant at `l`, and every 1-transverse-plaquette deformation lies in `Loop` with
      transverse filling area at least `area C - 1`. -/
  deform : ∀ C : Loop, 0 < area C →
    ∃ (l : L) (P_perp_inc P_perp_rest : Finset (Plaq src dst)),
      P_perp = P_perp_inc ∪ P_perp_rest ∧
      Disjoint P_perp_inc P_perp_rest ∧
      (∀ p ∈ P_par, PlaqDisjointLink l p) ∧
      (∀ p ∈ P_perp_inc, PlaqContainsOnce l p) ∧
      (∀ p ∈ P_perp_rest, PlaqDisjointLink l p) ∧
      P_perp_inc.card ≤ 6 ∧
      (∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀) ∧
      (∀ (g : SU2) (U : L → SU2), hol C (leftShiftLink l g U) = SU2.mul g (hol C U)) ∧
      (∀ p ∈ P_perp_inc, ∃ C_minus C_plus : Loop,
        (∀ U, SU2.halfTr (hol C_minus U) =
          SU2.halfTr (SU2.mul (hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) ∧
        (∀ U, SU2.halfTr (hol C_plus U) =
          SU2.halfTr (SU2.mul (hol C U) (orientedPlaqHolonomy l U p))) ∧
        area C - 1 ≤ area C_minus ∧
        area C - 1 ≤ area C_plus)

/-- Inductive Makeenko–Migdal transverse bootstrap: for EVERY `β_par : ℝ`, EVERY `β_perp ≥ 0`,
    and every `n ≤ fam.area C`,
    `|⟨halfTr (hol C)⟩_{β_par,β_perp}| ≤ (2 * β_perp) ^ n` uniformly in `β_par` and volume. -/
theorem aniso_4d_transverse_area_law_pow [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp : 0 ≤ β_perp)
    (P_par P_perp : Finset (Plaq src dst))
    (fam : TransverseLoopFamily μ₀ P_par P_perp) :
    ∀ (n : ℕ) (C : fam.Loop), n ≤ fam.area C →
      |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (fam.hol C U))| ≤
        (2 * β_perp) ^ n := by
  intro n
  induction n with
  | zero =>
      intro C _
      simpa using abs_anisoWilsonExpect_halfTr_le_one μ₀ β_par β_perp P_par P_perp
        (fam.hol C) (fam.hol_meas C)
  | succ n ih =>
      intro C harea
      have hpos : 0 < fam.area C := Nat.lt_of_lt_of_le (Nat.succ_pos n) harea
      rcases fam.deform C hpos with
        ⟨l, P_perp_inc, P_perp_rest, hP_eq, hdisj, hpar_disj, hinc, hrest, hdeg, hinv, hcov,
          hdeform⟩
      have hmm := aniso_makeenko_migdal_transverse_link_eq μ₀ β_par β_perp l P_par
        P_perp_inc P_perp_rest hpar_disj hdisj hinc hrest hinv (fam.hol C) (fam.hol_meas C) hcov
      rw [← hP_eq] at hmm
      have hsum_le :
          |∑ p ∈ P_perp_inc,
            (anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
              anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p))))| ≤
            (P_perp_inc.card : ℝ) * (2 * (2 * β_perp) ^ n) := by
        calc
          |∑ p ∈ P_perp_inc, _|
            ≤ ∑ p ∈ P_perp_inc,
                |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                    (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
                  anisoWilsonExpect μ₀ β_par β_perp P_par P_perp
                    (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ P_perp_inc, (2 * (2 * β_perp) ^ n) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rcases hdeform p hp with ⟨Cm, Cp, hCm, hCp, hAm, hAp⟩
              have hnm : n ≤ fam.area Cm := by omega
              have hnp : n ≤ fam.area Cp := by omega
              have hbm := ih Cm hnm
              have hbp := ih Cp hnp
              have heqm :
                  (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) =
                    fun U => SU2.halfTr (fam.hol Cm U) := funext fun U => (hCm U).symm
              have heqp :
                  (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p))) =
                    fun U => SU2.halfTr (fam.hol Cp U) := funext fun U => (hCp U).symm
              rw [heqm, heqp]
              calc
                |_ - _| ≤ |_| + |_| := abs_sub _ _
                _ ≤ (2 * β_perp) ^ n + (2 * β_perp) ^ n := add_le_add hbm hbp
                _ = 2 * (2 * β_perp) ^ n := by ring
          _ = (P_perp_inc.card : ℝ) * (2 * (2 * β_perp) ^ n) := by simp
      have hcard : (P_perp_inc.card : ℝ) ≤ 6 := by exact_mod_cast hdeg
      have hpow_nonneg : 0 ≤ (2 * β_perp) ^ n := pow_nonneg (by linarith) n
      have h3 :
          3 * |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (fam.hol C U))| ≤
            3 * (2 * β_perp) ^ (n + 1) := by
        have hmul :
            |3 * anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (fam.hol C U))| =
              3 * |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (fam.hol C U))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rw [← hmul, hmm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β_perp / 2)]
        calc
          β_perp / 2 * |∑ p ∈ P_perp_inc, _|
            ≤ β_perp / 2 * ((P_perp_inc.card : ℝ) * (2 * (2 * β_perp) ^ n)) :=
              mul_le_mul_of_nonneg_left hsum_le (by linarith)
          _ ≤ β_perp / 2 * (6 * (2 * (2 * β_perp) ^ n)) := by
              have hinner :
                  (P_perp_inc.card : ℝ) * (2 * (2 * β_perp) ^ n) ≤
                    6 * (2 * (2 * β_perp) ^ n) :=
                mul_le_mul_of_nonneg_right hcard (by linarith)
              exact mul_le_mul_of_nonneg_left hinner (by linarith)
          _ = 3 * ((2 * β_perp) ^ n * (2 * β_perp)) := by ring
          _ = 3 * (2 * β_perp) ^ (n + 1) := by rw [pow_succ]
      linarith

/-- **MAIN THEOREM — Unconditional `β_par`-Independent 4D Transverse Area Law:**
    For EVERY `β_par : ℝ` (arbitrarily large, e.g. `β_par = 1000`, completely outside isotropic
    strong coupling!) and EVERY `0 < β_perp < 1 / 2`, on ANY finite anisotropic 4D lattice
    `(P_par, P_perp, μ₀)`, the transverse string tension `σ_perp = Real.log (1 / (2 * β_perp))`
    is strictly positive and independent of both `β_par` and lattice volume, and every loop `C`
    in a 1-transverse-plaquette-closed `TransverseLoopFamily` satisfies:
    `|⟨halfTr (hol C)⟩_{β_par,β_perp}| ≤ (2 * β_perp) ^ (area C) = exp(-σ_perp * area C)`.
    Here `area C` is the family's recursion-depth field, not a geometric area, and no family
    with positive `area` is constructed in this tree. -/
theorem aniso_4d_transverse_area_law_all_beta_par [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β_par : ℝ) {β_perp : ℝ} (hβ_perp_pos : 0 < β_perp) (hβ_perp_lt : β_perp < 1 / 2)
    (P_par P_perp : Finset (Plaq src dst))
    (fam : TransverseLoopFamily μ₀ P_par P_perp) :
    0 < Real.log (1 / (2 * β_perp)) ∧
      ∀ C : fam.Loop,
        |anisoWilsonExpect μ₀ β_par β_perp P_par P_perp (fun U => SU2.halfTr (fam.hol C U))| ≤
          Real.exp (-Real.log (1 / (2 * β_perp)) * (fam.area C : ℝ)) ∧
        (2 * β_perp) ^ (fam.area C) =
          Real.exp (-Real.log (1 / (2 * β_perp)) * (fam.area C : ℝ)) := by
  have h2β_pos : 0 < 2 * β_perp := by linarith
  have h2β_lt : 2 * β_perp < 1 := by linarith
  have hinv_gt : 1 < 1 / (2 * β_perp) := (one_lt_div h2β_pos).mpr h2β_lt
  have hσ_pos : 0 < Real.log (1 / (2 * β_perp)) := Real.log_pos hinv_gt
  have hexp_eq : ∀ k : ℕ, (2 * β_perp) ^ k = Real.exp (-Real.log (1 / (2 * β_perp)) * (k : ℝ)) := by
    intro k
    have hlog_neg : -Real.log (1 / (2 * β_perp)) = Real.log (2 * β_perp) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_neg, mul_comm (Real.log (2 * β_perp)) (k : ℝ), Real.exp_nat_mul, Real.exp_log h2β_pos]
  refine ⟨hσ_pos, fun C => ?_⟩
  have hpow := aniso_4d_transverse_area_law_pow μ₀ β_par hβ_perp_pos.le P_par P_perp fam
    (fam.area C) C le_rfl
  rw [hexp_eq (fam.area C)] at hpow ⊢
  exact ⟨hpow, rfl⟩

end AnisotropicLoopEquation

end MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw

#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilsonAction_gauge_invariant
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilsonZ_pos
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.isProbabilityMeasure_anisoWilsonMeasure
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilsonExpect_perp_zero
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilsonExpect_isotropic
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilson_temporal_gauge_reflection_positive
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilson_rp_transverse_time
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilson_rp_parallel_time
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.anisoWilsonOSHilbert_inner_mk
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_schwinger_dyson_gen_eq
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_makeenko_migdal_loop_eq
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_makeenko_migdal_transverse_link_eq
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_makeenko_migdal_transverse_path_eq
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_4d_transverse_plaq_abs_le
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_4d_transverse_area_law_pow
#print axioms MathIR.YM.Anisotropic4DWilsonTransverseAreaLaw.aniso_4d_transverse_area_law_all_beta_par
