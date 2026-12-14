/-
  MathIR/YM/SU2OttoReznikoffConcreteGibbsBridge.lean
  --------------------------------------------------
  Concrete Multi-Link Conditional-Variance / Otto–Reznikoff Inequality, Exact
  `SU(2)` Geodesic Differentiation of `heatBathOp`, Mixed-Hessian Cross-Derivative
  Norm Bound, and Direct Downstream Wiring into `SU24DBlockOttoReznikoffGapBridge`
  on the Actual Finite-Volume 4D `SU(2)` Wilson Gibbs Measure
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings under
  `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Constructive Yang–Mills Directive Classification: **Category C / D**.
  Addresses the core open analytical gap in `SU24DBlockOttoReznikoffGapBridge.lean`
  (`what_it_does_not_establish`); the final gap theorems still take the per-link
  conditional Poincaré, sweep-recursion and sweep-tail inputs as hypotheses. Works
  directly on the actual finite-volume product-Haar
  `SU(2)` Wilson Gibbs measure `μ = wilsonMeasure (prodHaar (Fin N)) β P`:

  1. **Section 1 — Exact Conditional Variance, Law of Total Variance, and Telescoping
     Sweep Identity on `μ = wilsonMeasure (prodHaar (Fin N)) β P`:**
     - Defines `condExpectLink β P i F := heatBathOp su2Haar β P i F`,
       `condVarLink β P i F U := E_i[(F - E_i F)^2](U)`, and
       `condCovLink β P i F G U := E_i[(F - E_i F)(G - E_i G)](U)`.
     - Proves `condVarLink_eq_expect_sq_sub_sq` (`Var_i(F) = E_i(F^2) - (E_i F)^2`),
       `condVarLink_nonneg`, `measurable_condVarLink`, and exact DLR `L²`-orthogonality
       `∫ U, condVarLink β P i F U ∂μ = ∫ U, (F U - E_i F U)^2 ∂μ`.
     - Proves the exact **Law of Total Variance** on `μ`:
       `probVariance μ F = (∫ U, condVarLink β P i F U ∂μ) + probVariance μ (E_i F)`.
     - Proves the exact **Marton / Efron–Stein Telescoping Sweep Variance Identity**
       for single and iterated sequential heat-bath sweeps `partialSweep` / `fullSweep`:
       `probVariance μ F - probVariance μ ((fullSweep β P)^[M] F) = ∑ m, ∑ i, E_μ[Var_i(F_{m,i})]`.

  2. **Section 2 — Exact `SU(2)` Geodesic Differentiation of `heatBathOp`,
     Mixed-Hessian Cross-Derivative Bound, and Universal `S³` Covariance Cap:**
     - Defines exact unit-speed `SU(2)` 1-parameter subgroups `su2Exp a ha t` and
       link-wise geodesic perturbations `perturbLink U j a ha t`.
     - Proves the exact **Mixed-Hessian / Cross-Derivative Norm Bound** on the actual
       `SU(2)` Wilson plaquette action `H(U) = β * wilsonAction P U`:
       for any distinct links `i ≠ j` in a simple plaquette complex `P`,
       `|∇_{i, b} ∇_{j, a} (β * wilsonAction P U)| ≤ |β| * (sharedPlaqs P i j).card`,
       via unit-norm quaternion tangent vectors `vec4NormSq = 1`.
     - Proves the exact **Universal `S³` Conditional-Variance Cap** for `∇_{j, a} (β H_i)`
       by directly calling `SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedVar_inner4_le_quarter`:
       `su2TiltedVar β S_i (∇_{j, a} (β H_i)) ≤ (1 / 4) * β^2 * (sharedPlaqs P i j).card^2`.
     - Proves the exact **Otto–Reznikoff Conditional-Expectation Differentiation Formula**
       on `μ = wilsonMeasure (prodHaar (Fin N)) β P`:
       `d/dt|_{t=0} (E_i F)(perturbLink U j a ha t) = E_i[∇_{j, a} F](U) + Cov_i(F, ∇_{j, a} (β H_i))(U)`,
       and deduces the concrete interaction bound with `κ_{ij} = su2Dobrushin β P i j = (1/2) * |β| * |sharedPlaqs P i j|`:
       `|∇_{j, a} (E_i F)(U)| ≤ E_i[|∇_{j, a} F|](U) + κ_{ij} * √(Var_i(F)(U))`
       (and the Poincaré-sharpened form `(|β| * |sharedPlaqs P i j| / √λ_i) * √(Var_i(F)(U))`).

  3. **Section 3 — `L²(μ)` Gradient Commutation, Iterated Sweep `ℓ²` Minkowski
     Contraction, and Concrete Global Otto–Reznikoff Poincaré Inequality on `μ`:**
     - Combines the single-link conditional Poincaré inequality
       `λ_i * Var_i(F) ≤ E_i[|∇_i F|^2]` with `L²(μ)` Minkowski + Jensen + DLR invariance
       to prove `g_j(E_i F) ≤ g_j(F) + (κ_{ij} / √λ_i) * g_i(F)` (`j ≠ i`), `g_i(E_i F) = 0`.
     - Proves the exact **Iterated Sweep `ℓ²(Fin M)` Minkowski Contraction Lemma**:
       `w_M j := √(∑ m : Fin M, (d m j)^2)` satisfies `w_M j ≤ g j + ∑ k, C k j * w_M k`
       for EVERY `M : ℕ`, with `Var_μ(F) - Var_μ((fullSweep)^[M] F) ≤ ∑ j, (w_M j)^2 / λ_j`.
     - Eliminates the sweep tail `Var_μ((fullSweep)^[M] F) → 0` via pigeonhole +
       variance monotonicity against ANY finite-volume qualitative Poincaré constant
       `C_fin < ∞` (which drops out completely from the final volume-independent gap!).
     - Proves BOTH:
       (a) direct wiring into `SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_probMeasure_poincare`, and
       (b) the sharp Schur-test / `DobrushinUniformVolumePoincare` Otto–Reznikoff
           global Poincaré inequality `λ_min * (1 - ρ)^2 * probVariance μ F ≤ ∑ j, (g j)^2`.

  4. **Section 4 — Direct Downstream Instantiation in Both Physical 4D `SU(2)` Regimes:**
     - Concrete interaction matrix `su2OttoReznikoffKappa β P := su2Dobrushin β P`
       with 4D hypercubic row sum `≤ 9 * |β|` and 4D temporal-gauge row sum `≤ 7 * |β|`.
     - **Strong-coupling regime (`λ_min = 3`, `su2Full3DGap (z i) ≥ 3`):**
       - Direct instantiation of `SU24DBlockOttoReznikoffGapBridge.su2_4d_block_gap_all_beta_of_small_hessian`
         for `9 * |β| < 3` (`|β| < 1/3`, 4D hypercubic) and `7 * |β| < 3` (`|β| < 3/7`, temporal gauge).
       - Volume-independent concrete sweep Poincaré spectral gap, conditional on the
         single-link conditional Poincaré input `hsingle_poinc`, the sweep recursions
         `hrec0`/`hrecS` and the sweep-tail bound `htail` (all hypotheses of
         `su2_4d_strong_coupling_concrete_poincare_gap`),
         `3 * (1 - 3 * √3 * |β|)^2 > 0` for `|β| < √3 / 9 ≈ 0.19245` (4D hypercubic)
         and `3 * (1 - 7 * |β| / √3)^2 > 0` for `|β| < √3 / 7 ≈ 0.24744` (temporal gauge).
     - **Large-field-suppressed small-field regime (`λ_i = su2Full3DGap (z i) ≥ 5 * β - 4`):**
       - Direct instantiation of `SU24DBlockOttoReznikoffGapBridge.su2_4d_axial_block_linear_in_beta_gap`
         and the concrete sweep Poincaré theorem yielding a spectral gap growing linearly in `β`
         (`((5 - α) * β - 4)^2 / (5 * β - 4) > 0` and `(5 - α) * β - 4 > 0`) whenever
         the effective interaction row sum satisfies `∑ j, κ_{ij} ≤ α * β` (`0 ≤ α < 5`, `β > 4 / (5 - α)`).

  `what_it_does_not_establish`:
  - In the weak-coupling small-field regime (`β → ∞`), the raw un-gauge-fixed 4D
    plaquette count gives `∑_{j ≠ i} |sharedPlaqs P i j| ≤ 18` (`α = 9` for the universal
    `S³` cap or `α = 18` for the raw mixed-Hessian), which exceeds `5`; establishing `α < 5`
    for an axial/coarse-block gauge-fixed effective action and controlling the large-field
    complement `{‖S_i‖ < 5}` remain open.
  - Does not construct the 4D continuum limit `a → 0` or the 4D continuum Yang–Mills
    mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU24DBlockOttoReznikoffGapBridge
import MathIR.YM.SU2WilsonGlauberHeatBathUniformGapBridge
import MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter Set
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.SU24DBlockOttoReznikoffGapBridge
open MathIR.YM.DobrushinUniformVolumePoincare

namespace MathIR.YM.SU2OttoReznikoffConcreteGibbs

noncomputable section

-- ============================================================================
-- Section 1: Conditional Variance, Law of Total Variance, and Telescoping
--            Sweep Identity on `μ = wilsonMeasure (prodHaar (Fin N)) β P`
-- ============================================================================

section ConditionalVarianceAndTelescoping

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Concrete single-link conditional expectation on `wilsonMeasure (prodHaar (Fin N)) β P`:
    `E_i(F) := heatBathOp su2Haar β P i F`. -/
def condExpectLink (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  heatBathOp su2Haar β P i F

/-- Concrete single-link conditional variance on `wilsonMeasure (prodHaar (Fin N)) β P`:
    `Var_i(F)(U) := E_i[(F - E_i(F)(U))^2](U)`. -/
def condVarLink (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) : ℝ :=
  heatBathOp su2Haar β P i (fun W => (F W - condExpectLink β P i F U) ^ 2) U

/-- Concrete single-link conditional covariance on `wilsonMeasure (prodHaar (Fin N)) β P`:
    `Cov_i(F, G)(U) := E_i[(F - E_i(F)(U)) * (G - E_i(G)(U))](U)`. -/
def condCovLink (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (F G : (Fin N → SU2) → ℝ) (U : Fin N → SU2) : ℝ :=
  heatBathOp su2Haar β P i
    (fun W => (F W - condExpectLink β P i F U) * (G W - condExpectLink β P i G U)) U

/-- Helper: `|x| ≤ M → x^2 ≤ M^2`. -/
private lemma sq_le_sq_of_abs_le {x M : ℝ} (h : |x| ≤ M) : x ^ 2 ≤ M ^ 2 := by
  calc
    x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    _ ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) h

/-- Helper: integrability of a bounded measurable function on `wilsonMeasure (prodHaar (Fin N)) β P`. -/
lemma integrable_wilsonMeasure_of_bound (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    Integrable F (wilsonMeasure (prodHaar (Fin N)) β P) := by
  haveI : IsProbabilityMeasure (wilsonMeasure (prodHaar (Fin N)) β P) :=
    isProbabilityMeasure_wilsonMeasure _ β P
  exact Integrable.of_bound hF.aestronglyMeasurable M
    (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hF_bd U)

/-- Exact identity `Var_i(F)(U) = E_i(F^2)(U) - (E_i(F)(U))^2` for any bounded measurable `F`. -/
theorem condVarLink_eq_expect_sq_sub_sq (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    condVarLink β P i F U =
      condExpectLink β P i (fun W => (F W) ^ 2) U - (condExpectLink β P i F U) ^ 2 := by
  haveI : IsProbabilityMeasure (condWilsonMeasure su2Haar β P i U) :=
    isProbabilityMeasure_condWilsonMeasure su2Haar β P i U
  set μ_i := condWilsonMeasure su2Haar β P i U
  set m := condExpectLink β P i F U
  have hFi : Integrable (fun u => F (Function.update U i u)) μ_i :=
    integrable_condWilsonMeasure_of_bound su2Haar β P i U
      (hF.comp (measurable_update_link i U)) (fun u => hF_bd _)
  have hF2i : Integrable (fun u => (F (Function.update U i u)) ^ 2) μ_i :=
    integrable_condWilsonMeasure_of_bound su2Haar β P i U
      ((hF.comp (measurable_update_link i U)).pow_const 2)
      (fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq_of_abs_le (hF_bd (Function.update U i u)))
  have hm_eq : m = ∫ u, F (Function.update U i u) ∂μ_i := by
    dsimp [m, condExpectLink, heatBathOp]
    exact (integral_condWilsonMeasure_eq su2Haar β P i U _).symm
  have hlhs : condVarLink β P i F U = ∫ u, (F (Function.update U i u) - m) ^ 2 ∂μ_i := by
    unfold condVarLink heatBathOp
    exact (integral_condWilsonMeasure_eq su2Haar β P i U _).symm
  have hrhs : condExpectLink β P i (fun W => (F W) ^ 2) U =
      ∫ u, (F (Function.update U i u)) ^ 2 ∂μ_i := by
    unfold condExpectLink heatBathOp
    exact (integral_condWilsonMeasure_eq su2Haar β P i U _).symm
  rw [hlhs, hrhs]
  have hpt : (fun u => (F (Function.update U i u) - m) ^ 2) =
      fun u => ((F (Function.update U i u)) ^ 2 - (2 * m) * F (Function.update U i u)) + m ^ 2 := by
    funext u; ring
  have hsub : Integrable (fun u => (F (Function.update U i u)) ^ 2 - (2 * m) * F (Function.update U i u)) μ_i :=
    hF2i.sub (hFi.const_mul (2 * m))
  rw [hpt, integral_add hsub (integrable_const _), integral_sub hF2i (hFi.const_mul (2 * m)),
      integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← hm_eq]
  ring

/-- Nonnegativity of `condVarLink β P i F U` for every `F` and `U`. -/
theorem condVarLink_nonneg (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) :
    0 ≤ condVarLink β P i F U := by
  unfold condVarLink heatBathOp
  rw [← integral_condWilsonMeasure_eq]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Jensen's inequality for `condExpectLink`: `(E_i(F)(U))^2 ≤ E_i(F^2)(U)`. -/
theorem sq_condExpectLink_le (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    (condExpectLink β P i F U) ^ 2 ≤ condExpectLink β P i (fun W => (F W) ^ 2) U := by
  have hnn := condVarLink_nonneg β P i F U
  rw [condVarLink_eq_expect_sq_sub_sq β P i hF hF_bd U] at hnn
  linarith

/-- Measurability of `condVarLink β P i F` for every bounded measurable `F`. -/
theorem measurable_condVarLink (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    Measurable (condVarLink β P i F) := by
  have hfun : condVarLink β P i F =
      fun U => condExpectLink β P i (fun W => (F W) ^ 2) U - (condExpectLink β P i F U) ^ 2 :=
    funext fun U => condVarLink_eq_expect_sq_sub_sq β P i hF hF_bd U
  rw [hfun]
  exact (measurable_heatBathOp su2Haar β P i (hF.pow_const 2)).sub
    ((measurable_heatBathOp su2Haar β P i hF).pow_const 2)

/-- Uniform bound on `condVarLink β P i F`: `|Var_i(F)(U)| ≤ M^2` when `|F| ≤ M`. -/
theorem abs_condVarLink_le (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    |condVarLink β P i F U| ≤ M ^ 2 := by
  have hnn := condVarLink_nonneg β P i F U
  rw [abs_of_nonneg hnn, condVarLink_eq_expect_sq_sub_sq β P i hF hF_bd U]
  have hF2_bd : ∀ W, |(F W) ^ 2| ≤ M ^ 2 := fun W => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq_of_abs_le (hF_bd W)
  have hE2 := (abs_le.mp (abs_heatBathOp_le su2Haar β P i (hF.pow_const 2) hF2_bd U)).2
  dsimp [condExpectLink]
  nlinarith [sq_nonneg (heatBathOp su2Haar β P i F U)]

/-- **Exact `L²`-Projection Identity for `condVarLink` on `μ = wilsonMeasure (prodHaar (Fin N)) β P`:**
    `∫ U, Var_i(F)(U) ∂μ = ∫ U, (F U - E_i(F)(U))^2 ∂μ`. -/
theorem integral_wilsonMeasure_condVarLink_eq (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∫ U, condVarLink β P i F U ∂(wilsonMeasure (prodHaar (Fin N)) β P) =
      ∫ U, (F U - condExpectLink β P i F U) ^ 2 ∂(wilsonMeasure (prodHaar (Fin N)) β P) := by
  set μ := wilsonMeasure (prodHaar (Fin N)) β P
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_wilsonMeasure _ β P
  set E := condExpectLink β P i F
  have hE_meas : Measurable E := measurable_heatBathOp su2Haar β P i hF
  have hE_bd : ∀ U, |E U| ≤ M := fun U => abs_heatBathOp_le su2Haar β P i hF hF_bd U
  have hE_indep : ∀ U u, E (Function.update U i u) = E U :=
    fun U u => heatBathOp_update_self su2Haar β P i F U u
  have hF2_bd : ∀ U, |(F U) ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hF_bd U)
  have hE2_bd : ∀ U, |(E U) ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hE_bd U)
  have hFE_bd : ∀ U, |F U * E U| ≤ M ^ 2 := fun U => by
    rw [abs_mul]; nlinarith [hF_bd U, hE_bd U, abs_nonneg (F U), abs_nonneg (E U)]
  -- Step 1: `∫ E_i(F^2) ∂μ = ∫ F^2 ∂μ` by DLR invariance.
  have hI1 : ∫ U, condExpectLink β P i (fun W => (F W) ^ 2) U ∂μ = ∫ U, (F U) ^ 2 ∂μ :=
    integral_wilsonMeasure_heatBathOp su2Haar β P i (hF.pow_const 2) hF2_bd
  -- Step 2: `∫ F * E_i(F) ∂μ = ∫ (E_i(F))^2 ∂μ` by factorization + DLR invariance.
  have hI2 : ∫ U, F U * E U ∂μ = ∫ U, (E U) ^ 2 ∂μ := by
    have h1 := integral_wilsonMeasure_heatBathOp su2Haar β P i (F := fun W => F W * E W)
      (hF.mul hE_meas) hFE_bd
    have hfun : heatBathOp su2Haar β P i (fun W => F W * E W) = fun U => (E U) ^ 2 := by
      funext U
      rw [heatBathOp_mul_of_indep su2Haar β P i F E hE_indep U]
      dsimp [E, condExpectLink]; ring
    rw [hfun] at h1
    exact h1.symm
  -- Step 3: Expand both sides and compare.
  have hF2_int : Integrable (fun U => (F U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hF.pow_const 2) hF2_bd
  have hE2_int : Integrable (fun U => (E U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hE_meas.pow_const 2) hE2_bd
  have hFE_int : Integrable (fun U => F U * E U) μ :=
    integrable_wilsonMeasure_of_bound β P (hF.mul hE_meas) hFE_bd
  have hEF2_int : Integrable (condExpectLink β P i (fun W => (F W) ^ 2)) μ :=
    integrable_wilsonMeasure_of_bound β P (measurable_heatBathOp su2Haar β P i (hF.pow_const 2))
      (fun U => abs_heatBathOp_le su2Haar β P i (hF.pow_const 2) hF2_bd U)
  have hvar_fun : condVarLink β P i F =
      fun U => condExpectLink β P i (fun W => (F W) ^ 2) U - (E U) ^ 2 :=
    funext fun U => condVarLink_eq_expect_sq_sub_sq β P i hF hF_bd U
  have hdiff_fun : (fun U => (F U - E U) ^ 2) =
      fun U => ((F U) ^ 2 - 2 * (F U * E U)) + (E U) ^ 2 := by
    funext U; ring
  have hsub_int : Integrable (fun U => (F U) ^ 2 - 2 * (F U * E U)) μ :=
    hF2_int.sub (hFE_int.const_mul 2)
  rw [hvar_fun, integral_sub hEF2_int hE2_int, hI1,
      hdiff_fun, integral_add hsub_int hE2_int,
      integral_sub hF2_int (hFE_int.const_mul 2), integral_const_mul, hI2]
  ring

/-- **Exact Law of Total Variance (Pythagorean Decomposition) on `wilsonMeasure (prodHaar (Fin N)) β P`:**
    `probVariance μ F = (∫ U, condVarLink β P i F U ∂μ) + probVariance μ (condExpectLink β P i F)`. -/
theorem law_of_total_variance_wilsonMeasure (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F =
      (∫ U, condVarLink β P i F U ∂(wilsonMeasure (prodHaar (Fin N)) β P)) +
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) (condExpectLink β P i F) := by
  set μ := wilsonMeasure (prodHaar (Fin N)) β P
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_wilsonMeasure _ β P
  set E := condExpectLink β P i F
  set m := ∫ U, F U ∂μ
  have hE_meas : Measurable E := measurable_heatBathOp su2Haar β P i hF
  have hE_bd : ∀ U, |E U| ≤ M := fun U => abs_heatBathOp_le su2Haar β P i hF hF_bd U
  have hm_eq : ∫ U, E U ∂μ = m :=
    integral_wilsonMeasure_heatBathOp su2Haar β P i hF hF_bd
  have hF2_bd : ∀ U, |(F U) ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hF_bd U)
  have hE2_bd : ∀ U, |(E U) ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hE_bd U)
  have hF_int : Integrable F μ := integrable_wilsonMeasure_of_bound β P hF hF_bd
  have hE_int : Integrable E μ := integrable_wilsonMeasure_of_bound β P hE_meas hE_bd
  have hF2_int : Integrable (fun U => (F U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hF.pow_const 2) hF2_bd
  have hE2_int : Integrable (fun U => (E U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hE_meas.pow_const 2) hE2_bd
  have hvar_eq : ∀ (G : (Fin N → SU2) → ℝ), Integrable G μ → Integrable (fun U => (G U) ^ 2) μ →
      probVariance μ G = (∫ U, (G U) ^ 2 ∂μ) - (∫ U, G U ∂μ) ^ 2 := fun G hG hG2 => by
    unfold probVariance
    set c := ∫ U, G U ∂μ
    have hpt : (fun U => (G U - c) ^ 2) = fun U => ((G U) ^ 2 - (2 * c) * G U) + c ^ 2 := by
      funext U; ring
    have hsub_i : Integrable (fun U => (G U) ^ 2 - (2 * c) * G U) μ :=
      hG2.sub (hG.const_mul (2 * c))
    rw [hpt, integral_add hsub_i (integrable_const _),
        integral_sub hG2 (hG.const_mul (2 * c)), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp [c]; ring
  rw [hvar_eq F hF_int hF2_int, hvar_eq E hE_int hE2_int, hm_eq]
  have hcond : ∫ U, condVarLink β P i F U ∂μ = (∫ U, (F U) ^ 2 ∂μ) - ∫ U, (E U) ^ 2 ∂μ := by
    have hvar_fun : condVarLink β P i F =
        fun U => condExpectLink β P i (fun W => (F W) ^ 2) U - (E U) ^ 2 :=
      funext fun U => condVarLink_eq_expect_sq_sub_sq β P i hF hF_bd U
    have hEF2_int : Integrable (condExpectLink β P i (fun W => (F W) ^ 2)) μ :=
      integrable_wilsonMeasure_of_bound β P (measurable_heatBathOp su2Haar β P i (hF.pow_const 2))
        (fun U => abs_heatBathOp_le su2Haar β P i (hF.pow_const 2) hF2_bd U)
    have hI1 : ∫ U, condExpectLink β P i (fun W => (F W) ^ 2) U ∂μ = ∫ U, (F U) ^ 2 ∂μ :=
      integral_wilsonMeasure_heatBathOp su2Haar β P i (hF.pow_const 2) hF2_bd
    rw [hvar_fun, integral_sub hEF2_int hE2_int, hI1]
  rw [hcond]
  ring

/-- Single-link heat-bath never increases global variance: `Var_μ(E_i F) ≤ Var_μ(F)`. -/
theorem probVariance_condExpectLink_le (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    probVariance (wilsonMeasure (prodHaar (Fin N)) β P) (condExpectLink β P i F) ≤
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F := by
  have hltv := law_of_total_variance_wilsonMeasure β P i hF hF_bd
  have hnn : 0 ≤ ∫ U, condVarLink β P i F U ∂(wilsonMeasure (prodHaar (Fin N)) β P) :=
    integral_nonneg fun U => condVarLink_nonneg β P i F U
  linarith

/-- Partial sequential heat-bath sweep updating links `0, 1, ..., k - 1` in order. -/
def partialSweep (β : ℝ) (P : Finset (Plaq src dst))
    (F : (Fin N → SU2) → ℝ) : ℕ → (Fin N → SU2) → ℝ
  | 0 => F
  | k + 1 =>
    if h : k < N then
      condExpectLink β P ⟨k, h⟩ (partialSweep β P F k)
    else
      partialSweep β P F k

/-- One full sequential heat-bath sweep over all `N` links `0, 1, ..., N - 1`. -/
def fullSweep (β : ℝ) (P : Finset (Plaq src dst)) (F : (Fin N → SU2) → ℝ) :
    (Fin N → SU2) → ℝ :=
  partialSweep β P F N

lemma measurable_partialSweep (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    ∀ k : ℕ, Measurable (partialSweep β P F k)
  | 0 => hF
  | k + 1 => by
      unfold partialSweep
      split_ifs with h
      · exact measurable_heatBathOp su2Haar β P ⟨k, h⟩ (measurable_partialSweep β P hF k)
      · exact measurable_partialSweep β P hF k

lemma abs_partialSweep_le (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ (k : ℕ) (U : Fin N → SU2), |partialSweep β P F k U| ≤ M
  | 0, U => hF_bd U
  | k + 1, U => by
      unfold partialSweep
      split_ifs with h
      · exact abs_heatBathOp_le su2Haar β P ⟨k, h⟩
          (measurable_partialSweep β P hF k) (abs_partialSweep_le β P hF hF_bd k) U
      · exact abs_partialSweep_le β P hF hF_bd k U

lemma measurable_fullSweep_iter (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    ∀ m : ℕ, Measurable ((fullSweep β P)^[m] F)
  | 0 => hF
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      exact measurable_partialSweep β P (measurable_fullSweep_iter β P hF m) N

lemma abs_fullSweep_iter_le (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M : ℝ} (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ (m : ℕ) (U : Fin N → SU2), |((fullSweep β P)^[m] F) U| ≤ M
  | 0, U => hF_bd U
  | m + 1, U => by
      rw [Function.iterate_succ_apply']
      exact abs_partialSweep_le β P (measurable_fullSweep_iter β P hF m)
        (abs_fullSweep_iter_le β P hF hF_bd m) N U

/-- **Exact Single-Sweep Telescoping Variance Identity (Marton / Efron–Stein):**
    `Var_μ(F) - Var_μ(fullSweep β P F) = ∑ i : Fin N, E_μ[Var_i(partialSweep β P F i)]`. -/
theorem wilsonMeasure_sweep_variance_telescoping (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F -
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) (fullSweep β P F) =
      ∑ i : Fin N,
        ∫ U, condVarLink β P i (partialSweep β P F i.val) U
          ∂(wilsonMeasure (prodHaar (Fin N)) β P) := by
  set μ := wilsonMeasure (prodHaar (Fin N)) β P
  have hprefix : ∀ k : ℕ, k ≤ N →
      probVariance μ F - probVariance μ (partialSweep β P F k) =
        ∑ i : Fin N, if i.val < k then
          ∫ U, condVarLink β P i (partialSweep β P F i.val) U ∂μ
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [partialSweep]
    | succ k ih =>
      intro hk
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hih := ih (Nat.le_of_lt hk_lt)
      have hstep := law_of_total_variance_wilsonMeasure β P ⟨k, hk_lt⟩
        (measurable_partialSweep β P hF k) (abs_partialSweep_le β P hF hF_bd k)
      have hps : partialSweep β P F (k + 1) =
          condExpectLink β P ⟨k, hk_lt⟩ (partialSweep β P F k) := by
        simp [partialSweep, hk_lt]
      rw [hps]
      have hsum_step :
          (∑ i : Fin N, if i.val < k + 1 then
            ∫ U, condVarLink β P i (partialSweep β P F i.val) U ∂μ else 0) =
          (∑ i : Fin N, if i.val < k then
            ∫ U, condVarLink β P i (partialSweep β P F i.val) U ∂μ else 0) +
          ∫ U, condVarLink β P ⟨k, hk_lt⟩ (partialSweep β P F k) U ∂μ := by
        have hsplit : ∀ i : Fin N,
            (if i.val < k + 1 then
              ∫ U, condVarLink β P i (partialSweep β P F i.val) U ∂μ else 0) =
            (if i.val < k then
              ∫ U, condVarLink β P i (partialSweep β P F i.val) U ∂μ else 0) +
            (if i = ⟨k, hk_lt⟩ then
              ∫ U, condVarLink β P ⟨k, hk_lt⟩ (partialSweep β P F k) U ∂μ else 0) := by
          intro i
          by_cases hlt : i.val < k
          · have hne : i ≠ ⟨k, hk_lt⟩ := fun heq => by rw [heq] at hlt; exact lt_irrefl k hlt
            have hlt1 : i.val < k + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases heq : i = ⟨k, hk_lt⟩
            · subst heq; simp
            · have hne_val : i.val ≠ k := fun hv => heq (Fin.ext hv)
              have hnot1 : ¬(i.val < k + 1) := by omega
              simp [hlt, hnot1, heq]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hsum_step]
      linarith
  have hN := hprefix N le_rfl
  unfold fullSweep
  rw [hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

/-- **Exact Iterated `M`-Sweep Telescoping Variance Identity on `μ = wilsonMeasure (prodHaar (Fin N)) β P`:**
    `Var_μ(F) - Var_μ((fullSweep β P)^[M] F) = ∑ m : Fin M, ∑ i : Fin N, E_μ[Var_i(F_{m,i})]`. -/
theorem wilsonMeasure_iterated_sweep_variance_telescoping (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd) (M : ℕ) :
    probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F -
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[M] F) =
      ∑ m : Fin M, ∑ i : Fin N,
        ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m.val] F) i.val) U
          ∂(wilsonMeasure (prodHaar (Fin N)) β P) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := wilsonMeasure_sweep_variance_telescoping β P
      (measurable_fullSweep_iter β P hF M) (abs_fullSweep_iter_le β P hF hF_bd M)
    have hiter : (fullSweep β P)^[M + 1] F = fullSweep β P ((fullSweep β P)^[M] F) :=
      Function.iterate_succ_apply' (fullSweep β P) M F
    rw [hiter]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- Monotonicity of variance along iterated heat-bath sweeps:
    `k ≤ m → Var_μ((fullSweep β P)^[m] F) ≤ Var_μ((fullSweep β P)^[k] F)`. -/
theorem probVariance_fullSweep_iter_antitone (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd) {k m : ℕ} (hkm : k ≤ m) :
    probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[m] F) ≤
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[k] F) := by
  induction hkm with
  | refl => exact le_rfl
  | @step n _ ih =>
    have hstep := wilsonMeasure_sweep_variance_telescoping β P
      (measurable_fullSweep_iter β P hF n) (abs_fullSweep_iter_le β P hF hF_bd n)
    have hnn : 0 ≤ ∑ i : Fin N,
        ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[n] F) i.val) U
          ∂(wilsonMeasure (prodHaar (Fin N)) β P) :=
      Finset.sum_nonneg fun i _ =>
        integral_nonneg fun U => condVarLink_nonneg β P i _ U
    have hiter : (fullSweep β P)^[n + 1] F = fullSweep β P ((fullSweep β P)^[n] F) :=
      Function.iterate_succ_apply' (fullSweep β P) n F
    rw [hiter]
    linarith

end ConditionalVarianceAndTelescoping

-- ============================================================================
-- Section 2: Exact `SU(2)` Geodesic Differentiation of `heatBathOp`,
--            Mixed-Hessian Norm Bound, and Universal `S³` Covariance Cap
-- ============================================================================

section GeodesicDifferentiationAndMixedHessian

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Quaternion multiplication on `Fin 4 → ℝ`, extending `SU2.mul` bilinearly to `ℝ⁴`. -/
def quatMul4 (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 - p 2 * q 3 + p 3 * q 2,
    p 0 * q 2 + p 2 * q 0 - p 3 * q 1 + p 1 * q 3,
    p 0 * q 3 + p 3 * q 0 - p 1 * q 2 + p 2 * q 1]

/-- Pure-imaginary quaternion embedding `a ∈ ℝ³ ↦ (0, a₀, a₁, a₂) ∈ ℝ⁴`. -/
def pureImag4 (a : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![0, a 0, a 1, a 2]

/-- Euclidean dot product on `ℝ⁴`. -/
def vec4Dot (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

lemma vec4Dot_inner4 (u : SU2) (v : Fin 4 → ℝ) :
    SU2.inner4 u v = vec4Dot (SU2.toVec4 u) v := by
  simp [SU2.inner4, vec4Dot, SU2.toVec4]

lemma abs_vec4Dot_le (x y : Fin 4 → ℝ) :
    |vec4Dot x y| ≤ vec4Norm x * vec4Norm y := by
  have hcs : (vec4Dot x y) ^ 2 ≤ vec4NormSq x * vec4NormSq y := by
    rw [vec4NormSq_eq, vec4NormSq_eq]
    unfold vec4Dot
    have hlag :
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) -
        (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 =
        (x 0 * y 1 - x 1 * y 0) ^ 2 + (x 0 * y 2 - x 2 * y 0) ^ 2 +
        (x 0 * y 3 - x 3 * y 0) ^ 2 + (x 1 * y 2 - x 2 * y 1) ^ 2 +
        (x 1 * y 3 - x 3 * y 1) ^ 2 + (x 2 * y 3 - x 3 * y 2) ^ 2 := by ring
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 0 * y 3 - x 3 * y 0), sq_nonneg (x 1 * y 2 - x 2 * y 1),
      sq_nonneg (x 1 * y 3 - x 3 * y 1), sq_nonneg (x 2 * y 3 - x 3 * y 2)]
  have hsq : (vec4Dot x y) ^ 2 ≤ (vec4Norm x * vec4Norm y) ^ 2 := by
    rw [mul_pow, vec4Norm_sq_eq, vec4Norm_sq_eq]; exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma toVec4_mul_eq_quatMul4 (p q : SU2) :
    SU2.toVec4 (SU2.mul p q) = quatMul4 (SU2.toVec4 p) (SU2.toVec4 q) := by
  funext k; fin_cases k <;> simp [SU2.toVec4, SU2.mul, quatMul4]

lemma vec4NormSq_quatMul4 (p q : Fin 4 → ℝ) :
    vec4NormSq (quatMul4 p q) = vec4NormSq p * vec4NormSq q := by
  rw [vec4NormSq_eq, vec4NormSq_eq, vec4NormSq_eq]
  unfold quatMul4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma vec4NormSq_toVec4 (q : SU2) : vec4NormSq (SU2.toVec4 q) = 1 := by
  rw [vec4NormSq_eq]
  simp only [SU2.toVec4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact q.norm_sq

lemma vec4NormSq_pureImag4 (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    vec4NormSq (pureImag4 a) = 1 := by
  rw [vec4NormSq_eq]
  simp only [pureImag4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

/-- Explicit unit-speed 1-parameter subgroup `su2Exp a ha t = cos t + sin t * (a₀ i + a₁ j + a₂ k) ∈ SU(2)`. -/
def su2Exp (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) : SU2 :=
  ⟨Real.cos t, Real.sin t * a 0, Real.sin t * a 1, Real.sin t * a 2, by
    have hsc := Real.sin_sq_add_cos_sq t
    linear_combination hsc + Real.sin t ^ 2 * ha⟩

@[simp]
lemma su2Exp_zero (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    su2Exp a ha 0 = SU2.one := by
  ext <;> simp [su2Exp, SU2.one]

lemma su2Exp_inv (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) :
    SU2.inv (su2Exp a ha t) = su2Exp a ha (-t) := by
  ext <;> simp [su2Exp, SU2.inv, Real.cos_neg, Real.sin_neg]

/-- Right-translated geodesic perturbation of link `j` in gauge configuration `U`:
    `perturbLink U j a ha t = Function.update U j (U j * su2Exp a ha t)`. -/
def perturbLink (U : Fin N → SU2) (j : Fin N)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) : Fin N → SU2 :=
  Function.update U j (SU2.mul (U j) (su2Exp a ha t))

@[simp]
lemma perturbLink_zero (U : Fin N → SU2) (j : Fin N)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    perturbLink U j a ha 0 = U := by
  unfold perturbLink
  rw [su2Exp_zero, SU2.mul_one, Function.update_eq_self]

/-- Tangent 4-vector `d/dt|_{t=0} toVec4 (A * su2Exp a ha t * B) = quatMul4 (quatMul4 A (pureImag4 a)) B`. -/
def su2SandwichTangent (A B : SU2) (a : Fin 3 → ℝ) : Fin 4 → ℝ :=
  quatMul4 (quatMul4 (SU2.toVec4 A) (pureImag4 a)) (SU2.toVec4 B)

lemma vec4NormSq_su2SandwichTangent (A B : SU2) (a : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    vec4NormSq (su2SandwichTangent A B a) = 1 := by
  unfold su2SandwichTangent
  rw [vec4NormSq_quatMul4, vec4NormSq_quatMul4, vec4NormSq_toVec4, vec4NormSq_pureImag4 a ha,
      vec4NormSq_toVec4]
  norm_num

lemma vec4Norm_su2SandwichTangent (A B : SU2) (a : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    vec4Norm (su2SandwichTangent A B a) = 1 := by
  unfold vec4Norm
  change Real.sqrt (vec4NormSq (su2SandwichTangent A B a)) = 1
  rw [vec4NormSq_su2SandwichTangent A B a ha, Real.sqrt_one]

/-- Exact trigonometric decomposition of `toVec4 (A * su2Exp a ha t * B)` in `ℝ⁴`. -/
lemma toVec4_sandwich_su2Exp (A B : SU2) (a : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) (k : Fin 4) :
    SU2.toVec4 (SU2.mul A (SU2.mul (su2Exp a ha t) B)) k =
      Real.cos t * SU2.toVec4 (SU2.mul A B) k +
        Real.sin t * su2SandwichTangent A B a k := by
  fin_cases k <;>
    simp [SU2.toVec4, SU2.mul, su2Exp, su2SandwichTangent, quatMul4, pureImag4] <;>
    ring

/-- Exact derivative of `t ↦ toVec4 (A * su2Exp a ha t * B) k` for every `t : ℝ`. -/
lemma hasDerivAt_toVec4_sandwich_su2Exp (A B : SU2) (a : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (t : ℝ) (k : Fin 4) :
    HasDerivAt (fun s => SU2.toVec4 (SU2.mul A (SU2.mul (su2Exp a ha s) B)) k)
      (-Real.sin t * SU2.toVec4 (SU2.mul A B) k +
        Real.cos t * su2SandwichTangent A B a k) t := by
  have hfun : (fun s => SU2.toVec4 (SU2.mul A (SU2.mul (su2Exp a ha s) B)) k) =
      fun s => Real.cos s * SU2.toVec4 (SU2.mul A B) k +
        Real.sin s * su2SandwichTangent A B a k :=
    funext fun s => toVec4_sandwich_su2Exp A B a ha s k
  rw [hfun]
  exact ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)

/-- Exact unit-norm Lie-derivative bound for `halfTr (· * W)`:
    `d/dt|_{t=0} halfTr ((u * su2Exp a ha t) * W)` has absolute value `≤ 1`. -/
theorem hasDerivAt_halfTr_mul_su2Exp_abs_le (u W : SU2) (a : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    HasDerivAt (fun t => SU2.halfTr (SU2.mul (SU2.mul u (su2Exp a ha t)) W))
      (su2SandwichTangent u W a 0) 0 ∧
    |su2SandwichTangent u W a 0| ≤ 1 := by
  have hfun : (fun t => SU2.halfTr (SU2.mul (SU2.mul u (su2Exp a ha t)) W)) =
      fun t => SU2.toVec4 (SU2.mul u (SU2.mul (su2Exp a ha t) W)) 0 := by
    funext t; rw [SU2.mul_assoc]; rfl
  rw [hfun]
  have hd := hasDerivAt_toVec4_sandwich_su2Exp u W a ha 0 0
  simp only [Real.sin_zero, neg_zero, zero_mul, Real.cos_zero, one_mul, zero_add] at hd
  refine ⟨hd, ?_⟩
  have hsq := vec4NormSq_su2SandwichTangent u W a ha
  rw [vec4NormSq_eq] at hsq
  have h0sq : (su2SandwichTangent u W a 0) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (su2SandwichTangent u W a 1),
      sq_nonneg (su2SandwichTangent u W a 2), sq_nonneg (su2SandwichTangent u W a 3)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) zero_le_one)

/-- Helper: derivative 4-vector of a 3-edge product `eA * eB * eC` at `t = 0` along link `j`. -/
private def mul3DerivVec (j : Fin N) (U : Fin N → SU2) (a : Fin 3 → ℝ)
    (eA eB eC : OrientedLink src dst) : Fin 4 → ℝ :=
  if eA.link = j then
    let s : ℝ := if eA.dir then 1 else -1
    let A : SU2 := if eA.dir then U j else SU2.one
    let B : SU2 :=
      if eA.dir then SU2.mul (eB.eval U) (eC.eval U)
      else SU2.mul (SU2.inv (U j)) (SU2.mul (eB.eval U) (eC.eval U))
    fun k => s * su2SandwichTangent A B a k
  else if eB.link = j then
    let s : ℝ := if eB.dir then 1 else -1
    let A : SU2 := if eB.dir then SU2.mul (eA.eval U) (U j) else eA.eval U
    let B : SU2 := if eB.dir then eC.eval U else SU2.mul (SU2.inv (U j)) (eC.eval U)
    fun k => s * su2SandwichTangent A B a k
  else if eC.link = j then
    let s : ℝ := if eC.dir then 1 else -1
    let A : SU2 :=
      if eC.dir then SU2.mul (eA.eval U) (SU2.mul (eB.eval U) (U j))
      else SU2.mul (eA.eval U) (eB.eval U)
    let B : SU2 := if eC.dir then SU2.one else SU2.inv (U j)
    fun k => s * su2SandwichTangent A B a k
  else fun _ => 0

/-- Signed `su2SandwichTangent` for a single plaquette `p` containing link `i` once and
    link `j ≠ i` once: returns the exact derivative vector `d/dt|_{t=0} plaqStapleVec i (perturbLink U j a ha t) p`. -/
def dPlaqStapleVec (i j : Fin N) (U : Fin N → SU2) (p : Plaq src dst) (a : Fin 3 → ℝ) :
    Fin 4 → ℝ :=
  let invVec4 (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0, -v 1, -v 2, -v 3]
  if p.e1.link = i then
    if p.e1.dir then invVec4 (mul3DerivVec j U a p.e2 p.e3 p.e4)
    else mul3DerivVec j U a p.e2 p.e3 p.e4
  else if p.e2.link = i then
    if p.e2.dir then invVec4 (mul3DerivVec j U a p.e3 p.e4 p.e1)
    else mul3DerivVec j U a p.e3 p.e4 p.e1
  else if p.e3.link = i then
    if p.e3.dir then invVec4 (mul3DerivVec j U a p.e4 p.e1 p.e2)
    else mul3DerivVec j U a p.e4 p.e1 p.e2
  else if p.e4.link = i then
    if p.e4.dir then invVec4 (mul3DerivVec j U a p.e1 p.e2 p.e3)
    else mul3DerivVec j U a p.e1 p.e2 p.e3
  else fun _ => 0

/-- Helper: `invVec4` preserves `vec4Norm`. -/
private lemma vec4Norm_invVec4 (v : Fin 4 → ℝ) :
    vec4Norm ![v 0, -v 1, -v 2, -v 3] = vec4Norm v := by
  unfold vec4Norm
  congr 1
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Helper: scaling by `±1` preserves `vec4Norm`. -/
private lemma vec4Norm_pm_smul (s : ℝ) (hs : s = 1 ∨ s = -1) (v : Fin 4 → ℝ) :
    vec4Norm (fun k => s * v k) = vec4Norm v := by
  unfold vec4Norm
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases hs with rfl | rfl <;> ring

private lemma vec4Norm_mul3DerivVec_le_one (j : Fin N) (U : Fin N → SU2)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (eA eB eC : OrientedLink src dst) :
    vec4Norm (mul3DerivVec j U a eA eB eC) ≤ 1 := by
  have hpm : ∀ (b : Bool) (A B : SU2),
      vec4Norm (fun k => (if b then (1 : ℝ) else -1) * su2SandwichTangent A B a k) ≤ 1 := by
    intro b A B
    have hs : (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 := by
      cases b <;> simp
    rw [vec4Norm_pm_smul _ hs, vec4Norm_su2SandwichTangent A B a ha]
  unfold mul3DerivVec
  by_cases hA : eA.link = j
  · simp only [hA, ↓reduceIte]; exact hpm _ _ _
  · simp only [hA, ↓reduceIte]
    by_cases hB : eB.link = j
    · simp only [hB, ↓reduceIte]; exact hpm _ _ _
    · simp only [hB, ↓reduceIte]
      by_cases hC : eC.link = j
      · simp only [hC, ↓reduceIte]; exact hpm _ _ _
      · simp only [hC, ↓reduceIte]; rw [vec4Norm_zero]; norm_num

/-- Exact unit norm bound `vec4Norm (dPlaqStapleVec i j U p a) ≤ 1` for every unit `a ∈ ℝ³`. -/
theorem vec4Norm_dPlaqStapleVec_le_one (i j : Fin N) (U : Fin N → SU2) (p : Plaq src dst)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    vec4Norm (dPlaqStapleVec i j U p a) ≤ 1 := by
  unfold dPlaqStapleVec
  dsimp only
  by_cases h1 : p.e1.link = i
  · simp only [h1, ↓reduceIte]
    cases p.e1.dir
    · simpa using vec4Norm_mul3DerivVec_le_one j U a ha p.e2 p.e3 p.e4
    · simpa [vec4Norm_invVec4] using vec4Norm_mul3DerivVec_le_one j U a ha p.e2 p.e3 p.e4
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.e2.link = i
    · simp only [h2, ↓reduceIte]
      cases p.e2.dir
      · simpa using vec4Norm_mul3DerivVec_le_one j U a ha p.e3 p.e4 p.e1
      · simpa [vec4Norm_invVec4] using vec4Norm_mul3DerivVec_le_one j U a ha p.e3 p.e4 p.e1
    · simp only [h2, ↓reduceIte]
      by_cases h3 : p.e3.link = i
      · simp only [h3, ↓reduceIte]
        cases p.e3.dir
        · simpa using vec4Norm_mul3DerivVec_le_one j U a ha p.e4 p.e1 p.e2
        · simpa [vec4Norm_invVec4] using vec4Norm_mul3DerivVec_le_one j U a ha p.e4 p.e1 p.e2
      · simp only [h3, ↓reduceIte]
        by_cases h4 : p.e4.link = i
        · simp only [h4, ↓reduceIte]
          cases p.e4.dir
          · simpa using vec4Norm_mul3DerivVec_le_one j U a ha p.e1 p.e2 p.e3
          · simpa [vec4Norm_invVec4] using vec4Norm_mul3DerivVec_le_one j U a ha p.e1 p.e2 p.e3
        · simp only [h4, ↓reduceIte]; rw [vec4Norm_zero]; norm_num

/-- Helper: exact derivative of a 3-edge product `toVec4 (eA(t) * eB(t) * eC(t))` along
    `perturbLink U j a ha t`, when link `j` appears at most once among `{eA, eB, eC}`. -/
private lemma hasDerivAt_toVec4_mul3_perturbLink
    (U : Fin N → SU2) (j : Fin N) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (eA eB eC : OrientedLink src dst)
    (honce : (eA.link = j → eB.link ≠ j ∧ eC.link ≠ j) ∧
             (eB.link = j → eA.link ≠ j ∧ eC.link ≠ j) ∧
             (eC.link = j → eA.link ≠ j ∧ eB.link ≠ j))
    (t : ℝ) (k : Fin 4) :
    ∃ (d : ℝ),
      HasDerivAt
        (fun s => SU2.toVec4
          (SU2.mul (eA.eval (perturbLink U j a ha s))
            (SU2.mul (eB.eval (perturbLink U j a ha s))
              (eC.eval (perturbLink U j a ha s)))) k) d t ∧
      |d| ≤ 2 ∧
      (t = 0 → d = mul3DerivVec j U a eA eB eC k) := by
  have he_ne : ∀ (e : OrientedLink src dst), e.link ≠ j → ∀ s,
      e.eval (perturbLink U j a ha s) = e.eval U := fun e hne s => by
    unfold OrientedLink.eval perturbLink
    rw [Function.update_of_ne hne]
  have habs_of_normSq : ∀ (v : Fin 4 → ℝ), vec4NormSq v = 1 → |v k| ≤ 1 := fun v hv => by
    have hsq : (v k) ^ 2 ≤ 1 := by
      have hle : (v k) ^ 2 ≤ ∑ i : Fin 4, (v i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ k)
      unfold vec4NormSq at hv
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) zero_le_one)
  have hsand : ∀ (dir : Bool) (A B : SU2),
      ∃ (d : ℝ),
        HasDerivAt (fun s => SU2.toVec4
          (SU2.mul A (SU2.mul (su2Exp a ha (if dir then s else -s)) B)) k) d t ∧
        |d| ≤ 2 ∧
        (t = 0 → d = (if dir then (1 : ℝ) else -1) * su2SandwichTangent A B a k) := by
    intro dir A B
    have hnorm_AB : |SU2.toVec4 (SU2.mul A B) k| ≤ 1 :=
      habs_of_normSq _ (vec4NormSq_toVec4 (SU2.mul A B))
    have hnorm_T : |su2SandwichTangent A B a k| ≤ 1 :=
      habs_of_normSq _ (vec4NormSq_su2SandwichTangent A B a ha)
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hd0 := hasDerivAt_toVec4_sandwich_su2Exp A B a ha (-t) k
      have hd : HasDerivAt (fun s => SU2.toVec4 (SU2.mul A (SU2.mul (su2Exp a ha (-s)) B)) k)
          ((-Real.sin (-t) * SU2.toVec4 (SU2.mul A B) k +
            Real.cos (-t) * su2SandwichTangent A B a k) * (-1)) t :=
        hd0.comp t (hasDerivAt_neg t)
      refine ⟨_, hd, ?_, ?_⟩
      · rw [abs_mul, abs_neg, abs_one, mul_one]
        calc
          |-Real.sin (-t) * SU2.toVec4 (SU2.mul A B) k +
              Real.cos (-t) * su2SandwichTangent A B a k|
              ≤ |-Real.sin (-t) * SU2.toVec4 (SU2.mul A B) k| +
                |Real.cos (-t) * su2SandwichTangent A B a k| := abs_add_le _ _
          _ = |Real.sin (-t)| * |SU2.toVec4 (SU2.mul A B) k| +
              |Real.cos (-t)| * |su2SandwichTangent A B a k| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul (Real.abs_sin_le_one _) hnorm_AB (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_cos_le_one _) hnorm_T (abs_nonneg _) zero_le_one)
          _ = 2 := by norm_num
      · intro ht; subst ht; simp
    · simp only [↓reduceIte]
      have hd := hasDerivAt_toVec4_sandwich_su2Exp A B a ha t k
      refine ⟨_, hd, ?_, ?_⟩
      · calc
          |-Real.sin t * SU2.toVec4 (SU2.mul A B) k +
              Real.cos t * su2SandwichTangent A B a k|
              ≤ |-Real.sin t * SU2.toVec4 (SU2.mul A B) k| +
                |Real.cos t * su2SandwichTangent A B a k| := abs_add_le _ _
          _ = |Real.sin t| * |SU2.toVec4 (SU2.mul A B) k| +
              |Real.cos t| * |su2SandwichTangent A B a k| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * 1 + 1 * 1 := add_le_add
                (mul_le_mul (Real.abs_sin_le_one _) hnorm_AB (abs_nonneg _) zero_le_one)
                (mul_le_mul (Real.abs_cos_le_one _) hnorm_T (abs_nonneg _) zero_le_one)
          _ = 2 := by norm_num
      · intro ht; subst ht; simp
  unfold mul3DerivVec
  by_cases hA : eA.link = j
  · rcases honce.1 hA with ⟨hB, hC⟩
    simp only [hA, ↓reduceIte]
    have hfun : (fun s => SU2.toVec4
        (SU2.mul (eA.eval (perturbLink U j a ha s))
          (SU2.mul (eB.eval (perturbLink U j a ha s))
            (eC.eval (perturbLink U j a ha s)))) k) =
        fun s => SU2.toVec4
          (SU2.mul (if eA.dir then U j else SU2.one)
            (SU2.mul (su2Exp a ha (if eA.dir then s else -s))
              (if eA.dir then SU2.mul (eB.eval U) (eC.eval U)
               else SU2.mul (SU2.inv (U j)) (SU2.mul (eB.eval U) (eC.eval U))))) k := by
      funext s
      rw [he_ne eB hB s, he_ne eC hC s]
      unfold OrientedLink.eval perturbLink
      rw [hA, Function.update_self]
      cases eA.dir
      · simp [SU2.inv_mul_rev, su2Exp_inv, SU2.one_mul, SU2.mul_assoc]
      · simp [SU2.mul_assoc]
    rw [hfun]
    exact hsand eA.dir _ _
  · by_cases hB : eB.link = j
    · rcases honce.2.1 hB with ⟨_, hC⟩
      simp only [hA, hB, ↓reduceIte]
      have hfun : (fun s => SU2.toVec4
          (SU2.mul (eA.eval (perturbLink U j a ha s))
            (SU2.mul (eB.eval (perturbLink U j a ha s))
              (eC.eval (perturbLink U j a ha s)))) k) =
          fun s => SU2.toVec4
            (SU2.mul (if eB.dir then SU2.mul (eA.eval U) (U j) else eA.eval U)
              (SU2.mul (su2Exp a ha (if eB.dir then s else -s))
                (if eB.dir then eC.eval U else SU2.mul (SU2.inv (U j)) (eC.eval U)))) k := by
        funext s
        rw [he_ne eA hA s, he_ne eC hC s]
        unfold OrientedLink.eval perturbLink
        rw [hB, Function.update_self]
        cases eB.dir
        · simp [SU2.inv_mul_rev, su2Exp_inv, SU2.mul_assoc]
        · simp [SU2.mul_assoc]
      rw [hfun]
      exact hsand eB.dir _ _
    · by_cases hC : eC.link = j
      · simp only [hA, hB, hC, ↓reduceIte]
        have hfun : (fun s => SU2.toVec4
            (SU2.mul (eA.eval (perturbLink U j a ha s))
              (SU2.mul (eB.eval (perturbLink U j a ha s))
                (eC.eval (perturbLink U j a ha s)))) k) =
            fun s => SU2.toVec4
              (SU2.mul
                (if eC.dir then SU2.mul (eA.eval U) (SU2.mul (eB.eval U) (U j))
                 else SU2.mul (eA.eval U) (eB.eval U))
                (SU2.mul (su2Exp a ha (if eC.dir then s else -s))
                  (if eC.dir then SU2.one else SU2.inv (U j)))) k := by
          funext s
          rw [he_ne eA hA s, he_ne eB hB s]
          unfold OrientedLink.eval perturbLink
          rw [hC, Function.update_self]
          cases eC.dir
          · simp [SU2.inv_mul_rev, su2Exp_inv, SU2.mul_assoc]
          · simp [SU2.mul_one, SU2.mul_assoc]
        rw [hfun]
        exact hsand eC.dir _ _
      · simp only [hA, hB, hC, ↓reduceIte]
        have hconst : (fun s => SU2.toVec4
            (SU2.mul (eA.eval (perturbLink U j a ha s))
              (SU2.mul (eB.eval (perturbLink U j a ha s))
                (eC.eval (perturbLink U j a ha s)))) k) =
            fun _ => SU2.toVec4
              (SU2.mul (eA.eval U) (SU2.mul (eB.eval U) (eC.eval U))) k := by
          funext s; rw [he_ne eA hA s, he_ne eB hB s, he_ne eC hC s]
        rw [hconst]
        exact ⟨0, hasDerivAt_const t _, by norm_num, fun _ => rfl⟩

/-- Exact derivative of `t ↦ plaqStapleVec i (perturbLink U j a ha t) p k` for every `t : ℝ`,
    with uniform derivative bound `≤ 2` and exact value `dPlaqStapleVec i j U p a k` at `t = 0`. -/
lemma hasDerivAt_plaqStapleVec_perturbLink
    (i j : Fin N) (U : Fin N → SU2) (p : Plaq src dst)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (honce_j : plaqHasLink j p = true → PlaqContainsOnce j p)
    (t : ℝ) (k : Fin 4) :
    ∃ (d : ℝ),
      HasDerivAt (fun s => plaqStapleVec i (perturbLink U j a ha s) p k) d t ∧
      |d| ≤ 2 ∧
      (t = 0 → d = dPlaqStapleVec i j U p a k) := by
  let invVec4 (v : Fin 4 → ℝ) : Fin 4 → ℝ := ![v 0, -v 1, -v 2, -v 3]
  have htriple : ∀ (eA eB eC : OrientedLink src dst),
      (eA.link = j → eB.link ≠ j ∧ eC.link ≠ j) ∧
      (eB.link = j → eA.link ≠ j ∧ eC.link ≠ j) ∧
      (eC.link = j → eA.link ≠ j ∧ eB.link ≠ j) →
      ∀ (dir : Bool),
      ∃ (d : ℝ),
        HasDerivAt
          (fun s => (if dir then
              SU2.toVec4 (SU2.inv (SU2.mul (eA.eval (perturbLink U j a ha s))
                (SU2.mul (eB.eval (perturbLink U j a ha s))
                  (eC.eval (perturbLink U j a ha s)))))
            else
              SU2.toVec4 (SU2.mul (eA.eval (perturbLink U j a ha s))
                (SU2.mul (eB.eval (perturbLink U j a ha s))
                  (eC.eval (perturbLink U j a ha s))))) k) d t ∧
        |d| ≤ 2 ∧
        (t = 0 → d = (if dir then invVec4 (mul3DerivVec j U a eA eB eC)
          else mul3DerivVec j U a eA eB eC) k) := by
    intro eA eB eC honce3 dir
    rcases hasDerivAt_toVec4_mul3_perturbLink U j a ha eA eB eC honce3 t k with ⟨d, hd, hbd, h0⟩
    cases dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨d, hd, hbd, h0⟩
    · simp only [↓reduceIte]
      have hsign : ∀ s, SU2.toVec4 (SU2.inv (SU2.mul (eA.eval (perturbLink U j a ha s))
          (SU2.mul (eB.eval (perturbLink U j a ha s))
            (eC.eval (perturbLink U j a ha s))))) k =
          (if k = 0 then (1 : ℝ) else -1) *
            SU2.toVec4 (SU2.mul (eA.eval (perturbLink U j a ha s))
              (SU2.mul (eB.eval (perturbLink U j a ha s))
                (eC.eval (perturbLink U j a ha s)))) k := fun s => by
        fin_cases k <;> simp [SU2.toVec4, SU2.inv]
      simp_rw [hsign]
      refine ⟨(if k = 0 then (1 : ℝ) else -1) * d, hd.const_mul _, ?_, ?_⟩
      · split_ifs <;> simp [hbd]
      · intro ht
        rw [h0 ht]
        fin_cases k <;> simp [invVec4]
  have hcheck : ∀ (eA eB eC eD : OrientedLink src dst),
      (eA = p.e2 ∧ eB = p.e3 ∧ eC = p.e4 ∧ eD = p.e1 ∨
       eA = p.e3 ∧ eB = p.e4 ∧ eC = p.e1 ∧ eD = p.e2 ∨
       eA = p.e4 ∧ eB = p.e1 ∧ eC = p.e2 ∧ eD = p.e3 ∨
       eA = p.e1 ∧ eB = p.e2 ∧ eC = p.e3 ∧ eD = p.e4) →
      (eA.link = j → eB.link ≠ j ∧ eC.link ≠ j) ∧
      (eB.link = j → eA.link ≠ j ∧ eC.link ≠ j) ∧
      (eC.link = j → eA.link ≠ j ∧ eB.link ≠ j) := by
    intro eA eB eC eD hcyc
    have hmem : ∀ h : eA.link = j ∨ eB.link = j ∨ eC.link = j, PlaqContainsOnce j p := by
      intro hor
      apply honce_j
      unfold plaqHasLink
      rcases hcyc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases hor with h | h | h <;> simp [h]
    refine ⟨fun hA => ?_, fun hB => ?_, fun hC => ?_⟩
    · have ho := hmem (Or.inl hA)
      rcases hcyc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases ho with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        first | exact ⟨h2, h3⟩ | exact ⟨h3, h4⟩ | exact ⟨h4, h1⟩ | exact ⟨h1, h2⟩ | contradiction
    · have ho := hmem (Or.inr (Or.inl hB))
      rcases hcyc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases ho with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        first | exact ⟨h1, h3⟩ | exact ⟨h2, h4⟩ | exact ⟨h3, h1⟩ | exact ⟨h4, h2⟩ | contradiction
    · have ho := hmem (Or.inr (Or.inr hC))
      rcases hcyc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        rcases ho with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        first | exact ⟨h1, h2⟩ | exact ⟨h2, h3⟩ | exact ⟨h3, h4⟩ | exact ⟨h4, h1⟩ | contradiction
  unfold plaqStapleVec dPlaqStapleVec
  dsimp only
  by_cases h1 : p.e1.link = i
  · simp only [h1, ↓reduceIte]
    exact htriple p.e2 p.e3 p.e4 (hcheck p.e2 p.e3 p.e4 p.e1 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) p.e1.dir
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.e2.link = i
    · simp only [h2, ↓reduceIte]
      exact htriple p.e3 p.e4 p.e1 (hcheck p.e3 p.e4 p.e1 p.e2 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) p.e2.dir
    · simp only [h2, ↓reduceIte]
      by_cases h3 : p.e3.link = i
      · simp only [h3, ↓reduceIte]
        exact htriple p.e4 p.e1 p.e2 (hcheck p.e4 p.e1 p.e2 p.e3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) p.e3.dir
      · simp only [h3, ↓reduceIte]
        by_cases h4 : p.e4.link = i
        · simp only [h4, ↓reduceIte]
          exact htriple p.e1 p.e2 p.e3 (hcheck p.e1 p.e2 p.e3 p.e4 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) p.e4.dir
        · simp only [h4, ↓reduceIte]
          exact ⟨0, hasDerivAt_const t _, by norm_num, fun _ => rfl⟩

/-- `dPlaqStapleVec i j U p a` vanishes whenever plaquette `p` does not contain link `j`. -/
lemma dPlaqStapleVec_eq_zero_of_not_plaqHasLink (i j : Fin N) (U : Fin N → SU2)
    (p : Plaq src dst) (a : Fin 3 → ℝ) (hnot : plaqHasLink j p = false) :
    dPlaqStapleVec i j U p a = fun _ => 0 := by
  rcases (plaqHasLink_eq_false_iff j p).mp hnot with ⟨h1, h2, h3, h4⟩
  funext k
  unfold dPlaqStapleVec mul3DerivVec
  dsimp only
  simp only [h1, h2, h3, h4, ↓reduceIte]
  split_ifs <;> fin_cases k <;> simp

/-- Exact derivative of the staple vector sum `stapleSum i (incidentPlaqs P i) U` along
    `perturbLink U j a ha t` at `t = 0`:
    `dStapleSum i j P U a = ∑ p ∈ sharedPlaqs P i j, dPlaqStapleVec i j U p a`. -/
def dStapleSum (i j : Fin N) (P : Finset (Plaq src dst)) (U : Fin N → SU2) (a : Fin 3 → ℝ) :
    Fin 4 → ℝ :=
  fun k => ∑ p ∈ sharedPlaqs P i j, dPlaqStapleVec i j U p a k

/-- **Exact Euclidean Norm Bound on `dStapleSum i j P U a`:**
    `vec4Norm (dStapleSum i j P U a) ≤ (sharedPlaqs P i j).card`. -/
theorem vec4Norm_dStapleSum_le (i j : Fin N) (P : Finset (Plaq src dst)) (U : Fin N → SU2)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    vec4Norm (dStapleSum i j P U a) ≤ ((sharedPlaqs P i j).card : ℝ) := by
  unfold dStapleSum
  calc
    vec4Norm (fun k => ∑ p ∈ sharedPlaqs P i j, dPlaqStapleVec i j U p a k)
        ≤ ∑ p ∈ sharedPlaqs P i j, vec4Norm (dPlaqStapleVec i j U p a) :=
          vec4Norm_finset_sum_le _ _
    _ ≤ ∑ _p ∈ sharedPlaqs P i j, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => vec4Norm_dPlaqStapleVec_le_one i j U p a ha
    _ = ((sharedPlaqs P i j).card : ℝ) := by simp

/-- Exact derivative of `t ↦ condWilsonAction P i (perturbLink U j a ha t) u` at `t = 0`,
    together with a uniform derivative bound for all `t : ℝ`. -/
theorem hasDerivAt_condWilsonAction_perturbLink
    (P : Finset (Plaq src dst)) (i j : Fin N) (U : Fin N → SU2)
    (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hsimple_i : ∀ p ∈ P, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hsimple_j : ∀ p ∈ P, plaqHasLink j p = true → PlaqContainsOnce j p)
    (u : SU2) (t : ℝ) :
    ∃ (d : ℝ),
      HasDerivAt (fun s => condWilsonAction P i (perturbLink U j a ha s) u) d t ∧
      |d| ≤ 8 * ((incidentPlaqs P i).card : ℝ) ∧
      (t = 0 → d = SU2.inner4 u (dStapleSum i j P U a)) := by
  have hfun : (fun s => condWilsonAction P i (perturbLink U j a ha s) u) =
      fun s => SU2.inner4 u (stapleSum i (incidentPlaqs P i) (perturbLink U j a ha s)) :=
    funext fun s => condWilsonAction_eq_inner4_stapleSum P i hsimple_i (perturbLink U j a ha s) u
  rw [hfun]
  -- Differentiate each coordinate `k : Fin 4` of `stapleSum i (incidentPlaqs P i) (perturbLink U j a ha s)`.
  have hcoord : ∀ k : Fin 4, ∃ dk : ℝ,
      HasDerivAt (fun s => stapleSum i (incidentPlaqs P i) (perturbLink U j a ha s) k) dk t ∧
      |dk| ≤ 2 * ((incidentPlaqs P i).card : ℝ) ∧
      (t = 0 → dk = dStapleSum i j P U a k) := by
    intro k
    have hp : ∀ p ∈ incidentPlaqs P i, ∃ dp : ℝ,
        HasDerivAt (fun s => plaqStapleVec i (perturbLink U j a ha s) p k) dp t ∧
        |dp| ≤ 2 ∧
        (t = 0 → dp = dPlaqStapleVec i j U p a k) := fun p hp_mem => by
      have hpP : p ∈ P := (Finset.mem_filter.mp hp_mem).1
      exact hasDerivAt_plaqStapleVec_perturbLink i j U p a ha (hsimple_j p hpP) t k
    choose dp hdp_deriv hdp_bd hdp_zero using hp
    refine ⟨∑ p ∈ (incidentPlaqs P i).attach, dp p.1 p.2, ?_, ?_, ?_⟩
    · have hsum_fun :
          (fun s => stapleSum i (incidentPlaqs P i) (perturbLink U j a ha s) k) =
          fun s => ∑ p ∈ (incidentPlaqs P i).attach,
            plaqStapleVec i (perturbLink U j a ha s) p.1 k := by
        funext s; unfold stapleSum
        exact (Finset.sum_attach (incidentPlaqs P i)
          (fun p => plaqStapleVec i (perturbLink U j a ha s) p k)).symm
      rw [hsum_fun]
      exact HasDerivAt.fun_sum fun p _ => hdp_deriv p.1 p.2
    · calc
        |∑ p ∈ (incidentPlaqs P i).attach, dp p.1 p.2|
            ≤ ∑ p ∈ (incidentPlaqs P i).attach, |dp p.1 p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ (incidentPlaqs P i).attach, (2 : ℝ) :=
              Finset.sum_le_sum fun p _ => hdp_bd p.1 p.2
        _ = 2 * ((incidentPlaqs P i).card : ℝ) := by simp [mul_comm]
    · intro ht
      have h1 : ∑ p ∈ (incidentPlaqs P i).attach, dp p.1 p.2 =
          ∑ p ∈ incidentPlaqs P i, dPlaqStapleVec i j U p a k := by
        calc
          ∑ p ∈ (incidentPlaqs P i).attach, dp p.1 p.2
              = ∑ p ∈ (incidentPlaqs P i).attach, dPlaqStapleVec i j U p.1 a k :=
                Finset.sum_congr rfl fun p _ => hdp_zero p.1 p.2 ht
          _ = ∑ p ∈ incidentPlaqs P i, dPlaqStapleVec i j U p a k :=
                Finset.sum_attach (incidentPlaqs P i) (fun p => dPlaqStapleVec i j U p a k)
      rw [h1]
      unfold dStapleSum
      rw [sharedPlaqs_eq_filter_incident]
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      cases h : plaqHasLink j p
      · exfalso
        have hz := congrFun (dPlaqStapleVec_eq_zero_of_not_plaqHasLink i j U p a h) k
        exact hne hz
      · rfl
  choose d0 hd0_deriv hd0_bd hd0_zero using hcoord 0
  choose d1 hd1_deriv hd1_bd hd1_zero using hcoord 1
  choose d2 hd2_deriv hd2_bd hd2_zero using hcoord 2
  choose d3 hd3_deriv hd3_bd hd3_zero using hcoord 3
  have hu_le : |u.a0| ≤ 1 ∧ |u.a1| ≤ 1 ∧ |u.a2| ≤ 1 ∧ |u.a3| ≤ 1 := by
    have h := u.norm_sq
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]) zero_le_one)
    · exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.a0, sq_nonneg u.a2, sq_nonneg u.a3]) zero_le_one)
    · exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a3]) zero_le_one)
    · exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2]) zero_le_one)
  refine ⟨u.a0 * d0 + u.a1 * d1 + u.a2 * d2 + u.a3 * d3, ?_, ?_, ?_⟩
  · unfold SU2.inner4
    exact (((hd0_deriv.const_mul u.a0).add (hd1_deriv.const_mul u.a1)).add
      (hd2_deriv.const_mul u.a2)).add (hd3_deriv.const_mul u.a3)
  · have htri :
        |u.a0 * d0 + u.a1 * d1 + u.a2 * d2 + u.a3 * d3| ≤
          |u.a0| * |d0| + |u.a1| * |d1| + |u.a2| * |d2| + |u.a3| * |d3| := by
      have h1 := abs_add_le (u.a0 * d0 + u.a1 * d1 + u.a2 * d2) (u.a3 * d3)
      have h2 := abs_add_le (u.a0 * d0 + u.a1 * d1) (u.a2 * d2)
      have h3 := abs_add_le (u.a0 * d0) (u.a1 * d1)
      simp only [abs_mul] at h1 h2 h3
      linarith
    have h0 := mul_le_mul hu_le.1 hd0_bd (abs_nonneg _) zero_le_one
    have h1 := mul_le_mul hu_le.2.1 hd1_bd (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hu_le.2.2.1 hd2_bd (abs_nonneg _) zero_le_one
    have h3 := mul_le_mul hu_le.2.2.2 hd3_bd (abs_nonneg _) zero_le_one
    linarith
  · intro ht
    rw [hd0_zero ht, hd1_zero ht, hd2_zero ht, hd3_zero ht]
    rfl

/-- **THEOREM 1 (EXACT MIXED-HESSIAN / CROSS-DERIVATIVE NORM BOUND ON 4D `SU(2)` WILSON ACTION):**
    For any distinct links `i ≠ j`, unit Lie-algebra directions `a, b ∈ su(2)`, and
    simple plaquette complex `P`, differentiating `∇_{j, a} (β * condWilsonAction P i U ·)`
    along `s ↦ U i * su2Exp b hb s` at `s = 0` yields:
      `|∇_{i, b} ∇_{j, a} (β * wilsonAction P U)| ≤ |β| * (sharedPlaqs P i j).card`. -/
theorem hasDerivAt_mixedHessian_wilsonAction_abs_le
    (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) (U : Fin N → SU2)
    (a b : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) :
    HasDerivAt
      (fun s => β * SU2.inner4 (SU2.mul (U i) (su2Exp b hb s)) (dStapleSum i j P U a))
      (β * vec4Dot (su2SandwichTangent (U i) SU2.one b) (dStapleSum i j P U a)) 0 ∧
    |β * vec4Dot (su2SandwichTangent (U i) SU2.one b) (dStapleSum i j P U a)| ≤
      |β| * ((sharedPlaqs P i j).card : ℝ) := by
  have hfun : (fun s => β * SU2.inner4 (SU2.mul (U i) (su2Exp b hb s)) (dStapleSum i j P U a)) =
      fun s => β * (SU2.toVec4 (SU2.mul (U i) (SU2.mul (su2Exp b hb s) SU2.one)) 0 * dStapleSum i j P U a 0 +
        SU2.toVec4 (SU2.mul (U i) (SU2.mul (su2Exp b hb s) SU2.one)) 1 * dStapleSum i j P U a 1 +
        SU2.toVec4 (SU2.mul (U i) (SU2.mul (su2Exp b hb s) SU2.one)) 2 * dStapleSum i j P U a 2 +
        SU2.toVec4 (SU2.mul (U i) (SU2.mul (su2Exp b hb s) SU2.one)) 3 * dStapleSum i j P U a 3) := by
    funext s; rw [SU2.mul_one]; rfl
  rw [hfun]
  have hd : ∀ k : Fin 4, HasDerivAt
      (fun s => SU2.toVec4 (SU2.mul (U i) (SU2.mul (su2Exp b hb s) SU2.one)) k)
      (su2SandwichTangent (U i) SU2.one b k) 0 := fun k => by
    have h := hasDerivAt_toVec4_sandwich_su2Exp (U i) SU2.one b hb 0 k
    simpa using h
  refine ⟨((((hd 0).mul_const _).add ((hd 1).mul_const _)).add
      ((hd 2).mul_const _)).add ((hd 3).mul_const _) |>.const_mul β, ?_⟩
  rw [abs_mul]
  have hdot := abs_vec4Dot_le (su2SandwichTangent (U i) SU2.one b) (dStapleSum i j P U a)
  rw [vec4Norm_su2SandwichTangent (U i) SU2.one b hb, one_mul] at hdot
  exact mul_le_mul_of_nonneg_left (le_trans hdot (vec4Norm_dStapleSum_le i j P U a ha)) (abs_nonneg β)

/-- **THEOREM 2 (EXACT UNIVERSAL `S³` CONDITIONAL-VARIANCE CAP FOR `∇_{j, a} (β H_i)`):**
    Directly calls `SU2TuranBesselCovarianceAndDoubledMassGap.su2TiltedVar_inner4_le_quarter`
    to prove on the actual single-link conditional measure `condWilsonMeasure su2Haar β P i U`:
      `su2TiltedVar β S_i (u ↦ β * inner4 u (dStapleSum i j P U a)) ≤ (1 / 4) * β^2 * (sharedPlaqs P i j).card^2`. -/
theorem su2TiltedVar_dStapleSum_le (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N)
    (U : Fin N → SU2) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) :
    su2TiltedVar β (stapleSum i (incidentPlaqs P i) U)
      (fun u => β * SU2.inner4 u (dStapleSum i j P U a)) ≤
      (1 / 4 : ℝ) * β ^ 2 * ((sharedPlaqs P i j).card : ℝ) ^ 2 := by
  set S := stapleSum i (incidentPlaqs P i) U
  set v := dStapleSum i j P U a
  have hscale : su2TiltedVar β S (fun u => β * SU2.inner4 u v) =
      β ^ 2 * su2TiltedVar β S (fun u => SU2.inner4 u v) := by
    unfold su2TiltedVar su2TiltedExpect
    have hE : (∫ u, (β * SU2.inner4 u v) * Real.exp (β * SU2.inner4 u S) ∂su2Haar) / su2TiltedZ β S =
        β * ((∫ u, SU2.inner4 u v * Real.exp (β * SU2.inner4 u S) ∂su2Haar) / su2TiltedZ β S) := by
      have h1 : (fun u => (β * SU2.inner4 u v) * Real.exp (β * SU2.inner4 u S)) =
          fun u => β * (SU2.inner4 u v * Real.exp (β * SU2.inner4 u S)) := funext fun u => by ring
      rw [h1, integral_const_mul, mul_div_assoc]
    rw [hE]
    have h2 : (fun u => (β * SU2.inner4 u v - β * ((∫ w, SU2.inner4 w v * Real.exp (β * SU2.inner4 w S) ∂su2Haar) / su2TiltedZ β S)) ^ 2 *
        Real.exp (β * SU2.inner4 u S)) =
        fun u => β ^ 2 * ((SU2.inner4 u v - (∫ w, SU2.inner4 w v * Real.exp (β * SU2.inner4 w S) ∂su2Haar) / su2TiltedZ β S) ^ 2 *
          Real.exp (β * SU2.inner4 u S)) := funext fun u => by ring
    rw [h2, integral_const_mul, mul_div_assoc]
  rw [hscale]
  have hcap := su2TiltedVar_inner4_le_quarter β S v
  have hnorm_le := vec4Norm_dStapleSum_le i j P U a ha
  have hnorm_sq : vec4NormSq v ≤ ((sharedPlaqs P i j).card : ℝ) ^ 2 := by
    rw [← vec4Norm_sq_eq]
    have hnn : 0 ≤ vec4Norm v := Real.sqrt_nonneg _
    exact sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (sharedPlaqs P i j).card]) hnorm_le
  calc
    β ^ 2 * su2TiltedVar β S (fun u => SU2.inner4 u v)
        ≤ β ^ 2 * ((1 / 4 : ℝ) * vec4NormSq v) :=
          mul_le_mul_of_nonneg_left hcap (sq_nonneg β)
    _ ≤ β ^ 2 * ((1 / 4 : ℝ) * ((sharedPlaqs P i j).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sq (by norm_num)) (sq_nonneg β)
    _ = (1 / 4 : ℝ) * β ^ 2 * ((sharedPlaqs P i j).card : ℝ) ^ 2 := by ring

/-- **THEOREM 3 (EXACT OTTO–REZNIKOFF DIFFERENTIATION FORMULA FOR `heatBathOp` ON `SU(2)` WILSON MEASURE):**
    For distinct links `i ≠ j`, unit direction `a ∈ su(2)`, simple plaquette complex `P`, and
    any bounded measurable `F` differentiable along `s ↦ perturbLink (update U i u) j a ha s`
    with uniformly bounded derivative `dF`:
      `d/dt|_{t=0} (E_i F)(perturbLink U j a ha t) = E_i[dF](U) + Cov_i(F, ∇_{j, a}(β H_i))(U)`.
    Moreover, combining Cauchy–Schwarz with `su2TiltedVar_dStapleSum_le` gives the concrete
    Otto–Reznikoff interaction bound with `κ_{ij} = su2Dobrushin β P i j = (1/2) * |β| * |sharedPlaqs P i j|`:
      `|d/dt|_{t=0} (E_i F)(perturbLink U j a ha t)| ≤ E_i[|dF|](U) + su2Dobrushin β P i j * √(Var_i(F)(U))`. -/
theorem hasDerivAt_condExpectLink_perturbLink
    (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) (hij : i ≠ j)
    (U : Fin N → SU2) (a : Fin 3 → ℝ) (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hsimple_i : ∀ p ∈ P, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hsimple_j : ∀ p ∈ P, plaqHasLink j p = true → PlaqContainsOnce j p)
    {F : (Fin N → SU2) → ℝ} {dF : ℝ → SU2 → ℝ} {MF MdF : ℝ}
    (hF_meas : Measurable F)
    (hdF_meas : Measurable (dF 0))
    (hMF : 0 ≤ MF) (hMdF : 0 ≤ MdF)
    (hF_bd : ∀ W, |F W| ≤ MF)
    (hdF_bd : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1, |dF t u| ≤ MdF)
    (hF_deriv : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s => F (Function.update (perturbLink U j a ha s) i u)) (dF t u) t) :
    let dH : SU2 → ℝ := fun u => β * SU2.inner4 u (dStapleSum i j P U a)
    let D0 : ℝ :=
      condWilsonExpect su2Haar β P i U (dF 0) +
      su2TiltedCov β (stapleSum i (incidentPlaqs P i) U)
        (fun u => F (Function.update U i u)) dH
    HasDerivAt (fun s => condExpectLink β P i F (perturbLink U j a ha s)) D0 0 ∧
    |D0| ≤ condWilsonExpect su2Haar β P i U (fun u => |dF 0 u|) +
      su2Dobrushin β P i j * Real.sqrt (condVarLink β P i F U) := by
  intro dH D0
  set S := stapleSum i (incidentPlaqs P i) U
  set K_act : ℝ := 8 * ((incidentPlaqs P i).card : ℝ)
  set C_exp : ℝ := Real.exp (|β| * ((incidentPlaqs P i).card : ℝ))
  have hs_nhds : Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hwt_pos : ∀ s u, 0 < condWilsonWeight β P i (perturbLink U j a ha s) u := fun s u => by
    unfold condWilsonWeight; exact Real.exp_pos _
  have hwt_bd : ∀ s u, condWilsonWeight β P i (perturbLink U j a ha s) u ≤ C_exp := fun s u => by
    unfold condWilsonWeight condWilsonAction
    exact (wilsonWeight_pos_and_bounded β (incidentPlaqs P i) _).2
  have hwt_meas : ∀ s, Measurable (fun u => condWilsonWeight β P i (perturbLink U j a ha s) u) :=
    fun s => by
      unfold condWilsonWeight condWilsonAction
      exact Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_wilsonAction (incidentPlaqs P i)).comp
          (measurable_update_link i (perturbLink U j a ha s))))
  -- Choose exact action derivative `da s u` at each `(s, u)`.
  have hact_ex : ∀ s u, ∃ d : ℝ,
      HasDerivAt (fun r => condWilsonAction P i (perturbLink U j a ha r) u) d s ∧
      |d| ≤ K_act ∧ (s = 0 → d = SU2.inner4 u (dStapleSum i j P U a)) := fun s u =>
    hasDerivAt_condWilsonAction_perturbLink P i j U a ha hsimple_i hsimple_j u s
  choose da hda_deriv hda_bd hda_zero using hact_ex
  have hda0_eq : ∀ u, β * da 0 u = dH u := fun u => by
    dsimp [dH]; rw [hda_zero 0 u rfl]
  -- Step 1: Differentiate numerator `N(s) = ∫ F(update (U_j(s)) i u) * w(s, u) dsu2Haar` at `0`.
  have hnum : HasDerivAt
      (fun s => ∫ u, F (Function.update (perturbLink U j a ha s) i u) *
        condWilsonWeight β P i (perturbLink U j a ha s) u ∂su2Haar)
      (∫ u, (dF 0 u + F (Function.update U i u) * dH u) *
        condWilsonWeight β P i U u ∂su2Haar) 0 := by
    let G : ℝ → SU2 → ℝ := fun s u =>
      F (Function.update (perturbLink U j a ha s) i u) *
        condWilsonWeight β P i (perturbLink U j a ha s) u
    let G' : ℝ → SU2 → ℝ := fun s u =>
      (dF s u + F (Function.update (perturbLink U j a ha s) i u) * (β * da s u)) *
        condWilsonWeight β P i (perturbLink U j a ha s) u
    have hG_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable (G s) su2Haar :=
      Eventually.of_forall fun s =>
        ((hF_meas.comp (measurable_update_link i _)).mul (hwt_meas s)).aestronglyMeasurable
    have hG_int : Integrable (G 0) su2Haar :=
      Integrable.of_bound
        (((hF_meas.comp (measurable_update_link i _)).mul (hwt_meas 0)).aestronglyMeasurable)
        (MF * C_exp) (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]
          dsimp [G]
          rw [abs_mul, abs_of_pos (hwt_pos 0 u)]
          exact mul_le_mul (hF_bd _) (hwt_bd 0 u) (hwt_pos 0 u).le hMF)
    have hG'0_eq : G' 0 = fun u => (dF 0 u + F (Function.update U i u) * dH u) *
        condWilsonWeight β P i U u := by
      funext u; dsimp [G']; rw [perturbLink_zero, hda0_eq u]
    have hG'_meas : AEStronglyMeasurable (G' 0) su2Haar := by
      rw [hG'0_eq]
      exact ((hdF_meas.add ((hF_meas.comp (measurable_update_link i U)).mul
        (measurable_const.mul (measurable_inner4 _)))).mul
        (by simpa [perturbLink_zero] using hwt_meas 0)).aestronglyMeasurable
    have hbound : ∀ᵐ u ∂su2Haar, ∀ s ∈ Ioo (-1 : ℝ) 1,
        ‖G' s u‖ ≤ (MdF + MF * (|β| * K_act)) * C_exp := by
      refine Eventually.of_forall fun u s hs_mem => ?_
      rw [Real.norm_eq_abs]
      dsimp [G']
      rw [abs_mul, abs_of_pos (hwt_pos s u)]
      have hsum_bd : |dF s u + F (Function.update (perturbLink U j a ha s) i u) * (β * da s u)| ≤
          MdF + MF * (|β| * K_act) := by
        calc
          |dF s u + F (Function.update (perturbLink U j a ha s) i u) * (β * da s u)|
              ≤ |dF s u| + |F (Function.update (perturbLink U j a ha s) i u) * (β * da s u)| :=
                abs_add_le _ _
          _ = |dF s u| + |F (Function.update (perturbLink U j a ha s) i u)| * (|β| * |da s u|) := by
                rw [abs_mul, abs_mul]
          _ ≤ MdF + MF * (|β| * K_act) := add_le_add (hdF_bd u s hs_mem)
                (mul_le_mul (hF_bd _) (mul_le_mul_of_nonneg_left (hda_bd s u) (abs_nonneg β))
                  (by positivity) hMF)
      exact mul_le_mul hsum_bd (hwt_bd s u) (hwt_pos s u).le (by positivity)
    have hdiff : ∀ᵐ u ∂su2Haar, ∀ s ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun r => G r u) (G' s u) s := by
      refine Eventually.of_forall fun u s hs_mem => ?_
      have h1 := hF_deriv u s hs_mem
      have h2 : HasDerivAt (fun r => condWilsonWeight β P i (perturbLink U j a ha r) u)
          (condWilsonWeight β P i (perturbLink U j a ha s) u * (β * da s u)) s := by
        unfold condWilsonWeight
        exact ((hda_deriv s u).const_mul β).exp
      have hmul := h1.mul h2
      have hval : dF s u * condWilsonWeight β P i (perturbLink U j a ha s) u +
          F (Function.update (perturbLink U j a ha s) i u) *
            (condWilsonWeight β P i (perturbLink U j a ha s) u * (β * da s u)) = G' s u := by
        dsimp [G']; ring
      rwa [hval] at hmul
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hG_meas hG_int hG'_meas hbound (integrable_const _) hdiff).2
    rwa [hG'0_eq] at hres
  -- Step 2: Differentiate denominator `Z(s) = ∫ w(s, u) dsu2Haar` at `0`.
  have hden : HasDerivAt
      (fun s => condWilsonZ su2Haar β P i (perturbLink U j a ha s))
      (∫ u, dH u * condWilsonWeight β P i U u ∂su2Haar) 0 := by
    let W : ℝ → SU2 → ℝ := fun s u => condWilsonWeight β P i (perturbLink U j a ha s) u
    let W' : ℝ → SU2 → ℝ := fun s u => (β * da s u) * condWilsonWeight β P i (perturbLink U j a ha s) u
    have hW_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable (W s) su2Haar :=
      Eventually.of_forall fun s => (hwt_meas s).aestronglyMeasurable
    have hW_int : Integrable (W 0) su2Haar :=
      Integrable.of_bound (hwt_meas 0).aestronglyMeasurable C_exp
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs]
          dsimp [W]
          rw [abs_of_pos (hwt_pos 0 u)]; exact hwt_bd 0 u)
    have hW'0_eq : W' 0 = fun u => dH u * condWilsonWeight β P i U u := by
      funext u; dsimp [W']; rw [perturbLink_zero, hda0_eq u]
    have hW'_meas : AEStronglyMeasurable (W' 0) su2Haar := by
      rw [hW'0_eq]
      exact ((measurable_const.mul (measurable_inner4 _)).mul
        (by simpa [perturbLink_zero] using hwt_meas 0)).aestronglyMeasurable
    have hbound : ∀ᵐ u ∂su2Haar, ∀ s ∈ Ioo (-1 : ℝ) 1,
        ‖W' s u‖ ≤ (|β| * K_act) * C_exp := by
      refine Eventually.of_forall fun u s _ => ?_
      rw [Real.norm_eq_abs]
      dsimp [W']
      rw [abs_mul, abs_mul, abs_of_pos (hwt_pos s u)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hda_bd s u) (abs_nonneg β))
        (hwt_bd s u) (hwt_pos s u).le (by positivity)
    have hdiff : ∀ᵐ u ∂su2Haar, ∀ s ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun r => W r u) (W' s u) s := by
      refine Eventually.of_forall fun u s _ => ?_
      have h2 : HasDerivAt (fun r => condWilsonWeight β P i (perturbLink U j a ha r) u)
          (condWilsonWeight β P i (perturbLink U j a ha s) u * (β * da s u)) s := by
        unfold condWilsonWeight
        exact ((hda_deriv s u).const_mul β).exp
      have hval : condWilsonWeight β P i (perturbLink U j a ha s) u * (β * da s u) = W' s u := by
        dsimp [W']; ring
      rwa [hval] at h2
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_nhds hW_meas hW_int hW'_meas hbound (integrable_const _) hdiff).2
    rwa [hW'0_eq] at hres
  -- Step 3: Quotient rule gives `HasDerivAt (condExpectLink β P i F ∘ perturbLink) D0 0`.
  have hZpos : 0 < condWilsonZ su2Haar β P i U := condWilsonZ_pos su2Haar β P i U
  have hdiv := hnum.fun_div hden (by rw [perturbLink_zero]; exact hZpos.ne')
  have hZ_eq : condWilsonZ su2Haar β P i U = su2TiltedZ β S := by
    unfold condWilsonZ su2TiltedZ condWilsonWeight
    simp_rw [condWilsonAction_eq_inner4_stapleSum P i hsimple_i U]
    rfl
  have hwt_eq : ∀ u, condWilsonWeight β P i U u = Real.exp (β * SU2.inner4 u S) := fun u => by
    unfold condWilsonWeight
    rw [condWilsonAction_eq_inner4_stapleSum P i hsimple_i U u]
  have hwtU_pos : ∀ u, 0 < condWilsonWeight β P i U u := fun u => by
    rw [hwt_eq]; exact Real.exp_pos _
  have hdH_M_nn : 0 ≤ |β| * vec4Norm (dStapleSum i j P U a) :=
    mul_nonneg (abs_nonneg β) (Real.sqrt_nonneg _)
  have hdH_bd : ∀ u, |dH u| ≤ |β| * vec4Norm (dStapleSum i j P U a) := fun u => by
    dsimp [dH]; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inner4_le_vec4Norm u _) (abs_nonneg β)
  have hdH_meas : Measurable dH := measurable_const.mul (measurable_inner4 _)
  have hFu_meas : Measurable (fun u => F (Function.update U i u)) :=
    hF_meas.comp (measurable_update_link i U)
  have hFu_bd : ∀ u, |F (Function.update U i u)| ≤ MF := fun u => hF_bd _
  have hquot_eq :
      ((∫ u, (dF 0 u + F (Function.update U i u) * dH u) * condWilsonWeight β P i U u ∂su2Haar) *
          condWilsonZ su2Haar β P i (perturbLink U j a ha 0) -
        (∫ u, F (Function.update (perturbLink U j a ha 0) i u) *
          condWilsonWeight β P i (perturbLink U j a ha 0) u ∂su2Haar) *
          (∫ u, dH u * condWilsonWeight β P i U u ∂su2Haar)) /
        (condWilsonZ su2Haar β P i (perturbLink U j a ha 0)) ^ 2 = D0 := by
    rw [perturbLink_zero]
    haveI : IsProbabilityMeasure (su2TiltedMeasure β S) :=
      isProbabilityMeasure_su2TiltedMeasure β S
    have hsplit_num :
        ∫ u, (dF 0 u + F (Function.update U i u) * dH u) * condWilsonWeight β P i U u ∂su2Haar =
          (∫ u, dF 0 u * condWilsonWeight β P i U u ∂su2Haar) +
          (∫ u, (F (Function.update U i u) * dH u) * condWilsonWeight β P i U u ∂su2Haar) := by
      have hi1 : Integrable (fun u => dF 0 u * condWilsonWeight β P i U u) su2Haar :=
        Integrable.of_bound
          (hdF_meas.mul (by simpa [perturbLink_zero] using hwt_meas 0)).aestronglyMeasurable
          (MdF * C_exp) (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwtU_pos u)]
            exact mul_le_mul (hdF_bd u 0 (by simp)) (by simpa [perturbLink_zero] using hwt_bd 0 u)
              (hwtU_pos u).le hMdF)
      have hi2 : Integrable (fun u => (F (Function.update U i u) * dH u) * condWilsonWeight β P i U u) su2Haar :=
        Integrable.of_bound
          ((hFu_meas.mul hdH_meas).mul (by simpa [perturbLink_zero] using hwt_meas 0)).aestronglyMeasurable
          ((MF * (|β| * vec4Norm (dStapleSum i j P U a))) * C_exp) (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hwtU_pos u)]
            exact mul_le_mul (mul_le_mul (hFu_bd u) (hdH_bd u) (abs_nonneg _) hMF)
              (by simpa [perturbLink_zero] using hwt_bd 0 u) (hwtU_pos u).le (mul_nonneg hMF hdH_M_nn))
      have hfun : (fun u => (dF 0 u + F (Function.update U i u) * dH u) * condWilsonWeight β P i U u) =
          fun u => dF 0 u * condWilsonWeight β P i U u +
            (F (Function.update U i u) * dH u) * condWilsonWeight β P i U u := funext fun u => by ring
      rw [hfun, integral_add hi1 hi2]
    have hcov_expand :
        su2TiltedCov β S (fun u => F (Function.update U i u)) dH =
          su2TiltedExpect β S (fun u => F (Function.update U i u) * dH u) -
            su2TiltedExpect β S (fun u => F (Function.update U i u)) *
              su2TiltedExpect β S dH := by
      unfold su2TiltedCov
      simp_rw [← integral_su2TiltedMeasure_eq]
      set μ := su2TiltedMeasure β S
      set ef := ∫ u, F (Function.update U i u) ∂μ
      set eg := ∫ u, dH u ∂μ
      have hf_i : Integrable (fun u => F (Function.update U i u)) μ :=
        Integrable.of_bound hFu_meas.aestronglyMeasurable MF
          (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hFu_bd u)
      have hg_i : Integrable dH μ :=
        Integrable.of_bound hdH_meas.aestronglyMeasurable (|β| * vec4Norm (dStapleSum i j P U a))
          (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hdH_bd u)
      have hfg_i : Integrable (fun u => F (Function.update U i u) * dH u) μ :=
        Integrable.of_bound (hFu_meas.mul hdH_meas).aestronglyMeasurable
          (MF * (|β| * vec4Norm (dStapleSum i j P U a))) (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFu_bd u) (hdH_bd u) (abs_nonneg _) hMF)
      have hfn : (fun u => (F (Function.update U i u) - ef) * (dH u - eg)) =
          fun u => ((F (Function.update U i u) * dH u - eg * F (Function.update U i u)) - ef * dH u) + ef * eg :=
        funext fun u => by ring
      have h1 : Integrable (fun u => F (Function.update U i u) * dH u - eg * F (Function.update U i u)) μ :=
        hfg_i.sub (hf_i.const_mul eg)
      have h2 : Integrable (fun u => (F (Function.update U i u) * dH u - eg * F (Function.update U i u)) - ef * dH u) μ :=
        h1.sub (hg_i.const_mul ef)
      rw [hfn, integral_add h2 (integrable_const _), integral_sub h1 (hg_i.const_mul ef),
          integral_sub hfg_i (hf_i.const_mul eg), integral_const_mul, integral_const_mul]
      simp [ef, eg]; ring
    rw [hsplit_num]
    dsimp only [D0]
    rw [hcov_expand]
    unfold condWilsonExpect su2TiltedExpect
    rw [← hZ_eq]
    simp_rw [← hwt_eq]
    field_simp [hZpos.ne']
    ring
  rw [hquot_eq] at hdiv
  -- Step 4: Bound `|D0| ≤ E_i[|dF 0|] + su2Dobrushin β P i j * √(Var_i(F)(U))`.
  refine ⟨hdiv, ?_⟩
  have hterm1 : |condWilsonExpect su2Haar β P i U (dF 0)| ≤
      condWilsonExpect su2Haar β P i U (fun u => |dF 0 u|) := by
    rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
    exact abs_integral_le_integral_abs
  have hvarF_eq : su2TiltedVar β S (fun u => F (Function.update U i u)) = condVarLink β P i F U := by
    unfold su2TiltedVar condVarLink condExpectLink heatBathOp
    rw [condWilsonExpect_su2Haar_eq_su2TiltedExpect β P i hsimple_i U,
        condWilsonExpect_su2Haar_eq_su2TiltedExpect β P i hsimple_i U]
  have hcs := sq_su2TiltedCov_le β S hFu_meas hdH_meas hMF hdH_M_nn hFu_bd hdH_bd
  have hvar_dH := su2TiltedVar_dStapleSum_le β P i j U a ha
  have hvarF_nn : 0 ≤ condVarLink β P i F U := condVarLink_nonneg β P i F U
  have hkap : su2Dobrushin β P i j = (1 / 2 : ℝ) * |β| * ((sharedPlaqs P i j).card : ℝ) := by
    simp [su2Dobrushin, hij]
  have hterm2 :
      |su2TiltedCov β S (fun u => F (Function.update U i u)) dH| ≤
        su2Dobrushin β P i j * Real.sqrt (condVarLink β P i F U) := by
    rw [hkap]
    have hsq_le :
        (su2TiltedCov β S (fun u => F (Function.update U i u)) dH) ^ 2 ≤
          (((1 / 2 : ℝ) * |β| * ((sharedPlaqs P i j).card : ℝ)) *
            Real.sqrt (condVarLink β P i F U)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvarF_nn, hvarF_eq] at *
      have hmul := mul_le_mul_of_nonneg_left hvar_dH hvarF_nn
      have hrhs_eq :
          ((1 / 2 : ℝ) * |β| * ((sharedPlaqs P i j).card : ℝ)) ^ 2 * condVarLink β P i F U =
            condVarLink β P i F U * ((1 / 4 : ℝ) * β ^ 2 * ((sharedPlaqs P i j).card : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      rw [hrhs_eq]
      exact le_trans hcs hmul
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by positivity))
  calc
    |D0| ≤ |condWilsonExpect su2Haar β P i U (dF 0)| +
        |su2TiltedCov β S (fun u => F (Function.update U i u)) dH| := abs_add_le _ _
    _ ≤ condWilsonExpect su2Haar β P i U (fun u => |dF 0 u|) +
        su2Dobrushin β P i j * Real.sqrt (condVarLink β P i F U) := add_le_add hterm1 hterm2

end GeodesicDifferentiationAndMixedHessian

-- ============================================================================
-- Section 3: `L²(μ)` Gradient Commutation, Iterated Sweep `ℓ²` Minkowski
--            Contraction, and Concrete Global Otto–Reznikoff Poincaré Theorem
-- ============================================================================

section L2GradientCommutationAndGlobalPoincare

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Finite-dimensional `ℓ²` Minkowski inequality on `Fin M`:
    `√(∑ m, (a m + b m)^2) ≤ √(∑ m, (a m)^2) + √(∑ m, (b m)^2)`. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (∑ m ∈ s, (a m + b m) ^ 2) ≤
      Real.sqrt (∑ m ∈ s, (a m) ^ 2) + Real.sqrt (∑ m ∈ s, (b m) ^ 2) := by
  have ha_nn : 0 ≤ ∑ m ∈ s, (a m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb_nn : 0 ≤ ∑ m ∈ s, (b m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (∑ m ∈ s, (a m) ^ 2) + Real.sqrt (∑ m ∈ s, (b m) ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  have hexp : ∑ m ∈ s, (a m + b m) ^ 2 =
      (∑ m ∈ s, (a m) ^ 2) + 2 * (∑ m ∈ s, a m * b m) + ∑ m ∈ s, (b m) ^ 2 := by
    have hpt : ∀ m ∈ s, (a m + b m) ^ 2 = (a m) ^ 2 + 2 * (a m * b m) + (b m) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hdot : ∑ m ∈ s, a m * b m ≤ Real.sqrt (∑ m ∈ s, (a m) ^ 2) * Real.sqrt (∑ m ∈ s, (b m) ^ 2) := by
    have hsq : (∑ m ∈ s, a m * b m) ^ 2 ≤
        (Real.sqrt (∑ m ∈ s, (a m) ^ 2) * Real.sqrt (∑ m ∈ s, (b m) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs
    exact (abs_le.mp (abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))).2
  linarith

/-- Finite-sum `ℓ²` Minkowski inequality over a finite index set `s`. -/
lemma sqrt_sum_finset_sum_sq_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) :
    Real.sqrt (∑ m ∈ t, (∑ k ∈ s, f k m) ^ 2) ≤
      ∑ k ∈ s, Real.sqrt (∑ m ∈ t, (f k m) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun m => (∑ k ∈ insert a s, f k m) ^ 2) =
        fun m => (f a m + ∑ k ∈ s, f k m) ^ 2 := by
      funext m; rw [Finset.sum_insert ha]
    simp_rw [hrew]
    rw [Finset.sum_insert ha]
    exact le_trans (sqrt_sum_add_sq_le t (f a) (fun m => ∑ k ∈ s, f k m))
      (add_le_add le_rfl ih)

/-- `L²(μ)` Minkowski inequality for nonnegative bounded measurable functions on `μ`. -/
lemma sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a b : Ω → ℝ}
    (ha_int : Integrable (fun ω => (a ω) ^ 2) μ)
    (hb_int : Integrable (fun ω => (b ω) ^ 2) μ)
    (hab_int : Integrable (fun ω => a ω * b ω) μ) :
    Real.sqrt (∫ ω, (a ω + b ω) ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, (a ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (b ω) ^ 2 ∂μ) := by
  have ha_nn : 0 ≤ ∫ ω, (a ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb_nn : 0 ≤ ∫ ω, (b ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (∫ ω, (a ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (b ω) ^ 2 ∂μ) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
  have hexp : ∫ ω, (a ω + b ω) ^ 2 ∂μ =
      (∫ ω, (a ω) ^ 2 ∂μ) + 2 * (∫ ω, a ω * b ω ∂μ) + ∫ ω, (b ω) ^ 2 ∂μ := by
    have hpt : (fun ω => (a ω + b ω) ^ 2) =
        fun ω => ((a ω) ^ 2 + 2 * (a ω * b ω)) + (b ω) ^ 2 := funext fun _ => by ring
    have h12 : Integrable (fun ω => (a ω) ^ 2 + 2 * (a ω * b ω)) μ :=
      ha_int.add (hab_int.const_mul 2)
    rw [hpt, integral_add h12 hb_int,
        integral_add ha_int (hab_int.const_mul 2), integral_const_mul]
  rw [hexp]
  -- Cauchy–Schwarz via discriminant `∀ t, 0 ≤ ∫ (a + t * b)^2 ∂μ`.
  have hcs : (∫ ω, a ω * b ω ∂μ) ^ 2 ≤ (∫ ω, (a ω) ^ 2 ∂μ) * (∫ ω, (b ω) ^ 2 ∂μ) := by
    set A := ∫ ω, (b ω) ^ 2 ∂μ
    set B := ∫ ω, a ω * b ω ∂μ
    set C := ∫ ω, (a ω) ^ 2 ∂μ
    have hq : ∀ t : ℝ, 0 ≤ C + 2 * t * B + t ^ 2 * A := fun t => by
      have hnn : 0 ≤ ∫ ω, (a ω + t * b ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hrew : (fun ω => (a ω + t * b ω) ^ 2) =
          fun ω => ((a ω) ^ 2 + (2 * t) * (a ω * b ω)) + t ^ 2 * (b ω) ^ 2 :=
        funext fun _ => by ring
      have h12 : Integrable (fun ω => (a ω) ^ 2 + (2 * t) * (a ω * b ω)) μ :=
        ha_int.add (hab_int.const_mul (2 * t))
      rw [hrew, integral_add h12 (hb_int.const_mul (t ^ 2)),
          integral_add ha_int (hab_int.const_mul (2 * t)), integral_const_mul,
          integral_const_mul] at hnn
      dsimp [A, B, C]; linarith
    rcases eq_or_lt_of_le hb_nn with hA0 | hA_pos
    · by_contra hlt
      push Not at hlt
      have hB_ne : B ≠ 0 := fun h => by rw [h, ← hA0] at hlt; norm_num at hlt
      have hq_big := hq (-(C + 1) / (2 * B))
      have hcalc : C + 2 * (-(C + 1) / (2 * B)) * B + (-(C + 1) / (2 * B)) ^ 2 * A = -1 := by
        rw [← hA0]; field_simp [hB_ne]; ring
      linarith
    · have h1 := mul_nonneg hA_pos.le (hq (-B / A))
      have hsimp : A * (C + 2 * (-B / A) * B + (-B / A) ^ 2 * A) = C * A - B ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith
  have hdot : ∫ ω, a ω * b ω ∂μ ≤ Real.sqrt (∫ ω, (a ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (b ω) ^ 2 ∂μ) := by
    have hsq : (∫ ω, a ω * b ω ∂μ) ^ 2 ≤
        (Real.sqrt (∫ ω, (a ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (b ω) ^ 2 ∂μ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]; exact hcs
    exact (abs_le.mp (abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))).2
  linarith

/-- **THEOREM 4 (`L²(μ)` SINGLE-LINK GRADIENT COMMUTATION ON `wilsonMeasure`):**
    If `G_j` dominates `|∇_j (E_i F)|` pointwise via
      `0 ≤ G_j U ≤ E_i[g_j](U) + κ_{ij} * √(Var_i(F)(U))`
    and link `i` obeys the conditional Poincaré inequality
      `λ_i * Var_i(F)(U) ≤ E_i[g_i^2](U)` (`λ_i > 0`),
    then in `L²(μ)` on `μ = wilsonMeasure (prodHaar (Fin N)) β P`:
      `√(E_μ[G_j^2]) ≤ √(E_μ[g_j^2]) + (κ_{ij} / √λ_i) * √(E_μ[g_i^2])`. -/
theorem l2_gradient_commutation_wilsonMeasure
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F gi gj Gj : (Fin N → SU2) → ℝ} {MF Mgi Mgj MGj κ lam_i : ℝ}
    (hF_meas : Measurable F) (hF_bd : ∀ U, |F U| ≤ MF)
    (hgi_meas : Measurable gi) (hgi_bd : ∀ U, |gi U| ≤ Mgi)
    (hgj_meas : Measurable gj) (hgj_bd : ∀ U, |gj U| ≤ Mgj)
    (hGj_meas : Measurable Gj) (hGj_bd : ∀ U, |Gj U| ≤ MGj)
    (hGj_nn : ∀ U, 0 ≤ Gj U)
    (hκ_nn : 0 ≤ κ) (hlam_pos : 0 < lam_i)
    (hcomm : ∀ U, Gj U ≤ condExpectLink β P i gj U + κ * Real.sqrt (condVarLink β P i F U))
    (hpoinc : ∀ U, lam_i * condVarLink β P i F U ≤
      condExpectLink β P i (fun W => (gi W) ^ 2) U) :
    let μ := wilsonMeasure (prodHaar (Fin N)) β P
    Real.sqrt (∫ U, (Gj U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, (gj U) ^ 2 ∂μ) + (κ / Real.sqrt lam_i) * Real.sqrt (∫ U, (gi U) ^ 2 ∂μ) := by
  intro μ
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_wilsonMeasure _ β P
  set a : (Fin N → SU2) → ℝ := condExpectLink β P i gj
  set b : (Fin N → SU2) → ℝ := fun U => κ * Real.sqrt (condVarLink β P i F U)
  have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hMgj_nn : 0 ≤ Mgj := le_trans (abs_nonneg _) (hgj_bd (fun _ => SU2.one))
  have ha_meas : Measurable a := measurable_heatBathOp su2Haar β P i hgj_meas
  have ha_bd : ∀ U, |a U| ≤ Mgj := fun U => abs_heatBathOp_le su2Haar β P i hgj_meas hgj_bd U
  have hb_meas : Measurable b :=
    measurable_const.mul ((measurable_condVarLink β P i hF_meas hF_bd).sqrt)
  have hb_bd : ∀ U, |b U| ≤ κ * MF := fun U => by
    dsimp [b]
    rw [abs_mul, abs_of_nonneg hκ_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hv := abs_condVarLink_le β P i hF_meas hF_bd U
    rw [abs_of_nonneg (condVarLink_nonneg β P i F U)] at hv
    exact mul_le_mul_of_nonneg_left
      (le_trans (Real.sqrt_le_sqrt hv) (by rw [Real.sqrt_sq hMF_nn])) hκ_nn
  have ha2_int : Integrable (fun U => (a U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (ha_meas.pow_const 2) (fun U => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (ha_bd U))
  have hb2_int : Integrable (fun U => (b U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hb_meas.pow_const 2) (fun U => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hb_bd U))
  have hab_int : Integrable (fun U => a U * b U) μ :=
    integrable_wilsonMeasure_of_bound β P (ha_meas.mul hb_meas) (fun U => by
      rw [abs_mul]; exact mul_le_mul (ha_bd U) (hb_bd U) (abs_nonneg _) hMgj_nn)
  have hGj2_int : Integrable (fun U => (Gj U) ^ 2) μ :=
    integrable_wilsonMeasure_of_bound β P (hGj_meas.pow_const 2) (fun U => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hGj_bd U))
  have hsum2_int : Integrable (fun U => (a U + b U) ^ 2) μ := by
    have hrew : (fun U => (a U + b U) ^ 2) =
        fun U => ((a U) ^ 2 + 2 * (a U * b U)) + (b U) ^ 2 := funext fun _ => by ring
    rw [hrew]
    exact (ha2_int.add (hab_int.const_mul 2)).add hb2_int
  -- Step 1: `√(∫ Gj^2) ≤ √(∫ (a + b)^2) ≤ √(∫ a^2) + √(∫ b^2)`.
  have hmono : ∫ U, (Gj U) ^ 2 ∂μ ≤ ∫ U, (a U + b U) ^ 2 ∂μ :=
    integral_mono hGj2_int hsum2_int fun U =>
      sq_le_sq' (by linarith [hGj_nn U, hcomm U]) (hcomm U)
  have hmink : Real.sqrt (∫ U, (Gj U) ^ 2 ∂μ) ≤
      Real.sqrt (∫ U, (a U) ^ 2 ∂μ) + Real.sqrt (∫ U, (b U) ^ 2 ∂μ) :=
    le_trans (Real.sqrt_le_sqrt hmono) (sqrt_integral_add_sq_le μ
      ha2_int hb2_int hab_int)
  -- Step 2: By Jensen (`sq_condExpectLink_le`) + DLR invariance, `∫ a^2 ∂μ ≤ ∫ gj^2 ∂μ`.
  have hgj2_bd : ∀ U, |(gj U) ^ 2| ≤ Mgj ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hgj_bd U; nlinarith [sq_abs (gj U), abs_nonneg (gj U)]
  have hEgj2_int : Integrable (condExpectLink β P i (fun W => (gj W) ^ 2)) μ :=
    integrable_wilsonMeasure_of_bound β P
      (measurable_heatBathOp su2Haar β P i (hgj_meas.pow_const 2))
      (fun U => abs_heatBathOp_le su2Haar β P i (hgj_meas.pow_const 2) hgj2_bd U)
  have ha_le : ∫ U, (a U) ^ 2 ∂μ ≤ ∫ U, (gj U) ^ 2 ∂μ := by
    calc
      ∫ U, (a U) ^ 2 ∂μ
          ≤ ∫ U, condExpectLink β P i (fun W => (gj W) ^ 2) U ∂μ :=
            integral_mono ha2_int hEgj2_int fun U => sq_condExpectLink_le β P i hgj_meas hgj_bd U
      _ = ∫ U, (gj U) ^ 2 ∂μ :=
            integral_wilsonMeasure_heatBathOp su2Haar β P i (hgj_meas.pow_const 2) hgj2_bd
  -- Step 3: By conditional Poincaré + DLR invariance, `∫ b^2 ∂μ ≤ (κ / √lam_i)^2 * ∫ gi^2 ∂μ`.
  have hgi2_bd : ∀ U, |(gi U) ^ 2| ≤ Mgi ^ 2 := fun U => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hgi_bd U; nlinarith [sq_abs (gi U), abs_nonneg (gi U)]
  have hEgi2_int : Integrable (condExpectLink β P i (fun W => (gi W) ^ 2)) μ :=
    integrable_wilsonMeasure_of_bound β P
      (measurable_heatBathOp su2Haar β P i (hgi_meas.pow_const 2))
      (fun U => abs_heatBathOp_le su2Haar β P i (hgi_meas.pow_const 2) hgi2_bd U)
  have hvar_int : Integrable (condVarLink β P i F) μ :=
    integrable_wilsonMeasure_of_bound β P (measurable_condVarLink β P i hF_meas hF_bd)
      (abs_condVarLink_le β P i hF_meas hF_bd)
  have hpoinc_int : lam_i * ∫ U, condVarLink β P i F U ∂μ ≤ ∫ U, (gi U) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    calc
      ∫ U, lam_i * condVarLink β P i F U ∂μ
          ≤ ∫ U, condExpectLink β P i (fun W => (gi W) ^ 2) U ∂μ :=
            integral_mono (hvar_int.const_mul lam_i) hEgi2_int hpoinc
      _ = ∫ U, (gi U) ^ 2 ∂μ :=
            integral_wilsonMeasure_heatBathOp su2Haar β P i (hgi_meas.pow_const 2) hgi2_bd
  have hb_eq : ∫ U, (b U) ^ 2 ∂μ = κ ^ 2 * ∫ U, condVarLink β P i F U ∂μ := by
    have hfun : (fun U => (b U) ^ 2) = fun U => κ ^ 2 * condVarLink β P i F U := funext fun U => by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (condVarLink_nonneg β P i F U)]
    rw [hfun, integral_const_mul]
  have hb_le : Real.sqrt (∫ U, (b U) ^ 2 ∂μ) ≤
      (κ / Real.sqrt lam_i) * Real.sqrt (∫ U, (gi U) ^ 2 ∂μ) := by
    have hsq_le : ∫ U, (b U) ^ 2 ∂μ ≤
        ((κ / Real.sqrt lam_i) * Real.sqrt (∫ U, (gi U) ^ 2 ∂μ)) ^ 2 := by
      rw [hb_eq, mul_pow, div_pow, Real.sq_sqrt hlam_pos.le,
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      have hdiv : ∫ U, condVarLink β P i F U ∂μ ≤ (∫ U, (gi U) ^ 2 ∂μ) / lam_i :=
        (le_div_iff₀ hlam_pos).mpr (by linarith)
      calc
        κ ^ 2 * ∫ U, condVarLink β P i F U ∂μ
            ≤ κ ^ 2 * ((∫ U, (gi U) ^ 2 ∂μ) / lam_i) :=
              mul_le_mul_of_nonneg_left hdiv (sq_nonneg κ)
        _ = κ ^ 2 / lam_i * ∫ U, (gi U) ^ 2 ∂μ := by ring
    exact le_trans (Real.sqrt_le_sqrt hsq_le)
      (by rw [Real.sqrt_sq (mul_nonneg (div_nonneg hκ_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))])
  exact le_trans hmink (add_le_add (Real.sqrt_le_sqrt ha_le) hb_le)

/-- **THEOREM 5 (ITERATED SWEEP `ℓ²(Fin M)` MINKOWSKI CONTRACTION LEMMA):**
    If nonnegative sweep `L²`-gradient norms `d : ℕ → Fin N → ℝ` satisfy the Gauss–Seidel
    sweep recursion driven by nonnegative zero-diagonal matrix `C : Matrix (Fin N) (Fin N) ℝ`:
      - `d 0 j ≤ g j + ∑_{k < j} C k j * d 0 k`,
      - `d (m + 1) j ≤ ∑_{k > j} C k j * d m k + ∑_{k < j} C k j * d (m + 1) k`,
    then for EVERY `M : ℕ`, the `ℓ²(Fin M)` cumulative norm
    `w M j := √(∑ m : Fin M, (d m.val j)^2)` obeys the static fixed-point inequality:
      `w M j ≤ g j + (Cᵀ *ᵥ w M) j = g j + ∑ k : Fin N, C k j * w M k`. -/
theorem sweep_l2_minkowski_fixed_point {C : Matrix (Fin N) (Fin N) ℝ}
    {g : Fin N → ℝ} {d : ℕ → Fin N → ℝ}
    (hC_nn : ∀ i j, 0 ≤ C i j)
    (hg_nn : ∀ j, 0 ≤ g j)
    (hd_nn : ∀ m j, 0 ≤ d m j)
    (hrec0 : ∀ j : Fin N,
      d 0 j ≤ g j + ∑ k : Fin N, if k.val < j.val then C k j * d 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N),
      d (m + 1) j ≤
        (∑ k : Fin N, if j.val < k.val then C k j * d m k else 0) +
        (∑ k : Fin N, if k.val < j.val then C k j * d (m + 1) k else 0))
    (M : ℕ) (j : Fin N) :
    Real.sqrt (∑ m : Fin M, (d m.val j) ^ 2) ≤
      g j + ∑ k : Fin N, C k j * Real.sqrt (∑ m : Fin M, (d m.val k) ^ 2) := by
  let e0 : Fin M → ℝ := fun m => if m.val = 0 then g j else 0
  let shift : Fin N → Fin M → ℝ := fun k m =>
    if k.val < j.val then C k j * d m.val k
    else if j.val < k.val then
      match m.val with
      | 0 => 0
      | m' + 1 => C k j * d m' k
    else 0
  have hpt : ∀ m : Fin M, d m.val j ≤ e0 m + ∑ k : Fin N, shift k m := by
    intro ⟨m, hm⟩
    cases m with
    | zero =>
      have h0 := hrec0 j
      have he0 : e0 ⟨0, hm⟩ = g j := by simp [e0]
      have hs : ∑ k : Fin N, shift k ⟨0, hm⟩ =
          ∑ k : Fin N, if k.val < j.val then C k j * d 0 k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [shift]
        split_ifs <;> rfl
      rw [he0, hs]; exact h0
    | succ m' =>
      have hS := hrecS m' j
      have he0 : e0 ⟨m' + 1, hm⟩ = 0 := by simp [e0]
      have hs : ∑ k : Fin N, shift k ⟨m' + 1, hm⟩ =
          (∑ k : Fin N, if j.val < k.val then C k j * d m' k else 0) +
          (∑ k : Fin N, if k.val < j.val then C k j * d (m' + 1) k else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [shift]
        by_cases hlt : k.val < j.val
        · have hnot : ¬(j.val < k.val) := by omega
          simp [hlt, hnot]
        · by_cases hgt : j.val < k.val
          · simp [hlt, hgt]
          · simp [hlt, hgt]
      rw [he0, zero_add, hs]; exact hS
  have hsq_le : ∑ m : Fin M, (d m.val j) ^ 2 ≤
      ∑ m : Fin M, (e0 m + ∑ k : Fin N, shift k m) ^ 2 :=
    Finset.sum_le_sum fun m _ => sq_le_sq' (by linarith [hd_nn m.val j, hpt m]) (hpt m)
  have hstep1 : Real.sqrt (∑ m : Fin M, (d m.val j) ^ 2) ≤
      Real.sqrt (∑ m : Fin M, (e0 m) ^ 2) +
        ∑ k : Fin N, Real.sqrt (∑ m : Fin M, (shift k m) ^ 2) :=
    le_trans (Real.sqrt_le_sqrt hsq_le)
      (le_trans (sqrt_sum_add_sq_le Finset.univ e0 (fun m => ∑ k : Fin N, shift k m))
        (add_le_add le_rfl (sqrt_sum_finset_sum_sq_le Finset.univ Finset.univ shift)))
  have he0_norm : Real.sqrt (∑ m : Fin M, (e0 m) ^ 2) ≤ g j := by
    cases M with
    | zero => simp [hg_nn j]
    | succ M' =>
      have hsum : ∑ m : Fin (M' + 1), (e0 m) ^ 2 = (g j) ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp [e0]
      rw [hsum, Real.sqrt_sq (hg_nn j)]
  have hshift_norm : ∀ k : Fin N,
      Real.sqrt (∑ m : Fin M, (shift k m) ^ 2) ≤
        C k j * Real.sqrt (∑ m : Fin M, (d m.val k) ^ 2) := by
    intro k
    have hsum_le : ∑ m : Fin M, (shift k m) ^ 2 ≤
        (C k j) ^ 2 * ∑ m : Fin M, (d m.val k) ^ 2 := by
      by_cases hlt : k.val < j.val
      · have hrew : (fun m : Fin M => (shift k m) ^ 2) = fun m => (C k j) ^ 2 * (d m.val k) ^ 2 :=
          funext fun m => by dsimp [shift]; rw [if_pos hlt, mul_pow]
        simp_rw [hrew, ← Finset.mul_sum]; exact le_rfl
      · by_cases hgt : j.val < k.val
        · cases M with
          | zero => simp
          | succ M' =>
            rw [Fin.sum_univ_succ]
            have h0 : shift k 0 = 0 := by dsimp [shift]; rw [if_neg hlt, if_pos hgt]
            have hsucc : ∀ m : Fin M', (shift k m.succ) ^ 2 = (C k j) ^ 2 * (d m.val k) ^ 2 := by
              intro m; dsimp [shift]; rw [if_neg hlt, if_pos hgt, mul_pow]
            simp_rw [h0, zero_pow two_ne_zero, zero_add, hsucc, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            linarith [sq_nonneg (d M' k)]
        · have hrew : (fun m : Fin M => (shift k m) ^ 2) = fun _ => 0 :=
            funext fun m => by dsimp [shift]; rw [if_neg hlt, if_neg hgt]; norm_num
          simp_rw [hrew, Finset.sum_const_zero]
          exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      Real.sqrt (∑ m : Fin M, (shift k m) ^ 2)
          ≤ Real.sqrt ((C k j) ^ 2 * ∑ m : Fin M, (d m.val k) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = C k j * Real.sqrt (∑ m : Fin M, (d m.val k) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hC_nn k j)]
  exact le_trans hstep1 (add_le_add he0_norm (Finset.sum_le_sum fun k _ => hshift_norm k))

/-- **THEOREM 6 (EXACT GLOBAL OTTO–REZNIKOFF POINCARÉ INEQUALITY ON `wilsonMeasure`,
    BOTH SHARP SCHUR-TEST FORM AND DIRECT `SU24DBlockOttoReznikoffGapBridge` FORM):**
    For any finite-volume `SU(2)` Wilson measure `μ = wilsonMeasure (prodHaar (Fin N)) β P`,
    any bounded measurable observable `F`, uniform single-link gap `lam_min > 0`, symmetric
    nonnegative zero-diagonal interaction matrix `C` with row/col sums `≤ ρ < 1`, and
    iterated sweep `L²`-gradient norms `d m j` satisfying the sweep recursion and
    single-link Poincaré bound `lam_min * E_μ[Var_j(F_{m,j})] ≤ (d m j)^2`, together with
    ANY finite-volume qualitative Poincaré constant `C_fin ≥ 0` controlling the sweep tail
    `Var_μ((fullSweep β P)^[m+1] F) ≤ C_fin * ρ^2 * ∑ j, (d m j)^2`:
    1. **Sharp Schur-Test Volume-Independent Poincaré Inequality (NO factor-of-2 loss):**
         `(lam_min * (1 - ρ)^2) * probVariance μ F ≤ ∑ j : Fin N, (g j)^2`.
    2. **Direct Wiring into `SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_probMeasure_poincare`:**
       With `κ_eff i j := 2 * lam_min * C i j`, whenever `0 ≤ γ` and
       `∀ i, γ ≤ lam_min - ∑ j, κ_eff i j`, directly invokes
       `SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_interacting_poincare` to conclude
         `γ * probVariance μ F ≤ ∑ j : Fin N, (g j)^2`. -/
theorem concrete_wilsonMeasure_otto_reznikoff_poincare
    (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd)
    {C : Matrix (Fin N) (Fin N) ℝ} {g : Fin N → ℝ} {d : ℕ → Fin N → ℝ}
    {lam_min ρ C_fin : ℝ}
    (hlam_pos : 0 < lam_min)
    (hC_diag : ∀ i, C i i = 0)
    (hC_sym : ∀ i j, C i j = C j i)
    (hC_nn : ∀ i j, 0 ≤ C i j)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC_row : ∀ i, ∑ j : Fin N, C i j ≤ ρ)
    (hC_fin_nn : 0 ≤ C_fin)
    (hg_nn : ∀ j, 0 ≤ g j)
    (hd_nn : ∀ m j, 0 ≤ d m j)
    (hrec0 : ∀ j : Fin N,
      d 0 j ≤ g j + ∑ k : Fin N, if k.val < j.val then C k j * d 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N),
      d (m + 1) j ≤
        (∑ k : Fin N, if j.val < k.val then C k j * d m k else 0) +
        (∑ k : Fin N, if k.val < j.val then C k j * d (m + 1) k else 0))
    (hsingle_poinc : ∀ (m : ℕ) (i : Fin N),
      lam_min * ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m] F) i.val) U
        ∂(wilsonMeasure (prodHaar (Fin N)) β P) ≤ (d m i) ^ 2)
    (htail : ∀ m : ℕ,
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[m + 1] F) ≤
        C_fin * ρ ^ 2 * ∑ j : Fin N, (d m j) ^ 2) :
    let μ := wilsonMeasure (prodHaar (Fin N)) β P
    (lam_min * (1 - ρ) ^ 2) * probVariance μ F ≤ ∑ j : Fin N, (g j) ^ 2 ∧
    (∀ γ : ℝ, 0 ≤ γ →
      (∀ i : Fin N, γ ≤ lam_min - ∑ j : Fin N, (2 * lam_min * C i j)) →
      γ * probVariance μ F ≤ ∑ j : Fin N, (g j) ^ 2) := by
  intro μ
  have hC_col : ∀ j, ∑ i : Fin N, C i j ≤ ρ := fun j => by
    have : ∑ i : Fin N, C i j = ∑ i : Fin N, C j i :=
      Finset.sum_congr rfl fun i _ => hC_sym i j
    rw [this]; exact hC_row j
  have hCT_nn : ∀ i j, 0 ≤ C.transpose i j := fun i j => hC_nn j i
  have hCT_row : ∀ i, ∑ j : Fin N, C.transpose i j ≤ ρ := fun i => hC_col i
  have hCT_col : ∀ j, ∑ i : Fin N, C.transpose i j ≤ ρ := fun j => hC_row j
  -- Step 1: For every `M`, cumulative `w M j := √(∑ m : Fin M, (d m j)^2)` obeys
  -- `∑ j, (w M j)^2 ≤ (1 / (1 - ρ)^2) * ∑ j, (g j)^2` via `dobrushin_l2_uniform_poincare_constant`.
  have hw_bound : ∀ M : ℕ,
      ∑ j : Fin N, ∑ m : Fin M, (d m.val j) ^ 2 ≤
        (1 / (1 - ρ) ^ 2) * ∑ j : Fin N, (g j) ^ 2 := by
    intro M
    let w : Fin N → ℝ := fun j => Real.sqrt (∑ m : Fin M, (d m.val j) ^ 2)
    have hw_sq : ∀ j, (w j) ^ 2 = ∑ m : Fin M, (d m.val j) ^ 2 := fun j =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hrec_w : ∀ j, w j ≤ g j + (C.transpose.mulVec w) j := fun j => by
      have h := sweep_l2_minkowski_fixed_point hC_nn hg_nn hd_nn hrec0 hrecS M j
      simpa [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h
    have hdob := dobrushin_l2_uniform_poincare_constant (A := C.transpose)
      (C_blk := 1) (ρ := ρ) (Var := ∑ j : Fin N, (w j) ^ 2)
      hCT_nn zero_le_one hρ0 hρ1 hCT_row hCT_col
      (fun j => Real.sqrt_nonneg _) hrec_w (by simp [w]) le_rfl
    unfold uniformPoincareConst at hdob
    simpa only [hw_sq, one_div] using hdob
  -- Step 2: Finite-`M` telescoping bound for `probVariance μ F - probVariance μ ((fullSweep)^[M] F)`.
  have htele_bound : ∀ M : ℕ,
      probVariance μ F - probVariance μ ((fullSweep β P)^[M] F) ≤
        (1 / lam_min) * ∑ j : Fin N, ∑ m : Fin M, (d m.val j) ^ 2 := by
    intro M
    rw [wilsonMeasure_iterated_sweep_variance_telescoping β P hF hF_bd M, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsp := hsingle_poinc m.val i
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hlam_pos).mpr (by linarith)
  -- Step 3: Pigeonhole + monotonicity kills `probVariance μ ((fullSweep)^[M] F) → 0`.
  set B : ℝ := (1 / (1 - ρ) ^ 2) * ∑ j : Fin N, (g j) ^ 2
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have htail_vanish : ∀ M : ℕ, 0 < M →
      probVariance μ ((fullSweep β P)^[M] F) ≤ (C_fin * ρ ^ 2 * B) / (M : ℝ) := by
    intro M hM_pos
    have hsum_le : ∑ m : Fin M, ∑ j : Fin N, (d m.val j) ^ 2 ≤ B := by
      rw [Finset.sum_comm]; exact hw_bound M
    -- Pigeonhole: `∃ m : Fin M, ∑ j, (d m j)^2 ≤ B / M`.
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hex : ∃ m : Fin M, ∑ j : Fin N, (d m.val j) ^ 2 ≤ B / (M : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ _m : Fin M, B / (M : ℝ) < ∑ m : Fin M, ∑ j : Fin N, (d m.val j) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_pos⟩⟩)
          fun m _ => hall m
      have hconst : ∑ _m : Fin M, B / (M : ℝ) = B := by
        simp [Finset.sum_const, nsmul_eq_mul]
        field_simp [hM_real.ne']
      linarith
    rcases hex with ⟨m, hm⟩
    have hmono := probVariance_fullSweep_iter_antitone β P hF hF_bd (Nat.succ_le_of_lt m.isLt)
    have ht := htail m.val
    calc
      probVariance μ ((fullSweep β P)^[M] F)
          ≤ probVariance μ ((fullSweep β P)^[m.val + 1] F) := hmono
      _ ≤ C_fin * ρ ^ 2 * ∑ j : Fin N, (d m.val j) ^ 2 := ht
      _ ≤ C_fin * ρ ^ 2 * (B / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hm (mul_nonneg hC_fin_nn (sq_nonneg ρ))
      _ = (C_fin * ρ ^ 2 * B) / (M : ℝ) := by ring
  -- Helper: if `A ≤ R + K / M` for all `M ≥ 1` (`K ≥ 0`), then `A ≤ R`.
  have helim : ∀ (A R K : ℝ), 0 ≤ K → (∀ M : ℕ, 0 < M → A ≤ R + K / (M : ℝ)) → A ≤ R := by
    intro A R K hK hall
    by_contra hgt
    push Not at hgt
    have hε : 0 < A - R := sub_pos.mpr hgt
    rcases exists_nat_gt (K / (A - R)) with ⟨M, hM⟩
    have hM_pos : 0 < M := by
      by_contra h0
      have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hM0, Nat.cast_zero] at hM
      have hnn : 0 ≤ K / (A - R) := div_nonneg hK hε.le
      linarith
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hKM : K / (M : ℝ) < A - R := by
      rw [div_lt_iff₀ hM_real]
      have h1 := (div_lt_iff₀ hε).mp hM
      linarith
    linarith [hall M hM_pos]
  -- Conclusion 1: Sharp Schur-Test Volume-Independent Poincaré Inequality.
  have h1 : (lam_min * (1 - ρ) ^ 2) * probVariance μ F ≤ ∑ j : Fin N, (g j) ^ 2 := by
    have hvar_le : probVariance μ F ≤ (1 / lam_min) * B := by
      refine helim (probVariance μ F) ((1 / lam_min) * B) (C_fin * ρ ^ 2 * B)
        (mul_nonneg (mul_nonneg hC_fin_nn (sq_nonneg ρ)) hB_nn) fun M hM_pos => ?_
      have ht1 := htele_bound M
      have ht2 := mul_le_mul_of_nonneg_left (hw_bound M) (one_div_nonneg.mpr hlam_pos.le)
      have ht3 := htail_vanish M hM_pos
      linarith
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hmul := mul_le_mul_of_nonneg_left hvar_le (mul_nonneg hlam_pos.le (sq_nonneg (1 - ρ)))
    have hcancel : (lam_min * (1 - ρ) ^ 2) * ((1 / lam_min) * B) = ∑ j : Fin N, (g j) ^ 2 := by
      dsimp [B]
      field_simp [hlam_pos.ne', h1mρ_pos.ne']
    linarith
  -- Conclusion 2: Direct Wiring into `SU24DBlockOttoReznikoffGapBridge.otto_reznikoff_interacting_poincare`.
  refine ⟨h1, ?_⟩
  intro γ hγ_nn hdom
  refine helim (γ * probVariance μ F) (∑ j : Fin N, (g j) ^ 2) (γ * (C_fin * ρ ^ 2 * B))
    (mul_nonneg hγ_nn (mul_nonneg (mul_nonneg hC_fin_nn (sq_nonneg ρ)) hB_nn)) fun M hM_pos => ?_
  let w : Fin N → ℝ := fun j => Real.sqrt (∑ m : Fin M, (d m.val j) ^ 2)
  let v : Fin N → ℝ := fun j => w j / Real.sqrt lam_min
  let κ_eff : Fin N → Fin N → ℝ := fun i j => 2 * lam_min * C i j
  have hw_nn : ∀ j, 0 ≤ w j := fun j => Real.sqrt_nonneg _
  have hw_sq : ∀ j, (w j) ^ 2 = ∑ m : Fin M, (d m.val j) ^ 2 := fun j =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv_sq : ∀ j, lam_min * (v j) ^ 2 = (w j) ^ 2 := fun j => by
    dsimp [v]; rw [div_pow, Real.sq_sqrt hlam_pos.le]
    field_simp [hlam_pos.ne']
  have hvar_M : probVariance μ F - probVariance μ ((fullSweep β P)^[M] F) ≤
      ∑ j : Fin N, (v j) ^ 2 := by
    have h := htele_bound M
    have hsum_v : ∑ j : Fin N, (v j) ^ 2 = (1 / lam_min) * ∑ j : Fin N, (w j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [v]; rw [div_pow, Real.sq_sqrt hlam_pos.le, one_div, inv_mul_eq_div]
    rw [hsum_v]
    simpa only [hw_sq] using h
  have hOR_M : ∑ j : Fin N, lam_min * (v j) ^ 2 ≤
      (∑ j : Fin N, ∑ k : Fin N, v j * κ_eff j k * v k) + ∑ j : Fin N, (g j) ^ 2 := by
    have hstep_w : ∑ j : Fin N, (w j) ^ 2 ≤
        (∑ j : Fin N, w j * g j) + ∑ j : Fin N, ∑ k : Fin N, w j * C k j * w k := by
      have h1' : ∑ j : Fin N, (w j) ^ 2 ≤
          ∑ j : Fin N, (w j * g j + ∑ k : Fin N, w j * C k j * w k) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hfp := sweep_l2_minkowski_fixed_point hC_nn hg_nn hd_nn hrec0 hrecS M j
        have hmul := mul_le_mul_of_nonneg_left hfp (hw_nn j)
        have hrew : w j * (g j + ∑ k : Fin N, C k j * w k) =
            w j * g j + ∑ k : Fin N, w j * C k j * w k := by
          rw [mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
        rw [sq, ← hrew]; exact hmul
      rwa [Finset.sum_add_distrib] at h1'
    have hyoung : ∑ j : Fin N, w j * g j ≤
        (1 / 2 : ℝ) * (∑ j : Fin N, (w j) ^ 2) + (1 / 2 : ℝ) * (∑ j : Fin N, (g j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (w j - g j)]
    have hbil_eq :
        ∑ j : Fin N, ∑ k : Fin N, v j * κ_eff j k * v k =
          2 * ∑ j : Fin N, ∑ k : Fin N, w j * C k j * w k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [v, κ_eff]
      rw [hC_sym j k]
      have hne : Real.sqrt lam_min ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
      field_simp [hne]
      rw [Real.sq_sqrt hlam_pos.le]
    simp_rw [hv_sq]
    rw [hbil_eq]
    linarith
  have hPO := otto_reznikoff_interacting_poincare
    (lam := fun _ => lam_min) (v := v) (κ := κ_eff) (γ := γ)
    (VarF := probVariance μ F - probVariance μ ((fullSweep β P)^[M] F))
    (EnergyF := ∑ j : Fin N, (g j) ^ 2)
    (fun i => by simp [κ_eff, hC_diag i])
    (fun i j => by simp [κ_eff, hC_sym i j])
    (fun i j => mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) (hC_nn i j))
    hγ_nn hdom hvar_M hOR_M
  have htv := htail_vanish M hM_pos
  have hmul_tv := mul_le_mul_of_nonneg_left htv hγ_nn
  have hdiv_rew : γ * ((C_fin * ρ ^ 2 * B) / (M : ℝ)) = (γ * (C_fin * ρ ^ 2 * B)) / (M : ℝ) := by
    ring
  linarith

end L2GradientCommutationAndGlobalPoincare

-- ============================================================================
-- Section 4: Direct Downstream Wiring into `SU24DBlockOttoReznikoffGapBridge`
--            (Strong-Coupling & Weak-Coupling Small-Field Regimes)
-- ============================================================================

section DownstreamRegimes

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Concrete Otto–Reznikoff interaction matrix on the physical 4D `SU(2)` Wilson measure:
    `su2OttoReznikoffKappa β P i j := su2Dobrushin β P i j = (1/2) * |β| * |sharedPlaqs P i j|` (`i ≠ j`). -/
def su2OttoReznikoffKappa (β : ℝ) (P : Finset (Plaq src dst)) : Matrix (Fin N) (Fin N) ℝ :=
  su2Dobrushin β P

/-- **4D Hypercubic Row-Sum Bound:** `∑ j, su2OttoReznikoffKappa β P i j ≤ 9 * |β|`. -/
theorem su2OttoReznikoffKappa_4d_row_sum_le (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6) (i : Fin N) :
    ∑ j : Fin N, su2OttoReznikoffKappa β P i j ≤ 9 * |β| :=
  su2Dobrushin_4d_row_sum_le β P h4d i

/-- **4D Temporal-Gauge Row-Sum Bound:** whenever each spatial link shares at most `14`
    plaquette incidences with distinct neighbors (`∑_{j ≠ i} |sharedPlaqs P i j| ≤ 14`),
    `∑ j, su2OttoReznikoffKappa β P i j ≤ 7 * |β|`. -/
theorem su2OttoReznikoffKappa_temporal_row_sum_le (β : ℝ) (P : Finset (Plaq src dst))
    (htemp : ∀ i : Fin N, ∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) ≤ 14)
    (i : Fin N) :
    ∑ j : Fin N, su2OttoReznikoffKappa β P i j ≤ 7 * |β| := by
  have hreal : ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) ≤ 14 := by
    exact_mod_cast htemp i
  have hrew :
      ∑ j : Fin N, su2OttoReznikoffKappa β P i j =
        ((1 / 2 : ℝ) * |β|) *
          ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold su2OttoReznikoffKappa su2Dobrushin
    by_cases h : i = j <;> simp [h]
  rw [hrew]
  calc
    ((1 / 2 : ℝ) * |β|) *
        ((∑ j : Fin N, (if i = j then 0 else (sharedPlaqs P i j).card) : ℕ) : ℝ)
        ≤ ((1 / 2 : ℝ) * |β|) * 14 := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 7 * |β| := by ring

/-- **THEOREM 7 (STRONG-COUPLING OTTO–REZNIKOFF MATRIX GAP ON 4D `SU(2)` WILSON LATTICES):**
    Feeds the concrete interaction matrix `su2OttoReznikoffKappa β P` (4D row sum `≤ 9 * |β|`)
    directly into `SU24DBlockOttoReznikoffGapBridge.su2_4d_block_gap_all_beta_of_small_hessian`
    with `su2Full3DGap (z i) = max 3 (|z i| - 4) ≥ 3`:
    for every `β` with `9 * |β| < 3` (i.e., `|β| < 1 / 3`) and ALL staple configurations `z`:
    `γ₀ := 3 - 9 * |β| > 0` yields strict Otto–Reznikoff matrix coercivity and interacting-block
    Poincaré inequality. -/
theorem su2_4d_strong_coupling_otto_reznikoff_matrix_gap
    (β : ℝ) (P : Finset (Plaq src dst)) (z : Fin N → ℝ)
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hβ : 9 * |β| < 3) :
    let γ₀ : ℝ := 3 - 9 * |β|
    0 < γ₀ ∧
    (∀ i : Fin N, γ₀ ≤ su2Full3DGap (z i) - ∑ j : Fin N, su2OttoReznikoffKappa β P i j) ∧
    (∀ v : Fin N → ℝ,
      γ₀ * ∑ i : Fin N, (v i) ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N,
          v i * ottoReznikoffMatrix (fun k => su2Full3DGap (z k)) (su2OttoReznikoffKappa β P) i j * v j) ∧
    (∀ (v : Fin N → ℝ) (VarF EnergyF : ℝ),
      VarF ≤ ∑ i : Fin N, (v i) ^ 2 →
      ∑ i : Fin N, su2Full3DGap (z i) * (v i) ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin N, v i * su2OttoReznikoffKappa β P i j * v j) + EnergyF →
      γ₀ * VarF ≤ EnergyF) := by
  intro γ₀
  have hγ₀_pos : 0 < γ₀ := sub_pos.mpr hβ
  have hrow : ∀ i : Fin N, ∑ j : Fin N, su2OttoReznikoffKappa β P i j ≤ 3 - γ₀ := fun i => by
    dsimp [γ₀]
    linarith [su2OttoReznikoffKappa_4d_row_sum_le β P h4d i]
  rcases su2_4d_block_gap_all_beta_of_small_hessian
      (z := z) (κ := su2OttoReznikoffKappa β P) (γ₀ := γ₀)
      (su2Dobrushin_diag β P) (su2Dobrushin_symm β P) (su2Dobrushin_nonneg β P)
      hγ₀_pos hrow with ⟨h1, h2, h3⟩
  exact ⟨hγ₀_pos, h1, h2, h3⟩

/-- **THEOREM 8 (CONCRETE STRONG-COUPLING VOLUME-INDEPENDENT POINCARÉ GAP ON 4D `SU(2)` WILSON MEASURE):**
    Applies `concrete_wilsonMeasure_otto_reznikoff_poincare` with `λ_min = 3` and
    `C i j := su2OttoReznikoffKappa β P i j / √3` (`ρ := 9 * |β| / √3 = 3 * √3 * |β|`):
    for EVERY `β` with `9 * |β| < √3` (`|β| < √3 / 9 ≈ 0.19245`), yields the strictly positive,
    volume-independent Poincaré spectral gap
      `3 * (1 - 9 * |β| / √3)^2 > 0`
    directly on `wilsonMeasure (prodHaar (Fin N)) β P`. -/
theorem su2_4d_strong_coupling_concrete_poincare_gap
    (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hβ : 9 * |β| < Real.sqrt 3)
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd)
    {g : Fin N → ℝ} {d : ℕ → Fin N → ℝ} {C_fin : ℝ}
    (hC_fin_nn : 0 ≤ C_fin)
    (hg_nn : ∀ j, 0 ≤ g j)
    (hd_nn : ∀ m j, 0 ≤ d m j)
    (hrec0 : ∀ j : Fin N,
      d 0 j ≤ g j + ∑ k : Fin N,
        if k.val < j.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N),
      d (m + 1) j ≤
        (∑ k : Fin N,
          if j.val < k.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d m k else 0) +
        (∑ k : Fin N,
          if k.val < j.val then (su2OttoReznikoffKappa β P k j / Real.sqrt 3) * d (m + 1) k else 0))
    (hsingle_poinc : ∀ (m : ℕ) (i : Fin N),
      3 * ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m] F) i.val) U
        ∂(wilsonMeasure (prodHaar (Fin N)) β P) ≤ (d m i) ^ 2)
    (htail : ∀ m : ℕ,
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[m + 1] F) ≤
        C_fin * (9 * |β| / Real.sqrt 3) ^ 2 * ∑ j : Fin N, (d m j) ^ 2) :
    let γ : ℝ := 3 * (1 - 9 * |β| / Real.sqrt 3) ^ 2
    0 < γ ∧
    γ * probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F ≤ ∑ j : Fin N, (g j) ^ 2 := by
  intro γ
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ0 : 0 ≤ 9 * |β| / Real.sqrt 3 := div_nonneg (by positivity) hsq3_pos.le
  have hρ1 : 9 * |β| / Real.sqrt 3 < 1 := (div_lt_one hsq3_pos).mpr hβ
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hρ1))
  let C : Matrix (Fin N) (Fin N) ℝ := fun i j => su2OttoReznikoffKappa β P i j / Real.sqrt 3
  have hC_row : ∀ i, ∑ j : Fin N, C i j ≤ 9 * |β| / Real.sqrt 3 := fun i => by
    dsimp [C]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (su2OttoReznikoffKappa_4d_row_sum_le β P h4d i) hsq3_pos.le
  have hres := concrete_wilsonMeasure_otto_reznikoff_poincare β P hF hF_bd
    (C := C) (lam_min := 3) (ρ := 9 * |β| / Real.sqrt 3) (C_fin := C_fin)
    (by norm_num)
    (fun i => by simp [C, su2OttoReznikoffKappa, su2Dobrushin_diag])
    (fun i j => by simp [C, su2OttoReznikoffKappa, su2Dobrushin_symm])
    (fun i j => div_nonneg (su2Dobrushin_nonneg β P i j) hsq3_pos.le)
    hρ0 hρ1 hC_row hC_fin_nn hg_nn hd_nn hrec0 hrecS hsingle_poinc htail
  exact ⟨hγ_pos, hres.1⟩

/-- **THEOREM 9 (LARGE-FIELD-SUPPRESSED SMALL-FIELD LINEAR-IN-`β` CONCRETE POINCARÉ GAP):**
    In the 4D `SU(2)` small-field sector where every link has staple strength `5 * β ≤ z i`
    (`β ≥ 2`, so `su2Full3DGap (z i) ≥ 5 * β - 4 > 0`) and effective interaction matrix `κ`
    has row sum `∑ j, κ i j ≤ α * β` (`0 ≤ α < 5`, `β > 4 / (5 - α)`):
    1. Directly instantiates `SU24DBlockOttoReznikoffGapBridge.su2_4d_axial_block_linear_in_beta_gap`
       for the linear-in-`β` Otto–Reznikoff matrix gap `γ_OR(β) = (5 - α) * β - 4 > 0`.
    2. Instantiates `concrete_wilsonMeasure_otto_reznikoff_poincare` with
       `λ_min := 5 * β - 4` and `C i j := κ i j / (5 * β - 4)` (`ρ := (α * β) / (5 * β - 4) < 1`),
       proving the concrete volume-independent Poincaré spectral gap
         `γ_concrete(β) = ((5 - α) * β - 4)^2 / (5 * β - 4) > 0`
       growing linearly in `β` directly on `wilsonMeasure (prodHaar (Fin N)) β P`. -/
theorem su2_4d_small_field_linear_in_beta_concrete_poincare_gap
    (β α : ℝ) (P : Finset (Plaq src dst)) (z : Fin N → ℝ)
    (κ : Fin N → Fin N → ℝ)
    (hκ_diag : ∀ i, κ i i = 0)
    (hκ_sym : ∀ i j, κ i j = κ j i)
    (hκ_nn : ∀ i j, 0 ≤ κ i j)
    (hβ : 2 ≤ β) (hα0 : 0 ≤ α) (hα5 : α < 5)
    (hz : ∀ i, 5 * β ≤ z i)
    (hrow : ∀ i, ∑ j : Fin N, κ i j ≤ α * β)
    (hβ_thresh : 4 / (5 - α) < β)
    {F : (Fin N → SU2) → ℝ} {M_bd : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M_bd)
    {g : Fin N → ℝ} {d : ℕ → Fin N → ℝ} {C_fin : ℝ}
    (hC_fin_nn : 0 ≤ C_fin)
    (hg_nn : ∀ j, 0 ≤ g j)
    (hd_nn : ∀ m j, 0 ≤ d m j)
    (hrec0 : ∀ j : Fin N,
      d 0 j ≤ g j + ∑ k : Fin N,
        if k.val < j.val then (κ k j / (5 * β - 4)) * d 0 k else 0)
    (hrecS : ∀ (m : ℕ) (j : Fin N),
      d (m + 1) j ≤
        (∑ k : Fin N, if j.val < k.val then (κ k j / (5 * β - 4)) * d m k else 0) +
        (∑ k : Fin N, if k.val < j.val then (κ k j / (5 * β - 4)) * d (m + 1) k else 0))
    (hsingle_poinc : ∀ (m : ℕ) (i : Fin N),
      (5 * β - 4) * ∫ U, condVarLink β P i (partialSweep β P ((fullSweep β P)^[m] F) i.val) U
        ∂(wilsonMeasure (prodHaar (Fin N)) β P) ≤ (d m i) ^ 2)
    (htail : ∀ m : ℕ,
      probVariance (wilsonMeasure (prodHaar (Fin N)) β P) ((fullSweep β P)^[m + 1] F) ≤
        C_fin * (α * β / (5 * β - 4)) ^ 2 * ∑ j : Fin N, (d m j) ^ 2) :
    let γ_OR : ℝ := (5 - α) * β - 4
    let γ_concrete : ℝ := ((5 - α) * β - 4) ^ 2 / (5 * β - 4)
    0 < γ_OR ∧
    0 < γ_concrete ∧
    (∀ v : Fin N → ℝ,
      γ_OR * ∑ i : Fin N, (v i) ^ 2 ≤
        ∑ i : Fin N, ∑ j : Fin N,
          v i * ottoReznikoffMatrix (fun k => su2Full3DGap (z k)) κ i j * v j) ∧
    γ_concrete * probVariance (wilsonMeasure (prodHaar (Fin N)) β P) F ≤ ∑ j : Fin N, (g j) ^ 2 := by
  intro γ_OR γ_concrete
  have hOR := su2_4d_axial_block_linear_in_beta_gap
    hκ_diag hκ_sym hκ_nn hβ hα0 hα5 hz hrow hβ_thresh
  have h5β_pos : 0 < 5 * β - 4 := by linarith
  have hγOR_pos : 0 < γ_OR := hOR.1
  have hρ0 : 0 ≤ α * β / (5 * β - 4) := div_nonneg (mul_nonneg hα0 (by linarith)) h5β_pos.le
  have hρ1 : α * β / (5 * β - 4) < 1 := by
    rw [div_lt_one h5β_pos]
    dsimp [γ_OR] at hγOR_pos
    linarith
  have hγc_pos : 0 < γ_concrete := div_pos (sq_pos_of_pos hγOR_pos) h5β_pos
  let C : Matrix (Fin N) (Fin N) ℝ := fun i j => κ i j / (5 * β - 4)
  have hC_row : ∀ i, ∑ j : Fin N, C i j ≤ α * β / (5 * β - 4) := fun i => by
    dsimp [C]; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hrow i) h5β_pos.le
  have hres := concrete_wilsonMeasure_otto_reznikoff_poincare β P hF hF_bd
    (C := C) (lam_min := 5 * β - 4) (ρ := α * β / (5 * β - 4)) (C_fin := C_fin)
    h5β_pos
    (fun i => by simp [C, hκ_diag i])
    (fun i j => by simp [C, hκ_sym i j])
    (fun i j => div_nonneg (hκ_nn i j) h5β_pos.le)
    hρ0 hρ1 hC_row hC_fin_nn hg_nn hd_nn hrec0 hrecS hsingle_poinc htail
  have hgap_eq : (5 * β - 4) * (1 - α * β / (5 * β - 4)) ^ 2 = γ_concrete := by
    dsimp [γ_concrete]
    field_simp [h5β_pos.ne']
    ring
  rw [hgap_eq] at hres
  exact ⟨hγOR_pos, hγc_pos, hOR.2.1, hres.1⟩

end DownstreamRegimes

end

-- ============================================================================
-- Section 5: Explicit Axiom Audit
-- ============================================================================

#print axioms condVarLink_eq_expect_sq_sub_sq
#print axioms integral_wilsonMeasure_condVarLink_eq
#print axioms law_of_total_variance_wilsonMeasure
#print axioms wilsonMeasure_sweep_variance_telescoping
#print axioms wilsonMeasure_iterated_sweep_variance_telescoping
#print axioms hasDerivAt_halfTr_mul_su2Exp_abs_le
#print axioms hasDerivAt_mixedHessian_wilsonAction_abs_le
#print axioms su2TiltedVar_dStapleSum_le
#print axioms hasDerivAt_condExpectLink_perturbLink
#print axioms l2_gradient_commutation_wilsonMeasure
#print axioms sweep_l2_minkowski_fixed_point
#print axioms concrete_wilsonMeasure_otto_reznikoff_poincare
#print axioms su2_4d_strong_coupling_otto_reznikoff_matrix_gap
#print axioms su2_4d_strong_coupling_concrete_poincare_gap
#print axioms su2_4d_small_field_linear_in_beta_concrete_poincare_gap

end MathIR.YM.SU2OttoReznikoffConcreteGibbs
