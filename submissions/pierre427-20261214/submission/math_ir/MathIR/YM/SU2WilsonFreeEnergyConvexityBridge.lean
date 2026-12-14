/-
  MathIR/YM/SU2WilsonFreeEnergyConvexityBridge.lean
  -------------------------------------------------
  Exact Finite-Volume Free-Energy Density Bounds, Parametric Differentiation Under the
  Bochner Integral, Volume-Uniform 1-Lipschitz Continuity, Plaquette Susceptibility
  (Variance) Identity, Monotonicity of Internal Energy, and Exact Convexity of the
  Physical 4D `SU(2)` Wilson Free Energy (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Categories C & D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` directly on
  the actual continuous finite-volume 4D `SU(2)` Wilson lattice gauge measure imported
  from `MathIR.YM.SU2PhysicalWilsonMeasure` (zero duplication of group, lattice, action,
  Boltzmann weight, partition function, or Haar measure primitives).

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Physical Finite-Volume Free Energy & Volume-Uniform Density Bounds:**
     - `plaqSum L U := ∑ p : Fin L.P, halfTr (plaqHolonomy L U p)` with
       `wilsonAction β L U = β * plaqSum L U` and `|plaqSum L U| ≤ L.P`.
     - `wilsonFreeEnergy L μ β := Real.log (wilsonZ β L μ)` and
       `wilsonFreeEnergyDensity L μ β := wilsonFreeEnergy L μ β / (L.P : ℝ)`.
     - `abs_wilsonFreeEnergyDensity_le`: for `0 < L.P` and any probability measure `μ`
       (in particular `prodHaarMeasure L.E canonicalHaarSU2`),
       `|wilsonFreeEnergyDensity L μ β| ≤ |β|` uniformly in lattice volume `L`.
  2. **Exact Differentiation Under the Bochner Integral (`HasDerivAt`):**
     - `hasDerivAt_integral_mul_wilsonBoltzmann`: general dominated parametric
       differentiation under the Bochner integral on `Metric.ball β₀ 1` for any bounded
       continuous observable `g`.
     - `hasDerivAt_wilsonZ`: `d/dβ Z_{β,L} = ∫ plaqSum(U) * exp(S_W(β, U)) dμ(U)`.
     - `hasDerivAt_wilsonFreeEnergy`: `d/dβ log Z_{β,L} = ⟨plaqSum⟩_{β,L}`.
     - `hasDerivAt_wilsonFreeEnergyDensity`:
       `d/dβ ((1 / L.P) log Z_{β,L}) = (1 / L.P) ⟨plaqSum⟩_{β,L}` (the physical average
       plaquette).
  3. **Volume-Uniform 1-Lipschitz Continuity of the Physical Free-Energy Density:**
     - `abs_wilsonInternalEnergy_le`: `|⟨plaqSum⟩_{β,L}| ≤ L.P`.
     - `abs_wilsonAvgPlaquette_le`: `|(1 / L.P) ⟨plaqSum⟩_{β,L}| ≤ 1` for `0 < L.P`.
     - `wilsonFreeEnergyDensity_lipschitz`: for all `β₁ β₂ : ℝ` and all lattices `L`
       with `0 < L.P`, `|f_L(β₂) - f_L(β₁)| ≤ |β₂ - β₁|` (uniform in volume `L`,
       enabling Arzelà–Ascoli / subsequential thermodynamic-limit extraction).
  4. **Exact Second Derivative = Plaquette Susceptibility (Variance) & Convexity:**
     - `wilsonVariance β L μ f := ∫ U, (f U - wilsonExpect β L μ f) ^ 2 ∂(wilsonMeasure β L μ)`
       with `wilsonVariance_nonneg : 0 ≤ wilsonVariance β L μ f` and
       `wilsonVariance_eq_sub_sq : Var(f) = E[f²] - E[f]²`.
     - `hasDerivAt_wilsonInternalEnergy`: `d/dβ ⟨plaqSum⟩_{β,L} = Var_{β,L}(plaqSum)`.
     - `wilsonInternalEnergy_monotone`: `Monotone (fun β => ⟨plaqSum⟩_{β,L})`.
     - `wilsonFreeEnergy_convex` & `wilsonFreeEnergyDensity_convex`: exact global
       convexity of `β ↦ log Z_{β,L}` and `β ↦ (1 / L.P) log Z_{β,L}` on `Set.univ`.

  `what_it_does_not_establish`:
  - Does NOT prove existence or uniqueness of the infinite-volume limit
    `lim_{|Λ| → ∞} wilsonFreeEnergyDensity L μ β` (e.g., via subadditivity / boundary
    comparison across nested 4D hypercubic boxes), nor analyticity of the limiting free
    energy in `β`.
  - Does NOT establish the continuum limit (`a → 0`), reflection positivity, or a positive
    mass gap for 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure

set_option maxHeartbeats 300000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2WilsonFreeEnergyConvexity

noncomputable section

-- ============================================================================
-- Section 1: Coupling-Free Plaquette Sum & Finite-Volume Free Energy Density
-- ============================================================================

/-- Coupling-free physical plaquette sum `P(U) = ∑_p (1/2) ReTr(U_p)` on a finite
    lattice `L`. -/
def plaqSum (L : FiniteLattice) (U : GaugeConfig L.E) : ℝ :=
  ∑ p : Fin L.P, halfTr (plaqHolonomy L U p)

lemma wilsonAction_eq_mul_plaqSum (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonAction β L U = β * plaqSum L U :=
  rfl

lemma continuous_plaqSum (L : FiniteLattice) : Continuous (plaqSum L) := by
  unfold plaqSum
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L p)

lemma abs_plaqSum_le (L : FiniteLattice) (U : GaugeConfig L.E) :
    |plaqSum L U| ≤ (L.P : ℝ) := by
  unfold plaqSum
  calc
    |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)|
      ≤ ∑ p : Fin L.P, |halfTr (plaqHolonomy L U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin L.P, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact abs_le.mpr (halfTr_mem_Icc (plaqHolonomy L U p))
    _ = (L.P : ℝ) := by simp

/-- Physical finite-volume Wilson free energy `F_{L}(β) = log Z_{β,L}`. -/
def wilsonFreeEnergy (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) (β : ℝ) : ℝ :=
  Real.log (wilsonZ β L μ)

/-- Physical finite-volume Wilson free-energy density `f_{L}(β) = (1 / L.P) log Z_{β,L}`. -/
def wilsonFreeEnergyDensity (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) (β : ℝ) : ℝ :=
  wilsonFreeEnergy L μ β / (L.P : ℝ)

lemma integrable_wilsonBoltzmann (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    Integrable (wilsonBoltzmann β L) μ := by
  refine Integrable.of_bound (continuous_wilsonBoltzmann β L).measurable.aestronglyMeasurable
    (Real.exp (|β| * (L.P : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann_pos β L U)]
  exact (wilsonBoltzmann_bounds β L U).2

lemma integrable_mul_wilsonBoltzmann (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    {g : GaugeConfig L.E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ U, |g U| ≤ M) :
    Integrable (fun U => g U * wilsonBoltzmann β L U) μ := by
  refine Integrable.of_bound
    (hg.mul (continuous_wilsonBoltzmann β L)).measurable.aestronglyMeasurable
    (M * Real.exp (|β| * (L.P : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L U)]
  exact mul_le_mul (hM U) (wilsonBoltzmann_bounds β L U).2
    (wilsonBoltzmann_pos β L U).le (le_trans (abs_nonneg (g U)) (hM U))

/-- Uniform two-sided bounds on the physical Wilson partition function `Z_{β,L}`:
    `exp(-|β| * L.P) ≤ Z_{β,L} ≤ exp(|β| * L.P)`. -/
theorem wilsonZ_bounds (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    Real.exp (-|β| * (L.P : ℝ)) ≤ wilsonZ β L μ ∧
      wilsonZ β L μ ≤ Real.exp (|β| * (L.P : ℝ)) := by
  have hint_w := integrable_wilsonBoltzmann β L μ
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-|β| * (L.P : ℝ)))) hint_w
      (fun U => (wilsonBoltzmann_bounds β L U).1)
    simpa [wilsonZ, integral_const, probReal_univ] using h
  · have h := integral_mono hint_w (integrable_const (Real.exp (|β| * (L.P : ℝ))))
      (fun U => (wilsonBoltzmann_bounds β L U).2)
    simpa [wilsonZ, integral_const, probReal_univ] using h

/-- Uniform finite-volume bound on the physical Wilson free energy:
    `|log Z_{β,L}| ≤ |β| * L.P`. -/
theorem abs_wilsonFreeEnergy_le (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    |wilsonFreeEnergy L μ β| ≤ |β| * (L.P : ℝ) := by
  have hZpos : 0 < wilsonZ β L μ := wilsonZ_pos β L μ
  have ⟨hlo, hhi⟩ := wilsonZ_bounds β L μ
  unfold wilsonFreeEnergy
  rw [abs_le]
  constructor
  · have h1 := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at h1
    linarith
  · have h2 := Real.log_le_log hZpos hhi
    rw [Real.log_exp] at h2
    exact h2

/-- **Volume-Uniform Free-Energy Density Bound:**
    For every lattice `L` with `0 < L.P` and every probability measure `μ` on
    `GaugeConfig L.E` (in particular `prodHaarMeasure L.E canonicalHaarSU2`),
    `|wilsonFreeEnergyDensity L μ β| ≤ |β|` uniformly in lattice volume `L`. -/
theorem abs_wilsonFreeEnergyDensity_le (β : ℝ) (L : FiniteLattice) (hP : 0 < L.P)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    |wilsonFreeEnergyDensity L μ β| ≤ |β| := by
  have hPpos : (0 : ℝ) < (L.P : ℝ) := Nat.cast_pos.mpr hP
  unfold wilsonFreeEnergyDensity
  rw [abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
  exact abs_wilsonFreeEnergy_le β L μ

-- ============================================================================
-- Section 2: Exact Differentiation Under the Bochner Integral (`HasDerivAt`)
-- ============================================================================

/-- General dominated parametric differentiation under the Bochner integral for
    `β ↦ ∫ U, g(U) * exp(β * plaqSum L U) ∂μ` with bounded continuous `g`. -/
theorem hasDerivAt_integral_mul_wilsonBoltzmann
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    {g : GaugeConfig L.E → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ U, |g U| ≤ M)
    (β₀ : ℝ) :
    HasDerivAt
      (fun β => ∫ U, g U * wilsonBoltzmann β L U ∂μ)
      (∫ U, g U * plaqSum L U * wilsonBoltzmann β₀ L U ∂μ)
      β₀ := by
  have hM_nn : 0 ≤ M := by
    have U0 : GaugeConfig L.E := fun _ => (1 : SU2)
    exact le_trans (abs_nonneg (g U0)) (hM U0)
  let F : ℝ → GaugeConfig L.E → ℝ := fun β U => g U * wilsonBoltzmann β L U
  let F' : ℝ → GaugeConfig L.E → ℝ := fun β U => g U * plaqSum L U * wilsonBoltzmann β L U
  let C : ℝ := M * (L.P : ℝ) * Real.exp ((|β₀| + 1) * (L.P : ℝ))
  have hs : Metric.ball β₀ 1 ∈ nhds β₀ := Metric.ball_mem_nhds β₀ zero_lt_one
  have hF_meas : ∀ᶠ β in nhds β₀, AEStronglyMeasurable (F β) μ :=
    Filter.Eventually.of_forall fun β =>
      (hg.mul (continuous_wilsonBoltzmann β L)).measurable.aestronglyMeasurable
  have hF_int : Integrable (F β₀) μ :=
    integrable_mul_wilsonBoltzmann β₀ L μ hg hM
  have hF'_meas : AEStronglyMeasurable (F' β₀) μ :=
    ((hg.mul (continuous_plaqSum L)).mul
      (continuous_wilsonBoltzmann β₀ L)).measurable.aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂μ, ∀ β ∈ Metric.ball β₀ 1, ‖F' β U‖ ≤ C := by
    refine Filter.Eventually.of_forall fun U β hβ => ?_
    have hβ_dist : |β - β₀| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hβ
    have hβ_abs : |β| ≤ |β₀| + 1 := by
      have htri : |β| ≤ |β - β₀| + |β₀| := by
        simpa [sub_add_cancel] using abs_add_le (β - β₀) β₀
      linarith
    have hBoltz : wilsonBoltzmann β L U ≤ Real.exp ((|β₀| + 1) * (L.P : ℝ)) := by
      refine le_trans (wilsonBoltzmann_bounds β L U).2 (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right hβ_abs (Nat.cast_nonneg L.P)
    show ‖g U * plaqSum L U * wilsonBoltzmann β L U‖ ≤
      M * (L.P : ℝ) * Real.exp ((|β₀| + 1) * (L.P : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L U)]
    have h1 : |g U| * |plaqSum L U| ≤ M * (L.P : ℝ) :=
      mul_le_mul (hM U) (abs_plaqSum_le L U) (abs_nonneg _) hM_nn
    exact mul_le_mul h1 hBoltz (wilsonBoltzmann_pos β L U).le (mul_nonneg hM_nn (Nat.cast_nonneg L.P))
  have h_bound_int : Integrable (fun _ : GaugeConfig L.E => C) μ := integrable_const C
  have h_diff : ∀ᵐ U ∂μ, ∀ β ∈ Metric.ball β₀ 1, HasDerivAt (fun t => F t U) (F' β U) β := by
    refine Filter.Eventually.of_forall fun U β _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => t * plaqSum L U) (plaqSum L U) β := by
      simpa [one_mul] using (hasDerivAt_id β).mul_const (plaqSum L U)
    have hexp : HasDerivAt (fun t : ℝ => wilsonBoltzmann t L U)
        (wilsonBoltzmann β L U * plaqSum L U) β := by
      simpa [wilsonBoltzmann, wilsonAction_eq_mul_plaqSum] using hlin.exp
    have hmul := hexp.const_mul (g U)
    have hring : g U * (wilsonBoltzmann β L U * plaqSum L U) =
        g U * plaqSum L U * wilsonBoltzmann β L U := by ring
    simpa [F, F', hring] using hmul
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2

/-- **Exact Derivative of the Physical Wilson Partition Function:**
    `d/dβ Z_{β,L} = ∫ plaqSum(U) * wilsonBoltzmann(β, L, U) ∂μ`. -/
theorem hasDerivAt_wilsonZ
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] (β : ℝ) :
    HasDerivAt (fun t => wilsonZ t L μ)
      (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ) β := by
  have h := hasDerivAt_integral_mul_wilsonBoltzmann L μ (g := fun _ => (1 : ℝ))
    continuous_const (M := 1) (fun _ => by norm_num) β
  simpa [wilsonZ, one_mul] using h

/-- **Exact First Derivative of the Physical Wilson Free Energy:**
    `d/dβ log Z_{β,L} = ⟨plaqSum⟩_{β,L}` (the physical internal energy). -/
theorem hasDerivAt_wilsonFreeEnergy
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] (β : ℝ) :
    HasDerivAt (fun t => wilsonFreeEnergy L μ t)
      (wilsonExpect β L μ (plaqSum L)) β := by
  have hZ : HasDerivAt (fun t => wilsonZ t L μ)
      (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ) β :=
    hasDerivAt_wilsonZ L μ β
  have hZne : wilsonZ β L μ ≠ 0 := (wilsonZ_pos β L μ).ne'
  have hlog := hZ.log hZne
  have hEq : (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ) / wilsonZ β L μ =
      wilsonExpect β L μ (plaqSum L) := by
    unfold wilsonExpect
    rw [div_eq_inv_mul]
  simpa [wilsonFreeEnergy, hEq] using hlog

/-- **Exact First Derivative of the Physical Wilson Free-Energy Density:**
    `d/dβ ((1 / L.P) log Z_{β,L}) = (1 / L.P) ⟨plaqSum⟩_{β,L}` (the physical average
    plaquette). -/
theorem hasDerivAt_wilsonFreeEnergyDensity
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] (β : ℝ) :
    HasDerivAt (fun t => wilsonFreeEnergyDensity L μ t)
      ((1 / (L.P : ℝ)) * wilsonExpect β L μ (plaqSum L)) β := by
  have hF := hasDerivAt_wilsonFreeEnergy L μ β
  have hdiv := hF.div_const (L.P : ℝ)
  have hEq : wilsonExpect β L μ (plaqSum L) / (L.P : ℝ) =
      (1 / (L.P : ℝ)) * wilsonExpect β L μ (plaqSum L) := by
    rw [one_div, div_eq_inv_mul]
  simpa [wilsonFreeEnergyDensity, hEq] using hdiv

-- ============================================================================
-- Section 3: Volume-Uniform 1-Lipschitz Continuity of the Free-Energy Density
-- ============================================================================

/-- Uniform bound on the physical internal energy:
    `|⟨plaqSum⟩_{β,L}| ≤ L.P`. -/
theorem abs_wilsonInternalEnergy_le (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    |wilsonExpect β L μ (plaqSum L)| ≤ (L.P : ℝ) := by
  rw [← integral_wilsonMeasure_eq_wilsonExpect]
  calc
    |∫ U, plaqSum L U ∂(wilsonMeasure β L μ)|
      ≤ ∫ U, |plaqSum L U| ∂(wilsonMeasure β L μ) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (f := plaqSum L) (μ := wilsonMeasure β L μ)
    _ ≤ ∫ _U, (L.P : ℝ) ∂(wilsonMeasure β L μ) := by
        have hint : Integrable (fun U => |plaqSum L U|) (wilsonMeasure β L μ) :=
          Integrable.of_bound
            (continuous_plaqSum L).abs.measurable.aestronglyMeasurable
            (L.P : ℝ)
            (Filter.Eventually.of_forall fun U => by
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_plaqSum_le L U)
        exact integral_mono hint (integrable_const _) (fun U => abs_plaqSum_le L U)
    _ = (L.P : ℝ) := by simp [integral_const, probReal_univ]

/-- Volume-uniform bound on the physical average plaquette:
    `|(1 / L.P) ⟨plaqSum⟩_{β,L}| ≤ 1` for every lattice `L` with `0 < L.P`. -/
theorem abs_wilsonAvgPlaquette_le (β : ℝ) (L : FiniteLattice) (hP : 0 < L.P)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    |(1 / (L.P : ℝ)) * wilsonExpect β L μ (plaqSum L)| ≤ 1 := by
  have hPpos : (0 : ℝ) < (L.P : ℝ) := Nat.cast_pos.mpr hP
  rw [abs_mul, one_div, abs_inv, abs_of_pos hPpos, inv_mul_le_iff₀ hPpos, mul_one]
  exact abs_wilsonInternalEnergy_le β L μ

/-- **Volume-Uniform 1-Lipschitz Continuity of the Physical Free-Energy Density:**
    For ALL `β₁ β₂ : ℝ` and ALL lattices `L` with `0 < L.P`,
    `|wilsonFreeEnergyDensity L μ β₂ - wilsonFreeEnergyDensity L μ β₁| ≤ |β₂ - β₁|`. -/
theorem wilsonFreeEnergyDensity_lipschitz
    (L : FiniteLattice) (hP : 0 < L.P)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    (β₁ β₂ : ℝ) :
    |wilsonFreeEnergyDensity L μ β₂ - wilsonFreeEnergyDensity L μ β₁| ≤ |β₂ - β₁| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => wilsonFreeEnergyDensity L μ t)
    (f' := fun t => (1 / (L.P : ℝ)) * wilsonExpect t L μ (plaqSum L))
    (s := Set.univ) (C := (1 : ℝ))
    (fun t _ => (hasDerivAt_wilsonFreeEnergyDensity L μ t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs]
      exact abs_wilsonAvgPlaquette_le t L hP μ)
    convex_univ (Set.mem_univ β₁) (Set.mem_univ β₂)
  simpa [Real.norm_eq_abs, one_mul] using h

-- ============================================================================
-- Section 4: Second Derivative = Plaquette Susceptibility (Variance) & Convexity
-- ============================================================================

/-- Physical finite-volume Wilson variance (susceptibility) of an observable `f`:
    `Var_{β,L}(f) = ∫ (f(U) - ⟨f⟩_{β,L})² dμ_{β,L}(U)`. -/
def wilsonVariance (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) (f : GaugeConfig L.E → ℝ) : ℝ :=
  ∫ U, (f U - wilsonExpect β L μ f) ^ 2 ∂(wilsonMeasure β L μ)

/-- Nonnegativity of the physical Wilson variance `Var_{β,L}(f) ≥ 0`. -/
theorem wilsonVariance_nonneg (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) (f : GaugeConfig L.E → ℝ) :
    0 ≤ wilsonVariance β L μ f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Exact algebraic identity `Var_{β,L}(f) = E[f²] - E[f]²` for any bounded continuous
    observable `f` under the physical Wilson measure `wilsonMeasure β L μ`. -/
theorem wilsonVariance_eq_sub_sq (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ U, |f U| ≤ M) :
    wilsonVariance β L μ f =
      wilsonExpect β L μ (fun U => (f U) ^ 2) - (wilsonExpect β L μ f) ^ 2 := by
  set m : ℝ := wilsonExpect β L μ f
  set ν : Measure (GaugeConfig L.E) := wilsonMeasure β L μ
  have hm : ∫ U, f U ∂ν = m := integral_wilsonMeasure_eq_wilsonExpect β L μ f
  have hM_nn : 0 ≤ M := by
    have U0 : GaugeConfig L.E := fun _ => (1 : SU2)
    exact le_trans (abs_nonneg (f U0)) (hM U0)
  have hint_f : Integrable f ν :=
    Integrable.of_bound hf.measurable.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hM U)
  have hint_f2 : Integrable (fun U => (f U) ^ 2) ν :=
    Integrable.of_bound (hf.pow 2).measurable.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_sq, ← sq_abs (f U)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM U) 2)
  have hint_2mf : Integrable (fun U => 2 * m * f U) ν := hint_f.const_mul (2 * m)
  have hint_sub : Integrable (fun U => (f U) ^ 2 - 2 * m * f U) ν := hint_f2.sub hint_2mf
  have hexpand : (fun U => (f U - m) ^ 2) =
      fun U => ((f U) ^ 2 - 2 * m * f U) + m ^ 2 := by
    funext U; ring
  unfold wilsonVariance
  change ∫ U, (f U - m) ^ 2 ∂ν =
    wilsonExpect β L μ (fun U => (f U) ^ 2) - m ^ 2
  rw [hexpand, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hint_f2 hint_2mf, integral_const_mul, integral_const, probReal_univ,
    one_smul, hm, integral_wilsonMeasure_eq_wilsonExpect]
  ring

/-- **Exact Second Derivative of Free Energy = Physical Plaquette Susceptibility:**
    `d/dβ ⟨plaqSum⟩_{β,L} = Var_{β,L}(plaqSum)`. -/
theorem hasDerivAt_wilsonInternalEnergy
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] (β : ℝ) :
    HasDerivAt (fun t => wilsonExpect t L μ (plaqSum L))
      (wilsonVariance β L μ (plaqSum L)) β := by
  have hN : HasDerivAt
      (fun t => ∫ U, plaqSum L U * wilsonBoltzmann t L U ∂μ)
      (∫ U, plaqSum L U * plaqSum L U * wilsonBoltzmann β L U ∂μ) β :=
    hasDerivAt_integral_mul_wilsonBoltzmann L μ (continuous_plaqSum L) (abs_plaqSum_le L) β
  have hZ : HasDerivAt (fun t => wilsonZ t L μ)
      (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ) β :=
    hasDerivAt_wilsonZ L μ β
  have hZne : wilsonZ β L μ ≠ 0 := (wilsonZ_pos β L μ).ne'
  have hquot := hN.div hZ hZne
  have hfun : ((fun t => ∫ U, plaqSum L U * wilsonBoltzmann t L U ∂μ) /
      (fun t => wilsonZ t L μ)) = fun t => wilsonExpect t L μ (plaqSum L) := by
    funext t
    simp only [Pi.div_apply]
    unfold wilsonExpect
    rw [div_eq_inv_mul]
  rw [hfun] at hquot
  have hsq_eq : (∫ U, plaqSum L U * plaqSum L U * wilsonBoltzmann β L U ∂μ) =
      ∫ U, (plaqSum L U) ^ 2 * wilsonBoltzmann β L U ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  have hderiv_eq :
      ((∫ U, plaqSum L U * plaqSum L U * wilsonBoltzmann β L U ∂μ) * wilsonZ β L μ -
        (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ) *
          (∫ U, plaqSum L U * wilsonBoltzmann β L U ∂μ)) / (wilsonZ β L μ) ^ 2 =
      wilsonVariance β L μ (plaqSum L) := by
    rw [wilsonVariance_eq_sub_sq β L μ (continuous_plaqSum L) (abs_plaqSum_le L), hsq_eq]
    unfold wilsonExpect
    field_simp [hZne]
  rwa [hderiv_eq] at hquot

/-- **Monotonicity of Physical Internal Energy (Average Plaquette) in `β`:**
    For every finite lattice `L` and probability measure `μ`,
    `β ↦ ⟨plaqSum⟩_{β,L}` is monotonically non-decreasing on `ℝ`. -/
theorem wilsonInternalEnergy_monotone
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    Monotone (fun β => wilsonExpect β L μ (plaqSum L)) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · exact fun β => (hasDerivAt_wilsonInternalEnergy L μ β).differentiableAt
  · intro β
    rw [(hasDerivAt_wilsonInternalEnergy L μ β).deriv]
    exact wilsonVariance_nonneg β L μ (plaqSum L)

/-- **Exact Global Convexity of the Physical 4D `SU(2)` Wilson Free Energy:**
    For every finite lattice `L` and probability measure `μ` on `GaugeConfig L.E`
    (in particular `prodHaarMeasure L.E canonicalHaarSU2`), `β ↦ log Z_{β,L}` is convex
    on `Set.univ`. -/
theorem wilsonFreeEnergy_convex
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    ConvexOn ℝ Set.univ (fun β => wilsonFreeEnergy L μ β) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ ?_ ?_ ?_
  · exact fun β _ => (hasDerivAt_wilsonFreeEnergy L μ β).continuousAt.continuousWithinAt
  · exact fun β _ => (hasDerivAt_wilsonFreeEnergy L μ β).differentiableAt.differentiableWithinAt
  · intro β₁ _ β₂ _ hle
    rw [(hasDerivAt_wilsonFreeEnergy L μ β₁).deriv,
      (hasDerivAt_wilsonFreeEnergy L μ β₂).deriv]
    exact wilsonInternalEnergy_monotone L μ hle

/-- **Exact Global Convexity of the Physical Wilson Free-Energy Density:**
    `β ↦ (1 / L.P) log Z_{β,L}` is convex on `Set.univ` for every finite lattice `L`. -/
theorem wilsonFreeEnergyDensity_convex
    (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] :
    ConvexOn ℝ Set.univ (fun β => wilsonFreeEnergyDensity L μ β) := by
  have hEq : (fun β => wilsonFreeEnergyDensity L μ β) =
      fun β => (L.P : ℝ)⁻¹ * wilsonFreeEnergy L μ β := by
    funext β
    unfold wilsonFreeEnergyDensity
    rw [div_eq_inv_mul]
  rw [hEq]
  exact (wilsonFreeEnergy_convex L μ).smul (inv_nonneg.mpr (Nat.cast_nonneg L.P))

-- ============================================================================
-- Section 5: Canonical Bi-Invariant `SU(2)` Haar Instantiations
-- ============================================================================

/-- Canonical instantiation of the volume-uniform free-energy density bound on
    `prodHaarMeasure L.E canonicalHaarSU2`. -/
theorem abs_wilsonFreeEnergyDensity_canonical_le
    (β : ℝ) (L : FiniteLattice) (hP : 0 < L.P) :
    |wilsonFreeEnergyDensity L (prodHaarMeasure L.E canonicalHaarSU2) β| ≤ |β| :=
  abs_wilsonFreeEnergyDensity_le β L hP (prodHaarMeasure L.E canonicalHaarSU2)

/-- Canonical instantiation of the volume-uniform 1-Lipschitz continuity on
    `prodHaarMeasure L.E canonicalHaarSU2`. -/
theorem wilsonFreeEnergyDensity_canonical_lipschitz
    (L : FiniteLattice) (hP : 0 < L.P) (β₁ β₂ : ℝ) :
    |wilsonFreeEnergyDensity L (prodHaarMeasure L.E canonicalHaarSU2) β₂ -
      wilsonFreeEnergyDensity L (prodHaarMeasure L.E canonicalHaarSU2) β₁| ≤ |β₂ - β₁| :=
  wilsonFreeEnergyDensity_lipschitz L hP (prodHaarMeasure L.E canonicalHaarSU2) β₁ β₂

/-- Canonical instantiation of exact convexity of the physical 4D `SU(2)` Wilson
    free energy on `prodHaarMeasure L.E canonicalHaarSU2`. -/
theorem wilsonFreeEnergy_canonical_convex (L : FiniteLattice) :
    ConvexOn ℝ Set.univ
      (fun β => wilsonFreeEnergy L (prodHaarMeasure L.E canonicalHaarSU2) β) :=
  wilsonFreeEnergy_convex L (prodHaarMeasure L.E canonicalHaarSU2)

end

end MathIR.YM.SU2WilsonFreeEnergyConvexity

#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.abs_wilsonFreeEnergyDensity_le
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.hasDerivAt_wilsonZ
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.hasDerivAt_wilsonFreeEnergy
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.hasDerivAt_wilsonFreeEnergyDensity
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.abs_wilsonInternalEnergy_le
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.abs_wilsonAvgPlaquette_le
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonFreeEnergyDensity_lipschitz
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonVariance_nonneg
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonVariance_eq_sub_sq
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.hasDerivAt_wilsonInternalEnergy
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonInternalEnergy_monotone
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonFreeEnergy_convex
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonFreeEnergyDensity_convex
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.abs_wilsonFreeEnergyDensity_canonical_le
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonFreeEnergyDensity_canonical_lipschitz
#print axioms MathIR.YM.SU2WilsonFreeEnergyConvexity.wilsonFreeEnergy_canonical_convex
