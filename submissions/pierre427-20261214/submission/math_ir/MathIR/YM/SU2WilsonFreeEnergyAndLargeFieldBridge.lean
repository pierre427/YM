/-
  MathIR/YM/SU2WilsonFreeEnergyAndLargeFieldBridge.lean
  -----------------------------------------------------
  Unconditional Thermodynamic Identities, Free-Energy Convexity, Non-Perturbative
  Large-Field Defect Suppression, and Two-Slice Reflection-Positivity Cauchy–Schwarz
  Directly on the Physical Finite-Volume 4D `SU(2)` Wilson Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Priorities A, B, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D): deriving quantitative thermodynamic identities, convexity, and
  non-perturbative Peierls/Balaban large-field suppression estimates directly from the
  physical finite-volume `SU(2)` Wilson measure `wilsonMeasure β L` without synthetic-model
  substitutions.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact Differentiation, Specific-Heat = Variance Identity, and Convexity of the
     Physical `SU(2)` Wilson Free Energy `log Z_{β,Λ}`:**
     - Total plaquette observable `totalPlaq L U := ∑ p : Fin L.P, halfTr (plaqHolonomy L U p)`
       satisfying `wilsonAction β L U = β * totalPlaq L U`, `|totalPlaq L U| ≤ L.P`,
       continuity, and exact local gauge invariance.
     - General dominated-convergence differentiation under the Bochner integral sign
       (`hasDerivAt_integral_mul_wilsonBoltzmann`) for any bounded measurable observable `f`.
     - `wilsonZ_hasDerivAt`: exact derivative of the physical Wilson partition function `Z_{β,L}`.
     - `wilson_logZ_hasDerivAt`: exact average-plaquette thermodynamic identity
       `d/dβ log Z_{β,L} = ⟨totalPlaq L⟩_{β,L}`.
     - `wilson_expect_totalPlaq_hasDerivAt`: exact specific-heat = variance identity
       `d/dβ ⟨totalPlaq L⟩_{β,L} = Var_{β,L}(totalPlaq L) ≥ 0`.
     - `wilson_avg_plaquette_monotone`: unconditional monotonicity of the physical average
       plaquette `β ↦ ⟨totalPlaq L⟩_{β,L}` on every finite 4D `SU(2)` lattice.
     - `wilson_logZ_convexOn`: unconditional convexity `ConvexOn ℝ Set.univ (fun β => log Z_{β,L})`.
     - `wilson_expect_totalPlaq_nonneg_of_nonneg`, `wilson_logZ_ge_zero_of_nonneg`, and
       `one_le_wilsonZ_of_nonneg`: for `β ≥ 0`, whenever `∫ U, totalPlaq L U ∂μ_prod = 0`,
       `0 ≤ ⟨totalPlaq L⟩_{β,L}`, `0 ≤ log Z_{β,L}`, and `1 ≤ Z_{β,L}`.
  2. **First-Principles Non-Perturbative Large-Field Defect Suppression Directly on
     `wilsonMeasure β L`:**
     - Physical Wilson defect action `wilsonDefect L U := ∑ p, (1 - halfTr (plaqHolonomy L U p))`,
       proved nonnegative, bounded by `2 * L.P`, continuous, gauge-invariant, and vanishing iff
       every plaquette holonomy is flat (`∀ p, plaqHolonomy L U p = 1`).
     - Small-field partition function `smallFieldZ β L μ_prod := ∫ exp(-β * wilsonDefect) ∂μ_prod`
       with exact identity `smallFieldZ β L μ_prod = exp(-β * L.P) * wilsonZ β L μ_prod`.
     - `wilson_large_field_markov_bound`: for `0 ≤ β` and any threshold `E₀`,
       `(wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤ exp(-β * E₀) / smallFieldZ β L μ_prod`.
     - `smallFieldZ_ge_exp_mul_ball_vol` and `wilson_large_field_suppression_via_small_ball`:
       if the small-field ball `B_ε := {U | wilsonDefect L U ≤ ε}` has positive Haar volume `v_ε > 0`,
       then `(wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤ exp(-β * (E₀ - ε)) / v_ε`.
     - `small_field_ball_haar_pos`: unconditional strict positivity `0 < (prodHaarMeasure L.E canonicalHaarSU2 B_ε).toReal`
       for every `ε > 0` on the canonical bi-invariant `SU(2)` product Haar measure, yielding
       an assumption-free Peierls/Balaban suppression bound (`wilson_large_field_suppression_canonical`).
  3. **Exact Physical Two-Slice Reflection-Positivity Cauchy–Schwarz:**
     - `su2_wilson_two_slice_cauchy_schwarz`: for `0 ≤ β` and any two bounded measurable
       slice observables `F, G : BoundedMeasurableObs (SliceConfig L)`,
       `(twoSliceCorrelator β L F G) ^ 2 ≤ twoSliceCorrelator β L F F * twoSliceCorrelator β L G G`.

  `what_it_does_not_establish`:
  - Does NOT derive a volume-independent (uniform in `L.P`) lower bound on the per-plaquette
    small-field Haar volume `v_ε^(1/L.P)` (which would require Gaussian/Laplace integration
    over the Lie algebra `su(2)` near the identity in a fixed axial gauge).
  - Does NOT establish existence of the infinite-volume (thermodynamic) limit of the free
    energy density `(1 / L.P) log Z_{β,L}` as `L.P → ∞`, nor analyticity / absence of phase
    transitions, nor the continuum limit or mass gap of 4D `SU(2)` Yang–Mills theory
    (`scope: "exploratory_research"`).
  - The zero-mean hypothesis `∫ U, totalPlaq L U ∂μ_prod = 0` in `wilson_logZ_ge_zero_of_nonneg`
    is stated abstractly on `μ_prod`; proving it automatically for a specific 4D hypercubic
    lattice requires that each plaquette contains at least one non-self-loop edge appearing
    with multiplicity one in that plaquette.
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2PhysicalTransferOperator

set_option maxHeartbeats 400000

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set Filter
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2PhysicalTransfer
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.OSHilbertCompletion

namespace MathIR.YM.SU2WilsonFreeEnergy

noncomputable section

-- ============================================================================
-- Section 1: Total Plaquette Observable & Exact Differentiation of `log Z_{β,Λ}`
-- ============================================================================

/-- Total plaquette observable `totalPlaq L U = ∑_{p ∈ L.P} halfTr (plaqHolonomy L U p)`. -/
def totalPlaq (L : FiniteLattice) (U : GaugeConfig L.E) : ℝ :=
  ∑ p : Fin L.P, halfTr (plaqHolonomy L U p)

/-- The plaquette observable conjugate to a bare, independently weighted source. -/
def plaquetteSource (L : FiniteLattice) (w : Fin L.P → ℝ) (U : GaugeConfig L.E) : ℝ :=
  ∑ p, w p * halfTr (plaqHolonomy L U p)

lemma continuous_plaquetteSource (L : FiniteLattice) (w : Fin L.P → ℝ) :
    Continuous (plaquetteSource L w) :=
  continuous_finsetSum Finset.univ fun p _ =>
    continuous_const.mul (continuous_halfTr.comp (continuous_plaqHolonomy L p))

lemma abs_plaquetteSource_le (L : FiniteLattice) (w : Fin L.P → ℝ) (U : GaugeConfig L.E) :
    |plaquetteSource L w U| ≤ ∑ p, |w p| := by
  unfold plaquetteSource
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (halfTr_mem_Icc _))

/-- The partition function for independent bare plaquette coefficients, with
    the same holonomies and base measure as the physical Wilson model. -/
def plaquetteSourceZ (L : FiniteLattice) (μ : Measure (GaugeConfig L.E))
    (w : Fin L.P → ℝ) : ℝ :=
  ∫ U, Real.exp (plaquetteSource L w U) ∂μ

@[simp] theorem plaquetteSourceZ_const (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) :
    plaquetteSourceZ L μ (fun _ => β) = wilsonZ β L μ := by
  simp [plaquetteSourceZ, plaquetteSource, wilsonZ, wilsonBoltzmann, wilsonAction,
    Finset.mul_sum]

/-- The normalized perturbed partition function is the exponential moment
    of its score under the original Wilson probability measure. -/
theorem plaquetteSourceZ_ratio (β t : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    (w : Fin L.P → ℝ) :
    plaquetteSourceZ L μ (fun p => β + t * w p) / wilsonZ β L μ =
      ∫ U, Real.exp (t * plaquetteSource L w U) ∂(wilsonMeasure β L μ) := by
  rw [integral_wilsonMeasure_eq_wilsonExpect]
  unfold wilsonExpect plaquetteSourceZ
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  have hscore : plaquetteSource L (fun p => β + t * w p) U =
      t * plaquetteSource L w U + wilsonAction β L U := by
    simp [plaquetteSource, wilsonAction, Finset.mul_sum, Finset.sum_add_distrib,
      add_mul, mul_assoc, add_comm]
  rw [hscore, Real.exp_add, wilsonBoltzmann]

lemma wilsonAction_eq_mul_totalPlaq (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonAction β L U = β * totalPlaq L U := rfl

lemma continuous_totalPlaq (L : FiniteLattice) : Continuous (totalPlaq L) :=
  continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L p)

lemma abs_totalPlaq_le (L : FiniteLattice) (U : GaugeConfig L.E) :
    |totalPlaq L U| ≤ (L.P : ℝ) := by
  unfold totalPlaq
  calc
    |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)|
        ≤ ∑ p : Fin L.P, |halfTr (plaqHolonomy L U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin L.P, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => abs_le.mpr (halfTr_mem_Icc (plaqHolonomy L U p))
    _ = (L.P : ℝ) := by simp

lemma totalPlaq_gauge_invariant (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) :
    totalPlaq L (applyGauge L g U) = totalPlaq L U := by
  unfold totalPlaq
  refine Finset.sum_congr rfl fun p _ => ?_
  exact halfTr_plaqHolonomy_gauge_invariant L g U p

lemma integrable_mul_wilsonBoltzmann (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod]
    {f : GaugeConfig L.E → ℝ} (hf_meas : AEStronglyMeasurable f μ_prod)
    {M : ℝ} (hM : ∀ U, |f U| ≤ M) :
    Integrable (fun U => f U * wilsonBoltzmann β L U) μ_prod := by
  have hmeas : AEStronglyMeasurable (fun U => f U * wilsonBoltzmann β L U) μ_prod :=
    hf_meas.mul (continuous_wilsonBoltzmann β L).measurable.aestronglyMeasurable
  refine Integrable.of_bound hmeas (M * Real.exp (|β| * (L.P : ℝ)))
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L U)]
  exact mul_le_mul (hM U) (wilsonBoltzmann_bounds β L U).2 (wilsonBoltzmann_pos β L U).le
    (le_trans (abs_nonneg (f U)) (hM U))

lemma integrable_wilsonBoltzmann (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    Integrable (wilsonBoltzmann β L) μ_prod := by
  have h := integrable_mul_wilsonBoltzmann β L μ_prod
    (f := fun _ => (1 : ℝ)) aestronglyMeasurable_const (M := 1) (fun _ => by norm_num)
  simpa using h

/-- A path of bare coefficients differentiates the normalized Wilson
    log-partition at its isotropic base, under local uniform bounds on the
    finite families of coefficients and their derivatives. -/
theorem wilson_logPlaquetteSourceZ_hasDerivAt_zero_of_path (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ]
    (w w' : ℝ → Fin L.P → ℝ) (B D : Fin L.P → ℝ)
    (hw₀ : w 0 = fun _ => β)
    (hcoeff : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ p, |w t p| ≤ B p ∧ |w' t p| ≤ D p)
    (hcoeff' : ∀ t ∈ Metric.ball (0 : ℝ) 1, ∀ p,
      HasDerivAt (fun s => w s p) (w' t p) t) :
    HasDerivAt (fun t => Real.log (plaquetteSourceZ L μ (w t) / wilsonZ β L μ))
      (wilsonExpect β L μ (plaquetteSource L (w' 0))) 0 := by
  let F (t : ℝ) (U : GaugeConfig L.E) := Real.exp (plaquetteSource L (w t) U)
  let F' (t : ℝ) (U : GaugeConfig L.E) := F t U * plaquetteSource L (w' t) U
  let C := Real.exp (∑ p, B p) * (∑ p, D p)
  have hF (t : ℝ) : Continuous (F t) := Real.continuous_exp.comp (continuous_plaquetteSource L _)
  have hF₀ : F 0 = wilsonBoltzmann β L := by
    funext U
    simp [F, hw₀, plaquetteSource, wilsonBoltzmann, wilsonAction, Finset.mul_sum]
  have hF_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t => (hF t).measurable.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
    ((hF 0).mul (continuous_plaquetteSource L _)).measurable.aestronglyMeasurable
  have hbound : ∀ᵐ U ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t U‖ ≤ C := by
    refine Filter.Eventually.of_forall fun U t ht => ?_
    have h₁ : plaquetteSource L (w t) U ≤ ∑ p, B p :=
      (le_abs_self _).trans ((abs_plaquetteSource_le L _ U).trans
        (Finset.sum_le_sum fun p _ => (hcoeff t ht p).1))
    have h₂ : |plaquetteSource L (w' t) U| ≤ ∑ p, D p :=
      (abs_plaquetteSource_le L _ U).trans (Finset.sum_le_sum fun p _ => (hcoeff t ht p).2)
    change ‖Real.exp (plaquetteSource L (w t) U) * plaquetteSource L (w' t) U‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr h₁) h₂ (abs_nonneg _) (Real.exp_pos _).le
  have hdiff : ∀ᵐ U ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s => F s U) (F' t U) t := by
    refine Filter.Eventually.of_forall fun U t ht => ?_
    have hsum : HasDerivAt (fun s => plaquetteSource L (w s) U)
        (plaquetteSource L (w' t) U) t :=
      HasDerivAt.fun_sum fun p _ => (hcoeff' t ht p).mul_const (halfTr (plaqHolonomy L U p))
    exact hsum.exp
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas
    (show Integrable (F 0) μ by rw [hF₀]; exact integrable_wilsonBoltzmann β L μ)
    hF'_meas hbound (integrable_const C) hdiff).2
  have hnorm : (∫ U, F 0 U ∂μ) / wilsonZ β L μ = 1 := by
    rw [hF₀]
    exact div_self (wilsonZ_pos β L μ).ne'
  have hlog := (h.div_const (wilsonZ β L μ)).log (hnorm ▸ one_ne_zero)
  rw [hnorm, div_one] at hlog
  change HasDerivAt (fun t => Real.log (plaquetteSourceZ L μ (w t) / wilsonZ β L μ))
    ((∫ U, F 0 U * plaquetteSource L (w' 0) U ∂μ) / wilsonZ β L μ) 0 at hlog
  simpa only [hF₀, wilsonExpect, div_eq_mul_inv, mul_comm] using hlog

/-- Derivative of the normalized log Wilson partition function in an arbitrary
    bare plaquette-source direction. The base law is the physical Wilson measure. -/
theorem wilson_logPlaquetteSourceZ_hasDerivAt_zero (β : ℝ) (L : FiniteLattice)
    (μ : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ] (w : Fin L.P → ℝ) :
    HasDerivAt
      (fun t => Real.log (plaquetteSourceZ L μ (fun p => β + t * w p) / wilsonZ β L μ))
      (wilsonExpect β L μ (plaquetteSource L w)) 0 := by
  apply wilson_logPlaquetteSourceZ_hasDerivAt_zero_of_path β L μ
    (fun t p => β + t * w p) (fun _ => w) (fun p => |β| + |w p|) (fun p => |w p|)
  · funext p
    simp
  · intro t ht p
    have ht' : |t| ≤ 1 := (show |t| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using ht).le
    refine ⟨(abs_add_le _ _).trans (add_le_add le_rfl ?_), le_rfl⟩
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right ht' (abs_nonneg (w p))
  · intro t _ p
    simpa using ((hasDerivAt_id t).mul_const (w p)).const_add β

/-- **Exact Differentiation Under the Physical `SU(2)` Wilson Integral:**
    For any finite lattice `L`, any probability measure `μ_prod` on `GaugeConfig L.E`,
    and any bounded measurable observable `f`,
    `d/dβ ∫ f(U) exp(β * totalPlaq L U) dμ_prod = ∫ f(U) * totalPlaq L U * exp(β * totalPlaq L U) dμ_prod`. -/
theorem hasDerivAt_integral_mul_wilsonBoltzmann
    (β : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (f : GaugeConfig L.E → ℝ) (hf_meas : AEStronglyMeasurable f μ_prod)
    {M : ℝ} (hM : ∀ U, |f U| ≤ M) :
    HasDerivAt (fun t => ∫ U, f U * wilsonBoltzmann t L U ∂μ_prod)
      (∫ U, f U * totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod) β := by
  set F : ℝ → GaugeConfig L.E → ℝ := fun t U => f U * wilsonBoltzmann t L U
  set F' : ℝ → GaugeConfig L.E → ℝ := fun t U => f U * totalPlaq L U * wilsonBoltzmann t L U
  set C : ℝ := max M 0 * (L.P : ℝ) * Real.exp ((|β| + 1) * (L.P : ℝ))
  have hF_meas : ∀ᶠ t in nhds β, AEStronglyMeasurable (F t) μ_prod :=
    Eventually.of_forall fun t =>
      hf_meas.mul (continuous_wilsonBoltzmann t L).measurable.aestronglyMeasurable
  have hF_int : Integrable (F β) μ_prod :=
    integrable_mul_wilsonBoltzmann β L μ_prod hf_meas hM
  have hF'_meas : AEStronglyMeasurable (F' β) μ_prod :=
    (hf_meas.mul (continuous_totalPlaq L).measurable.aestronglyMeasurable).mul
      (continuous_wilsonBoltzmann β L).measurable.aestronglyMeasurable
  have h_bound : ∀ᵐ U ∂μ_prod, ∀ t ∈ Metric.ball β 1, ‖F' t U‖ ≤ C := by
    refine Eventually.of_forall fun U t ht => ?_
    have ht_abs : |t| ≤ |β| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have h1 : |t| - |β| ≤ |t - β| := abs_sub_abs_le_abs_sub t β
      linarith
    have hM_le : |f U| ≤ max M 0 := le_trans (hM U) (le_max_left M 0)
    have hP_le : |totalPlaq L U| ≤ (L.P : ℝ) := abs_totalPlaq_le L U
    have hexp_le : wilsonBoltzmann t L U ≤ Real.exp ((|β| + 1) * (L.P : ℝ)) := by
      refine le_trans (wilsonBoltzmann_bounds t L U).2 ?_
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_abs (Nat.cast_nonneg L.P))
    have hprod1 : |f U| * |totalPlaq L U| ≤ max M 0 * (L.P : ℝ) :=
      mul_le_mul hM_le hP_le (abs_nonneg _) (le_max_right M 0)
    have hprod2 : |f U| * |totalPlaq L U| * wilsonBoltzmann t L U ≤ C :=
      mul_le_mul hprod1 hexp_le (wilsonBoltzmann_pos t L U).le (by positivity)
    simpa [F', Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann_pos t L U)] using hprod2
  have h_deriv : ∀ᵐ U ∂μ_prod, ∀ t ∈ Metric.ball β 1, HasDerivAt (fun s => F s U) (F' t U) t := by
    refine Eventually.of_forall fun U t _ => ?_
    have hlin : HasDerivAt (fun s : ℝ => s * totalPlaq L U) (totalPlaq L U) t := by
      simpa using (hasDerivAt_id t).mul_const (totalPlaq L U)
    have hexp : HasDerivAt (fun s : ℝ => wilsonBoltzmann s L U)
        (wilsonBoltzmann t L U * totalPlaq L U) t := by
      simpa [wilsonBoltzmann, wilsonAction_eq_mul_totalPlaq] using hlin.exp
    have hmul : HasDerivAt (fun s : ℝ => F s U)
        (f U * (wilsonBoltzmann t L U * totalPlaq L U)) t :=
      hexp.const_mul (f U)
    have heq : f U * (wilsonBoltzmann t L U * totalPlaq L U) = F' t U := by
      dsimp only [F']
      ring
    rwa [heq] at hmul
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds β zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_deriv).2

/-- **Exact Derivative of the Physical `SU(2)` Wilson Partition Function `Z_{β,L}`:** -/
theorem wilsonZ_hasDerivAt (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    HasDerivAt (fun t => wilsonZ t L μ_prod)
      (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod) β := by
  have h := hasDerivAt_integral_mul_wilsonBoltzmann β L μ_prod
    (fun _ => (1 : ℝ)) aestronglyMeasurable_const (M := 1) (fun _ => by norm_num)
  simpa [wilsonZ] using h

/-- **Exact Average-Plaquette Thermodynamic Identity:**
    `d/dβ log Z_{β,L} = ⟨totalPlaq L⟩_{β,L}`. -/
theorem wilson_logZ_hasDerivAt (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    HasDerivAt (fun t => Real.log (wilsonZ t L μ_prod))
      (wilsonExpect β L μ_prod (totalPlaq L)) β := by
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  have hlog := (wilsonZ_hasDerivAt β L μ_prod).log hZpos.ne'
  convert hlog using 1
  unfold wilsonExpect
  ring

/-- Physical variance of an observable `F` under `wilsonMeasure β L μ_prod`:
    `Var_{β,L}(F) = ⟨(F - ⟨F⟩_{β,L})²⟩_{β,L}`. -/
noncomputable def wilsonVar (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) (F : GaugeConfig L.E → ℝ) : ℝ :=
  wilsonExpect β L μ_prod (fun U => (F U - wilsonExpect β L μ_prod F) ^ 2)

/-- Unconditional nonnegativity of the physical Wilson variance. -/
theorem wilsonVar_nonneg (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod]
    (F : GaugeConfig L.E → ℝ) :
    0 ≤ wilsonVar β L μ_prod F := by
  unfold wilsonVar wilsonExpect
  refine mul_nonneg (inv_nonneg.mpr (wilsonZ_pos β L μ_prod).le) ?_
  exact integral_nonneg fun U =>
    mul_nonneg (sq_nonneg _) (wilsonBoltzmann_pos β L U).le

/-- Exact variance expansion `Var_{β,L}(F) = ⟨F²⟩_{β,L} - ⟨F⟩_{β,L}²` for any bounded measurable `F`. -/
theorem wilsonVar_eq_expect_sq_sub_sq (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod]
    (F : GaugeConfig L.E → ℝ) (hF_meas : AEStronglyMeasurable F μ_prod)
    {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    wilsonVar β L μ_prod F =
      wilsonExpect β L μ_prod (fun U => (F U) ^ 2) - (wilsonExpect β L μ_prod F) ^ 2 := by
  set m : ℝ := wilsonExpect β L μ_prod F
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  have hZne : wilsonZ β L μ_prod ≠ 0 := hZpos.ne'
  have hint_sq : Integrable (fun U => (F U) ^ 2 * wilsonBoltzmann β L U) μ_prod :=
    integrable_mul_wilsonBoltzmann β L μ_prod (hF_meas.pow 2) (M := M ^ 2) (fun U => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM U) 2)
  have hint_lin : Integrable (fun U => (2 * m) * (F U * wilsonBoltzmann β L U)) μ_prod :=
    (integrable_mul_wilsonBoltzmann β L μ_prod hF_meas hM).const_mul (2 * m)
  have hint_sub : Integrable (fun U => (F U) ^ 2 * wilsonBoltzmann β L U -
      (2 * m) * (F U * wilsonBoltzmann β L U)) μ_prod := hint_sq.sub hint_lin
  have hint_c : Integrable (fun U => m ^ 2 * wilsonBoltzmann β L U) μ_prod :=
    (integrable_wilsonBoltzmann β L μ_prod).const_mul (m ^ 2)
  have hexpand :
      (fun U => (F U - m) ^ 2 * wilsonBoltzmann β L U) =
        fun U => ((F U) ^ 2 * wilsonBoltzmann β L U -
          (2 * m) * (F U * wilsonBoltzmann β L U)) +
          m ^ 2 * wilsonBoltzmann β L U := by
    funext U
    ring
  change (wilsonZ β L μ_prod)⁻¹ * ∫ U, (F U - m) ^ 2 * wilsonBoltzmann β L U ∂μ_prod =
    (wilsonZ β L μ_prod)⁻¹ * ∫ U, (F U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod - m ^ 2
  rw [hexpand, integral_add hint_sub hint_c,
    integral_sub hint_sq hint_lin, integral_const_mul, integral_const_mul]
  change (wilsonZ β L μ_prod)⁻¹ *
      (∫ U, (F U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod -
        2 * m * ∫ U, F U * wilsonBoltzmann β L U ∂μ_prod +
        m ^ 2 * wilsonZ β L μ_prod) =
    (wilsonZ β L μ_prod)⁻¹ * ∫ U, (F U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod - m ^ 2
  have hm_def : (wilsonZ β L μ_prod)⁻¹ * ∫ U, F U * wilsonBoltzmann β L U ∂μ_prod = m := rfl
  have hm_mul : ∫ U, F U * wilsonBoltzmann β L U ∂μ_prod = wilsonZ β L μ_prod * m := by
    rw [← hm_def, mul_inv_cancel_left₀ hZne]
  rw [hm_mul]
  field_simp [hZne]
  ring

/-- **Exact Specific-Heat = Variance Identity on the Physical 4D `SU(2)` Wilson Measure:**
    `d/dβ ⟨totalPlaq L⟩_{β,L} = Var_{β,L}(totalPlaq L)`. -/
theorem wilson_expect_totalPlaq_hasDerivAt (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    HasDerivAt (fun t => wilsonExpect t L μ_prod (totalPlaq L))
      (wilsonVar β L μ_prod (totalPlaq L)) β := by
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  have hZne : wilsonZ β L μ_prod ≠ 0 := hZpos.ne'
  have hnum : HasDerivAt (fun t => ∫ U, totalPlaq L U * wilsonBoltzmann t L U ∂μ_prod)
      (∫ U, (totalPlaq L U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod) β := by
    have h := hasDerivAt_integral_mul_wilsonBoltzmann β L μ_prod
      (totalPlaq L) (continuous_totalPlaq L).measurable.aestronglyMeasurable
      (abs_totalPlaq_le L)
    convert h using 1
    refine integral_congr_ae (Eventually.of_forall fun U => by ring)
  have hden : HasDerivAt (fun t => wilsonZ t L μ_prod)
      (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod) β :=
    wilsonZ_hasDerivAt β L μ_prod
  have hdiv :
      HasDerivAt
        (fun t => (∫ U, totalPlaq L U * wilsonBoltzmann t L U ∂μ_prod) / wilsonZ t L μ_prod)
        (((∫ U, (totalPlaq L U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod) * wilsonZ β L μ_prod -
          (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod) *
            (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod)) /
          (wilsonZ β L μ_prod) ^ 2) β :=
    hnum.div hden hZne
  have hfun_eq : (fun t => wilsonExpect t L μ_prod (totalPlaq L)) =
      fun t => (∫ U, totalPlaq L U * wilsonBoltzmann t L U ∂μ_prod) / wilsonZ t L μ_prod := by
    funext t
    unfold wilsonExpect
    ring
  have hval_eq :
      ((∫ U, (totalPlaq L U) ^ 2 * wilsonBoltzmann β L U ∂μ_prod) * wilsonZ β L μ_prod -
        (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod) *
          (∫ U, totalPlaq L U * wilsonBoltzmann β L U ∂μ_prod)) /
        (wilsonZ β L μ_prod) ^ 2 =
      wilsonVar β L μ_prod (totalPlaq L) := by
    rw [wilsonVar_eq_expect_sq_sub_sq β L μ_prod (totalPlaq L)
      (continuous_totalPlaq L).measurable.aestronglyMeasurable (abs_totalPlaq_le L)]
    unfold wilsonExpect
    field_simp [hZne]
  rw [hfun_eq, ← hval_eq]
  exact hdiv

/-- **Unconditional Monotonicity of the Physical `SU(2)` Average Plaquette:**
    For every finite lattice `L` and probability measure `μ_prod`,
    `β ↦ ⟨totalPlaq L⟩_{β,L}` is nondecreasing on all of `ℝ`. -/
theorem wilson_avg_plaquette_monotone (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    Monotone (fun β => wilsonExpect β L μ_prod (totalPlaq L)) := by
  refine monotone_of_deriv_nonneg ?_ ?_
  · intro β
    exact (wilson_expect_totalPlaq_hasDerivAt β L μ_prod).differentiableAt
  · intro β
    rw [(wilson_expect_totalPlaq_hasDerivAt β L μ_prod).deriv]
    exact wilsonVar_nonneg β L μ_prod (totalPlaq L)

/-- **Unconditional Convexity of the Physical 4D `SU(2)` Wilson Free Energy `log Z_{β,Λ}`:** -/
theorem wilson_logZ_convexOn (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    ConvexOn ℝ Set.univ (fun β => Real.log (wilsonZ β L μ_prod)) := by
  have hdiff : Differentiable ℝ (fun β => Real.log (wilsonZ β L μ_prod)) :=
    fun β => (wilson_logZ_hasDerivAt β L μ_prod).differentiableAt
  have hmono : Monotone (deriv (fun β => Real.log (wilsonZ β L μ_prod))) := by
    intro a b hab
    rw [(wilson_logZ_hasDerivAt a L μ_prod).deriv, (wilson_logZ_hasDerivAt b L μ_prod).deriv]
    exact wilson_avg_plaquette_monotone L μ_prod hab
  exact hmono.convexOn_univ_of_deriv hdiff

lemma wilsonZ_zero (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod] :
    wilsonZ 0 L μ_prod = 1 := by
  unfold wilsonZ wilsonBoltzmann wilsonAction
  simp [integral_const, probReal_univ]

lemma wilsonExpect_zero (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod] (f : GaugeConfig L.E → ℝ) :
    wilsonExpect 0 L μ_prod f = ∫ U, f U ∂μ_prod := by
  unfold wilsonExpect
  rw [wilsonZ_zero]
  simp [wilsonBoltzmann, wilsonAction]

/-- **Nonnegativity of the Physical Average Plaquette for `β ≥ 0`:**
    Whenever `∫ totalPlaq L dμ_prod = 0`, `0 ≤ ⟨totalPlaq L⟩_{β,L}` for all `β ≥ 0`. -/
theorem wilson_expect_totalPlaq_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (hmean0 : ∫ U, totalPlaq L U ∂μ_prod = 0) :
    0 ≤ wilsonExpect β L μ_prod (totalPlaq L) := by
  have h0 : wilsonExpect 0 L μ_prod (totalPlaq L) = 0 := by
    rw [wilsonExpect_zero, hmean0]
  rw [← h0]
  exact wilson_avg_plaquette_monotone L μ_prod hβ

/-- **Exact Thermodynamic Lower Bound `log Z_{β,Λ} ≥ 0` for `β ≥ 0`:**
    Whenever `∫ totalPlaq L dμ_prod = 0`, `0 ≤ log Z_{β,L}` for all `β ≥ 0`. -/
theorem wilson_logZ_ge_zero_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (hmean0 : ∫ U, totalPlaq L U ∂μ_prod = 0) :
    0 ≤ Real.log (wilsonZ β L μ_prod) := by
  have hmono : MonotoneOn (fun t => Real.log (wilsonZ t L μ_prod)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr
        fun t => (wilson_logZ_hasDerivAt t L μ_prod).differentiableAt.continuousAt).continuousOn
    · intro t _
      exact (wilson_logZ_hasDerivAt t L μ_prod).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(wilson_logZ_hasDerivAt t L μ_prod).deriv]
      exact wilson_expect_totalPlaq_nonneg_of_nonneg ht.le L μ_prod hmean0
  have hle := hmono Set.self_mem_Ici hβ hβ
  simpa [wilsonZ_zero] using hle

/-- **Exact Partition Function Lower Bound `1 ≤ Z_{β,Λ}` for `β ≥ 0`:** -/
theorem one_le_wilsonZ_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ_prod]
    (hmean0 : ∫ U, totalPlaq L U ∂μ_prod = 0) :
    1 ≤ wilsonZ β L μ_prod := by
  have hlog := wilson_logZ_ge_zero_of_nonneg hβ L μ_prod hmean0
  exact (Real.log_nonneg_iff (wilsonZ_pos β L μ_prod)).mp hlog

-- ============================================================================
-- Section 2: Non-Perturbative Large-Field Defect Suppression on `wilsonMeasure`
-- ============================================================================

/-- Exact physical Wilson defect action:
    `wilsonDefect L U = ∑_{p ∈ L.P} (1 - halfTr (plaqHolonomy L U p))`. -/
def wilsonDefect (L : FiniteLattice) (U : GaugeConfig L.E) : ℝ :=
  ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L U p))

lemma halfTr_eq_one_iff (u : SU2) : halfTr u = 1 ↔ u = 1 := by
  constructor
  · intro h
    apply SU2.ext
    have hns := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at hns
    have hre : u.val.re = 1 := h
    have him : u.val.imI ^ 2 + u.val.imJ ^ 2 + u.val.imK ^ 2 = 0 := by
      nlinarith [sq_nonneg u.val.imI, sq_nonneg u.val.imJ, sq_nonneg u.val.imK]
    have hI : u.val.imI = 0 := by nlinarith [sq_nonneg u.val.imI, sq_nonneg u.val.imJ, sq_nonneg u.val.imK]
    have hJ : u.val.imJ = 0 := by nlinarith [sq_nonneg u.val.imI, sq_nonneg u.val.imJ, sq_nonneg u.val.imK]
    have hK : u.val.imK = 0 := by nlinarith [sq_nonneg u.val.imI, sq_nonneg u.val.imJ, sq_nonneg u.val.imK]
    ext <;> simp [hre, hI, hJ, hK] <;> rfl
  · intro h
    rw [h, halfTr_one]

lemma wilsonDefect_nonneg (L : FiniteLattice) (U : GaugeConfig L.E) :
    0 ≤ wilsonDefect L U :=
  Finset.sum_nonneg fun p _ => sub_nonneg.mpr (halfTr_mem_Icc (plaqHolonomy L U p)).2

lemma wilsonDefect_le (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonDefect L U ≤ 2 * (L.P : ℝ) := by
  unfold wilsonDefect
  calc
    ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L U p))
        ≤ ∑ _p : Fin L.P, (2 : ℝ) :=
          Finset.sum_le_sum fun p _ => by linarith [(halfTr_mem_Icc (plaqHolonomy L U p)).1]
    _ = 2 * (L.P : ℝ) := by simp [mul_comm]

lemma continuous_wilsonDefect (L : FiniteLattice) : Continuous (wilsonDefect L) :=
  continuous_finsetSum Finset.univ fun p _ =>
    continuous_const.sub (continuous_halfTr.comp (continuous_plaqHolonomy L p))

lemma wilsonDefect_gauge_invariant (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) :
    wilsonDefect L (applyGauge L g U) = wilsonDefect L U := by
  unfold wilsonDefect
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfTr_plaqHolonomy_gauge_invariant]

lemma wilsonDefect_eq_sub_totalPlaq (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonDefect L U = (L.P : ℝ) - totalPlaq L U := by
  unfold wilsonDefect totalPlaq
  rw [Finset.sum_sub_distrib]
  simp

lemma wilsonAction_eq_sub_defect (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonAction β L U = β * (L.P : ℝ) - β * wilsonDefect L U := by
  rw [wilsonAction_eq_mul_totalPlaq, wilsonDefect_eq_sub_totalPlaq]
  ring

/-- The Wilson defect action vanishes if and only if every plaquette holonomy is flat (`U_p = 1`). -/
theorem wilsonDefect_eq_zero_iff (L : FiniteLattice) (U : GaugeConfig L.E) :
    wilsonDefect L U = 0 ↔ ∀ p : Fin L.P, plaqHolonomy L U p = 1 := by
  unfold wilsonDefect
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun p _ => sub_nonneg.mpr (halfTr_mem_Icc (plaqHolonomy L U p)).2)]
  constructor
  · intro h p
    exact (halfTr_eq_one_iff _).mp (by linarith [h p (Finset.mem_univ p)])
  · intro h p _
    rw [h p, halfTr_one, sub_self]

/-- Exact small-field partition function `smallFieldZ β L μ_prod = ∫ exp(-β * wilsonDefect) ∂μ_prod`. -/
noncomputable def smallFieldZ (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) : ℝ :=
  ∫ U, Real.exp (-β * wilsonDefect L U) ∂μ_prod

/-- Exact identity `smallFieldZ β L μ_prod = exp(-β * L.P) * wilsonZ β L μ_prod`. -/
theorem smallFieldZ_eq_exp_mul_wilsonZ (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) :
    smallFieldZ β L μ_prod = Real.exp (-β * (L.P : ℝ)) * wilsonZ β L μ_prod := by
  unfold smallFieldZ wilsonZ
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [wilsonBoltzmann]
  rw [wilsonAction_eq_sub_defect, ← Real.exp_add]
  congr 1
  ring

theorem smallFieldZ_pos (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    0 < smallFieldZ β L μ_prod := by
  rw [smallFieldZ_eq_exp_mul_wilsonZ]
  exact mul_pos (Real.exp_pos _) (wilsonZ_pos β L μ_prod)

lemma integrable_exp_neg_defect (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    Integrable (fun U => Real.exp (-β * wilsonDefect L U)) μ_prod := by
  have hmeas : AEStronglyMeasurable (fun U => Real.exp (-β * wilsonDefect L U)) μ_prod :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonDefect L))).measurable.aestronglyMeasurable
  refine Integrable.of_bound hmeas (Real.exp (|β| * (2 * (L.P : ℝ))))
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hnn := wilsonDefect_nonneg L U
  have hle := wilsonDefect_le L U
  have h1 : -β ≤ |β| := neg_le_abs β
  calc
    -β * wilsonDefect L U ≤ |β| * wilsonDefect L U :=
      mul_le_mul_of_nonneg_right h1 hnn
    _ ≤ |β| * (2 * (L.P : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg β)

/-- **Unconditional Markov / Peierls Large-Field Bound Directly on `wilsonMeasure β L`:**
    For `0 ≤ β` and any threshold `E₀ : ℝ`,
    `(wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤ exp(-β * E₀) / smallFieldZ β L μ_prod`. -/
theorem wilson_large_field_markov_bound {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] (E₀ : ℝ) :
    (wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      Real.exp (-β * E₀) / smallFieldZ β L μ_prod := by
  set S : Set (GaugeConfig L.E) := {U | E₀ ≤ wilsonDefect L U}
  have hS_meas : MeasurableSet S :=
    (isClosed_Ici.preimage (continuous_wilsonDefect L)).measurableSet
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  have hint_w : Integrable (wilsonBoltzmann β L) μ_prod :=
    integrable_wilsonBoltzmann β L μ_prod
  have hmeas_eval :
      (wilsonMeasure β L μ_prod S).toReal =
        (wilsonZ β L μ_prod)⁻¹ * ∫ U in S, wilsonBoltzmann β L U ∂μ_prod := by
    unfold wilsonMeasure
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS_meas]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w.integrableOn
      (Eventually.of_forall fun U => (wilsonBoltzmann_pos β L U).le)]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun U _ => (wilsonBoltzmann_pos β L U).le)
  have hpt : ∀ U ∈ S,
      wilsonBoltzmann β L U ≤ Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀) := by
    intro U hU
    unfold wilsonBoltzmann
    rw [wilsonAction_eq_sub_defect, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul : β * E₀ ≤ β * wilsonDefect L U := mul_le_mul_of_nonneg_left hU hβ
    linarith
  have hint_le :
      ∫ U in S, wilsonBoltzmann β L U ∂μ_prod ≤
        Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀) := by
    have h1 :
        ∫ U in S, wilsonBoltzmann β L U ∂μ_prod ≤
          ∫ _U in S, (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) ∂μ_prod :=
      setIntegral_mono_on hint_w.integrableOn integrableOn_const hS_meas hpt
    have h2 :
        ∫ _U in S, (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) ∂μ_prod =
          (μ_prod S).toReal * (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) := by
      simp [Measure.real, smul_eq_mul]
    have hprob : (μ_prod S).toReal ≤ 1 := by
      have hle : μ_prod S ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := μ_prod) (Set.subset_univ S)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    calc
      ∫ U in S, wilsonBoltzmann β L U ∂μ_prod
          ≤ (μ_prod S).toReal * (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) := by
            linarith [h1, h2]
      _ ≤ 1 * (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) :=
            mul_le_mul_of_nonneg_right hprob (by positivity)
      _ = Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀) := one_mul _
  rw [hmeas_eval, smallFieldZ_eq_exp_mul_wilsonZ]
  calc
    (wilsonZ β L μ_prod)⁻¹ * ∫ U in S, wilsonBoltzmann β L U ∂μ_prod
        ≤ (wilsonZ β L μ_prod)⁻¹ * (Real.exp (β * (L.P : ℝ)) * Real.exp (-β * E₀)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZpos.le)
    _ = Real.exp (-β * E₀) / (Real.exp (-β * (L.P : ℝ)) * wilsonZ β L μ_prod) := by
          have hexp_inv : Real.exp (-β * (L.P : ℝ)) = (Real.exp (β * (L.P : ℝ)))⁻¹ := by
            rw [neg_mul, Real.exp_neg]
          rw [hexp_inv]
          have hexp_ne : Real.exp (β * (L.P : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hZpos.ne', hexp_ne]

/-- **Small-Field Ball Lower Bound on `smallFieldZ`:**
    For `0 ≤ β` and any `ε : ℝ`,
    `exp(-β * ε) * μ_prod({U | wilsonDefect L U ≤ ε}) ≤ smallFieldZ β L μ_prod`. -/
theorem smallFieldZ_ge_exp_mul_ball_vol {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] (ε : ℝ) :
    Real.exp (-β * ε) * (μ_prod {U | wilsonDefect L U ≤ ε}).toReal ≤
      smallFieldZ β L μ_prod := by
  set B : Set (GaugeConfig L.E) := {U | wilsonDefect L U ≤ ε}
  have hB_meas : MeasurableSet B :=
    (isClosed_Iic.preimage (continuous_wilsonDefect L)).measurableSet
  have hint := integrable_exp_neg_defect β L μ_prod
  have h1 :
      Real.exp (-β * ε) * (μ_prod B).toReal ≤
        ∫ U in B, Real.exp (-β * wilsonDefect L U) ∂μ_prod := by
    have hconst :
        ∫ _U in B, Real.exp (-β * ε) ∂μ_prod =
          Real.exp (-β * ε) * (μ_prod B).toReal := by
      simp [Measure.real, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on integrableOn_const hint.integrableOn hB_meas fun U hU => ?_
    refine Real.exp_le_exp.mpr ?_
    have hmul : β * wilsonDefect L U ≤ β * ε := mul_le_mul_of_nonneg_left hU hβ
    linarith
  have h2 :
      ∫ U in B, Real.exp (-β * wilsonDefect L U) ∂μ_prod ≤ smallFieldZ β L μ_prod :=
    setIntegral_le_integral hint (Eventually.of_forall fun U => (Real.exp_pos _).le)
  exact le_trans h1 h2

/-- **Explicit Non-Perturbative Peierls / Balaban Large-Field Suppression Directly on the
    Physical 4D `SU(2)` Wilson Measure:**
    For `0 ≤ β` and any `ε, E₀ : ℝ`, if the small-field ball `B_ε = {U | wilsonDefect L U ≤ ε}`
    has positive volume `v_ε > 0`, then
    `(wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤ exp(-β * (E₀ - ε)) / v_ε`. -/
theorem wilson_large_field_suppression_via_small_ball {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod]
    {ε E₀ : ℝ}
    (hv_pos : 0 < (μ_prod {U | wilsonDefect L U ≤ ε}).toReal) :
    (wilsonMeasure β L μ_prod {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      Real.exp (-β * (E₀ - ε)) / (μ_prod {U | wilsonDefect L U ≤ ε}).toReal := by
  set v : ℝ := (μ_prod {U | wilsonDefect L U ≤ ε}).toReal
  have hmarkov := wilson_large_field_markov_bound hβ L μ_prod E₀
  have hball := smallFieldZ_ge_exp_mul_ball_vol hβ L μ_prod ε
  have hden_pos : 0 < Real.exp (-β * ε) * v := mul_pos (Real.exp_pos _) hv_pos
  have hdiv_le :
      Real.exp (-β * E₀) / smallFieldZ β L μ_prod ≤
        Real.exp (-β * E₀) / (Real.exp (-β * ε) * v) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hball
  refine le_trans hmarkov (le_trans hdiv_le ?_)
  have hexp_eq : Real.exp (-β * E₀) / (Real.exp (-β * ε) * v) =
      Real.exp (-β * (E₀ - ε)) / v := by
    have hexp_ne : Real.exp (-β * ε) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (-β * E₀) = Real.exp (-β * ε) * Real.exp (-β * (E₀ - ε)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul, mul_div_mul_left _ _ hexp_ne]
  exact le_of_eq hexp_eq

/-- **Unconditional Strict Positivity of the Small-Field Ball Haar Volume:**
    For every finite lattice `L` and every `ε > 0`, the small-field ball
    `{U | wilsonDefect L U ≤ ε}` has strictly positive volume under the canonical
    bi-invariant `SU(2)` product Haar measure `prodHaarMeasure L.E canonicalHaarSU2`. -/
theorem small_field_ball_haar_pos (L : FiniteLattice) {ε : ℝ} (hε : 0 < ε) :
    0 < (prodHaarMeasure L.E canonicalHaarSU2 {U | wilsonDefect L U ≤ ε}).toReal := by
  set U₁ : GaugeConfig L.E := fun _ => 1
  have hdef1 : wilsonDefect L U₁ = 0 := by
    rw [wilsonDefect_eq_zero_iff]
    intro p
    simp [plaqHolonomy, orientedLink, U₁]
  set W : Set (GaugeConfig L.E) := {U | wilsonDefect L U < ε}
  have hW_open : IsOpen W := isOpen_Iio.preimage (continuous_wilsonDefect L)
  have hU1_mem : U₁ ∈ W := by
    change wilsonDefect L U₁ < ε
    rw [hdef1]
    exact hε
  have hW_sub : W ⊆ {U | wilsonDefect L U ≤ ε} := fun _ (hU : wilsonDefect L _ < ε) => le_of_lt hU
  rw [isOpen_pi_iff] at hW_open
  obtain ⟨I, V, hV, hbox_sub⟩ := hW_open U₁ hU1_mem
  haveI : canonicalHaarSU2.IsOpenPosMeasure := by
    unfold canonicalHaarSU2
    infer_instance
  have hbox_pos : 0 < prodHaarMeasure L.E canonicalHaarSU2
      (Set.pi Set.univ (fun e => if e ∈ I then V e else Set.univ)) := by
    unfold prodHaarMeasure
    rw [Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun e _ => ?_
    by_cases he : e ∈ I
    · simp only [he, ↓reduceIte]
      exact ((hV e he).1.measure_pos canonicalHaarSU2 ⟨1, (hV e he).2⟩).ne'
    · simp only [he, ↓reduceIte, measure_univ]
      exact one_ne_zero
  have hbox_sub_ball : Set.pi Set.univ (fun e => if e ∈ I then V e else Set.univ) ⊆
      {U | wilsonDefect L U ≤ ε} := by
    intro U hU
    apply hW_sub
    apply hbox_sub
    intro e he
    have hmem : e ∈ I := he
    have hUe := hU e (Set.mem_univ e)
    simpa [hmem] using hUe
  have hball_pos : 0 < prodHaarMeasure L.E canonicalHaarSU2 {U | wilsonDefect L U ≤ ε} :=
    lt_of_lt_of_le hbox_pos (measure_mono hbox_sub_ball)
  exact ENNReal.toReal_pos hball_pos.ne' (measure_ne_top _ _)

/-- **Assumption-Free Peierls / Balaban Large-Field Suppression on the Canonical `SU(2)`
    Wilson Measure:**
    For `0 ≤ β`, any `ε > 0`, and any `E₀ : ℝ`,
    `(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2) {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      exp(-β * (E₀ - ε)) / (prodHaarMeasure L.E canonicalHaarSU2 {U | wilsonDefect L U ≤ ε}).toReal`. -/
theorem wilson_large_field_suppression_canonical {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    {ε : ℝ} (hε : 0 < ε) (E₀ : ℝ) :
    (wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2) {U | E₀ ≤ wilsonDefect L U}).toReal ≤
      Real.exp (-β * (E₀ - ε)) /
        (prodHaarMeasure L.E canonicalHaarSU2 {U | wilsonDefect L U ≤ ε}).toReal :=
  wilson_large_field_suppression_via_small_ball hβ L
    (prodHaarMeasure L.E canonicalHaarSU2) (small_field_ball_haar_pos L hε)

-- ============================================================================
-- Section 3: Exact Physical Two-Slice Reflection-Positivity Cauchy–Schwarz
-- ============================================================================

/-- **Exact Physical Two-Slice Reflection-Positivity Cauchy–Schwarz Inequality:**
    For `0 ≤ β`, every finite spatial slice `L`, and any two bounded measurable slice
    observables `F, G : BoundedMeasurableObs (SliceConfig L)`,
    `(twoSliceCorrelator β L F G) ^ 2 ≤ twoSliceCorrelator β L F F * twoSliceCorrelator β L G G`. -/
theorem su2_wilson_two_slice_cauchy_schwarz {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (F G : BoundedMeasurableObs (SliceConfig L)) :
    (twoSliceCorrelator β L F G) ^ 2 ≤
      twoSliceCorrelator β L F F * twoSliceCorrelator β L G G := by
  set x : PhysicalOSHilbert hβ L :=
    osToHilbert (physicalOSForm hβ L) (osMk (physicalOSForm hβ L) F)
  set y : PhysicalOSHilbert hβ L :=
    osToHilbert (physicalOSForm hβ L) (osMk (physicalOSForm hβ L) G)
  have hxy : ⟪x, y⟫ = twoSliceCorrelator β L F G := physicalOSHilbert_inner_mk hβ L F G
  have hxx : ⟪x, x⟫ = twoSliceCorrelator β L F F := physicalOSHilbert_inner_mk hβ L F F
  have hyy : ⟪y, y⟫ = twoSliceCorrelator β L G G := physicalOSHilbert_inner_mk hβ L G G
  have hcs : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hsq : ⟪x, y⟫ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hxy, hxx, hyy] at hsq
  exact hsq

end

end MathIR.YM.SU2WilsonFreeEnergy

#print axioms MathIR.YM.SU2WilsonFreeEnergy.hasDerivAt_integral_mul_wilsonBoltzmann
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilsonZ_hasDerivAt
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_logZ_hasDerivAt
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_expect_totalPlaq_hasDerivAt
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_avg_plaquette_monotone
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_logZ_convexOn
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_expect_totalPlaq_nonneg_of_nonneg
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_logZ_ge_zero_of_nonneg
#print axioms MathIR.YM.SU2WilsonFreeEnergy.one_le_wilsonZ_of_nonneg
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilsonDefect_eq_zero_iff
#print axioms MathIR.YM.SU2WilsonFreeEnergy.smallFieldZ_eq_exp_mul_wilsonZ
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_large_field_markov_bound
#print axioms MathIR.YM.SU2WilsonFreeEnergy.smallFieldZ_ge_exp_mul_ball_vol
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_large_field_suppression_via_small_ball
#print axioms MathIR.YM.SU2WilsonFreeEnergy.small_field_ball_haar_pos
#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_large_field_suppression_canonical
#print axioms MathIR.YM.SU2WilsonFreeEnergy.su2_wilson_two_slice_cauchy_schwarz

#print axioms MathIR.YM.SU2WilsonFreeEnergy.wilson_logPlaquetteSourceZ_hasDerivAt_zero
