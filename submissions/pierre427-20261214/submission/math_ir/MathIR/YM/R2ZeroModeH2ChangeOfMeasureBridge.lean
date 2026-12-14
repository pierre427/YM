/-
  MathIR/YM/R2ZeroModeH2ChangeOfMeasureBridge.lean
  ------------------------------------------------
  Bridge round 2, P1 H2 change-of-measure & strong-coupling bridge, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Establishes three kernel-checked results for the zero-mode contraction hypothesis `ZeroModeH2`
  on the canonical temporal-gauge `SU(2)` transfer operator `transferOpNorm E` and its
  Doob `h`-transformed Markov operator `doobMarkovOp E` on `groundStateMeasure E`:

  1. **Exact `2M`-Step Coarse Dirichlet Form & Two-Measure Change-of-Measure Transfer (`ν` vs. `ν_ref`):**
     * `coarseDirichlet2M E Z M g := pushforwardVar E Z g - doobVar E ((doobMarkovOp E)^[M] (compObs Z g))`.
     * `coarseDirichlet2M_nonneg`, `coarseDirichlet2M_eq_sub_compressed`,
       `coarseDirichlet2M_eq_half_diff_sq`, and `zeroModeH2_iff_coarseDirichlet2M_gap`:
       exact identification of `ZeroModeH2 E Z τ a θ₀` with the `2M`-step Dirichlet-form gap
       `(1 - θ₀) * pushforwardVar E Z g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g` for all
       `g : BoundedMeasurableObs Ω`.
     * Steiner two-measure variance sandwich (`probVar_le_shift`, `var_le_mul_of_measure_le`,
       `twoMeasure_var_sandwich`): for any two probability measures `ν, ν_ref` on `Ω`,
       `ν ≤ c_hi • ν_ref` implies `Var_ν(g) ≤ c_hi * Var_{ν_ref}(g)` and symmetrically
       `c_lo • ν_ref ≤ ν` implies `c_lo * Var_{ν_ref}(g) ≤ Var_ν(g)`.
     * `zeroModeH2_of_dirichlet_change_of_measure` and
       `canonical_ptc_of_dirichlet_change_of_measure_and_h1`: given a reference probability
       measure `ν_ref` with Dirichlet gap `E_ref g ≥ (1 - θ_ref) * Var_{ν_ref}(g)` (`θ_ref < 1`),
       a one-time marginal upper density bound `ν ≤ c_hi1 • ν_ref` (`c_hi1 > 0`), and a two-time
       Dirichlet lower comparison `c_lo2 * E_ref g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g`
       (`c_lo2 > 0`), proves `ZeroModeH2 E Z τ a (1 - (c_lo2 / c_hi1) * (1 - θ_ref))` with
       strict contraction `1 - (c_lo2 / c_hi1) * (1 - θ_ref) < 1`, and wires directly into
       `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`.

  2. **Actual-Wilson Volume-Uniform Strong-Coupling Quantitative `ZeroModeH2` (`0 < β < √3 / 7`):**
     * Uses `BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third` and
       Perron–Frobenius uniqueness (`canonicalPrincipalEigenpair_unique`) to prove
       `transferOpNorm_iterate_strongCoupling_contraction` on `centreSector E`.
     * Deduces `strongCoupling_zeroModeH2_volume_uniform`: for every `L ≥ 3`, `0 < β < √3 / 7`,
       `E : PrincipalEigenpair (spatialTorus3D L) β`, `n : ℕ`, `α : ℝ`, `τ > 0`, `a > 0`:
       `ZeroModeH2 E (zeroModeCoordFull L n α) τ a (((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊))`
       with strict contraction `< 1`, uniformly in the spatial volume `L`.

  3. **Sharp Change-of-Measure Obstruction (`tv_marginal_convergence_without_lower_transition_fails_gap`):**
     * On `[0, 1]` with `ν_ref = volume.restrict (Icc 0 1)`, constructs explicit probability
       measures `ν_n = ν_ref.withDensity (ofReal ∘ ρ_n)` with uniform two-sided density bounds
       `1 / 2 ≤ ρ_n x ≤ 3 / 2` everywhere (`c_lo1 = 1/2`, `c_hi1 = 3/2`) and exact total-variation
       convergence `∫_0^1 |ρ_n x - 1| dx = 1 / (n + 3) → 0`, paired with reversible
       `ν_n`-stationary Markov operators `Q_n` that freeze `[0, ε_n]` and uniformly mix `(ε_n, 1]`
       under `ν_n`.
     * Proves that for every `n : ℕ` and every `θ < 1`, the indicator of `[0, ε_n]` is fixed by
       `Q_n` with positive variance `(ε_n / 2) * (1 - ε_n / 2) > 0` and zero Dirichlet energy,
       showing that uniform two-sided one-time density bounds plus TV convergence of marginals
       cannot transfer a spectral gap without a positive two-time transition lower bound `c_lo2 > 0`.

  classification: derived_lemma; Category C/D two-measure Dirichlet transfer, volume-uniform
  strong-coupling quantitative H2, and sharp counterexample separation.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Section 1 is a conditional two-measure transfer theorem: it does NOT prove the one-time
    density upper bound `ν ≤ c_hi1 • ν_ref` or the two-time Dirichlet lower comparison
    `c_lo2 * E_ref g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g` for a continuum Lüscher / van Baal
    reference measure at weak coupling.
  - Section 2 (`strongCoupling_zeroModeH2_volume_uniform`) is a volume-uniform **strong-coupling**
    (`0 < β < √3 / 7 ≈ 0.2474`) lattice-unit result: while it eliminates the `exp(-4 |β| L³)`
    volume collapse of the one-box Doeblin bound, it does NOT extend to intermediate or weak
    coupling (`β → ∞`), does NOT prove cutoff-uniform `ZeroModeH2` as `a → 0⁺`, and does NOT
    establish a continuum mass gap.
  - Does NOT prove the hard-mode contraction `hH1` on `hardSpace E n α` at any coupling.
  - Does NOT establish non-collapse (`H_V`) of any zero-mode coordinate.
  - Does NOT construct a continuum limit or prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
import MathIR.YM.BridgeForwardLipschitzThird

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.BridgeForwardLipschitzThird

noncomputable section

-- ============================================================================
-- Section 1: Exact `2M`-Step Coarse Dirichlet Form & Two-Measure Transfer
-- ============================================================================

section CoarseDirichletAndTwoMeasure

variable {L : ℕ} [NeZero L] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Variance of a bounded measurable observable `g` under a measure `μ` on `Ω`. -/
def probVar (μ : Measure Ω) (g : BoundedMeasurableObs Ω) : ℝ :=
  ∫ y, (g y - ∫ z, g z ∂μ) ^ 2 ∂μ

/-- Exact `2M`-step coarse Dirichlet form of `g` along `Z` under `doobMarkovOp E`:
    `E_{2M}(g) = Var_ν(g) - Var_π(P^[M](g ∘ Z))`. -/
def coarseDirichlet2M (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) : ℝ :=
  pushforwardVar E Z g - doobVar E ((doobMarkovOp E)^[M] (compObs Z g))

/-- Non-negativity of the `2M`-step coarse Dirichlet form (from `L²`-contractivity of
    `(transferOpNorm E)^[M]`). -/
theorem coarseDirichlet2M_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) :
    0 ≤ coarseDirichlet2M E Z M g := by
  unfold coarseDirichlet2M
  rw [← doobVar_compObs_eq_pushforwardVar, ← l2NormSq_softObs_eq_doob_var,
    ← l2NormSq_iterate_softObs_eq_doob_var, ← l2Norm_sq, ← l2Norm_sq]
  have hcontr := transferOpNorm_iterate_l2_contraction E M (softObs E Z g)
  have h0 : 0 ≤ l2Norm μL ((transferOpNorm E)^[M] (softObs E Z g)) := l2Norm_nonneg _ _
  have h1 : 0 ≤ l2Norm μL (softObs E Z g) := l2Norm_nonneg _ _
  nlinarith

/-- Exact algebraic identity expressing `coarseDirichlet2M` via the centred `2M`-step compressed
    operator `compressedOp2M E Z M`:
    `coarseDirichlet2M E Z M g = Var_ν(g) - ∫ y, (g y - c) * compressedOp2M E Z M (g - c • 1) y ∂ν`. -/
theorem coarseDirichlet2M_eq_sub_compressed (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) :
    let ν := Measure.map Z.toFun (groundStateMeasure E)
    let c := ∫ z, g z ∂ν
    coarseDirichlet2M E Z M g =
      pushforwardVar E Z g -
        ∫ y, (g y - c) *
          compressedOp2M E Z M (g - c • (1 : BoundedMeasurableObs Ω)) y ∂ν := by
  intro ν c
  unfold coarseDirichlet2M
  congr 1
  let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
  have hrew : (∫ y, (g y - c) * compressedOp2M E Z M gCent y ∂ν) =
      ∫ y, gCent y * compressedOp2M E Z M gCent y ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (g y - c) * compressedOp2M E Z M gCent y =
      (g y - c * 1) * compressedOp2M E Z M gCent y
    rw [mul_one]
  rw [hrew, compressedOp2M_quad_eq_doobVar]

/-- Exact two-time squared-difference formula for `coarseDirichlet2M`:
    `coarseDirichlet2M E Z M g = (1/2) E_π[(g(Z(Y_0)) - g(Z(Y_{2M})))^2]`, written explicitly
    via `(doobMarkovOp E)^[2 * M]`. -/
theorem coarseDirichlet2M_eq_half_diff_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) :
    let π := groundStateMeasure E
    coarseDirichlet2M E Z M g =
      (1 / 2) * ∫ U,
        ((compObs Z g U) ^ 2 -
          2 * compObs Z g U * (doobMarkovOp E)^[2 * M] (compObs Z g) U +
          (doobMarkovOp E)^[2 * M] (compObs Z g * compObs Z g) U) ∂π := by
  intro π
  set f : BoundedMeasurableObs Cfg := compObs Z g
  set c : ℝ := doobMean E f
  have hfc : c = ∫ y, g y ∂(Measure.map Z.toFun π) := doobMean_compObs_eq_pushforward E Z g
  have hInt_f : Integrable f π := f.integrable π
  have hInt_f2 : Integrable (fun U => (f U) ^ 2) π := (f.pow 2).integrable π
  have hInt_Pf : Integrable ((doobMarkovOp E)^[2 * M] f) π :=
    ((doobMarkovOp E)^[2 * M] f).integrable π
  have hInt_fPf : Integrable (fun U => f U * (doobMarkovOp E)^[2 * M] f U) π :=
    (f * (doobMarkovOp E)^[2 * M] f).integrable π
  have hInt_Pf2 : Integrable ((doobMarkovOp E)^[2 * M] (f * f)) π :=
    ((doobMarkovOp E)^[2 * M] (f * f)).integrable π
  -- `pushforwardVar E Z g = ∫ f^2 ∂π - c^2`.
  have hVar_eq : pushforwardVar E Z g = (∫ U, (f U) ^ 2 ∂π) - c ^ 2 := by
    rw [← doobVar_compObs_eq_pushforwardVar]
    unfold doobVar
    have hexp : (fun U => (f U - c) ^ 2) =
        fun U => ((f U) ^ 2 - (2 * c) * f U) + c ^ 2 := by
      funext U; ring
    have hInt_sub : Integrable (fun U => (f U) ^ 2 - (2 * c) * f U) π :=
      hInt_f2.sub (hInt_f.const_mul (2 * c))
    rw [hexp, integral_add hInt_sub (integrable_const _),
      integral_sub hInt_f2 (hInt_f.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    change (∫ U, (f U) ^ 2 ∂π) - 2 * c * c + c ^ 2 = (∫ U, (f U) ^ 2 ∂π) - c ^ 2
    ring
  -- `doobVar E (P^[M] f) = ∫ f * P^[2M] f ∂π - c^2`.
  have hDoob_eq : doobVar E ((doobMarkovOp E)^[M] f) =
      (∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π) - c ^ 2 := by
    rw [doobVar_iterate_eq_compressed_2M E Z g M]
    rw [← hfc]
    have hcomp_cent : compObs Z (g - c • (1 : BoundedMeasurableObs Ω)) =
        f - c • (1 : BoundedMeasurableObs Cfg) := by
      ext U; rfl
    rw [hcomp_cent, doobMarkovOp_iterate_sub_const]
    have hexp : (fun U => (g - c • (1 : BoundedMeasurableObs Ω)) (Z.toFun U) *
        ((doobMarkovOp E)^[2 * M] f - c • (1 : BoundedMeasurableObs Cfg)) U) =
        fun U => ((f U * (doobMarkovOp E)^[2 * M] f U - c * f U) -
          c * (doobMarkovOp E)^[2 * M] f U) + c ^ 2 := by
      funext U
      change (f U - c * 1) * ((doobMarkovOp E)^[2 * M] f U - c * 1) = _
      ring
    have hInt_s1 : Integrable (fun U => f U * (doobMarkovOp E)^[2 * M] f U - c * f U) π :=
      hInt_fPf.sub (hInt_f.const_mul c)
    have hInt_s2 : Integrable (fun U =>
        (f U * (doobMarkovOp E)^[2 * M] f U - c * f U) -
          c * (doobMarkovOp E)^[2 * M] f U) π :=
      hInt_s1.sub (hInt_Pf.const_mul c)
    rw [hexp, integral_add hInt_s2 (integrable_const _),
      integral_sub hInt_s1 (hInt_Pf.const_mul c),
      integral_sub hInt_fPf (hInt_f.const_mul c),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_doobMarkovOp_iterate E (2 * M) f]
    change (∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π) - c * c - c * c + c ^ 2 =
      (∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π) - c ^ 2
    ring
  -- Stationarity for `f * f`: `∫ P^[2M] (f * f) ∂π = ∫ f^2 ∂π`.
  have hStat_f2 : ∫ U, (doobMarkovOp E)^[2 * M] (f * f) U ∂π = ∫ U, (f U) ^ 2 ∂π := by
    rw [integral_doobMarkovOp_iterate E (2 * M) (f * f)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change f U * f U = (f U) ^ 2
    ring
  -- Expand the RHS integral.
  have hRHS : ∫ U, ((f U) ^ 2 - 2 * f U * (doobMarkovOp E)^[2 * M] f U +
      (doobMarkovOp E)^[2 * M] (f * f) U) ∂π =
      (∫ U, (f U) ^ 2 ∂π) - 2 * (∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π) +
        (∫ U, (doobMarkovOp E)^[2 * M] (f * f) U ∂π) := by
    have hmul2 : (fun U => 2 * f U * (doobMarkovOp E)^[2 * M] f U) =
        fun U => 2 * (f U * (doobMarkovOp E)^[2 * M] f U) := by
      funext U; ring
    have hInt_2fPf : Integrable (fun U => 2 * f U * (doobMarkovOp E)^[2 * M] f U) π := by
      rw [hmul2]; exact hInt_fPf.const_mul 2
    have hInt_s : Integrable (fun U => (f U) ^ 2 - 2 * f U * (doobMarkovOp E)^[2 * M] f U) π :=
      hInt_f2.sub hInt_2fPf
    rw [integral_add hInt_s hInt_Pf2,
      integral_sub hInt_f2 hInt_2fPf, hmul2, integral_const_mul]
  unfold coarseDirichlet2M
  rw [hVar_eq, hDoob_eq, hRHS, hStat_f2]
  ring

/-- **Exact Equivalence of `ZeroModeH2` with the `2M`-Step Coarse Dirichlet-Form Gap:**
    `ZeroModeH2 E Z τ a θ₀` holds if and only if
    `(1 - θ₀) * pushforwardVar E Z g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g` for all `g`. -/
theorem zeroModeH2_iff_coarseDirichlet2M_gap (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (τ a θ₀ : ℝ) :
    ZeroModeH2 E Z τ a θ₀ ↔
      ∀ g : BoundedMeasurableObs Ω,
        (1 - θ₀) * pushforwardVar E Z g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g := by
  rw [zeroModeH2_iff_doob_var_contraction]
  constructor <;> intro h g
  · have hg := h g
    rw [doobVar_compObs_eq_pushforwardVar] at hg
    unfold coarseDirichlet2M
    linarith
  · have hg := h g
    unfold coarseDirichlet2M at hg
    rw [doobVar_compObs_eq_pushforwardVar]
    linarith

-- ----------------------------------------------------------------------------
-- Steiner Two-Measure Variance Sandwich
-- ----------------------------------------------------------------------------

/-- **Steiner Variational Inequality:** for any probability measure `μ` on `Ω`,
    any `g : BoundedMeasurableObs Ω`, and any shift `c : ℝ`,
    `probVar μ g ≤ ∫ y, (g y - c) ^ 2 ∂μ`. -/
theorem probVar_le_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : BoundedMeasurableObs Ω) (c : ℝ) :
    probVar μ g ≤ ∫ y, (g y - c) ^ 2 ∂μ := by
  set m : ℝ := ∫ z, g z ∂μ
  have hInt_g : Integrable g μ := g.integrable μ
  have hInt_sq : Integrable (fun y => (g y - m) ^ 2) μ := by
    have heq : (fun y => (g y - m) ^ 2) =
        fun y => ((g - m • (1 : BoundedMeasurableObs Ω)).pow 2) y := by
      funext y; change (g y - m) ^ 2 = (g y - m * 1) ^ 2; rw [mul_one]
    rw [heq]; exact ((g - m • (1 : BoundedMeasurableObs Ω)).pow 2).integrable μ
  have hInt_lin : Integrable (fun y => 2 * (m - c) * (g y - m)) μ :=
    (hInt_g.sub (integrable_const m)).const_mul (2 * (m - c))
  have hexp : (fun y => (g y - c) ^ 2) =
      fun y => ((g y - m) ^ 2 + 2 * (m - c) * (g y - m)) + (m - c) ^ 2 := by
    funext y; ring
  have hcross : ∫ y, 2 * (m - c) * (g y - m) ∂μ = 0 := by
    rw [integral_const_mul, integral_sub hInt_g (integrable_const m), integral_const,
      probReal_univ, one_smul]
    change 2 * (m - c) * (m - m) = 0
    ring
  have hInt_sum : Integrable (fun y => (g y - m) ^ 2 + 2 * (m - c) * (g y - m)) μ :=
    hInt_sq.add hInt_lin
  rw [hexp, integral_add hInt_sum (integrable_const _),
    integral_add hInt_sq hInt_lin, hcross, add_zero, integral_const, probReal_univ, one_smul]
  unfold probVar
  nlinarith [sq_nonneg (m - c)]

/-- **One-Sided Two-Measure Variance Bound:** if `ν ≤ ENNReal.ofReal c_hi • ν_ref` with
    `0 ≤ c_hi`, then `probVar ν g ≤ c_hi * probVar ν_ref g` for every `g : BoundedMeasurableObs Ω`. -/
theorem var_le_mul_of_measure_le (ν ν_ref : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_ref]
    {c_hi : ℝ} (hc_hi : 0 ≤ c_hi) (hle : ν ≤ ENNReal.ofReal c_hi • ν_ref)
    (g : BoundedMeasurableObs Ω) :
    probVar ν g ≤ c_hi * probVar ν_ref g := by
  set c : ℝ := ∫ z, g z ∂ν_ref
  have hInt_ref : Integrable (fun y => (g y - c) ^ 2) ν_ref := by
    have heq : (fun y => (g y - c) ^ 2) =
        fun y => ((g - c • (1 : BoundedMeasurableObs Ω)).pow 2) y := by
      funext y; change (g y - c) ^ 2 = (g y - c * 1) ^ 2; rw [mul_one]
    rw [heq]; exact ((g - c • (1 : BoundedMeasurableObs Ω)).pow 2).integrable ν_ref
  have hInt_smul : Integrable (fun y => (g y - c) ^ 2) (ENNReal.ofReal c_hi • ν_ref) :=
    hInt_ref.smul_measure ENNReal.ofReal_ne_top
  calc
    probVar ν g ≤ ∫ y, (g y - c) ^ 2 ∂ν := probVar_le_shift ν g c
    _ ≤ ∫ y, (g y - c) ^ 2 ∂(ENNReal.ofReal c_hi • ν_ref) :=
        integral_mono_measure hle (Eventually.of_forall fun y => sq_nonneg _) hInt_smul
    _ = c_hi * probVar ν_ref g := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hc_hi, smul_eq_mul]
        rfl

/-- **Two-Measure Variance Sandwich:** if `ENNReal.ofReal c_lo • ν_ref ≤ ν ≤ ENNReal.ofReal c_hi • ν_ref`
    with `0 < c_lo` and `0 ≤ c_hi`, then
    `c_lo * probVar ν_ref g ≤ probVar ν g ≤ c_hi * probVar ν_ref g`. -/
theorem twoMeasure_var_sandwich (ν ν_ref : Measure Ω)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_ref]
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_hi : 0 ≤ c_hi)
    (hlo : ENNReal.ofReal c_lo • ν_ref ≤ ν)
    (hhi : ν ≤ ENNReal.ofReal c_hi • ν_ref)
    (g : BoundedMeasurableObs Ω) :
    c_lo * probVar ν_ref g ≤ probVar ν g ∧ probVar ν g ≤ c_hi * probVar ν_ref g := by
  refine ⟨?_, var_le_mul_of_measure_le ν ν_ref hc_hi hhi g⟩
  have hinv_le : ν_ref ≤ ENNReal.ofReal c_lo⁻¹ • ν := by
    have hmul : ENNReal.ofReal c_lo⁻¹ • (ENNReal.ofReal c_lo • ν_ref) ≤
        ENNReal.ofReal c_lo⁻¹ • ν := by
      refine Measure.le_iff.mpr fun s _ => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (hlo s) _
    have hcancel : ENNReal.ofReal c_lo⁻¹ • (ENNReal.ofReal c_lo • ν_ref) = ν_ref := by
      rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_lo.le),
        inv_mul_cancel₀ hc_lo.ne', ENNReal.ofReal_one, one_smul]
    rwa [hcancel] at hmul
  have hbound := var_le_mul_of_measure_le ν_ref ν (inv_nonneg.mpr hc_lo.le) hinv_le g
  have hmul_le := mul_le_mul_of_nonneg_left hbound hc_lo.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc_lo.ne', one_mul] at hmul_le

-- ----------------------------------------------------------------------------
-- Dirichlet-Form Change-of-Measure Transfer
-- ----------------------------------------------------------------------------

/-- **Dirichlet-Form Change-of-Measure Transfer for `ZeroModeH2`:**
    Given a reference probability measure `ν_ref` on `Ω` and a reference Dirichlet form `E_ref`
    satisfying `(1 - θ_ref) * probVar ν_ref g ≤ E_ref g` (`θ_ref < 1`), if:
    1. One-time marginal upper density bound: `ν ≤ ENNReal.ofReal c_hi1 • ν_ref` (`0 < c_hi1`),
    2. Two-time Dirichlet lower comparison: `c_lo2 * E_ref g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g`
       (`0 < c_lo2`),
    then `ZeroModeH2 E Z τ a (1 - (c_lo2 / c_hi1) * (1 - θ_ref))` holds with STRICT contraction
    `1 - (c_lo2 / c_hi1) * (1 - θ_ref) < 1` for ANY positive ratio `c_lo2 / c_hi1 > 0`. -/
theorem zeroModeH2_of_dirichlet_change_of_measure
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (ν_ref : Measure Ω) [IsProbabilityMeasure ν_ref]
    {τ a θ_ref c_hi1 c_lo2 : ℝ}
    (hθ_ref : θ_ref < 1) (hc_hi1 : 0 < c_hi1) (hc_lo2 : 0 < c_lo2)
    (E_ref : BoundedMeasurableObs Ω → ℝ)
    (hGap_ref : ∀ g : BoundedMeasurableObs Ω, (1 - θ_ref) * probVar ν_ref g ≤ E_ref g)
    (hMarg : Measure.map Z.toFun (groundStateMeasure E) ≤ ENNReal.ofReal c_hi1 • ν_ref)
    (hDir : ∀ g : BoundedMeasurableObs Ω,
      c_lo2 * E_ref g ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g) :
    ZeroModeH2 E Z τ a (1 - (c_lo2 / c_hi1) * (1 - θ_ref)) ∧
      1 - (c_lo2 / c_hi1) * (1 - θ_ref) < 1 := by
  have h1m_pos : 0 < 1 - θ_ref := sub_pos.mpr hθ_ref
  have hratio_pos : 0 < (c_lo2 / c_hi1) * (1 - θ_ref) := by positivity
  refine ⟨?_, by linarith⟩
  rw [zeroModeH2_iff_coarseDirichlet2M_gap]
  intro g
  set ν := Measure.map Z.toFun (groundStateMeasure E)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map Z.measurable.aemeasurable
  have hVar_le : pushforwardVar E Z g ≤ c_hi1 * probVar ν_ref g :=
    var_le_mul_of_measure_le ν ν_ref hc_hi1.le hMarg g
  have hgap := hGap_ref g
  have hdir := hDir g
  have hsimp : 1 - (1 - (c_lo2 / c_hi1) * (1 - θ_ref)) = (c_lo2 / c_hi1) * (1 - θ_ref) := by ring
  rw [hsimp]
  calc
    (c_lo2 / c_hi1) * (1 - θ_ref) * pushforwardVar E Z g
        ≤ (c_lo2 / c_hi1) * (1 - θ_ref) * (c_hi1 * probVar ν_ref g) :=
          mul_le_mul_of_nonneg_left hVar_le hratio_pos.le
    _ = c_lo2 * ((1 - θ_ref) * probVar ν_ref g) := by
          field_simp [hc_hi1.ne']
    _ ≤ c_lo2 * E_ref g := mul_le_mul_of_nonneg_left hgap hc_lo2.le
    _ ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g := hdir

/-- **Canonical One-Step Transfer Gap from Dirichlet Change-of-Measure + `hH1`:**
    Wires `zeroModeH2_of_dirichlet_change_of_measure` directly into
    `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`. -/
theorem canonical_ptc_of_dirichlet_change_of_measure_and_h1
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    (ν_ref : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) [IsProbabilityMeasure ν_ref]
    {τ a a₀ θ θ_ref c_hi1 c_lo2 θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ_ref : θ_ref < 1)
    (hc_hi1 : 0 < c_hi1) (hc_lo2 : 0 < c_lo2)
    (hθ₀ : 0 ≤ 1 - (c_lo2 / c_hi1) * (1 - θ_ref)) (hθ₁ : 0 ≤ θ₁)
    (hsum : (1 - (c_lo2 / c_hi1) * (1 - θ_ref)) + θ₁ ≤ θ ^ 2)
    (E_ref : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ)
    (hGap_ref : ∀ g, (1 - θ_ref) * probVar ν_ref g ≤ E_ref g)
    (hMarg : Measure.map (zeroModeCoordFull L n α).toFun (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_ref)
    (hDir : ∀ g, c_lo2 * E_ref g ≤ coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g)
    (hH1 : ∀ h ∈ hardSpace E n α,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f :=
  canonical_ptc_of_zeroModeFull_split_discharged E n α hτ ha haa hθ0 hθ1 hθ₀ hθ₁ hsum
    (zeroModeH2_of_dirichlet_change_of_measure E (zeroModeCoordFull L n α) ν_ref
      hθ_ref hc_hi1 hc_lo2 E_ref hGap_ref hMarg hDir).1 hH1

end CoarseDirichletAndTwoMeasure

-- ============================================================================
-- Section 2: Actual-Wilson Volume-Uniform Strong-Coupling Quantitative H2
-- ============================================================================

section StrongCouplingVolumeUniformH2

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Every `PrincipalEigenpair` has the exact same normalized transfer operator as
    `canonicalPrincipalEigenpair` (by Perron–Frobenius uniqueness). -/
lemma transferOpNorm_eq_canonical {S : SpatialSlice} {β : ℝ} (E : PrincipalEigenpair S β) :
    transferOpNorm E = transferOpNorm (canonicalPrincipalEigenpair S β) := by
  unfold transferOpNorm
  rw [(canonicalPrincipalEigenpair_unique S β E).1]

/-- One-step volume-uniform strong-coupling contraction of `transferOpNorm E` on `centreSector E`
    for `L ≥ 3` and `0 < β < √3 / 7`. -/
theorem transferOpNorm_strongCoupling_contraction_centreSector
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (φ : BoundedMeasurableObs Cfg) (hφ : φ ∈ centreSector E) :
    l2Norm μL (transferOpNorm E φ) ≤ ((7 / Real.sqrt 3) * β) * l2Norm μL φ := by
  have h7 : 7 * β < Real.sqrt 3 := by linarith
  have hφ_orth : l2Inner μL φ (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0 := by
    rw [← (canonicalPrincipalEigenpair_unique (spatialTorus3D L) β E).2, l2Inner_comm]
    exact hφ.2.2
  rw [transferOpNorm_eq_canonical E]
  exact lipschitz_transfer_gap_physical_third hL hβ h7 φ hφ.1 hφ_orth

/-- `M`-step invariance of `centreSector E` under `(transferOpNorm E)^[M]`. -/
lemma transferOpNorm_iterate_maps_centreSector
    (E : PrincipalEigenpair (spatialTorus3D L) β) (M : ℕ)
    (φ : BoundedMeasurableObs Cfg) (hφ : φ ∈ centreSector E) :
    (transferOpNorm E)^[M] φ ∈ centreSector E := by
  induction M with
  | zero => exact hφ
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact transferOpNorm_maps_centreSector E _ ih

/-- **`M`-Step Volume-Uniform Strong-Coupling Contraction on `centreSector E`:**
    For `L ≥ 3`, `0 < β < √3 / 7`, any `E : PrincipalEigenpair (spatialTorus3D L) β`, and any
    `φ ∈ centreSector E`,
    `l2NormSq μL ((transferOpNorm E)^[M] φ) ≤ ((7 / Real.sqrt 3) * β) ^ (2 * M) * l2NormSq μL φ`. -/
theorem transferOpNorm_iterate_strongCoupling_contraction
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (M : ℕ)
    (φ : BoundedMeasurableObs Cfg) (hφ : φ ∈ centreSector E) :
    l2NormSq μL ((transferOpNorm E)^[M] φ) ≤
      ((7 / Real.sqrt 3) * β) ^ (2 * M) * l2NormSq μL φ := by
  set ρ : ℝ := (7 / Real.sqrt 3) * β
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hnorm : l2Norm μL ((transferOpNorm E)^[M] φ) ≤ ρ ^ M * l2Norm μL φ := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hmem : (transferOpNorm E)^[m] φ ∈ centreSector E :=
        transferOpNorm_iterate_maps_centreSector E m φ hφ
      exact (transferOpNorm_strongCoupling_contraction_centreSector hL hβ hβ_lt E _ hmem).trans
        (mul_le_mul_of_nonneg_left ih hρ_nonneg)
  rw [← l2Norm_sq, ← l2Norm_sq]
  have hsq : (l2Norm μL ((transferOpNorm E)^[M] φ)) ^ 2 ≤ (ρ ^ M * l2Norm μL φ) ^ 2 := by
    nlinarith [l2Norm_nonneg μL ((transferOpNorm E)^[M] φ),
      mul_nonneg (pow_nonneg hρ_nonneg M) (l2Norm_nonneg μL φ)]
  calc
    (l2Norm μL ((transferOpNorm E)^[M] φ)) ^ 2
        ≤ (ρ ^ M * l2Norm μL φ) ^ 2 := hsq
    _ = ρ ^ (2 * M) * (l2Norm μL φ) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm M 2]

/-- **Actual-Wilson Volume-Uniform Strong-Coupling Quantitative `ZeroModeH2` (General Coordinate):**
    For every `L ≥ 3`, `0 < β < √3 / 7`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    any `Z : ZeroModeCoord L Ω`, and `τ > 0, a > 0`:
    `ZeroModeH2 E Z τ a (((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊))` with strict contraction `< 1`,
    uniformly in `L`. -/
theorem strongCoupling_zeroModeH2_volume_uniform_of_coord
    {Ω : Type} [MeasurableSpace Ω]
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ZeroModeH2 E Z τ a (((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊)) ∧
      ((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊) < 1 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ_nonneg : 0 ≤ (7 / Real.sqrt 3) * β := by positivity
  have hρ_lt1 : (7 / Real.sqrt 3) * β < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hsq3]
    linarith
  have hM_pos : 0 < ⌈τ / a⌉₊ := Nat.ceil_pos.mpr (div_pos hτ ha)
  refine ⟨fun g => ?_, pow_lt_one₀ hρ_nonneg hρ_lt1 (by omega)⟩
  exact transferOpNorm_iterate_strongCoupling_contraction hL hβ hβ_lt E ⌈τ / a⌉₊
    (softObs E Z g) (softObs_mem_centreSector E Z g)

/-- **Actual-Wilson Volume-Uniform Strong-Coupling Quantitative `ZeroModeH2` (`zeroModeCoordFull`):**
    For every `L ≥ 3`, `0 < β < √3 / 7`, `E : PrincipalEigenpair (spatialTorus3D L) β`,
    `n : ℕ`, `α : ℝ`, `τ > 0`, `a > 0`:
    `ZeroModeH2 E (zeroModeCoordFull L n α) τ a (((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊))`
    and `((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊) < 1`.
    Eliminates the `exp(-4 |β| L³)` volume collapse of the one-box Doeblin bound on the
    strong-coupling window `0 < β < √3 / 7` (does NOT extend to weak coupling `β → ∞`). -/
theorem strongCoupling_zeroModeH2_volume_uniform
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ZeroModeH2 E (zeroModeCoordFull L n α) τ a (((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊)) ∧
      ((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊) < 1 :=
  strongCoupling_zeroModeH2_volume_uniform_of_coord hL hβ hβ_lt E (zeroModeCoordFull L n α) hτ ha

end StrongCouplingVolumeUniformH2

-- ============================================================================
-- Section 3: Sharp Change-of-Measure Obstruction on `[0, 1]`
-- ============================================================================

section ChangeOfMeasureObstruction

/-- Sequence `ε_n = 1 / (n + 3) ∈ (0, 1/3]`. -/
def eps3Seq (n : ℕ) : ℝ :=
  (1 : ℝ) / ((n : ℝ) + 3)

lemma eps3Seq_pos (n : ℕ) : 0 < eps3Seq n := by
  unfold eps3Seq; positivity

lemma eps3Seq_le_third (n : ℕ) : eps3Seq n ≤ 1 / 3 := by
  unfold eps3Seq
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3) (by norm_num : (0 : ℝ) < 3)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma one_sub_eps3Seq_pos (n : ℕ) : 0 < 1 - eps3Seq n := by
  linarith [eps3Seq_le_third n]

lemma one_sub_half_eps3Seq_pos (n : ℕ) : 0 < 1 - eps3Seq n / 2 := by
  linarith [eps3Seq_le_third n]

lemma Icc_zero_one_eq_union3 (n : ℕ) :
    Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (eps3Seq n) ∪ Set.Ioc (eps3Seq n) 1 := by
  have h0 : 0 ≤ eps3Seq n := (eps3Seq_pos n).le
  have h1 : eps3Seq n ≤ 1 := by linarith [eps3Seq_le_third n]
  ext x
  simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
  constructor
  · intro ⟨hx0, hx1⟩
    by_cases h : x ≤ eps3Seq n
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hx1⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · exact ⟨hx0, hx1.trans h1⟩
    · exact ⟨h0.trans hx0.le, hx1⟩

lemma disjoint_An3_Bn3 (n : ℕ) :
    Disjoint (Set.Icc (0 : ℝ) (eps3Seq n)) (Set.Ioc (eps3Seq n) 1) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  linarith [hxA.2, hxB.1]

/-- Explicit positive density `ρ_n` on `[0, 1]` with respect to `unitIntervalMeasure`:
    `1 / 2` on `[0, ε_n]` and `(1 - ε_n / 2) / (1 - ε_n)` on `(ε_n, 1]`. -/
def rhoSeq (n : ℕ) (x : ℝ) : ℝ :=
  if x ≤ eps3Seq n then (1 / 2 : ℝ) else (1 - eps3Seq n / 2) / (1 - eps3Seq n)

lemma measurable_rhoSeq (n : ℕ) : Measurable (rhoSeq n) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma rhoSeq_bounds (n : ℕ) (x : ℝ) :
    1 / 2 ≤ rhoSeq n x ∧ rhoSeq n x ≤ 3 / 2 := by
  unfold rhoSeq
  split_ifs
  · constructor <;> norm_num
  · have h1m : 0 < 1 - eps3Seq n := one_sub_eps3Seq_pos n
    have hε : eps3Seq n ≤ 1 / 3 := eps3Seq_le_third n
    constructor
    · rw [le_div_iff₀ h1m]; linarith
    · rw [div_le_iff₀ h1m]; linarith

lemma rhoSeq_nonneg (n : ℕ) (x : ℝ) : 0 ≤ rhoSeq n x :=
  le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (rhoSeq_bounds n x).1

lemma integrableOn_An3_of_obs (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn f (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
  refine IntegrableOn.mono_set (f.integrable unitIntervalMeasure) ?_
  rw [Icc_zero_one_eq_union3 n]
  exact Set.subset_union_left

lemma integrableOn_Bn3_of_obs (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn f (Set.Ioc (eps3Seq n) 1) volume := by
  refine IntegrableOn.mono_set (f.integrable unitIntervalMeasure) ?_
  rw [Icc_zero_one_eq_union3 n]
  exact Set.subset_union_right

lemma integrable_rhoSeq (n : ℕ) : Integrable (rhoSeq n) unitIntervalMeasure :=
  Integrable.of_bound (measurable_rhoSeq n).aestronglyMeasurable (3 / 2)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rhoSeq_nonneg n x)]
      exact (rhoSeq_bounds n x).2)

/-- Exact normalization `∫_0^1 ρ_n = 1`. -/
lemma integral_rhoSeq_eq_one (n : ℕ) :
    ∫ x, rhoSeq n x ∂unitIntervalMeasure = 1 := by
  change ∫ x in Set.Icc (0 : ℝ) 1, rhoSeq n x ∂volume = 1
  have hIntA : IntegrableOn (rhoSeq n) (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine IntegrableOn.mono_set (integrable_rhoSeq n) ?_
    rw [Icc_zero_one_eq_union3 n]; exact Set.subset_union_left
  have hIntB : IntegrableOn (rhoSeq n) (Set.Ioc (eps3Seq n) 1) volume := by
    refine IntegrableOn.mono_set (integrable_rhoSeq n) ?_
    rw [Icc_zero_one_eq_union3 n]; exact Set.subset_union_right
  rw [Icc_zero_one_eq_union3 n,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA hIntB]
  have hA : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), rhoSeq n x ∂volume = eps3Seq n / 2 := by
    have hcongr : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), rhoSeq n x ∂volume =
        ∫ _x in Set.Icc (0 : ℝ) (eps3Seq n), (1 / 2 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      unfold rhoSeq; rw [if_pos hx.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (eps3Seq_pos n).le]
    ring
  have hB : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x ∂volume = 1 - eps3Seq n / 2 := by
    have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x ∂volume =
        ∫ _x in Set.Ioc (eps3Seq n) 1, ((1 - eps3Seq n / 2) / (1 - eps3Seq n)) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold rhoSeq; rw [if_neg (not_le.mpr hx.1)]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (one_sub_eps3Seq_pos n).le]
    field_simp [(one_sub_eps3Seq_pos n).ne']
  rw [hA, hB]
  ring

/-- Probability measure `ν_n = ν_ref.withDensity (ofReal ∘ ρ_n)` on `[0, 1]`. -/
def nuSeq (n : ℕ) : Measure ℝ :=
  unitIntervalMeasure.withDensity (fun x => ENNReal.ofReal (rhoSeq n x))

instance nuSeq_isProbability (n : ℕ) : IsProbabilityMeasure (nuSeq n) where
  measure_univ := by
    unfold nuSeq
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_rhoSeq n)
        (Eventually.of_forall (rhoSeq_nonneg n)),
      integral_rhoSeq_eq_one, ENNReal.ofReal_one]

/-- Uniform two-sided measure sandwich `1/2 • ν_ref ≤ ν_n ≤ 3/2 • ν_ref` for every `n`. -/
theorem nuSeq_measure_sandwich (n : ℕ) :
    ENNReal.ofReal (1 / 2) • unitIntervalMeasure ≤ nuSeq n ∧
      nuSeq n ≤ ENNReal.ofReal (3 / 2) • unitIntervalMeasure := by
  constructor
  · refine Measure.le_iff.mpr fun s hs => ?_
    simp only [nuSeq, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc
      ENNReal.ofReal (1 / 2) * unitIntervalMeasure s
          = ∫⁻ _x in s, ENNReal.ofReal (1 / 2) ∂unitIntervalMeasure := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (rhoSeq n x) ∂unitIntervalMeasure :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (rhoSeq_bounds n x).1
  · refine Measure.le_iff.mpr fun s hs => ?_
    simp only [nuSeq, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc
      ∫⁻ x in s, ENNReal.ofReal (rhoSeq n x) ∂unitIntervalMeasure
          ≤ ∫⁻ _x in s, ENNReal.ofReal (3 / 2) ∂unitIntervalMeasure :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (rhoSeq_bounds n x).2
      _ = ENNReal.ofReal (3 / 2) * unitIntervalMeasure s := by
            rw [setLIntegral_const]

/-- Exact `L¹` (total-variation) density distance `∫_0^1 |ρ_n - 1| = ε_n`. -/
theorem integral_abs_rhoSeq_sub_one (n : ℕ) :
    ∫ x, |rhoSeq n x - 1| ∂unitIntervalMeasure = eps3Seq n := by
  change ∫ x in Set.Icc (0 : ℝ) 1, |rhoSeq n x - 1| ∂volume = eps3Seq n
  have hInt : Integrable (fun x => |rhoSeq n x - 1|) unitIntervalMeasure :=
    ((integrable_rhoSeq n).sub (integrable_const 1)).abs
  have hIntA : IntegrableOn (fun x => |rhoSeq n x - 1|) (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine IntegrableOn.mono_set hInt ?_; rw [Icc_zero_one_eq_union3 n]; exact Set.subset_union_left
  have hIntB : IntegrableOn (fun x => |rhoSeq n x - 1|) (Set.Ioc (eps3Seq n) 1) volume := by
    refine IntegrableOn.mono_set hInt ?_; rw [Icc_zero_one_eq_union3 n]; exact Set.subset_union_right
  rw [Icc_zero_one_eq_union3 n,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA hIntB]
  have hA : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), |rhoSeq n x - 1| ∂volume = eps3Seq n / 2 := by
    have hcongr : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), |rhoSeq n x - 1| ∂volume =
        ∫ _x in Set.Icc (0 : ℝ) (eps3Seq n), (1 / 2 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      unfold rhoSeq; rw [if_pos hx.2]; norm_num
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (eps3Seq_pos n).le]
    ring
  have hB : ∫ x in Set.Ioc (eps3Seq n) 1, |rhoSeq n x - 1| ∂volume = eps3Seq n / 2 := by
    have hpos : 0 ≤ (eps3Seq n / 2) / (1 - eps3Seq n) :=
      div_nonneg (by linarith [eps3Seq_pos n]) (one_sub_eps3Seq_pos n).le
    have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, |rhoSeq n x - 1| ∂volume =
        ∫ _x in Set.Ioc (eps3Seq n) 1, ((eps3Seq n / 2) / (1 - eps3Seq n)) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold rhoSeq; rw [if_neg (not_le.mpr hx.1)]
      have hdiff : (1 - eps3Seq n / 2) / (1 - eps3Seq n) - 1 =
          (eps3Seq n / 2) / (1 - eps3Seq n) := by
        field_simp [(one_sub_eps3Seq_pos n).ne']; ring
      rw [hdiff, abs_of_nonneg hpos]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (one_sub_eps3Seq_pos n).le]
    field_simp [(one_sub_eps3Seq_pos n).ne']
  rw [hA, hB]
  ring

/-- Total-variation convergence `∫_0^1 |ρ_n - 1| → 0` as `n → ∞`. -/
theorem tendsto_tv_rhoSeq :
    Tendsto (fun n => ∫ x, |rhoSeq n x - 1| ∂unitIntervalMeasure) atTop (𝓝 0) := by
  have heq : (fun n => ∫ x, |rhoSeq n x - 1| ∂unitIntervalMeasure) = eps3Seq := by
    funext n; exact integral_abs_rhoSeq_sub_one n
  rw [heq]
  unfold eps3Seq
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat

/-- Integration against `nuSeq n` reduces to multiplying by `rhoSeq n` under `unitIntervalMeasure`. -/
lemma integral_nuSeq_eq (n : ℕ) (h : ℝ → ℝ) :
    ∫ x, h x ∂(nuSeq n) = ∫ x, rhoSeq n x * h x ∂unitIntervalMeasure := by
  unfold nuSeq
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_rhoSeq n).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (rhoSeq_nonneg n x), smul_eq_mul]

/-- Reversible `ν_n`-stationary Markov operator `Q_n` on `[0, 1]`: freezes `[0, ε_n]` pointwise
    and mixes `(ε_n, 1]` uniformly with respect to `ν_n`. -/
def counterexQn (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ eps3Seq n then f x
  else (1 / (1 - eps3Seq n / 2)) * ∫ y in Set.Ioc (eps3Seq n) 1, f y * rhoSeq n y ∂volume

lemma counterexQn_one (n : ℕ) (x : ℝ) :
    counterexQn n (fun _ => 1) x = 1 := by
  unfold counterexQn
  split_ifs
  · rfl
  · have hB : ∫ y in Set.Ioc (eps3Seq n) 1, (1 : ℝ) * rhoSeq n y ∂volume = 1 - eps3Seq n / 2 := by
      have hcongr : ∫ y in Set.Ioc (eps3Seq n) 1, (1 : ℝ) * rhoSeq n y ∂volume =
          ∫ _y in Set.Ioc (eps3Seq n) 1, ((1 - eps3Seq n / 2) / (1 - eps3Seq n)) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
        unfold rhoSeq; rw [one_mul, if_neg (not_le.mpr hy.1)]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (one_sub_eps3Seq_pos n).le]
      field_simp [(one_sub_eps3Seq_pos n).ne']
    rw [hB]
    have h2m : (2 : ℝ) - eps3Seq n ≠ 0 := by linarith [eps3Seq_le_third n]
    field_simp [(one_sub_half_eps3Seq_pos n).ne', h2m]

lemma integrableOn_Bn3_mul_rhoSeq (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn (fun x => f x * rhoSeq n x) (Set.Ioc (eps3Seq n) 1) volume := by
  refine IntegrableOn.congr_fun
    ((integrableOn_Bn3_of_obs n f).mul_const ((1 - eps3Seq n / 2) / (1 - eps3Seq n)))
    (fun x hx => ?_) measurableSet_Ioc
  unfold rhoSeq; rw [if_neg (not_le.mpr hx.1)]

lemma integrableOn_An3_mul_rhoSeq (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn (fun x => f x * rhoSeq n x) (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
  refine IntegrableOn.congr_fun
    ((integrableOn_An3_of_obs n f).mul_const (1 / 2 : ℝ))
    (fun x hx => ?_) measurableSet_Icc
  unfold rhoSeq; rw [if_pos hx.2]

/-- Stationarity of `counterexQn n` with respect to `nuSeq n`. -/
theorem counterexQn_stationary (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    ∫ x, counterexQn n f x ∂(nuSeq n) = ∫ x, f x ∂(nuSeq n) := by
  rw [integral_nuSeq_eq, integral_nuSeq_eq]
  change ∫ x in Set.Icc (0 : ℝ) 1, rhoSeq n x * counterexQn n f x ∂volume =
    ∫ x in Set.Icc (0 : ℝ) 1, rhoSeq n x * f x ∂volume
  set cB : ℝ := (1 / (1 - eps3Seq n / 2)) * ∫ y in Set.Ioc (eps3Seq n) 1, f y * rhoSeq n y ∂volume
  have hIntA_lhs : IntegrableOn (fun x => rhoSeq n x * counterexQn n f x)
      (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine ((integrableOn_An3_mul_rhoSeq n f).congr_fun (fun x hx => ?_) measurableSet_Icc)
    unfold counterexQn; rw [if_pos hx.2, mul_comm]
  have hIntB_lhs : IntegrableOn (fun x => rhoSeq n x * counterexQn n f x)
      (Set.Ioc (eps3Seq n) 1) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := ((1 - eps3Seq n / 2) / (1 - eps3Seq n)) * cB)).congr_fun
      (fun x hx => ?_) measurableSet_Ioc
    unfold rhoSeq counterexQn; rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.1)]
  have hIntA_rhs : IntegrableOn (fun x => rhoSeq n x * f x)
      (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine (integrableOn_An3_mul_rhoSeq n f).congr_fun (fun x _ => mul_comm _ _) measurableSet_Icc
  have hIntB_rhs : IntegrableOn (fun x => rhoSeq n x * f x)
      (Set.Ioc (eps3Seq n) 1) volume := by
    refine (integrableOn_Bn3_mul_rhoSeq n f).congr_fun (fun x _ => mul_comm _ _) measurableSet_Ioc
  rw [Icc_zero_one_eq_union3 n,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA_lhs hIntB_lhs,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA_rhs hIntB_rhs]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    unfold counterexQn; rw [if_pos hx.2]
  · have hL : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * counterexQn n f x ∂volume =
        ∫ y in Set.Ioc (eps3Seq n) 1, f y * rhoSeq n y ∂volume := by
      have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * counterexQn n f x ∂volume =
          ∫ _x in Set.Ioc (eps3Seq n) 1,
            (((1 - eps3Seq n / 2) / (1 - eps3Seq n)) * cB) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        unfold rhoSeq counterexQn; rw [if_neg (not_le.mpr hx.1), if_neg (not_le.mpr hx.1)]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (one_sub_eps3Seq_pos n).le]
      dsimp only [cB]
      have h2m : (2 : ℝ) - eps3Seq n ≠ 0 := by linarith [eps3Seq_le_third n]
      field_simp [(one_sub_eps3Seq_pos n).ne', (one_sub_half_eps3Seq_pos n).ne', h2m]
    rw [hL]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => mul_comm _ _

/-- Reversibility (`ν_n`-self-adjointness) of `counterexQn n`. -/
theorem counterexQn_selfAdjoint (n : ℕ) (f g : BoundedMeasurableObs ℝ) :
    ∫ x, f x * counterexQn n g x ∂(nuSeq n) =
      ∫ x, counterexQn n f x * g x ∂(nuSeq n) := by
  rw [integral_nuSeq_eq, integral_nuSeq_eq]
  change ∫ x in Set.Icc (0 : ℝ) 1, rhoSeq n x * (f x * counterexQn n g x) ∂volume =
    ∫ x in Set.Icc (0 : ℝ) 1, rhoSeq n x * (counterexQn n f x * g x) ∂volume
  set If : ℝ := ∫ y in Set.Ioc (eps3Seq n) 1, f y * rhoSeq n y ∂volume
  set Ig : ℝ := ∫ y in Set.Ioc (eps3Seq n) 1, g y * rhoSeq n y ∂volume
  have hIntA_lhs : IntegrableOn (fun x => rhoSeq n x * (f x * counterexQn n g x))
      (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine (integrableOn_An3_mul_rhoSeq n (f * g)).congr_fun (fun x hx => ?_) measurableSet_Icc
    change (f x * g x) * rhoSeq n x = rhoSeq n x * (f x * counterexQn n g x)
    unfold counterexQn; rw [if_pos hx.2]; ring
  have hIntB_lhs : IntegrableOn (fun x => rhoSeq n x * (f x * counterexQn n g x))
      (Set.Ioc (eps3Seq n) 1) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Bn3_mul_rhoSeq n f).mul_const ((1 / (1 - eps3Seq n / 2)) * Ig))
      (fun x hx => ?_) measurableSet_Ioc
    unfold counterexQn; rw [if_neg (not_le.mpr hx.1)]; ring
  have hIntA_rhs : IntegrableOn (fun x => rhoSeq n x * (counterexQn n f x * g x))
      (Set.Icc (0 : ℝ) (eps3Seq n)) volume := by
    refine (integrableOn_An3_mul_rhoSeq n (f * g)).congr_fun (fun x hx => ?_) measurableSet_Icc
    change (f x * g x) * rhoSeq n x = rhoSeq n x * (counterexQn n f x * g x)
    unfold counterexQn; rw [if_pos hx.2]; ring
  have hIntB_rhs : IntegrableOn (fun x => rhoSeq n x * (counterexQn n f x * g x))
      (Set.Ioc (eps3Seq n) 1) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Bn3_mul_rhoSeq n g).mul_const ((1 / (1 - eps3Seq n / 2)) * If))
      (fun x hx => ?_) measurableSet_Ioc
    unfold counterexQn; rw [if_neg (not_le.mpr hx.1)]; ring
  rw [Icc_zero_one_eq_union3 n,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA_lhs hIntB_lhs,
    setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA_rhs hIntB_rhs]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    unfold counterexQn; rw [if_pos hx.2, if_pos hx.2]
  · have hL : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * (f x * counterexQn n g x) ∂volume =
        (1 / (1 - eps3Seq n / 2)) * If * Ig := by
      have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * (f x * counterexQn n g x) ∂volume =
          ∫ x in Set.Ioc (eps3Seq n) 1,
            ((1 / (1 - eps3Seq n / 2)) * Ig) * (f x * rhoSeq n x) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        unfold counterexQn; rw [if_neg (not_le.mpr hx.1)]; ring
      rw [hcongr, integral_const_mul]
      dsimp only [If]
      ring
    have hR : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * (counterexQn n f x * g x) ∂volume =
        (1 / (1 - eps3Seq n / 2)) * If * Ig := by
      have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, rhoSeq n x * (counterexQn n f x * g x) ∂volume =
          ∫ x in Set.Ioc (eps3Seq n) 1,
            ((1 / (1 - eps3Seq n / 2)) * If) * (g x * rhoSeq n x) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        unfold counterexQn; rw [if_neg (not_le.mpr hx.1)]; ring
      rw [hcongr, integral_const_mul]
    rw [hL, hR]

/-- Bounded measurable indicator of `A_n = [0, ε_n]`. -/
def counterexInd3 (n : ℕ) : BoundedMeasurableObs ℝ where
  toFun := Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator measurableSet_Icc
  bounded' := ⟨1, fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (eps3Seq n)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]⟩

/-- Total failure of spectral gap for every `Q_n` under `ν_n`: `counterexInd3 n` is fixed on `[0, 1]`
    with positive variance `(ε_n / 2) * (1 - ε_n / 2) > 0` and zero Dirichlet energy, refuting
    any gap `θ < 1`. -/
theorem Q_n_has_no_spectral_gap (n : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, counterexQn n (counterexInd3 n) x = counterexInd3 n x) ∧
    (probVar (nuSeq n) (counterexInd3 n) = (eps3Seq n / 2) * (1 - eps3Seq n / 2)) ∧
    (0 < probVar (nuSeq n) (counterexInd3 n)) ∧
    (let m := ∫ y, counterexInd3 n y ∂(nuSeq n)
     probVar (nuSeq n) (counterexInd3 n) -
       ∫ x, (counterexInd3 n x - m) * (counterexQn n (counterexInd3 n) x - m) ∂(nuSeq n) = 0) ∧
    (∀ θ : ℝ, θ < 1 →
      let m := ∫ y, counterexInd3 n y ∂(nuSeq n)
      ¬ ((1 - θ) * probVar (nuSeq n) (counterexInd3 n) ≤
          probVar (nuSeq n) (counterexInd3 n) -
            ∫ x, (counterexInd3 n x - m) * (counterexQn n (counterexInd3 n) x - m) ∂(nuSeq n))) := by
  have hB_zero : ∫ y in Set.Ioc (eps3Seq n) 1, counterexInd3 n y * rhoSeq n y ∂volume = 0 := by
    have h0 : ∀ y ∈ Set.Ioc (eps3Seq n) 1, counterexInd3 n y * rhoSeq n y = 0 := by
      intro y hy
      have hi : counterexInd3 n y = 0 := by
        change Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ)) y = 0
        exact Set.indicator_of_notMem (fun hyA => by linarith [hy.1, hyA.2]) _
      rw [hi, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
  have hfix : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      counterexQn n (counterexInd3 n) x = counterexInd3 n x := by
    intro x _hx
    unfold counterexQn
    split_ifs with h
    · rfl
    · rw [hB_zero, mul_zero]
      symm
      change Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ)) x = 0
      exact Set.indicator_of_notMem (fun hxA => h hxA.2) _
  have hmean : ∫ y, counterexInd3 n y ∂(nuSeq n) = eps3Seq n / 2 := by
    rw [integral_nuSeq_eq]
    change ∫ y in Set.Icc (0 : ℝ) 1, rhoSeq n y * counterexInd3 n y ∂volume = eps3Seq n / 2
    have hIntA : IntegrableOn (fun y => rhoSeq n y * counterexInd3 n y)
        (Set.Icc (0 : ℝ) (eps3Seq n)) volume :=
      (integrableOn_An3_mul_rhoSeq n (counterexInd3 n)).congr_fun
        (fun y _ => mul_comm _ _) measurableSet_Icc
    have hIntB : IntegrableOn (fun y => rhoSeq n y * counterexInd3 n y)
        (Set.Ioc (eps3Seq n) 1) volume :=
      (integrableOn_Bn3_mul_rhoSeq n (counterexInd3 n)).congr_fun
        (fun y _ => mul_comm _ _) measurableSet_Ioc
    rw [Icc_zero_one_eq_union3 n,
      setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc hIntA hIntB]
    have hB0 : ∫ y in Set.Ioc (eps3Seq n) 1, rhoSeq n y * counterexInd3 n y ∂volume = 0 := by
      have hrew : ∫ y in Set.Ioc (eps3Seq n) 1, rhoSeq n y * counterexInd3 n y ∂volume =
          ∫ y in Set.Ioc (eps3Seq n) 1, counterexInd3 n y * rhoSeq n y ∂volume :=
        setIntegral_congr_fun measurableSet_Ioc fun y _ => mul_comm _ _
      rw [hrew, hB_zero]
    have hA : ∫ y in Set.Icc (0 : ℝ) (eps3Seq n), rhoSeq n y * counterexInd3 n y ∂volume =
        eps3Seq n / 2 := by
      have hcongr : ∫ y in Set.Icc (0 : ℝ) (eps3Seq n), rhoSeq n y * counterexInd3 n y ∂volume =
          ∫ _y in Set.Icc (0 : ℝ) (eps3Seq n), (1 / 2 : ℝ) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
        have h1 : counterexInd3 n y = 1 := by
          change Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ)) y = 1
          exact Set.indicator_of_mem hy _
        unfold rhoSeq; rw [if_pos hy.2, h1, mul_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (eps3Seq_pos n).le]
      ring
    rw [hA, hB0, add_zero]
  have hvar : probVar (nuSeq n) (counterexInd3 n) = (eps3Seq n / 2) * (1 - eps3Seq n / 2) := by
    unfold probVar
    rw [hmean, integral_nuSeq_eq]
    change ∫ x in Set.Icc (0 : ℝ) 1,
      rhoSeq n x * (counterexInd3 n x - eps3Seq n / 2) ^ 2 ∂volume = _
    let hobs : BoundedMeasurableObs ℝ :=
      (counterexInd3 n - (eps3Seq n / 2) • (1 : BoundedMeasurableObs ℝ)).pow 2
    have hrew : (fun x => rhoSeq n x * (counterexInd3 n x - eps3Seq n / 2) ^ 2) =
        fun x => hobs x * rhoSeq n x := by
      funext x
      change rhoSeq n x * (counterexInd3 n x - eps3Seq n / 2) ^ 2 =
        (counterexInd3 n x - (eps3Seq n / 2) * 1) ^ 2 * rhoSeq n x
      ring
    rw [hrew, Icc_zero_one_eq_union3 n,
      setIntegral_union (disjoint_An3_Bn3 n) measurableSet_Ioc
        (integrableOn_An3_mul_rhoSeq n hobs) (integrableOn_Bn3_mul_rhoSeq n hobs)]
    have hA : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), hobs x * rhoSeq n x ∂volume =
        (eps3Seq n / 2) * (1 - eps3Seq n / 2) ^ 2 := by
      have hcongr : ∫ x in Set.Icc (0 : ℝ) (eps3Seq n), hobs x * rhoSeq n x ∂volume =
          ∫ _x in Set.Icc (0 : ℝ) (eps3Seq n), ((1 - eps3Seq n / 2) ^ 2 * (1 / 2)) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        have h1 : counterexInd3 n x = 1 := by
          change Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ)) x = 1
          exact Set.indicator_of_mem hx _
        change (counterexInd3 n x - (eps3Seq n / 2) * 1) ^ 2 * rhoSeq n x = _
        unfold rhoSeq; rw [if_pos hx.2, h1, mul_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (eps3Seq_pos n).le]
      ring
    have hB : ∫ x in Set.Ioc (eps3Seq n) 1, hobs x * rhoSeq n x ∂volume =
        (1 - eps3Seq n / 2) * (eps3Seq n / 2) ^ 2 := by
      have hcongr : ∫ x in Set.Ioc (eps3Seq n) 1, hobs x * rhoSeq n x ∂volume =
          ∫ _x in Set.Ioc (eps3Seq n) 1,
            ((eps3Seq n / 2) ^ 2 * ((1 - eps3Seq n / 2) / (1 - eps3Seq n))) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        have h0 : counterexInd3 n x = 0 := by
          change Set.indicator (Set.Icc (0 : ℝ) (eps3Seq n)) (fun _ => (1 : ℝ)) x = 0
          exact Set.indicator_of_notMem (fun hxA => by linarith [hx.1, hxA.2]) _
        change (counterexInd3 n x - (eps3Seq n / 2) * 1) ^ 2 * rhoSeq n x = _
        unfold rhoSeq; rw [if_neg (not_le.mpr hx.1), h0]; ring
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (one_sub_eps3Seq_pos n).le]
      field_simp [(one_sub_eps3Seq_pos n).ne']
    rw [hA, hB]
    ring
  have hvar_pos : 0 < probVar (nuSeq n) (counterexInd3 n) := by
    rw [hvar]
    exact mul_pos (by linarith [eps3Seq_pos n]) (one_sub_half_eps3Seq_pos n)
  have hDir0 :
      let m := ∫ y, counterexInd3 n y ∂(nuSeq n)
      probVar (nuSeq n) (counterexInd3 n) -
        ∫ x, (counterexInd3 n x - m) * (counterexQn n (counterexInd3 n) x - m) ∂(nuSeq n) = 0 := by
    dsimp only
    set m : ℝ := ∫ y, counterexInd3 n y ∂(nuSeq n)
    have hquad_eq :
        ∫ x, (counterexInd3 n x - m) * (counterexQn n (counterexInd3 n) x - m) ∂(nuSeq n) =
          probVar (nuSeq n) (counterexInd3 n) := by
      unfold probVar
      rw [integral_nuSeq_eq, integral_nuSeq_eq]
      change ∫ x in Set.Icc (0 : ℝ) 1,
          rhoSeq n x * ((counterexInd3 n x - m) * (counterexQn n (counterexInd3 n) x - m)) ∂volume =
        ∫ x in Set.Icc (0 : ℝ) 1,
          rhoSeq n x * (counterexInd3 n x - m) ^ 2 ∂volume
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      rw [hfix x hx]; ring
    rw [hquad_eq, sub_self]
  refine ⟨hfix, hvar, hvar_pos, hDir0, ?_⟩
  intro θ hθ
  dsimp only
  rw [hDir0]
  intro hle
  nlinarith

/-- **Sharp Change-of-Measure Obstruction to Spectral-Gap Transfer:**
    On `[0, 1]` with reference measure `ν_ref = unitIntervalMeasure`, the sequence of probability
    measures `nuSeq n` has:
    1. Uniform two-sided density bounds `1 / 2 ≤ ρ_n x ≤ 3 / 2` everywhere (hence
       `(1 / 2) • ν_ref ≤ ν_n ≤ (3 / 2) • ν_ref`),
    2. Exact total-variation convergence `∫ |ρ_n - 1| ∂ν_ref = ε_n → 0`,
    3. Reversible `ν_n`-stationary Markov operators `counterexQn n`,
    YET for every `n : ℕ` and every `θ < 1`, `counterexQn n` has zero spectral gap (witnessed by
    the invariant indicator `counterexInd3 n` with positive variance `(ε_n / 2)(1 - ε_n / 2) > 0`
    and zero Dirichlet energy). Thus one-time marginal control — even uniform two-sided density
    bounds plus TV convergence — cannot transfer a spectral gap without a positive two-time
    transition lower bound `c_lo2 > 0`. -/
theorem tv_marginal_convergence_without_lower_transition_fails_gap :
    (∀ n, IsProbabilityMeasure (nuSeq n)) ∧
    (∀ n x, 1 / 2 ≤ rhoSeq n x ∧ rhoSeq n x ≤ 3 / 2) ∧
    (∀ n, ENNReal.ofReal (1 / 2) • unitIntervalMeasure ≤ nuSeq n ∧
      nuSeq n ≤ ENNReal.ofReal (3 / 2) • unitIntervalMeasure) ∧
    (∀ n, ∫ x, |rhoSeq n x - 1| ∂unitIntervalMeasure = eps3Seq n) ∧
    Tendsto (fun n => ∫ x, |rhoSeq n x - 1| ∂unitIntervalMeasure) atTop (𝓝 0) ∧
    (∀ n x, counterexQn n (fun _ => 1) x = 1) ∧
    (∀ n (f : BoundedMeasurableObs ℝ),
      ∫ x, counterexQn n f x ∂(nuSeq n) = ∫ x, f x ∂(nuSeq n)) ∧
    (∀ n (f g : BoundedMeasurableObs ℝ),
      ∫ x, f x * counterexQn n g x ∂(nuSeq n) =
      ∫ x, counterexQn n f x * g x ∂(nuSeq n)) ∧
    (∀ n θ, θ < 1 → ∃ g : BoundedMeasurableObs ℝ,
      0 < probVar (nuSeq n) g ∧
      let m := ∫ y, g y ∂(nuSeq n)
      ¬ ((1 - θ) * probVar (nuSeq n) g ≤
          probVar (nuSeq n) g -
            ∫ x, (g x - m) * (counterexQn n g x - m) ∂(nuSeq n))) := by
  refine ⟨fun n => inferInstance, rhoSeq_bounds, nuSeq_measure_sandwich,
    integral_abs_rhoSeq_sub_one, tendsto_tv_rhoSeq, counterexQn_one, counterexQn_stationary,
    counterexQn_selfAdjoint, ?_⟩
  intro n θ hθ
  have h := Q_n_has_no_spectral_gap n
  exact ⟨counterexInd3 n, h.2.2.1, h.2.2.2.2 θ hθ⟩

end ChangeOfMeasureObstruction

end

/-! ## Axiom audit -/

#print axioms coarseDirichlet2M_nonneg
#print axioms coarseDirichlet2M_eq_sub_compressed
#print axioms coarseDirichlet2M_eq_half_diff_sq
#print axioms zeroModeH2_iff_coarseDirichlet2M_gap
#print axioms probVar_le_shift
#print axioms var_le_mul_of_measure_le
#print axioms twoMeasure_var_sandwich
#print axioms zeroModeH2_of_dirichlet_change_of_measure
#print axioms canonical_ptc_of_dirichlet_change_of_measure_and_h1
#print axioms transferOpNorm_strongCoupling_contraction_centreSector
#print axioms transferOpNorm_iterate_strongCoupling_contraction
#print axioms strongCoupling_zeroModeH2_volume_uniform_of_coord
#print axioms strongCoupling_zeroModeH2_volume_uniform
#print axioms nuSeq_measure_sandwich
#print axioms integral_abs_rhoSeq_sub_one
#print axioms tendsto_tv_rhoSeq
#print axioms counterexQn_stationary
#print axioms counterexQn_selfAdjoint
#print axioms Q_n_has_no_spectral_gap
#print axioms tv_marginal_convergence_without_lower_transition_fails_gap

end MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
