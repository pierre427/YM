/-
  MathIR/YM/R2ZeroModeH2CoarseTransitionBridge.lean
  -------------------------------------------------
  Bridge round 2, P1 H2 coarse-transition bridge, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Establishes four structural bridges for the zero-mode contraction hypothesis `ZeroModeH2`
  on the canonical temporal-gauge `SU(2)` transfer operator `transferOpNorm E` and its
  Doob `h`-transformed Markov operator `doobMarkovOp E` on `groundStateMeasure E`:

  1. **Exact Haar ↔ Doob `M`-Step Isometry:**
     * `transferOpNorm_iterate_mul_psi0`: `(transferOpNorm E)^[M] (E.ψ0 * f) = E.ψ0 * (doobMarkovOp E)^[M] f`.
     * `doobMarkovOp_iterate_one`, `doobMarkovOp_iterate_nonneg`, `doobMarkovOp_iterate_sub_const`,
       and stationarity `integral_doobMarkovOp_iterate`.
     * `l2NormSq_softObs_eq_doob_var` and `l2NormSq_iterate_softObs_eq_doob_var`: exact isometry
       identifying `l2NormSq μL (softObs E Z g)` with `doobVar E (compObs Z g)` and
       `l2NormSq μL ((transferOpNorm E)^[M] (softObs E Z g))` with
       `doobVar E ((doobMarkovOp E)^[M] (compObs Z g))`.
     * `zeroModeH2_iff_doob_var_contraction`: exact equivalence of `ZeroModeH2 E Z τ a θ₀` with
       uniform variance contraction of `(doobMarkovOp E)^[⌈τ / a⌉₊]` over all `g : BoundedMeasurableObs Ω`.

  2. **Exact Coarse-Coordinate Doeblin Minorization Criterion on `π = groundStateMeasure E`:**
     * `CoarseDoeblinMinorization E Z M δ`: `0 < δ ≤ 1` and for every non-negative bounded
       measurable `h : BoundedMeasurableObs Ω` and every slice `U`,
       `δ * E_π[h ∘ Z] ≤ (doobMarkovOp E)^[M] (compObs Z h) U`.
     * `doob_residual_jensen_sq`: elementary quadratic-positivity Jensen/Cauchy–Schwarz inequality
       `(Q(f)(U))^2 ≤ Q(f^2)(U)` for the residual unital positive functional `Q` when `δ < 1`.
     * `zeroModeH2_of_coarse_doeblin_minorization`: `CoarseDoeblinMinorization E Z ⌈τ / a⌉₊ δ`
       implies `ZeroModeH2 E Z τ a ((1 - δ) ^ 2)` (covering both `0 < δ < 1` and `δ = 1`).
     * `canonical_ptc_of_coarse_doeblin_and_h1`: wires `CoarseDoeblinMinorization` and `hH1`
       directly into `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`
       to yield the canonical one-step transfer gap on `centreSector E`.

  3. **Unconditional One-Box Fixed-`(L, β)` Doeblin Contraction on the Canonical `SU(2)` Operator:**
     * `exists_oneStep_doob_doeblin`: for every `L ≥ 1` and every `β : ℝ`, there exists
       `ε ∈ (0, 1]` with `ε ≤ doobKernel E U V` for all `U, V` (explicitly `(c_min / c_max)^2`
       evaluated at `|β|`).
     * `oneStep_doob_minorization_of_kernel_lb`: any uniform kernel lower bound `ε ∈ (0, 1]`
       yields `CoarseDoeblinMinorization E Z M ε` for every `M ≥ 1` and every `Z : ZeroModeCoord L Ω`.
     * `oneBox_zeroModeH2_unconditional`: on any fixed finite box `(L, β)` and any `τ > 0, a > 0`,
       there exists `δ ∈ (0, 1]` such that `ZeroModeH2 E (zeroModeCoordFull L n α) τ a ((1 - δ)^2)`
       holds unconditionally.

  4. **Sharp Separations & Obstructions (Normalization, Non-Collapse, Finite Test Families):**
     * `rescaleCoord` and `zeroModeH2_iff_comp_equiv`: `ZeroModeH2` is invariant under any
       measurable equivalence `e : Ω ≃ᵐ Ω'` (e.g. coordinate rescaling).
     * `constCoord`, `doobVar_constCoord_eq_zero`, `zeroModeH2_constCoord_trivial`: a constant
       coordinate satisfies `ZeroModeH2 E (constCoord y₀) τ a 0` vacuously with zero variance for
       all `g`, proving that non-collapse (`H_V`) is logically independent of `ZeroModeH2`.
     * `finite_test_contraction_does_not_imply_all_obs_contraction`: a concrete 3-state reversible
       Markov chain on `Fin 3` with uniform stationary measure where a linear test observable
       contracts to exact variance `0` in one step, yet a bounded measurable indicator is invariant
       with variance `2/9 > 0`, refuting `Var(P g) ≤ θ₀ Var(g)` for every `θ₀ < 1`.

  classification: derived_lemma; Category C/D bridge on the canonical transfer operator plus
  sharp counterexample separations.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT establish a cutoff-uniform minorization constant `δ(a) ≥ δ₀ > 0` as `a → 0⁺` or
    `L → ∞`. The unconditional one-box constant `ε(L, β) = (kernelCMin (spatialTorus3D L) |β| /
    kernelCMax (spatialTorus3D L) |β|)^2 = exp(-4 * |β| * (|P| + |E|))` in Section 3 collapses
    exponentially in `|β| * L^3` as `a → 0` (`β → ∞`, `L → ∞`), so it does NOT yield a
    cutoff-uniform H2 bound or a continuum mass gap.
  - Does NOT establish non-collapse (`H_V`) for `zeroModeCoordFull L n α` or any other coordinate;
    non-collapse and the gap/contraction estimate are kept explicitly separate (Section 4 proves
    their logical independence).
  - Does NOT prove the hard-mode contraction `hH1` on `hardSpace E n α` at any coupling.
  - Does NOT construct a continuum limit or prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeSplitDischarge

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2CoarseTransitionBridge

open MeasureTheory Filter
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge

noncomputable section

-- ============================================================================
-- Section 1: Exact Haar ↔ Doob `M`-Step Isometry on the Canonical Transfer Operator
-- ============================================================================

section DoobIsometry

variable {S : SpatialSlice} {β : ℝ}

/-- `M`-step intertwining between `transferOpNorm E` and `doobMarkovOp E`:
    `(T_norm)^[M] (ψ₀ * f) = ψ₀ * P^[M] f`. -/
theorem transferOpNorm_iterate_mul_psi0 (E : PrincipalEigenpair S β)
    (M : ℕ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    (transferOpNorm E)^[M] (E.ψ0 * f) = E.ψ0 * (doobMarkovOp E)^[M] f := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, doobUnitary_intertwines]

/-- `P^[M] 1 = 1` for every `M : ℕ`. -/
theorem doobMarkovOp_iterate_one (E : PrincipalEigenpair S β) (M : ℕ) :
    (doobMarkovOp E)^[M] (1 : BoundedMeasurableObs (SpatialConfig S)) = 1 := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, doobMarkovOp_one]

/-- Positivity preservation of `P^[M]`: `f ≥ 0 → P^[M] f ≥ 0`. -/
theorem doobMarkovOp_iterate_nonneg (E : PrincipalEigenpair S β) (M : ℕ)
    {f : BoundedMeasurableObs (SpatialConfig S)} (hf : ∀ U, 0 ≤ f U) :
    ∀ U, 0 ≤ (doobMarkovOp E)^[M] f U := by
  induction M with
  | zero => exact hf
  | succ m ih =>
    intro U
    rw [Function.iterate_succ_apply']
    exact doobMarkovOp_nonneg E ih U

/-- Additivity of `P^[M]`. -/
lemma doobMarkovOp_iterate_add (E : PrincipalEigenpair S β) (M : ℕ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    (doobMarkovOp E)^[M] (f + g) = (doobMarkovOp E)^[M] f + (doobMarkovOp E)^[M] g := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

/-- Scalar homogeneity of `P^[M]`. -/
lemma doobMarkovOp_iterate_smul (E : PrincipalEigenpair S β) (M : ℕ)
    (c : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    (doobMarkovOp E)^[M] (c • f) = c • (doobMarkovOp E)^[M] f := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- Subtractivity of `P^[M]`. -/
lemma doobMarkovOp_iterate_sub (E : PrincipalEigenpair S β) (M : ℕ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    (doobMarkovOp E)^[M] (f - g) = (doobMarkovOp E)^[M] f - (doobMarkovOp E)^[M] g := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

/-- `P^[M]` commutes with subtracting a constant observable `c • 1`. -/
theorem doobMarkovOp_iterate_sub_const (E : PrincipalEigenpair S β) (M : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (c : ℝ) :
    (doobMarkovOp E)^[M] (f - c • (1 : BoundedMeasurableObs (SpatialConfig S))) =
      (doobMarkovOp E)^[M] f - c • (1 : BoundedMeasurableObs (SpatialConfig S)) := by
  rw [doobMarkovOp_iterate_sub, doobMarkovOp_iterate_smul, doobMarkovOp_iterate_one]

/-- One-step stationarity of `groundStateMeasure E` under `doobMarkovOp E`:
    `∫ P f ∂π = ∫ f ∂π`. -/
theorem integral_doobMarkovOp (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, doobMarkovOp E f U ∂(groundStateMeasure E) =
      ∫ U, f U ∂(groundStateMeasure E) := by
  have h1 : ∫ U, doobMarkovOp E f U ∂(groundStateMeasure E) =
      l2Inner (groundStateMeasure E) 1 (doobMarkovOp E f) := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact (one_mul _).symm
  have h2 : l2Inner (groundStateMeasure E) 1 f =
      ∫ U, f U ∂(groundStateMeasure E) := by
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact one_mul _
  rw [h1, doobMarkovOp_selfAdjoint, doobMarkovOp_one, h2]

/-- `M`-step stationarity of `groundStateMeasure E` under `(doobMarkovOp E)^[M]`:
    `∫ P^[M] f ∂π = ∫ f ∂π`. -/
theorem integral_doobMarkovOp_iterate (E : PrincipalEigenpair S β) (M : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, (doobMarkovOp E)^[M] f U ∂(groundStateMeasure E) =
      ∫ U, f U ∂(groundStateMeasure E) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', integral_doobMarkovOp, ih]

/-- Ground-state expectation `E_π[f] = ∫ f ∂(groundStateMeasure E)`. -/
def doobMean (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) : ℝ :=
  ∫ U, f U ∂(groundStateMeasure E)

/-- Ground-state variance `Var_π(f) = ∫ (f - E_π[f])² ∂(groundStateMeasure E)`. -/
def doobVar (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) : ℝ :=
  ∫ U, (f U - doobMean E f) ^ 2 ∂(groundStateMeasure E)

/-- Exact identification of `⟨ψ₀, ψ₀ * f⟩_{L²(Haar)}` with `doobMean E f`. -/
lemma l2Inner_psi0_mul_eq_doobMean (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) E.ψ0 (E.ψ0 * f) = doobMean E f := by
  have h1 : l2Inner (sliceHaar S) E.ψ0 (E.ψ0 * f) =
      l2Inner (sliceHaar S) (E.ψ0 * 1) (E.ψ0 * f) := by
    congr 1; ext U; exact (mul_one _).symm
  rw [h1, doobUnitary_inner]
  unfold l2Inner doobMean
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  exact one_mul _

/-- `l2NormSq (groundStateMeasure E) (f - doobMean E f • 1) = doobVar E f`. -/
lemma l2NormSq_sub_doobMean_eq_doobVar (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2NormSq (groundStateMeasure E)
      (f - doobMean E f • (1 : BoundedMeasurableObs (SpatialConfig S))) =
      doobVar E f := by
  unfold l2NormSq doobVar
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (f U - doobMean E f * 1) ^ 2 = (f U - doobMean E f) ^ 2
  rw [mul_one]

end DoobIsometry

section SoftObsIsometry

variable {L : ℕ} [NeZero L] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Pointwise Doob factorization of `softObs`:
    `softObs E Z g = E.ψ0 * (compObs Z g - doobMean E (compObs Z g) • 1)`. -/
lemma softObs_eq_psi0_mul_centered (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    softObs E Z g =
      E.ψ0 * (compObs Z g - doobMean E (compObs Z g) • (1 : BoundedMeasurableObs Cfg)) := by
  unfold softObs
  rw [l2Inner_psi0_mul_eq_doobMean]
  ext U
  change E.ψ0 U * g (Z.toFun U) - doobMean E (compObs Z g) * E.ψ0 U =
    E.ψ0 U * (g (Z.toFun U) - doobMean E (compObs Z g) * 1)
  ring

/-- **Exact Haar ↔ Doob 0-Step Isometry:**
    `‖softObs E Z g‖²_{L²(Haar)} = Var_π(g ∘ Z)`. -/
theorem l2NormSq_softObs_eq_doob_var (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    l2NormSq μL (softObs E Z g) = doobVar E (compObs Z g) := by
  rw [softObs_eq_psi0_mul_centered, ← l2Inner_self_eq_l2NormSq, doobUnitary_inner,
    l2Inner_self_eq_l2NormSq, l2NormSq_sub_doobMean_eq_doobVar]

/-- **Exact Haar ↔ Doob `M`-Step Isometry:**
    `‖(T_norm)^[M] (softObs E Z g)‖²_{L²(Haar)} = Var_π(P^[M](g ∘ Z))`. -/
theorem l2NormSq_iterate_softObs_eq_doob_var (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) (M : ℕ) :
    l2NormSq μL ((transferOpNorm E)^[M] (softObs E Z g)) =
      doobVar E ((doobMarkovOp E)^[M] (compObs Z g)) := by
  rw [softObs_eq_psi0_mul_centered, transferOpNorm_iterate_mul_psi0,
    doobMarkovOp_iterate_sub_const, ← l2Inner_self_eq_l2NormSq, doobUnitary_inner,
    l2Inner_self_eq_l2NormSq]
  have hmean : doobMean E ((doobMarkovOp E)^[M] (compObs Z g)) = doobMean E (compObs Z g) :=
    integral_doobMarkovOp_iterate E M (compObs Z g)
  rw [← hmean, l2NormSq_sub_doobMean_eq_doobVar]

/-- **Exact Equivalence of `ZeroModeH2` with Doob Variance Contraction:**
    `ZeroModeH2 E Z τ a θ₀ ↔ ∀ g, Var_π(P^[⌈τ/a⌉₊](g ∘ Z)) ≤ θ₀ · Var_π(g ∘ Z)`. -/
theorem zeroModeH2_iff_doob_var_contraction (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (τ a θ₀ : ℝ) :
    ZeroModeH2 E Z τ a θ₀ ↔
      ∀ g : BoundedMeasurableObs Ω,
        doobVar E ((doobMarkovOp E)^[⌈τ / a⌉₊] (compObs Z g)) ≤
          θ₀ * doobVar E (compObs Z g) := by
  unfold ZeroModeH2
  constructor <;> intro h g
  · simpa only [l2NormSq_iterate_softObs_eq_doob_var, l2NormSq_softObs_eq_doob_var] using h g
  · simpa only [l2NormSq_iterate_softObs_eq_doob_var, l2NormSq_softObs_eq_doob_var] using h g

end SoftObsIsometry

-- ============================================================================
-- Section 2: Exact Coarse-Coordinate Doeblin Minorization Criterion on `π`
-- ============================================================================

section CoarseDoeblin

variable {L : ℕ} [NeZero L] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- **Coarse-Coordinate Doeblin Minorization Criterion on `π = groundStateMeasure E`:**
    At step count `M` and minorization constant `δ ∈ (0, 1]`, for every non-negative bounded
    measurable observable `h : BoundedMeasurableObs Ω` and every slice configuration `U`,
    `δ · E_π[h ∘ Z] ≤ (P^[M] (h ∘ Z)) U`. -/
def CoarseDoeblinMinorization (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧
  ∀ (h : BoundedMeasurableObs Ω), (∀ y, 0 ≤ h y) →
    ∀ U, δ * (∫ V, h (Z.toFun V) ∂(groundStateMeasure E)) ≤
      (doobMarkovOp E)^[M] (compObs Z h) U

/-- Residual linear functional `Q(f)(U) = (P^[M](f ∘ Z)(U) - δ · E_π[f ∘ Z]) / (1 - δ)`
    associated with a coarse Doeblin minorization of parameter `δ < 1`. -/
def doobResidual (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (δ : ℝ)
    (f : BoundedMeasurableObs Ω) (U : Cfg) : ℝ :=
  ((doobMarkovOp E)^[M] (compObs Z f) U - δ * doobMean E (compObs Z f)) / (1 - δ)

/-- **Jensen / Cauchy–Schwarz Lemma for the Residual Positive Unital Functional `Q`:**
    When `CoarseDoeblinMinorization E Z M δ` holds with `δ < 1`, for every bounded measurable
    `f : BoundedMeasurableObs Ω` and every `U : Cfg`,
    `(doobResidual E Z M δ f U)^2 ≤ doobResidual E Z M δ (f * f) U`. -/
theorem doob_residual_jensen_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) {M : ℕ} {δ : ℝ}
    (hMinor : CoarseDoeblinMinorization E Z M δ) (hδ_lt : δ < 1)
    (f : BoundedMeasurableObs Ω) (U : Cfg) :
    (doobResidual E Z M δ f U) ^ 2 ≤ doobResidual E Z M δ (f * f) U := by
  have h1mδ : 0 < 1 - δ := by linarith
  set t : ℝ := doobResidual E Z M δ f U
  -- Construct `h_t(y) = (f y - t)^2 = (f * f) y - (2 * t) * f y + t^2 ≥ 0`.
  let h_t : BoundedMeasurableObs Ω :=
    f * f - (2 * t) • f + (t ^ 2) • (1 : BoundedMeasurableObs Ω)
  have hh_nonneg : ∀ y, 0 ≤ h_t y := fun y => by
    have : h_t y = (f y - t) ^ 2 := by
      change f y * f y - (2 * t) * f y + t ^ 2 * 1 = (f y - t) ^ 2
      ring
    rw [this]
    exact sq_nonneg _
  have hcomp_eq : compObs Z h_t =
      compObs Z (f * f) - (2 * t) • compObs Z f + (t ^ 2) • (1 : BoundedMeasurableObs Cfg) := by
    ext V
    change (f (Z.toFun V) * f (Z.toFun V) - (2 * t) * f (Z.toFun V) + t ^ 2 * 1) =
      (f (Z.toFun V) * f (Z.toFun V) - (2 * t) * f (Z.toFun V) + t ^ 2 * 1)
    rfl
  -- Expand `(doobMarkovOp E)^[M] (compObs Z h_t) U`.
  have hP_ht : (doobMarkovOp E)^[M] (compObs Z h_t) U =
      (doobMarkovOp E)^[M] (compObs Z (f * f)) U -
        (2 * t) * (doobMarkovOp E)^[M] (compObs Z f) U + t ^ 2 := by
    rw [hcomp_eq, doobMarkovOp_iterate_add, doobMarkovOp_iterate_sub,
      doobMarkovOp_iterate_smul, doobMarkovOp_iterate_smul, doobMarkovOp_iterate_one]
    change (doobMarkovOp E)^[M] (compObs Z (f * f)) U -
        (2 * t) * (doobMarkovOp E)^[M] (compObs Z f) U + t ^ 2 * 1 = _
    ring
  -- Expand `doobMean E (compObs Z h_t)`.
  have hM_ht : doobMean E (compObs Z h_t) =
      doobMean E (compObs Z (f * f)) - (2 * t) * doobMean E (compObs Z f) + t ^ 2 := by
    unfold doobMean
    have hfun : (fun V => compObs Z h_t V) =
        fun V => (compObs Z (f * f) V - (2 * t) * compObs Z f V) + t ^ 2 := by
      funext V
      change f (Z.toFun V) * f (Z.toFun V) - (2 * t) * f (Z.toFun V) + t ^ 2 * 1 =
        (f (Z.toFun V) * f (Z.toFun V) - (2 * t) * f (Z.toFun V)) + t ^ 2
      ring
    have i1 : Integrable (fun V => compObs Z (f * f) V) (groundStateMeasure E) :=
      (compObs Z (f * f)).integrable _
    have i2 : Integrable (fun V => compObs Z f V) (groundStateMeasure E) :=
      (compObs Z f).integrable _
    have i12 : Integrable (fun V => compObs Z (f * f) V - (2 * t) * compObs Z f V)
        (groundStateMeasure E) :=
      i1.sub (i2.const_mul (2 * t))
    rw [hfun, integral_add i12 (integrable_const _),
      integral_sub i1 (i2.const_mul (2 * t)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  -- Apply `hMinor` to `h_t ≥ 0` and divide by `1 - δ > 0`.
  have hQ_nonneg : 0 ≤ doobResidual E Z M δ h_t U := by
    unfold doobResidual
    refine div_nonneg ?_ h1mδ.le
    have hle := hMinor.2.2 h_t hh_nonneg U
    change δ * doobMean E (compObs Z h_t) ≤ (doobMarkovOp E)^[M] (compObs Z h_t) U at hle
    linarith
  have hQ_expand : doobResidual E Z M δ h_t U =
      doobResidual E Z M δ (f * f) U - 2 * t * t + t ^ 2 := by
    unfold doobResidual
    rw [hP_ht, hM_ht]
    change (((doobMarkovOp E)^[M] (compObs Z (f * f)) U -
        2 * t * (doobMarkovOp E)^[M] (compObs Z f) U + t ^ 2) -
        δ * (doobMean E (compObs Z (f * f)) - 2 * t * doobMean E (compObs Z f) + t ^ 2)) /
        (1 - δ) =
      ((doobMarkovOp E)^[M] (compObs Z (f * f)) U - δ * doobMean E (compObs Z (f * f))) /
        (1 - δ) -
        2 * t * (((doobMarkovOp E)^[M] (compObs Z f) U - δ * doobMean E (compObs Z f)) /
        (1 - δ)) + t ^ 2
    field_simp [h1mδ.ne']
    ring
  rw [hQ_expand] at hQ_nonneg
  linarith

/-- **Coarse Doeblin Minorization implies `ZeroModeH2` with contraction `(1 - δ)^2`:**
    Covers both `0 < δ < 1` (via `doob_residual_jensen_sq` and stationarity) and `δ = 1`
    (where `P^[M](g ∘ Z)` is identically constant equal to `E_π[g ∘ Z]`, giving variance `0`). -/
theorem zeroModeH2_of_coarse_doeblin_minorization
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {τ a δ : ℝ} (hMinor : CoarseDoeblinMinorization E Z ⌈τ / a⌉₊ δ) :
    ZeroModeH2 E Z τ a ((1 - δ) ^ 2) := by
  rw [zeroModeH2_iff_doob_var_contraction]
  set M : ℕ := ⌈τ / a⌉₊
  intro g
  set μ : ℝ := doobMean E (compObs Z g)
  let f : BoundedMeasurableObs Ω := g - μ • (1 : BoundedMeasurableObs Ω)
  have hcomp_f : compObs Z f = compObs Z g - μ • (1 : BoundedMeasurableObs Cfg) := by
    ext U
    change g (Z.toFun U) - μ * 1 = g (Z.toFun U) - μ * 1
    rfl
  have hmean_f : doobMean E (compObs Z f) = 0 := by
    unfold doobMean
    have hfun : (fun U => compObs Z f U) = fun U => compObs Z g U - μ := by
      funext U; change g (Z.toFun U) - μ * 1 = g (Z.toFun U) - μ; ring
    rw [hfun, integral_sub ((compObs Z g).integrable _) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self μ
  have hvar_g : doobVar E (compObs Z g) = doobMean E (compObs Z (f * f)) := by
    unfold doobVar doobMean
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (g (Z.toFun U) - μ) ^ 2 = (g (Z.toFun U) - μ * 1) * (g (Z.toFun U) - μ * 1)
    ring
  have hvar_Pg : doobVar E ((doobMarkovOp E)^[M] (compObs Z g)) =
      ∫ U, ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 ∂(groundStateMeasure E) := by
    unfold doobVar
    have hmean_Pg : doobMean E ((doobMarkovOp E)^[M] (compObs Z g)) = μ :=
      integral_doobMarkovOp_iterate E M (compObs Z g)
    rw [hmean_Pg, hcomp_f, doobMarkovOp_iterate_sub_const]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change ((doobMarkovOp E)^[M] (compObs Z g) U - μ) ^ 2 =
      ((doobMarkovOp E)^[M] (compObs Z g) U - μ * 1) ^ 2
    rw [mul_one]
  rw [hvar_Pg, hvar_g]
  rcases lt_or_eq_of_le hMinor.2.1 with hδ_lt | hδ_eq
  · -- Case `0 < δ < 1`: pointwise `doob_residual_jensen_sq` integrated against `π`.
    have h1mδ : 0 < 1 - δ := by linarith
    have hpt : ∀ U, ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 ≤
        (1 - δ) * ((doobMarkovOp E)^[M] (compObs Z (f * f)) U -
          δ * doobMean E (compObs Z (f * f))) := by
      intro U
      have hj := doob_residual_jensen_sq E Z hMinor hδ_lt f U
      unfold doobResidual at hj
      rw [hmean_f, mul_zero, sub_zero] at hj
      have hsq : (((doobMarkovOp E)^[M] (compObs Z f) U) / (1 - δ)) ^ 2 =
          ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 / (1 - δ) ^ 2 := div_pow _ _ 2
      rw [hsq] at hj
      have hmul := mul_le_mul_of_nonneg_right hj (sq_nonneg (1 - δ))
      have hne : (1 - δ) ≠ 0 := h1mδ.ne'
      have hL : ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 / (1 - δ) ^ 2 * (1 - δ) ^ 2 =
          ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 := by
        field_simp [hne]
      have hR : (((doobMarkovOp E)^[M] (compObs Z (f * f)) U -
          δ * doobMean E (compObs Z (f * f))) / (1 - δ)) * (1 - δ) ^ 2 =
          (1 - δ) * ((doobMarkovOp E)^[M] (compObs Z (f * f)) U -
            δ * doobMean E (compObs Z (f * f))) := by
        field_simp [hne]
      linarith
    have hint_L : Integrable (fun U => ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2)
        (groundStateMeasure E) :=
      (((doobMarkovOp E)^[M] (compObs Z f)).pow 2).integrable _
    have hint_Pff : Integrable (fun U => (doobMarkovOp E)^[M] (compObs Z (f * f)) U)
        (groundStateMeasure E) :=
      ((doobMarkovOp E)^[M] (compObs Z (f * f))).integrable _
    have hint_R : Integrable (fun U => (1 - δ) *
        ((doobMarkovOp E)^[M] (compObs Z (f * f)) U - δ * doobMean E (compObs Z (f * f))))
        (groundStateMeasure E) :=
      (hint_Pff.sub (integrable_const _)).const_mul (1 - δ)
    calc
      ∫ U, ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 ∂(groundStateMeasure E)
          ≤ ∫ U, (1 - δ) * ((doobMarkovOp E)^[M] (compObs Z (f * f)) U -
              δ * doobMean E (compObs Z (f * f))) ∂(groundStateMeasure E) :=
            integral_mono hint_L hint_R hpt
      _ = (1 - δ) * ((∫ U, (doobMarkovOp E)^[M] (compObs Z (f * f)) U ∂(groundStateMeasure E)) -
            δ * doobMean E (compObs Z (f * f))) := by
            rw [integral_const_mul, integral_sub hint_Pff (integrable_const _),
              integral_const, probReal_univ, one_smul]
      _ = (1 - δ) ^ 2 * doobMean E (compObs Z (f * f)) := by
            rw [integral_doobMarkovOp_iterate E M (compObs Z (f * f))]
            change (1 - δ) * (doobMean E (compObs Z (f * f)) -
              δ * doobMean E (compObs Z (f * f))) = _
            ring
  · -- Case `δ = 1`: `P^[M](f ∘ Z) = 0` everywhere, so variance is `0`.
    subst hδ_eq
    rcases f.nonneg_bound with ⟨Kf, hKf0, hKf⟩
    have hP_zero : ∀ U, (doobMarkovOp E)^[M] (compObs Z f) U = 0 := by
      intro U
      let hPlus : BoundedMeasurableObs Ω := f + Kf • (1 : BoundedMeasurableObs Ω)
      let hMinus : BoundedMeasurableObs Ω := Kf • (1 : BoundedMeasurableObs Ω) - f
      have hhP : ∀ y, 0 ≤ hPlus y := fun y => by
        have h := (abs_le.mp (hKf y)).1
        change 0 ≤ f y + Kf * 1; linarith
      have hhM : ∀ y, 0 ≤ hMinus y := fun y => by
        have h := (abs_le.mp (hKf y)).2
        change 0 ≤ Kf * 1 - f y; linarith
      have hcompP : compObs Z hPlus =
          compObs Z f + Kf • (1 : BoundedMeasurableObs Cfg) := by
        ext V; rfl
      have hcompM : compObs Z hMinus =
          Kf • (1 : BoundedMeasurableObs Cfg) - compObs Z f := by
        ext V; rfl
      have hmeanP : ∫ V, hPlus (Z.toFun V) ∂(groundStateMeasure E) = Kf := by
        have hfun : (fun V => hPlus (Z.toFun V)) = fun V => compObs Z f V + Kf := by
          funext V; change f (Z.toFun V) + Kf * 1 = f (Z.toFun V) + Kf; ring
        rw [hfun, integral_add ((compObs Z f).integrable _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
        change doobMean E (compObs Z f) + Kf = Kf
        rw [hmean_f, zero_add]
      have hmeanM : ∫ V, hMinus (Z.toFun V) ∂(groundStateMeasure E) = Kf := by
        have hfun : (fun V => hMinus (Z.toFun V)) = fun V => Kf - compObs Z f V := by
          funext V; change Kf * 1 - f (Z.toFun V) = Kf - f (Z.toFun V); ring
        rw [hfun, integral_sub (integrable_const _) ((compObs Z f).integrable _),
          integral_const, probReal_univ, one_smul]
        change Kf - doobMean E (compObs Z f) = Kf
        rw [hmean_f, sub_zero]
      have hlbP := hMinor.2.2 hPlus hhP U
      have hlbM := hMinor.2.2 hMinus hhM U
      rw [hmeanP, one_mul, hcompP, doobMarkovOp_iterate_add, doobMarkovOp_iterate_smul,
        doobMarkovOp_iterate_one] at hlbP
      rw [hmeanM, one_mul, hcompM, doobMarkovOp_iterate_sub, doobMarkovOp_iterate_smul,
        doobMarkovOp_iterate_one] at hlbM
      change Kf ≤ (doobMarkovOp E)^[M] (compObs Z f) U + Kf * 1 at hlbP
      change Kf ≤ Kf * 1 - (doobMarkovOp E)^[M] (compObs Z f) U at hlbM
      linarith
    have hzero : ∫ U, ((doobMarkovOp E)^[M] (compObs Z f) U) ^ 2 ∂(groundStateMeasure E) = 0 := by
      simp [hP_zero]
    rw [hzero]
    ring_nf
    exact le_rfl

/-- **Canonical one-step transfer gap from coarse Doeblin minorization + `hH1`:**
    Wires `zeroModeH2_of_coarse_doeblin_minorization` directly into
    `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`. -/
theorem canonical_ptc_of_coarse_doeblin_and_h1
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a a₀ θ δ θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₁ : 0 ≤ θ₁) (hsum : (1 - δ) ^ 2 + θ₁ ≤ θ ^ 2)
    (hMinor : CoarseDoeblinMinorization E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ δ)
    (hH1 : ∀ h ∈ hardSpace E n α,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f :=
  canonical_ptc_of_zeroModeFull_split_discharged E n α hτ ha haa hθ0 hθ1
    (sq_nonneg (1 - δ)) hθ₁ hsum
    (zeroModeH2_of_coarse_doeblin_minorization E (zeroModeCoordFull L n α) hMinor) hH1

end CoarseDoeblin

-- ============================================================================
-- Section 3: Unconditional One-Box Fixed-`(L, β)` Doeblin Contraction
-- ============================================================================

section UnconditionalOneBox

/-- Uniform positive lower bound on `doobKernel E U V` for ANY `β : ℝ` (without `0 ≤ β`),
    with explicit constant `(kernelCMin S |β| / kernelCMax S |β|) ^ 2 ∈ (0, 1]`. -/
theorem doobKernel_ge_ratio_sq_any_beta {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (U V : SpatialConfig S) :
    (kernelCMin S |β| / kernelCMax S |β|) ^ 2 ≤ doobKernel E U V := by
  set cmin := kernelCMin S |β|
  set cmax := kernelCMax S |β|
  have hcmin : 0 < cmin := kernelCMin_pos S |β|
  have hcmax : 0 < cmax := kernelCMax_pos S |β|
  set I1 : ℝ := ∫ W, E.ψ0 W ∂(sliceHaar S)
  have hI1_pos : 0 < I1 := by
    have hle : E.m_ψ ≤ I1 := by
      calc
        E.m_ψ = ∫ _W, E.m_ψ ∂(sliceHaar S) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ I1 := integral_mono (integrable_const _) (E.ψ0.integrable (sliceHaar S)) E.ψ0_lower
    exact lt_of_lt_of_le E.m_ψ_pos hle
  have hI1_sq_le : I1 ^ 2 ≤ 1 := by
    have hcs := integral_mul_sq_le (sliceHaar S) (a := fun _ => (1 : ℝ)) (b := E.ψ0)
      (integrable_const _) ((E.ψ0.pow 2).integrable (sliceHaar S))
      (by simpa using E.ψ0.integrable (sliceHaar S))
    have h1 : (∫ W, (1 : ℝ) * E.ψ0 W ∂(sliceHaar S)) = I1 :=
      integral_congr_ae (Eventually.of_forall fun _ => one_mul _)
    have h2 : (∫ _W, (1 : ℝ) ^ 2 ∂(sliceHaar S)) = 1 := by
      simp [integral_const, probReal_univ]
    rw [h1, h2, one_mul] at hcs
    exact hcs.trans_eq E.norm_sq_eq_one
  have heig_upper : ∀ X, E.r0 * E.ψ0 X ≤ cmax * I1 := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂(sliceHaar S) :=
      (congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 X)
      ((E.ψ0.integrable (sliceHaar S)).const_mul cmax)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).2
        (E.ψ0_pos W).le
  have heig_lower : ∀ X, cmin * I1 ≤ E.r0 * E.ψ0 X := by
    intro X
    have heq : E.r0 * E.ψ0 X = ∫ W, wilsonTransferKernel S β X W * E.ψ0 W ∂(sliceHaar S) :=
      (congrArg (fun h : BoundedMeasurableObs (SpatialConfig S) => h X) E.eigen).symm
    rw [heq, ← integral_const_mul]
    exact integral_mono
      ((E.ψ0.integrable (sliceHaar S)).const_mul cmin)
      (kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 X)
      fun W => mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β X W).1
        (E.ψ0_pos W).le
  have hr0_ge : cmin ≤ E.r0 := by
    have hint : cmin * I1 ≤ E.r0 * I1 := by
      calc
        cmin * I1 = ∫ _X, (cmin * I1) ∂(sliceHaar S) := by
          rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ X, E.r0 * E.ψ0 X ∂(sliceHaar S) :=
          integral_mono (integrable_const _) ((E.ψ0.integrable (sliceHaar S)).const_mul E.r0)
            heig_lower
        _ = E.r0 * I1 := integral_const_mul _ _
    exact le_of_mul_le_mul_right hint hI1_pos
  have hdenom_le : E.r0 * E.ψ0 U * E.ψ0 V ≤ cmax ^ 2 / cmin := by
    have hmul : (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) ≤ (cmax * I1) * (cmax * I1) :=
      mul_le_mul (heig_upper U) (heig_upper V) (mul_pos E.r0_pos (E.ψ0_pos V)).le
        (mul_pos hcmax hI1_pos).le
    have hmul2 : (cmax * I1) * (cmax * I1) ≤ cmax ^ 2 := by
      have : (cmax * I1) * (cmax * I1) = cmax ^ 2 * I1 ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg cmax]
    have hprod_le : (E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V) ≤ cmax ^ 2 := hmul.trans hmul2
    have hdiv : E.r0 * E.ψ0 U * E.ψ0 V =
        ((E.r0 * E.ψ0 U) * (E.r0 * E.ψ0 V)) / E.r0 := by
      field_simp [E.r0_pos.ne']
    rw [hdiv]
    exact div_le_div₀ (sq_nonneg cmax) hprod_le hcmin hr0_ge
  unfold doobKernel
  have hratio : (cmin / cmax) ^ 2 = cmin / (cmax ^ 2 / cmin) := by
    field_simp [hcmin.ne', hcmax.ne']
  rw [hratio]
  exact div_le_div₀ (wilsonTransferKernel_pos S β U V).le
    (wilsonTransferKernel_bounds_abs S β U V).1
    (mul_pos (mul_pos E.r0_pos (E.ψ0_pos U)) (E.ψ0_pos V))
    hdenom_le

/-- **Existence of a uniform one-step Doeblin minorization constant on every finite box:**
    For every `L ≥ 1` (`[NeZero L]`) and every `β : ℝ`, there exists `ε ∈ (0, 1]` such that
    `ε ≤ doobKernel E U V` for all `U, V`.
    Note: this constant is `ε(L, β) = exp(-4 * |β| * (|P| + |E|))`, which decays exponentially
    in `|β| * L^3` and is NOT cutoff-uniform. -/
theorem exists_oneStep_doob_doeblin {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ U V, ε ≤ doobKernel E U V := by
  let S := spatialTorus3D L
  set ε : ℝ := (kernelCMin S |β| / kernelCMax S |β|) ^ 2
  have hcmin_pos : 0 < kernelCMin S |β| := kernelCMin_pos S |β|
  have hcmax_pos : 0 < kernelCMax S |β| := kernelCMax_pos S |β|
  have hcmin_le : kernelCMin S |β| ≤ kernelCMax S |β| := by
    unfold kernelCMin kernelCMax
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ |β| * ((Fintype.card S.Plaq : ℝ) + (Fintype.card S.Edge : ℝ)) := by
      positivity
    linarith
  have hratio_pos : 0 < kernelCMin S |β| / kernelCMax S |β| := div_pos hcmin_pos hcmax_pos
  have hratio_le : kernelCMin S |β| / kernelCMax S |β| ≤ 1 :=
    (div_le_one hcmax_pos).mpr hcmin_le
  refine ⟨ε, sq_pos_of_pos hratio_pos, ?_, fun U V => doobKernel_ge_ratio_sq_any_beta E U V⟩
  nlinarith

/-- **One-step kernel lower bound implies `M`-step coarse Doeblin minorization for every `M ≥ 1`:**
    If `ε ∈ (0, 1]` satisfies `ε ≤ doobKernel E U V` for all `U, V`, then
    `CoarseDoeblinMinorization E Z M ε` holds for every `M ≥ 1` and every `Z : ZeroModeCoord L Ω`. -/
theorem oneStep_doob_minorization_of_kernel_lb {L : ℕ} [NeZero L] {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlb : ∀ U V, ε ≤ doobKernel E U V) :
    CoarseDoeblinMinorization E Z M ε := by
  refine ⟨hε0, hε1, fun h hh U => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  set F : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
    (doobMarkovOp E)^[m] (compObs Z h)
  have hF_nonneg : ∀ V, 0 ≤ F V := doobMarkovOp_iterate_nonneg E m (fun V => hh (Z.toFun V))
  rw [Function.iterate_succ_apply']
  have hker : doobMarkovOp E F U =
      ∫ V, doobKernel E U V * F V ∂(groundStateMeasure E) := by
    have := congrArg (fun k : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) => k U)
      (doobMarkovOp_eq_kernelOp E F)
    exact this
  rw [hker]
  have hint_L : Integrable (fun V => ε * F V) (groundStateMeasure E) :=
    (F.integrable _).const_mul ε
  have hint_R : Integrable (fun V => doobKernel E U V * F V) (groundStateMeasure E) :=
    kernelOp_integrable_right (groundStateMeasure E) (doobKernelBM E) F U
  have hstep : ε * (∫ V, F V ∂(groundStateMeasure E)) ≤
      ∫ V, doobKernel E U V * F V ∂(groundStateMeasure E) := by
    rw [← integral_const_mul]
    exact integral_mono hint_L hint_R fun V =>
      mul_le_mul_of_nonneg_right (hlb U V) (hF_nonneg V)
  have hstat : ∫ V, F V ∂(groundStateMeasure E) =
      ∫ V, h (Z.toFun V) ∂(groundStateMeasure E) :=
    integral_doobMarkovOp_iterate E m (compObs Z h)
  rwa [hstat] at hstep

/-- **Unconditional One-Box Fixed-`(L, β)` `ZeroModeH2`:**
    On any fixed finite box `(L, β)` and any `τ > 0, a > 0`, there exists `δ ∈ (0, 1]` such that
    `ZeroModeH2 E (zeroModeCoordFull L n α) τ a ((1 - δ)^2)` holds unconditionally.
    **Explicit caveat:** `δ` depends exponentially on `|β| * L^3` and collapses as `a → 0`,
    so this does NOT establish a cutoff-uniform H2 bound or a continuum mass gap. -/
theorem oneBox_zeroModeH2_unconditional {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ZeroModeH2 E (zeroModeCoordFull L n α) τ a ((1 - δ) ^ 2) := by
  obtain ⟨ε, hε0, hε1, hlb⟩ := exists_oneStep_doob_doeblin E
  have hM : 1 ≤ ⌈τ / a⌉₊ := Nat.ceil_pos.mpr (div_pos hτ ha)
  have hMinor := oneStep_doob_minorization_of_kernel_lb E (zeroModeCoordFull L n α) hM hε0 hε1 hlb
  exact ⟨ε, hε0, hε1, zeroModeH2_of_coarse_doeblin_minorization E (zeroModeCoordFull L n α) hMinor⟩

end UnconditionalOneBox

-- ============================================================================
-- Section 4: Sharp Separations & Obstructions
--            (Coordinate Rescaling, Non-Collapse, Finite Test Families)
-- ============================================================================

section Separations

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Post-composition of a `ZeroModeCoord` with a measurable equivalence `e : Ω ≃ᵐ Ω'`
    (e.g. scalar or componentwise rescaling of `(Z, Y)`). -/
def rescaleCoord {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (Z : ZeroModeCoord L Ω) (e : Ω ≃ᵐ Ω') : ZeroModeCoord L Ω' where
  toFun U := e (Z.toFun U)
  measurable := e.measurable.comp Z.measurable
  gauge_inv g U := by rw [Z.gauge_inv]
  centre_even i c U := by rw [Z.centre_even]

/-- **Coordinate-Rescaling Invariance of `ZeroModeH2`:**
    Post-composing `Z` with any measurable equivalence `e : Ω ≃ᵐ Ω'` leaves `ZeroModeH2`
    unchanged. In particular, normalization or rescaling of `(Z, Y)` cannot create or destroy
    `ZeroModeH2`. -/
theorem zeroModeH2_iff_comp_equiv {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (e : Ω ≃ᵐ Ω') (τ a θ₀ : ℝ) :
    ZeroModeH2 E (rescaleCoord Z e) τ a θ₀ ↔ ZeroModeH2 E Z τ a θ₀ := by
  unfold ZeroModeH2
  constructor
  · intro h g
    let g' : BoundedMeasurableObs Ω' :=
      { toFun := fun y' => g (e.symm y')
        measurable' := g.measurable'.comp e.symm.measurable
        bounded' := by
          rcases g.bounded' with ⟨K, hK⟩
          exact ⟨K, fun y' => hK (e.symm y')⟩ }
    have hcomp : compObs (rescaleCoord Z e) g' = compObs Z g := by
      ext U
      change g (e.symm (e (Z.toFun U))) = g (Z.toFun U)
      rw [e.symm_apply_apply]
    have hsoft : softObs E (rescaleCoord Z e) g' = softObs E Z g := by
      unfold softObs
      rw [hcomp]
    simpa only [hsoft] using h g'
  · intro h g'
    let g : BoundedMeasurableObs Ω :=
      { toFun := fun y => g' (e y)
        measurable' := g'.measurable'.comp e.measurable
        bounded' := by
          rcases g'.bounded' with ⟨K, hK⟩
          exact ⟨K, fun y => hK (e y)⟩ }
    have hcomp : compObs Z g = compObs (rescaleCoord Z e) g' := by
      ext U
      rfl
    have hsoft : softObs E Z g = softObs E (rescaleCoord Z e) g' := by
      unfold softObs
      rw [hcomp]
    simpa only [hsoft] using h g

/-- Constant zero-mode coordinate `U ↦ y₀`. -/
def constCoord {Ω : Type} [MeasurableSpace Ω] (y₀ : Ω) : ZeroModeCoord L Ω where
  toFun _ := y₀
  measurable := measurable_const
  gauge_inv _ _ := rfl
  centre_even _ _ _ := rfl

/-- Every observable of a constant coordinate has zero Doob variance. -/
theorem doobVar_constCoord_eq_zero {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (y₀ : Ω) (g : BoundedMeasurableObs Ω) :
    doobVar E (compObs (constCoord (L := L) y₀) g) = 0 := by
  unfold doobVar doobMean
  have hmean : ∫ U, compObs (constCoord (L := L) y₀) g U ∂(groundStateMeasure E) = g y₀ := by
    change ∫ _U, g y₀ ∂(groundStateMeasure E) = g y₀
    rw [integral_const, probReal_univ, one_smul]
  rw [hmean]
  have hfun : (fun U => (compObs (constCoord (L := L) y₀) g U - g y₀) ^ 2) = fun _ => (0 : ℝ) := by
    funext U; change (g y₀ - g y₀) ^ 2 = 0; ring
  rw [hfun, integral_zero]

/-- **Non-Collapse vs. Gap Separation:**
    A completely collapsed (constant) coordinate `constCoord y₀` satisfies `ZeroModeH2` with
    contraction constant `θ₀ = 0` vacuously for every `E, τ, a`, while `doobVar = 0` for all `g`.
    Hence `ZeroModeH2` does NOT imply non-collapse (`H_V`); non-collapse must be established
    independently. -/
theorem zeroModeH2_constCoord_trivial {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (y₀ : Ω) (τ a : ℝ) :
    ZeroModeH2 E (constCoord (L := L) y₀) τ a 0 ∧
      ∀ g : BoundedMeasurableObs Ω, doobVar E (compObs (constCoord (L := L) y₀) g) = 0 := by
  refine ⟨?_, fun g => doobVar_constCoord_eq_zero E y₀ g⟩
  rw [zeroModeH2_iff_doob_var_contraction]
  intro g
  rw [doobVar_constCoord_eq_zero, mul_zero]
  have hconst : compObs (constCoord (L := L) y₀) g =
      (g y₀) • (1 : BoundedMeasurableObs Cfg) := by
    ext U
    change g y₀ = g y₀ * 1
    rw [mul_one]
  rw [hconst, doobMarkovOp_iterate_smul, doobMarkovOp_iterate_one]
  unfold doobVar doobMean
  have hmean : ∫ U, ((g y₀) • (1 : BoundedMeasurableObs Cfg)) U ∂(groundStateMeasure E) = g y₀ := by
    change ∫ _U, g y₀ * 1 ∂(groundStateMeasure E) = g y₀
    rw [mul_one, integral_const, probReal_univ, one_smul]
  rw [hmean]
  have hzero : ∫ U, (((g y₀) • (1 : BoundedMeasurableObs Cfg)) U - g y₀) ^ 2
      ∂(groundStateMeasure E) = 0 := by
    have hfun : (fun U => (((g y₀) • (1 : BoundedMeasurableObs Cfg)) U - g y₀) ^ 2) =
        fun _ => (0 : ℝ) := by
      funext U
      change (g y₀ * 1 - g y₀) ^ 2 = 0
      ring
    rw [hfun, integral_zero]
  rw [hzero]

-- ----------------------------------------------------------------------------
-- Concrete 3-state reversible Markov chain: Finite-Test-Family Obstruction
-- ----------------------------------------------------------------------------

/-- Uniform expectation on `Fin 3`. -/
def unifExpect3 (g : Fin 3 → ℝ) : ℝ :=
  (g 0 + g 1 + g 2) / 3

/-- Uniform variance on `Fin 3`. -/
def unifVar3 (g : Fin 3 → ℝ) : ℝ :=
  ((g 0 - unifExpect3 g) ^ 2 + (g 1 - unifExpect3 g) ^ 2 + (g 2 - unifExpect3 g) ^ 2) / 3

/-- Concrete 3-state block-averaging Markov operator `P3`: fixes state `0` and uniformly mixes
    `{1, 2}`. -/
def P3 (g : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => g 0
  | 1 => (g 1 + g 2) / 2
  | 2 => (g 1 + g 2) / 2

lemma P3_stochastic : P3 (fun _ => 1) = fun _ => 1 := by
  funext i; fin_cases i <;> norm_num [P3]

lemma P3_nonneg {g : Fin 3 → ℝ} (hg : ∀ i, 0 ≤ g i) : ∀ i, 0 ≤ P3 g i := by
  intro i; fin_cases i <;> dsimp [P3] <;> linarith [hg 0, hg 1, hg 2]

lemma P3_reversible (f g : Fin 3 → ℝ) :
    unifExpect3 (fun i => f i * P3 g i) = unifExpect3 (fun i => P3 f i * g i) := by
  unfold unifExpect3 P3
  ring

lemma P3_stationary (g : Fin 3 → ℝ) : unifExpect3 (P3 g) = unifExpect3 g := by
  unfold unifExpect3 P3
  ring

/-- Linear test observable `g_lin : Fin 3 → ℝ` taking values `0, 1, -1`. -/
def gLin3 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => -1

/-- Bounded measurable indicator `g_ind : Fin 3 → ℝ` of state `0`. -/
def gInd3 : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- **Finite-Test-Family Obstruction:**
    On the concrete reversible 3-state Markov chain `(Fin 3, unifExpect3, P3)`:
    - `gLin3` has positive variance `2/3` and contracts to EXACT variance `0` in one step
      (`P3 gLin3 = 0`, `unifVar3 (P3 gLin3) = 0`),
    - YET the bounded measurable indicator `gInd3` is invariant (`P3 gInd3 = gInd3`) with
      positive variance `2/9`, so `θ₀ * unifVar3 gInd3 < unifVar3 (P3 gInd3)` for EVERY `θ₀ < 1`.
    Hence exact contraction on a finite family of linear coordinate observables does NOT imply
    `ZeroModeH2` over all bounded measurable functions `g`. -/
theorem finite_test_contraction_does_not_imply_all_obs_contraction :
    (P3 (fun _ => 1) = fun _ => 1) ∧
    (∀ f g, unifExpect3 (fun i => f i * P3 g i) = unifExpect3 (fun i => P3 f i * g i)) ∧
    (unifVar3 gLin3 = 2 / 3) ∧
    (unifVar3 (P3 gLin3) = 0) ∧
    (unifVar3 gInd3 = 2 / 9) ∧
    (unifVar3 (P3 gInd3) = unifVar3 gInd3) ∧
    (∀ θ₀ : ℝ, θ₀ < 1 → ¬ (unifVar3 (P3 gInd3) ≤ θ₀ * unifVar3 gInd3)) := by
  have hlin_var : unifVar3 gLin3 = 2 / 3 := by
    unfold unifVar3 unifExpect3 gLin3; norm_num
  have hlin_P : unifVar3 (P3 gLin3) = 0 := by
    unfold unifVar3 unifExpect3 P3 gLin3; norm_num
  have hind_var : unifVar3 gInd3 = 2 / 9 := by
    unfold unifVar3 unifExpect3 gInd3; norm_num
  have hind_P : unifVar3 (P3 gInd3) = unifVar3 gInd3 := by
    unfold unifVar3 unifExpect3 P3 gInd3; norm_num
  refine ⟨P3_stochastic, P3_reversible, hlin_var, hlin_P, hind_var, hind_P, ?_⟩
  intro θ₀ hθ₀ hle
  rw [hind_P, hind_var] at hle
  linarith

end Separations

end

/-! ## Axiom audit -/

#print axioms transferOpNorm_iterate_mul_psi0
#print axioms doobMarkovOp_iterate_one
#print axioms doobMarkovOp_iterate_nonneg
#print axioms doobMarkovOp_iterate_sub_const
#print axioms integral_doobMarkovOp_iterate
#print axioms l2NormSq_softObs_eq_doob_var
#print axioms l2NormSq_iterate_softObs_eq_doob_var
#print axioms zeroModeH2_iff_doob_var_contraction
#print axioms doob_residual_jensen_sq
#print axioms zeroModeH2_of_coarse_doeblin_minorization
#print axioms canonical_ptc_of_coarse_doeblin_and_h1
#print axioms exists_oneStep_doob_doeblin
#print axioms oneStep_doob_minorization_of_kernel_lb
#print axioms oneBox_zeroModeH2_unconditional
#print axioms zeroModeH2_iff_comp_equiv
#print axioms zeroModeH2_constCoord_trivial
#print axioms finite_test_contraction_does_not_imply_all_obs_contraction

end MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
