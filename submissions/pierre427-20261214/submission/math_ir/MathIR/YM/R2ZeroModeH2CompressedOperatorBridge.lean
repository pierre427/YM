/-
  MathIR/YM/R2ZeroModeH2CompressedOperatorBridge.lean
  ---------------------------------------------------
  Bridge round 2, P1 H2 compressed-operator & perturbation bridge, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Establishes three structural results for the zero-mode contraction hypothesis `ZeroModeH2`
  on the canonical temporal-gauge `SU(2)` transfer operator `transferOpNorm E` and its
  Doob `h`-transformed Markov operator `doobMarkovOp E` on `groundStateMeasure E`:

  1. **Exact Centred Compression `J* P^(2M) J` on the Pushforward `ν = Measure.map Z π`:**
     * `doobMarkovOp_iterate_selfAdjoint`: `M`-step self-adjointness of `(doobMarkovOp E)^[M]`
       with respect to `groundStateMeasure E`.
     * `doobMean_compObs_eq_pushforward`, `doobVar_compObs_eq_pushforwardVar`, and
       `doobVar_iterate_eq_compressed_2M`: exact identification of `doobMean`, `doobVar`, and
       `doobVar E ((doobMarkovOp E)^[M] (compObs Z g))` with the centred `2M`-step pairing
       `∫ U, gCent (Z U) * P^[2M] (gCent ∘ Z) U ∂π`.
     * `compressedOp2M` (constructed via `R2ZeroModeSplitDischarge.exists_bounded_condExp_rep`),
       `compressedOp2M_spec`, `compressedOp2M_quad_eq_doobVar`, and the exact equivalence
       `zeroModeH2_iff_compressed_2M_form`: `ZeroModeH2 E Z τ a θ₀` holds if and only if
       `∫ y, (g y - c) * compressedOp2M E Z ⌈τ/a⌉₊ (g - c • 1) y ∂ν ≤ θ₀ * pushforwardVar E Z g`
       for every `g : BoundedMeasurableObs Ω`.
     * `compressed_2M_not_semigroup_in_general`: concrete 3-state reversible Markov chain on
       `Fin 3` with uniform stationary measure and 2-state projection `Z : Fin 3 → Fin 2`
       (`0, 1 ↦ 0`, `2 ↦ 1`) proving `J* P^2 J g ≠ (J* P J)^2 g` and strict inequality of
       their quadratic forms (`1/8 < 1/2`), showing that the 1-step projected operator does
       not form a semigroup and does not characterize `ZeroModeH2`.

  2. **Quantitative Operator-Norm, Dominated-Kernel, and Pullback-`L²` Perturbation Estimates:**
     * **2A (`zeroModeH2_of_compressed_form_perturbation` and
       `canonical_ptc_of_compressed_form_perturbation_and_h1`):** if the centred `2M`-step
       compressed quadratic form differs from a `θ_ref`-contractive reference form `Q_ref`
       by at most `ε * pushforwardVar E Z g`, then `ZeroModeH2 E Z τ a (θ_ref + ε)` holds,
       wiring directly into `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`.
     * **2B (`dominated_kernel_schur_perturbation_bound` and
       `zeroModeH2_of_dominated_kernel_perturbation`):** on any probability space `(Ω, ν)`,
       any symmetric bounded measurable kernel difference `Δ` with uniform `L¹`-row-sum bound
       `∫ |Δ x y| ∂ν ≤ ε` satisfies `|∫∫ f x * Δ x y * f y ∂ν ∂ν| ≤ ε * ∫ f^2 ∂ν`, yielding
       `ZeroModeH2 E Z τ a (θ_ref + ε)` whenever the compressed-form remainder is represented
       by such a kernel.
     * **2C (`zeroModeH2_of_pullback_L2_transfer`):** given `Z, Z_ref : ZeroModeCoord L Ω` on
       the same slice law `π = groundStateMeasure E`, if `ZeroModeH2 E Z_ref τ a θ_ref`
       (`0 ≤ θ_ref`) and `doobVar E (compObs Z g - compObs Z_ref g) ≤ η^2 * doobVar E (compObs Z g)`
       uniformly in `g` (`0 ≤ η`), then
       `ZeroModeH2 E Z τ a ((Real.sqrt θ_ref * (1 + η) + η)^2)`.

  3. **Sharp Strong/Weak-Convergence Counterexample (`strong_operator_convergence_does_not_transfer_gap`):**
     On `Icc (0 : ℝ) 1` with `μ = volume.restrict (Icc 0 1)`, the explicit reversible stationary
     Markov operators `P_n` (freezing `[0, ε_n]` and uniformly mixing `(ε_n, 1]` with
     `ε_n = 1 / (n + 2)`) converge strongly in `L²(μ)` (hence also weakly) to the exact
     rank-1 gap-1 (`θ_* = 0`) projection `P_star`, yet every `P_n` fixes the indicator of
     `[0, ε_n]` with positive variance `ε_n (1 - ε_n) > 0` and therefore has no spectral gap
     `θ < 1`. This proves that operator-norm (or uniform variance-relative) control, rather than
     fixed-observable strong/weak convergence, is necessary to transfer a spectral gap from a
     limiting operator.

  classification: derived_lemma; Category C/D structural reduction, quantitative perturbation
  bounds, and sharp counterexample separations.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove cutoff-uniform `ZeroModeH2` as `a → 0⁺` or `L → ∞` at any coupling.
  - Does NOT construct a specific reference operator `Q_ref` or prove that the lattice
    compressed operator `compressedOp2M E (zeroModeCoordFull L n α) ⌈τ/a⌉₊` is close in
    operator norm (or Schur kernel norm, or uniform pullback `L²`) to a continuum Lüscher /
    van Baal effective operator.
  - Does NOT prove the hard-mode contraction `hH1` on `hardSpace E n α` at any coupling.
  - Does NOT establish non-collapse (`H_V`) of any zero-mode coordinate.
  - Does NOT construct a continuum limit or prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2CoarseTransitionBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2CompressedOperatorBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge

noncomputable section

-- ============================================================================
-- Section 1: Exact Centred Compression `J* P^(2M) J` on the Pushforward `ν`
-- ============================================================================

section CompressedOperator

variable {S : SpatialSlice} {β : ℝ}

/-- `M`-step self-adjointness of `(doobMarkovOp E)^[M]` with respect to `groundStateMeasure E`. -/
theorem doobMarkovOp_iterate_selfAdjoint (E : PrincipalEigenpair S β) (M : ℕ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ U, f U * (doobMarkovOp E)^[M] g U ∂(groundStateMeasure E) =
      ∫ U, (doobMarkovOp E)^[M] f U * g U ∂(groundStateMeasure E) := by
  induction M generalizing f g with
  | zero => rfl
  | succ m ih =>
    have hstep :
        ∫ U, f U * (doobMarkovOp E)^[m + 1] g U ∂(groundStateMeasure E) =
          ∫ U, doobMarkovOp E f U * (doobMarkovOp E)^[m] g U ∂(groundStateMeasure E) := by
      rw [Function.iterate_succ_apply']
      exact doobMarkovOp_selfAdjoint E f ((doobMarkovOp E)^[m] g)
    rw [hstep, ih (doobMarkovOp E f) g, ← Function.iterate_succ_apply]

end CompressedOperator

section PushforwardCompression

variable {L : ℕ} [NeZero L] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Variance of `g : BoundedMeasurableObs Ω` under the pushforward measure
    `ν = Measure.map Z.toFun (groundStateMeasure E)`. -/
def pushforwardVar (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) : ℝ :=
  let ν := Measure.map Z.toFun (groundStateMeasure E)
  ∫ y, (g y - ∫ z, g z ∂ν) ^ 2 ∂ν

/-- Exact pushforward identity for `doobMean`:
    `doobMean E (compObs Z g) = ∫ y, g y ∂(Measure.map Z.toFun (groundStateMeasure E))`. -/
theorem doobMean_compObs_eq_pushforward (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    doobMean E (compObs Z g) =
      ∫ y, g y ∂(Measure.map Z.toFun (groundStateMeasure E)) := by
  unfold doobMean
  exact (integral_map Z.measurable.aemeasurable g.measurable'.aestronglyMeasurable).symm

/-- Exact pushforward identity for `doobVar`:
    `doobVar E (compObs Z g) = pushforwardVar E Z g`. -/
theorem doobVar_compObs_eq_pushforwardVar (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    doobVar E (compObs Z g) = pushforwardVar E Z g := by
  unfold doobVar pushforwardVar
  rw [doobMean_compObs_eq_pushforward]
  set ν := Measure.map Z.toFun (groundStateMeasure E)
  set c := ∫ z, g z ∂ν
  have hmeas : Measurable (fun y : Ω => (g y - c) ^ 2) :=
    (g.measurable'.sub measurable_const).pow_const 2
  exact (integral_map Z.measurable.aemeasurable hmeas.aestronglyMeasurable).symm

/-- Exact centred `2M`-step representation of `doobVar E ((doobMarkovOp E)^[M] (compObs Z g))`:
    `Var_π(P^[M](g ∘ Z)) = ∫ U, gCent (Z U) * P^[2M] (gCent ∘ Z) U ∂π`. -/
theorem doobVar_iterate_eq_compressed_2M (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) (M : ℕ) :
    let π := groundStateMeasure E
    let ν := Measure.map Z.toFun π
    let c := ∫ y, g y ∂ν
    let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
    doobVar E ((doobMarkovOp E)^[M] (compObs Z g)) =
      ∫ U, gCent (Z.toFun U) * (doobMarkovOp E)^[2 * M] (compObs Z gCent) U ∂π := by
  intro π ν c gCent
  have hc : doobMean E (compObs Z g) = c := doobMean_compObs_eq_pushforward E Z g
  have hmean_M : doobMean E ((doobMarkovOp E)^[M] (compObs Z g)) = c := by
    unfold doobMean
    rw [integral_doobMarkovOp_iterate E M (compObs Z g)]
    exact hc
  have hcomp_cent : compObs Z gCent = compObs Z g - c • (1 : BoundedMeasurableObs Cfg) := by
    ext U; rfl
  have hP_cent : (doobMarkovOp E)^[M] (compObs Z gCent) =
      (doobMarkovOp E)^[M] (compObs Z g) - c • (1 : BoundedMeasurableObs Cfg) := by
    rw [hcomp_cent, doobMarkovOp_iterate_sub_const]
  have hvar_eq : doobVar E ((doobMarkovOp E)^[M] (compObs Z g)) =
      ∫ U, (doobMarkovOp E)^[M] (compObs Z gCent) U *
        (doobMarkovOp E)^[M] (compObs Z gCent) U ∂π := by
    unfold doobVar
    rw [hmean_M]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    rw [hP_cent]
    change ((doobMarkovOp E)^[M] (compObs Z g) U - c) ^ 2 =
      ((doobMarkovOp E)^[M] (compObs Z g) U - c * 1) *
        ((doobMarkovOp E)^[M] (compObs Z g) U - c * 1)
    ring
  rw [hvar_eq, ← doobMarkovOp_iterate_selfAdjoint E M (compObs Z gCent)
    ((doobMarkovOp E)^[M] (compObs Z gCent))]
  have h2M : (doobMarkovOp E)^[M] ((doobMarkovOp E)^[M] (compObs Z gCent)) =
      (doobMarkovOp E)^[2 * M] (compObs Z gCent) := by
    rw [← Function.iterate_add_apply, two_mul]
  rw [h2M]
  rfl

/-- Bounded measurable representative `J* (P^(2M) (J g))` on `(Ω, ν)` constructed via
    `R2ZeroModeSplitDischarge.exists_bounded_condExp_rep`. -/
def compressedOp2M (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) :
    BoundedMeasurableObs Ω :=
  Classical.choose
    (exists_bounded_condExp_rep (groundStateMeasure E) Z.measurable
      ((doobMarkovOp E)^[2 * M] (compObs Z g)))

/-- Exact weak pairing defining `compressedOp2M E Z M g` on the pushforward measure
    `ν = Measure.map Z.toFun (groundStateMeasure E)`. -/
theorem compressedOp2M_spec (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g φ : BoundedMeasurableObs Ω) :
    ∫ y, φ y * compressedOp2M E Z M g y ∂(Measure.map Z.toFun (groundStateMeasure E)) =
      ∫ U, φ (Z.toFun U) * (doobMarkovOp E)^[2 * M] (compObs Z g) U ∂(groundStateMeasure E) := by
  have hspec :=
    Classical.choose_spec
      (exists_bounded_condExp_rep (groundStateMeasure E) Z.measurable
        ((doobMarkovOp E)^[2 * M] (compObs Z g))) φ
  rw [← hspec]
  exact integral_map Z.measurable.aemeasurable
    (φ.measurable'.mul (compressedOp2M E Z M g).measurable').aestronglyMeasurable

/-- Exact quadratic-form identity on `(Ω, ν)`:
    `⟨gCent, J* P^(2M) J gCent⟩_{L²(ν)} = Var_π(P^[M](g ∘ Z))`. -/
theorem compressedOp2M_quad_eq_doobVar (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (M : ℕ) (g : BoundedMeasurableObs Ω) :
    let ν := Measure.map Z.toFun (groundStateMeasure E)
    let c := ∫ z, g z ∂ν
    let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
    ∫ y, gCent y * compressedOp2M E Z M gCent y ∂ν =
      doobVar E ((doobMarkovOp E)^[M] (compObs Z g)) := by
  intro ν c gCent
  rw [compressedOp2M_spec E Z M gCent gCent]
  exact (doobVar_iterate_eq_compressed_2M E Z g M).symm

/-- **Exact Equivalence of `ZeroModeH2` with the Centred `2M`-Step Compressed Form on `(Ω, ν)`:**
    `ZeroModeH2 E Z τ a θ₀` holds if and only if for every `g : BoundedMeasurableObs Ω`,
    `∫ y, (g y - c) * (J* P^(2M) J (g - c • 1)) y ∂ν ≤ θ₀ * pushforwardVar E Z g`. -/
theorem zeroModeH2_iff_compressed_2M_form (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z : ZeroModeCoord L Ω) (τ a θ₀ : ℝ) :
    ZeroModeH2 E Z τ a θ₀ ↔
      ∀ g : BoundedMeasurableObs Ω,
        let ν := Measure.map Z.toFun (groundStateMeasure E)
        let c := ∫ z, g z ∂ν
        ∫ y, (g y - c) *
            compressedOp2M E Z ⌈τ / a⌉₊ (g - c • (1 : BoundedMeasurableObs Ω)) y ∂ν ≤
          θ₀ * pushforwardVar E Z g := by
  rw [zeroModeH2_iff_doob_var_contraction]
  constructor <;> intro h g
  · dsimp only
    set ν := Measure.map Z.toFun (groundStateMeasure E)
    set c := ∫ z, g z ∂ν
    let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
    have hrew : (∫ y, (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν) =
        ∫ y, gCent y * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y =
        (g y - c * 1) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y
      rw [mul_one]
    rw [hrew, compressedOp2M_quad_eq_doobVar, ← doobVar_compObs_eq_pushforwardVar]
    exact h g
  · have hg := h g
    dsimp only at hg
    set ν := Measure.map Z.toFun (groundStateMeasure E)
    set c := ∫ z, g z ∂ν
    let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
    have hrew : (∫ y, (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν) =
        ∫ y, gCent y * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y =
        (g y - c * 1) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y
      rw [mul_one]
    rw [hrew, compressedOp2M_quad_eq_doobVar, ← doobVar_compObs_eq_pushforwardVar] at hg
    exact hg

end PushforwardCompression

-- ----------------------------------------------------------------------------
-- Concrete 3-state reversible chain: Non-Markovianity of Projected Processes
-- ----------------------------------------------------------------------------

section NonMarkovianProjection

/-- Concrete 3-state reversible Markov operator `P` on `Fin 3` with transition matrix
    `[[1/2, 1/2, 0], [1/2, 0, 1/2], [0, 1/2, 1/2]]` and uniform stationary measure. -/
def nonMarkovP (f : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => (f 0 + f 1) / 2
  | 1 => (f 0 + f 2) / 2
  | 2 => (f 1 + f 2) / 2

/-- Coarse 2-state projection `Z : Fin 3 → Fin 2` mapping `0, 1 ↦ 0` and `2 ↦ 1`. -/
def nonMarkovZ : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Pullback `J g = g ∘ Z : Fin 3 → ℝ`. -/
def nonMarkovJ (g : Fin 2 → ℝ) : Fin 3 → ℝ := fun i => g (nonMarkovZ i)

/-- Conditional expectation adjoint `J* f : Fin 2 → ℝ` with respect to the uniform measure on
    `Fin 3` and its pushforward `ν = (2/3, 1/3)` on `Fin 2`. -/
def nonMarkovJAdj (f : Fin 3 → ℝ) : Fin 2 → ℝ
  | 0 => (f 0 + f 1) / 2
  | 1 => f 2

/-- Pushforward expectation on `Fin 2` under `ν = (2/3, 1/3)`. -/
def nonMarkovExpect2 (g : Fin 2 → ℝ) : ℝ :=
  (2 / 3) * g 0 + (1 / 3) * g 1

/-- Centred test observable `g = (1, -2)` on `Fin 2` (mean `0`, variance `2` under `ν`). -/
def nonMarkovTestG : Fin 2 → ℝ
  | 0 => 1
  | 1 => -2

/-- One-step compressed operator `K₁ = J* P J` on `Fin 2`. -/
def nonMarkovK1 (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  nonMarkovJAdj (nonMarkovP (nonMarkovJ g))

/-- Two-step compressed operator `K₂ = J* P² J` on `Fin 2`. -/
def nonMarkovK2 (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  nonMarkovJAdj (nonMarkovP (nonMarkovP (nonMarkovJ g)))

/-- **Non-Markovianity of Projected Processes:**
    On the concrete 3-state reversible Markov chain `nonMarkovP` with uniform stationary measure
    and 2-state coarse projection `nonMarkovZ`:
    - `nonMarkovP` is stochastic (`P 1 = 1`) and reversible under the uniform measure on `Fin 3`,
    - `nonMarkovJAdj` is the exact `L²` adjoint of `nonMarkovJ` (`E_ν[h * J* f] = E_π[(J h) * f]`),
    - `nonMarkovTestG` is centred under `ν` (`E_ν[g] = 0`) with `E_ν[g²] = 2`,
    - YET `(J* P² J) g ≠ ((J* P J)²) g`, and their quadratic forms strictly disagree:
      `E_ν[g * (J* P J)² g] = 1/8 < 1/2 = E_ν[g * (J* P² J) g]`.
    Hence the 1-step projected operator `J* P J` does NOT form a semigroup and does NOT
    characterize `ZeroModeH2`. -/
theorem compressed_2M_not_semigroup_in_general :
    (nonMarkovP (fun _ => 1) = fun _ => 1) ∧
    (∀ f g, unifExpect3 (fun i => f i * nonMarkovP g i) =
      unifExpect3 (fun i => nonMarkovP f i * g i)) ∧
    (∀ h f, nonMarkovExpect2 (fun y => h y * nonMarkovJAdj f y) =
      unifExpect3 (fun i => nonMarkovJ h i * f i)) ∧
    (nonMarkovExpect2 nonMarkovTestG = 0) ∧
    (nonMarkovExpect2 (fun y => nonMarkovTestG y ^ 2) = 2) ∧
    (nonMarkovK2 nonMarkovTestG ≠ nonMarkovK1 (nonMarkovK1 nonMarkovTestG)) ∧
    (nonMarkovExpect2 (fun y => nonMarkovTestG y * nonMarkovK1 (nonMarkovK1 nonMarkovTestG) y) =
      1 / 8) ∧
    (nonMarkovExpect2 (fun y => nonMarkovTestG y * nonMarkovK2 nonMarkovTestG y) = 1 / 2) ∧
    (nonMarkovExpect2 (fun y => nonMarkovTestG y * nonMarkovK1 (nonMarkovK1 nonMarkovTestG) y) <
      nonMarkovExpect2 (fun y => nonMarkovTestG y * nonMarkovK2 nonMarkovTestG y)) := by
  have hstoch : nonMarkovP (fun _ => 1) = fun _ => 1 := by
    funext i; fin_cases i <;> norm_num [nonMarkovP]
  have hrev : ∀ f g, unifExpect3 (fun i => f i * nonMarkovP g i) =
      unifExpect3 (fun i => nonMarkovP f i * g i) := by
    intro f g; unfold unifExpect3 nonMarkovP; ring
  have hadj : ∀ h f, nonMarkovExpect2 (fun y => h y * nonMarkovJAdj f y) =
      unifExpect3 (fun i => nonMarkovJ h i * f i) := by
    intro h f; unfold nonMarkovExpect2 nonMarkovJAdj unifExpect3 nonMarkovJ nonMarkovZ; ring
  have hmean : nonMarkovExpect2 nonMarkovTestG = 0 := by
    unfold nonMarkovExpect2 nonMarkovTestG; norm_num
  have hvar : nonMarkovExpect2 (fun y => nonMarkovTestG y ^ 2) = 2 := by
    unfold nonMarkovExpect2 nonMarkovTestG; norm_num
  have hneq : nonMarkovK2 nonMarkovTestG ≠ nonMarkovK1 (nonMarkovK1 nonMarkovTestG) := by
    intro heq
    have h0 := congrFun heq 0
    unfold nonMarkovK2 nonMarkovK1 nonMarkovJAdj nonMarkovP nonMarkovJ nonMarkovZ
      nonMarkovTestG at h0
    norm_num at h0
  have hq1 : nonMarkovExpect2
      (fun y => nonMarkovTestG y * nonMarkovK1 (nonMarkovK1 nonMarkovTestG) y) = 1 / 8 := by
    unfold nonMarkovExpect2 nonMarkovK1 nonMarkovJAdj nonMarkovP nonMarkovJ nonMarkovZ
      nonMarkovTestG
    norm_num
  have hq2 : nonMarkovExpect2
      (fun y => nonMarkovTestG y * nonMarkovK2 nonMarkovTestG y) = 1 / 2 := by
    unfold nonMarkovExpect2 nonMarkovK2 nonMarkovJAdj nonMarkovP nonMarkovJ nonMarkovZ
      nonMarkovTestG
    norm_num
  refine ⟨hstoch, hrev, hadj, hmean, hvar, hneq, hq1, hq2, ?_⟩
  linarith

end NonMarkovianProjection

-- ============================================================================
-- Section 2: Quantitative Operator-Norm, Dominated-Kernel, and Pullback-L²
--            Perturbation Estimates
-- ============================================================================

section PerturbationEstimates

variable {L : ℕ} [NeZero L] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

-- ----------------------------------------------------------------------------
-- 2A: Compressed-Form Operator-Norm Perturbation
-- ----------------------------------------------------------------------------

/-- **Compressed-Form Operator-Norm Perturbation:**
    If a reference quadratic form `Q_ref` contracts with constant `θ_ref` relative to
    `pushforwardVar E Z g`, and the centred `2M`-step compressed form differs from `Q_ref`
    by at most `ε * pushforwardVar E Z g` uniformly in `g`, then `ZeroModeH2 E Z τ a (θ_ref + ε)`
    holds. -/
theorem zeroModeH2_of_compressed_form_perturbation
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {τ a θ_ref ε : ℝ} (Q_ref : BoundedMeasurableObs Ω → ℝ)
    (hRef : ∀ g : BoundedMeasurableObs Ω, Q_ref g ≤ θ_ref * pushforwardVar E Z g)
    (hPert : ∀ g : BoundedMeasurableObs Ω,
      let ν := Measure.map Z.toFun (groundStateMeasure E)
      let c := ∫ z, g z ∂ν
      |∫ y, (g y - c) *
          compressedOp2M E Z ⌈τ / a⌉₊ (g - c • (1 : BoundedMeasurableObs Ω)) y ∂ν -
        Q_ref g| ≤ ε * pushforwardVar E Z g) :
    ZeroModeH2 E Z τ a (θ_ref + ε) := by
  rw [zeroModeH2_iff_compressed_2M_form]
  intro g
  have h1 := hRef g
  have h2 := (abs_le.mp (hPert g)).2
  dsimp only at h2 ⊢
  linarith

/-- **Canonical one-step transfer gap from compressed-form perturbation + `hH1`:**
    Wires `zeroModeH2_of_compressed_form_perturbation` directly into
    `R2ZeroModeSplitDischarge.canonical_ptc_of_zeroModeFull_split_discharged`. -/
theorem canonical_ptc_of_compressed_form_perturbation_and_h1
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a a₀ θ θ_ref ε θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ_ref + ε) (hθ₁ : 0 ≤ θ₁)
    (hsum : (θ_ref + ε) + θ₁ ≤ θ ^ 2)
    (Q_ref : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ)
    (hRef : ∀ g, Q_ref g ≤ θ_ref * pushforwardVar E (zeroModeCoordFull L n α) g)
    (hPert : ∀ g,
      let ν := Measure.map (zeroModeCoordFull L n α).toFun (groundStateMeasure E)
      let c := ∫ z, g z ∂ν
      |∫ y, (g y - c) *
          compressedOp2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ (g - c • 1) y ∂ν -
        Q_ref g| ≤ ε * pushforwardVar E (zeroModeCoordFull L n α) g)
    (hH1 : ∀ h ∈ hardSpace E n α,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f :=
  canonical_ptc_of_zeroModeFull_split_discharged E n α hτ ha haa hθ0 hθ1 hθ₀ hθ₁ hsum
    (zeroModeH2_of_compressed_form_perturbation E (zeroModeCoordFull L n α) Q_ref hRef hPert) hH1

-- ----------------------------------------------------------------------------
-- 2B: Dominated-Kernel Schur `L¹`-Row-Sum Perturbation Bound
-- ----------------------------------------------------------------------------

/-- **Dominated-Kernel Schur `L¹`-Row-Sum Perturbation Bound:**
    On any probability space `(Ω, ν)`, if `Δ : Ω → Ω → ℝ` is jointly measurable, uniformly
    bounded, symmetric (`Δ x y = Δ y x`), and satisfies `∫ y, |Δ x y| ∂ν ≤ ε` for all `x`, then
    for every `f : BoundedMeasurableObs Ω`,
    `|∫ x, ∫ y, f x * Δ x y * f y ∂ν ∂ν| ≤ ε * ∫ x, (f x)^2 ∂ν`. -/
theorem dominated_kernel_schur_perturbation_bound
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Δ : Ω → Ω → ℝ) (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_bd : ∃ K : ℝ, ∀ x y, |Δ x y| ≤ K)
    (hΔ_symm : ∀ x y, Δ x y = Δ y x)
    {ε : ℝ} (hΔ_row : ∀ x, ∫ y, |Δ x y| ∂ν ≤ ε)
    (f : BoundedMeasurableObs Ω) :
    |∫ x, (∫ y, f x * Δ x y * f y ∂ν) ∂ν| ≤ ε * ∫ x, (f x) ^ 2 ∂ν := by
  rcases hΔ_bd with ⟨K, hK⟩
  rcases f.nonneg_bound with ⟨M, hM0, hM⟩
  set K₀ : ℝ := max K 0
  have hK₀_nonneg : 0 ≤ K₀ := le_max_right K 0
  have hΔ_le : ∀ x y, |Δ x y| ≤ K₀ := fun x y => le_trans (hK x y) (le_max_left K 0)
  have hΔ_meas_x : ∀ x, Measurable (fun y => Δ x y) := fun x =>
    hΔ_meas.comp (measurable_const.prodMk measurable_id)
  -- Product-measure integrability of `|Δ x y| * (f y)^2` for Fubini (`integral_integral_swap`).
  have hprod_int : Integrable (Function.uncurry (fun x y => |Δ x y| * (f y) ^ 2)) (ν.prod ν) := by
    refine Integrable.of_bound
      (((continuous_abs.measurable.comp hΔ_meas).mul
        ((f.measurable'.comp measurable_snd).pow_const 2)).aestronglyMeasurable)
      (K₀ * M ^ 2) (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f p.2))]
    exact mul_le_mul (hΔ_le p.1 p.2) (by nlinarith [abs_nonneg (f p.2), hM p.2, sq_abs (f p.2)])
      (sq_nonneg _) hK₀_nonneg
  have hprod_int_fx : Integrable (Function.uncurry (fun x y => |Δ x y| * (f x) ^ 2)) (ν.prod ν) := by
    refine Integrable.of_bound
      (((continuous_abs.measurable.comp hΔ_meas).mul
        ((f.measurable'.comp measurable_fst).pow_const 2)).aestronglyMeasurable)
      (K₀ * M ^ 2) (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f p.1))]
    exact mul_le_mul (hΔ_le p.1 p.2) (by nlinarith [abs_nonneg (f p.1), hM p.1, sq_abs (f p.1)])
      (sq_nonneg _) hK₀_nonneg
  have hprod_int_orig : Integrable (Function.uncurry (fun x y => f x * Δ x y * f y)) (ν.prod ν) := by
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).mul hΔ_meas).mul
        (f.measurable'.comp measurable_snd)).aestronglyMeasurable)
      (M * K₀ * M) (Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |f p.1| * |Δ p.1 p.2| ≤ M * K₀ :=
      mul_le_mul (hM p.1) (hΔ_le p.1 p.2) (abs_nonneg _) hM0
    exact mul_le_mul h1 (hM p.2) (abs_nonneg _) (mul_nonneg hM0 hK₀_nonneg)
  have hint_abs_outer : Integrable (fun x => |∫ y, f x * Δ x y * f y ∂ν|) ν :=
    hprod_int_orig.integral_prod_left.abs
  have hint_sym_outer :
      Integrable (fun x => ∫ y, |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂ν) ν := by
    have hsum : Integrable (Function.uncurry (fun x y => |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2)))
        (ν.prod ν) := by
      have heq : Function.uncurry (fun x y => |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2)) =
          fun p => (1 / 2 : ℝ) * (|Δ p.1 p.2| * (f p.1) ^ 2 + |Δ p.1 p.2| * (f p.2) ^ 2) := by
        funext p; dsimp only [Function.uncurry]; ring
      rw [heq]
      exact (hprod_int_fx.add hprod_int).const_mul (1 / 2)
    exact hsum.integral_prod_left
  have hpt_inner : ∀ x, |∫ y, f x * Δ x y * f y ∂ν| ≤
      ∫ y, |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂ν := by
    intro x
    have hint_y1 : Integrable (fun y => |f x * Δ x y * f y|) ν := by
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp
          ((measurable_const.mul (hΔ_meas_x x)).mul f.measurable')).aestronglyMeasurable)
        (M * K₀ * M) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_mul]
      have h1 : |f x| * |Δ x y| ≤ M * K₀ :=
        mul_le_mul (hM x) (hΔ_le x y) (abs_nonneg _) hM0
      exact mul_le_mul h1 (hM y) (abs_nonneg _) (mul_nonneg hM0 hK₀_nonneg)
    have hint_y2 : Integrable (fun y => |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2)) ν := by
      refine Integrable.of_bound
        (((continuous_abs.measurable.comp (hΔ_meas_x x)).mul
          ((measurable_const.add (f.measurable'.pow_const 2)).div_const 2)).aestronglyMeasurable)
        (K₀ * M ^ 2) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (div_nonneg (add_nonneg (sq_nonneg (f x)) (sq_nonneg (f y))) (by norm_num))]
      refine mul_le_mul (hΔ_le x y) ?_
        (div_nonneg (add_nonneg (sq_nonneg (f x)) (sq_nonneg (f y))) (by norm_num)) hK₀_nonneg
      nlinarith [abs_nonneg (f x), abs_nonneg (f y), hM x, hM y,
        sq_abs (f x), sq_abs (f y)]
    refine (abs_integral_le_integral_abs).trans (integral_mono hint_y1 hint_y2 fun y => ?_)
    rw [abs_mul, abs_mul]
    have ham : |f x| * |f y| ≤ ((f x) ^ 2 + (f y) ^ 2) / 2 := by
      have hsq : 0 ≤ (|f x| - |f y|) ^ 2 := sq_nonneg _
      have hx2 : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
      have hy2 : |f y| ^ 2 = (f y) ^ 2 := sq_abs (f y)
      nlinarith
    have hrearr : |f x| * |Δ x y| * |f y| = |Δ x y| * (|f x| * |f y|) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_left ham (abs_nonneg _)
  have hstep1 : |∫ x, (∫ y, f x * Δ x y * f y ∂ν) ∂ν| ≤
      ∫ x, (∫ y, |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂ν) ∂ν :=
    (abs_integral_le_integral_abs).trans (integral_mono hint_abs_outer hint_sym_outer hpt_inner)
  have hsplit :
      ∫ x, (∫ y, |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂ν) ∂ν =
        (1 / 2) * (∫ x, (∫ y, |Δ x y| * (f x) ^ 2 ∂ν) ∂ν) +
        (1 / 2) * (∫ x, (∫ y, |Δ x y| * (f y) ^ 2 ∂ν) ∂ν) := by
    have hinner : ∀ x,
        ∫ y, |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2) ∂ν =
          (1 / 2) * (∫ y, |Δ x y| * (f x) ^ 2 ∂ν) +
          (1 / 2) * (∫ y, |Δ x y| * (f y) ^ 2 ∂ν) := by
      intro x
      have hy_fx : Integrable (fun y => |Δ x y| * (f x) ^ 2) ν := by
        refine Integrable.of_bound
          (((continuous_abs.measurable.comp (hΔ_meas_x x)).mul measurable_const).aestronglyMeasurable)
          (K₀ * M ^ 2) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f x))]
        exact mul_le_mul (hΔ_le x y) (by nlinarith [abs_nonneg (f x), hM x, sq_abs (f x)])
          (sq_nonneg _) hK₀_nonneg
      have hy_fy : Integrable (fun y => |Δ x y| * (f y) ^ 2) ν := by
        refine Integrable.of_bound
          (((continuous_abs.measurable.comp (hΔ_meas_x x)).mul
            (f.measurable'.pow_const 2)).aestronglyMeasurable)
          (K₀ * M ^ 2) (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (f y))]
        exact mul_le_mul (hΔ_le x y) (by nlinarith [abs_nonneg (f y), hM y, sq_abs (f y)])
          (sq_nonneg _) hK₀_nonneg
      have hfun : (fun y => |Δ x y| * (((f x) ^ 2 + (f y) ^ 2) / 2)) =
          fun y => (1 / 2 : ℝ) * (|Δ x y| * (f x) ^ 2) + (1 / 2 : ℝ) * (|Δ x y| * (f y) ^ 2) := by
        funext y; ring
      rw [hfun, integral_add (hy_fx.const_mul _) (hy_fy.const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hinner]
    have hL1 : Integrable (fun x => ∫ y, |Δ x y| * (f x) ^ 2 ∂ν) ν :=
      hprod_int_fx.integral_prod_left
    have hL2 : Integrable (fun x => ∫ y, |Δ x y| * (f y) ^ 2 ∂ν) ν :=
      hprod_int.integral_prod_left
    rw [integral_add (hL1.const_mul _) (hL2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hterm1 : ∫ x, (∫ y, |Δ x y| * (f x) ^ 2 ∂ν) ∂ν ≤ ε * ∫ x, (f x) ^ 2 ∂ν := by
    have hrew : (fun x => ∫ y, |Δ x y| * (f x) ^ 2 ∂ν) =
        fun x => (∫ y, |Δ x y| ∂ν) * (f x) ^ 2 := by
      funext x; exact integral_mul_const _ _
    rw [hrew, ← integral_const_mul]
    refine integral_mono ?_ (((f.pow 2).integrable ν).const_mul ε) fun x => ?_
    · rw [← hrew]; exact hprod_int_fx.integral_prod_left
    · exact mul_le_mul_of_nonneg_right (hΔ_row x) (sq_nonneg _)
  have hterm2 : ∫ x, (∫ y, |Δ x y| * (f y) ^ 2 ∂ν) ∂ν ≤ ε * ∫ x, (f x) ^ 2 ∂ν := by
    rw [integral_integral_swap hprod_int]
    have hrew : (fun y => ∫ x, |Δ x y| * (f y) ^ 2 ∂ν) =
        fun y => (∫ x, |Δ y x| ∂ν) * (f y) ^ 2 := by
      funext y
      simp_rw [hΔ_symm _ y]
      exact integral_mul_const _ _
    rw [hrew, ← integral_const_mul]
    refine integral_mono ?_ (((f.pow 2).integrable ν).const_mul ε) fun y => ?_
    · rw [← hrew]; exact hprod_int.integral_prod_right
    · exact mul_le_mul_of_nonneg_right (hΔ_row y) (sq_nonneg _)
  linarith

/-- **Dominated-Kernel Perturbation Implies `ZeroModeH2`:**
    If the centred `2M`-step compressed quadratic form differs from a `θ_ref`-contractive
    reference form `Q_ref` by a symmetric bounded measurable kernel `Δ` with uniform `L¹`
    row-sum bound `≤ ε` under `ν = Measure.map Z.toFun (groundStateMeasure E)`, then
    `ZeroModeH2 E Z τ a (θ_ref + ε)` holds. -/
theorem zeroModeH2_of_dominated_kernel_perturbation
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {τ a θ_ref ε : ℝ} (Q_ref : BoundedMeasurableObs Ω → ℝ)
    (Δ : Ω → Ω → ℝ) (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_bd : ∃ K : ℝ, ∀ x y, |Δ x y| ≤ K)
    (hΔ_symm : ∀ x y, Δ x y = Δ y x)
    (hΔ_row : ∀ x, ∫ y, |Δ x y| ∂(Measure.map Z.toFun (groundStateMeasure E)) ≤ ε)
    (hRef : ∀ g : BoundedMeasurableObs Ω, Q_ref g ≤ θ_ref * pushforwardVar E Z g)
    (hDiff : ∀ g : BoundedMeasurableObs Ω,
      let ν := Measure.map Z.toFun (groundStateMeasure E)
      let c := ∫ z, g z ∂ν
      let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
      (∫ y, gCent y * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν) - Q_ref g =
        ∫ x, (∫ y, gCent x * Δ x y * gCent y ∂ν) ∂ν) :
    ZeroModeH2 E Z τ a (θ_ref + ε) := by
  set ν := Measure.map Z.toFun (groundStateMeasure E)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map Z.measurable.aemeasurable
  refine zeroModeH2_of_compressed_form_perturbation E Z Q_ref hRef fun g => ?_
  dsimp only
  set c := ∫ z, g z ∂ν
  let gCent : BoundedMeasurableObs Ω := g - c • (1 : BoundedMeasurableObs Ω)
  have hrew : (∫ y, (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν) =
      ∫ y, gCent y * compressedOp2M E Z ⌈τ / a⌉₊ gCent y ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (g y - c) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y =
      (g y - c * 1) * compressedOp2M E Z ⌈τ / a⌉₊ gCent y
    rw [mul_one]
  rw [hrew, hDiff g]
  have hschur := dominated_kernel_schur_perturbation_bound ν Δ hΔ_meas hΔ_bd hΔ_symm hΔ_row gCent
  have hvar : ∫ x, (gCent x) ^ 2 ∂ν = pushforwardVar E Z g := by
    unfold pushforwardVar
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (g x - c * 1) ^ 2 = (g x - c) ^ 2
    rw [mul_one]
  rwa [hvar] at hschur

-- ----------------------------------------------------------------------------
-- 2C: Uniform Pullback `L²` Coordinate Transfer
-- ----------------------------------------------------------------------------

/-- Triangle inequality for `l2Norm μ` on any finite measure space. -/
lemma l2Norm_add_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u v : BoundedMeasurableObs X) :
    l2Norm μ (u + v) ≤ l2Norm μ u + l2Norm μ v := by
  have hsq : (l2Norm μ (u + v)) ^ 2 ≤ (l2Norm μ u + l2Norm μ v) ^ 2 := by
    rw [l2Norm_sq, ← l2Inner_self_eq_l2NormSq, l2Inner_add_left, l2Inner_add_right,
      l2Inner_add_right, l2Inner_self_eq_l2NormSq, l2Inner_self_eq_l2NormSq,
      l2Inner_comm μ v u, ← l2Norm_sq μ u, ← l2Norm_sq μ v]
    have hcs : l2Inner μ u v ≤ l2Norm μ u * l2Norm μ v :=
      (le_abs_self _).trans (abs_l2Inner_le μ u v)
    nlinarith
  have hnonneg : 0 ≤ l2Norm μ u + l2Norm μ v := add_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _)
  nlinarith [l2Norm_nonneg μ (u + v)]

/-- `M`-step `L²` contraction of `(transferOpNorm E)^[M]` on `sliceHaar`. -/
lemma transferOpNorm_iterate_l2_contraction {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (M : ℕ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    l2Norm (sliceHaar S) ((transferOpNorm E)^[M] f) ≤ l2Norm (sliceHaar S) f := by
  induction M with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (transferOpNorm_l2_contraction E _).trans ih

/-- Additivity of `(transferOpNorm E)^[M]`. -/
lemma transferOpNorm_iterate_add {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (M : ℕ) (f g : BoundedMeasurableObs (SpatialConfig S)) :
    (transferOpNorm E)^[M] (f + g) =
      (transferOpNorm E)^[M] f + (transferOpNorm E)^[M] g := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

/-- Exact Haar ↔ Doob isometry for the difference of two soft observables:
    `l2NormSq μL (softObs E Z g - softObs E Z_ref g) = doobVar E (compObs Z g - compObs Z_ref g)`. -/
lemma l2NormSq_softObs_sub_eq_doobVar_sub (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Z Z_ref : ZeroModeCoord L Ω) (g : BoundedMeasurableObs Ω) :
    l2NormSq μL (softObs E Z g - softObs E Z_ref g) =
      doobVar E (compObs Z g - compObs Z_ref g) := by
  have hmean_sub : doobMean E (compObs Z g - compObs Z_ref g) =
      doobMean E (compObs Z g) - doobMean E (compObs Z_ref g) := by
    unfold doobMean
    exact integral_sub ((compObs Z g).integrable _) ((compObs Z_ref g).integrable _)
  have hfac : softObs E Z g - softObs E Z_ref g =
      E.ψ0 * ((compObs Z g - compObs Z_ref g) -
        doobMean E (compObs Z g - compObs Z_ref g) • (1 : BoundedMeasurableObs Cfg)) := by
    rw [softObs_eq_psi0_mul_centered, softObs_eq_psi0_mul_centered, hmean_sub]
    ext U
    change E.ψ0 U * (g (Z.toFun U) - doobMean E (compObs Z g) * 1) -
        E.ψ0 U * (g (Z_ref.toFun U) - doobMean E (compObs Z_ref g) * 1) =
      E.ψ0 U * ((g (Z.toFun U) - g (Z_ref.toFun U)) -
        (doobMean E (compObs Z g) - doobMean E (compObs Z_ref g)) * 1)
    ring
  rw [hfac, ← l2Inner_self_eq_l2NormSq, doobUnitary_inner, l2Inner_self_eq_l2NormSq,
    l2NormSq_sub_doobMean_eq_doobVar]

/-- **Uniform Pullback `L²` Coordinate Transfer:**
    Given two coordinates `Z, Z_ref : ZeroModeCoord L Ω` on the same slice law
    `π = groundStateMeasure E`, if `ZeroModeH2 E Z_ref τ a θ_ref` holds (`0 ≤ θ_ref`) and
    `doobVar E (compObs Z g - compObs Z_ref g) ≤ η^2 * doobVar E (compObs Z g)` uniformly in
    `g` (`0 ≤ η`), then `ZeroModeH2 E Z τ a ((Real.sqrt θ_ref * (1 + η) + η)^2)` holds. -/
theorem zeroModeH2_of_pullback_L2_transfer
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z Z_ref : ZeroModeCoord L Ω)
    {τ a θ_ref η : ℝ} (hθ_ref : 0 ≤ θ_ref) (hη : 0 ≤ η)
    (hH2_ref : ZeroModeH2 E Z_ref τ a θ_ref)
    (hClose : ∀ g : BoundedMeasurableObs Ω,
      doobVar E (compObs Z g - compObs Z_ref g) ≤ η ^ 2 * doobVar E (compObs Z g)) :
    ZeroModeH2 E Z τ a ((Real.sqrt θ_ref * (1 + η) + η) ^ 2) := by
  intro g
  set M : ℕ := ⌈τ / a⌉₊
  set u : BoundedMeasurableObs Cfg := softObs E Z g
  set v : BoundedMeasurableObs Cfg := softObs E Z_ref g
  have hdiff_sq : l2NormSq μL (u - v) ≤ η ^ 2 * l2NormSq μL u := by
    rw [l2NormSq_softObs_sub_eq_doobVar_sub, l2NormSq_softObs_eq_doob_var]
    exact hClose g
  have hdiff : l2Norm μL (u - v) ≤ η * l2Norm μL u := by
    have h1 : (l2Norm μL (u - v)) ^ 2 ≤ (η * l2Norm μL u) ^ 2 := by
      rw [l2Norm_sq, mul_pow, l2Norm_sq]
      exact hdiff_sq
    nlinarith [l2Norm_nonneg μL (u - v), mul_nonneg hη (l2Norm_nonneg μL u)]
  have hv_le : l2Norm μL v ≤ (1 + η) * l2Norm μL u := by
    have hv_eq : v = u + (-1 : ℝ) • (u - v) := by
      ext U
      change v U = u U + (-1 : ℝ) * (u U - v U)
      ring
    have hneg_norm : l2Norm μL ((-1 : ℝ) • (u - v)) = l2Norm μL (u - v) := by
      rw [l2Norm_smul]
      norm_num
    calc
      l2Norm μL v = l2Norm μL (u + (-1 : ℝ) • (u - v)) := by rw [← hv_eq]
      _ ≤ l2Norm μL u + l2Norm μL ((-1 : ℝ) • (u - v)) := l2Norm_add_le μL _ _
      _ = l2Norm μL u + l2Norm μL (u - v) := by rw [hneg_norm]
      _ ≤ l2Norm μL u + η * l2Norm μL u := by linarith
      _ = (1 + η) * l2Norm μL u := by ring
  have hTv : l2Norm μL ((transferOpNorm E)^[M] v) ≤ Real.sqrt θ_ref * l2Norm μL v := by
    have h1 : (l2Norm μL ((transferOpNorm E)^[M] v)) ^ 2 ≤
        (Real.sqrt θ_ref * l2Norm μL v) ^ 2 := by
      rw [l2Norm_sq, mul_pow, Real.sq_sqrt hθ_ref, l2Norm_sq]
      exact hH2_ref g
    nlinarith [l2Norm_nonneg μL ((transferOpNorm E)^[M] v),
      mul_nonneg (Real.sqrt_nonneg θ_ref) (l2Norm_nonneg μL v)]
  have hu_eq : u = v + (u - v) := by
    ext U; change u U = v U + (u U - v U); ring
  have hTu : l2Norm μL ((transferOpNorm E)^[M] u) ≤
      (Real.sqrt θ_ref * (1 + η) + η) * l2Norm μL u := by
    calc
      l2Norm μL ((transferOpNorm E)^[M] u)
          = l2Norm μL ((transferOpNorm E)^[M] v + (transferOpNorm E)^[M] (u - v)) := by
              rw [← transferOpNorm_iterate_add, ← hu_eq]
      _ ≤ l2Norm μL ((transferOpNorm E)^[M] v) + l2Norm μL ((transferOpNorm E)^[M] (u - v)) :=
            l2Norm_add_le μL _ _
      _ ≤ Real.sqrt θ_ref * l2Norm μL v + l2Norm μL (u - v) :=
            add_le_add hTv (transferOpNorm_iterate_l2_contraction E M (u - v))
      _ ≤ Real.sqrt θ_ref * ((1 + η) * l2Norm μL u) + η * l2Norm μL u :=
            add_le_add (mul_le_mul_of_nonneg_left hv_le (Real.sqrt_nonneg θ_ref)) hdiff
      _ = (Real.sqrt θ_ref * (1 + η) + η) * l2Norm μL u := by ring
  have hcoeff_nonneg : 0 ≤ (Real.sqrt θ_ref * (1 + η) + η) * l2Norm μL u := by
    have : 0 ≤ Real.sqrt θ_ref * (1 + η) + η := by positivity
    exact mul_nonneg this (l2Norm_nonneg μL u)
  rw [← l2Norm_sq, ← l2Norm_sq]
  have hsq : (l2Norm μL ((transferOpNorm E)^[M] u)) ^ 2 ≤
      ((Real.sqrt θ_ref * (1 + η) + η) * l2Norm μL u) ^ 2 := by
    nlinarith [l2Norm_nonneg μL ((transferOpNorm E)^[M] u)]
  simpa [mul_pow] using hsq

end PerturbationEstimates

-- ============================================================================
-- Section 3: Sharp Strong/Weak-Convergence Counterexample on `[0, 1]`
-- ============================================================================

section StrongConvergenceCounterexample

/-- Uniform probability measure on `[0, 1]`. -/
def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance unitIntervalMeasure_isProbability : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    simp [unitIntervalMeasure, Real.volume_Icc]

/-- Sequence `ε_n = 1 / (n + 2) ∈ (0, 1/2]`. -/
def epsSeq (n : ℕ) : ℝ :=
  (1 : ℝ) / ((n : ℝ) + 2)

lemma epsSeq_pos (n : ℕ) : 0 < epsSeq n := by
  unfold epsSeq; positivity

lemma epsSeq_le_half (n : ℕ) : epsSeq n ≤ 1 / 2 := by
  unfold epsSeq
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2) (by norm_num : (0 : ℝ) < 2)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma one_sub_epsSeq_pos (n : ℕ) : 0 < 1 - epsSeq n := by
  linarith [epsSeq_le_half n]

lemma Icc_zero_one_eq_union (n : ℕ) :
    Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (epsSeq n) ∪ Set.Ioc (epsSeq n) 1 := by
  have h0 : 0 ≤ epsSeq n := (epsSeq_pos n).le
  have h1 : epsSeq n ≤ 1 := by linarith [epsSeq_le_half n]
  ext x
  simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
  constructor
  · intro ⟨hx0, hx1⟩
    by_cases h : x ≤ epsSeq n
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hx1⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · exact ⟨hx0, hx1.trans h1⟩
    · exact ⟨h0.trans hx0.le, hx1⟩

lemma disjoint_An_Bn (n : ℕ) :
    Disjoint (Set.Icc (0 : ℝ) (epsSeq n)) (Set.Ioc (epsSeq n) 1) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  linarith [hxA.2, hxB.1]

/-- Concrete reversible stationary Markov operator `P_n` on `[0, 1]`: freezes `[0, ε_n]` and
    uniformly mixes `(ε_n, 1]`. -/
def counterexPn (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ epsSeq n then f x
  else (1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume

/-- Exact gap-1 (`θ_* = 0`) limit projection `P_star f _ = ∫_[0,1] f`. -/
def counterexPStar (f : ℝ → ℝ) (_ : ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) 1, f y ∂volume

/-- Variance of `f : ℝ → ℝ` with respect to `unitIntervalMeasure`. -/
def unitVar (f : ℝ → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂unitIntervalMeasure) ^ 2 ∂unitIntervalMeasure

lemma integrableOn_Icc_of_obs (f : BoundedMeasurableObs ℝ) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
  f.integrable unitIntervalMeasure

lemma integrableOn_An_of_obs (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn f (Set.Icc (0 : ℝ) (epsSeq n)) volume := by
  refine (integrableOn_Icc_of_obs f).mono_set ?_
  rw [Icc_zero_one_eq_union n]
  exact Set.subset_union_left

lemma integrableOn_Bn_of_obs (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    IntegrableOn f (Set.Ioc (epsSeq n) 1) volume := by
  refine (integrableOn_Icc_of_obs f).mono_set ?_
  rw [Icc_zero_one_eq_union n]
  exact Set.subset_union_right

lemma counterexPn_one (n : ℕ) (x : ℝ) :
    counterexPn n (fun _ => 1) x = 1 := by
  unfold counterexPn
  split_ifs
  · rfl
  · rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (one_sub_epsSeq_pos n).le]
    field_simp [(one_sub_epsSeq_pos n).ne']

lemma counterexPn_nonneg (n : ℕ) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ counterexPn n f x := by
  intro x hx
  unfold counterexPn
  split_ifs
  · exact hf x hx
  · refine mul_nonneg (by positivity [one_sub_epsSeq_pos n]) ?_
    refine setIntegral_nonneg measurableSet_Ioc fun y hy => ?_
    exact hf y ⟨(epsSeq_pos n).le.trans hy.1.le, hy.2⟩

lemma counterexPn_stationary (n : ℕ) (f : BoundedMeasurableObs ℝ) :
    ∫ x, counterexPn n f x ∂unitIntervalMeasure = ∫ x, f x ∂unitIntervalMeasure := by
  change ∫ x in Set.Icc (0 : ℝ) 1, counterexPn n f x ∂volume =
    ∫ x in Set.Icc (0 : ℝ) 1, f x ∂volume
  have hIntA : IntegrableOn (counterexPn n f) (Set.Icc (0 : ℝ) (epsSeq n)) volume := by
    refine (integrableOn_An_of_obs n f).congr_fun (fun x hx => ?_) measurableSet_Icc
    unfold counterexPn; rw [if_pos hx.2]
  have hIntB : IntegrableOn (counterexPn n f) (Set.Ioc (epsSeq n) 1) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 / (1 - epsSeq n)) *
      ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume)).congr_fun (fun x hx => ?_) measurableSet_Ioc
    unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
  rw [Icc_zero_one_eq_union n,
    setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc hIntA hIntB,
    setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc
      (integrableOn_An_of_obs n f) (integrableOn_Bn_of_obs n f)]
  have hA : ∫ x in Set.Icc (0 : ℝ) (epsSeq n), counterexPn n f x ∂volume =
      ∫ x in Set.Icc (0 : ℝ) (epsSeq n), f x ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    unfold counterexPn; rw [if_pos hx.2]
  have hB : ∫ x in Set.Ioc (epsSeq n) 1, counterexPn n f x ∂volume =
      ∫ x in Set.Ioc (epsSeq n) 1, f x ∂volume := by
    have hcongr : ∫ x in Set.Ioc (epsSeq n) 1, counterexPn n f x ∂volume =
        ∫ _x in Set.Ioc (epsSeq n) 1,
          ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (one_sub_epsSeq_pos n).le]
    field_simp [(one_sub_epsSeq_pos n).ne']
  rw [hA, hB]

lemma counterexPn_selfAdjoint (n : ℕ) (f g : BoundedMeasurableObs ℝ) :
    ∫ x, f x * counterexPn n g x ∂unitIntervalMeasure =
      ∫ x, counterexPn n f x * g x ∂unitIntervalMeasure := by
  change ∫ x in Set.Icc (0 : ℝ) 1, f x * counterexPn n g x ∂volume =
    ∫ x in Set.Icc (0 : ℝ) 1, counterexPn n f x * g x ∂volume
  have hIntA1 : IntegrableOn (fun x => f x * counterexPn n g x)
      (Set.Icc (0 : ℝ) (epsSeq n)) volume := by
    refine (integrableOn_An_of_obs n (f * g)).congr_fun (fun x hx => ?_) measurableSet_Icc
    change f x * g x = f x * counterexPn n g x
    unfold counterexPn; rw [if_pos hx.2]
  have hIntB1 : IntegrableOn (fun x => f x * counterexPn n g x)
      (Set.Ioc (epsSeq n) 1) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Bn_of_obs n f).mul_const
        ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, g y ∂volume))
      (fun x hx => ?_) measurableSet_Ioc
    unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
  have hIntA2 : IntegrableOn (fun x => counterexPn n f x * g x)
      (Set.Icc (0 : ℝ) (epsSeq n)) volume := by
    refine (integrableOn_An_of_obs n (f * g)).congr_fun (fun x hx => ?_) measurableSet_Icc
    change f x * g x = counterexPn n f x * g x
    unfold counterexPn; rw [if_pos hx.2]
  have hIntB2 : IntegrableOn (fun x => counterexPn n f x * g x)
      (Set.Ioc (epsSeq n) 1) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_Bn_of_obs n g).const_mul
        ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume))
      (fun x hx => ?_) measurableSet_Ioc
    unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
  rw [Icc_zero_one_eq_union n,
    setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc hIntA1 hIntB1,
    setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc hIntA2 hIntB2]
  have hA : ∫ x in Set.Icc (0 : ℝ) (epsSeq n), f x * counterexPn n g x ∂volume =
      ∫ x in Set.Icc (0 : ℝ) (epsSeq n), counterexPn n f x * g x ∂volume := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    unfold counterexPn; rw [if_pos hx.2, if_pos hx.2]
  have hB : ∫ x in Set.Ioc (epsSeq n) 1, f x * counterexPn n g x ∂volume =
      ∫ x in Set.Ioc (epsSeq n) 1, counterexPn n f x * g x ∂volume := by
    have hL : ∫ x in Set.Ioc (epsSeq n) 1, f x * counterexPn n g x ∂volume =
        (∫ x in Set.Ioc (epsSeq n) 1, f x ∂volume) *
          ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, g y ∂volume) := by
      have hcongr : ∫ x in Set.Ioc (epsSeq n) 1, f x * counterexPn n g x ∂volume =
          ∫ x in Set.Ioc (epsSeq n) 1,
            f x * ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, g y ∂volume) ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
      rw [hcongr, integral_mul_const]
    have hR : ∫ x in Set.Ioc (epsSeq n) 1, counterexPn n f x * g x ∂volume =
        ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume) *
          (∫ x in Set.Ioc (epsSeq n) 1, g x ∂volume) := by
      have hcongr : ∫ x in Set.Ioc (epsSeq n) 1, counterexPn n f x * g x ∂volume =
          ∫ x in Set.Ioc (epsSeq n) 1,
            ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume) * g x ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
      rw [hcongr, integral_const_mul]
    rw [hL, hR]; ring
  rw [hA, hB]

lemma counterexPStar_var_eq_zero (f : BoundedMeasurableObs ℝ) :
    unitVar (counterexPStar f) = 0 := by
  unfold unitVar counterexPStar
  have hmean : ∫ y, (∫ z in Set.Icc (0 : ℝ) 1, f z ∂volume) ∂unitIntervalMeasure =
      ∫ z in Set.Icc (0 : ℝ) 1, f z ∂volume := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hmean]
  simp

/-- Quantitative `L²` convergence rate `∫ (P_n f - P_star f)² ∂μ ≤ 8 M² ε_n`. -/
lemma counterexPn_strong_L2_bound (n : ℕ) (f : BoundedMeasurableObs ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) :
    ∫ x, (counterexPn n f x - counterexPStar f x) ^ 2 ∂unitIntervalMeasure ≤
      8 * M ^ 2 * epsSeq n := by
  change ∫ x in Set.Icc (0 : ℝ) 1, (counterexPn n f x - counterexPStar f x) ^ 2 ∂volume ≤ _
  set μf : ℝ := ∫ y in Set.Icc (0 : ℝ) 1, f y ∂volume
  set IA : ℝ := ∫ y in Set.Icc (0 : ℝ) (epsSeq n), f y ∂volume
  set IB : ℝ := ∫ y in Set.Ioc (epsSeq n) 1, f y ∂volume
  have hμf_split : μf = IA + IB := by
    show ∫ y in Set.Icc (0 : ℝ) 1, f y ∂volume = IA + IB
    rw [Icc_zero_one_eq_union n,
      setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc
        (integrableOn_An_of_obs n f) (integrableOn_Bn_of_obs n f)]
  have hIA_bd : |IA| ≤ M * epsSeq n := by
    calc
      |IA| ≤ ∫ y in Set.Icc (0 : ℝ) (epsSeq n), |f y| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ _y in Set.Icc (0 : ℝ) (epsSeq n), M ∂volume :=
            setIntegral_mono_on (integrableOn_An_of_obs n f).abs
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
              fun y _ => hM y
      _ = M * epsSeq n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (epsSeq_pos n).le, mul_comm]
  have hIB_bd : |IB| ≤ M * (1 - epsSeq n) := by
    calc
      |IB| ≤ ∫ y in Set.Ioc (epsSeq n) 1, |f y| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ _y in Set.Ioc (epsSeq n) 1, M ∂volume :=
            setIntegral_mono_on (integrableOn_Bn_of_obs n f).abs
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun y _ => hM y
      _ = M * (1 - epsSeq n) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (one_sub_epsSeq_pos n).le, mul_comm]
  have hμf_bd : |μf| ≤ M := by
    calc
      |μf| = |IA + IB| := by rw [hμf_split]
      _ ≤ |IA| + |IB| := abs_add_le _ _
      _ ≤ M * epsSeq n + M * (1 - epsSeq n) := add_le_add hIA_bd hIB_bd
      _ = M := by ring
  -- Bound on `A_n`: `|f x - μf| ≤ 2 M`, integral `≤ 4 M² ε_n`.
  have hIntA : IntegrableOn (fun x => (counterexPn n f x - counterexPStar f x) ^ 2)
      (Set.Icc (0 : ℝ) (epsSeq n)) volume := by
    let hobs : BoundedMeasurableObs ℝ := (f - μf • (1 : BoundedMeasurableObs ℝ)).pow 2
    refine (integrableOn_An_of_obs n hobs).congr_fun (fun x hx => ?_) measurableSet_Icc
    change (f x - μf * 1) ^ 2 = (counterexPn n f x - counterexPStar f x) ^ 2
    unfold counterexPn counterexPStar
    rw [if_pos hx.2, mul_one]
  -- Bound on `B_n`: constant `((1/(1 - ε_n)) IB - μf)² ≤ 4 M² ε_n²`, integral `≤ 4 M² ε_n`.
  set dB : ℝ := (1 / (1 - epsSeq n)) * IB - μf
  have hIntB : IntegrableOn (fun x => (counterexPn n f x - counterexPStar f x) ^ 2)
      (Set.Ioc (epsSeq n) 1) volume := by
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := dB ^ 2)).congr_fun
      (fun x hx => ?_) measurableSet_Ioc
    unfold counterexPn counterexPStar
    rw [if_neg (not_le.mpr hx.1)]
  rw [Icc_zero_one_eq_union n,
    setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc hIntA hIntB]
  have hboundA :
      ∫ x in Set.Icc (0 : ℝ) (epsSeq n), (counterexPn n f x - counterexPStar f x) ^ 2 ∂volume ≤
        4 * M ^ 2 * epsSeq n := by
    calc
      ∫ x in Set.Icc (0 : ℝ) (epsSeq n), (counterexPn n f x - counterexPStar f x) ^ 2 ∂volume
          ≤ ∫ _x in Set.Icc (0 : ℝ) (epsSeq n), (4 * M ^ 2) ∂volume := by
            refine setIntegral_mono_on hIntA (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc fun x hx => ?_
            unfold counterexPn counterexPStar
            rw [if_pos hx.2]
            have h1 : |f x - μf| ≤ 2 * M := by
              calc
                |f x - μf| ≤ |f x| + |μf| := abs_sub _ _
                _ ≤ M + M := add_le_add (hM x) hμf_bd
                _ = 2 * M := by ring
            have hsq : |f x - μf| ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [abs_nonneg (f x - μf)]
            rw [sq_abs] at hsq
            linarith
      _ = 4 * M ^ 2 * epsSeq n := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (epsSeq_pos n).le, mul_comm]
  have hdB_abs : |dB| ≤ 2 * M * epsSeq n := by
    have hrew : dB = (epsSeq n / (1 - epsSeq n)) * IB - IA := by
      dsimp only [dB]
      rw [hμf_split]
      field_simp [(one_sub_epsSeq_pos n).ne']
      ring
    rw [hrew]
    have h1 : |(epsSeq n / (1 - epsSeq n)) * IB| ≤ M * epsSeq n := by
      rw [abs_mul, abs_of_pos (div_pos (epsSeq_pos n) (one_sub_epsSeq_pos n))]
      calc
        epsSeq n / (1 - epsSeq n) * |IB|
            ≤ epsSeq n / (1 - epsSeq n) * (M * (1 - epsSeq n)) :=
              mul_le_mul_of_nonneg_left hIB_bd
                (div_pos (epsSeq_pos n) (one_sub_epsSeq_pos n)).le
        _ = M * epsSeq n := by field_simp [(one_sub_epsSeq_pos n).ne']
    calc
      |(epsSeq n / (1 - epsSeq n)) * IB - IA|
          ≤ |(epsSeq n / (1 - epsSeq n)) * IB| + |IA| := abs_sub _ _
      _ ≤ M * epsSeq n + M * epsSeq n := add_le_add h1 hIA_bd
      _ = 2 * M * epsSeq n := by ring
  have hboundB :
      ∫ x in Set.Ioc (epsSeq n) 1, (counterexPn n f x - counterexPStar f x) ^ 2 ∂volume ≤
        4 * M ^ 2 * epsSeq n := by
    have hcongr :
        ∫ x in Set.Ioc (epsSeq n) 1, (counterexPn n f x - counterexPStar f x) ^ 2 ∂volume =
          ∫ _x in Set.Ioc (epsSeq n) 1, dB ^ 2 ∂volume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      unfold counterexPn counterexPStar
      rw [if_neg (not_le.mpr hx.1)]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (one_sub_epsSeq_pos n).le]
    have hdB_sq : dB ^ 2 ≤ 4 * M ^ 2 * (epsSeq n) ^ 2 := by
      have h1 : |dB| ^ 2 ≤ (2 * M * epsSeq n) ^ 2 := by
        nlinarith [abs_nonneg dB, epsSeq_pos n]
      rw [sq_abs] at h1
      linarith
    have hε_le1 : epsSeq n ≤ 1 := by linarith [epsSeq_le_half n]
    have h1m_le1 : 1 - epsSeq n ≤ 1 := by linarith [epsSeq_pos n]
    have hsq_le : 4 * M ^ 2 * (epsSeq n) ^ 2 ≤ 4 * M ^ 2 * epsSeq n := by
      nlinarith [sq_nonneg M, epsSeq_pos n]
    nlinarith [sq_nonneg dB, one_sub_epsSeq_pos n]
  linarith

/-- Strong `L²` convergence `P_n f → P_star f` for every fixed `f : BoundedMeasurableObs ℝ`. -/
theorem tendsto_P_n_strong_L2 (f : BoundedMeasurableObs ℝ) :
    Tendsto (fun n => ∫ x, (counterexPn n f x - counterexPStar f x) ^ 2 ∂unitIntervalMeasure)
      atTop (𝓝 0) := by
  rcases f.nonneg_bound with ⟨M, hM0, hM⟩
  have heps : Tendsto epsSeq atTop (𝓝 0) := by
    unfold epsSeq
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have hupper : Tendsto (fun n => 8 * M ^ 2 * epsSeq n) atTop (𝓝 0) := by
    simpa using heps.const_mul (8 * M ^ 2)
  exact squeeze_zero
    (fun n => integral_nonneg fun x => sq_nonneg _)
    (fun n => counterexPn_strong_L2_bound n f hM0 hM)
    hupper

/-- Weak operator convergence `⟨f, P_n g⟩ → ⟨f, P_star g⟩` for all fixed `f, g`. -/
theorem tendsto_P_n_weak (f g : BoundedMeasurableObs ℝ) :
    Tendsto (fun n => ∫ x, f x * counterexPn n g x ∂unitIntervalMeasure)
      atTop (𝓝 (∫ x, f x * counterexPStar g x ∂unitIntervalMeasure)) := by
  rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
  rcases g.nonneg_bound with ⟨Mg, hMg0, hMg⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hL2 := tendsto_P_n_strong_L2 g
  have hMf_sq : 0 ≤ Mf ^ 2 := sq_nonneg Mf
  have hlim : Tendsto
      (fun n => Real.sqrt (Mf ^ 2 *
        ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Mf ^ 2 *
        ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure) atTop (𝓝 0) := by
      simpa using hL2.const_mul (Mf ^ 2)
    simpa using h1.sqrt
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  have hInt1 : Integrable (fun x => f x * counterexPn n g x) unitIntervalMeasure := by
    change IntegrableOn (fun x => f x * counterexPn n g x) (Set.Icc (0 : ℝ) 1) volume
    rw [Icc_zero_one_eq_union n]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_An_of_obs n (f * g)).congr_fun (fun x hx => ?_) measurableSet_Icc
      change f x * g x = f x * counterexPn n g x
      unfold counterexPn; rw [if_pos hx.2]
    · refine IntegrableOn.congr_fun
        ((integrableOn_Bn_of_obs n f).mul_const
          ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, g y ∂volume))
        (fun x hx => ?_) measurableSet_Ioc
      unfold counterexPn; rw [if_neg (not_le.mpr hx.1)]
  have hInt2 : Integrable (fun x => f x * counterexPStar g x) unitIntervalMeasure :=
    (f.integrable unitIntervalMeasure).mul_const _
  have hIntDiffSq : Integrable (fun x => (counterexPn n g x - counterexPStar g x) ^ 2)
      unitIntervalMeasure := by
    change IntegrableOn (fun x => (counterexPn n g x - counterexPStar g x) ^ 2)
      (Set.Icc (0 : ℝ) 1) volume
    rw [Icc_zero_one_eq_union n]
    refine IntegrableOn.union ?_ ?_
    · set μg : ℝ := ∫ y in Set.Icc (0 : ℝ) 1, g y ∂volume
      let hobs : BoundedMeasurableObs ℝ := (g - μg • (1 : BoundedMeasurableObs ℝ)).pow 2
      refine (integrableOn_An_of_obs n hobs).congr_fun (fun x hx => ?_) measurableSet_Icc
      change (g x - μg * 1) ^ 2 = (counterexPn n g x - counterexPStar g x) ^ 2
      unfold counterexPn counterexPStar; rw [if_pos hx.2, mul_one]
    · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
        (C := ((1 / (1 - epsSeq n)) * ∫ y in Set.Ioc (epsSeq n) 1, g y ∂volume -
          ∫ y in Set.Icc (0 : ℝ) 1, g y ∂volume) ^ 2)).congr_fun
        (fun x hx => ?_) measurableSet_Ioc
      unfold counterexPn counterexPStar; rw [if_neg (not_le.mpr hx.1)]
  have hsub : (∫ x, f x * counterexPn n g x ∂unitIntervalMeasure) -
      (∫ x, f x * counterexPStar g x ∂unitIntervalMeasure) =
      ∫ x, f x * (counterexPn n g x - counterexPStar g x) ∂unitIntervalMeasure := by
    rw [← integral_sub hInt1 hInt2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  rw [hsub]
  have hIntProd : Integrable (fun x => f x * (counterexPn n g x - counterexPStar g x))
      unitIntervalMeasure := by
    have heq : (fun x => f x * (counterexPn n g x - counterexPStar g x)) =
        fun x => f x * counterexPn n g x - f x * counterexPStar g x := by
      funext x; ring
    rw [heq]; exact hInt1.sub hInt2
  have hcs := integral_mul_sq_le unitIntervalMeasure
    ((f.pow 2).integrable unitIntervalMeasure) hIntDiffSq hIntProd
  have hf_sq : ∫ x, (f x) ^ 2 ∂unitIntervalMeasure ≤ Mf ^ 2 := by
    calc
      ∫ x, (f x) ^ 2 ∂unitIntervalMeasure ≤ ∫ _x, Mf ^ 2 ∂unitIntervalMeasure :=
        integral_mono ((f.pow 2).integrable unitIntervalMeasure) (integrable_const _)
          fun x => by nlinarith [abs_nonneg (f x), hMf x, sq_abs (f x)]
      _ = Mf ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hsq_le :
      |∫ x, f x * (counterexPn n g x - counterexPStar g x) ∂unitIntervalMeasure| ^ 2 ≤
        Mf ^ 2 * ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure := by
    rw [sq_abs]
    exact hcs.trans (mul_le_mul_of_nonneg_right hf_sq (integral_nonneg fun _ => sq_nonneg _))
  have hle_sqrt :
      |∫ x, f x * (counterexPn n g x - counterexPStar g x) ∂unitIntervalMeasure| ≤
        Real.sqrt (Mf ^ 2 *
          ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure) := by
    have hnonneg : 0 ≤ Mf ^ 2 *
        ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure :=
      mul_nonneg hMf_sq (integral_nonneg fun _ => sq_nonneg _)
    calc
      |∫ x, f x * (counterexPn n g x - counterexPStar g x) ∂unitIntervalMeasure|
          = Real.sqrt (|∫ x, f x * (counterexPn n g x - counterexPStar g x) ∂unitIntervalMeasure| ^ 2) :=
            (Real.sqrt_sq (abs_nonneg _)).symm
      _ ≤ Real.sqrt (Mf ^ 2 *
            ∫ x, (counterexPn n g x - counterexPStar g x) ^ 2 ∂unitIntervalMeasure) :=
          Real.sqrt_le_sqrt hsq_le
  exact lt_of_le_of_lt hle_sqrt hn

/-- Bounded measurable indicator of `A_n = [0, ε_n]`. -/
def counterexInd (n : ℕ) : BoundedMeasurableObs ℝ where
  toFun := Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator measurableSet_Icc
  bounded' := ⟨1, fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (epsSeq n)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]⟩

/-- Total failure of spectral gap for every `P_n`: `counterexInd n` is fixed by `P_n` on `[0, 1]`
    with positive variance `ε_n (1 - ε_n) > 0`, refuting `Var(P_n g) ≤ θ Var(g)` for every `θ < 1`. -/
theorem P_n_has_no_spectral_gap (n : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, counterexPn n (counterexInd n) x = counterexInd n x) ∧
    (unitVar (counterexInd n) = epsSeq n * (1 - epsSeq n)) ∧
    (0 < unitVar (counterexInd n)) ∧
    (unitVar (counterexPn n (counterexInd n)) = unitVar (counterexInd n)) ∧
    (∀ θ : ℝ, θ < 1 → ¬ (unitVar (counterexPn n (counterexInd n)) ≤ θ * unitVar (counterexInd n))) := by
  have hB_zero : ∫ y in Set.Ioc (epsSeq n) 1, counterexInd n y ∂volume = 0 := by
    have h0 : ∀ y ∈ Set.Ioc (epsSeq n) 1, counterexInd n y = 0 := by
      intro y hy
      change Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ)) y = 0
      exact Set.indicator_of_notMem (fun hyA => by linarith [hy.1, hyA.2]) _
    rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
  have hfix : ∀ x ∈ Set.Icc (0 : ℝ) 1, counterexPn n (counterexInd n) x = counterexInd n x := by
    intro x hx
    unfold counterexPn
    split_ifs with h
    · rfl
    · rw [hB_zero, mul_zero]
      symm
      change Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ)) x = 0
      exact Set.indicator_of_notMem (fun hxA => h hxA.2) _
  have hmean : ∫ y, counterexInd n y ∂unitIntervalMeasure = epsSeq n := by
    change ∫ y in Set.Icc (0 : ℝ) 1, counterexInd n y ∂volume = epsSeq n
    rw [Icc_zero_one_eq_union n,
      setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc
        (integrableOn_An_of_obs n (counterexInd n)) (integrableOn_Bn_of_obs n (counterexInd n)),
      hB_zero, add_zero]
    have hA1 : ∫ y in Set.Icc (0 : ℝ) (epsSeq n), counterexInd n y ∂volume =
        ∫ _y in Set.Icc (0 : ℝ) (epsSeq n), (1 : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      change Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ)) y = 1
      exact Set.indicator_of_mem hy _
    rw [hA1, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (epsSeq_pos n).le]
  have hvar : unitVar (counterexInd n) = epsSeq n * (1 - epsSeq n) := by
    unfold unitVar
    rw [hmean]
    change ∫ x in Set.Icc (0 : ℝ) 1, (counterexInd n x - epsSeq n) ^ 2 ∂volume = _
    let hobs : BoundedMeasurableObs ℝ :=
      (counterexInd n - epsSeq n • (1 : BoundedMeasurableObs ℝ)).pow 2
    have hrew : (fun x => (counterexInd n x - epsSeq n) ^ 2) = fun x => hobs x := by
      funext x; change (counterexInd n x - epsSeq n) ^ 2 = (counterexInd n x - epsSeq n * 1) ^ 2
      rw [mul_one]
    rw [hrew, Icc_zero_one_eq_union n,
      setIntegral_union (disjoint_An_Bn n) measurableSet_Ioc
        (integrableOn_An_of_obs n hobs) (integrableOn_Bn_of_obs n hobs)]
    have hA : ∫ x in Set.Icc (0 : ℝ) (epsSeq n), hobs x ∂volume =
        epsSeq n * (1 - epsSeq n) ^ 2 := by
      have hcongr : ∫ x in Set.Icc (0 : ℝ) (epsSeq n), hobs x ∂volume =
          ∫ _x in Set.Icc (0 : ℝ) (epsSeq n), (1 - epsSeq n) ^ 2 ∂volume := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        change (Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ)) x -
          epsSeq n * 1) ^ 2 = (1 - epsSeq n) ^ 2
        rw [Set.indicator_of_mem hx, mul_one]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (epsSeq_pos n).le]
    have hB : ∫ x in Set.Ioc (epsSeq n) 1, hobs x ∂volume =
        (1 - epsSeq n) * (epsSeq n) ^ 2 := by
      have hcongr : ∫ x in Set.Ioc (epsSeq n) 1, hobs x ∂volume =
          ∫ _x in Set.Ioc (epsSeq n) 1, (epsSeq n) ^ 2 ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        change (Set.indicator (Set.Icc (0 : ℝ) (epsSeq n)) (fun _ => (1 : ℝ)) x -
          epsSeq n * 1) ^ 2 = (epsSeq n) ^ 2
        rw [Set.indicator_of_notMem (fun hxA => by linarith [hx.1, hxA.2]), mul_one]
        ring
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (one_sub_epsSeq_pos n).le]
    rw [hA, hB]; ring
  have hvar_pos : 0 < unitVar (counterexInd n) := by
    rw [hvar]; exact mul_pos (epsSeq_pos n) (one_sub_epsSeq_pos n)
  have hvar_eq : unitVar (counterexPn n (counterexInd n)) = unitVar (counterexInd n) := by
    unfold unitVar
    have hm : ∫ y, counterexPn n (counterexInd n) y ∂unitIntervalMeasure =
        ∫ y, counterexInd n y ∂unitIntervalMeasure :=
      counterexPn_stationary n (counterexInd n)
    rw [hm]
    change ∫ x in Set.Icc (0 : ℝ) 1,
        (counterexPn n (counterexInd n) x - ∫ y, counterexInd n y ∂unitIntervalMeasure) ^ 2 ∂volume =
      ∫ x in Set.Icc (0 : ℝ) 1,
        (counterexInd n x - ∫ y, counterexInd n y ∂unitIntervalMeasure) ^ 2 ∂volume
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [hfix x hx]
  refine ⟨hfix, hvar, hvar_pos, hvar_eq, ?_⟩
  intro θ hθ hle
  rw [hvar_eq] at hle
  nlinarith

/-- **Sharp Strong/Weak-Convergence Obstruction to Spectral-Gap Transfer:**
    On `([0, 1], unitIntervalMeasure)`, the sequence `counterexPn n` of genuine reversible
    stationary Markov operators converges strongly in `L²` (and hence weakly) to the exact
    gap-1 (`θ_* = 0`) projection `counterexPStar`, yet for every `n : ℕ` and every `θ < 1`,
    `counterexPn n` fails to have a spectral gap `θ`. -/
theorem strong_operator_convergence_does_not_transfer_gap :
    (∀ n x, counterexPn n (fun _ => 1) x = 1) ∧
    (∀ n (f : BoundedMeasurableObs ℝ),
      ∫ x, counterexPn n f x ∂unitIntervalMeasure = ∫ x, f x ∂unitIntervalMeasure) ∧
    (∀ n (f g : BoundedMeasurableObs ℝ),
      ∫ x, f x * counterexPn n g x ∂unitIntervalMeasure =
      ∫ x, counterexPn n f x * g x ∂unitIntervalMeasure) ∧
    (∀ (f : BoundedMeasurableObs ℝ), unitVar (counterexPStar f) = 0) ∧
    (∀ (f : BoundedMeasurableObs ℝ), Tendsto (fun n => ∫ x, (counterexPn n f x - counterexPStar f x) ^ 2
      ∂unitIntervalMeasure) atTop (𝓝 0)) ∧
    (∀ (f g : BoundedMeasurableObs ℝ), Tendsto (fun n => ∫ x, f x * counterexPn n g x ∂unitIntervalMeasure)
      atTop (𝓝 (∫ x, f x * counterexPStar g x ∂unitIntervalMeasure))) ∧
    (∀ n θ, θ < 1 → ∃ g : BoundedMeasurableObs ℝ,
      0 < unitVar g ∧ ¬ (unitVar (counterexPn n g) ≤ θ * unitVar g)) := by
  refine ⟨counterexPn_one, counterexPn_stationary, counterexPn_selfAdjoint,
    counterexPStar_var_eq_zero, tendsto_P_n_strong_L2, tendsto_P_n_weak, ?_⟩
  intro n θ hθ
  have h := P_n_has_no_spectral_gap n
  exact ⟨counterexInd n, h.2.2.1, h.2.2.2.2 θ hθ⟩

end StrongConvergenceCounterexample

end

/-! ## Axiom audit -/

#print axioms doobMarkovOp_iterate_selfAdjoint
#print axioms doobMean_compObs_eq_pushforward
#print axioms doobVar_compObs_eq_pushforwardVar
#print axioms doobVar_iterate_eq_compressed_2M
#print axioms compressedOp2M_spec
#print axioms compressedOp2M_quad_eq_doobVar
#print axioms zeroModeH2_iff_compressed_2M_form
#print axioms compressed_2M_not_semigroup_in_general
#print axioms zeroModeH2_of_compressed_form_perturbation
#print axioms canonical_ptc_of_compressed_form_perturbation_and_h1
#print axioms dominated_kernel_schur_perturbation_bound
#print axioms zeroModeH2_of_dominated_kernel_perturbation
#print axioms zeroModeH2_of_pullback_L2_transfer
#print axioms tendsto_P_n_strong_L2
#print axioms tendsto_P_n_weak
#print axioms P_n_has_no_spectral_gap
#print axioms strong_operator_convergence_does_not_transfer_gap

end MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
