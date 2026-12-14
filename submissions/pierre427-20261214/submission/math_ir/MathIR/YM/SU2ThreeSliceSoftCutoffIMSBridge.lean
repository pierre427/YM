/-
  MathIR/YM/SU2ThreeSliceSoftCutoffIMSBridge.lean
  -----------------------------------------------
  P0 (2026-12-02): Soft/Buffered-Cutoff IMS Localization Bridge on Actual `K = pathShiftSym E`,
  Two-Set (`B_inner ⊆ {χ = 1}`, `supp(χ) ⊆ B_supp`) Exterior-Measurable Soft-Cutoff
  Conditional-Variance Replacement & Killed-Chain Link, Concrete Centered-Collar Soft Ramp &
  Explicit `(c_cmp, 1 - r²)` Relative Criterion, and Finite-Chain Buffer Sufficient-Rate Test
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `sliceHaar (spatialTorus3D L)`,
  `VacuumThreeSliceLawWitness.threeSliceLaw E`, `CanonicalTransferOperatorVacuum.groundStateMeasure E`,
  `doobMarkovOp E`, `SU2ThreeSliceBadExteriorVariance.exteriorSigma L B m s`,
  `SU2ThreeSlicePathShiftKilledBridge`, `SU2ThreeSliceTwoShiftVarianceBridge`, and
  `SU2ActualKilledLambdaAndCenteredCollar`):

  1. **Section 1 — Exact Discrete IMS / Agmon Soft-Cutoff Localization on Actual `K = pathShiftSym E`:**
     - `carreDuChampK E χ`: the `K`-Carré du Champ
       `(1 / 2) * (K(χ²) - 2 * χ * K(χ) + χ²)` as a `BoundedMeasurableObs Cfg3`.
     - `carreDuChampK_eq_integral` and `carreDuChampK_nonneg`: exact forward/backward quadratic
       integral representation and pointwise nonnegativity `0 ≤ carreDuChampK E χ p`.
     - `carreDuChampK_liftMid`: for `χ = liftMid φ`,
       `carreDuChampK E (liftMid φ) ((Um, U0), Up) = (1 / 4) * ((φ U0 - φ Um)² + (φ U0 - φ Up)²)`.
     - **`dirichletK_mul_eigenObs_eq_ims`** (EXACT DISCRETE IMS IDENTITY):
       for ANY `χ, F` with `∀ p, pathShiftSym E F p = ℓ * F p`,
       `dirichletK E (χ * F) = (1 - ℓ) * ∫ (χ F)² dμ₃ + (1 / 2) * ∫ (∫ (χ(p) - χ(q))² F(p) F(q) dK_fwd) dμ₃`,
       plus operator form `dirichletK_mul_eigenObs_operator_form` and recovery of the hard-indicator
       case `dirichletK_mul_indThreeSliceObs_eq_restrict`.
     - **`integral_sq_mul_carreDuChampK_eq`** and **`dirichletK_mul_eigenObs_le_carreDuChamp`**:
       exact gap identity showing
       `∫ F² * carreDuChampK E χ dμ₃ - (dirichletK E (χ * F) - (1 - ℓ) * ∫ (χ F)² dμ₃) = (1 / 4) * E[(χ(x) - χ(y))² (F(x) - F(y))²] ≥ 0`,
       yielding the clean IMS upper bound
       `dirichletK E (χ * F) ≤ (1 - ℓ) * ∫ (χ F)² dμ₃ + ∫ F² * carreDuChampK E χ dμ₃`.
     - **`killedLambdaK_support_ims_mass_bound`** (Wave-7 Killed-Chain Link on Outer Support `B_supp`):
       whenever `supp(χ) ⊆ B_supp` (`∀ p ∉ B_supp, χ p = 0`),
       `(killedLambdaK E B_supp - (1 - ℓ)) * ∫ (χ F)² dμ₃ ≤ ∫ F² * carreDuChampK E χ dμ₃`.
       Explicitly distinguishes `B_supp` (where `killedLambdaK` must apply) from `B_inner ⊆ {χ = 1}`.

  2. **Section 2 — Two-Set Exterior-Measurable Soft-Cutoff Conditional-Variance Replacement:**
     - **`condVar_mul_measurable_ae`** and **`condVar_mul_exteriorMeas_ae`**:
       for any `exteriorSigma L B m s`-measurable `χ` and any `F`,
       `Var[χ * F; threeSliceLaw E | exteriorSigma L B m s] =ᵐ[threeSliceLaw E] fun p => (χ p)² * Var[F; threeSliceLaw E | exteriorSigma L B m s] p`.
     - **`badCondVar_le_four_ims_of_softCutoff`** and **`badCondVar_le_four_ims_of_softCutoff_twoSet`**:
       for `B_inner` (`∀ p ∈ B_inner, 1 ≤ |χ p|`) and outer support `B_supp` (`∀ p ∉ B_supp, χ p = 0`),
       `∫ p in B_inner, Var[F | 𝒢_s] dμ₃ ≤ 4 * ((1 - ℓ) * ∫ p in B_supp, (χ p * F p)² dμ₃ + ∫ F² * carreDuChampK E χ dμ₃)`.

  3. **Section 3 — Concrete Centered-Collar Soft Ramp & Explicit `(c_cmp, 1 - r²)` Relative Criterion:**
     - `unitRamp ε₁ ε₂ x := max 0 (min 1 ((x - ε₁) / (ε₂ - ε₁)))` with `[0, 1]` bounds,
       `0`/`1` plateau identities, continuity, and Lipschitz bound `1 / (ε₂ - ε₁)`.
     - `maxPlaqDefect P_ext U` and `collarRampObs P_ext ε₁ ε₂ := liftMid (collarRampSliceObs P_ext ε₁ ε₂)`,
       proved `exteriorSigma L B m s`-measurable, time-reversal symmetric, with explicit two-set
       localization:
       - `B_inner = (wilsonPlaqSetGoodExterior L P_ext ε₂)ᶜ ⊆ {p | collarRampObs P_ext ε₁ ε₂ p = 1}`,
       - `Function.support (collarRampObs P_ext ε₁ ε₂) ⊆ B_supp = (wilsonPlaqSetGoodExterior L P_ext ε₁)ᶜ`,
       and explicit specialization `centeredCollarRampObs` to `centeredCollarExteriorPlaqs L B m s j r`.
     - **`rel_badExteriorCondVar_le_of_softCutoff_ims`** (Two-Set Explicit `(c_cmp, 1 - r²)` Criterion):
       `avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤ (4 * (1 + 2 * ℓ)² / c_cmp) * ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r + (1 / (1 - r²)) * avgCarreDuChampRatio E χ f r)`.

  4. **Section 4 — Finite-Chain Sufficient-Rate Test (`Fin (M + 1)` Linear Buffer Ramp):**
     - `NearestNeighborChain M`, `chainCarreDuChamp`, and `chainRamp M k := 1 - k / M`.
     - **`chainRamp_carreDuChamp_le`**: `chainCarreDuChamp K (chainRamp M) k ≤ 1 / (2 * M²)` for all `k`.
     - **`finiteChain_ims_sufficient_rate_iff`**: retains exact `1 - r²` (NOT replaced by `a`) and
       labels the resulting `M² · c_cmp · (1 - r²) ≥ C / (2 η)` threshold explicitly as a
       **sufficient** rate derived from the pointwise `Γ(chainRamp M) ≤ 1 / (2 M²)` bound (not a
       necessary condition for the finite-chain example).
     - **`oneStep_log_ramp_fails_gap_threshold`**: retains exact `γ_k = 1 - r_k²` and proves that
       conditionally on `0 < γ_k ≤ C_γ * a_k` (which holds whenever `1 - r_k² ~ a_k` or
       `1 - r_k² ≪ a_k`), `Γ_bd k ≥ c₀ / Real.log (1 / a k)` and `0 < c_cmp k ≤ C_cmp` imply
       `Γ_bd k / (c_cmp k * γ_k) → +∞`.

  classification: derived_lemma (discrete IMS / Agmon soft-cutoff localization identity and upper
    bound on actual `K = pathShiftSym E`, two-set exterior-measurable soft-cutoff conditional-variance
    replacement & killed-chain support link, centered-collar soft ramp & explicit `(c_cmp, 1 - r²)`
    relative criterion, and finite-chain buffer sufficient-rate test).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT claim a uniform small `BadVar / TotalExteriorVar` ratio from unweighted bad
    probability, `exp(-O(β L³))`, or shifted Dirichlet energy.
  - Does NOT claim necessity of the `M² · c_cmp · (1 - r²) ≫ 1` finite-chain rate (only sufficiency
    from the pointwise `1 / (2 M²)` Carré du Champ upper bound).
  - Does NOT replace `1 - r²` by `a` unconditionally (the `a`-comparison in Section 4 is explicitly
    conditional on `γ_k ≤ C_γ * a_k`).
  - Does NOT prove a cutoff-uniform lower comparator `c_cmp(a)`, a killed-chain lower bound on
    `B_supp`, or buffer-support eigenfunction nonconcentration for 4D SU(2) Wilson gauge theory.
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge
import MathIR.YM.SU2ActualKilledLambdaAndCenteredCollarBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonExteriorLowerComparator
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ActualKilledLambdaAndCenteredCollar

namespace MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge

noncomputable section

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

private lemma memLp_obs_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : BoundedMeasurableObs Ω) :
    MemLp (fun p : Ω => G p) 2 μ := by
  rcases G.bounded' with ⟨M, hM⟩
  exact MemLp.of_bound G.measurable'.aestronglyMeasurable M
    (Eventually.of_forall fun p => by
      change ‖G p‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hM p)

-- ============================================================================
-- Section 1: Exact Discrete IMS / Agmon Soft-Cutoff Localization on Actual K
-- ============================================================================

section DiscreteIMS

/-- The Carré du Champ (`K`-gradient squared) of `χ : BoundedMeasurableObs Cfg3`
    under the actual symmetrized Wilson path-shift operator `K = pathShiftSym E`:
    `Γ_K(χ)(p) = (1 / 2) * (K(χ²)(p) - 2 * χ(p) * K(χ)(p) + χ(p)²)`. -/
def carreDuChampK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 :=
  (1 / 2 : ℝ) • (pathShiftSym E (χ * χ) - (2 : ℝ) • (χ * pathShiftSym E χ) + χ * χ)

lemma carreDuChampK_apply (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    carreDuChampK E χ p =
      (1 / 2 : ℝ) * (pathShiftSym E (χ * χ) p - 2 * χ p * pathShiftSym E χ p + (χ p) ^ 2) := by
  change (1 / 2 : ℝ) *
      (pathShiftSym E (χ * χ) p - 2 * (χ p * pathShiftSym E χ p) + χ p * χ p) = _
  ring

private lemma integral_smul_sliceFwdObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (H : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    ∫ V, (c • sliceFwdObs H p.1.2 p.2) V ∂(doobKernelK E p.2) = c * pathShiftFwd E H p := by
  change ∫ V, c * sliceFwdObs H p.1.2 p.2 V ∂(doobKernelK E p.2) = _
  rw [integral_const_mul]
  congr 1
  exact (pathShiftFwd_eq_integral_doobKernelK E H p).symm

/-- Forward-shift quadratic integral representation:
    `∫ V, (χ((U0, Up), V) - χ p)² ∂(doobKernelK E p.2) = S(χ²)(p) - 2 χ(p) S(χ)(p) + χ(p)²`. -/
lemma integral_fwd_sub_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    ∫ V, (χ ((p.1.2, p.2), V) - χ p) ^ 2 ∂(doobKernelK E p.2) =
      pathShiftFwd E (χ * χ) p - 2 * χ p * pathShiftFwd E χ p + (χ p) ^ 2 := by
  let g1 : BoundedMeasurableObs Cfg := sliceFwdObs (χ * χ) p.1.2 p.2
  let g2 : BoundedMeasurableObs Cfg := (-2 * χ p) • sliceFwdObs χ p.1.2 p.2
  have hexp : (fun V : Cfg => (χ ((p.1.2, p.2), V) - χ p) ^ 2) =
      fun V => (g1 + g2) V + (χ p) ^ 2 := by
    funext V
    change (χ ((p.1.2, p.2), V) - χ p) ^ 2 =
      (χ ((p.1.2, p.2), V) * χ ((p.1.2, p.2), V) + (-2 * χ p) * χ ((p.1.2, p.2), V)) + (χ p) ^ 2
    ring
  rw [hexp, integral_add ((g1 + g2).integrable _) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have h12 : ∫ V, (g1 + g2) V ∂(doobKernelK E p.2) =
      pathShiftFwd E (χ * χ) p + (-2 * χ p) * pathShiftFwd E χ p := by
    change ∫ V, (g1 V + g2 V) ∂(doobKernelK E p.2) = _
    rw [integral_add (g1.integrable _) (g2.integrable _)]
    have hg1 : ∫ V, g1 V ∂(doobKernelK E p.2) = pathShiftFwd E (χ * χ) p :=
      (pathShiftFwd_eq_integral_doobKernelK E (χ * χ) p).symm
    have hg2 : ∫ V, g2 V ∂(doobKernelK E p.2) = (-2 * χ p) * pathShiftFwd E χ p :=
      integral_smul_sliceFwdObs E (-2 * χ p) χ p
    rw [hg1, hg2]
  rw [h12]
  ring

/-- Backward-shift quadratic integral representation:
    `∫ W, (χ((W, Um), U0) - χ p)² ∂(doobKernelK E p.1.1) = S*(χ²)(p) - 2 χ(p) S*(χ)(p) + χ(p)²`. -/
lemma integral_bwd_sub_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    ∫ W, (χ ((W, p.1.1), p.1.2) - χ p) ^ 2 ∂(doobKernelK E p.1.1) =
      pathShiftBwd E (χ * χ) p - 2 * χ p * pathShiftBwd E χ p + (χ p) ^ 2 := by
  let g1 : BoundedMeasurableObs Cfg := sliceBwdObs (χ * χ) p.1.1 p.1.2
  let g2 : BoundedMeasurableObs Cfg := (-2 * χ p) • sliceBwdObs χ p.1.1 p.1.2
  have hexp : (fun W : Cfg => (χ ((W, p.1.1), p.1.2) - χ p) ^ 2) =
      fun W => (g1 + g2) W + (χ p) ^ 2 := by
    funext W
    change (χ ((W, p.1.1), p.1.2) - χ p) ^ 2 =
      (χ ((W, p.1.1), p.1.2) * χ ((W, p.1.1), p.1.2) + (-2 * χ p) * χ ((W, p.1.1), p.1.2)) +
        (χ p) ^ 2
    ring
  rw [hexp, integral_add ((g1 + g2).integrable _) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have h12 : ∫ W, (g1 + g2) W ∂(doobKernelK E p.1.1) =
      pathShiftBwd E (χ * χ) p + (-2 * χ p) * pathShiftBwd E χ p := by
    change ∫ W, (g1 W + g2 W) ∂(doobKernelK E p.1.1) = _
    rw [integral_add (g1.integrable _) (g2.integrable _)]
    have hg1 : ∫ W, g1 W ∂(doobKernelK E p.1.1) = pathShiftBwd E (χ * χ) p :=
      (pathShiftBwd_eq_integral_doobKernelK E (χ * χ) p).symm
    have hg2 : ∫ W, g2 W ∂(doobKernelK E p.1.1) = (-2 * χ p) * pathShiftBwd E χ p := by
      change ∫ W, (-2 * χ p) * sliceBwdObs χ p.1.1 p.1.2 W ∂(doobKernelK E p.1.1) = _
      rw [integral_const_mul]
      congr 1
      exact (pathShiftBwd_eq_integral_doobKernelK E χ p).symm
    rw [hg1, hg2]
  rw [h12]
  ring

/-- Exact integral representation of `carreDuChampK E χ p`:
    `Γ_K(χ)(p) = (1 / 4) * (E_fwd[(χ(q) - χ(p))²] + E_bwd[(χ(q) - χ(p))²])`. -/
theorem carreDuChampK_eq_integral (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    carreDuChampK E χ p =
      (1 / 4 : ℝ) *
        ((∫ V, (χ ((p.1.2, p.2), V) - χ p) ^ 2 ∂(doobKernelK E p.2)) +
          ∫ W, (χ ((W, p.1.1), p.1.2) - χ p) ^ 2 ∂(doobKernelK E p.1.1)) := by
  rw [carreDuChampK_apply, integral_fwd_sub_sq, integral_bwd_sub_sq,
    pathShiftSym_apply, pathShiftSym_apply]
  ring

/-- Pointwise nonnegativity of the Carré du Champ: `0 ≤ carreDuChampK E χ p`. -/
theorem carreDuChampK_nonneg (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    0 ≤ carreDuChampK E χ p := by
  rw [carreDuChampK_eq_integral]
  refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
  · exact integral_nonneg fun _ => sq_nonneg _
  · exact integral_nonneg fun _ => sq_nonneg _

/-- Exact middle-slice evaluation of `carreDuChampK`:
    for `χ = liftMid φ`,
    `carreDuChampK E (liftMid φ) ((Um, U0), Up) = (1 / 4) * ((φ U0 - φ Um)² + (φ U0 - φ Up)²)`. -/
theorem carreDuChampK_liftMid (E : PrincipalEigenpair (spatialTorus3D L) β)
    (φ : BoundedMeasurableObs Cfg) (Um U0 Up : Cfg) :
    carreDuChampK E (liftMid φ) ((Um, U0), Up) =
      (1 / 4 : ℝ) * ((φ U0 - φ Um) ^ 2 + (φ U0 - φ Up) ^ 2) := by
  have hsq : liftMid φ * liftMid φ = liftMid (φ * φ) := by
    ext p; rfl
  rw [carreDuChampK_apply, hsq, pathShiftSym_liftMid, pathShiftSym_liftMid]
  change (1 / 2 : ℝ) *
      ((1 / 2 : ℝ) * (φ Um * φ Um + φ Up * φ Up) -
        2 * φ U0 * ((1 / 2 : ℝ) * (φ Um + φ Up)) + (φ U0) ^ 2) = _
  ring

/-- Helper: `∫ p, A p * pathShiftSym E B p ∂μ₃ = (1 / 2) * (∫ A * S B + ∫ B * S A)`. -/
private lemma l2Inner_pathShiftSym_eq_fwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (A B : BoundedMeasurableObs Cfg3) :
    ∫ p, A p * pathShiftSym E B p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) *
        ((∫ p, A p * pathShiftFwd E B p ∂(threeSliceLaw E)) +
          ∫ p, B p * pathShiftFwd E A p ∂(threeSliceLaw E)) := by
  have hrew : (fun p => A p * pathShiftSym E B p) =
      fun p => (1 / 2 : ℝ) * ((A * pathShiftFwd E B) p + (A * pathShiftBwd E B) p) := by
    funext p
    rw [pathShiftSym_apply]
    change A p * _ = (1 / 2 : ℝ) * (A p * _ + A p * _)
    ring
  rw [hrew, integral_const_mul,
    integral_add ((A * pathShiftFwd E B).integrable _) ((A * pathShiftBwd E B).integrable _)]
  have hadj : ∫ p, (A * pathShiftBwd E B) p ∂(threeSliceLaw E) =
      ∫ p, B p * pathShiftFwd E A p ∂(threeSliceLaw E) := by
    have hcomm : (fun p => (A * pathShiftBwd E B) p) = fun p => pathShiftBwd E B p * A p := by
      funext p; change A p * _ = _; ring
    rw [hcomm, ← l2Inner_pathShiftFwd_eq_pathShiftBwd E B A]
  rw [hadj]
  rfl

/-- **Exact Discrete IMS Identity (Operator Form):**
    For any `χ, F : BoundedMeasurableObs Cfg3` with `∀ p, pathShiftSym E F p = ℓ * F p`:
    `dirichletK E (χ * F) = (1 - ℓ) * ∫ (χ F)² dμ₃ + (1 / 2) * (∫ χ² F K F + ∫ F K(χ² F) - 2 ∫ χ F K(χ F))`. -/
theorem dirichletK_mul_eigenObs_operator_form (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    dirichletK E (χ * F) =
      (1 - ℓ) * (∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E)) +
        (1 / 2 : ℝ) *
          ((∫ p, (χ p) ^ 2 * F p * pathShiftSym E F p ∂(threeSliceLaw E)) +
            (∫ p, F p * pathShiftSym E (χ * χ * F) p ∂(threeSliceLaw E)) -
            2 * ∫ p, χ p * F p * pathShiftSym E (χ * F) p ∂(threeSliceLaw E)) := by
  unfold dirichletK
  have h1 : (fun p => (χ * F) p * ((χ * F) p - pathShiftSym E (χ * F) p)) =
      fun p => ((χ * F) * (χ * F)) p - ((χ * F) * pathShiftSym E (χ * F)) p := by
    funext p
    change (χ p * F p) * (χ p * F p - pathShiftSym E (χ * F) p) =
      (χ p * F p) * (χ p * F p) - (χ p * F p) * pathShiftSym E (χ * F) p
    ring
  rw [h1, integral_sub (((χ * F) * (χ * F)).integrable _)
    (((χ * F) * pathShiftSym E (χ * F)).integrable _)]
  have hsq : ∫ p, ((χ * F) * (χ * F)) p ∂(threeSliceLaw E) =
      ∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      change (χ p * F p) * (χ p * F p) = (χ p * F p) ^ 2; ring)
  have hcross1 : ∫ p, (χ p) ^ 2 * F p * pathShiftSym E F p ∂(threeSliceLaw E) =
      ℓ * ∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E) := by
    have hrew : (fun p => (χ p) ^ 2 * F p * pathShiftSym E F p) =
        fun p => ℓ * (χ p * F p) ^ 2 := by
      funext p; rw [hF p]; ring
    rw [hrew, integral_const_mul]
  have hcross2 : ∫ p, F p * pathShiftSym E (χ * χ * F) p ∂(threeSliceLaw E) =
      ∫ p, (χ p) ^ 2 * F p * pathShiftSym E F p ∂(threeSliceLaw E) := by
    rw [pathShiftSym_selfAdjoint E F (χ * χ * F)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change pathShiftSym E F p * (χ p * χ p * F p) = (χ p) ^ 2 * F p * pathShiftSym E F p
    ring
  have hcross3 : ∫ p, ((χ * F) * pathShiftSym E (χ * F)) p ∂(threeSliceLaw E) =
      ∫ p, χ p * F p * pathShiftSym E (χ * F) p ∂(threeSliceLaw E) := rfl
  rw [hsq, hcross3, hcross2, hcross1]
  ring

private lemma inner_ims_fwd_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    ∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V) ∂(doobKernelK E p.2) =
      ((χ * χ * F) p * pathShiftFwd E F p + F p * pathShiftFwd E (χ * χ * F) p) -
        2 * ((χ * F) p * pathShiftFwd E (χ * F) p) := by
  let g1 : BoundedMeasurableObs Cfg := ((χ * χ * F) p) • sliceFwdObs F p.1.2 p.2
  let g2 : BoundedMeasurableObs Cfg := (F p) • sliceFwdObs (χ * χ * F) p.1.2 p.2
  let g3 : BoundedMeasurableObs Cfg := (2 * (χ * F) p) • sliceFwdObs (χ * F) p.1.2 p.2
  have hexp : (fun V : Cfg =>
        (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V)) =
      fun V => (g1 + g2) V - g3 V := by
    funext V
    change (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V) =
      ((χ p * χ p * F p) * F ((p.1.2, p.2), V) +
        F p * (χ ((p.1.2, p.2), V) * χ ((p.1.2, p.2), V) * F ((p.1.2, p.2), V))) -
      (2 * (χ p * F p)) * (χ ((p.1.2, p.2), V) * F ((p.1.2, p.2), V))
    ring
  rw [hexp, integral_sub ((g1 + g2).integrable _) (g3.integrable _)]
  have h12 : ∫ V, (g1 + g2) V ∂(doobKernelK E p.2) =
      (χ * χ * F) p * pathShiftFwd E F p + F p * pathShiftFwd E (χ * χ * F) p := by
    change ∫ V, (g1 V + g2 V) ∂(doobKernelK E p.2) = _
    rw [integral_add (g1.integrable _) (g2.integrable _),
      integral_smul_sliceFwdObs, integral_smul_sliceFwdObs]
  have h3 : ∫ V, g3 V ∂(doobKernelK E p.2) = 2 * ((χ * F) p * pathShiftFwd E (χ * F) p) := by
    rw [integral_smul_sliceFwdObs]; ring
  rw [h12, h3]

private lemma inner_carre_fwd_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    ∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2)
        ∂(doobKernelK E p.2) =
      (((F * F) p * pathShiftFwd E (χ * χ) p + (χ * χ) p * pathShiftFwd E (F * F) p) -
        2 * ((χ * F * F) p * pathShiftFwd E χ p + χ p * pathShiftFwd E (χ * F * F) p)) +
      ((χ * χ * F * F) p * pathShiftFwd E 1 p +
        (1 : BoundedMeasurableObs Cfg3) p * pathShiftFwd E (χ * χ * F * F) p) := by
  let g1 : BoundedMeasurableObs Cfg := ((F * F) p) • sliceFwdObs (χ * χ) p.1.2 p.2
  let g2 : BoundedMeasurableObs Cfg := ((χ * χ) p) • sliceFwdObs (F * F) p.1.2 p.2
  let g3 : BoundedMeasurableObs Cfg := (2 * (χ * F * F) p) • sliceFwdObs χ p.1.2 p.2
  let g4 : BoundedMeasurableObs Cfg := (2 * χ p) • sliceFwdObs (χ * F * F) p.1.2 p.2
  let g5 : BoundedMeasurableObs Cfg := ((χ * χ * F * F) p) • sliceFwdObs 1 p.1.2 p.2
  let g6 : BoundedMeasurableObs Cfg := (1 : ℝ) • sliceFwdObs (χ * χ * F * F) p.1.2 p.2
  have hexp : (fun V : Cfg =>
        (χ p - χ ((p.1.2, p.2), V)) ^ 2 * ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2)) =
      fun V => (((g1 + g2) - (g3 + g4)) + (g5 + g6)) V := by
    funext V
    change (χ p - χ ((p.1.2, p.2), V)) ^ 2 * ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2) =
      (((F p * F p) * (χ ((p.1.2, p.2), V) * χ ((p.1.2, p.2), V)) +
        (χ p * χ p) * (F ((p.1.2, p.2), V) * F ((p.1.2, p.2), V))) -
      ((2 * (χ p * F p * F p)) * χ ((p.1.2, p.2), V) +
        (2 * χ p) * (χ ((p.1.2, p.2), V) * F ((p.1.2, p.2), V) * F ((p.1.2, p.2), V)))) +
      ((χ p * χ p * F p * F p) * 1 +
        1 * (χ ((p.1.2, p.2), V) * χ ((p.1.2, p.2), V) * F ((p.1.2, p.2), V) *
          F ((p.1.2, p.2), V)))
    ring
  rw [hexp]
  have hi : ∀ (A B : BoundedMeasurableObs Cfg),
      ∫ V, (A + B) V ∂(doobKernelK E p.2) =
        (∫ V, A V ∂(doobKernelK E p.2)) + ∫ V, B V ∂(doobKernelK E p.2) := fun A B =>
    integral_add (A.integrable _) (B.integrable _)
  have hsub : ∀ (A B : BoundedMeasurableObs Cfg),
      ∫ V, (A - B) V ∂(doobKernelK E p.2) =
        (∫ V, A V ∂(doobKernelK E p.2)) - ∫ V, B V ∂(doobKernelK E p.2) := fun A B =>
    integral_sub (A.integrable _) (B.integrable _)
  rw [hi, hsub, hi, hi, hi]
  simp only [g1, g2, g3, g4, g5, g6, integral_smul_sliceFwdObs]
  change _ = _ + (_ + 1 * pathShiftFwd E (χ * χ * F * F) p)
  ring

/-- **EXACT DISCRETE IMS IDENTITY (Forward-Shift Edge Form):**
    For any `χ, F : BoundedMeasurableObs Cfg3` with `∀ p, pathShiftSym E F p = ℓ * F p`:
    `dirichletK E (χ * F) = (1 - ℓ) * ∫ (χ F)² dμ₃ + (1 / 2) * E[(χ(p) - χ(q))² F(p) F(q)]`. -/
theorem dirichletK_mul_eigenObs_eq_ims (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    dirichletK E (χ * F) =
      (1 - ℓ) * (∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E)) +
        (1 / 2 : ℝ) *
          ∫ p, (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V)
            ∂(doobKernelK E p.2)) ∂(threeSliceLaw E) := by
  rw [dirichletK_mul_eigenObs_operator_form E χ F ℓ hF]
  congr 1
  simp_rw [inner_ims_fwd_eq E χ F]
  let A1 := (χ * χ * F) * pathShiftFwd E F
  let A2 := F * pathShiftFwd E (χ * χ * F)
  let A3 := (χ * F) * pathShiftFwd E (χ * F)
  have hRHS_rew :
      (fun p => ((χ * χ * F) p * pathShiftFwd E F p + F p * pathShiftFwd E (χ * χ * F) p) -
          2 * ((χ * F) p * pathShiftFwd E (χ * F) p)) =
      fun p => ((A1 + A2) - (2 : ℝ) • A3) p := by
    funext p; rfl
  rw [hRHS_rew]
  have hsub3 : ∫ p, ((A1 + A2) - (2 : ℝ) • A3) p ∂(threeSliceLaw E) =
      (∫ p, (A1 + A2) p ∂(threeSliceLaw E)) - ∫ p, ((2 : ℝ) • A3) p ∂(threeSliceLaw E) :=
    integral_sub ((A1 + A2).integrable _) (((2 : ℝ) • A3).integrable _)
  have hadd3 : ∫ p, (A1 + A2) p ∂(threeSliceLaw E) =
      (∫ p, A1 p ∂(threeSliceLaw E)) + ∫ p, A2 p ∂(threeSliceLaw E) :=
    integral_add (A1.integrable _) (A2.integrable _)
  have h2A3 : ∫ p, ((2 : ℝ) • A3) p ∂(threeSliceLaw E) = 2 * ∫ p, A3 p ∂(threeSliceLaw E) :=
    integral_const_mul 2 _
  rw [hsub3, hadd3, h2A3]
  have hs1 := l2Inner_pathShiftSym_eq_fwd E (χ * χ * F) F
  have hs2 := l2Inner_pathShiftSym_eq_fwd E F (χ * χ * F)
  have hs3 := l2Inner_pathShiftSym_eq_fwd E (χ * F) (χ * F)
  have heq1 : ∫ p, (χ p) ^ 2 * F p * pathShiftSym E F p ∂(threeSliceLaw E) =
      ∫ p, (χ * χ * F) p * pathShiftSym E F p ∂(threeSliceLaw E) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      change (χ p) ^ 2 * F p * _ = (χ p * χ p * F p) * _; ring)
  have heq3 : ∫ p, χ p * F p * pathShiftSym E (χ * F) p ∂(threeSliceLaw E) =
      ∫ p, (χ * F) p * pathShiftSym E (χ * F) p ∂(threeSliceLaw E) := rfl
  rw [heq1, heq3, hs1, hs2, hs3]
  change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((∫ p, A1 p ∂_) + ∫ p, A2 p ∂_) +
      (1 / 2 : ℝ) * ((∫ p, A2 p ∂_) + ∫ p, A1 p ∂_) -
      2 * ((1 / 2 : ℝ) * ((∫ p, A3 p ∂_) + ∫ p, A3 p ∂_))) = _
  ring

/-- **Exact Forward-Shift Edge Form of `∫ F² · Γ_K(χ)`:**
    `∫ p, (F p)² * carreDuChampK E χ p ∂μ₃ = (1 / 4) * E[(χ(p) - χ(q))² * (F(p)² + F(q)²)]`. -/
theorem integral_sq_mul_carreDuChampK_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) :
    ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) =
      (1 / 4 : ℝ) *
        ∫ p, (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 *
            ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2) ∂(doobKernelK E p.2)) ∂(threeSliceLaw E) := by
  have hLHS : ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) *
        ((∫ p, (F * F) p * pathShiftSym E (χ * χ) p ∂(threeSliceLaw E)) -
          2 * (∫ p, (χ * F * F) p * pathShiftSym E χ p ∂(threeSliceLaw E)) +
          ∫ p, (χ * χ * F * F) p ∂(threeSliceLaw E)) := by
    have hrew : (fun p => (F p) ^ 2 * carreDuChampK E χ p) =
        fun p => (1 / 2 : ℝ) *
          ((((F * F) * pathShiftSym E (χ * χ)) p - 2 * ((χ * F * F) * pathShiftSym E χ) p) +
            (χ * χ * F * F) p) := by
      funext p
      rw [carreDuChampK_apply]
      change (F p) ^ 2 * _ = (1 / 2 : ℝ) *
        (((F p * F p) * _ - 2 * ((χ p * F p * F p) * _)) + (χ p * χ p * F p * F p))
      ring
    have hsub_int : Integrable (fun p => ((F * F) * pathShiftSym E (χ * χ)) p -
        2 * ((χ * F * F) * pathShiftSym E χ) p) (threeSliceLaw E) :=
      (((F * F) * pathShiftSym E (χ * χ)).integrable _).sub
        ((((χ * F * F) * pathShiftSym E χ).integrable _).const_mul 2)
    rw [hrew, integral_const_mul, integral_add hsub_int ((χ * χ * F * F).integrable _),
      integral_sub (((F * F) * pathShiftSym E (χ * χ)).integrable _)
        ((((χ * F * F) * pathShiftSym E χ).integrable _).const_mul 2),
      integral_const_mul]
    rfl
  have hstat : ∫ p, (χ * χ * F * F) p ∂(threeSliceLaw E) =
      (1 / 2 : ℝ) *
        ((∫ p, (χ * χ * F * F) p * pathShiftFwd E 1 p ∂(threeSliceLaw E)) +
          ∫ p, (1 : BoundedMeasurableObs Cfg3) p * pathShiftFwd E (χ * χ * F * F) p
            ∂(threeSliceLaw E)) := by
    rw [pathShiftFwd_one]
    have h1 : ∫ p, (χ * χ * F * F) p * (1 : BoundedMeasurableObs Cfg3) p ∂(threeSliceLaw E) =
        ∫ p, (χ * χ * F * F) p ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by
        change (χ * χ * F * F) p * 1 = _; ring)
    have h2 : ∫ p, (1 : BoundedMeasurableObs Cfg3) p * pathShiftFwd E (χ * χ * F * F) p
          ∂(threeSliceLaw E) =
        ∫ p, (χ * χ * F * F) p ∂(threeSliceLaw E) := by
      have h2' : ∫ p, (1 : BoundedMeasurableObs Cfg3) p * pathShiftFwd E (χ * χ * F * F) p
            ∂(threeSliceLaw E) =
          ∫ p, pathShiftFwd E (χ * χ * F * F) p ∂(threeSliceLaw E) :=
        integral_congr_ae (Eventually.of_forall fun p => by change 1 * _ = _; ring)
      rw [h2', integral_pathShiftFwd]
    rw [h1, h2]
    ring
  simp_rw [inner_carre_fwd_eq E χ F]
  let T1 := (F * F) * pathShiftFwd E (χ * χ)
  let T2 := (χ * χ) * pathShiftFwd E (F * F)
  let T3 := (χ * F * F) * pathShiftFwd E χ
  let T4 := χ * pathShiftFwd E (χ * F * F)
  let T5 := (χ * χ * F * F) * pathShiftFwd E 1
  let T6 := (1 : BoundedMeasurableObs Cfg3) * pathShiftFwd E (χ * χ * F * F)
  have hRHS_rew :
      (fun p => (((F * F) p * pathShiftFwd E (χ * χ) p + (χ * χ) p * pathShiftFwd E (F * F) p) -
          2 * ((χ * F * F) p * pathShiftFwd E χ p + χ p * pathShiftFwd E (χ * F * F) p)) +
        ((χ * χ * F * F) p * pathShiftFwd E 1 p +
          (1 : BoundedMeasurableObs Cfg3) p * pathShiftFwd E (χ * χ * F * F) p)) =
      fun p => (((T1 + T2) - (2 : ℝ) • (T3 + T4)) + (T5 + T6)) p := by
    funext p; rfl
  rw [hRHS_rew]
  have hi3 : ∀ (A B : BoundedMeasurableObs Cfg3),
      ∫ p, (A + B) p ∂(threeSliceLaw E) =
        (∫ p, A p ∂(threeSliceLaw E)) + ∫ p, B p ∂(threeSliceLaw E) := fun A B =>
    integral_add (A.integrable _) (B.integrable _)
  have hsub3 : ∀ (A B : BoundedMeasurableObs Cfg3),
      ∫ p, (A - B) p ∂(threeSliceLaw E) =
        (∫ p, A p ∂(threeSliceLaw E)) - ∫ p, B p ∂(threeSliceLaw E) := fun A B =>
    integral_sub (A.integrable _) (B.integrable _)
  have hsmul3 : ∀ (c : ℝ) (A : BoundedMeasurableObs Cfg3),
      ∫ p, (c • A) p ∂(threeSliceLaw E) = c * ∫ p, A p ∂(threeSliceLaw E) := fun c A =>
    integral_const_mul c _
  rw [hi3, hsub3, hi3, hsmul3, hi3, hi3]
  rw [hLHS, l2Inner_pathShiftSym_eq_fwd E (F * F) (χ * χ),
    l2Inner_pathShiftSym_eq_fwd E (χ * F * F) χ, hstat]
  change (1 / 2 : ℝ) * (((1 / 2 : ℝ) * ((∫ p, T1 p ∂_) + ∫ p, T2 p ∂_) -
      2 * ((1 / 2 : ℝ) * ((∫ p, T3 p ∂_) + ∫ p, T4 p ∂_))) +
      (1 / 2 : ℝ) * ((∫ p, T5 p ∂_) + ∫ p, T6 p ∂_)) = _
  ring

/-- **EXACT IMS GAP IDENTITY & UPPER BOUND (`dirichletK_mul_eigenObs_le_carreDuChamp`):**
    For ANY `χ, F : BoundedMeasurableObs Cfg3` with `∀ p, pathShiftSym E F p = ℓ * F p`:
    `dirichletK E (χ * F) ≤ (1 - ℓ) * ∫ p, (χ p * F p)² ∂μ₃ + ∫ p, (F p)² * carreDuChampK E χ p ∂μ₃`.
    Moreover, the slack equals `(1 / 4) * E[(χ(p) - χ(q))² * (F(p) - F(q))²] ≥ 0`. -/
theorem dirichletK_mul_eigenObs_le_carreDuChamp (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    dirichletK E (χ * F) ≤
      (1 - ℓ) * (∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) := by
  rw [dirichletK_mul_eigenObs_eq_ims E χ F ℓ hF, integral_sq_mul_carreDuChampK_eq E χ F]
  have hle :
      (1 / 2 : ℝ) *
          ∫ p, (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V)
            ∂(doobKernelK E p.2)) ∂(threeSliceLaw E) ≤
        (1 / 4 : ℝ) *
          ∫ p, (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 *
              ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2) ∂(doobKernelK E p.2)) ∂(threeSliceLaw E) := by
    have hpt : ∀ p : Cfg3,
        (1 / 2 : ℝ) * (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V)
            ∂(doobKernelK E p.2)) ≤
          (1 / 4 : ℝ) * (∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 *
              ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2) ∂(doobKernelK E p.2)) := by
      intro p
      rw [← integral_const_mul, ← integral_const_mul]
      have hintL : Integrable (fun V => (1 / 2 : ℝ) *
          ((χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V))) (doobKernelK E p.2) := by
        let G : BoundedMeasurableObs Cfg :=
          (1 / 2 : ℝ) • (((χ p) • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs χ p.1.2 p.2) *
            ((χ p) • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs χ p.1.2 p.2) *
            ((F p) • sliceFwdObs F p.1.2 p.2))
        refine (G.integrable _).congr (Eventually.of_forall fun V => ?_)
        change (1 / 2 : ℝ) * ((χ p * 1 - χ ((p.1.2, p.2), V)) * (χ p * 1 - χ ((p.1.2, p.2), V)) *
          (F p * F ((p.1.2, p.2), V))) = _
        ring
      have hintR : Integrable (fun V => (1 / 4 : ℝ) *
          ((χ p - χ ((p.1.2, p.2), V)) ^ 2 * ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2)))
          (doobKernelK E p.2) := by
        let G : BoundedMeasurableObs Cfg :=
          (1 / 4 : ℝ) • (((χ p) • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs χ p.1.2 p.2) *
            ((χ p) • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs χ p.1.2 p.2) *
            (((F p) ^ 2) • (1 : BoundedMeasurableObs Cfg) + sliceFwdObs (F * F) p.1.2 p.2))
        refine (G.integrable _).congr (Eventually.of_forall fun V => ?_)
        change (1 / 4 : ℝ) * ((χ p * 1 - χ ((p.1.2, p.2), V)) * (χ p * 1 - χ ((p.1.2, p.2), V)) *
          ((F p) ^ 2 * 1 + F ((p.1.2, p.2), V) * F ((p.1.2, p.2), V))) = _
        ring
      refine integral_mono hintL hintR fun V => ?_
      have hsq : 0 ≤ (χ p - χ ((p.1.2, p.2), V)) ^ 2 * (F p - F ((p.1.2, p.2), V)) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hintL_out : Integrable (fun p => (1 / 2 : ℝ) *
        ∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * F p * F ((p.1.2, p.2), V) ∂(doobKernelK E p.2))
        (threeSliceLaw E) := by
      let H : BoundedMeasurableObs Cfg3 :=
        (1 / 2 : ℝ) • (((χ * χ * F) * pathShiftFwd E F + F * pathShiftFwd E (χ * χ * F)) -
          (2 : ℝ) • ((χ * F) * pathShiftFwd E (χ * F)))
      refine (H.integrable _).congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [inner_ims_fwd_eq E χ F p]
      rfl
    have hintR_out : Integrable (fun p => (1 / 4 : ℝ) *
        ∫ V, (χ p - χ ((p.1.2, p.2), V)) ^ 2 * ((F p) ^ 2 + (F ((p.1.2, p.2), V)) ^ 2)
          ∂(doobKernelK E p.2)) (threeSliceLaw E) := by
      let H : BoundedMeasurableObs Cfg3 :=
        (1 / 4 : ℝ) •
          ((((F * F) * pathShiftFwd E (χ * χ) + (χ * χ) * pathShiftFwd E (F * F)) -
            (2 : ℝ) • ((χ * F * F) * pathShiftFwd E χ + χ * pathShiftFwd E (χ * F * F))) +
          ((χ * χ * F * F) * pathShiftFwd E 1 +
            (1 : BoundedMeasurableObs Cfg3) * pathShiftFwd E (χ * χ * F * F)))
      refine (H.integrable _).congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [inner_carre_fwd_eq E χ F p]
      rfl
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono hintL_out hintR_out hpt
  linarith

/-- Hard-indicator specialization: taking `χ = indThreeSliceObs S hS` recovers
    `dirichletK_restrict_eigenObs` identically (`indThreeSliceObs S hS * F = restrictObs S hS F`). -/
theorem dirichletK_mul_indThreeSliceObs_eq_restrict (E : PrincipalEigenpair (spatialTorus3D L) β)
    (S : Set Cfg3) (hS : MeasurableSet S)
    (F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    dirichletK E (indThreeSliceObs S hS * F) =
      (1 - ℓ) * (∫ p in S, (F p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p in S, F p * pathShiftSym E (restrictObs Sᶜ hS.compl F) p ∂(threeSliceLaw E) := by
  have hmul : indThreeSliceObs S hS * F = restrictObs S hS F := by
    ext p
    by_cases hp : p ∈ S
    · change S.indicator (fun _ => (1 : ℝ)) p * F p = _
      simp [restrictObs_apply, hp]
    · change S.indicator (fun _ => (1 : ℝ)) p * F p = _
      simp [restrictObs_apply, hp]
  rw [hmul]
  exact dirichletK_restrict_eigenObs E S hS F ℓ hF

/-- **Wave-7 Killed-Chain Link on Outer Support `B_supp`:**
    Whenever `χ` is supported in `B_supp` (`∀ p ∉ B_supp, χ p = 0`) and `K F = ℓ F`:
    `(killedLambdaK E B_supp - (1 - ℓ)) * ∫ p, (χ p * F p)² ∂μ₃ ≤ ∫ p, (F p)² * carreDuChampK E χ p ∂μ₃`.
    The killed variational value is evaluated on the outer support event
    `B_supp ⊇ supp(χ)`. A mass estimate from this inequality needs a positive margin
    `killedLambdaK E B_supp - (1 - ℓ)`. -/
theorem killedLambdaK_support_ims_mass_bound (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_supp : Set Cfg3) (χ F : BoundedMeasurableObs Cfg3) (ℓ : ℝ)
    (hsupp : ∀ p, p ∉ B_supp → χ p = 0)
    (hF : ∀ p, pathShiftSym E F p = ℓ * F p) :
    (killedLambdaK E B_supp - (1 - ℓ)) * (∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E)) ≤
      ∫ p, (F p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E) := by
  have hnn : 0 ≤ ∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E) :=
    integral_nonneg fun _ => sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) (carreDuChampK_nonneg E χ p)
  · have hsupp_mul : ∀ p, p ∉ B_supp → (χ * F) p = 0 := fun p hp => by
      change χ p * F p = 0
      rw [hsupp p hp, zero_mul]
    have hray := killedLambdaK_le_rayleigh E B_supp (χ * F) hsupp_mul hpos
    have hkl : killedLambdaK E B_supp * (∫ p, (χ p * F p) ^ 2 ∂(threeSliceLaw E)) ≤
        dirichletK E (χ * F) := (le_div_iff₀ hpos).mp hray
    have hims := dirichletK_mul_eigenObs_le_carreDuChamp E χ F ℓ hF
    linarith

end DiscreteIMS

-- ============================================================================
-- Section 2: Exterior-Measurable Soft-Cutoff Conditional-Variance Replacement
-- ============================================================================

section SoftCutoffCondVar

/-- **General Soft-Cutoff Conditional-Variance Pullout:**
    For any sub-σ-algebra `m₁ ≤ m₀`, any `m₁`-measurable `χ : BoundedMeasurableObs Ω`,
    and any `F : BoundedMeasurableObs Ω`:
    `Var[χ * F; μ | m₁] =ᵐ[μ] fun p => (χ p)² * Var[F; μ | m₁] p`. -/
theorem condVar_mul_measurable_ae
    {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (_hm : m₁ ≤ m₀)
    (χ F : BoundedMeasurableObs Ω)
    (hχ : Measurable[m₁] (fun p => χ p)) :
    Var[(fun p => (χ * F) p); μ | m₁] =ᵐ[μ]
      fun p => (χ p) ^ 2 * Var[(fun q => F q); μ | m₁] p := by
  have hχ_sm : StronglyMeasurable[m₁] (fun p => χ p) := hχ.stronglyMeasurable
  have hF_lp : MemLp (fun q => F q) 2 μ := memLp_obs_of_prob μ F
  have hF_int : Integrable (fun q => F q) μ := hF_lp.integrable one_le_two
  have hce_mul : μ[fun q => (χ * F) q | m₁] =ᵐ[μ]
      fun q => χ q * μ[fun x => F x | m₁] q :=
    condExp_mul_of_stronglyMeasurable_left hχ_sm ((χ * F).integrable μ) hF_int
  have hsq_ae : (fun q => ((χ * F) q - μ[fun x => (χ * F) x | m₁] q) ^ 2) =ᵐ[μ]
      fun q => (χ q) ^ 2 * (F q - μ[fun x => F x | m₁] q) ^ 2 := by
    filter_upwards [hce_mul] with q hq
    rw [hq]
    change (χ q * F q - χ q * μ[fun x => F x | m₁] q) ^ 2 = _
    ring
  have hdiff_lp : MemLp (fun q => F q - μ[fun x => F x | m₁] q) 2 μ :=
    hF_lp.sub (hF_lp.condExp one_le_two)
  have hdiff_sq_int : Integrable (fun q => (F q - μ[fun x => F x | m₁] q) ^ 2) μ :=
    hdiff_lp.integrable_sq
  have hprod_int : Integrable (fun q => (χ q) ^ 2 * (F q - μ[fun x => F x | m₁] q) ^ 2) μ := by
    rcases χ.nonneg_bound with ⟨Mχ, _, hMχ⟩
    refine Integrable.mono' (hdiff_sq_int.const_mul (Mχ ^ 2))
      (((χ * χ).measurable'.aestronglyMeasurable.congr (Eventually.of_forall fun q => by
        change χ q * χ q = (χ q) ^ 2; ring)).mul hdiff_sq_int.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hq2 : (χ q) ^ 2 ≤ Mχ ^ 2 := by
      have habs := hMχ q
      nlinarith [abs_nonneg (χ q), sq_abs (χ q)]
    exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
  have hχ2_sm : StronglyMeasurable[m₁] (fun q => (χ q) ^ 2) := hχ_sm.pow 2
  have hpull : μ[fun q => (χ q) ^ 2 * (F q - μ[fun x => F x | m₁] q) ^ 2 | m₁] =ᵐ[μ]
      fun q => (χ q) ^ 2 * μ[fun x => (F x - μ[fun y => F y | m₁] x) ^ 2 | m₁] q :=
    condExp_mul_of_stronglyMeasurable_left hχ2_sm hprod_int hdiff_sq_int
  have hvar1 : Var[(fun p => (χ * F) p); μ | m₁] =ᵐ[μ]
      μ[fun q => (χ q) ^ 2 * (F q - μ[fun x => F x | m₁] q) ^ 2 | m₁] := by
    unfold condVar
    exact condExp_congr_ae hsq_ae
  exact hvar1.trans hpull

/-- **Exterior-Measurable Soft-Cutoff Conditional-Variance Pullout:**
    Specialization of `condVar_mul_measurable_ae` to `threeSliceLaw E` and `exteriorSigma L B m s`. -/
theorem condVar_mul_exteriorMeas_ae
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (χ F : BoundedMeasurableObs Cfg3)
    (hχ : Measurable[exteriorSigma L B m s] (fun p => χ p)) :
    Var[(fun p => (χ * F) p); threeSliceLaw E | exteriorSigma L B m s] =ᵐ[threeSliceLaw E]
      fun p => (χ p) ^ 2 * Var[(fun q => F q); threeSliceLaw E | exteriorSigma L B m s] p :=
  condVar_mul_measurable_ae (μ := threeSliceLaw E) (exteriorSigma_le L B m s) χ F hχ

/-- **Soft-Cutoff Upper Bound on Set-Restricted Conditional Variance:**
    If `χ` is `m₁`-measurable and `1 ≤ |χ p|` for all `p ∈ B_inner`, then
    `∫ p in B_inner, Var[F; μ | m₁] p ∂μ ≤ ∫ p, Var[χ * F; μ | m₁] p ∂μ`. -/
theorem setIntegral_condVar_le_integral_condVar_mul_of_softCutoff
    {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (hm : m₁ ≤ m₀) {B_inner : Set Ω} (hB_inner : MeasurableSet B_inner)
    (χ F : BoundedMeasurableObs Ω)
    (hχ : Measurable[m₁] (fun p => χ p))
    (hχ_ge : ∀ p ∈ B_inner, 1 ≤ |χ p|) :
    ∫ p in B_inner, Var[(fun q => F q); μ | m₁] p ∂μ ≤
      ∫ p, Var[(fun q => (χ * F) q); μ | m₁] p ∂μ := by
  have hpull := condVar_mul_measurable_ae (μ := μ) hm χ F hχ
  have hvar_nn : ∀ᵐ p ∂μ, 0 ≤ Var[(fun q => F q); μ | m₁] p :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  have hmul_nn : ∀ᵐ p ∂μ, 0 ≤ Var[(fun q => (χ * F) q); μ | m₁] p :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  have hS_le : ∫ p in B_inner, Var[(fun q => F q); μ | m₁] p ∂μ ≤
      ∫ p in B_inner, Var[(fun q => (χ * F) q); μ | m₁] p ∂μ := by
    refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      integrable_condExp.integrableOn ?_
    have hae : ∀ᵐ p ∂μ, p ∈ B_inner →
        Var[(fun q => F q); μ | m₁] p ≤ Var[(fun q => (χ * F) q); μ | m₁] p := by
      filter_upwards [hpull, hvar_nn] with p hp hnn hmem
      rw [hp]
      have hsq1 : 1 ≤ (χ p) ^ 2 := by
        have h1 := hχ_ge p hmem
        nlinarith [sq_abs (χ p)]
      nlinarith
    exact (ae_restrict_iff' hB_inner).mpr hae
  have hfull : ∫ p in B_inner, Var[(fun q => (χ * F) q); μ | m₁] p ∂μ ≤
      ∫ p, Var[(fun q => (χ * F) q); μ | m₁] p ∂μ :=
    setIntegral_le_integral integrable_condExp hmul_nn
  exact hS_le.trans hfull

/-- Integral restriction onto an outer support set `B_supp ⊇ supp(χ)`. -/
lemma integral_mul_sq_eq_setIntegral_support
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B_supp : Set Ω} (hB_supp : MeasurableSet B_supp)
    (χ F : BoundedMeasurableObs Ω)
    (hsupp : ∀ p, p ∉ B_supp → χ p = 0) :
    ∫ p, (χ p * F p) ^ 2 ∂μ = ∫ p in B_supp, (χ p * F p) ^ 2 ∂μ := by
  rw [← integral_indicator hB_supp]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ B_supp
  · simp [Set.indicator_of_mem hp]
  · simp [Set.indicator_of_notMem hp, hsupp p hp]

/-- **HEADLINE SOFT-CUTOFF IMS CONDITIONAL-VARIANCE BOUND (Factor 4):**
    For any `exteriorSigma L B m s`-measurable, time-reversal symmetric soft cutoff `χ`
    with `∀ p ∈ B_inner, 1 ≤ |χ p|` (in particular `0 ≤ χ ≤ 1` and `χ = 1` on `B_inner`),
    `B_inner` measurable, and `P f = r • f`, `F = liftedEigenObs f r`, `ℓ = liftedEigenval r`:
    ```
    ∫ p in B_inner, Var[F; μ₃ | 𝒢_s] p ∂μ₃ ≤
      4 * ((1 - ℓ) * ∫ p, (χ p * F p)² ∂μ₃ + ∫ p, (F p)² * carreDuChampK E χ p ∂μ₃)
    ``` -/
theorem badCondVar_le_four_ims_of_softCutoff
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (B_inner : Set Cfg3) (hB_inner : MeasurableSet B_inner)
    (χ : BoundedMeasurableObs Cfg3)
    (hχ_meas : Measurable[exteriorSigma L B m s] (fun p => χ p))
    (hχ_rev : ∀ p, χ (revTriple p) = χ p)
    (hχ_ge : ∀ p ∈ B_inner, 1 ≤ |χ p|)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    ∫ p in B_inner, Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      4 * ((1 - liftedEigenval r) *
          (∫ p, (χ p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E)) := by
  have hstep1 := setIntegral_condVar_le_integral_condVar_mul_of_softCutoff (μ := threeSliceLaw E)
    (exteriorSigma_le L B m s) hB_inner χ (liftedEigenObs f r) hχ_meas hχ_ge
  have hrev_mul : ∀ p, (χ * liftedEigenObs f r) (revTriple p) = (χ * liftedEigenObs f r) p := by
    intro p
    change χ (revTriple p) * liftedEigenObs f r (revTriple p) = χ p * liftedEigenObs f r p
    rw [hχ_rev p, liftedEigenObs_revSymm f r p]
  have hstep2 := exteriorCondVar_le_four_dirichletK_of_revSymm (B := B) (m := m) E s
    (χ * liftedEigenObs f r) hrev_mul
  have hstep3 := dirichletK_mul_eigenObs_le_carreDuChamp E χ (liftedEigenObs f r)
    (liftedEigenval r) (pathShiftSym_liftedEigenObs E f r hf)
  linarith

/-- **TWO-SET SOFT-CUTOFF IMS CONDITIONAL-VARIANCE BOUND (`B_inner ⊆ {1 ≤ |χ|}`, `supp(χ) ⊆ B_supp`):**
    Explicitly separates the inner bad set `B_inner` (whose conditional variance is bounded) from
    the outer support set `B_supp ⊇ supp(χ)` (where the soft mass `∫_{B_supp} (χ F)²` lives and
    where Wave-7's killed-chain lower bound `killedLambdaK E B_supp` must apply). -/
theorem badCondVar_le_four_ims_of_softCutoff_twoSet
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (B_inner B_supp : Set Cfg3) (hB_inner : MeasurableSet B_inner) (hB_supp : MeasurableSet B_supp)
    (χ : BoundedMeasurableObs Cfg3)
    (hχ_meas : Measurable[exteriorSigma L B m s] (fun p => χ p))
    (hχ_rev : ∀ p, χ (revTriple p) = χ p)
    (hχ_ge : ∀ p ∈ B_inner, 1 ≤ |χ p|)
    (hχ_supp : ∀ p, p ∉ B_supp → χ p = 0)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    ∫ p in B_inner, Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      4 * ((1 - liftedEigenval r) *
          (∫ p in B_supp, (χ p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E χ p ∂(threeSliceLaw E)) := by
  have h := badCondVar_le_four_ims_of_softCutoff (B := B) (m := m) E s B_inner hB_inner
    χ hχ_meas hχ_rev hχ_ge f r hf
  rwa [integral_mul_sq_eq_setIntegral_support (threeSliceLaw E) hB_supp χ
    (liftedEigenObs f r) hχ_supp] at h

end SoftCutoffCondVar

-- ============================================================================
-- Section 3: Concrete Centered-Collar Soft Ramp & Explicit (c_cmp, 1 - r²) Criterion
-- ============================================================================

section CenteredCollarRampAndRelativeCriterion

/-- Continuous piecewise-linear unit ramp from `0` (for `x ≤ ε₁`) to `1` (for `ε₂ ≤ x`). -/
def unitRamp (ε₁ ε₂ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - ε₁) / (ε₂ - ε₁)))

lemma unitRamp_nonneg (ε₁ ε₂ x : ℝ) : 0 ≤ unitRamp ε₁ ε₂ x :=
  le_max_left _ _

lemma unitRamp_le_one (ε₁ ε₂ x : ℝ) : unitRamp ε₁ ε₂ x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma unitRamp_eq_zero_of_le {ε₁ ε₂ x : ℝ} (hε : ε₁ < ε₂) (hx : x ≤ ε₁) :
    unitRamp ε₁ ε₂ x = 0 := by
  unfold unitRamp
  have hdiv : (x - ε₁) / (ε₂ - ε₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmin : min 1 ((x - ε₁) / (ε₂ - ε₁)) ≤ 0 := (min_le_right _ _).trans hdiv
  exact max_eq_left hmin

lemma unitRamp_eq_one_of_le {ε₁ ε₂ x : ℝ} (hε : ε₁ < ε₂) (hx : ε₂ ≤ x) :
    unitRamp ε₁ ε₂ x = 1 := by
  unfold unitRamp
  have hpos : 0 < ε₂ - ε₁ := by linarith
  have hdiv : 1 ≤ (x - ε₁) / (ε₂ - ε₁) := (one_le_div hpos).mpr (by linarith)
  rw [min_eq_left hdiv]
  norm_num

lemma continuous_unitRamp (ε₁ ε₂ : ℝ) : Continuous (unitRamp ε₁ ε₂) := by
  unfold unitRamp
  exact continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

/-- Exact Lipschitz bound on `unitRamp`:
    `|unitRamp ε₁ ε₂ x - unitRamp ε₁ ε₂ y| ≤ |x - y| / (ε₂ - ε₁)` for `ε₁ < ε₂`. -/
lemma abs_unitRamp_sub_le {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) (x y : ℝ) :
    |unitRamp ε₁ ε₂ x - unitRamp ε₁ ε₂ y| ≤ |x - y| / (ε₂ - ε₁) := by
  have hpos : 0 < ε₂ - ε₁ := by linarith
  have hclamp : ∀ a b : ℝ, max 0 (min 1 a) ≤ max 0 (min 1 b) + |a - b| := by
    intro a b
    have hnn : 0 ≤ |a - b| := abs_nonneg (a - b)
    have h1 : min 1 a ≤ min 1 b + |a - b| := by
      rcases le_total (1 : ℝ) b with hb | hb
      · rw [min_eq_left hb]
        linarith [min_le_left (1 : ℝ) a]
      · rw [min_eq_right hb]
        linarith [min_le_right (1 : ℝ) a, le_abs_self (a - b)]
    refine max_le (by linarith [le_max_left (0 : ℝ) (min 1 b)]) ?_
    linarith [le_max_right (0 : ℝ) (min 1 b)]
  have hstep : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    intro a b
    rw [abs_le]
    have h1 := hclamp a b
    have h2 := hclamp b a
    rw [abs_sub_comm] at h2
    constructor <;> linarith
  have h := hstep ((x - ε₁) / (ε₂ - ε₁)) ((y - ε₁) / (ε₂ - ε₁))
  have hsub : (x - ε₁) / (ε₂ - ε₁) - (y - ε₁) / (ε₂ - ε₁) = (x - y) / (ε₂ - ε₁) := by ring
  rw [hsub, abs_div, abs_of_pos hpos] at h
  exact h

/-- Maximum Wilson plaquette defect over a finite set of plaquettes `P_ext` (floored at `0`). -/
def maxPlaqDefect (P_ext : Finset (spatialTorus3D L).Plaq) (U : Cfg) : ℝ :=
  P_ext.fold max (0 : ℝ) (fun q => 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q))

private lemma finset_fold_max_congr {α : Type*} (s : Finset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a = g a) :
    s.fold max (0 : ℝ) f = s.fold max (0 : ℝ) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha,
        h a (Finset.mem_insert_self a t),
        ih fun b hb => h b (Finset.mem_insert_of_mem hb)]

lemma le_maxPlaqDefect_of_mem {P_ext : Finset (spatialTorus3D L).Plaq} {q : (spatialTorus3D L).Plaq}
    (hq : q ∈ P_ext) (U : Cfg) :
    1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ maxPlaqDefect P_ext U := by
  classical
  unfold maxPlaqDefect
  induction P_ext using Finset.induction_on with
  | empty => exact absurd hq (Finset.notMem_empty q)
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact le_max_left _ _
      · exact (ih hqs).trans (le_max_right _ _)

lemma maxPlaqDefect_le_of_forall {P_ext : Finset (spatialTorus3D L).Plaq} {U : Cfg} {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ q ∈ P_ext, 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q) ≤ c) :
    maxPlaqDefect P_ext U ≤ c := by
  classical
  unfold maxPlaqDefect
  induction P_ext using Finset.induction_on with
  | empty => simpa using hc0
  | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

private lemma measurable_plaqDefect (q : (spatialTorus3D L).Plaq) :
    Measurable (fun U : Cfg => 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q)) := by
  have hhol : Measurable (fun U : Cfg => plaqHolonomy (spatialTorus3D L) U q) := by
    unfold plaqHolonomy
    exact (((measurable_pi_apply ((spatialTorus3D L).p0 q)).mul
      (measurable_pi_apply ((spatialTorus3D L).p1 q))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p2 q)))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply ((spatialTorus3D L).p3 q)))
  exact measurable_const.sub (measurable_halfReTr.comp hhol)

lemma measurable_maxPlaqDefect (P_ext : Finset (spatialTorus3D L).Plaq) :
    Measurable (maxPlaqDefect (L := L) P_ext) := by
  classical
  unfold maxPlaqDefect
  induction P_ext using Finset.induction_on with
  | empty =>
      simp only [Finset.fold_empty]
      exact measurable_const
  | @insert a s ha ih =>
      have heq : (fun U : Cfg => (insert a s).fold max (0 : ℝ)
            (fun q => 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q))) =
          fun U => max (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U a))
            (s.fold max (0 : ℝ) (fun q => 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U q))) := by
        funext U
        exact Finset.fold_insert ha
      rw [heq]
      exact (measurable_plaqDefect a).max ih

/-- Single-slice soft-ramp observable on an exterior plaquette finset `P_ext`. -/
def collarRampSliceObs (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) :
    BoundedMeasurableObs Cfg where
  toFun U := unitRamp ε₁ ε₂ (maxPlaqDefect P_ext U)
  measurable' := (continuous_unitRamp ε₁ ε₂).measurable.comp (measurable_maxPlaqDefect P_ext)
  bounded' := ⟨1, fun U => by
    rw [abs_of_nonneg (unitRamp_nonneg ε₁ ε₂ _)]
    exact unitRamp_le_one ε₁ ε₂ _⟩

/-- Three-slice middle-slice pullback soft-ramp observable `collarRampObs P_ext ε₁ ε₂`. -/
def collarRampObs (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) :
    BoundedMeasurableObs Cfg3 :=
  liftMid (collarRampSliceObs P_ext ε₁ ε₂)

lemma collarRampObs_apply (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) (p : Cfg3) :
    collarRampObs P_ext ε₁ ε₂ p = unitRamp ε₁ ε₂ (maxPlaqDefect P_ext (Y0 p)) := rfl

lemma collarRampObs_nonneg (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) (p : Cfg3) :
    0 ≤ collarRampObs P_ext ε₁ ε₂ p :=
  unitRamp_nonneg ε₁ ε₂ _

lemma collarRampObs_le_one (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) (p : Cfg3) :
    collarRampObs P_ext ε₁ ε₂ p ≤ 1 :=
  unitRamp_le_one ε₁ ε₂ _

lemma collarRampObs_revSymm (P_ext : Finset (spatialTorus3D L).Plaq) (ε₁ ε₂ : ℝ) (p : Cfg3) :
    collarRampObs P_ext ε₁ ε₂ (revTriple p) = collarRampObs P_ext ε₁ ε₂ p := rfl

/-- Exact `exteriorSigma L B m s`-measurability of `collarRampObs P_ext ε₁ ε₂`
    whenever every plaquette `q ∈ P_ext` has all 4 edges outside `activeBlockEdges L B m s`. -/
theorem measurable_exteriorSigma_collarRampObs (s : ShiftClass)
    (P_ext : Finset (spatialTorus3D L).Plaq)
    (hP_ext : ∀ q ∈ P_ext, ∀ k : Fin 4, plaqEdge (spatialTorus3D L) q k ∉ activeBlockEdges L B m s)
    (ε₁ ε₂ : ℝ) :
    Measurable[exteriorSigma L B m s] (fun p => collarRampObs P_ext ε₁ ε₂ p) := by
  have hproj : Measurable[exteriorSigma L B m s] (exteriorProj L B m s) :=
    Measurable.of_comap_le le_rfl
  have hdef_meas : Measurable[exteriorSigma L B m s] (fun p : Cfg3 => maxPlaqDefect P_ext (Y0 p)) := by
    have hfun : (fun p : Cfg3 => maxPlaqDefect P_ext (Y0 p)) =
        (fun u => maxPlaqDefect P_ext (extToConfig L B m s u)) ∘
          (fun r => r.2.2) ∘ exteriorProj L B m s := by
      funext p
      change maxPlaqDefect P_ext (Y0 p) =
        maxPlaqDefect P_ext (extToConfig L B m s (exteriorProj L B m s p).2.2)
      unfold maxPlaqDefect
      refine finset_fold_max_congr P_ext _ _ fun q hq => ?_
      have hhol : plaqHolonomy (spatialTorus3D L) (Y0 p) q =
          plaqHolonomy (spatialTorus3D L)
            (extToConfig L B m s (exteriorProj L B m s p).2.2) q := by
        unfold plaqHolonomy
        have h0 := hP_ext q hq ⟨0, by omega⟩
        have h1 := hP_ext q hq ⟨1, by omega⟩
        have h2 := hP_ext q hq ⟨2, by omega⟩
        have h3 := hP_ext q hq ⟨3, by omega⟩
        simp only [plaqEdge] at h0 h1 h2 h3
        simp only [extToConfig, exteriorProj, dif_pos h0, dif_pos h1, dif_pos h2, dif_pos h3]
      rw [hhol]
    have hext_meas : Measurable (extToConfig L B m s) := by
      refine measurable_pi_lambda _ fun e => ?_
      unfold extToConfig
      by_cases he : e ∉ activeBlockEdges L B m s
      · simp only [dif_pos he]
        exact measurable_pi_apply (⟨e, he⟩ : {e : (spatialTorus3D L).Edge // e ∉ activeBlockEdges L B m s})
      · simp only [dif_neg he]
        exact measurable_const
    rw [hfun]
    exact (((measurable_maxPlaqDefect P_ext).comp hext_meas).comp
      (measurable_snd.comp measurable_snd)).comp hproj
  exact (continuous_unitRamp ε₁ ε₂).measurable.comp hdef_meas

/-- `collarRampObs` equals `1` whenever some plaquette `q ∈ P_ext` has defect `≥ ε₂`. -/
lemma collarRampObs_eq_one_of_exists_defect_ge {P_ext : Finset (spatialTorus3D L).Plaq}
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) {p : Cfg3}
    (h : ∃ q ∈ P_ext, ε₂ ≤ 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (Y0 p) q)) :
    collarRampObs P_ext ε₁ ε₂ p = 1 := by
  rcases h with ⟨q, hq, hge⟩
  exact unitRamp_eq_one_of_le hε (hge.trans (le_maxPlaqDefect_of_mem hq (Y0 p)))

/-- Inner-event property: `collarRampObs` equals `1` on
    `B_inner := (wilsonPlaqSetGoodExterior L P_ext ε₂)ᶜ`. -/
lemma collarRampObs_eq_one_of_mem_bad {P_ext : Finset (spatialTorus3D L).Plaq}
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) {p : Cfg3}
    (hp : p ∈ (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₂)ᶜ) :
    collarRampObs P_ext ε₁ ε₂ p = 1 := by
  simp only [Set.mem_compl_iff, wilsonPlaqSetGoodExterior, Set.mem_setOf_eq, Finset.mem_coe,
    not_forall, not_le] at hp
  rcases hp with ⟨q, hq, hgt⟩
  exact collarRampObs_eq_one_of_exists_defect_ge hε ⟨q, hq, hgt.le⟩

/-- Outer-support property: `collarRampObs` equals `0` outside
    `B_supp := (wilsonPlaqSetGoodExterior L P_ext ε₁)ᶜ`
    (equivalently, `Function.support (collarRampObs P_ext ε₁ ε₂) ⊆ B_supp`). -/
lemma collarRampObs_eq_zero_of_mem_good {P_ext : Finset (spatialTorus3D L).Plaq}
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) {p : Cfg3}
    (hp : p ∈ wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁) :
    collarRampObs P_ext ε₁ ε₂ p = 0 := by
  refine unitRamp_eq_zero_of_le hε (maxPlaqDefect_le_of_forall hε0 fun q hq => ?_)
  exact hp q (Finset.mem_coe.mpr hq)

lemma collarRampObs_support_subset {P_ext : Finset (spatialTorus3D L).Plaq}
    {ε₁ ε₂ : ℝ} (hε0 : 0 ≤ ε₁) (hε : ε₁ < ε₂) :
    Function.support (fun p => collarRampObs P_ext ε₁ ε₂ p) ⊆
      (wilsonPlaqSetGoodExterior L (P_ext : Set (spatialTorus3D L).Plaq) ε₁)ᶜ := by
  intro p hp hgood
  exact hp (collarRampObs_eq_zero_of_mem_good hε0 hε hgood)

/-- Exact Lipschitz upper bound on `carreDuChampK E (collarRampObs P_ext ε₁ ε₂)`:
    controlled by `(1 / (4 * (ε₂ - ε₁)²)) * ((Δ(U0) - Δ(Um))² + (Δ(U0) - Δ(Up))²)`. -/
theorem carreDuChampK_collarRampObs_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (P_ext : Finset (spatialTorus3D L).Plaq) {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) (Um U0 Up : Cfg) :
    carreDuChampK E (collarRampObs P_ext ε₁ ε₂) ((Um, U0), Up) ≤
      (1 / (4 * (ε₂ - ε₁) ^ 2)) *
        ((maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Um) ^ 2 +
          (maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Up) ^ 2) := by
  unfold collarRampObs
  rw [carreDuChampK_liftMid]
  have hpos : 0 < ε₂ - ε₁ := by linarith
  have hsq_bound : ∀ U V : Cfg,
      (collarRampSliceObs P_ext ε₁ ε₂ U - collarRampSliceObs P_ext ε₁ ε₂ V) ^ 2 ≤
        (maxPlaqDefect P_ext U - maxPlaqDefect P_ext V) ^ 2 / (ε₂ - ε₁) ^ 2 := by
    intro U V
    have habs : |collarRampSliceObs P_ext ε₁ ε₂ U - collarRampSliceObs P_ext ε₁ ε₂ V| ≤
        |maxPlaqDefect P_ext U - maxPlaqDefect P_ext V| / (ε₂ - ε₁) :=
      abs_unitRamp_sub_le hε (maxPlaqDefect P_ext U) (maxPlaqDefect P_ext V)
    have hsq := sq_le_sq'
      (by linarith [abs_nonneg (collarRampSliceObs P_ext ε₁ ε₂ U - collarRampSliceObs P_ext ε₁ ε₂ V),
        div_nonneg (abs_nonneg (maxPlaqDefect P_ext U - maxPlaqDefect P_ext V)) hpos.le])
      habs
    rw [sq_abs, div_pow, sq_abs] at hsq
    exact hsq
  have h1 := hsq_bound U0 Um
  have h2 := hsq_bound U0 Up
  have hrhs : (1 / 4 : ℝ) *
      ((maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Um) ^ 2 / (ε₂ - ε₁) ^ 2 +
        (maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Up) ^ 2 / (ε₂ - ε₁) ^ 2) =
      (1 / (4 * (ε₂ - ε₁) ^ 2)) *
        ((maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Um) ^ 2 +
          (maxPlaqDefect P_ext U0 - maxPlaqDefect P_ext Up) ^ 2) := by
    field_simp [hpos.ne']
  linarith

/-- Concrete specialization to the centered collar `centeredCollarExteriorPlaqs L B m s j r`. -/
def centeredCollarRampObs (L B m : ℕ) [NeZero L] (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) (ε₁ ε₂ : ℝ) :
    BoundedMeasurableObs (ThreeSliceConfig (spatialTorus3D L)) :=
  collarRampObs (L := L) (centeredCollarExteriorPlaqs L B m s j r) ε₁ ε₂

theorem measurable_exteriorSigma_centeredCollarRampObs (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) (ε₁ ε₂ : ℝ) :
    Measurable[exteriorSigma L B m s] (fun p => centeredCollarRampObs L B m s j r ε₁ ε₂ p) :=
  measurable_exteriorSigma_collarRampObs (B := B) (m := m) s
    (centeredCollarExteriorPlaqs L B m s j r)
    (fun q hq => centeredCollarExteriorPlaqs_exterior L B m s j r q (Finset.mem_coe.mpr hq))
    ε₁ ε₂

lemma centeredCollarRampObs_revSymm (s : ShiftClass)
    (j : Fin m × Fin m × Fin m) (r : ℕ) (ε₁ ε₂ : ℝ) (p : Cfg3) :
    centeredCollarRampObs L B m s j r ε₁ ε₂ (revTriple p) =
      centeredCollarRampObs L B m s j r ε₁ ε₂ p := rfl

/-- Shift-averaged soft-cutoff mass ratio `((1/8) ∑_s ∫ (χ_s * F)² dμ₃) / ‖f‖₂²`. -/
def avgSoftMassRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : ShiftClass → BoundedMeasurableObs Cfg3)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) /
    l2NormSq (groundStateMeasure E) f

/-- Shift-averaged soft-cutoff mass ratio restricted to the explicit outer support events
    `B_supp s ⊇ supp(χ s)`:
    `((1/8) ∑_s ∫_{B_supp s} (χ_s * F)² dμ₃) / ‖f‖₂²`. -/
def avgSoftMassRatioOnSupport (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B_supp : ShiftClass → Set Cfg3)
    (χ : ShiftClass → BoundedMeasurableObs Cfg3)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) /
    l2NormSq (groundStateMeasure E) f

/-- Shift-averaged soft-cutoff Carré du Champ ratio
    `((1/8) ∑_s ∫ F² * Γ_K(χ_s) dμ₃) / ‖f‖₂²`. -/
def avgCarreDuChampRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (χ : ShiftClass → BoundedMeasurableObs Cfg3)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (χ s) p ∂(threeSliceLaw E)) /
    l2NormSq (groundStateMeasure E) f

/-- **HEADLINE TWO-SET SOFT-CUTOFF IMS RELATIVE CRITERION (`BadVar / TotalExteriorVar`):**
    For `P f = r • f` (`0 ≤ r < 1`, `0 < ‖f‖₂²`), an 8-shift family `Good_inner s` of
    `exteriorSigma L B m s`-measurable inner good events (so `B_inner s = (Good_inner s)ᶜ`),
    an 8-shift family `B_supp s` of measurable outer support events, and an 8-shift family `χ s`
    of `exteriorSigma L B m s`-measurable, time-reversal symmetric soft cutoffs satisfying
    - `∀ s, ∀ p ∈ (Good_inner s)ᶜ, 1 ≤ |χ s p|` (inner coverage `B_inner s ⊆ {1 ≤ |χ s|}`), and
    - `∀ s, ∀ p ∉ B_supp s, χ s p = 0` (outer support `supp(χ s) ⊆ B_supp s`),
    and any lower comparator `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` (`0 < c_cmp`):
    ```
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ)² / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r²)) * avgCarreDuChampRatio E χ f r)
    ```
    Tracks `c_cmp` and `1 - r²` explicitly and keeps `B_inner` distinct from `B_supp`; no uniform
    small ratio is claimed from unweighted bad probability, `exp(-O(β L³))`, or shifted Dirichlet
    energy. -/
theorem rel_badExteriorCondVar_le_of_softCutoff_ims
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good_inner : ShiftClass → Set Cfg3)
    (hGood_inner : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good_inner s))
    (B_supp : ShiftClass → Set Cfg3)
    (hB_supp : ∀ s, MeasurableSet (B_supp s))
    (χ : ShiftClass → BoundedMeasurableObs Cfg3)
    (hχ_meas : ∀ s, Measurable[exteriorSigma L B m s] (fun p => χ s p))
    (hχ_rev : ∀ s p, χ s (revTriple p) = χ s p)
    (hχ_ge : ∀ s, ∀ p ∈ (Good_inner s)ᶜ, 1 ≤ |χ s p|)
    (hχ_supp : ∀ s, ∀ p, p ∉ B_supp s → χ s p = 0)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp : ℝ} (hc_pos : 0 < c_cmp)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f) :
    let ℓ := liftedEigenval r
    avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r ^ 2)) * avgCarreDuChampRatio E χ f r) := by
  intro ℓ
  have hden_pos : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  have hden_sq_pos : 0 < (1 + 2 * ℓ) ^ 2 := sq_pos_of_pos hden_pos
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hdir_eq := eigen_dirichlet_eq_one_sub_sq_mul_l2NormSq E f r hf
  rw [hdir_eq] at hCmp
  have hdenom_lb_pos : 0 < c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) :=
    mul_pos hc_pos (mul_pos h1mr2_pos hf_pos)
  have hshift : ∀ s : ShiftClass,
      ∫ p in (Good_inner s)ᶜ, Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤
        4 * (1 + 2 * ℓ) ^ 2 *
          ((1 - ℓ) * (∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
            ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (χ s) p ∂(threeSliceLaw E)) := by
    intro s
    have hscale := (badAndTotalCondVar_liftedEigenObs_ratio_eq (B := B) (m := m) E s Good_inner f r).1
    have hinv : ∫ p in (Good_inner s)ᶜ,
          Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) =
        (1 + 2 * ℓ) ^ 2 *
          ∫ p in (Good_inner s)ᶜ,
            Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) := by
      rw [hscale]
      change _ = (1 + 2 * ℓ) ^ 2 * ((1 / (1 + 2 * ℓ) ^ 2) * _)
      field_simp [hden_sq_pos.ne']
    have hSc_meas : MeasurableSet (Good_inner s)ᶜ :=
      exteriorSigma_le L B m s _ (hGood_inner s).compl
    have hims := badCondVar_le_four_ims_of_softCutoff_twoSet (B := B) (m := m) E s
      (Good_inner s)ᶜ (B_supp s) hSc_meas (hB_supp s)
      (χ s) (hχ_meas s) (hχ_rev s) (hχ_ge s) (hχ_supp s) f r hf
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left hims hden_sq_pos.le
    linarith
  set M_soft : ℝ := (1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)
  set G_ims : ℝ := (1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (χ s) p ∂(threeSliceLaw E)
  have hnum_le : avgBadExteriorCondVar E B m Good_inner f ≤
      4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_soft + G_ims) := by
    unfold avgBadExteriorCondVar
    have hsum : ∑ s : ShiftClass,
          ∫ p in (Good_inner s)ᶜ, Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) ≤
        ∑ s : ShiftClass,
          4 * (1 + 2 * ℓ) ^ 2 *
            ((1 - ℓ) * (∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
              ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (χ s) p ∂(threeSliceLaw E)) :=
      Finset.sum_le_sum fun s _ => hshift s
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum h8
    calc (1 / 8 : ℝ) * ∑ s : ShiftClass,
            ∫ p in (Good_inner s)ᶜ,
              Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
              ∂(threeSliceLaw E)
        ≤ (1 / 8 : ℝ) * (4 * (1 + 2 * ℓ) ^ 2 *
            ((1 - ℓ) * (∑ s : ShiftClass,
                ∫ p in B_supp s, (χ s p * liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
              ∑ s : ShiftClass,
                ∫ p, (liftedEigenObs f r p) ^ 2 * carreDuChampK E (χ s) p ∂(threeSliceLaw E))) :=
          hmul
      _ = 4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_soft + G_ims) := by
          simp only [M_soft, G_ims]
          ring
  have hbad_nn : 0 ≤ avgBadExteriorCondVar E B m Good_inner f := by
    unfold avgBadExteriorCondVar
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => ?_)
    have hdiff_lp : MemLp ((fun p => f (Y0 p)) -
        (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) 2 (threeSliceLaw E) :=
      (memLp_obs_Y0 E f).sub ((memLp_obs_Y0 E f).condExp one_le_two)
    unfold condVar
    have hce : ∫ p in (Good_inner s)ᶜ,
          (threeSliceLaw E)[((fun p => f (Y0 p)) -
            (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) ^ 2 |
            exteriorSigma L B m s] p ∂(threeSliceLaw E) =
        ∫ p in (Good_inner s)ᶜ,
          (((fun p => f (Y0 p)) -
            (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) ^ 2) p
          ∂(threeSliceLaw E) :=
      setIntegral_condExp (exteriorSigma_le L B m s) hdiff_lp.integrable_sq (hGood_inner s).compl
    rw [hce]
    exact setIntegral_nonneg (exteriorSigma_le L B m s _ (hGood_inner s).compl) fun _ _ => sq_nonneg _
  have hdiv1 : avgBadExteriorCondVar E B m Good_inner f / avgExteriorCondVar E B m f ≤
      avgBadExteriorCondVar E B m Good_inner f /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) :=
    div_le_div_of_nonneg_left hbad_nn hdenom_lb_pos hCmp
  have hdiv2 : avgBadExteriorCondVar E B m Good_inner f /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) ≤
      (4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_soft + G_ims)) /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) :=
    div_le_div_of_nonneg_right hnum_le hdenom_lb_pos.le
  have hcancel := one_sub_liftedEigenval_div_one_sub_sq hr1.ne (by linarith)
  have halg : (4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_soft + G_ims)) /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) =
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgSoftMassRatioOnSupport E B_supp χ f r +
          (1 / (1 - r ^ 2)) * avgCarreDuChampRatio E χ f r) := by
    change _ = (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
      ((1 / ((1 + r) * (2 + 1 / ℓ))) * (M_soft / l2NormSq (groundStateMeasure E) f) +
        (1 / (1 - r ^ 2)) * (G_ims / l2NormSq (groundStateMeasure E) f))
    rw [← hcancel]
    have hnorm_ne : l2NormSq (groundStateMeasure E) f ≠ 0 := hf_pos.ne'
    field_simp [hc_pos.ne', h1mr2_pos.ne', hnorm_ne]
    ring
  exact (hdiv1.trans hdiv2).trans_eq halg

end CenteredCollarRampAndRelativeCriterion

-- ============================================================================
-- Section 4: Finite-Chain Sufficient-Rate Test (Fin (M + 1) Linear Buffer Ramp)
-- ============================================================================

section FiniteChainThreshold

/-- A nearest-neighbor Markov transition kernel on `Fin (M + 1)`:
    from state `i`, all positive-probability jumps move to `j` with `|(j : ℝ) - (i : ℝ)| ≤ 1`. -/
structure NearestNeighborChain (M : ℕ) where
  prob : Fin (M + 1) → Fin (M + 1) → ℝ
  nonneg : ∀ i j, 0 ≤ prob i j
  sum_one : ∀ i, ∑ j : Fin (M + 1), prob i j = 1
  nearest : ∀ i j, prob i j ≠ 0 → |(j.val : ℝ) - (i.val : ℝ)| ≤ 1

/-- Carré du Champ of `φ : Fin (M + 1) → ℝ` under a nearest-neighbor Markov kernel `K`:
    `Γ_K(φ)(i) = (1 / 2) * ∑ j, K.prob i j * (φ j - φ i)²`. -/
def chainCarreDuChamp {M : ℕ} (K : NearestNeighborChain M) (φ : Fin (M + 1) → ℝ)
    (i : Fin (M + 1)) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (M + 1), K.prob i j * (φ j - φ i) ^ 2

/-- Linear buffer ramp on `Fin (M + 1)`: `1` at `k = 0`, `0` at `k = M`, slope `-1 / M`. -/
def chainRamp (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  1 - (k.val : ℝ) / (M : ℝ)

lemma chainRamp_zero (M : ℕ) : chainRamp M ⟨0, Nat.succ_pos M⟩ = 1 := by
  simp [chainRamp]

lemma chainRamp_last {M : ℕ} (hM : 1 ≤ M) : chainRamp M ⟨M, Nat.lt_succ_self M⟩ = 0 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  simp [chainRamp, hM0]

/-- **Exact Nearest-Neighbor Linear-Buffer Carré du Champ Bound:**
    For any nearest-neighbor chain `K` on `Fin (M + 1)` (`1 ≤ M`) and every state `k`,
    `chainCarreDuChamp K (chainRamp M) k ≤ 1 / (2 * M²)`. -/
theorem chainRamp_carreDuChamp_le {M : ℕ} (hM : 1 ≤ M) (K : NearestNeighborChain M)
    (k : Fin (M + 1)) :
    chainCarreDuChamp K (chainRamp M) k ≤ 1 / (2 * (M : ℝ) ^ 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  unfold chainCarreDuChamp
  have hterm : ∀ j : Fin (M + 1),
      K.prob k j * (chainRamp M j - chainRamp M k) ^ 2 ≤ K.prob k j * (1 / (M : ℝ) ^ 2) := by
    intro j
    by_cases h0 : K.prob k j = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ (K.nonneg k j)
      have hnear := K.nearest k j h0
      have hdiff : chainRamp M j - chainRamp M k = -((j.val : ℝ) - (k.val : ℝ)) / (M : ℝ) := by
        unfold chainRamp
        field_simp [hMpos.ne']
        ring
      rw [hdiff, neg_div, neg_sq, div_pow]
      have hsq1 : ((j.val : ℝ) - (k.val : ℝ)) ^ 2 ≤ 1 := by
        have hsq := sq_le_sq' (by linarith [abs_nonneg ((j.val : ℝ) - (k.val : ℝ))]) hnear
        simpa [sq_abs] using hsq
      exact div_le_div_of_nonneg_right hsq1 (sq_nonneg _)
  have hsum : ∑ j : Fin (M + 1), K.prob k j * (chainRamp M j - chainRamp M k) ^ 2 ≤
      ∑ j : Fin (M + 1), K.prob k j * (1 / (M : ℝ) ^ 2) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [← Finset.sum_mul, K.sum_one k, one_mul] at hsum
  calc (1 / 2 : ℝ) * ∑ j : Fin (M + 1), K.prob k j * (chainRamp M j - chainRamp M k) ^ 2
      ≤ (1 / 2 : ℝ) * (1 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 1 / (2 * (M : ℝ) ^ 2) := by ring

/-- **Sufficient Buffer-Width Rate Equivalence (Exact `c_cmp * (1 - r²)`):**
    For target ratio `η > 0`, comparator `c_cmp > 0`, eigenvalue `r` with `0 ≤ r < 1` (retaining
    exact `1 - r²` without substituting `a`), constant `C > 0`, and buffer width `M ≥ 1`:
    `(C / (c_cmp * (1 - r²))) * (1 / (2 * M²)) ≤ η ↔ C / (2 * η * c_cmp * (1 - r²)) ≤ M²`.
    Combined with `chainRamp_carreDuChamp_le`, `M² ≥ C / (2 * η * c_cmp * (1 - r²))` is a
    **sufficient** rate for the pointwise worst-case IMS gradient term to fall below `η`
    (not claimed necessary for the finite-chain example). -/
theorem finiteChain_ims_sufficient_rate_iff {C η c_cmp r : ℝ} {M : ℕ}
    (hη : 0 < η) (hc : 0 < c_cmp) (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 1 ≤ M) :
    (C / (c_cmp * (1 - r ^ 2))) * (1 / (2 * (M : ℝ) ^ 2)) ≤ η ↔
      C / (2 * η * c_cmp * (1 - r ^ 2)) ≤ (M : ℝ) ^ 2 := by
  have hγ : 0 < 1 - r ^ 2 := by nlinarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hden1 : 0 < c_cmp * (1 - r ^ 2) * (2 * (M : ℝ) ^ 2) := by positivity
  have hden2 : 0 < 2 * η * c_cmp * (1 - r ^ 2) := by positivity
  have hrew : (C / (c_cmp * (1 - r ^ 2))) * (1 / (2 * (M : ℝ) ^ 2)) =
      C / (c_cmp * (1 - r ^ 2) * (2 * (M : ℝ) ^ 2)) := by
    field_simp [hc.ne', hγ.ne', hM2.ne']
  rw [hrew, div_le_iff₀ hden1, div_le_iff₀ hden2]
  constructor <;> intro h <;> linarith

/-- **A lower bound on a scalar gradient majorant forces its normalized ratio to diverge.**
    Assume `a_k → 0⁺`, `0 < γ_k ≤ C_γ * a_k`, and `0 < c_cmp k ≤ C_cmp`.
    If `Γ_bd k ≥ c₀ / Real.log (1 / a_k)` eventually, then
    `Γ_bd k / (c_cmp k * γ_k) → +∞`. In the IMS criterion `γ_k = 1 - r_k²`.
    The bound on `Γ_bd` is an input. Estimating the weighted Wilson cutoff gradient
    requires separate control. -/
theorem oneStep_log_ramp_fails_gap_threshold
    (a c_cmp γ Γ_bd : ℕ → ℝ) {c₀ C_cmp C_γ : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C_cmp) (hCγ : 0 < C_γ)
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (𝓝 0))
    (hc_pos : ∀ k, 0 < c_cmp k) (hc_le : ∀ k, c_cmp k ≤ C_cmp)
    (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ C_γ * a k)
    (hΓ_lb : ∀ᶠ k in atTop, c₀ / Real.log (1 / a k) ≤ Γ_bd k) :
    Tendsto (fun k => Γ_bd k / (c_cmp k * γ k)) atTop atTop := by
  have hu_top : Tendsto (fun k => 1 / a k) atTop atTop := by
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_zero
        (Eventually.of_forall fun k => ha_pos k))
    exact hinv.congr fun k => (one_div (a k)).symm
  have hsqrt_top :
      Tendsto (fun k => (c₀ / (2 * C_cmp * C_γ)) * Real.sqrt (1 / a k)) atTop atTop := by
    have hsq : Tendsto (fun k => Real.sqrt (1 / a k)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hu_top ((max b 0) ^ 2)
        refine ⟨N, fun k hk => ?_⟩
        have h1 : (max b 0) ^ 2 ≤ 1 / a k := hN k hk
        have h2 : max b 0 ≤ Real.sqrt (1 / a k) := by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt h1
        exact (le_max_left b 0).trans h2
    exact Filter.Tendsto.const_mul_atTop (by positivity) hsq
  refine Filter.tendsto_atTop_mono' atTop ?_ hsqrt_top
  filter_upwards [hΓ_lb, hu_top.eventually (eventually_gt_atTop (1 : ℝ))] with k hΓ hu1
  set u := 1 / a k
  have hu_pos : 0 < u := by linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos hu1
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
      have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      conv_lhs => rw [← hmul]
      rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']
      ring
    linarith
  have hstep1 :
      c₀ / (2 * C_cmp * C_γ) * Real.sqrt u ≤ (c₀ / Real.log u) / (C_cmp * (C_γ * a k)) := by
    have ha_eq : a k = 1 / u := by simp [u]
    rw [ha_eq]
    have hrew : (c₀ / Real.log u) / (C_cmp * (C_γ * (1 / u))) =
        (c₀ / (C_cmp * C_γ)) * (u / Real.log u) := by
      field_simp [hlog_pos.ne', hC.ne', hCγ.ne', hu_pos.ne']
    rw [hrew]
    have hdiv : Real.sqrt u / 2 ≤ u / Real.log u := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      have hmul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hlog_le hsqrt_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ c₀ / (C_cmp * C_γ))
    have heqL : c₀ / (2 * C_cmp * C_γ) * Real.sqrt u =
        c₀ / (C_cmp * C_γ) * (Real.sqrt u / 2) := by
      field_simp [hC.ne', hCγ.ne']
    linarith
  have hstep2 :
      (c₀ / Real.log u) / (C_cmp * (C_γ * a k)) ≤ (c₀ / Real.log u) / (c_cmp k * γ k) := by
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (hc_pos k) (hγ_pos k))
      (mul_le_mul (hc_le k) (hγ_le k) (hγ_pos k).le hC.le)
  have hstep3 : (c₀ / Real.log u) / (c_cmp k * γ k) ≤ Γ_bd k / (c_cmp k * γ k) :=
    div_le_div_of_nonneg_right hΓ (mul_pos (hc_pos k) (hγ_pos k)).le
  exact (hstep1.trans hstep2).trans hstep3

end FiniteChainThreshold

end

end MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge

#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.carreDuChampK_eq_integral
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.carreDuChampK_nonneg
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.carreDuChampK_liftMid
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.dirichletK_mul_eigenObs_operator_form
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.dirichletK_mul_eigenObs_eq_ims
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.integral_sq_mul_carreDuChampK_eq
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.dirichletK_mul_eigenObs_le_carreDuChamp
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.dirichletK_mul_indThreeSliceObs_eq_restrict
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.killedLambdaK_support_ims_mass_bound
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.condVar_mul_measurable_ae
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.condVar_mul_exteriorMeas_ae
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.setIntegral_condVar_le_integral_condVar_mul_of_softCutoff
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.badCondVar_le_four_ims_of_softCutoff
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.badCondVar_le_four_ims_of_softCutoff_twoSet
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.abs_unitRamp_sub_le
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.measurable_exteriorSigma_collarRampObs
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.collarRampObs_eq_one_of_mem_bad
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.collarRampObs_support_subset
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.carreDuChampK_collarRampObs_le
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.measurable_exteriorSigma_centeredCollarRampObs
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.rel_badExteriorCondVar_le_of_softCutoff_ims
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.chainRamp_carreDuChamp_le
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.finiteChain_ims_sufficient_rate_iff
#print axioms MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge.oneStep_log_ramp_fails_gap_threshold
