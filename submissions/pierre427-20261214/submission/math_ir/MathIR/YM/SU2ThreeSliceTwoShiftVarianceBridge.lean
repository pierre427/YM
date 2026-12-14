/-
  MathIR/YM/SU2ThreeSliceTwoShiftVarianceBridge.lean
  --------------------------------------------------
  P0 (2026-12-02): Killed-Chain Two-Shift Conditional-Independence Variance Bound,
  Exact Localization Substitution on `1_B · F`, and Relative Endpoint Tracking `c_cmp`
  Explicitly (`BadVar / TotalExteriorVar`) (`leanprover/lean4:v4.32.0`, targeted Mathlib
  imports only, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero
  warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `sliceHaar (spatialTorus3D L)`,
  `VacuumThreeSliceLawWitness.threeSliceLaw E`, `CanonicalTransferOperatorVacuum.groundStateMeasure E`,
  `doobMarkovOp E`, `SU2ThreeSliceBadExteriorVariance.exteriorSigma L B m s`, and
  `SU2ThreeSlicePathShiftKilledBridge` (`pathShiftFwd`, `pathShiftSym`, `dirichletK`,
  `liftedEigenval`, `liftedEigenObs`, `restrictObs`)):

  1. **Section 1 — Two-Shift Conditional-Independence Variance Bound:**
     - `revTriple ((Um, U0), Up) := ((Up, U0), Um)` and `revTripleObs g`, with exact
       `threeSliceLaw E` invariance (`integral_revTriple`).
     - `pathShiftFwd2 E g := pathShiftFwd E (pathShiftFwd E g)` (2-step forward shift),
       depending only on `Y1 p = p.2` (`pathShiftFwd2_eq_iterated`), hence
       `exteriorSigma L B m s`-measurable (`stronglyMeasurable_exteriorSigma_pathShiftFwd2`).
     - Exact 2-step upper bound (`twoShiftDiffSq_le_eight_dirichletK`):
       `2 * ∫ g² dμ₃ - 2 * ∫ g * S² g dμ₃ ≤ 8 * dirichletK E g`.
     - Exact conditional-independence identity given `Y1` (`twoShiftDiffSq_eq_condIndep_sum`):
       `2 * ∫ g² dμ₃ - 2 * ∫ g * S² g dμ₃ = ∫ (g - m_L)² dμ₃ + ∫ (rev g - m_R)² dμ₃ + ∫ (φ_L - φ_R)² dπ`,
       where `m_L = S²(rev g)` and `m_R = S²(g)` are `exteriorSigma L B m s`-measurable.
     - **`exteriorCondVar_add_rev_le_eight_dirichletK`** and **`exteriorCondVar_le_eight_dirichletK`**:
       for general `g`, `∫ Var[g | 𝒢_s] + ∫ Var[rev g | 𝒢_s] ≤ 8 * dirichletK E g` and
       `∫ Var[g | 𝒢_s] ≤ 8 * dirichletK E g`.
     - **Exact Factor-4 Theorem (`exteriorCondVar_le_four_dirichletK_of_revSymm`)**:
       for time-reversal symmetric `g` (`∀ p, g (revTriple p) = g p`),
       `∫ p, Var[g; threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤ 4 * dirichletK E g`,
       together with the 8-shift average corollary
       `avgExteriorCondVar_triple_le_four_dirichletK_of_revSymm`.

  2. **Section 2 — Application to `g = 1_B · F` & Exact Localization Substitution:**
     - `liftedEigenObs_revSymm`, `restrictObs_revSymm`, `middleSlice_preimage_revSymm`,
       and `wilsonGoodExterior_revSymm`.
     - **`setIntegral_condVar_eq_integral_condVar_restrict`**: for any `𝒢_s`-measurable `S`,
       `∫ p in S, Var[F; μ₃ | 𝒢_s] p ∂μ₃ = ∫ p, Var[restrictObs S _ F; μ₃ | 𝒢_s] p ∂μ₃`.
     - **Headline Localization Variance Bounds:**
       - **`badCondVar_liftedEigenObs_le_four_localization`** (time-reversal symmetric `S`):
         `∫ p in S, Var[F; μ₃ | 𝒢_s] p ∂μ₃ ≤ 4 * ((1 - ℓ) * ∫_S F² dμ₃ + ∫_S F * K(1_{Sᶜ} F) dμ₃)`.
       - **`badCondVar_liftedEigenObs_le_eight_localization`** (general `𝒢_s`-measurable `S`, factor `8`).

  3. **Section 3 — Relative Endpoint Tracking `c_cmp` Explicitly (`BadVar / TotalExteriorVar`):**
     - **`one_sub_liftedEigenval_div_one_sub_sq`**: for `r ≠ 1`, `r ≠ -1`,
       `(1 - ℓ(r)) / (1 - r²) = 1 / ((1 + r) * (2 + 1 / ℓ(r)))`, and `≤ 1 / 2` for `0 ≤ r < 1`.
     - **`rel_badExteriorCondVar_le_of_killed_localization_and_comparator`**:
       for `P f = r • f` (`0 ≤ r < 1`, `0 < ‖f‖₂²`), an 8-shift family `Good s` where each
       `Good s` is `exteriorSigma L B m s`-measurable and time-reversal symmetric, and a lower
       comparator `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` (`0 < c_cmp`):
       `avgBadExteriorCondVar E B m Good f / avgExteriorCondVar E B m f ≤
         (4 * (1 + 2 * ℓ)² / c_cmp) *
           ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgBadMassRatio E Good f r +
             (1 / (1 - r²)) * avgBoundaryRatio E Good hGood_m0 f r)`.
     - **`rel_badExteriorCondVar_le_finiteScale_of_killed_localization`**: finite-scale
       instantiation plugging in `c_cmp = Real.exp (-48 * |β| * L³) / 8` from
       `avgExteriorCondVar_ge_finiteScale_dirichlet`.

  classification: derived_lemma (two-shift conditional-independence variance bound `≤ 4 E_K(g)`,
    exact localization substitution on `1_B · F`, and relative bad-exterior endpoint tracking
    `c_cmp` explicitly).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove a cutoff-uniform (`L`- and `β`-independent) local boundary estimate on
    `avgBoundaryRatio` or `avgBadMassRatio`.
  - Does NOT prove a cutoff-uniform lower comparator `c_cmp(a)` (the finite-scale instantiation
    carries the explicit volume-exponential prefactor `32 * exp(48 |β| L³) * (1 + 2 ℓ)²`).
  - Does NOT prove the continuum 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Probability.CondVar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2VacuumOverlappingBlockComparison
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2WilsonExteriorLowerComparator
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge

namespace MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge

noncomputable section

variable {L B m : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "Cfg3" => ThreeSliceConfig (spatialTorus3D L)

private lemma integrable_prod_groundState_of_bound (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Φ : Cfg → Cfg → ℝ) (hmeas : Measurable (Function.uncurry Φ))
    {M : ℝ} (hbd : ∀ U V, |Φ U V| ≤ M) :
    Integrable (Function.uncurry Φ)
      ((groundStateMeasure E).prod (groundStateMeasure E)) :=
  Integrable.of_bound hmeas.aestronglyMeasurable M
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs, Function.uncurry] using hbd p.1 p.2)

private lemma memLp_obs_threeSlice (E : PrincipalEigenpair (spatialTorus3D L) β)
    (G : BoundedMeasurableObs Cfg3) :
    MemLp (fun p : Cfg3 => G p) 2 (threeSliceLaw E) := by
  rcases G.bounded' with ⟨M, hM⟩
  exact MemLp.of_bound G.measurable'.aestronglyMeasurable M
    (Eventually.of_forall fun p => by
      change ‖G p‖ ≤ M
      rw [Real.norm_eq_abs]
      exact hM p)

-- ============================================================================
-- Section 1: Two-Shift Conditional-Independence Variance Bound
-- ============================================================================

section TwoShiftVariance

/-- Time-reversal involution on three-slice configurations: `((Um, U0), Up) ↦ ((Up, U0), Um)`. -/
def revTriple (p : Cfg3) : Cfg3 := ((p.2, p.1.2), p.1.1)

lemma revTriple_involutive (p : Cfg3) : revTriple (revTriple p) = p := by
  rcases p with ⟨⟨Um, U0⟩, Up⟩
  rfl

lemma measurable_revTriple : Measurable (revTriple (L := L)) :=
  (measurable_snd.prodMk (measurable_snd.comp measurable_fst)).prodMk
    (measurable_fst.comp measurable_fst)

/-- Time-reversed observable `p ↦ g (revTriple p)` on `ThreeSliceConfig (spatialTorus3D L)`. -/
def revTripleObs (g : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 where
  toFun p := g (revTriple p)
  measurable' := g.measurable'.comp measurable_revTriple
  bounded' := by
    rcases g.bounded' with ⟨M, hM⟩
    exact ⟨M, fun p => hM (revTriple p)⟩

lemma revTripleObs_apply (g : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    revTripleObs g p = g (revTriple p) := rfl

lemma revTripleObs_revTripleObs (g : BoundedMeasurableObs Cfg3) :
    revTripleObs (revTripleObs g) = g := by
  ext p
  simp [revTripleObs_apply, revTriple_involutive]

/-- **Time-Reversal Invariance of `threeSliceLaw E`:**
    `∫ p, g (revTriple p) ∂(threeSliceLaw E) = ∫ p, g p ∂(threeSliceLaw E)`. -/
theorem integral_revTriple (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) :
    ∫ p, revTripleObs g p ∂(threeSliceLaw E) = ∫ p, g p ∂(threeSliceLaw E) := by
  let π := groundStateMeasure E
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases g.nonneg_bound with ⟨Mg, _, hMg⟩
  let Φ : Cfg → Cfg → Cfg → ℝ := fun Um U0 Up =>
    doobKernel E Um U0 * doobKernel E U0 Up * g ((Up, U0), Um)
  have hΦ_bd : ∀ Um U0 Up, |Φ Um U0 Up| ≤ MK ^ 2 * Mg := by
    intro Um U0 Up
    simp only [Φ, abs_mul]
    have h12 : |doobKernel E Um U0| * |doobKernel E U0 Up| ≤ MK ^ 2 := by
      calc |doobKernel E Um U0| * |doobKernel E U0 Up|
          ≤ MK * MK := mul_le_mul (hMK Um U0) (hMK U0 Up) (abs_nonneg _) hMK0
        _ = MK ^ 2 := by ring
    exact mul_le_mul h12 (hMg ((Up, U0), Um)) (abs_nonneg _) (pow_nonneg hMK0 2)
  have hΦ_meas : Measurable (fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) := by
    have hk1 : Measurable (fun q : (Cfg × Cfg) × Cfg => doobKernel E q.1.1 q.1.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : (Cfg × Cfg) × Cfg => (q.1.1, q.1.2))
      exact (doobKernelBM E).measurable'.comp measurable_fst
    have hk2 : Measurable (fun q : (Cfg × Cfg) × Cfg => doobKernel E q.1.2 q.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : (Cfg × Cfg) × Cfg => (q.1.2, q.2))
      exact (doobKernelBM E).measurable'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hg : Measurable (fun q : (Cfg × Cfg) × Cfg => g ((q.2, q.1.2), q.1.1)) :=
      g.measurable'.comp measurable_revTriple
    exact (hk1.mul hk2).mul hg
  rw [integral_threeSliceLaw_eq_iterated E (revTripleObs g), integral_threeSliceLaw_eq_iterated E g]
  change ∫ Um, ∫ U0, ∫ Up, Φ Um U0 Up ∂π ∂π ∂π = _
  have hswap1 : ∫ Um, (∫ U0, (∫ Up, Φ Um U0 Up ∂π) ∂π) ∂π =
      ∫ U0, (∫ Um, (∫ Up, Φ Um U0 Up ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun Um U0 => ∫ Up, Φ Um U0 Up ∂π) ?_ (M := MK ^ 2 * Mg) ?_
    · exact hΦ_meas.stronglyMeasurable.integral_prod_right.measurable
    · intro Um U0
      calc |∫ Up, Φ Um U0 Up ∂π|
          ≤ ∫ Up, |Φ Um U0 Up| ∂π := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun Up => Φ Um U0 Up)
        _ ≤ ∫ _Up, MK ^ 2 * Mg ∂π :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun Up => hΦ_bd Um U0 Up)
        _ = MK ^ 2 * Mg := by rw [integral_const, probReal_univ, one_smul]
  rw [hswap1]
  have hswap2 : ∀ U0 : Cfg, ∫ Um, (∫ Up, Φ Um U0 Up ∂π) ∂π = ∫ Up, (∫ Um, Φ Um U0 Up ∂π) ∂π := by
    intro U0
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E (fun Um Up => Φ Um U0 Up) ?_
      (M := MK ^ 2 * Mg) (fun Um Up => hΦ_bd Um U0 Up)
    change Measurable ((fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) ∘
      fun r : Cfg × Cfg => ((r.1, U0), r.2))
    exact hΦ_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  simp_rw [hswap2]
  have hswap3 : ∫ U0, (∫ Up, (∫ Um, Φ Um U0 Up ∂π) ∂π) ∂π =
      ∫ Up, (∫ U0, (∫ Um, Φ Um U0 Up ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun U0 Up => ∫ Um, Φ Um U0 Up ∂π) ?_ (M := MK ^ 2 * Mg) ?_
    · have hm : Measurable (fun r : (Cfg × Cfg) × Cfg => Φ r.2 r.1.1 r.1.2) := by
        change Measurable ((fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) ∘
          fun r : (Cfg × Cfg) × Cfg => ((r.2, r.1.1), r.1.2))
        exact hΦ_meas.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    · intro U0 Up
      calc |∫ Um, Φ Um U0 Up ∂π|
          ≤ ∫ Um, |Φ Um U0 Up| ∂π := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun Um => Φ Um U0 Up)
        _ ≤ ∫ _Um, MK ^ 2 * Mg ∂π :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun Um => hΦ_bd Um U0 Up)
        _ = MK ^ 2 * Mg := by rw [integral_const, probReal_univ, one_smul]
  rw [hswap3]
  refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
  simp only [Φ]
  rw [doobKernel_symm E Um U0, doobKernel_symm E U0 Up]
  ring

/-- Two-step forward path-shift operator `S² g := pathShiftFwd E (pathShiftFwd E g)`. -/
def pathShiftFwd2 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg3 :=
  pathShiftFwd E (pathShiftFwd E g)

lemma pathShiftFwd2_one (E : PrincipalEigenpair (spatialTorus3D L) β) :
    pathShiftFwd2 E 1 = 1 := by
  unfold pathShiftFwd2
  rw [pathShiftFwd_one, pathShiftFwd_one]

/-- Exact 2-fold iterated Doob-kernel representation of `pathShiftFwd2 E g`, exhibiting that
    `pathShiftFwd2 E g p` depends only on `p.2 = Y1 p`. -/
lemma pathShiftFwd2_eq_iterated (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftFwd2 E g p =
      ∫ V, ∫ W, doobKernel E p.2 V * doobKernel E V W * g ((p.2, V), W)
        ∂(groundStateMeasure E) ∂(groundStateMeasure E) := by
  unfold pathShiftFwd2
  rw [pathShiftFwd_eq_integral_groundState]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  dsimp only
  rw [pathShiftFwd_eq_integral_groundState, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W => by ring)

/-- Single-slice `BoundedMeasurableObs Cfg` representation of `pathShiftFwd2 E g`:
    `pathShiftFwd2Slice E g Up = pathShiftFwd2 E g ((Up, Up), Up)`. -/
def pathShiftFwd2Slice (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) : BoundedMeasurableObs Cfg where
  toFun Up := pathShiftFwd2 E g ((Up, Up), Up)
  measurable' :=
    (pathShiftFwd2 E g).measurable'.comp ((measurable_id.prodMk measurable_id).prodMk measurable_id)
  bounded' := by
    rcases (pathShiftFwd2 E g).bounded' with ⟨M, hM⟩
    exact ⟨M, fun Up => hM ((Up, Up), Up)⟩

lemma pathShiftFwd2_eq_slice (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) (p : Cfg3) :
    pathShiftFwd2 E g p = pathShiftFwd2Slice E g (Y1 p) := by
  change pathShiftFwd2 E g p = pathShiftFwd2 E g ((p.2, p.2), p.2)
  rw [pathShiftFwd2_eq_iterated, pathShiftFwd2_eq_iterated]

/-- Because `pathShiftFwd2 E g` depends only on `Y1 p = p.2`, it is `exteriorSigma L B m s`-measurable
    for every shift class `s`. -/
lemma stronglyMeasurable_exteriorSigma_pathShiftFwd2 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (g : BoundedMeasurableObs Cfg3) :
    StronglyMeasurable[exteriorSigma L B m s] (fun p : Cfg3 => pathShiftFwd2 E g p) := by
  have hproj_meas : Measurable[exteriorSigma L B m s] (exteriorProj L B m s) :=
    Measurable.of_comap_le le_rfl
  have hY1_meas : Measurable[exteriorSigma L B m s] (Y1 (S := spatialTorus3D L)) := by
    change Measurable[exteriorSigma L B m s] ((Prod.fst ∘ Prod.snd) ∘ exteriorProj L B m s)
    exact (measurable_fst.comp measurable_snd).comp hproj_meas
  have hfun : (fun p : Cfg3 => pathShiftFwd2 E g p) =
      (pathShiftFwd2Slice E g) ∘ (Y1 (S := spatialTorus3D L)) := by
    funext p
    exact pathShiftFwd2_eq_slice E g p
  rw [hfun]
  exact ((pathShiftFwd2Slice E g).measurable'.comp hY1_meas).stronglyMeasurable

/-- Exact `dirichletK` rewrite in terms of `pathShiftFwd`:
    `dirichletK E g = ∫ g² dμ₃ - ∫ g * S g dμ₃`. -/
lemma dirichletK_eq_sub_pathShiftFwd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) :
    dirichletK E g =
      ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - ∫ p, g p * pathShiftFwd E g p ∂(threeSliceLaw E) := by
  have hbwd_eq : ∫ p, g p * pathShiftBwd E g p ∂(threeSliceLaw E) =
      ∫ p, g p * pathShiftFwd E g p ∂(threeSliceLaw E) := by
    have h := l2Inner_pathShiftFwd_eq_pathShiftBwd E g g
    have hcomm : (fun p => g p * pathShiftBwd E g p) = fun p => pathShiftBwd E g p * g p := by
      funext p; ring
    rw [hcomm, ← h]
  have hsym_eq : ∫ p, g p * pathShiftSym E g p ∂(threeSliceLaw E) =
      ∫ p, g p * pathShiftFwd E g p ∂(threeSliceLaw E) := by
    have hrew : (fun p => g p * pathShiftSym E g p) =
        fun p => (1 / 2 : ℝ) * ((g * pathShiftFwd E g) p + (g * pathShiftBwd E g) p) := by
      funext p; rw [pathShiftSym_apply]; change g p * _ = (1 / 2 : ℝ) * (g p * _ + g p * _); ring
    rw [hrew, integral_const_mul,
      integral_add ((g * pathShiftFwd E g).integrable _) ((g * pathShiftBwd E g).integrable _)]
    change (1 / 2 : ℝ) * (∫ p, g p * pathShiftFwd E g p ∂(threeSliceLaw E) +
      ∫ p, g p * pathShiftBwd E g p ∂(threeSliceLaw E)) = _
    rw [hbwd_eq]
    ring
  unfold dirichletK
  have hrew : (fun p => g p * (g p - pathShiftSym E g p)) =
      fun p => (g * g) p - (g * pathShiftSym E g) p := by
    funext p; change g p * (g p - pathShiftSym E g p) = g p * g p - g p * pathShiftSym E g p; ring
  rw [hrew, integral_sub ((g * g).integrable _) ((g * pathShiftSym E g).integrable _)]
  have hsq : ∫ p, (g * g) p ∂(threeSliceLaw E) = ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) :=
    integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
  rw [hsq]
  change ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - ∫ p, g p * pathShiftSym E g p ∂(threeSliceLaw E) = _
  rw [hsym_eq]

/-- Two-shift difference-squared expectation `E₅[(g(X) - g(Z))²] = 2‖g‖² - 2⟨g, S² g⟩`. -/
def twoShiftDiffSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) : ℝ :=
  2 * ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - 2 * ∫ p, g p * pathShiftFwd2 E g p ∂(threeSliceLaw E)

/-- **Two-Shift Algebraic Upper Bound (`E₅[(g(X) - g(Z))²] ≤ 8 E_K(g)`):**
    Integrating `(g(X) - g(Z))² ≤ 2 (g(X) - g(Y))² + 2 (g(Y) - g(Z))²` along two forward
    `doobKernelK` steps yields `twoShiftDiffSq E g ≤ 8 * dirichletK E g`. -/
theorem twoShiftDiffSq_le_eight_dirichletK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) :
    twoShiftDiffSq E g ≤ 8 * dirichletK E g := by
  -- Helper observable h(q) = g(q)² - 2 g(q) (S g)(q) + S(g²)(q) = ∫_W (g(q) - g(q'))² dK(q₂, W)
  let hStep : BoundedMeasurableObs Cfg3 :=
    g * g - (2 : ℝ) • (g * pathShiftFwd E g) + pathShiftFwd E (g * g)
  have hhStep_apply : ∀ q : Cfg3,
      hStep q = (g q) ^ 2 - 2 * g q * pathShiftFwd E g q + pathShiftFwd E (g * g) q := by
    intro q
    change g q * g q - 2 * (g q * pathShiftFwd E g q) + pathShiftFwd E (g * g) q = _
    ring
  have hstep_eq : ∀ q : Cfg3,
      ∫ W, (g q - g ((q.1.2, q.2), W)) ^ 2 ∂(doobKernelK E q.2) = hStep q := by
    intro q
    let g1 : BoundedMeasurableObs Cfg := (-2 * g q) • sliceFwdObs g q.1.2 q.2
    let g2 : BoundedMeasurableObs Cfg := sliceFwdObs (g * g) q.1.2 q.2
    have hexp : (fun W : Cfg => (g q - g ((q.1.2, q.2), W)) ^ 2) =
        fun W => (g q) ^ 2 + (g1 + g2) W := by
      funext W
      change (g q - g ((q.1.2, q.2), W)) ^ 2 =
        (g q) ^ 2 + ((-2 * g q) * g ((q.1.2, q.2), W) +
          (g ((q.1.2, q.2), W) * g ((q.1.2, q.2), W)))
      ring
    rw [hexp, integral_add (integrable_const _) ((g1 + g2).integrable _),
      integral_const, probReal_univ, one_smul]
    change (g q) ^ 2 + ∫ W, (g1 W + g2 W) ∂(doobKernelK E q.2) = hStep q
    rw [integral_add (g1.integrable _) (g2.integrable _)]
    have hg1 : ∫ W, g1 W ∂(doobKernelK E q.2) = (-2 * g q) * pathShiftFwd E g q := by
      change ∫ W, (-2 * g q) * sliceFwdObs g q.1.2 q.2 W ∂(doobKernelK E q.2) = _
      rw [integral_const_mul]
      congr 1
      exact (pathShiftFwd_eq_integral_doobKernelK E g q).symm
    have hg2 : ∫ W, g2 W ∂(doobKernelK E q.2) = pathShiftFwd E (g * g) q :=
      (pathShiftFwd_eq_integral_doobKernelK E (g * g) q).symm
    rw [hg1, hg2, hhStep_apply]
    ring
  have hpt_V : ∀ (p : Cfg3) (V : Cfg),
      (g p) ^ 2 - 2 * g p * pathShiftFwd E g ((p.1.2, p.2), V) +
          pathShiftFwd E (g * g) ((p.1.2, p.2), V) ≤
        2 * (g p - g ((p.1.2, p.2), V)) ^ 2 + 2 * hStep ((p.1.2, p.2), V) := by
    intro p V
    let Y : Cfg3 := ((p.1.2, p.2), V)
    have hLHS : ∫ W, (g p - g ((p.2, V), W)) ^ 2 ∂(doobKernelK E V) =
        (g p) ^ 2 - 2 * g p * pathShiftFwd E g Y + pathShiftFwd E (g * g) Y := by
      let g1 : BoundedMeasurableObs Cfg := (-2 * g p) • sliceFwdObs g p.2 V
      let g2 : BoundedMeasurableObs Cfg := sliceFwdObs (g * g) p.2 V
      have hexp : (fun W : Cfg => (g p - g ((p.2, V), W)) ^ 2) =
          fun W => (g p) ^ 2 + (g1 + g2) W := by
        funext W
        change (g p - g ((p.2, V), W)) ^ 2 =
          (g p) ^ 2 + ((-2 * g p) * g ((p.2, V), W) + (g ((p.2, V), W) * g ((p.2, V), W)))
        ring
      rw [hexp, integral_add (integrable_const _) ((g1 + g2).integrable _),
        integral_const, probReal_univ, one_smul]
      change (g p) ^ 2 + ∫ W, (g1 W + g2 W) ∂(doobKernelK E V) = _
      rw [integral_add (g1.integrable _) (g2.integrable _)]
      have hg1 : ∫ W, g1 W ∂(doobKernelK E V) = (-2 * g p) * pathShiftFwd E g Y := by
        change ∫ W, (-2 * g p) * sliceFwdObs g p.2 V W ∂(doobKernelK E V) = _
        rw [integral_const_mul]
        congr 1
        exact (pathShiftFwd_eq_integral_doobKernelK E g Y).symm
      have hg2 : ∫ W, g2 W ∂(doobKernelK E V) = pathShiftFwd E (g * g) Y :=
        (pathShiftFwd_eq_integral_doobKernelK E (g * g) Y).symm
      rw [hg1, hg2]
      ring
    have hRHS : 2 * (g p - g Y) ^ 2 + 2 * hStep Y =
        ∫ W, (2 * (g p - g Y) ^ 2 + 2 * (g Y - g ((p.2, V), W)) ^ 2) ∂(doobKernelK E V) := by
      have hint_sq : Integrable (fun W => (g Y - g ((p.2, V), W)) ^ 2) (doobKernelK E V) := by
        let hobs : BoundedMeasurableObs Cfg :=
          (g Y • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V) *
            (g Y • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V)
        have hrew : (fun W => (g Y - g ((p.2, V), W)) ^ 2) = fun W => hobs W := by
          funext W
          change (g Y - g ((p.2, V), W)) ^ 2 =
            (g Y * 1 - g ((p.2, V), W)) * (g Y * 1 - g ((p.2, V), W))
          ring
        rw [hrew]
        exact hobs.integrable _
      rw [integral_add (integrable_const _) (hint_sq.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, ← hstep_eq Y]
    rw [← hLHS, hRHS]
    have hintL : Integrable (fun W => (g p - g ((p.2, V), W)) ^ 2) (doobKernelK E V) := by
      let hobs : BoundedMeasurableObs Cfg :=
        (g p • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V) *
          (g p • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V)
      have hrew : (fun W => (g p - g ((p.2, V), W)) ^ 2) = fun W => hobs W := by
        funext W
        change (g p - g ((p.2, V), W)) ^ 2 =
          (g p * 1 - g ((p.2, V), W)) * (g p * 1 - g ((p.2, V), W))
        ring
      rw [hrew]
      exact hobs.integrable _
    have hintR : Integrable (fun W => 2 * (g p - g Y) ^ 2 + 2 * (g Y - g ((p.2, V), W)) ^ 2)
        (doobKernelK E V) := by
      let hobs : BoundedMeasurableObs Cfg :=
        (g Y • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V) *
          (g Y • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.2 V)
      have hint_sq2 : Integrable (fun W => (g Y - g ((p.2, V), W)) ^ 2) (doobKernelK E V) := by
        have hrew : (fun W => (g Y - g ((p.2, V), W)) ^ 2) = fun W => hobs W := by
          funext W
          change (g Y - g ((p.2, V), W)) ^ 2 =
            (g Y * 1 - g ((p.2, V), W)) * (g Y * 1 - g ((p.2, V), W))
          ring
        rw [hrew]
        exact hobs.integrable _
      exact (integrable_const _).add (hint_sq2.const_mul 2)
    refine integral_mono hintL hintR fun W => ?_
    nlinarith [sq_nonneg ((g p - g Y) - (g Y - g ((p.2, V), W)))]
  have hpt_p : ∀ p : Cfg3,
      (g p) ^ 2 - 2 * g p * pathShiftFwd2 E g p + pathShiftFwd2 E (g * g) p ≤
        2 * hStep p + 2 * pathShiftFwd E hStep p := by
    intro p
    let Lobs : BoundedMeasurableObs Cfg :=
      ((g p) ^ 2) • (1 : BoundedMeasurableObs Cfg) -
        (2 * g p) • sliceFwdObs (pathShiftFwd E g) p.1.2 p.2 +
        sliceFwdObs (pathShiftFwd E (g * g)) p.1.2 p.2
    let R1obs : BoundedMeasurableObs Cfg :=
      (2 : ℝ) • ((g p • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.1.2 p.2) *
        (g p • (1 : BoundedMeasurableObs Cfg) - sliceFwdObs g p.1.2 p.2))
    let R2obs : BoundedMeasurableObs Cfg := (2 : ℝ) • sliceFwdObs hStep p.1.2 p.2
    have hmono : ∫ V, Lobs V ∂(doobKernelK E p.2) ≤
        ∫ V, (R1obs + R2obs) V ∂(doobKernelK E p.2) := by
      refine integral_mono (Lobs.integrable _) ((R1obs + R2obs).integrable _) fun V => ?_
      have hL : Lobs V = (g p) ^ 2 - 2 * g p * pathShiftFwd E g ((p.1.2, p.2), V) +
          pathShiftFwd E (g * g) ((p.1.2, p.2), V) := by
        change (g p) ^ 2 * 1 - 2 * g p * pathShiftFwd E g ((p.1.2, p.2), V) +
          pathShiftFwd E (g * g) ((p.1.2, p.2), V) = _
        ring
      have hR : (R1obs + R2obs) V = 2 * (g p - g ((p.1.2, p.2), V)) ^ 2 +
          2 * hStep ((p.1.2, p.2), V) := by
        change 2 * ((g p * 1 - g ((p.1.2, p.2), V)) * (g p * 1 - g ((p.1.2, p.2), V))) +
          2 * hStep ((p.1.2, p.2), V) = _
        ring
      rw [hL, hR]
      exact hpt_V p V
    have hL_eval : ∫ V, Lobs V ∂(doobKernelK E p.2) =
        (g p) ^ 2 - 2 * g p * pathShiftFwd2 E g p + pathShiftFwd2 E (g * g) p := by
      change ∫ V, (((g p) ^ 2 • (1 : BoundedMeasurableObs Cfg) -
          (2 * g p) • sliceFwdObs (pathShiftFwd E g) p.1.2 p.2) V +
        sliceFwdObs (pathShiftFwd E (g * g)) p.1.2 p.2 V) ∂(doobKernelK E p.2) = _
      rw [integral_add
        (((g p) ^ 2 • (1 : BoundedMeasurableObs Cfg) -
          (2 * g p) • sliceFwdObs (pathShiftFwd E g) p.1.2 p.2).integrable _)
        ((sliceFwdObs (pathShiftFwd E (g * g)) p.1.2 p.2).integrable _)]
      have h12 : ∫ V, ((g p) ^ 2 • (1 : BoundedMeasurableObs Cfg) -
          (2 * g p) • sliceFwdObs (pathShiftFwd E g) p.1.2 p.2) V ∂(doobKernelK E p.2) =
          (g p) ^ 2 - 2 * g p * pathShiftFwd2 E g p := by
        change ∫ V, ((g p) ^ 2 * 1 -
            (2 * g p) * sliceFwdObs (pathShiftFwd E g) p.1.2 p.2 V) ∂(doobKernelK E p.2) = _
        rw [integral_sub (integrable_const _)
          (((sliceFwdObs (pathShiftFwd E g) p.1.2 p.2).integrable _).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        have hS2 := (pathShiftFwd_eq_integral_doobKernelK E (pathShiftFwd E g) p).symm
        change (g p) ^ 2 * 1 - 2 * g p * (∫ V, pathShiftFwd E g ((p.1.2, p.2), V) ∂(doobKernelK E p.2)) = _
        rw [hS2]
        unfold pathShiftFwd2
        ring
      have h3 : ∫ V, sliceFwdObs (pathShiftFwd E (g * g)) p.1.2 p.2 V ∂(doobKernelK E p.2) =
          pathShiftFwd2 E (g * g) p :=
        (pathShiftFwd_eq_integral_doobKernelK E (pathShiftFwd E (g * g)) p).symm
      rw [h12, h3]
    have hR_eval : ∫ V, (R1obs + R2obs) V ∂(doobKernelK E p.2) =
        2 * hStep p + 2 * pathShiftFwd E hStep p := by
      change ∫ V, (R1obs V + R2obs V) ∂(doobKernelK E p.2) = _
      rw [integral_add (R1obs.integrable _) (R2obs.integrable _)]
      have hR1 : ∫ V, R1obs V ∂(doobKernelK E p.2) = 2 * hStep p := by
        have hrew : (fun V => R1obs V) = fun V => 2 * (g p - g ((p.1.2, p.2), V)) ^ 2 := by
          funext V
          change 2 * ((g p * 1 - g ((p.1.2, p.2), V)) * (g p * 1 - g ((p.1.2, p.2), V))) = _
          ring
        rw [hrew, integral_const_mul, hstep_eq p]
      have hR2 : ∫ V, R2obs V ∂(doobKernelK E p.2) = 2 * pathShiftFwd E hStep p := by
        change ∫ V, 2 * sliceFwdObs hStep p.1.2 p.2 V ∂(doobKernelK E p.2) = _
        rw [integral_const_mul]
        congr 1
        exact (pathShiftFwd_eq_integral_doobKernelK E hStep p).symm
      rw [hR1, hR2]
    linarith
  let Ltot : BoundedMeasurableObs Cfg3 :=
    g * g - (2 : ℝ) • (g * pathShiftFwd2 E g) + pathShiftFwd2 E (g * g)
  let Rtot : BoundedMeasurableObs Cfg3 := (2 : ℝ) • hStep + (2 : ℝ) • pathShiftFwd E hStep
  have hint_mono : ∫ p, Ltot p ∂(threeSliceLaw E) ≤ ∫ p, Rtot p ∂(threeSliceLaw E) := by
    refine integral_mono (Ltot.integrable _) (Rtot.integrable _) fun p => ?_
    have hL : Ltot p = (g p) ^ 2 - 2 * g p * pathShiftFwd2 E g p + pathShiftFwd2 E (g * g) p := by
      change g p * g p - 2 * (g p * pathShiftFwd2 E g p) + pathShiftFwd2 E (g * g) p = _
      ring
    have hR : Rtot p = 2 * hStep p + 2 * pathShiftFwd E hStep p := by
      change 2 * hStep p + 2 * pathShiftFwd E hStep p = _; rfl
    rw [hL, hR]
    exact hpt_p p
  have hLtot : ∫ p, Ltot p ∂(threeSliceLaw E) = twoShiftDiffSq E g := by
    change ∫ p, ((g * g - (2 : ℝ) • (g * pathShiftFwd2 E g)) p + pathShiftFwd2 E (g * g) p)
      ∂(threeSliceLaw E) = _
    rw [integral_add ((g * g - (2 : ℝ) • (g * pathShiftFwd2 E g)).integrable _)
      ((pathShiftFwd2 E (g * g)).integrable _)]
    have h12 : ∫ p, (g * g - (2 : ℝ) • (g * pathShiftFwd2 E g)) p ∂(threeSliceLaw E) =
        ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - 2 * ∫ p, g p * pathShiftFwd2 E g p ∂(threeSliceLaw E) := by
      change ∫ p, ((g * g) p - 2 * (g * pathShiftFwd2 E g) p) ∂(threeSliceLaw E) = _
      rw [integral_sub ((g * g).integrable _) (((g * pathShiftFwd2 E g).integrable _).const_mul 2),
        integral_const_mul]
      have hsq : ∫ p, (g * g) p ∂(threeSliceLaw E) = ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) :=
        integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
      rw [hsq]
      rfl
    have h3 : ∫ p, pathShiftFwd2 E (g * g) p ∂(threeSliceLaw E) =
        ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) := by
      unfold pathShiftFwd2
      rw [integral_pathShiftFwd, integral_pathShiftFwd]
      exact integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
    rw [h12, h3]
    unfold twoShiftDiffSq
    ring
  have hhStep_int : ∫ p, hStep p ∂(threeSliceLaw E) = 2 * dirichletK E g := by
    change ∫ p, ((g * g - (2 : ℝ) • (g * pathShiftFwd E g)) p + pathShiftFwd E (g * g) p)
      ∂(threeSliceLaw E) = _
    rw [integral_add ((g * g - (2 : ℝ) • (g * pathShiftFwd E g)).integrable _)
      ((pathShiftFwd E (g * g)).integrable _)]
    have h12 : ∫ p, (g * g - (2 : ℝ) • (g * pathShiftFwd E g)) p ∂(threeSliceLaw E) =
        ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - 2 * ∫ p, g p * pathShiftFwd E g p ∂(threeSliceLaw E) := by
      change ∫ p, ((g * g) p - 2 * (g * pathShiftFwd E g) p) ∂(threeSliceLaw E) = _
      rw [integral_sub ((g * g).integrable _) (((g * pathShiftFwd E g).integrable _).const_mul 2),
        integral_const_mul]
      have hsq : ∫ p, (g * g) p ∂(threeSliceLaw E) = ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) :=
        integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
      rw [hsq]
      rfl
    have h3 : ∫ p, pathShiftFwd E (g * g) p ∂(threeSliceLaw E) =
        ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) := by
      rw [integral_pathShiftFwd]
      exact integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
    rw [h12, h3, dirichletK_eq_sub_pathShiftFwd]
    ring
  have hRtot : ∫ p, Rtot p ∂(threeSliceLaw E) = 8 * dirichletK E g := by
    change ∫ p, (2 * hStep p + 2 * pathShiftFwd E hStep p) ∂(threeSliceLaw E) = _
    rw [integral_add ((hStep.integrable _).const_mul 2)
      (((pathShiftFwd E hStep).integrable _).const_mul 2),
      integral_const_mul, integral_const_mul, integral_pathShiftFwd, hhStep_int]
    ring
  linarith

/-- **Exact Projection Identity onto `Y1`:**
    For any `g : BoundedMeasurableObs Cfg3` and any single-slice `φ : BoundedMeasurableObs Cfg`,
    `∫ p, g p * φ (Y1 p) ∂(threeSliceLaw E) =
      ∫ Up, pathShiftFwd2Slice E (revTripleObs g) Up * φ Up ∂(groundStateMeasure E)`. -/
lemma integral_mul_Y1_eq_groundState (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) (φ : BoundedMeasurableObs Cfg) :
    ∫ p, g p * φ (Y1 p) ∂(threeSliceLaw E) =
      ∫ Up, pathShiftFwd2Slice E (revTripleObs g) Up * φ Up ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  let φObs : BoundedMeasurableObs Cfg3 :=
    { toFun := fun p => φ (Y1 p)
      measurable' := φ.measurable'.comp measurable_snd
      bounded' := by rcases φ.bounded' with ⟨M, hM⟩; exact ⟨M, fun p => hM (Y1 p)⟩ }
  rcases (doobKernelBM E).nonneg_bound with ⟨MK, hMK0, hMK⟩
  rcases g.nonneg_bound with ⟨Mg, hMg0, hMg⟩
  rcases φ.nonneg_bound with ⟨Mφ, _, hMφ⟩
  let Φ : Cfg → Cfg → Cfg → ℝ := fun Um U0 Up =>
    doobKernel E Um U0 * doobKernel E U0 Up * g ((Um, U0), Up) * φ Up
  have hΦ_bd : ∀ Um U0 Up, |Φ Um U0 Up| ≤ MK ^ 2 * Mg * Mφ := by
    intro Um U0 Up
    simp only [Φ, abs_mul]
    have h12 : |doobKernel E Um U0| * |doobKernel E U0 Up| ≤ MK ^ 2 := by
      calc |doobKernel E Um U0| * |doobKernel E U0 Up|
          ≤ MK * MK := mul_le_mul (hMK Um U0) (hMK U0 Up) (abs_nonneg _) hMK0
        _ = MK ^ 2 := by ring
    have h123 : |doobKernel E Um U0| * |doobKernel E U0 Up| * |g ((Um, U0), Up)| ≤ MK ^ 2 * Mg :=
      mul_le_mul h12 (hMg ((Um, U0), Up)) (abs_nonneg _) (pow_nonneg hMK0 2)
    exact mul_le_mul h123 (hMφ Up) (abs_nonneg _) (mul_nonneg (pow_nonneg hMK0 2) hMg0)
  have hΦ_meas : Measurable (fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) := by
    have hk1 : Measurable (fun q : (Cfg × Cfg) × Cfg => doobKernel E q.1.1 q.1.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : (Cfg × Cfg) × Cfg => (q.1.1, q.1.2))
      exact (doobKernelBM E).measurable'.comp measurable_fst
    have hk2 : Measurable (fun q : (Cfg × Cfg) × Cfg => doobKernel E q.1.2 q.2) := by
      change Measurable (Function.uncurry (doobKernel E) ∘
        fun q : (Cfg × Cfg) × Cfg => (q.1.2, q.2))
      exact (doobKernelBM E).measurable'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hφ : Measurable (fun q : (Cfg × Cfg) × Cfg => φ q.2) :=
      φ.measurable'.comp measurable_snd
    exact ((hk1.mul hk2).mul g.measurable').mul hφ
  have hLHS : ∫ p, g p * φ (Y1 p) ∂(threeSliceLaw E) =
      ∫ Um, ∫ U0, ∫ Up, Φ Um U0 Up ∂π ∂π ∂π := by
    change ∫ p, (g * φObs) p ∂(threeSliceLaw E) = _
    rw [integral_threeSliceLaw_eq_iterated E (g * φObs)]
    refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
    refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
    change doobKernel E Um U0 * doobKernel E U0 Up * (g ((Um, U0), Up) * φ Up) = Φ Um U0 Up
    simp only [Φ]
    ring
  rw [hLHS]
  have hswap1 : ∫ Um, (∫ U0, (∫ Up, Φ Um U0 Up ∂π) ∂π) ∂π =
      ∫ U0, (∫ Um, (∫ Up, Φ Um U0 Up ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun Um U0 => ∫ Up, Φ Um U0 Up ∂π) ?_ (M := MK ^ 2 * Mg * Mφ) ?_
    · exact hΦ_meas.stronglyMeasurable.integral_prod_right.measurable
    · intro Um U0
      calc |∫ Up, Φ Um U0 Up ∂π|
          ≤ ∫ Up, |Φ Um U0 Up| ∂π := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun Up => Φ Um U0 Up)
        _ ≤ ∫ _Up, MK ^ 2 * Mg * Mφ ∂π :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun Up => hΦ_bd Um U0 Up)
        _ = MK ^ 2 * Mg * Mφ := by rw [integral_const, probReal_univ, one_smul]
  rw [hswap1]
  have hswap2 : ∀ U0 : Cfg, ∫ Um, (∫ Up, Φ Um U0 Up ∂π) ∂π = ∫ Up, (∫ Um, Φ Um U0 Up ∂π) ∂π := by
    intro U0
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E (fun Um Up => Φ Um U0 Up) ?_
      (M := MK ^ 2 * Mg * Mφ) (fun Um Up => hΦ_bd Um U0 Up)
    change Measurable ((fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) ∘
      fun r : Cfg × Cfg => ((r.1, U0), r.2))
    exact hΦ_meas.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  simp_rw [hswap2]
  have hswap3 : ∫ U0, (∫ Up, (∫ Um, Φ Um U0 Up ∂π) ∂π) ∂π =
      ∫ Up, (∫ U0, (∫ Um, Φ Um U0 Up ∂π) ∂π) ∂π := by
    refine integral_integral_swap ?_
    refine integrable_prod_groundState_of_bound E
      (fun U0 Up => ∫ Um, Φ Um U0 Up ∂π) ?_ (M := MK ^ 2 * Mg * Mφ) ?_
    · have hm : Measurable (fun r : (Cfg × Cfg) × Cfg => Φ r.2 r.1.1 r.1.2) := by
        change Measurable ((fun q : (Cfg × Cfg) × Cfg => Φ q.1.1 q.1.2 q.2) ∘
          fun r : (Cfg × Cfg) × Cfg => ((r.2, r.1.1), r.1.2))
        exact hΦ_meas.comp ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))
      exact hm.stronglyMeasurable.integral_prod_right.measurable
    · intro U0 Up
      calc |∫ Um, Φ Um U0 Up ∂π|
          ≤ ∫ Um, |Φ Um U0 Up| ∂π := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun Um => Φ Um U0 Up)
        _ ≤ ∫ _Um, MK ^ 2 * Mg * Mφ ∂π :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Eventually.of_forall fun Um => hΦ_bd Um U0 Up)
        _ = MK ^ 2 * Mg * Mφ := by rw [integral_const, probReal_univ, one_smul]
  rw [hswap3]
  refine integral_congr_ae (Eventually.of_forall fun Up => ?_)
  change ∫ U0, ∫ Um, doobKernel E Um U0 * doobKernel E U0 Up * g ((Um, U0), Up) * φ Up ∂π ∂π =
    pathShiftFwd2 E (revTripleObs g) ((Up, Up), Up) * φ Up
  rw [pathShiftFwd2_eq_iterated E (revTripleObs g) ((Up, Up), Up), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U0 => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun Um => ?_)
  change doobKernel E Um U0 * doobKernel E U0 Up * g ((Um, U0), Up) * φ Up =
    doobKernel E Up U0 * doobKernel E U0 Um * g ((Um, U0), Up) * φ Up
  rw [doobKernel_symm E Um U0, doobKernel_symm E U0 Up]
  ring

/-- **Exact Conditional-Independence Decomposition of `twoShiftDiffSq E g`:**
    With `m_L := pathShiftFwd2 E (revTripleObs g)` (`= E[g(X) | U₊]`) and
    `m_R := pathShiftFwd2 E g` (`= E[g(Z) | U₊]`),
    `twoShiftDiffSq E g =
      ∫ (g - m_L)² dμ₃ + ∫ (revTripleObs g - m_R)² dμ₃ + ∫ (φ_L - φ_R)² dπ`. -/
theorem twoShiftDiffSq_eq_condIndep_sum (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3) :
    twoShiftDiffSq E g =
      (∫ p, (g p - pathShiftFwd2 E (revTripleObs g) p) ^ 2 ∂(threeSliceLaw E)) +
      (∫ p, (revTripleObs g p - pathShiftFwd2 E g p) ^ 2 ∂(threeSliceLaw E)) +
      (∫ Up, (pathShiftFwd2Slice E (revTripleObs g) Up -
        pathShiftFwd2Slice E g Up) ^ 2 ∂(groundStateMeasure E)) := by
  let π := groundStateMeasure E
  let mL : BoundedMeasurableObs Cfg3 := pathShiftFwd2 E (revTripleObs g)
  let mR : BoundedMeasurableObs Cfg3 := pathShiftFwd2 E g
  let φL : BoundedMeasurableObs Cfg := pathShiftFwd2Slice E (revTripleObs g)
  let φR : BoundedMeasurableObs Cfg := pathShiftFwd2Slice E g
  have hY1_marg : ∀ ψ : BoundedMeasurableObs Cfg,
      ∫ p, ψ (Y1 p) ∂(threeSliceLaw E) = ∫ Up, ψ Up ∂π := by
    intro ψ
    have h := integral_mul_Y1_eq_groundState E 1 ψ
    have h1 : revTripleObs (1 : BoundedMeasurableObs Cfg3) = 1 := by ext p; rfl
    have hs1 : ∀ Up, pathShiftFwd2Slice E (revTripleObs (1 : BoundedMeasurableObs Cfg3)) Up = 1 := by
      intro Up
      rw [h1]
      change pathShiftFwd2 E 1 ((Up, Up), Up) = 1
      rw [pathShiftFwd2_one]
      rfl
    simp_rw [hs1, one_mul] at h
    simpa [BoundedMeasurableObs.coe_one, one_mul] using h
  have hg_mR : ∫ p, g p * mR p ∂(threeSliceLaw E) = ∫ Up, φL Up * φR Up ∂π := by
    have hrew : (fun p : Cfg3 => g p * mR p) = fun p => g p * φR (Y1 p) := by
      funext p; exact congrArg (g p * ·) (pathShiftFwd2_eq_slice E g p)
    rw [hrew]
    exact integral_mul_Y1_eq_groundState E g φR
  have hg_mL : ∫ p, g p * mL p ∂(threeSliceLaw E) = ∫ Up, (φL Up) ^ 2 ∂π := by
    have hrew : (fun p : Cfg3 => g p * mL p) = fun p => g p * φL (Y1 p) := by
      funext p; exact congrArg (g p * ·) (pathShiftFwd2_eq_slice E (revTripleObs g) p)
    rw [hrew, integral_mul_Y1_eq_groundState E g φL]
    exact integral_congr_ae (Eventually.of_forall fun Up => by ring)
  have hrev_mR : ∫ p, revTripleObs g p * mR p ∂(threeSliceLaw E) = ∫ Up, (φR Up) ^ 2 ∂π := by
    have hrew : (fun p : Cfg3 => revTripleObs g p * mR p) =
        fun p => revTripleObs g p * φR (Y1 p) := by
      funext p; exact congrArg (revTripleObs g p * ·) (pathShiftFwd2_eq_slice E g p)
    rw [hrew, integral_mul_Y1_eq_groundState E (revTripleObs g) φR, revTripleObs_revTripleObs]
    exact integral_congr_ae (Eventually.of_forall fun Up => by ring)
  have hmL_sq : ∫ p, (mL p) ^ 2 ∂(threeSliceLaw E) = ∫ Up, (φL Up) ^ 2 ∂π := by
    have hrew : (fun p : Cfg3 => (mL p) ^ 2) = fun p => (φL * φL) (Y1 p) := by
      funext p
      have hs := pathShiftFwd2_eq_slice E (revTripleObs g) p
      change (pathShiftFwd2 E (revTripleObs g) p) ^ 2 = φL (Y1 p) * φL (Y1 p)
      rw [hs]; ring
    rw [hrew, hY1_marg (φL * φL)]
    exact integral_congr_ae (Eventually.of_forall fun Up => by change φL Up * φL Up = (φL Up) ^ 2; ring)
  have hmR_sq : ∫ p, (mR p) ^ 2 ∂(threeSliceLaw E) = ∫ Up, (φR Up) ^ 2 ∂π := by
    have hrew : (fun p : Cfg3 => (mR p) ^ 2) = fun p => (φR * φR) (Y1 p) := by
      funext p
      have hs := pathShiftFwd2_eq_slice E g p
      change (pathShiftFwd2 E g p) ^ 2 = φR (Y1 p) * φR (Y1 p)
      rw [hs]; ring
    rw [hrew, hY1_marg (φR * φR)]
    exact integral_congr_ae (Eventually.of_forall fun Up => by change φR Up * φR Up = (φR Up) ^ 2; ring)
  have hrev_sq : ∫ p, (revTripleObs g p) ^ 2 ∂(threeSliceLaw E) =
      ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) := by
    have h := integral_revTriple E (g * g)
    have hL : ∫ p, revTripleObs (g * g) p ∂(threeSliceLaw E) =
        ∫ p, (revTripleObs g p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by
        change g (revTriple p) * g (revTriple p) = (g (revTriple p)) ^ 2; ring)
    have hR : ∫ p, (g * g) p ∂(threeSliceLaw E) = ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
    linarith
  have hT1 : ∫ p, (g p - mL p) ^ 2 ∂(threeSliceLaw E) =
      ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - ∫ Up, (φL Up) ^ 2 ∂π := by
    have hrew : (fun p : Cfg3 => (g p - mL p) ^ 2) =
        fun p => ((g * g) p - 2 * (g * mL) p) + (mL * mL) p := by
      funext p; change (g p - mL p) ^ 2 = (g p * g p - 2 * (g p * mL p)) + mL p * mL p; ring
    have h12 : Integrable (fun p => (g * g) p - 2 * (g * mL) p) (threeSliceLaw E) :=
      ((g * g).integrable _).sub (((g * mL).integrable _).const_mul 2)
    rw [hrew, integral_add h12 ((mL * mL).integrable _),
      integral_sub ((g * g).integrable _) (((g * mL).integrable _).const_mul 2),
      integral_const_mul]
    have hsq1 : ∫ p, (g * g) p ∂(threeSliceLaw E) = ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change g p * g p = (g p) ^ 2; ring)
    have hsq2 : ∫ p, (mL * mL) p ∂(threeSliceLaw E) = ∫ p, (mL p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change mL p * mL p = (mL p) ^ 2; ring)
    rw [hsq1, hsq2, hmL_sq]
    change _ - 2 * (∫ p, g p * mL p ∂(threeSliceLaw E)) + _ = _
    rw [hg_mL]
    ring
  have hT2 : ∫ p, (revTripleObs g p - mR p) ^ 2 ∂(threeSliceLaw E) =
      ∫ p, (g p) ^ 2 ∂(threeSliceLaw E) - ∫ Up, (φR Up) ^ 2 ∂π := by
    let rg := revTripleObs g
    have hrew : (fun p : Cfg3 => (rg p - mR p) ^ 2) =
        fun p => ((rg * rg) p - 2 * (rg * mR) p) + (mR * mR) p := by
      funext p; change (rg p - mR p) ^ 2 = (rg p * rg p - 2 * (rg p * mR p)) + mR p * mR p; ring
    have h12 : Integrable (fun p => (rg * rg) p - 2 * (rg * mR) p) (threeSliceLaw E) :=
      ((rg * rg).integrable _).sub (((rg * mR).integrable _).const_mul 2)
    rw [hrew, integral_add h12 ((mR * mR).integrable _),
      integral_sub ((rg * rg).integrable _) (((rg * mR).integrable _).const_mul 2),
      integral_const_mul]
    have hsq1 : ∫ p, (rg * rg) p ∂(threeSliceLaw E) = ∫ p, (rg p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change rg p * rg p = (rg p) ^ 2; ring)
    have hsq2 : ∫ p, (mR * mR) p ∂(threeSliceLaw E) = ∫ p, (mR p) ^ 2 ∂(threeSliceLaw E) :=
      integral_congr_ae (Eventually.of_forall fun p => by change mR p * mR p = (mR p) ^ 2; ring)
    rw [hsq1, hsq2, hrev_sq, hmR_sq]
    change _ - 2 * (∫ p, revTripleObs g p * mR p ∂(threeSliceLaw E)) + _ = _
    rw [hrev_mR]
    ring
  have hT3 : ∫ Up, (φL Up - φR Up) ^ 2 ∂π =
      ∫ Up, (φL Up) ^ 2 ∂π - 2 * ∫ Up, φL Up * φR Up ∂π + ∫ Up, (φR Up) ^ 2 ∂π := by
    have hrew : (fun Up : Cfg => (φL Up - φR Up) ^ 2) =
        fun Up => ((φL * φL) Up - 2 * (φL * φR) Up) + (φR * φR) Up := by
      funext Up; change (φL Up - φR Up) ^ 2 = (φL Up * φL Up - 2 * (φL Up * φR Up)) + φR Up * φR Up; ring
    have h12 : Integrable (fun Up => (φL * φL) Up - 2 * (φL * φR) Up) π :=
      ((φL * φL).integrable _).sub (((φL * φR).integrable _).const_mul 2)
    rw [hrew, integral_add h12 ((φR * φR).integrable _),
      integral_sub ((φL * φL).integrable _) (((φL * φR).integrable _).const_mul 2),
      integral_const_mul]
    have hsq1 : ∫ Up, (φL * φL) Up ∂π = ∫ Up, (φL Up) ^ 2 ∂π :=
      integral_congr_ae (Eventually.of_forall fun Up => by change φL Up * φL Up = (φL Up) ^ 2; ring)
    have hsq2 : ∫ Up, (φR * φR) Up ∂π = ∫ Up, (φR Up) ^ 2 ∂π :=
      integral_congr_ae (Eventually.of_forall fun Up => by change φR Up * φR Up = (φR Up) ^ 2; ring)
    rw [hsq1, hsq2]
    rfl
  unfold twoShiftDiffSq
  rw [hT1, hT2, hT3, hg_mR]
  ring

/-- **General Two-Shift Exterior Conditional-Variance Bound (Factor 8, Sum Form):**
    For any `g : BoundedMeasurableObs Cfg3` and shift class `s`,
    `∫ Var[g | 𝒢_s] dμ₃ + ∫ Var[revTripleObs g | 𝒢_s] dμ₃ ≤ 8 * dirichletK E g`. -/
theorem exteriorCondVar_add_rev_le_eight_dirichletK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (g : BoundedMeasurableObs Cfg3) :
    (∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E)) +
      (∫ p, Var[(fun q => revTripleObs g q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E)) ≤
      8 * dirichletK E g := by
  have hle1 : ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      ∫ p, (g p - pathShiftFwd2 E (revTripleObs g) p) ^ 2 ∂(threeSliceLaw E) := by
    have hae := condVar_le_condExp_sub_sq_ae (exteriorSigma_le L B m s)
      (memLp_obs_threeSlice E g)
      (stronglyMeasurable_exteriorSigma_pathShiftFwd2 E s (revTripleObs g))
      (memLp_obs_threeSlice E (pathShiftFwd2 E (revTripleObs g)))
    have hmono : ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤
        ∫ p, (threeSliceLaw E)[fun q => (g q - pathShiftFwd2 E (revTripleObs g) q) ^ 2 |
          exteriorSigma L B m s] p ∂(threeSliceLaw E) :=
      integral_mono_ae integrable_condExp integrable_condExp hae
    exact hmono.trans_eq (integral_condExp (exteriorSigma_le L B m s))
  have hle2 : ∫ p, Var[(fun q => revTripleObs g q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      ∫ p, (revTripleObs g p - pathShiftFwd2 E g p) ^ 2 ∂(threeSliceLaw E) := by
    have hae := condVar_le_condExp_sub_sq_ae (exteriorSigma_le L B m s)
      (memLp_obs_threeSlice E (revTripleObs g))
      (stronglyMeasurable_exteriorSigma_pathShiftFwd2 E s g)
      (memLp_obs_threeSlice E (pathShiftFwd2 E g))
    have hmono : ∫ p, Var[(fun q => revTripleObs g q); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤
        ∫ p, (threeSliceLaw E)[fun q => (revTripleObs g q - pathShiftFwd2 E g q) ^ 2 |
          exteriorSigma L B m s] p ∂(threeSliceLaw E) :=
      integral_mono_ae integrable_condExp integrable_condExp hae
    exact hmono.trans_eq (integral_condExp (exteriorSigma_le L B m s))
  have hnn : 0 ≤ ∫ Up, (pathShiftFwd2Slice E (revTripleObs g) Up -
      pathShiftFwd2Slice E g Up) ^ 2 ∂(groundStateMeasure E) :=
    integral_nonneg fun _ => sq_nonneg _
  linarith [twoShiftDiffSq_eq_condIndep_sum E g, twoShiftDiffSq_le_eight_dirichletK E g]

/-- **General Two-Shift Exterior Conditional-Variance Bound (Factor 8):**
    For any `g : BoundedMeasurableObs Cfg3` (no time-reversal symmetry assumed),
    `∫ p, Var[g; threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤ 8 * dirichletK E g`. -/
theorem exteriorCondVar_le_eight_dirichletK (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (g : BoundedMeasurableObs Cfg3) :
    ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      8 * dirichletK E g := by
  have hrev_nn : 0 ≤ ∫ p, Var[(fun q => revTripleObs g q); threeSliceLaw E |
      exteriorSigma L B m s] p ∂(threeSliceLaw E) := by
    unfold condVar
    rw [integral_condExp (exteriorSigma_le L B m s)]
    exact integral_nonneg fun _ => sq_nonneg _
  linarith [exteriorCondVar_add_rev_le_eight_dirichletK (B := B) (m := m) E s g]

/-- **EXACT FACTOR-4 THEOREM (`exteriorCondVar_le_four_dirichletK_of_revSymm`):**
    For any time-reversal symmetric `g : BoundedMeasurableObs Cfg3` (`∀ p, g (revTriple p) = g p`),
    `∫ p, Var[g; threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤ 4 * dirichletK E g`. -/
theorem exteriorCondVar_le_four_dirichletK_of_revSymm (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : ShiftClass) (g : BoundedMeasurableObs Cfg3)
    (hrev : ∀ p, g (revTriple p) = g p) :
    ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      4 * dirichletK E g := by
  have hreq : revTripleObs g = g := by ext p; exact hrev p
  have h := exteriorCondVar_add_rev_le_eight_dirichletK (B := B) (m := m) E s g
  rw [hreq] at h
  linarith

/-- **8-Shift Average Corollary (Factor 4):**
    For any time-reversal symmetric `g : BoundedMeasurableObs Cfg3`,
    `(1 / 8) * ∑ s : ShiftClass, ∫ Var[g | 𝒢_s] dμ₃ ≤ 4 * dirichletK E g`. -/
theorem avgExteriorCondVar_triple_le_four_dirichletK_of_revSymm
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (g : BoundedMeasurableObs Cfg3)
    (hrev : ∀ p, g (revTriple p) = g p) :
    (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      4 * dirichletK E g := by
  have hsum : ∑ s : ShiftClass,
        ∫ p, Var[(fun q => g q); threeSliceLaw E | exteriorSigma L B m s] p ∂(threeSliceLaw E) ≤
      ∑ _s : ShiftClass, (4 * dirichletK E g) :=
    Finset.sum_le_sum fun s _ =>
      exteriorCondVar_le_four_dirichletK_of_revSymm (B := B) (m := m) E s g hrev
  have hcard : (Fintype.card ShiftClass : ℝ) = 8 := by norm_num [ShiftClass]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  linarith

end TwoShiftVariance

-- ============================================================================
-- Section 2: Application to g = 1_B · F & Exact Localization Substitution
-- ============================================================================

section LocalizationVariance

/-- The lifted eigenfunction `liftedEigenObs f r` is time-reversal symmetric. -/
lemma liftedEigenObs_revSymm (f : BoundedMeasurableObs Cfg) (r : ℝ) (p : Cfg3) :
    liftedEigenObs f r (revTriple p) = liftedEigenObs f r p := by
  rcases p with ⟨⟨Um, U0⟩, Up⟩
  simp only [revTriple, liftedEigenObs_apply, Y0, Ym, Y1]
  ring

/-- Restriction of a time-reversal symmetric observable to a time-reversal symmetric set is
    time-reversal symmetric. -/
lemma restrictObs_revSymm (S : Set Cfg3) (hS : MeasurableSet S)
    (G : BoundedMeasurableObs Cfg3)
    (hS_rev : ∀ p, p ∈ S ↔ revTriple p ∈ S)
    (hG_rev : ∀ p, G (revTriple p) = G p) (p : Cfg3) :
    restrictObs S hS G (revTriple p) = restrictObs S hS G p := by
  by_cases hp : p ∈ S
  · have hpr : revTriple p ∈ S := (hS_rev p).mp hp
    simp [restrictObs_apply, hp, hpr, hG_rev p]
  · have hpr : revTriple p ∉ S := fun h => hp ((hS_rev p).mpr h)
    simp [restrictObs_apply, hp, hpr]

/-- Every middle-slice pullback `Y0 ⁻¹' B_slice` is time-reversal symmetric. -/
lemma middleSlice_preimage_revSymm (B_slice : Set Cfg) (p : Cfg3) :
    p ∈ Y0 ⁻¹' B_slice ↔ revTriple p ∈ Y0 ⁻¹' B_slice :=
  Iff.rfl

/-- Every Wilson good-exterior event `wilsonGoodExterior L B m ε s` is time-reversal symmetric. -/
lemma wilsonGoodExterior_revSymm (ε : ℝ) (s : ShiftClass) (p : Cfg3) :
    p ∈ wilsonGoodExterior L B m ε s ↔ revTriple p ∈ wilsonGoodExterior L B m ε s :=
  Iff.rfl

/-- **Exact Set-Integral Conditional-Variance Restriction Identity:**
    For any sub-σ-algebra `m₁ ≤ m₀`, any `m₁`-measurable set `S`, and any `F : BoundedMeasurableObs Ω`,
    `∫ p in S, Var[F; μ | m₁] p ∂μ = ∫ p, Var[restrictObs S (hm S hS) F; μ | m₁] p ∂μ`. -/
theorem setIntegral_condVar_eq_integral_condVar_restrict
    {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (hm : m₁ ≤ m₀) {S : Set Ω} (hS : MeasurableSet[m₁] S)
    (F : BoundedMeasurableObs Ω) :
    ∫ p in S, Var[(fun q => F q); μ | m₁] p ∂μ =
      ∫ p, Var[(fun q => restrictObs S (hm S hS) F q); μ | m₁] p ∂μ := by
  have hS0 : MeasurableSet S := hm S hS
  let indS : Ω → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hindS_sm : StronglyMeasurable[m₁] indS :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hS
  have hF_lp : MemLp (fun q => F q) 2 μ := by
    rcases F.bounded' with ⟨M, hM⟩
    exact MemLp.of_bound F.measurable'.aestronglyMeasurable M
      (Eventually.of_forall fun q => by
        change ‖F q‖ ≤ M
        rw [Real.norm_eq_abs]
        exact hM q)
  have hF_int : Integrable (fun q => F q) μ := hF_lp.integrable one_le_two
  have hres_eq : (fun q => restrictObs S hS0 F q) = indS * (fun q => F q) := by
    funext q
    by_cases hq : q ∈ S <;> simp [restrictObs_apply, indS, hq]
  have hres_int : Integrable (indS * fun q => F q) μ := by
    rw [← hres_eq]
    exact (restrictObs S hS0 F).integrable μ
  have hce_res : μ[fun q => restrictObs S hS0 F q | m₁] =ᵐ[μ]
      fun q => indS q * μ[fun x => F x | m₁] q := by
    rw [hres_eq]
    exact condExp_mul_of_stronglyMeasurable_left hindS_sm hres_int hF_int
  have hsq_ae : (fun q => (restrictObs S hS0 F q - μ[fun x => restrictObs S hS0 F x | m₁] q) ^ 2) =ᵐ[μ]
      S.indicator (fun q => (F q - μ[fun x => F x | m₁] q) ^ 2) := by
    filter_upwards [hce_res] with q hq
    rw [hq]
    by_cases hmem : q ∈ S
    · simp [restrictObs_apply, indS, hmem]
    · simp [restrictObs_apply, indS, hmem]
  have hvar_ae : Var[(fun q => restrictObs S hS0 F q); μ | m₁] =ᵐ[μ]
      μ[S.indicator (fun q => (F q - μ[fun x => F x | m₁] q) ^ 2) | m₁] :=
    condExp_congr_ae hsq_ae
  have hR : ∫ p, Var[(fun q => restrictObs S hS0 F q); μ | m₁] p ∂μ =
      ∫ p in S, (F p - μ[fun x => F x | m₁] p) ^ 2 ∂μ := by
    rw [integral_congr_ae hvar_ae, integral_condExp hm, integral_indicator hS0]
  have hdiff_lp : MemLp (fun q => F q - μ[fun x => F x | m₁] q) 2 μ :=
    hF_lp.sub (hF_lp.condExp one_le_two)
  have hL : ∫ p in S, Var[(fun q => F q); μ | m₁] p ∂μ =
      ∫ p in S, (F p - μ[fun x => F x | m₁] p) ^ 2 ∂μ :=
    setIntegral_condExp hm hdiff_lp.integrable_sq hS
  rw [hL, hR]

/-- **HEADLINE LOCALIZATION VARIANCE BOUND (Factor 4, Time-Reversal Symmetric `S`):**
    For `P f = r • f`, `F = liftedEigenObs f r`, `ℓ = liftedEigenval r`, and any
    `exteriorSigma L B m s`-measurable, time-reversal symmetric set `S : Set Cfg3`:
    `∫ p in S, Var[F; μ₃ | 𝒢_s] p ∂μ₃ ≤
      4 * ((1 - ℓ) * ∫_S F² dμ₃ + ∫_S F * K(1_{Sᶜ} F) dμ₃)`. -/
theorem badCondVar_liftedEigenObs_le_four_localization
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (S : Set Cfg3) (hS : MeasurableSet[exteriorSigma L B m s] S)
    (hS_rev : ∀ p, p ∈ S ↔ revTriple p ∈ S)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    let hS0 : MeasurableSet S := exteriorSigma_le L B m s S hS
    ∫ p in S, Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      4 * ((1 - liftedEigenval r) *
          (∫ p in S, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p in S, liftedEigenObs f r p *
          pathShiftSym E (restrictObs Sᶜ hS0.compl (liftedEigenObs f r)) p ∂(threeSliceLaw E)) := by
  intro hS0
  rw [setIntegral_condVar_eq_integral_condVar_restrict (exteriorSigma_le L B m s) hS]
  have hrev := restrictObs_revSymm S hS0 (liftedEigenObs f r) hS_rev (liftedEigenObs_revSymm f r)
  have h4 := exteriorCondVar_le_four_dirichletK_of_revSymm (B := B) (m := m) E s
    (restrictObs S hS0 (liftedEigenObs f r)) hrev
  rwa [dirichletK_restrict_liftedEigenObs E S hS0 f r hf] at h4

/-- **General Localization Variance Bound (Factor 8, Arbitrary `𝒢_s`-Measurable `S`):**
    Same as `badCondVar_liftedEigenObs_le_four_localization` without assuming `S` is
    time-reversal symmetric, with factor `8` in place of `4`. -/
theorem badCondVar_liftedEigenObs_le_eight_localization
    (E : PrincipalEigenpair (spatialTorus3D L) β) (s : ShiftClass)
    (S : Set Cfg3) (hS : MeasurableSet[exteriorSigma L B m s] S)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    let hS0 : MeasurableSet S := exteriorSigma_le L B m s S hS
    ∫ p in S, Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
        ∂(threeSliceLaw E) ≤
      8 * ((1 - liftedEigenval r) *
          (∫ p in S, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
        ∫ p in S, liftedEigenObs f r p *
          pathShiftSym E (restrictObs Sᶜ hS0.compl (liftedEigenObs f r)) p ∂(threeSliceLaw E)) := by
  intro hS0
  rw [setIntegral_condVar_eq_integral_condVar_restrict (exteriorSigma_le L B m s) hS]
  have h8 := exteriorCondVar_le_eight_dirichletK (B := B) (m := m) E s
    (restrictObs S hS0 (liftedEigenObs f r))
  rwa [dirichletK_restrict_liftedEigenObs E S hS0 f r hf] at h8

end LocalizationVariance

-- ============================================================================
-- Section 3: Relative Endpoint Tracking c_cmp Explicitly (BadVar / TotalExteriorVar)
-- ============================================================================

section RelativeEndpoint

/-- **Exact Algebraic Cancellation Lemma:**
    For `r ≠ 1` and `r ≠ -1`:
    `(1 - liftedEigenval r) / (1 - r ^ 2) = 1 / ((1 + r) * (2 + 1 / liftedEigenval r))`. -/
theorem one_sub_liftedEigenval_div_one_sub_sq {r : ℝ} (hr1 : r ≠ 1) (hrm1 : r ≠ -1) :
    (1 - liftedEigenval r) / (1 - r ^ 2) =
      1 / ((1 + r) * (2 + 1 / liftedEigenval r)) := by
  have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have h1pr : 1 + r ≠ 0 := by intro h; exact hrm1 (by linarith)
  have hℓpos : 0 < liftedEigenval r := liftedEigenval_pos r
  have hden : 2 + 1 / liftedEigenval r ≠ 0 := by positivity
  rw [one_sub_liftedEigenval_eq r]
  have hsq : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [hsq]
  field_simp [h1mr, h1pr, hden]

/-- For `0 ≤ r < 1`, `(1 - liftedEigenval r) / (1 - r ^ 2) ≤ 1 / 2`. -/
theorem one_sub_liftedEigenval_div_one_sub_sq_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - liftedEigenval r) / (1 - r ^ 2) ≤ 1 / 2 := by
  rw [one_sub_liftedEigenval_div_one_sub_sq hr1.ne (by linarith)]
  have hℓpos : 0 < liftedEigenval r := liftedEigenval_pos r
  have h1 : 1 ≤ 1 + r := by linarith
  have h2 : 2 ≤ 2 + 1 / liftedEigenval r := by
    have : 0 < 1 / liftedEigenval r := by positivity
    linarith
  have hprod : 2 ≤ (1 + r) * (2 + 1 / liftedEigenval r) := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hprod

/-- Exact eigenfunction one-step Dirichlet identity:
    if `doobMarkovOp E f = r • f`, then `‖f‖₂² - ‖P f‖₂² = (1 - r²) * ‖f‖₂²`. -/
lemma eigen_dirichlet_eq_one_sub_sq_mul_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    l2NormSq (groundStateMeasure E) f - l2NormSq (groundStateMeasure E) (doobMarkovOp E f) =
      (1 - r ^ 2) * l2NormSq (groundStateMeasure E) f := by
  unfold l2NormSq
  have hPf : ∫ U, (doobMarkovOp E f U) ^ 2 ∂(groundStateMeasure E) =
      r ^ 2 * ∫ U, (f U) ^ 2 ∂(groundStateMeasure E) := by
    have hrew : (fun U => (doobMarkovOp E f U) ^ 2) = fun U => r ^ 2 * (f U) ^ 2 := by
      funext U; rw [hf U]; ring
    rw [hrew, integral_const_mul]
  rw [hPf]
  ring

/-- Shift-averaged bad-set mass ratio `((1/8) ∑_s ∫_{(Good s)ᶜ} F² dμ₃) / ‖f‖₂²`. -/
def avgBadMassRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set Cfg3)
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in (Good s)ᶜ, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) /
    l2NormSq (groundStateMeasure E) f

/-- Shift-averaged killed-chain boundary ratio
    `((1/8) ∑_s ∫_{(Good s)ᶜ} F * K(1_{Good s} F) dμ₃) / ‖f‖₂²`. -/
def avgBoundaryRatio (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set Cfg3) (hGood : ∀ s, MeasurableSet (Good s))
    (f : BoundedMeasurableObs Cfg) (r : ℝ) : ℝ :=
  ((1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in (Good s)ᶜ, liftedEigenObs f r p *
        pathShiftSym E (restrictObs (Good s) (hGood s) (liftedEigenObs f r)) p
        ∂(threeSliceLaw E)) /
    l2NormSq (groundStateMeasure E) f

/-- **HEADLINE RELATIVE ENDPOINT TRACKING `c_cmp` EXPLICITLY (`BadVar / TotalExteriorVar`):**
    For `P f = r • f` (`0 ≤ r < 1`, `0 < ‖f‖₂²`), an 8-shift family `Good s` of
    `exteriorSigma L B m s`-measurable, time-reversal symmetric events, and any lower comparator
    `c_cmp * (‖f‖₂² - ‖P f‖₂²) ≤ avgExteriorCondVar E B m f` (`0 < c_cmp`):
    ```
    avgBadExteriorCondVar E B m Good f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ)² / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgBadMassRatio E Good f r +
          (1 / (1 - r²)) * avgBoundaryRatio E Good (fun s => exteriorSigma_le L B m s _ (hGood s)) f r)
    ```
    Notice `c_cmp` is tracked explicitly without assuming any cutoff-uniform lower comparator or
    cutoff-uniform local boundary estimate. -/
theorem rel_badExteriorCondVar_le_of_killed_localization_and_comparator
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set Cfg3)
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    (hGood_rev : ∀ s p, p ∈ Good s ↔ revTriple p ∈ Good s)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f)
    {c_cmp : ℝ} (hc_pos : 0 < c_cmp)
    (hCmp : c_cmp * (l2NormSq (groundStateMeasure E) f -
        l2NormSq (groundStateMeasure E) (doobMarkovOp E f)) ≤
      avgExteriorCondVar E B m f) :
    let ℓ := liftedEigenval r
    avgBadExteriorCondVar E B m Good f / avgExteriorCondVar E B m f ≤
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgBadMassRatio E Good f r +
          (1 / (1 - r ^ 2)) *
            avgBoundaryRatio E Good (fun s => exteriorSigma_le L B m s _ (hGood s)) f r) := by
  intro ℓ
  have hden_pos : 0 < 1 + 2 * ℓ := one_add_two_liftedEigenval_pos r
  have hden_sq_pos : 0 < (1 + 2 * ℓ) ^ 2 := sq_pos_of_pos hden_pos
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hdir_eq := eigen_dirichlet_eq_one_sub_sq_mul_l2NormSq E f r hf
  rw [hdir_eq] at hCmp
  have hdenom_lb_pos : 0 < c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f) :=
    mul_pos hc_pos (mul_pos h1mr2_pos hf_pos)
  -- Per-shift upper bound on ∫_{(Good s)ᶜ} Var[f ∘ Y0 | 𝒢_s]
  have hshift : ∀ s : ShiftClass,
      ∫ p in (Good s)ᶜ, Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) ≤
        4 * (1 + 2 * ℓ) ^ 2 *
          ((1 - ℓ) * (∫ p in (Good s)ᶜ, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
            ∫ p in (Good s)ᶜ, liftedEigenObs f r p *
              pathShiftSym E
                (restrictObs (Good s) (exteriorSigma_le L B m s _ (hGood s)) (liftedEigenObs f r)) p
              ∂(threeSliceLaw E)) := by
    intro s
    have hscale := (badAndTotalCondVar_liftedEigenObs_ratio_eq (B := B) (m := m) E s Good f r).1
    have hinv : ∫ p in (Good s)ᶜ,
          Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
          ∂(threeSliceLaw E) =
        (1 + 2 * ℓ) ^ 2 *
          ∫ p in (Good s)ᶜ,
            Var[(fun q => liftedEigenObs f r q); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) := by
      rw [hscale]
      change _ = (1 + 2 * ℓ) ^ 2 * ((1 / (1 + 2 * ℓ) ^ 2) * _)
      field_simp [hden_sq_pos.ne']
    have hSc_rev : ∀ p, p ∈ (Good s)ᶜ ↔ revTriple p ∈ (Good s)ᶜ := by
      intro p
      simp [hGood_rev s p]
    have hloc := badCondVar_liftedEigenObs_le_four_localization (B := B) (m := m) E s
      (Good s)ᶜ (hGood s).compl hSc_rev f r hf
    dsimp only at hloc
    have hcompl_eq :
        restrictObs ((Good s)ᶜ)ᶜ (exteriorSigma_le L B m s (Good s)ᶜ (hGood s).compl).compl
          (liftedEigenObs f r) =
        restrictObs (Good s) (exteriorSigma_le L B m s _ (hGood s)) (liftedEigenObs f r) := by
      ext p
      simp [restrictObs_apply]
    rw [hcompl_eq] at hloc
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left hloc hden_sq_pos.le
    linarith
  -- Average over the 8 shift classes
  set M_bad : ℝ := (1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in (Good s)ᶜ, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)
  set B_bdy : ℝ := (1 / 8 : ℝ) * ∑ s : ShiftClass,
      ∫ p in (Good s)ᶜ, liftedEigenObs f r p *
        pathShiftSym E
          (restrictObs (Good s) (exteriorSigma_le L B m s _ (hGood s)) (liftedEigenObs f r)) p
        ∂(threeSliceLaw E)
  have hnum_le : avgBadExteriorCondVar E B m Good f ≤
      4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_bad + B_bdy) := by
    unfold avgBadExteriorCondVar
    have hsum : ∑ s : ShiftClass,
          ∫ p in (Good s)ᶜ, Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
            ∂(threeSliceLaw E) ≤
        ∑ s : ShiftClass,
          4 * (1 + 2 * ℓ) ^ 2 *
            ((1 - ℓ) * (∫ p in (Good s)ᶜ, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
              ∫ p in (Good s)ᶜ, liftedEigenObs f r p *
                pathShiftSym E
                  (restrictObs (Good s) (exteriorSigma_le L B m s _ (hGood s)) (liftedEigenObs f r)) p
                ∂(threeSliceLaw E)) :=
      Finset.sum_le_sum fun s _ => hshift s
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have h8 : (0 : ℝ) ≤ 1 / 8 := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hsum h8
    calc (1 / 8 : ℝ) * ∑ s : ShiftClass,
            ∫ p in (Good s)ᶜ, Var[(fun q => f (Y0 q)); threeSliceLaw E | exteriorSigma L B m s] p
              ∂(threeSliceLaw E)
        ≤ (1 / 8 : ℝ) * (4 * (1 + 2 * ℓ) ^ 2 *
            ((1 - ℓ) * (∑ s : ShiftClass,
                ∫ p in (Good s)ᶜ, (liftedEigenObs f r p) ^ 2 ∂(threeSliceLaw E)) +
              ∑ s : ShiftClass,
                ∫ p in (Good s)ᶜ, liftedEigenObs f r p *
                  pathShiftSym E
                    (restrictObs (Good s) (exteriorSigma_le L B m s _ (hGood s)) (liftedEigenObs f r)) p
                  ∂(threeSliceLaw E))) := hmul
      _ = 4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_bad + B_bdy) := by
            simp only [M_bad, B_bdy]
            ring
  have hbad_nn : 0 ≤ avgBadExteriorCondVar E B m Good f := by
    unfold avgBadExteriorCondVar
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => ?_)
    have hdiff_lp : MemLp ((fun p => f (Y0 p)) -
        (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) 2 (threeSliceLaw E) :=
      (memLp_obs_Y0 E f).sub ((memLp_obs_Y0 E f).condExp one_le_two)
    unfold condVar
    have hce : ∫ p in (Good s)ᶜ,
          (threeSliceLaw E)[((fun p => f (Y0 p)) -
            (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) ^ 2 |
            exteriorSigma L B m s] p ∂(threeSliceLaw E) =
        ∫ p in (Good s)ᶜ,
          (((fun p => f (Y0 p)) -
            (threeSliceLaw E)[fun p => f (Y0 p) | exteriorSigma L B m s]) ^ 2) p
          ∂(threeSliceLaw E) :=
      setIntegral_condExp (exteriorSigma_le L B m s) hdiff_lp.integrable_sq (hGood s).compl
    rw [hce]
    exact setIntegral_nonneg (exteriorSigma_le L B m s _ (hGood s).compl) fun _ _ => sq_nonneg _
  have hdiv1 : avgBadExteriorCondVar E B m Good f / avgExteriorCondVar E B m f ≤
      avgBadExteriorCondVar E B m Good f /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) :=
    div_le_div_of_nonneg_left hbad_nn hdenom_lb_pos hCmp
  have hdiv2 : avgBadExteriorCondVar E B m Good f /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) ≤
      (4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_bad + B_bdy)) /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) :=
    div_le_div_of_nonneg_right hnum_le hdenom_lb_pos.le
  have hcancel := one_sub_liftedEigenval_div_one_sub_sq hr1.ne (by linarith)
  have halg : (4 * (1 + 2 * ℓ) ^ 2 * ((1 - ℓ) * M_bad + B_bdy)) /
        (c_cmp * ((1 - r ^ 2) * l2NormSq (groundStateMeasure E) f)) =
      (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgBadMassRatio E Good f r +
          (1 / (1 - r ^ 2)) *
            avgBoundaryRatio E Good (fun s => exteriorSigma_le L B m s _ (hGood s)) f r) := by
    change _ = (4 * (1 + 2 * ℓ) ^ 2 / c_cmp) *
      ((1 / ((1 + r) * (2 + 1 / ℓ))) * (M_bad / l2NormSq (groundStateMeasure E) f) +
        (1 / (1 - r ^ 2)) * (B_bdy / l2NormSq (groundStateMeasure E) f))
    rw [← hcancel]
    have hnorm_ne : l2NormSq (groundStateMeasure E) f ≠ 0 := hf_pos.ne'
    field_simp [hc_pos.ne', h1mr2_pos.ne', hnorm_ne]
    ring
  exact (hdiv1.trans hdiv2).trans_eq halg

/-- **Finite-Scale Instantiation (`c_cmp = exp(-48 |β| L³) / 8`):**
    Plugging `avgExteriorCondVar_ge_finiteScale_dirichlet` (`SU2WilsonExteriorLowerComparatorBridge`)
    into `rel_badExteriorCondVar_le_of_killed_localization_and_comparator`.
    Explicitly carries the finite-scale prefactor `32 * exp(48 |β| L³) * (1 + 2 ℓ)²`;
    no uniform local boundary estimate or uniform `c_cmp(a)` is claimed. -/
theorem rel_badExteriorCondVar_le_finiteScale_of_killed_localization
    (hB : 4 ≤ B) (hm : 1 ≤ m) (hL : L = 2 * m * B)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (Good : ShiftClass → Set Cfg3)
    (hGood : ∀ s, MeasurableSet[exteriorSigma L B m s] (Good s))
    (hGood_rev : ∀ s p, p ∈ Good s ↔ revTriple p ∈ Good s)
    (f : BoundedMeasurableObs Cfg) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hf_pos : 0 < l2NormSq (groundStateMeasure E) f) :
    let ℓ := liftedEigenval r
    avgBadExteriorCondVar E B m Good f / avgExteriorCondVar E B m f ≤
      (32 * Real.exp (48 * |β| * (L : ℝ) ^ 3) * (1 + 2 * ℓ) ^ 2) *
        ((1 / ((1 + r) * (2 + 1 / ℓ))) * avgBadMassRatio E Good f r +
          (1 / (1 - r ^ 2)) *
            avgBoundaryRatio E Good (fun s => exteriorSigma_le L B m s _ (hGood s)) f r) := by
  intro ℓ
  have hc_pos : 0 < Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8 :=
    div_pos (Real.exp_pos _) (by norm_num)
  have hrel := rel_badExteriorCondVar_le_of_killed_localization_and_comparator
    (B := B) (m := m) E Good hGood hGood_rev f r hr0 hr1 hf hf_pos hc_pos
    (avgExteriorCondVar_ge_finiteScale_dirichlet hB hm hL E f)
  dsimp only at hrel
  have hcoef : 4 * (1 + 2 * ℓ) ^ 2 / (Real.exp (-48 * |β| * (L : ℝ) ^ 3) / 8) =
      32 * Real.exp (48 * |β| * (L : ℝ) ^ 3) * (1 + 2 * ℓ) ^ 2 := by
    have hexp : Real.exp (-48 * |β| * (L : ℝ) ^ 3) = (Real.exp (48 * |β| * (L : ℝ) ^ 3))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp]
    have hne : Real.exp (48 * |β| * (L : ℝ) ^ 3) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
    ring
  rwa [hcoef] at hrel

end RelativeEndpoint

end

end MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge

#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.integral_revTriple
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.twoShiftDiffSq_le_eight_dirichletK
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.twoShiftDiffSq_eq_condIndep_sum
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.exteriorCondVar_add_rev_le_eight_dirichletK
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.exteriorCondVar_le_eight_dirichletK
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.exteriorCondVar_le_four_dirichletK_of_revSymm
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.avgExteriorCondVar_triple_le_four_dirichletK_of_revSymm
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.setIntegral_condVar_eq_integral_condVar_restrict
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.badCondVar_liftedEigenObs_le_four_localization
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.badCondVar_liftedEigenObs_le_eight_localization
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.one_sub_liftedEigenval_div_one_sub_sq
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.one_sub_liftedEigenval_div_one_sub_sq_le_half
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.rel_badExteriorCondVar_le_of_killed_localization_and_comparator
#print axioms MathIR.YM.SU2ThreeSliceTwoShiftVarianceBridge.rel_badExteriorCondVar_le_finiteScale_of_killed_localization
