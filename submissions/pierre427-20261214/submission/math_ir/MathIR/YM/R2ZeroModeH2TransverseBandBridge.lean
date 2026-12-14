/-
  MathIR/YM/R2ZeroModeH2TransverseBandBridge.lean
  -----------------------------------------------
  Bridge round 2, P1 H2 transverse-band variance, exact two-time exit-probability identity,
  compact-tube non-domination, and discarded orientation-mode tracking, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Continues `R2ZeroModeH2ToronNonDominationBridge` on the actual canonical `SU(2)` Wilson
  ground-state pushforward `ν_W = Measure.map (zeroModeFull n α) (groundStateMeasure E)` and
  its Doob `h`-transformed Markov operator `doobMarkovOp E`:

  1. **Exact Transverse-Band Indicator, Non-Vanishing Actual-Wilson Variance, Exact Two-Time
     Exit-Probability Identity, and Constructive Necessary Ratios (`E_Wilson / Var_Wilson`):**
     * `indicatorObs B hB`: bounded measurable indicator `1_B` of any measurable set `B`.
     * `probVar_indicator_eq` & `pushforwardVar_indicator_eq`: exact indicator variance formula
       `pushforwardVar E Z (indicatorObs B hB) = p_B * (1 - p_B)` where `p_B = (ν B).toReal`.
     * `transverseBandSet δ := {p | δ ≤ |toronDefect 0 p|}` (closed and measurable) and its
       indicator `transverseBandInd δ`.
     * `pushforwardVar_transverseBandInd_pos` (and `pushforwardVar_transverseBandInd_pos_n0`
       for `0 < δ < 1 / 16` at `n = 0`): for every `L ≥ 1`, `β : ℝ`, `E`, `n : ℕ`, `α : ℝ`, and
       every `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|` (which is always
       nonempty for `α ∈ [0, 1]` by `toronDefect_nonAbelianSlice_neg`), proves
       `0 < p_W < 1` and hence `0 < pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ)`.
     * `coarseDirichlet2M_indicator_eq_exit_prob`: for ANY `Z : ZeroModeCoord L Ω`, any measurable
       `B : Set Ω`, and any `M : ℕ`:
       `coarseDirichlet2M E Z M (indicatorObs B hB) =
          ∫ U, indicatorObs B hB (Z.toFun U) *
            (doobMarkovOp E)^[2 * M] (compObs Z (1 - indicatorObs B hB)) U ∂(groundStateMeasure E)`.
     * Constructive actual-Wilson lower bounds on the necessary ratio
       `coarseDirichlet2M / pushforwardVar` evaluated on `transverseBandInd δ`:
       - `transverseBand_ratio_oneBox_lb`: for every `L ≥ 1`, `β : ℝ`, `M ≥ 1`,
         `ε_D * (2 - ε_D) ≤ E_Wilson(1_B) / Var_Wilson(1_B)` with
         `ε_D = (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|)^2`
         (exact at fixed `(L, β)`, collapses exponentially in `|β| * L^3` as `β(a) → ∞` or `L/a → ∞`).
       - `transverseBand_ratio_strongCoupling_lb`: for every `L ≥ 3`, `0 < β < √3 / 7`, `τ > 0`,
         `a > 0`:
         `1 - ((7 / √3) * β)^(2 * ⌈τ / a⌉₊) ≤ E_Wilson(1_B) / Var_Wilson(1_B)`
         (survives `L → ∞` at fixed strong coupling `β < √3 / 7`, fails weak coupling `β(a) → ∞`).

  2. **Support / Normalization Obstruction for Compact-Tube Thickened References & Physical-Time
     Exit Necessity:**
     * `thickened_c_hi1_lower_bound`: if `ν_W ≤ ENNReal.ofReal c_hi1 • ν_thick` (`c_hi1 ≥ 0`),
       then `(ν_W (transverseBandSet δ)).toReal ≤ c_hi1 * (ν_thick (transverseBandSet δ)).toReal`
       (and `p_W(B) / p_thick(B) ≤ c_hi1` whenever `0 < p_thick(B)`).
     * `compact_tube_thickening_fails_domination` (and `_n0` for `δ < 1 / 16`): for every `L ≥ 1`,
       `β : ℝ`, `E`, `n : ℕ`, `α : ℝ`, `δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`,
       every reference measure `ν_thick` supported inside `{p | |toronDefect 0 p| < δ}`
       (`ν_thick (transverseBandSet δ) = 0`), and every `c_hi1 : ℝ`:
       `¬ (Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤ ENNReal.ofReal c_hi1 • ν_thick)`.
     * `exit_prob_necessary_for_zeroModeH2`: if `ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀`
       holds, then for every `δ : ℝ` (with strictly positive LHS when `θ₀ < 1` and
       `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`),
       `(1 - θ₀) * p_W * (1 - p_W) ≤
          ∫ U, transverseBandInd δ (zeroModeFull n α U) *
            (doobMarkovOp E)^[2 * ⌈τ / a⌉₊] (compObs (zeroModeCoordFull L n α)
              (1 - transverseBandInd δ)) U ∂(groundStateMeasure E)`.

  3. **Explicit Tracking of Discarded `Y` Modes Under `Z`-Only Projection (`zeroModeCoordZ`):**
     * `softSpaceZ E n α` and `hardSpaceZ E n α`: soft and hard subspaces for `zeroModeCoordZ`.
     * `softSpaceZ_subset_softSpace_full` and `hardSpace_full_subset_hardSpaceZ`.
     * `refl1Cfg` / `refl1Field`: spatial axis-1 reflection involution on `spatialTorus3D L`,
       proved to preserve `sliceHaar`, commute with `smearN n α` for ALL `n : ℕ` and `α : ℝ`,
       preserve `zeroModeZ n α` pointwise, and map `flatConst (abelianToron L orientPlus)` to
       `flatConst (abelianToron L orientMinus)` (changing `zeroModeY n α _ 2` from `0` to `1/2`).
     * `discarded_Y_mode_nontrivial_in_hardSpaceZ`: for EVERY `L ≥ 1`, EVERY `β : ℝ`, EVERY `E`,
       EVERY `n : ℕ`, and EVERY `α : ℝ`, constructs an explicit nontrivial orientation mode
       `h_Y ∈ hardSpaceZ E n α ∩ softSpace E n α` with `0 < l2NormSq (sliceHaar (spatialTorus3D L)) h_Y`,
       proving that projecting `(Z, Y) ↦ Z` moves genuine nonzero soft modes into `hardSpaceZ`
       where they must be contracted by `hH1` on `hardSpaceZ`.

  classification: derived_lemma; Category C/D quantitative necessary conditions, compact-tube
  support obstruction, and discarded-mode tracking on the actual 4D `SU(2)` Wilson ground-state
  pushforward.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Scaling / limit survival accounting (`L/a`, `β(a)`, `n(a)`):**
    * `pushforwardVar_transverseBandInd_pos`, `compact_tube_thickening_fails_domination`, and
      `discarded_Y_mode_nontrivial_in_hardSpaceZ` hold at every fixed `(L, β, n, α)` (with
      `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|` for the first two),
      showing qualitative non-degeneracy and support failure at every finite lattice cutoff;
      however, their quantitative lower bounds depend on `E.m_ψ(L, β)²` and `sliceHaar` volumes
      and are NOT uniform in `L/a`, `β(a) → ∞`, or `n(a) → ∞`.
    * `transverseBand_ratio_oneBox_lb` gives `ε_D * (2 - ε_D)` with
      `ε_D = exp(-4 |β| (|P| + |E|))`: it does NOT survive `L/a → ∞` or `β(a) → ∞`.
    * `transverseBand_ratio_strongCoupling_lb` gives `1 - ((7 / √3) * β)^(2 ⌈τ/a⌉₊)`: it
      SURVIVES the thermodynamic limit `L → ∞` (at fixed strong coupling `0 < β < √3 / 7` and
      fixed `τ / a`), and holds for arbitrary `n : ℕ` and `α`, but FAILS the weak-coupling /
      continuum limit `β(a) → ∞`.
    * `pushforwardVar_indicator_eq`, `coarseDirichlet2M_indicator_eq_exit_prob`,
      `thickened_c_hi1_lower_bound`, and `exit_prob_necessary_for_zeroModeH2` are exact
      identities/implications valid at every `(L, β, n, α, τ, a)`.
  - **Exact next needed inequality on the actual Wilson law:**
    * For the 6D coordinate `zeroModeCoordFull` (Repair A): a cutoff-uniform (`L/a`, `β(a) → ∞`,
      `n(a)`) physical-time (`M = ⌈τ / a⌉₊`) lower bound on the two-time exit probability
      `∫ 1_B(Z_full U) * P^[2M](1 - 1_B ∘ Z_full)(U) dπ ≥ c₀ * p_W(B) * (1 - p_W(B))`
      (and more generally `coarseDirichlet2M E Z M g ≥ (1 - θ₀) * pushforwardVar E Z g` for all
      bounded measurable `g`), together with a non-compact-tube thickened reference `ν_thick`
      supporting all of `(Fin 3 → ℝ) × (Fin 3 → ℝ)` (or at least the full image of `zeroModeFull`)
      with uniform one-time bound `ν_W ≤ c_hi1 • ν_thick` and uniform two-time Dirichlet lower
      comparison `c_lo2 * E_thick g ≤ coarseDirichlet2M E Z M g`.
    * For the 3D projected coordinate `zeroModeCoordZ` (Repair B): in addition to cutoff-uniform
      `ZeroModeH2` on `zeroModeCoordZ`, a cutoff-uniform `hH1` contraction on the strictly larger
      `hardSpaceZ E n α`, which Section 3 proves contains nontrivial orientation modes `h_Y`
      discarded from `softSpace E n α`.
  - Does NOT prove cutoff-uniform `ZeroModeH2` or `hH1` at weak coupling, does NOT construct a
    continuum limit, and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2ToronNonDominationBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2TransverseBandBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeSplitDischarge
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Transverse-Band Indicator, Non-Vanishing Variance, Exit Identity
--            & Constructive Actual-Wilson Ratio Lower Bounds
-- ============================================================================

section TransverseBandAndExitProb

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Bounded measurable indicator observable `1_B` of a measurable set `B : Set Ω`. -/
def indicatorObs {Ω : Type} [MeasurableSpace Ω] (B : Set Ω) (hB : MeasurableSet B) :
    BoundedMeasurableObs Ω where
  toFun := B.indicator (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator hB
  bounded' := ⟨1, fun y => by
    by_cases hy : y ∈ B
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]⟩

/-- **Exact Indicator Variance Formula under any Probability Measure:**
    `probVar μ (indicatorObs B hB) = (μ B).toReal * (1 - (μ B).toReal)`. -/
theorem probVar_indicator_eq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Set Ω) (hB : MeasurableSet B) :
    probVar μ (indicatorObs B hB) = (μ B).toReal * (1 - (μ B).toReal) := by
  set p : ℝ := (μ B).toReal
  have hp_real : μ.real B = p := rfl
  have hcompl_real : μ.real Bᶜ = 1 - p := by
    rw [Measure.real_def, measure_compl hB (measure_ne_top μ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  have hInt : ∫ y, indicatorObs B hB y ∂μ = p := by
    change ∫ y, B.indicator (fun _ => (1 : ℝ)) y ∂μ = p
    rw [integral_indicator_const _ hB, smul_eq_mul, mul_one, hp_real]
  unfold probVar
  rw [hInt]
  have hsplit : (fun y => (indicatorObs B hB y - p) ^ 2) =
      fun y => B.indicator (fun _ => (1 - p) ^ 2) y + Bᶜ.indicator (fun _ => p ^ 2) y := by
    funext y
    by_cases hy : y ∈ B
    · have hnc : y ∉ Bᶜ := by simp [hy]
      change (B.indicator (fun _ => (1 : ℝ)) y - p) ^ 2 = _
      simp [Set.indicator_of_mem hy, Set.indicator_of_notMem hnc]
    · have hc : y ∈ Bᶜ := hy
      change (B.indicator (fun _ => (1 : ℝ)) y - p) ^ 2 = _
      simp [Set.indicator_of_notMem hy, Set.indicator_of_mem hc]
  rw [hsplit,
    integral_add ((integrable_const ((1 - p) ^ 2)).indicator hB)
      ((integrable_const (p ^ 2)).indicator hB.compl),
    integral_indicator_const _ hB, integral_indicator_const _ hB.compl,
    smul_eq_mul, smul_eq_mul, hp_real, hcompl_real]
  ring

/-- **Exact Indicator Variance Formula for `pushforwardVar`:**
    for any `Z : ZeroModeCoord L Ω` and measurable `B : Set Ω`, with
    `ν := Measure.map Z.toFun (groundStateMeasure E)` and `p_B := (ν B).toReal`,
    `pushforwardVar E Z (indicatorObs B hB) = p_B * (1 - p_B)`. -/
theorem pushforwardVar_indicator_eq {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (B : Set Ω) (hB : MeasurableSet B) :
    let ν := Measure.map Z.toFun (groundStateMeasure E)
    pushforwardVar E Z (indicatorObs B hB) = (ν B).toReal * (1 - (ν B).toReal) := by
  intro ν
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map Z.measurable.aemeasurable
  exact probVar_indicator_eq ν B hB

/-- Transverse band `{p | δ ≤ |toronDefect 0 p|}` in `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def transverseBandSet (δ : ℝ) : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | δ ≤ |toronDefect 0 p|}

lemma isClosed_transverseBandSet (δ : ℝ) : IsClosed (transverseBandSet δ) :=
  isClosed_Ici.preimage (continuous_abs.comp (continuous_toronDefect 0))

lemma measurableSet_transverseBandSet (δ : ℝ) : MeasurableSet (transverseBandSet δ) :=
  (isClosed_transverseBandSet δ).measurableSet

/-- Bounded measurable indicator `1_{transverseBandSet δ}` of the transverse band. -/
def transverseBandInd (δ : ℝ) : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  indicatorObs (transverseBandSet δ) (measurableSet_transverseBandSet δ)

/-- Every nonempty open set in `SpatialConfig (spatialTorus3D L)` has strictly positive
    `groundStateMeasure E` mass (from full open-set support of `sliceHaar` and `E.m_ψ > 0`). -/
lemma groundStateMeasure_open_pos (E : PrincipalEigenpair (spatialTorus3D L) β)
    {U_open : Set Cfg} (hopen : IsOpen U_open) (hne : U_open.Nonempty) :
    0 < groundStateMeasure E U_open := by
  have hHaar_pos : 0 < μL U_open := hopen.measure_pos μL hne
  have hm_pos : 0 < ENNReal.ofReal (E.m_ψ ^ 2) :=
    ENNReal.ofReal_pos.mpr (pow_pos E.m_ψ_pos 2)
  have hge : ENNReal.ofReal (E.m_ψ ^ 2) * μL U_open ≤ groundStateMeasure E U_open := by
    rw [groundStateMeasure, withDensity_apply _ hopen.measurableSet]
    calc ENNReal.ofReal (E.m_ψ ^ 2) * μL U_open
        = ∫⁻ _U in U_open, ENNReal.ofReal (E.m_ψ ^ 2) ∂μL := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ U in U_open, ENNReal.ofReal ((E.ψ0 U) ^ 2) ∂μL :=
          lintegral_mono fun U =>
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ E.m_ψ_pos.le (E.ψ0_lower U) 2)
  exact lt_of_lt_of_le (ENNReal.mul_pos hm_pos.ne' hHaar_pos.ne') hge

/-- Strictly positive actual-Wilson pushforward mass on `transverseBandSet δ` whenever
    `δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`. -/
theorem wilson_pushforward_transverseBand_pos
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    0 < Measure.map (zeroModeFull n α) (groundStateMeasure E) (transverseBandSet δ) := by
  rw [Measure.map_apply (measurable_zeroModeFull n α) (measurableSet_transverseBandSet δ)]
  set U_in : Set Cfg := {U | δ < |toronDefect 0 (zeroModeFull n α U)|}
  have hopen : IsOpen U_in :=
    isOpen_Ioi.preimage (continuous_abs.comp ((continuous_toronDefect 0).comp
      (continuous_zeroModeFull n α)))
  have hne : U_in.Nonempty := ⟨nonAbelianSlice L, hδ_lt⟩
  have hsub : U_in ⊆ zeroModeFull n α ⁻¹' transverseBandSet δ :=
    fun U (hU : δ < |toronDefect 0 (zeroModeFull n α U)|) => le_of_lt hU
  exact lt_of_lt_of_le (groundStateMeasure_open_pos E hopen hne) (measure_mono hsub)

/-- Strictly positive actual-Wilson pushforward mass on `(transverseBandSet δ)ᶜ` whenever `0 < δ`
    (witnessed by the flat abelian toron `flatConst (abelianToron L 0)` where `toronDefect 0 = 0`). -/
theorem wilson_pushforward_transverseBand_compl_pos
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ) :
    0 < Measure.map (zeroModeFull n α) (groundStateMeasure E) (transverseBandSet δ)ᶜ := by
  rw [Measure.map_apply (measurable_zeroModeFull n α) (measurableSet_transverseBandSet δ).compl]
  set U_out : Set Cfg := {U | |toronDefect 0 (zeroModeFull n α U)| < δ}
  have hopen : IsOpen U_out :=
    isOpen_Iio.preimage (continuous_abs.comp ((continuous_toronDefect 0).comp
      (continuous_zeroModeFull n α)))
  have hne : U_out.Nonempty := by
    refine ⟨flatConst (L := L) (abelianToron L (fun _ => 0)), ?_⟩
    change |toronDefect 0 (zeroModeFull n α (flatConst (L := L) (abelianToron L (fun _ => 0))))| < δ
    rw [toronDefect_zero_on_abelianToron, abs_zero]
    exact hδ_pos
  have hsub : U_out ⊆ zeroModeFull n α ⁻¹' (transverseBandSet δ)ᶜ :=
    fun U (hU : |toronDefect 0 (zeroModeFull n α U)| < δ) => not_le.mpr hU
  exact lt_of_lt_of_le (groundStateMeasure_open_pos E hopen hne) (measure_mono hsub)

/-- Strict `(0, 1)` bounds on the real transverse-band probability
    `p_W = (Measure.map (zeroModeFull n α) (groundStateMeasure E) (transverseBandSet δ)).toReal`. -/
theorem wilson_pushforward_transverseBand_toReal_mem_Ioo
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    let ν := Measure.map (zeroModeFull n α) (groundStateMeasure E)
    0 < (ν (transverseBandSet δ)).toReal ∧ (ν (transverseBandSet δ)).toReal < 1 := by
  intro ν
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (measurable_zeroModeFull n α).aemeasurable
  have hpos := wilson_pushforward_transverseBand_pos E n α hδ_lt
  have hcpos := wilson_pushforward_transverseBand_compl_pos E n α hδ_pos
  have hB := measurableSet_transverseBandSet δ
  refine ⟨ENNReal.toReal_pos hpos.ne' (measure_ne_top ν _), ?_⟩
  have hsum : (ν (transverseBandSet δ)).toReal + (ν (transverseBandSet δ)ᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
      measure_add_measure_compl hB, measure_univ, ENNReal.toReal_one]
  have hc_real : 0 < (ν (transverseBandSet δ)ᶜ).toReal :=
    ENNReal.toReal_pos hcpos.ne' (measure_ne_top ν _)
  linarith

/-- **Non-Vanishing Actual-Wilson Variance of `transverseBandInd δ` (General `n, α`):**
    For every `L ≥ 1`, `β : ℝ`, `E`, `n : ℕ`, `α : ℝ`, and `0 < δ < |toronDefect 0 (nonAbelianSlice L)|`:
    `0 < pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ)`. -/
theorem pushforwardVar_transverseBandInd_pos
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    0 < pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ) := by
  rw [transverseBandInd, pushforwardVar_indicator_eq]
  obtain ⟨hp0, hp1⟩ := wilson_pushforward_transverseBand_toReal_mem_Ioo E n α hδ_pos hδ_lt
  exact mul_pos hp0 (sub_pos.mpr hp1)

/-- **Non-Vanishing Actual-Wilson Variance at `n = 0` for EVERY `0 < δ < 1 / 16`:** -/
theorem pushforwardVar_transverseBandInd_pos_n0
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 16) :
    0 < pushforwardVar E (zeroModeCoordFull L 0 α) (transverseBandInd δ) := by
  refine pushforwardVar_transverseBandInd_pos E 0 α hδ_pos ?_
  rw [toronDefect_nonAbelianSlice_n0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  exact hδ_lt

/-- **Exact Two-Time Exit-Probability Identity for `coarseDirichlet2M` on Any Indicator:**
    For any `Z : ZeroModeCoord L Ω`, any measurable `B : Set Ω`, and any `M : ℕ`:
    `coarseDirichlet2M E Z M (indicatorObs B hB) =
      ∫ U, indicatorObs B hB (Z.toFun U) *
        (doobMarkovOp E)^[2 * M] (compObs Z (1 - indicatorObs B hB)) U ∂(groundStateMeasure E)`. -/
theorem coarseDirichlet2M_indicator_eq_exit_prob {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (B : Set Ω) (hB : MeasurableSet B) (M : ℕ) :
    coarseDirichlet2M E Z M (indicatorObs B hB) =
      ∫ U, indicatorObs B hB (Z.toFun U) *
        (doobMarkovOp E)^[2 * M] (compObs Z (1 - indicatorObs B hB)) U
        ∂(groundStateMeasure E) := by
  set π := groundStateMeasure E
  set g : BoundedMeasurableObs Ω := indicatorObs B hB
  set f : BoundedMeasurableObs Cfg := compObs Z g
  have hf_sq_obs : f * f = f := by
    ext U
    change B.indicator (fun _ => (1 : ℝ)) (Z.toFun U) *
        B.indicator (fun _ => (1 : ℝ)) (Z.toFun U) =
      B.indicator (fun _ => (1 : ℝ)) (Z.toFun U)
    by_cases hU : Z.toFun U ∈ B
    · simp [Set.indicator_of_mem hU]
    · simp [Set.indicator_of_notMem hU]
  have hf_sq_pt : ∀ U, (f U) ^ 2 = f U := fun U => by
    have h := congrArg (fun k : BoundedMeasurableObs Cfg => k U) hf_sq_obs
    simpa [sq] using h
  have hInt_f : Integrable f π := f.integrable π
  have hInt_Pf : Integrable ((doobMarkovOp E)^[2 * M] f) π :=
    ((doobMarkovOp E)^[2 * M] f).integrable π
  have hInt_fPf : Integrable (fun U => f U * (doobMarkovOp E)^[2 * M] f U) π :=
    (f * (doobMarkovOp E)^[2 * M] f).integrable π
  have hInt_2fPf : Integrable (fun U => 2 * (f U * (doobMarkovOp E)^[2 * M] f U)) π :=
    hInt_fPf.const_mul 2
  have hInt_s : Integrable (fun U => f U - 2 * (f U * (doobMarkovOp E)^[2 * M] f U)) π :=
    hInt_f.sub hInt_2fPf
  have hstat : ∫ U, (doobMarkovOp E)^[2 * M] f U ∂π = ∫ U, f U ∂π :=
    integral_doobMarkovOp_iterate E (2 * M) f
  rw [coarseDirichlet2M_eq_half_diff_sq E Z M g]
  change (1 / 2) * ∫ U, ((f U) ^ 2 - 2 * f U * (doobMarkovOp E)^[2 * M] f U +
      (doobMarkovOp E)^[2 * M] (f * f) U) ∂π = _
  rw [hf_sq_obs]
  have hrew : (fun U => (f U) ^ 2 - 2 * f U * (doobMarkovOp E)^[2 * M] f U +
        (doobMarkovOp E)^[2 * M] f U) =
      fun U => (f U - 2 * (f U * (doobMarkovOp E)^[2 * M] f U)) +
        (doobMarkovOp E)^[2 * M] f U := by
    funext U; rw [hf_sq_pt U]; ring
  rw [hrew, integral_add hInt_s hInt_Pf, integral_sub hInt_f hInt_2fPf,
    integral_const_mul, hstat]
  have hLHS : (1 / 2) * ((∫ U, f U ∂π) - 2 * (∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π) +
      (∫ U, f U ∂π)) =
      (∫ U, f U ∂π) - ∫ U, f U * (doobMarkovOp E)^[2 * M] f U ∂π := by
    ring
  rw [hLHS, ← integral_sub hInt_f hInt_fPf]
  have hcomp_sub : compObs Z (1 - g) = (1 : BoundedMeasurableObs Cfg) - f := by
    ext U; rfl
  rw [hcomp_sub, doobMarkovOp_iterate_sub, doobMarkovOp_iterate_one]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change f U - f U * (doobMarkovOp E)^[2 * M] f U =
    f U * (1 - (doobMarkovOp E)^[2 * M] f U)
  ring

/-- Helper: `ZeroModeH2 E Z τ a θ₀` implies `1 - θ₀ ≤ coarseDirichlet2M / pushforwardVar`
    on any observable with strictly positive variance. -/
lemma coarseDirichlet2M_ratio_ge_of_zeroModeH2 {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    {τ a θ₀ : ℝ} (hH2 : ZeroModeH2 E Z τ a θ₀)
    (g : BoundedMeasurableObs Ω) (hVar : 0 < pushforwardVar E Z g) :
    1 - θ₀ ≤ coarseDirichlet2M E Z ⌈τ / a⌉₊ g / pushforwardVar E Z g :=
  (le_div_iff₀ hVar).mpr ((zeroModeH2_iff_coarseDirichlet2M_gap E Z τ a θ₀).mp hH2 g)

/-- **Constructive Actual-Wilson One-Box Lower Bound on `E_Wilson(1_B) / Var_Wilson(1_B)`:**
    For every `L ≥ 1`, `β : ℝ`, `E`, `n : ℕ`, `α : ℝ`, `M ≥ 1`, and
    `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`:
    `ε_D * (2 - ε_D) ≤ coarseDirichlet2M E Z M (transverseBandInd δ) / pushforwardVar E Z (transverseBandInd δ)`
    where `ε_D = (kernelCMin (spatialTorus3D L) |β| / kernelCMax (spatialTorus3D L) |β|) ^ 2`.
    (Exact at fixed `(L, β)`, collapses exponentially in `|β| * L^3` as `L/a → ∞` or `β(a) → ∞`.) -/
theorem transverseBand_ratio_oneBox_lb
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    let S := spatialTorus3D L
    let ε_D := (kernelCMin S |β| / kernelCMax S |β|) ^ 2
    ε_D * (2 - ε_D) ≤
      coarseDirichlet2M E (zeroModeCoordFull L n α) M (transverseBandInd δ) /
        pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ) := by
  intro S ε_D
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
  have hε0 : 0 < ε_D := sq_pos_of_pos hratio_pos
  have hε1 : ε_D ≤ 1 := by nlinarith
  have hMinor : CoarseDoeblinMinorization E (zeroModeCoordFull L n α) M ε_D :=
    oneStep_doob_minorization_of_kernel_lb E (zeroModeCoordFull L n α) hM hε0 hε1
      (fun U V => doobKernel_ge_ratio_sq_any_beta E U V)
  have hceil : ⌈(M : ℝ) / (1 : ℝ)⌉₊ = M := by
    rw [div_one, Nat.ceil_natCast]
  have hH2 : ZeroModeH2 E (zeroModeCoordFull L n α) (M : ℝ) 1 ((1 - ε_D) ^ 2) := by
    apply zeroModeH2_of_coarse_doeblin_minorization E (zeroModeCoordFull L n α)
    rwa [hceil]
  have hVar : 0 < pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ) :=
    pushforwardVar_transverseBandInd_pos E n α hδ_pos hδ_lt
  have hratio := coarseDirichlet2M_ratio_ge_of_zeroModeH2 E (zeroModeCoordFull L n α) hH2
    (transverseBandInd δ) hVar
  rw [hceil] at hratio
  have halg : ε_D * (2 - ε_D) = 1 - (1 - ε_D) ^ 2 := by ring
  rwa [halg]

/-- **Constructive Actual-Wilson Strong-Coupling Volume-Uniform Ratio Lower Bound:**
    For every `L ≥ 3`, `0 < β < √3 / 7`, `E`, `n : ℕ`, `α : ℝ`, `τ > 0`, `a > 0`, and
    `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`:
    `1 - ((7 / √3) * β) ^ (2 * ⌈τ / a⌉₊) ≤
      coarseDirichlet2M E Z ⌈τ / a⌉₊ (transverseBandInd δ) / pushforwardVar E Z (transverseBandInd δ)`.
    (Survives `L → ∞` at fixed strong coupling `β < √3 / 7`; fails weak coupling `β(a) → ∞`.) -/
theorem transverseBand_ratio_strongCoupling_lb
    (hL : 3 ≤ L) (hβ : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a δ : ℝ} (hτ : 0 < τ) (ha : 0 < a)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    1 - ((7 / Real.sqrt 3) * β) ^ (2 * ⌈τ / a⌉₊) ≤
      coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ (transverseBandInd δ) /
        pushforwardVar E (zeroModeCoordFull L n α) (transverseBandInd δ) :=
  coarseDirichlet2M_ratio_ge_of_zeroModeH2 E (zeroModeCoordFull L n α)
    (strongCoupling_zeroModeH2_volume_uniform hL hβ hβ_lt E n α hτ ha).1
    (transverseBandInd δ)
    (pushforwardVar_transverseBandInd_pos E n α hδ_pos hδ_lt)

end TransverseBandAndExitProb

-- ============================================================================
-- Section 2: Compact-Tube Thickened-Reference Obstruction & Exit Necessity
-- ============================================================================

section CompactTubeObstruction

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **Quantitative Lower Bound on the One-Time Domination Constant `c_hi1`:**
    For any probability measure `ν_thick` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)` and `c_hi1 ≥ 0`,
    if `ν_W ≤ ENNReal.ofReal c_hi1 • ν_thick`, then
    `(ν_W (transverseBandSet δ)).toReal ≤ c_hi1 * (ν_thick (transverseBandSet δ)).toReal`
    (and `p_W(B) / p_thick(B) ≤ c_hi1` whenever `0 < p_thick(B)`). -/
theorem thickened_c_hi1_lower_bound
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α δ c_hi1 : ℝ)
    (ν_thick : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) [IsProbabilityMeasure ν_thick]
    (hc_hi1 : 0 ≤ c_hi1)
    (hMarg : Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_thick) :
    let ν_W := Measure.map (zeroModeFull n α) (groundStateMeasure E)
    (ν_W (transverseBandSet δ)).toReal ≤ c_hi1 * (ν_thick (transverseBandSet δ)).toReal ∧
      (0 < (ν_thick (transverseBandSet δ)).toReal →
        (ν_W (transverseBandSet δ)).toReal / (ν_thick (transverseBandSet δ)).toReal ≤ c_hi1) := by
  intro ν_W
  have hle_enn : ν_W (transverseBandSet δ) ≤
      ENNReal.ofReal c_hi1 * ν_thick (transverseBandSet δ) :=
    hMarg (transverseBandSet δ)
  have hne_top : ENNReal.ofReal c_hi1 * ν_thick (transverseBandSet δ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν_thick _)
  have hle_real : (ν_W (transverseBandSet δ)).toReal ≤
      c_hi1 * (ν_thick (transverseBandSet δ)).toReal := by
    calc (ν_W (transverseBandSet δ)).toReal
        ≤ (ENNReal.ofReal c_hi1 * ν_thick (transverseBandSet δ)).toReal :=
          ENNReal.toReal_mono hne_top hle_enn
      _ = (ENNReal.ofReal c_hi1).toReal * (ν_thick (transverseBandSet δ)).toReal :=
          ENNReal.toReal_mul
      _ = c_hi1 * (ν_thick (transverseBandSet δ)).toReal := by
          rw [ENNReal.toReal_ofReal hc_hi1]
  exact ⟨hle_real, fun hpos => (div_le_iff₀ hpos).mpr hle_real⟩

/-- **Compact-Tube Transverse Thickenings Fail One-Time Domination Unconditionally:**
    For every `L ≥ 1`, `β : ℝ`, `E`, `n : ℕ`, `α : ℝ`, every `δ < |toronDefect 0 (nonAbelianSlice L)|`,
    every reference measure `ν_thick` supported inside `{p | |toronDefect 0 p| < δ}`
    (i.e. `ν_thick (transverseBandSet δ) = 0`), and every `c_hi1 : ℝ`:
    `¬ (Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤ ENNReal.ofReal c_hi1 • ν_thick)`. -/
theorem compact_tube_thickening_fails_domination
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|)
    (ν_thick : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hsupp : ν_thick (transverseBandSet δ) = 0) (c_hi1 : ℝ) :
    ¬ (Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_thick) := by
  intro hle
  have hpos := wilson_pushforward_transverseBand_pos E n α hδ_lt
  have h0 : Measure.map (zeroModeFull n α) (groundStateMeasure E) (transverseBandSet δ) ≤ 0 := by
    calc Measure.map (zeroModeFull n α) (groundStateMeasure E) (transverseBandSet δ)
        ≤ (ENNReal.ofReal c_hi1 • ν_thick) (transverseBandSet δ) := hle (transverseBandSet δ)
      _ = ENNReal.ofReal c_hi1 * ν_thick (transverseBandSet δ) := rfl
      _ = 0 := by rw [hsupp, mul_zero]
  exact not_lt_of_ge h0 hpos

/-- Specialization of `compact_tube_thickening_fails_domination` at `n = 0`: any compact-tube
    thickening of width `δ < 1 / 16` fails domination unconditionally for every `L ≥ 1, β, α`. -/
theorem compact_tube_thickening_fails_domination_n0
    (E : PrincipalEigenpair (spatialTorus3D L) β) (α : ℝ) {δ : ℝ} (hδ_lt : δ < 1 / 16)
    (ν_thick : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hsupp : ν_thick (transverseBandSet δ) = 0) (c_hi1 : ℝ) :
    ¬ (Measure.map (zeroModeFull 0 α) (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_thick) := by
  refine compact_tube_thickening_fails_domination E 0 α ?_ ν_thick hsupp c_hi1
  rw [toronDefect_nonAbelianSlice_n0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  exact hδ_lt

/-- **Physical-Time Exit-Probability Necessity for `ZeroModeH2`:**
    If `ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀` holds, then for every `δ : ℝ`
    (with strictly positive LHS whenever `θ₀ < 1` and
    `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`),
    `(1 - θ₀) * p_W * (1 - p_W) ≤
      ∫ U, transverseBandInd δ (zeroModeFull n α U) *
        (doobMarkovOp E)^[2 * ⌈τ / a⌉₊]
          (compObs (zeroModeCoordFull L n α) (1 - transverseBandInd δ)) U
        ∂(groundStateMeasure E)`. -/
theorem exit_prob_necessary_for_zeroModeH2
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a θ₀ : ℝ} (hH2 : ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀) (δ : ℝ) :
    let ν_W := Measure.map (zeroModeFull n α) (groundStateMeasure E)
    let p_W := (ν_W (transverseBandSet δ)).toReal
    (1 - θ₀) * (p_W * (1 - p_W)) ≤
      ∫ U, transverseBandInd δ (zeroModeFull n α U) *
        (doobMarkovOp E)^[2 * ⌈τ / a⌉₊]
          (compObs (zeroModeCoordFull L n α) (1 - transverseBandInd δ)) U
        ∂(groundStateMeasure E) := by
  intro ν_W p_W
  have hgap := (zeroModeH2_iff_coarseDirichlet2M_gap E (zeroModeCoordFull L n α) τ a θ₀).mp
    hH2 (transverseBandInd δ)
  rw [transverseBandInd, pushforwardVar_indicator_eq,
    coarseDirichlet2M_indicator_eq_exit_prob] at hgap
  exact hgap

end CompactTubeObstruction

-- ============================================================================
-- Section 3: Explicit Tracking of Discarded `Y` Modes Under `Z`-Only Projection
-- ============================================================================

section DiscardedOrientationModes

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Soft space for the `Z`-only projected coordinate `zeroModeCoordZ L n α`. -/
def softSpaceZ (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Set (BoundedMeasurableObs Cfg) :=
  Set.range (softObs E (zeroModeCoordZ L n α))

/-- Hard space for the `Z`-only projected coordinate: `centreSector E ∩ (softSpaceZ)⊥`. -/
def hardSpaceZ (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    Set (BoundedMeasurableObs Cfg) :=
  {h | h ∈ centreSector E ∧ ∀ g ∈ softSpaceZ E n α, l2Inner μL g h = 0}

/-- Every `Z`-only soft observable is also a full `(Z, Y)` soft observable. -/
theorem softSpaceZ_subset_softSpace_full
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    softSpaceZ E n α ⊆ softSpace E n α := by
  rintro _ ⟨gZ, rfl⟩
  let gFull : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    { toFun := fun p => gZ p.1
      measurable' := gZ.measurable'.comp measurable_fst
      bounded' := by
        rcases gZ.bounded' with ⟨K, hK⟩
        exact ⟨K, fun p => hK p.1⟩ }
  refine ⟨gFull, ?_⟩
  unfold softObs
  have hcomp : compObs (zeroModeCoordFull L n α) gFull = compObs (zeroModeCoordZ L n α) gZ := by
    ext U; rfl
  rw [hcomp]

/-- Consequently, the full `(Z, Y)` hard space is contained in the `Z`-only hard space. -/
theorem hardSpace_full_subset_hardSpaceZ
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    hardSpace E n α ⊆ hardSpaceZ E n α :=
  fun _ hh => ⟨hh.1, fun g hg => hh.2 g (softSpaceZ_subset_softSpace_full E n α hg)⟩

/-! ### Spatial Axis-1 Reflection Symmetry (`refl1Edge`, `refl1Field`, `refl1Cfg`) -/

/-- Axis-1 spatial reflection on edges of `spatialTorus3D L`: reverses axis-1 edges and
    reflects the axis-1 coordinate `x₁ ↦ -x₁`. -/
def refl1Edge (e : (spatialTorus3D L).Edge) : (spatialTorus3D L).Edge :=
  match e.2 with
  | ⟨0, _⟩ => ((e.1.1, -e.1.2.1, e.1.2.2), ⟨0, by omega⟩)
  | ⟨1, _⟩ => ((e.1.1, -e.1.2.1 - 1, e.1.2.2), ⟨1, by omega⟩)
  | ⟨2, _⟩ => ((e.1.1, -e.1.2.1, e.1.2.2), ⟨2, by omega⟩)

lemma refl1Edge_involutive : Function.Involutive (refl1Edge (L := L)) := by
  intro ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases d <;> simp [refl1Edge]

/-- Axis-1 spatial reflection as an equivalence on `(spatialTorus3D L).Edge`. -/
def refl1EdgeEquiv : (spatialTorus3D L).Edge ≃ (spatialTorus3D L).Edge where
  toFun := refl1Edge
  invFun := refl1Edge
  left_inv := refl1Edge_involutive
  right_inv := refl1Edge_involutive

/-- Axis-1 spatial reflection on matrix fields: reverses orientation (`star`) on axis-1 edges. -/
def refl1Field (M : MatField (spatialTorus3D L)) : MatField (spatialTorus3D L) :=
  fun e =>
    match e.2 with
    | ⟨0, _⟩ => M (refl1Edge e)
    | ⟨1, _⟩ => star (M (refl1Edge e))
    | ⟨2, _⟩ => M (refl1Edge e)

/-- Axis-1 spatial reflection on `SU(2)` slice configurations. -/
def refl1Cfg (U : Cfg) : Cfg :=
  fun e =>
    match e.2 with
    | ⟨0, _⟩ => U (refl1Edge e)
    | ⟨1, _⟩ => (U (refl1Edge e))⁻¹
    | ⟨2, _⟩ => U (refl1Edge e)

lemma continuous_refl1Cfg : Continuous (refl1Cfg (L := L)) := by
  refine continuous_pi fun ⟨x, d⟩ => ?_
  fin_cases d
  · exact continuous_apply _
  · exact continuous_inv.comp (continuous_apply _)
  · exact continuous_apply _

lemma linkField_refl1Cfg (U : Cfg) :
    linkField (refl1Cfg U) = refl1Field (linkField U) := by
  funext ⟨x, d⟩
  fin_cases d <;> rfl

/-- `su2Haar` is invariant under group inversion `g ↦ g⁻¹` (since `Measure.map Inv.inv su2Haar`
    is a left-invariant probability measure on `SU2Mat`, hence equals `su2Haar` by uniqueness). -/
lemma measurePreserving_inv_su2Haar : MeasurePreserving Inv.inv su2Haar su2Haar := by
  refine ⟨continuous_inv.measurable, ?_⟩
  set μ_inv : Measure SU2Mat := Measure.map Inv.inv su2Haar
  haveI : IsProbabilityMeasure μ_inv :=
    Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  haveI : μ_inv.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    change Measure.map (g * ·) (Measure.map Inv.inv su2Haar) = Measure.map Inv.inv su2Haar
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable]
    have hcomp : ((fun x : SU2Mat => g * x) ∘ Inv.inv) =
        Inv.inv ∘ (fun x : SU2Mat => x * g⁻¹) := by
      funext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self g⁻¹]
  exact su2Haar_unique μ_inv

/-- `refl1Cfg` preserves the canonical product Haar measure `sliceHaar (spatialTorus3D L)`. -/
lemma measurePreserving_refl1Cfg : MeasurePreserving (refl1Cfg (L := L)) μL μL := by
  let perm : Cfg → Cfg := fun U e => U (refl1EdgeEquiv e)
  let invF : (spatialTorus3D L).Edge → SU2Mat → SU2Mat := fun e =>
    match e.2 with
    | ⟨0, _⟩ => id
    | ⟨1, _⟩ => Inv.inv
    | ⟨2, _⟩ => id
  let invDir1 : Cfg → Cfg := fun U e => invF e (U e)
  have hcomp : refl1Cfg (L := L) = invDir1 ∘ perm := by
    funext U ⟨x, d⟩
    fin_cases d <;> rfl
  have hperm : MeasurePreserving perm μL μL := by
    have h := MeasureTheory.measurePreserving_piCongrLeft (fun _ : (spatialTorus3D L).Edge => su2Haar)
      refl1EdgeEquiv
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : (spatialTorus3D L).Edge => SU2Mat)
        refl1EdgeEquiv) = perm := by
      funext U e
      simp [perm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, refl1EdgeEquiv]
    rwa [heq] at h
  have hinv : MeasurePreserving invDir1 μL μL :=
    MeasureTheory.measurePreserving_pi
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (fun _ : (spatialTorus3D L).Edge => su2Haar)
      (f := invF)
      (fun ⟨x, d⟩ => by
        fin_cases d
        · exact MeasurePreserving.id _
        · exact measurePreserving_inv_su2Haar
        · exact MeasurePreserving.id _)
  rw [hcomp]
  exact hinv.comp hperm

-- Exact incidence filters on `spatialTorus3D L` (local mirror for `smearStep_refl1Field`):

private def plaqOfEdgeRefl (e : (spatialTorus3D L).Edge) : (spatialTorus3D L).Plaq :=
  (e.1, e.2)

private lemma filter_p0_refl (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p0 p = e) = {plaqOfEdgeRefl e} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨x, d⟩; rcases e with ⟨y, d'⟩
  fin_cases d <;> simp [spatialTorus3D, plaqOfEdgeRefl]

private lemma filter_p1_refl (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p1 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨2, by omega⟩)
       | ⟨1, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨0, by omega⟩)
       | ⟨2, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨1, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨⟨x1, x2, x3⟩, d⟩; rcases e with ⟨⟨y1, y2, y3⟩, d'⟩
  fin_cases d <;> fin_cases d' <;> simp [spatialTorus3D, eq_sub_iff_add_eq]

private lemma filter_p2_refl (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p2 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨0, by omega⟩)
       | ⟨1, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨1, by omega⟩)
       | ⟨2, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨2, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨⟨x1, x2, x3⟩, d⟩; rcases e with ⟨⟨y1, y2, y3⟩, d'⟩
  fin_cases d <;> fin_cases d' <;> simp [spatialTorus3D, eq_sub_iff_add_eq]

private lemma filter_p3_refl (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p3 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => (e.1, ⟨2, by omega⟩)
       | ⟨1, _⟩ => (e.1, ⟨0, by omega⟩)
       | ⟨2, _⟩ => (e.1, ⟨1, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨x, d⟩; rcases e with ⟨y, d'⟩
  fin_cases d <;> fin_cases d' <;> simp [spatialTorus3D]

/-- One step of unprojected APE smearing commutes with axis-1 spatial reflection `refl1Field`
    for EVERY `α : ℝ`. -/
lemma smearStep_refl1Field (α : ℝ) (M : MatField (spatialTorus3D L)) :
    smearStep α (refl1Field M) = refl1Field (smearStep α M) := by
  funext ⟨⟨x0, x1, x2⟩, d⟩
  fin_cases d <;> dsimp only [refl1Field, refl1Edge] <;>
    unfold smearStep stapleSum <;>
    rw [nInc_spatialTorus3D, nInc_spatialTorus3D,
      filter_p0_refl, filter_p0_refl,
      filter_p1_refl, filter_p1_refl,
      filter_p2_refl, filter_p2_refl,
      filter_p3_refl, filter_p3_refl] <;>
    simp only [Finset.sum_singleton]
  · -- dir 0: `(0, 1)` staples `p0` and `p2` swap; `(0, 2)` staples `p1` and `p3` stay.
    have h0 : staple0 (refl1Field M) ((x0, x1, x2), 0) =
        staple2 M ((x0, -x1 - 1, x2), 0) := by
      unfold staple0 staple2 refl1Field refl1Edge spatialTorus3D
      have hcomm : (-1 : Fin L) + -x1 = -x1 - 1 := by abel
      simp [star_star, hcomm]
    have h1 : staple1 (refl1Field M) ((x0, x1, x2 - 1), 2) =
        staple1 M ((x0, -x1, x2 - 1), 2) := by
      unfold staple1 refl1Field refl1Edge spatialTorus3D; rfl
    have h2 : staple2 (refl1Field M) ((x0, x1 - 1, x2), 0) =
        staple0 M ((x0, -x1, x2), 0) := by
      unfold staple2 staple0 refl1Field refl1Edge spatialTorus3D
      have hneg' : -(x1 - 1) = -x1 + 1 := by abel
      simp [hneg', star_star]
    have h3 : staple3 (refl1Field M) ((x0, x1, x2), 2) =
        staple3 M ((x0, -x1, x2), 2) := by
      unfold staple3 refl1Field refl1Edge spatialTorus3D; rfl
    change (1 - α) • M ((x0, -x1, x2), 0) + (α / 4) •
        (staple0 (refl1Field M) ((x0, x1, x2), 0) +
         staple1 (refl1Field M) ((x0, x1, x2 - 1), 2) +
         staple2 (refl1Field M) ((x0, x1 - 1, x2), 0) +
         staple3 (refl1Field M) ((x0, x1, x2), 2)) =
      (1 - α) • M ((x0, -x1, x2), 0) + (α / 4) •
        (staple0 M ((x0, -x1, x2), 0) +
         staple1 M ((x0, -x1, x2 - 1), 2) +
         staple2 M ((x0, -x1 - 1, x2), 0) +
         staple3 M ((x0, -x1, x2), 2))
    rw [h0, h1, h2, h3]
    congr 2; abel
  · -- dir 1: every staple of `(x, 1)` maps to `star` of the corresponding staple of `((x0, -x1 - 1, x2), 1)`.
    have h0 : staple0 (refl1Field M) ((x0, x1, x2), 1) =
        star (staple0 M ((x0, -x1 - 1, x2), 1)) := by
      unfold staple0 refl1Field refl1Edge spatialTorus3D
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      simp only [star_mul, star_star, Matrix.mul_assoc, hneg, sub_add_cancel]
    have h1 : staple1 (refl1Field M) ((x0 - 1, x1, x2), 0) =
        star (staple1 M ((x0 - 1, -x1 - 1, x2), 0)) := by
      unfold staple1 refl1Field refl1Edge spatialTorus3D
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      simp only [star_mul, star_star, Matrix.mul_assoc, hneg, sub_add_cancel]
    have h2 : staple2 (refl1Field M) ((x0, x1, x2 - 1), 1) =
        star (staple2 M ((x0, -x1 - 1, x2 - 1), 1)) := by
      unfold staple2 refl1Field refl1Edge spatialTorus3D
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      simp only [star_mul, star_star, Matrix.mul_assoc, hneg, sub_add_cancel]
    have h3 : staple3 (refl1Field M) ((x0, x1, x2), 0) =
        star (staple3 M ((x0, -x1 - 1, x2), 0)) := by
      unfold staple3 refl1Field refl1Edge spatialTorus3D
      have hneg : -(x1 + 1) = -x1 - 1 := by abel
      simp only [star_mul, star_star, Matrix.mul_assoc, hneg, sub_add_cancel]
    change (1 - α) • star (M ((x0, -x1 - 1, x2), 1)) + (α / 4) •
        (staple0 (refl1Field M) ((x0, x1, x2), 1) +
         staple1 (refl1Field M) ((x0 - 1, x1, x2), 0) +
         staple2 (refl1Field M) ((x0, x1, x2 - 1), 1) +
         staple3 (refl1Field M) ((x0, x1, x2), 0)) =
      star ((1 - α) • M ((x0, -x1 - 1, x2), 1) + (α / 4) •
        (staple0 M ((x0, -x1 - 1, x2), 1) +
         staple1 M ((x0 - 1, -x1 - 1, x2), 0) +
         staple2 M ((x0, -x1 - 1, x2 - 1), 1) +
         staple3 M ((x0, -x1 - 1, x2), 0)))
    rw [h0, h1, h2, h3]
    simp only [star_add, star_smul, star_trivial]
  · -- dir 2: `(1, 2)` staples `p1` and `p3` swap; `(0, 2)` staples `p0` and `p2` stay.
    have h0 : staple0 (refl1Field M) ((x0, x1, x2), 2) =
        staple0 M ((x0, -x1, x2), 2) := by
      unfold staple0 refl1Field refl1Edge spatialTorus3D; rfl
    have h1 : staple1 (refl1Field M) ((x0, x1 - 1, x2), 1) =
        staple3 M ((x0, -x1, x2), 1) := by
      unfold staple1 staple3 refl1Field refl1Edge spatialTorus3D
      have hneg' : -(x1 - 1) = -x1 + 1 := by abel
      simp [hneg', star_star]
    have h2 : staple2 (refl1Field M) ((x0 - 1, x1, x2), 2) =
        staple2 M ((x0 - 1, -x1, x2), 2) := by
      unfold staple2 refl1Field refl1Edge spatialTorus3D; rfl
    have h3 : staple3 (refl1Field M) ((x0, x1, x2), 1) =
        staple1 M ((x0, -x1 - 1, x2), 1) := by
      unfold staple3 staple1 refl1Field refl1Edge spatialTorus3D
      have hcomm : (-1 : Fin L) + -x1 = -x1 - 1 := by abel
      simp [star_star, hcomm]
    change (1 - α) • M ((x0, -x1, x2), 2) + (α / 4) •
        (staple0 (refl1Field M) ((x0, x1, x2), 2) +
         staple1 (refl1Field M) ((x0, x1 - 1, x2), 1) +
         staple2 (refl1Field M) ((x0 - 1, x1, x2), 2) +
         staple3 (refl1Field M) ((x0, x1, x2), 1)) =
      (1 - α) • M ((x0, -x1, x2), 2) + (α / 4) •
        (staple0 M ((x0, -x1, x2), 2) +
         staple1 M ((x0, -x1 - 1, x2), 1) +
         staple2 M ((x0 - 1, -x1, x2), 2) +
         staple3 M ((x0, -x1, x2), 1))
    rw [h0, h1, h2, h3]
    congr 2; abel

/-- `smearN n α` commutes with `refl1Field` for EVERY `n : ℕ` and EVERY `α : ℝ`. -/
lemma smearN_refl1Field (n : ℕ) (α : ℝ) (M : MatField (spatialTorus3D L)) :
    smearN n α (refl1Field M) = refl1Field (smearN n α M) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    unfold smearN at *
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, smearStep_refl1Field, ih]

private lemma halfRe_star (X : Mat2) : halfRe (star X) = halfRe X := by
  unfold halfRe
  have htr : Matrix.trace (star X) = star (Matrix.trace X) := by
    simp [Matrix.trace, Matrix.star_apply]
  rw [htr, RCLike.star_def, Complex.conj_re]

private lemma list_prod_star_reverse (l : List Mat2) :
    (l.reverse.map star).prod = star l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, Matrix.mul_one, ih, star_mul]

/-- `lineProd 1 u v (refl1Field M) = star (lineProd 1 u v M)`. -/
private lemma lineProd_refl1Field_dir1 (u v : Fin L) (M : MatField (spatialTorus3D L)) :
    lineProd 1 u v (refl1Field M) = star (lineProd 1 u v M) := by
  open Fin.NatCast in
  unfold lineProd
  rw [← list_prod_star_reverse]
  congr 1
  rw [List.map_reverse, List.map_map]
  have hlen : ((List.range L).map fun k => refl1Field M (lineEdge 1 k u v)).length =
      ((List.range L).map (star ∘ fun k => M (lineEdge 1 k u v))).reverse.length := by
    simp
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiL : i < L := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
    List.length_range, Function.comp_apply]
  unfold refl1Field refl1Edge lineEdge linePt
  dsimp only
  congr 3
  have hcast : -((i : ℕ) : Fin L) - 1 = (((L - 1 - i : ℕ) : Fin L)) := by
    have h1 : (L - 1 - i) + i + 1 = L := by omega
    have hsum : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 = 0 := by
      have : (((L - 1 - i : ℕ) : Fin L)) + ((i : ℕ) : Fin L) + 1 =
          (((L - 1 - i + i + 1 : ℕ) : Fin L)) := by push_cast; rfl
      rw [this, h1]
      simp
    have h2 := eq_sub_of_add_eq hsum
    have h3 := eq_sub_of_add_eq h2
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h3.symm
  rw [hcast]

/-- **Exact invariance of `zeroModeZ n α` under axis-1 spatial reflection `refl1Cfg`**,
    for EVERY `L ≥ 1`, EVERY `n : ℕ`, EVERY `α : ℝ`, and EVERY `U`. -/
theorem zeroModeZ_refl1Cfg (n : ℕ) (α : ℝ) (U : Cfg) :
    zeroModeZ n α (refl1Cfg U) = zeroModeZ n α U := by
  funext d
  unfold zeroModeZ lineVal
  rw [linkField_refl1Cfg, smearN_refl1Field]
  set M := smearN n α (linkField U)
  congr 1
  fin_cases d <;> dsimp only
  · -- dir 0: reindex `(u, v) ↦ (-u, v)`
    change ∑ uv : Fin L × Fin L, halfRe (lineProd 0 uv.1 uv.2 (refl1Field M)) ^ 2 =
      ∑ uv : Fin L × Fin L, halfRe (lineProd 0 uv.1 uv.2 M) ^ 2
    have hpt : ∀ uv : Fin L × Fin L,
        halfRe (lineProd 0 uv.1 uv.2 (refl1Field M)) ^ 2 =
          halfRe (lineProd 0 (-uv.1) uv.2 M) ^ 2 := fun _ => rfl
    simp_rw [hpt]
    exact Fintype.sum_equiv
      (Equiv.prodCongr (Equiv.neg (Fin L)) (Equiv.refl (Fin L))) _ _ (fun _ => rfl)
  · -- dir 1: `lineProd 1 u v (refl1Field M) = star (lineProd 1 u v M)` and `halfRe (star X) = halfRe X`
    refine Finset.sum_congr rfl fun uv _ => ?_
    change halfRe (lineProd 1 uv.1 uv.2 (refl1Field M)) ^ 2 =
      halfRe (lineProd 1 uv.1 uv.2 M) ^ 2
    rw [lineProd_refl1Field_dir1, halfRe_star]
  · -- dir 2: reindex `(u, v) ↦ (u, -v)`
    change ∑ uv : Fin L × Fin L, halfRe (lineProd 2 uv.1 uv.2 (refl1Field M)) ^ 2 =
      ∑ uv : Fin L × Fin L, halfRe (lineProd 2 uv.1 uv.2 M) ^ 2
    have hpt : ∀ uv : Fin L × Fin L,
        halfRe (lineProd 2 uv.1 uv.2 (refl1Field M)) ^ 2 =
          halfRe (lineProd 2 uv.1 (-uv.2) M) ^ 2 := fun _ => rfl
    simp_rw [hpt]
    exact Fintype.sum_equiv
      (Equiv.prodCongr (Equiv.refl (Fin L)) (Equiv.neg (Fin L))) _ _ (fun _ => rfl)

/-- `su2Torus (-θ) = (su2Torus θ)⁻¹`. -/
private lemma su2Torus_neg_eq_inv (θ : ℝ) : su2Torus (-θ) = (su2Torus θ)⁻¹ := by
  apply SU2Mat.ext
  change (su2Torus (-θ)).val = star (su2Torus θ).val
  rw [su2Torus_val_eq, su2Torus_val_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Matrix.diagonal]
  · rw [← Complex.exp_conj]; simp [Complex.conj_ofReal, Complex.conj_I]
  · rw [← Complex.exp_conj]; simp [Complex.conj_ofReal, Complex.conj_I]

/-- `refl1Cfg` maps the `+` orientation toron `orientPlus` to `orientMinus` pointwise. -/
lemma refl1Cfg_orientPlus :
    refl1Cfg (flatConst (L := L) (abelianToron L orientPlus)) =
      flatConst (L := L) (abelianToron L orientMinus) := by
  funext ⟨x, d⟩
  fin_cases d
  · rfl
  · change (su2Torus (Real.pi / 4 / (L : ℝ)))⁻¹ = su2Torus (-(Real.pi / 4) / (L : ℝ))
    rw [neg_div, su2Torus_neg_eq_inv]
  · rfl

/-- Bounded measurable clamped `Y_2` coordinate observable on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`:
    `p ↦ max (-1) (min 1 (p.2 2))`, bounded by `1` everywhere and agreeing with `p.2 2` on `[-1, 1]`. -/
def coordY2Obs : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun p := max (-1 : ℝ) (min (1 : ℝ) (p.2 2))
  measurable' :=
    (measurable_const.max (measurable_const.min
      ((measurable_pi_apply (2 : Fin 3)).comp measurable_snd)))
  bounded' := ⟨1, fun p => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_coordY2Obs : Continuous (coordY2Obs : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ) :=
  continuous_const.max (continuous_const.min ((continuous_apply (2 : Fin 3)).comp continuous_snd))

/-- **Constructive Nontrivial Discarded Orientation Mode in `hardSpaceZ E n α`:**
    For EVERY `L ≥ 1`, EVERY `β : ℝ`, EVERY `E : PrincipalEigenpair (spatialTorus3D L) β`,
    EVERY `n : ℕ`, and EVERY `α : ℝ`, there exists an explicit observable
    `h_Y ∈ hardSpaceZ E n α ∩ softSpace E n α` with `0 < l2NormSq μL h_Y`.
    In particular, projecting `(Z, Y) ↦ Z` moves genuine nonzero soft orientation modes into
    `hardSpaceZ E n α`, where they must be contracted by `hH1` on `hardSpaceZ`. -/
theorem discarded_Y_mode_nontrivial_in_hardSpaceZ
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ) :
    ∃ h_Y ∈ hardSpaceZ E n α, h_Y ∈ softSpace E n α ∧ 0 < l2NormSq μL h_Y := by
  set f_Y : BoundedMeasurableObs Cfg := softObs E (zeroModeCoordFull L n α) coordY2Obs
  have hf_mem : f_Y ∈ centreSector E :=
    softObs_mem_centreSector E (zeroModeCoordFull L n α) coordY2Obs
  obtain ⟨g_Z, h_Y, hh_mem, hsum, horth⟩ :=
    zeroModeCoord_hsplit E (zeroModeCoordZ L n α) f_Y hf_mem
  have hh_hardZ : h_Y ∈ hardSpaceZ E n α := by
    refine ⟨hh_mem, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact horth φ
  have hh_softFull : h_Y ∈ softSpace E n α := by
    let gDiff : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      { toFun := fun p => coordY2Obs p - g_Z p.1
        measurable' := coordY2Obs.measurable'.sub (g_Z.measurable'.comp measurable_fst)
        bounded' := by
          rcases coordY2Obs.bounded' with ⟨K₁, hK₁⟩
          rcases g_Z.bounded' with ⟨K₂, hK₂⟩
          refine ⟨K₁ + K₂, fun p => ?_⟩
          exact (abs_sub _ _).trans (add_le_add (hK₁ p) (hK₂ p.1)) }
    refine ⟨gDiff, ?_⟩
    have hcomp_diff : compObs (zeroModeCoordFull L n α) gDiff =
        compObs (zeroModeCoordFull L n α) coordY2Obs - compObs (zeroModeCoordZ L n α) g_Z := by
      ext U; rfl
    have hsub_eq : softObs E (zeroModeCoordFull L n α) gDiff =
        f_Y - softObs E (zeroModeCoordZ L n α) g_Z := by
      unfold softObs
      rw [hcomp_diff]
      have hmul : E.ψ0 * (compObs (zeroModeCoordFull L n α) coordY2Obs -
            compObs (zeroModeCoordZ L n α) g_Z) =
          E.ψ0 * compObs (zeroModeCoordFull L n α) coordY2Obs -
            E.ψ0 * compObs (zeroModeCoordZ L n α) g_Z := by
        ext U; change E.ψ0 U * (_ - _) = E.ψ0 U * _ - E.ψ0 U * _; ring
      rw [hmul, l2Inner_sub_right]
      ext U
      change E.ψ0 U * coordY2Obs (zeroModeFull n α U) - E.ψ0 U * g_Z (zeroModeZ n α U) -
          (l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) coordY2Obs) -
            l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordZ L n α) g_Z)) * E.ψ0 U =
        (E.ψ0 U * coordY2Obs (zeroModeFull n α U) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordFull L n α) coordY2Obs) * E.ψ0 U) -
        (E.ψ0 U * g_Z (zeroModeZ n α U) -
          l2Inner μL E.ψ0 (E.ψ0 * compObs (zeroModeCoordZ L n α) g_Z) * E.ψ0 U)
      ring
    rw [hsub_eq, hsum]
    ext U
    change (softObs E (zeroModeCoordZ L n α) g_Z U + h_Y U) -
        softObs E (zeroModeCoordZ L n α) g_Z U = h_Y U
    ring
  refine ⟨h_Y, hh_hardZ, hh_softFull, ?_⟩
  have hnn : 0 ≤ l2NormSq μL h_Y := l2NormSq_nonneg μL h_Y
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    -- `l2NormSq μL h_Y = 0` implies `h_Y = 0` `μL`-a.e.
    have hae_sq : (fun U => (h_Y U) ^ 2) =ᵐ[μL] (fun _ => (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (h_Y U))
        ((h_Y.pow 2).integrable μL)).mp hzero.symm
    have hae_zero : ∀ᵐ U ∂μL, h_Y U = 0 := by
      filter_upwards [hae_sq] with U hU
      exact sq_eq_zero_iff.mp hU
    -- Express `h_Y U = E.ψ0 U * (coordY2Obs (zeroModeFull n α U) - g_Z (zeroModeZ n α U) - c)`.
    set c : ℝ :=
      doobMean E (compObs (zeroModeCoordFull L n α) coordY2Obs) -
        doobMean E (compObs (zeroModeCoordZ L n α) g_Z)
    have hpt : ∀ U, h_Y U =
        E.ψ0 U * (coordY2Obs (zeroModeFull n α U) - g_Z (zeroModeZ n α U) - c) := fun U => by
      have h1 := congrArg (fun k : BoundedMeasurableObs Cfg => k U) hsum
      have h2 : h_Y U = f_Y U - softObs E (zeroModeCoordZ L n α) g_Z U := by
        change f_Y U = softObs E (zeroModeCoordZ L n α) g_Z U + h_Y U at h1
        linarith
      rw [h2]
      have hf_eq := congrArg (fun k : BoundedMeasurableObs Cfg => k U)
        (softObs_eq_psi0_mul_centered E (zeroModeCoordFull L n α) coordY2Obs)
      have hg_eq := congrArg (fun k : BoundedMeasurableObs Cfg => k U)
        (softObs_eq_psi0_mul_centered E (zeroModeCoordZ L n α) g_Z)
      rw [hf_eq, hg_eq]
      change E.ψ0 U * (coordY2Obs (zeroModeFull n α U) -
          doobMean E (compObs (zeroModeCoordFull L n α) coordY2Obs) * 1) -
        E.ψ0 U * (g_Z (zeroModeZ n α U) -
          doobMean E (compObs (zeroModeCoordZ L n α) g_Z) * 1) = _
      ring
    have hae_eq : ∀ᵐ U ∂μL, coordY2Obs (zeroModeFull n α U) = g_Z (zeroModeZ n α U) + c := by
      filter_upwards [hae_zero] with U hU
      rw [hpt U] at hU
      have hdiff : coordY2Obs (zeroModeFull n α U) - g_Z (zeroModeZ n α U) - c = 0 :=
        (mul_eq_zero.mp hU).resolve_left (E.ψ0_pos U).ne'
      linarith
    -- Pull back the `μL`-a.e. identity along the `μL`-preserving axis-1 reflection `refl1Cfg`.
    have hae_refl : ∀ᵐ U ∂μL,
        coordY2Obs (zeroModeFull n α (refl1Cfg U)) = g_Z (zeroModeZ n α (refl1Cfg U)) + c :=
      measurePreserving_refl1Cfg.quasiMeasurePreserving.ae hae_eq
    have hae_same : ∀ᵐ U ∂μL,
        coordY2Obs (zeroModeFull n α (refl1Cfg U)) = coordY2Obs (zeroModeFull n α U) := by
      filter_upwards [hae_eq, hae_refl] with U hU hUr
      rw [hUr, zeroModeZ_refl1Cfg, ← hU]
    -- Contradiction: `{U | coordY2Obs (zeroModeFull n α (refl1Cfg U)) ≠ coordY2Obs (zeroModeFull n α U)}`
    -- is open and nonempty (contains `orientPlus`), hence has positive `sliceHaar` measure.
    set U_sep : Set Cfg :=
      {U | coordY2Obs (zeroModeFull n α (refl1Cfg U)) ≠ coordY2Obs (zeroModeFull n α U)}
    have hU_open : IsOpen U_sep :=
      isOpen_ne_fun
        ((continuous_coordY2Obs.comp (continuous_zeroModeFull n α)).comp continuous_refl1Cfg)
        (continuous_coordY2Obs.comp (continuous_zeroModeFull n α))
    have hU_ne : U_sep.Nonempty := by
      refine ⟨flatConst (L := L) (abelianToron L orientPlus), ?_⟩
      change coordY2Obs (zeroModeFull n α (refl1Cfg (flatConst (L := L) (abelianToron L orientPlus)))) ≠
        coordY2Obs (zeroModeFull n α (flatConst (L := L) (abelianToron L orientPlus)))
      rw [refl1Cfg_orientPlus]
      obtain ⟨_, hYplus, hYminus⟩ := orientation_separated (L := L) n α
      change max (-1 : ℝ) (min (1 : ℝ) (zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2)) ≠
        max (-1 : ℝ) (min (1 : ℝ) (zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2))
      rw [hYplus, hYminus]
      norm_num
    have hpos : 0 < μL U_sep := hU_open.measure_pos μL hU_ne
    have hzero_set : μL U_sep = 0 := by
      rwa [ae_iff] at hae_same
    exact hpos.ne' hzero_set

end DiscardedOrientationModes

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms probVar_indicator_eq
#print axioms pushforwardVar_indicator_eq
#print axioms wilson_pushforward_transverseBand_pos
#print axioms wilson_pushforward_transverseBand_compl_pos
#print axioms pushforwardVar_transverseBandInd_pos
#print axioms pushforwardVar_transverseBandInd_pos_n0
#print axioms coarseDirichlet2M_indicator_eq_exit_prob
#print axioms transverseBand_ratio_oneBox_lb
#print axioms transverseBand_ratio_strongCoupling_lb
#print axioms thickened_c_hi1_lower_bound
#print axioms compact_tube_thickening_fails_domination
#print axioms compact_tube_thickening_fails_domination_n0
#print axioms exit_prob_necessary_for_zeroModeH2
#print axioms softSpaceZ_subset_softSpace_full
#print axioms hardSpace_full_subset_hardSpaceZ
#print axioms zeroModeZ_refl1Cfg
#print axioms discarded_Y_mode_nontrivial_in_hardSpaceZ

end MathIR.YM.R2ZeroModeH2TransverseBandBridge
