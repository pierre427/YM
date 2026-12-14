/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Prescribed Geometric Transverse-Band Noncollapse on the 3D Spatial-Gibbs Joint Reference

Lean 4.32.0 / MathIR (`scope: exploratory_research`).

## What This Module Establishes

For the actual 3D spatial-Gibbs pushforward reference measure
`jointRefMeasure L β n α := (spatialGibbsMeasure (spatialTorus3D L) β).map (zeroModeFull n α)`
(from `SU2SpatialGibbsJointReferenceBridge`) and the **prescribed geometric transverse band**
`transverseBandSet δ := {p | δ ≤ |toronDefect 0 p|}` (from `R2ZeroModeH2TransverseBandBridge`):

1. **Direct finite-scale strict positivity of both band masses & reference variance:**
   - `spatialGibbsMeasure_open_pos`: every nonempty open set in `SpatialConfig (spatialTorus3D L)`
     has strictly positive `spatialGibbsMeasure` mass directly (without needing a Wilson
     eigenpair or measure sandwich).
   - `jointRef_transverseBand_pos`: for every `L ≥ 1`, `β : ℝ`, `n : ℕ`, `α : ℝ`, and
     `δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|` (in particular every `δ < 1/16`
     at `n = 0`, and every `0 < δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`
     for ALL `n : ℕ, α ∈ [0, 1]` via `toronDefect_nonAbelianSlice_neg`),
     `0 < jointRefMeasure L β n α (transverseBandSet δ)`.
   - `jointRef_transverseBand_compl_pos`: for every `0 < δ`,
     `0 < jointRefMeasure L β n α (transverseBandSet δ)ᶜ` (witnessed by `flatConst (abelianToron L 0)`).
   - `jointRef_transverseBand_toReal_mem_Ioo`, `probVar_jointRef_transverseBandInd_pos`, and
     `exists_transverseBand_noncollapse_jointRef`: finite-scale non-vanishing of both masses
     and reference variance on the prescribed geometric band `transverseBandSet δ`.

2. **Explicit inadequacy of moving arbitrary medians (`moving_median_inadequate_counterexample`):**
   - Constructs an explicit sequence of probability measures `ν_k` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`
     with exact `(1/2, 1/2)` moving-band Bernoulli variance `1/4` at every `k : ℕ`, while
     concentrating completely on `toronVariety` (`∀ δ > 0, ∀ᶠ k in atTop, ν_k (transverseBandSet δ) = 0`).
   - Formalizes why moving arbitrary medians cannot certify geometric transverse noncollapse.

3. **Exact nonnegative Wilson action deficit, exact `O(1/L)` action cost on `nonAbelianSlice L`,
   and precise localization of the `β, L` obstruction:**
   - Defines `spatialActionDeficit S U := ∑ p : S.Plaq, (1 - halfReTr (plaqHolonomy S U p)) ≥ 0`
     and the deficit partition functional `deficitPartition S β A := ∫ U in A, exp(-β · spatialActionDeficit S U) dμ_slice`.
   - Proves the exact normalized ratio identity
     `jointRefMeasure L β n α B = ENNReal.ofReal (deficitPartition (spatialTorus3D L) β (Z⁻¹' B) / deficitPartition (spatialTorus3D L) β Set.univ)`
     and the local action-deficit lower bound for `β ≥ 0`:
     `exp(-β · D_max) * (sliceHaar S U_sub).toReal / deficitPartition S β Set.univ ≤ (spatialGibbsMeasure S β A).toReal`
     (and dropping `deficitPartition S β Set.univ ≤ 1`:
     `exp(-β · D_max) * (sliceHaar S U_sub).toReal ≤ (spatialGibbsMeasure S β A).toReal`).
   - Proves the **exact action deficit of `nonAbelianSlice L`**:
     `spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) = 2 * (L : ℝ)^3 * Real.sin (Real.pi / (4 * L))^4`
     and `spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) ≤ 2 * (Real.pi / 4)^4 / (L : ℝ)`
     (whereas `spatialActionDeficit (spatialTorus3D L) (flatConst (abelianToron L φ)) = 0`).
   - If `β = O(log L)`, the action penalty at the single witness is `O(β/L)`.
     A cutoff-uniform lower bound still requires control of the deficit across a neighborhood,
     its Haar mass, and the ratio to the full deficit partition function.
   - Isolates the exact first needed 3D spatial-Gibbs bound as the named open interface
     `PrescribedTransverseBandUniformGibbsRatio` (`p_lo ≤ deficitPartition(Z⁻¹' B) / deficitPartition(univ)`
     and `p_hi ≤ deficitPartition(Z⁻¹' Bᶜ) / deficitPartition(univ)`).

## What This Module Does NOT Establish

- The ratio structure is pointwise. Uniform noncollapse requires one positive pair of mass
  bounds along the whole cutoff family. The module proves no partition asymptotic.
- It does **not** touch canonical-chain's lower comparator or Wave 7's gap-plane test.
- It does **not** verify any `mlx2` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2SpatialGibbsJointReferenceBridge
import MathIR.YM.R2ZeroModeH2TransverseBandBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.SU2JointRefTransverseBand

open MeasureTheory Filter Topology
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
open MathIR.YM.R2ZeroModeH2TransverseBandBridge
open MathIR.YM.SU2SpatialGibbsJointReference
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

-- ============================================================================
-- Section 1: Direct Finite-Scale Strict Positivity on `transverseBandSet δ`
-- ============================================================================

section FiniteScalePositivity

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Every nonempty open set in `SpatialConfig S` has strictly positive `spatialGibbsMeasure S β`
    mass directly from full open-set support of `sliceHaar S` and the uniform lower bound
    `exp(-2 |β| |P|) ≤ spatialGibbsDensity S β U`. -/
lemma spatialGibbsMeasure_open_pos (S : SpatialSlice) (β : ℝ)
    {U_open : Set (SpatialConfig S)} (hopen : IsOpen U_open) (hne : U_open.Nonempty) :
    0 < spatialGibbsMeasure S β U_open := by
  have hHaar_pos : 0 < sliceHaar S U_open := hopen.measure_pos (sliceHaar S) hne
  set c_lo : ℝ := Real.exp (-2 * |β| * (Fintype.card S.Plaq : ℝ))
  have hc_pos : 0 < ENNReal.ofReal c_lo := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hge : ENNReal.ofReal c_lo * sliceHaar S U_open ≤ spatialGibbsMeasure S β U_open := by
    rw [spatialGibbsMeasure, withDensity_apply _ hopen.measurableSet]
    calc
      ENNReal.ofReal c_lo * sliceHaar S U_open
          = ∫⁻ _U in U_open, ENNReal.ofReal c_lo ∂(sliceHaar S) := by
              rw [setLIntegral_const]
      _ ≤ ∫⁻ U in U_open, ENNReal.ofReal (spatialGibbsDensity S β U) ∂(sliceHaar S) :=
            setLIntegral_mono' hopen.measurableSet fun U _ =>
              ENNReal.ofReal_le_ofReal (spatialGibbsDensity_bounds S β U).1
  exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hHaar_pos.ne') hge

/-- Strictly positive `jointRefMeasure L β n α` mass on the prescribed geometric transverse band
    `transverseBandSet δ` whenever `δ < |toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))|`. -/
theorem jointRef_transverseBand_pos (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    0 < jointRefMeasure L β n α (transverseBandSet δ) := by
  rw [jointRefMeasure, Measure.map_apply (measurable_zeroModeFull n α)
    (measurableSet_transverseBandSet δ)]
  set U_in : Set (SpatialConfig (spatialTorus3D L)) :=
    {U | δ < |toronDefect 0 (zeroModeFull n α U)|}
  have hopen : IsOpen U_in :=
    isOpen_Ioi.preimage (continuous_abs.comp ((continuous_toronDefect 0).comp
      (continuous_zeroModeFull n α)))
  have hne : U_in.Nonempty := ⟨nonAbelianSlice L, hδ_lt⟩
  have hsub : U_in ⊆ zeroModeFull n α ⁻¹' transverseBandSet δ :=
    fun U (hU : δ < |toronDefect 0 (zeroModeFull n α U)|) => le_of_lt hU
  exact lt_of_lt_of_le (spatialGibbsMeasure_open_pos (spatialTorus3D L) β hopen hne)
    (measure_mono hsub)

/-- Strictly positive `jointRefMeasure L β n α` mass on `(transverseBandSet δ)ᶜ` for every `0 < δ`,
    witnessed by the flat abelian toron `flatConst (abelianToron L 0)`. -/
theorem jointRef_transverseBand_compl_pos (n : ℕ) (α : ℝ) {δ : ℝ} (hδ_pos : 0 < δ) :
    0 < jointRefMeasure L β n α (transverseBandSet δ)ᶜ := by
  rw [jointRefMeasure, Measure.map_apply (measurable_zeroModeFull n α)
    (measurableSet_transverseBandSet δ).compl]
  set U_out : Set (SpatialConfig (spatialTorus3D L)) :=
    {U | |toronDefect 0 (zeroModeFull n α U)| < δ}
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
  exact lt_of_lt_of_le (spatialGibbsMeasure_open_pos (spatialTorus3D L) β hopen hne)
    (measure_mono hsub)

/-- Strict `(0, 1)` probability bounds for `jointRefMeasure L β n α (transverseBandSet δ)`. -/
theorem jointRef_transverseBand_toReal_mem_Ioo (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    0 < (jointRefMeasure L β n α).real (transverseBandSet δ) ∧
      (jointRefMeasure L β n α).real (transverseBandSet δ) < 1 := by
  set ν := jointRefMeasure L β n α
  have hpos := jointRef_transverseBand_pos (L := L) (β := β) n α hδ_lt
  have hcpos := jointRef_transverseBand_compl_pos (L := L) (β := β) n α hδ_pos
  have hB := measurableSet_transverseBandSet δ
  refine ⟨ENNReal.toReal_pos hpos.ne' (measure_ne_top ν _), ?_⟩
  have hcompl : ν.real (transverseBandSet δ)ᶜ = 1 - ν.real (transverseBandSet δ) :=
    probReal_compl_eq_one_sub hB
  have hc_real : 0 < ν.real (transverseBandSet δ)ᶜ :=
    ENNReal.toReal_pos hcpos.ne' (measure_ne_top ν _)
  linarith

/-- Strict finite-scale non-vanishing of `probVar (jointRefMeasure L β n α) (transverseBandInd δ)`
    (and equivalently of `jointRefRefreshDirichlet L β n α (transverseBandInd δ)`). -/
theorem probVar_jointRef_transverseBandInd_pos (n : ℕ) (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|) :
    0 < probVar (jointRefMeasure L β n α) (transverseBandInd δ) := by
  rw [transverseBandInd, probVar_indicator_eq]
  obtain ⟨hp0, hp1⟩ := jointRef_transverseBand_toReal_mem_Ioo (L := L) (β := β) n α hδ_pos hδ_lt
  exact mul_pos hp0 (sub_pos.mpr hp1)

/-- At `n = 0`, strict positivity holds for EVERY fixed `δ ∈ (0, 1 / 16)`, EVERY `L ≥ 1`,
    EVERY `β : ℝ`, and EVERY `α : ℝ`. -/
theorem probVar_jointRef_transverseBandInd_pos_n0 (α : ℝ) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 16) :
    0 < probVar (jointRefMeasure L β 0 α) (transverseBandInd δ) := by
  refine probVar_jointRef_transverseBandInd_pos (L := L) (β := β) 0 α hδ_pos ?_
  rw [toronDefect_nonAbelianSlice_n0, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  exact hδ_lt

/-- For EVERY `n : ℕ` and EVERY `α ∈ [0, 1]`, there exists a strictly positive threshold `δ > 0`
    (namely `|toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))| / 2`) on which
    `jointRefMeasure L β n α` satisfies `JointRefMedianBandNoncollapse` on `transverseBandSet δ`. -/
theorem exists_transverseBand_noncollapse_jointRef (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ p_lo p_hi : ℝ, 0 < δ ∧
      JointRefMedianBandNoncollapse L β n α (transverseBandSet δ) p_lo p_hi := by
  have hneg := toronDefect_nonAbelianSlice_neg (L := L) n hα
  set d : ℝ := |toronDefect 0 (zeroModeFull (L := L) n α (nonAbelianSlice L))|
  have hd_pos : 0 < d := abs_pos.mpr hneg.ne
  set δ : ℝ := d / 2
  have hδ_pos : 0 < δ := half_pos hd_pos
  have hδ_lt : δ < d := half_lt_self hd_pos
  obtain ⟨hp0, hp1⟩ := jointRef_transverseBand_toReal_mem_Ioo (L := L) (β := β) n α hδ_pos hδ_lt
  have hB := measurableSet_transverseBandSet δ
  refine ⟨δ, (jointRefMeasure L β n α).real (transverseBandSet δ),
    (jointRefMeasure L β n α).real (transverseBandSet δ)ᶜ, hδ_pos, hB, hp0, ?_, le_rfl, le_rfl⟩
  rw [probReal_compl_eq_one_sub hB]
  linarith

end FiniteScalePositivity

-- ============================================================================
-- Section 2: Moving Arbitrary Medians Are Inadequate (Explicit Counterexample)
-- ============================================================================

section MovingMedianCounterexample

/-- Explicit two-point probability measure `ν_k = ½ δ_{p₀} + ½ δ_{q_k}` on
    `(Fin 3 → ℝ) × (Fin 3 → ℝ)` where `p₀ = (0, 0)` lies on `toronVariety` (`toronDefect 0 p₀ = 0`)
    and `q_k = (0, fun _ => 1 / (k + 1))` satisfies `|toronDefect 0 q_k| = 1 / (k + 1)² → 0`. -/
def concentratingTwoPointMeasure (k : ℕ) : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac ((fun _ => (0 : ℝ)), (fun _ => (0 : ℝ))) +
  (ENNReal.ofReal (1 / 2 : ℝ)) • Measure.dirac ((fun _ => (0 : ℝ)), (fun _ => (1 : ℝ) / ((k : ℝ) + 1)))

instance isProbabilityMeasure_concentratingTwoPointMeasure (k : ℕ) :
    IsProbabilityMeasure (concentratingTwoPointMeasure k) := by
  constructor
  unfold concentratingTwoPointMeasure
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
    mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Inadequacy of Moving Arbitrary Medians:**
    For every `k : ℕ`, `concentratingTwoPointMeasure k` has exact `(1/2, 1/2)` Bernoulli variance
    `1 / 4` on the moving singleton band `B_k = {(0, fun _ => 1 / (k + 1))}`, yet concentrates
    completely on `toronVariety`: for every fixed `δ > 0`, `ν_k (transverseBandSet δ) = 0` for
    all sufficiently large `k`. -/
theorem moving_median_inadequate_counterexample :
    (∀ k : ℕ,
      let B_k : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
        {((fun _ => (0 : ℝ)), (fun _ => (1 : ℝ) / ((k : ℝ) + 1)))}
      MeasurableSet B_k ∧
      (concentratingTwoPointMeasure k).real B_k = 1 / 2 ∧
      (concentratingTwoPointMeasure k).real B_kᶜ = 1 / 2 ∧
      probVar (concentratingTwoPointMeasure k) (indicatorObs B_k (measurableSet_singleton _)) = 1 / 4) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      concentratingTwoPointMeasure k (transverseBandSet δ) = 0) := by
  constructor
  · intro k
    set p0 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := ((fun _ => (0 : ℝ)), (fun _ => (0 : ℝ)))
    set qk : (Fin 3 → ℝ) × (Fin 3 → ℝ) := ((fun _ => (0 : ℝ)), (fun _ => (1 : ℝ) / ((k : ℝ) + 1)))
    set Bk : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := {qk}
    have hBk : MeasurableSet Bk := measurableSet_singleton qk
    have hne : p0 ≠ qk := by
      intro heq
      have h0 : (0 : ℝ) = (1 : ℝ) / ((k : ℝ) + 1) :=
        congrFun (congrArg Prod.snd heq) 0
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      linarith
    have hmass : concentratingTwoPointMeasure k Bk = ENNReal.ofReal (1 / 2 : ℝ) := by
      unfold concentratingTwoPointMeasure
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hBk, Measure.dirac_apply' _ hBk]
      have hp0_not : ((fun _ : Fin 3 => (0 : ℝ)), (fun _ : Fin 3 => (0 : ℝ))) ∉ Bk := hne
      have hqk_in : ((fun _ : Fin 3 => (0 : ℝ)), (fun _ : Fin 3 => (1 : ℝ) / ((k : ℝ) + 1))) ∈ Bk :=
        Set.mem_singleton qk
      rw [Set.indicator_of_notMem hp0_not, Set.indicator_of_mem hqk_in]
      simp
    have hreal : (concentratingTwoPointMeasure k).real Bk = 1 / 2 := by
      rw [Measure.real, hmass, ENNReal.toReal_ofReal (by norm_num)]
    have hcreal : (concentratingTwoPointMeasure k).real Bkᶜ = 1 / 2 := by
      rw [probReal_compl_eq_one_sub hBk, hreal]; norm_num
    refine ⟨hBk, hreal, hcreal, ?_⟩
    rw [probVar_indicator_eq (concentratingTwoPointMeasure k) Bk hBk]
    change (concentratingTwoPointMeasure k).real Bk *
      (1 - (concentratingTwoPointMeasure k).real Bk) = 1 / 4
    rw [hreal]
    norm_num
  · intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.sqrt δ)
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    set p0 : (Fin 3 → ℝ) × (Fin 3 → ℝ) := ((fun _ => (0 : ℝ)), (fun _ => (0 : ℝ)))
    set qk : (Fin 3 → ℝ) × (Fin 3 → ℝ) := ((fun _ => (0 : ℝ)), (fun _ => (1 : ℝ) / ((k : ℝ) + 1)))
    have hp0_not : p0 ∉ transverseBandSet δ := by
      change ¬ (δ ≤ |toronDefect 0 p0|)
      have h0 : toronDefect 0 p0 = 0 := by unfold toronDefect p0; ring
      rw [h0, abs_zero]
      linarith
    have hqk_not : qk ∉ transverseBandSet δ := by
      change ¬ (δ ≤ |toronDefect 0 qk|)
      have hq : toronDefect 0 qk = (1 / ((k : ℝ) + 1)) ^ 2 := by
        unfold toronDefect qk; ring
      rw [hq, abs_of_nonneg (sq_nonneg _)]
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      have hk1 : 1 / Real.sqrt δ < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hinv : 1 / ((k : ℝ) + 1) < Real.sqrt δ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        rw [div_lt_iff₀ hsqrt_pos] at hk1
        linarith
      have hsq : (1 / ((k : ℝ) + 1)) ^ 2 < (Real.sqrt δ) ^ 2 :=
        sq_lt_sq' (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]) hinv
      rw [Real.sq_sqrt hδ.le] at hsq
      linarith
    unfold concentratingTwoPointMeasure
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ (measurableSet_transverseBandSet δ),
      Measure.dirac_apply' _ (measurableSet_transverseBandSet δ),
      Set.indicator_of_notMem hp0_not, Set.indicator_of_notMem hqk_not]
    simp

end MovingMedianCounterexample

-- ============================================================================
-- Section 3: Exact Action Deficit, Exact `O(1/L)` Cost on `nonAbelianSlice L`,
--            and Localization of the `β, L` Obstruction
-- ============================================================================

section ActionDeficitAndScaling

/-- Exact nonnegative spatial Wilson action deficit:
    `D(U) = ∑_{p ∈ S.Plaq} (1 - halfReTr(U_p)) = |S.Plaq| - spatialWilsonAction S U ≥ 0`. -/
def spatialActionDeficit (S : SpatialSlice) (U : SpatialConfig S) : ℝ :=
  ∑ p : S.Plaq, (1 - halfReTr (plaqHolonomy S U p))

lemma spatialActionDeficit_eq_card_sub (S : SpatialSlice) (U : SpatialConfig S) :
    spatialActionDeficit S U = (Fintype.card S.Plaq : ℝ) - spatialWilsonAction S U := by
  unfold spatialActionDeficit spatialWilsonAction
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma spatialActionDeficit_nonneg (S : SpatialSlice) (U : SpatialConfig S) :
    0 ≤ spatialActionDeficit S U := by
  unfold spatialActionDeficit
  refine Finset.sum_nonneg fun p _ => ?_
  obtain ⟨h11, _, hnorm⟩ := su2Mat_entries (plaqHolonomy S U p)
  have htr : halfReTr (plaqHolonomy S U p) = ((plaqHolonomy S U p).val 0 0).re := by
    unfold halfReTr
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h11]
    simp [Complex.add_re]
  rw [htr]
  nlinarith [sq_nonneg ((plaqHolonomy S U p).val 0 0).im,
    sq_nonneg ((plaqHolonomy S U p).val 0 1).re,
    sq_nonneg ((plaqHolonomy S U p).val 0 1).im]

lemma continuous_spatialActionDeficit (S : SpatialSlice) :
    Continuous (spatialActionDeficit S) := by
  have heq : spatialActionDeficit S = fun U => (Fintype.card S.Plaq : ℝ) - spatialWilsonAction S U :=
    funext (spatialActionDeficit_eq_card_sub S)
  rw [heq]
  exact continuous_const.sub (continuous_spatialWilsonAction S)

/-- Deficit Boltzmann weight `exp(-β · spatialActionDeficit S U)`. -/
def deficitWeight (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S) : ℝ :=
  Real.exp (-β * spatialActionDeficit S U)

lemma deficitWeight_eq_mul_weight (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S) :
    deficitWeight S β U =
      Real.exp (-β * (Fintype.card S.Plaq : ℝ)) * spatialGibbsWeight S β U := by
  unfold deficitWeight spatialGibbsWeight
  rw [spatialActionDeficit_eq_card_sub, ← Real.exp_add]
  congr 1
  ring

lemma deficitWeight_pos (S : SpatialSlice) (β : ℝ) (U : SpatialConfig S) :
    0 < deficitWeight S β U :=
  Real.exp_pos _

lemma deficitWeight_le_one (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (U : SpatialConfig S) :
    deficitWeight S β U ≤ 1 := by
  unfold deficitWeight
  rw [Real.exp_le_one_iff]
  have hD := spatialActionDeficit_nonneg S U
  nlinarith

lemma integrable_deficitWeight (S : SpatialSlice) (β : ℝ) :
    Integrable (deficitWeight S β) (sliceHaar S) := by
  have heq : deficitWeight S β =
      fun U => Real.exp (-β * (Fintype.card S.Plaq : ℝ)) * spatialGibbsWeight S β U :=
    funext (deficitWeight_eq_mul_weight S β)
  rw [heq]
  exact (integrable_spatialGibbsWeight S β).const_mul _

/-- Restricted deficit partition functional `Z_def(S, β, A) = ∫_A exp(-β D(U)) dμ_slice`. -/
def deficitPartition (S : SpatialSlice) (β : ℝ) (A : Set (SpatialConfig S)) : ℝ :=
  ∫ U in A, deficitWeight S β U ∂(sliceHaar S)

lemma deficitPartition_univ_eq (S : SpatialSlice) (β : ℝ) :
    deficitPartition S β Set.univ =
      Real.exp (-β * (Fintype.card S.Plaq : ℝ)) * spatialGibbsZ S β := by
  unfold deficitPartition spatialGibbsZ
  rw [setIntegral_univ]
  have heq : deficitWeight S β =
      fun U => Real.exp (-β * (Fintype.card S.Plaq : ℝ)) * spatialGibbsWeight S β U :=
    funext (deficitWeight_eq_mul_weight S β)
  rw [heq, integral_const_mul]

lemma deficitPartition_univ_pos (S : SpatialSlice) (β : ℝ) :
    0 < deficitPartition S β Set.univ := by
  rw [deficitPartition_univ_eq]
  exact mul_pos (Real.exp_pos _) (spatialGibbsZ_pos S β)

lemma deficitPartition_univ_le_one (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) :
    deficitPartition S β Set.univ ≤ 1 := by
  unfold deficitPartition
  rw [setIntegral_univ]
  calc
    ∫ U, deficitWeight S β U ∂(sliceHaar S)
        ≤ ∫ _U, (1 : ℝ) ∂(sliceHaar S) :=
          integral_mono (integrable_deficitWeight S β) (integrable_const _)
            (deficitWeight_le_one S hβ)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- **Exact Deficit-Partition Ratio Formula for `spatialGibbsMeasure S β`:**
    For every measurable set `A ⊆ SpatialConfig S`,
    `(spatialGibbsMeasure S β).real A = deficitPartition S β A / deficitPartition S β Set.univ`. -/
theorem spatialGibbsMeasure_real_eq_deficitPartition_ratio (S : SpatialSlice) (β : ℝ)
    {A : Set (SpatialConfig S)} (hA : MeasurableSet A) :
    (spatialGibbsMeasure S β).real A =
      deficitPartition S β A / deficitPartition S β Set.univ := by
  rw [Measure.real, spatialGibbsMeasure, withDensity_apply _ hA]
  have hInt := (integrable_spatialGibbsDensity S β).integrableOn (s := A)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun U => (spatialGibbsDensity_pos S β U).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun U _ => (spatialGibbsDensity_pos S β U).le)]
  rw [deficitPartition_univ_eq]
  unfold deficitPartition
  have heq : (fun U => deficitWeight S β U) =
      fun U => Real.exp (-β * (Fintype.card S.Plaq : ℝ)) * spatialGibbsWeight S β U :=
    funext (deficitWeight_eq_mul_weight S β)
  rw [heq, integral_const_mul]
  have hexp : Real.exp (-β * (Fintype.card S.Plaq : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_div_mul_left _ _ hexp]
  unfold spatialGibbsDensity
  rw [integral_div]

/-- **Sharp Action-Deficit Lower Bound on `spatialGibbsMeasure S β` (`β ≥ 0`):**
    If `U_sub ⊆ A` is measurable and `∀ U ∈ U_sub, spatialActionDeficit S U ≤ D_max`, then
    `exp(-β · D_max) * (sliceHaar S).real U_sub / deficitPartition S β Set.univ ≤ (spatialGibbsMeasure S β).real A`
    and in particular (since `deficitPartition S β Set.univ ≤ 1` for `β ≥ 0`)
    `exp(-β · D_max) * (sliceHaar S).real U_sub ≤ (spatialGibbsMeasure S β).real A`. -/
theorem spatialGibbsMeasure_real_ge_exp_deficit_mul_haar (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    {A U_sub : Set (SpatialConfig S)} (hA : MeasurableSet A) (hU : MeasurableSet U_sub)
    (hsub : U_sub ⊆ A) {D_max : ℝ} (hD : ∀ U ∈ U_sub, spatialActionDeficit S U ≤ D_max) :
    Real.exp (-β * D_max) * (sliceHaar S).real U_sub / deficitPartition S β Set.univ ≤
      (spatialGibbsMeasure S β).real A ∧
    Real.exp (-β * D_max) * (sliceHaar S).real U_sub ≤
      (spatialGibbsMeasure S β).real A := by
  rw [spatialGibbsMeasure_real_eq_deficitPartition_ratio S β hA]
  have hZpos := deficitPartition_univ_pos S β
  have hZle := deficitPartition_univ_le_one S hβ
  have hnum : Real.exp (-β * D_max) * (sliceHaar S).real U_sub ≤ deficitPartition S β A := by
    calc
      Real.exp (-β * D_max) * (sliceHaar S).real U_sub
          = ∫ _U in U_sub, Real.exp (-β * D_max) ∂(sliceHaar S) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ U in U_sub, deficitWeight S β U ∂(sliceHaar S) := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              (integrable_deficitWeight S β).integrableOn hU fun U hUmem => ?_
            unfold deficitWeight
            exact Real.exp_le_exp.mpr (by nlinarith [hD U hUmem])
      _ ≤ ∫ U in A, deficitWeight S β U ∂(sliceHaar S) :=
            setIntegral_mono_set (integrable_deficitWeight S β).integrableOn
              (Eventually.of_forall fun U => (deficitWeight_pos S β U).le)
              (Eventually.of_forall hsub)
  have h1 : Real.exp (-β * D_max) * (sliceHaar S).real U_sub / deficitPartition S β Set.univ ≤
      deficitPartition S β A / deficitPartition S β Set.univ :=
    div_le_div_of_nonneg_right hnum hZpos.le
  refine ⟨h1, le_trans ?_ h1⟩
  have hnn : 0 ≤ Real.exp (-β * D_max) * (sliceHaar S).real U_sub :=
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  exact le_div_iff₀ hZpos |>.mpr (mul_le_of_le_one_right hnn hZle)

/-- **Exact Zero Action Deficit on Every Flat Abelian Toron:**
    `spatialActionDeficit (spatialTorus3D L) (flatConst (abelianToron L φ)) = 0`. -/
theorem spatialActionDeficit_abelianToron_eq_zero {L : ℕ} [NeZero L] (φ : Fin 3 → ℝ) :
    spatialActionDeficit (spatialTorus3D L) (flatConst (L := L) (abelianToron L φ)) = 0 := by
  unfold spatialActionDeficit
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases p with ⟨x, d⟩
  have hhol : plaqHolonomy (spatialTorus3D L) (flatConst (L := L) (abelianToron L φ)) (x, d) = 1 := by
    unfold plaqHolonomy flatConst abelianToron
    fin_cases d <;>
    · dsimp only [spatialTorus3D]
      rw [su2Torus_comm, mul_inv_cancel_right, mul_inv_cancel]
  rw [hhol]
  have h1 : halfReTr (1 : SU2Mat) = 1 := by
    unfold halfReTr
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    simp [Matrix.trace]
  rw [h1, sub_self]

/-- Commutator trace identity for orthogonal SU(2) rotations `su2RotX θ` and `su2RotY θ`:
    `1 - halfReTr (su2RotX θ * su2RotY θ * (su2RotX θ)⁻¹ * (su2RotY θ)⁻¹) = 2 * (Real.sin θ) ^ 4`. -/
private lemma one_sub_halfReTr_comm_rotX_rotY (θ : ℝ) :
    1 - halfReTr (su2RotX θ * su2RotY θ * (su2RotX θ)⁻¹ * (su2RotY θ)⁻¹) =
      2 * (Real.sin θ) ^ 4 := by
  have hmul : (su2RotX θ * su2RotY θ * (su2RotX θ)⁻¹ * (su2RotY θ)⁻¹).val =
      (su2RotX θ).val * (su2RotY θ).val * star (su2RotX θ).val * star (su2RotY θ).val := rfl
  unfold halfReTr
  rw [hmul, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply]
  change 1 - ((matX (Real.cos θ) (Real.sin θ) * matY (Real.cos θ) (Real.sin θ) *
      star (matX (Real.cos θ) (Real.sin θ)) * star (matY (Real.cos θ) (Real.sin θ))) 0 0 +
    (matX (Real.cos θ) (Real.sin θ) * matY (Real.cos θ) (Real.sin θ) *
      star (matX (Real.cos θ) (Real.sin θ)) * star (matY (Real.cos θ) (Real.sin θ))) 1 1).re / 2 =
    2 * (Real.sin θ) ^ 4
  have hcs2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hcs4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2) ^ 2 := by
    calc Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin θ ^ 2) ^ 2 := by rw [hcs2]
  generalize Real.cos θ = c at hcs2 hcs4 ⊢
  generalize Real.sin θ = s at hcs2 hcs4 ⊢
  simp [matX, matY, Matrix.mul_apply, Matrix.star_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring_nf
  rw [hcs4, hcs2]
  ring

/-- **Exact Action Deficit of `nonAbelianSlice L`:**
    All `(0, 1)` and `(2, 0)` plaquettes have zero deficit; all `L³` plaquettes in the `(1, 2)`
    plane have deficit `2 * sin(π / (4 L))⁴`, giving
    `spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) = 2 * L³ * sin(π / (4 L))⁴`. -/
theorem spatialActionDeficit_nonAbelianSlice_eq (L : ℕ) [NeZero L] :
    spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) =
      2 * (L : ℝ) ^ 3 * (Real.sin (Real.pi / (4 * L))) ^ 4 := by
  unfold spatialActionDeficit
  have h1 : halfReTr (1 : SU2Mat) = 1 := by
    unfold halfReTr
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    simp [Matrix.trace]
  have hterm : ∀ x : Fin L × Fin L × Fin L, ∀ d : Fin 3,
      1 - halfReTr (plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, d)) =
        if d = 1 then 2 * (Real.sin (Real.pi / (4 * L))) ^ 4 else 0 := by
    intro x d
    fin_cases d
    · change 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 0)) =
        if (0 : Fin 3) = 1 then _ else 0
      have hhol : plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 0) = 1 := by
        unfold plaqHolonomy nonAbelianSlice flatConst nonAbelianLinks
        dsimp only [spatialTorus3D]
        simp
      rw [hhol, h1, sub_self]; simp
    · change 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 1)) =
        if (1 : Fin 3) = 1 then _ else 0
      have hhol : plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 1) =
          su2RotX (Real.pi / (4 * L)) * su2RotY (Real.pi / (4 * L)) *
            (su2RotX (Real.pi / (4 * L)))⁻¹ * (su2RotY (Real.pi / (4 * L)))⁻¹ := rfl
      rw [hhol, one_sub_halfReTr_comm_rotX_rotY]; simp
    · change 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 2)) =
        if (2 : Fin 3) = 1 then _ else 0
      have hhol : plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) (x, 2) = 1 := by
        unfold plaqHolonomy nonAbelianSlice flatConst nonAbelianLinks
        dsimp only [spatialTorus3D]
        simp
      rw [hhol, h1, sub_self]; simp
  change ∑ p : (Fin L × Fin L × Fin L) × Fin 3,
      (1 - halfReTr (plaqHolonomy (spatialTorus3D L) (nonAbelianSlice L) p)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hcard]
  ring

/-- **Quantitative `O(1 / L)` Action-Deficit Upper Bound on `nonAbelianSlice L`:**
    `spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) ≤ 2 * (π / 4)⁴ / L`.
    In particular, along any asymptotic-freedom trajectory with `β / L → 0`, the Boltzmann
    action cost `β · spatialActionDeficit (nonAbelianSlice L)` vanishes as `L → ∞`. -/
theorem spatialActionDeficit_nonAbelianSlice_le (L : ℕ) [NeZero L] :
    spatialActionDeficit (spatialTorus3D L) (nonAbelianSlice L) ≤
      2 * (Real.pi / 4) ^ 4 / (L : ℝ) := by
  rw [spatialActionDeficit_nonAbelianSlice_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hθ_nonneg : 0 ≤ Real.pi / (4 * (L : ℝ)) := by positivity
  have hsin_le : |Real.sin (Real.pi / (4 * (L : ℝ)))| ≤ Real.pi / (4 * (L : ℝ)) := by
    simpa [abs_of_nonneg hθ_nonneg] using Real.abs_sin_le_abs (x := Real.pi / (4 * (L : ℝ)))
  have hsin_pow : (Real.sin (Real.pi / (4 * (L : ℝ)))) ^ 4 ≤ (Real.pi / (4 * (L : ℝ))) ^ 4 := by
    have h1 : (Real.sin (Real.pi / (4 * (L : ℝ)))) ^ 4 =
        |Real.sin (Real.pi / (4 * (L : ℝ)))| ^ 4 := by
      have : (4 : ℕ) = 2 * 2 := rfl
      rw [this, pow_mul, pow_mul, sq_abs]
    rw [h1]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 4
  calc
    2 * (L : ℝ) ^ 3 * (Real.sin (Real.pi / (4 * (L : ℝ)))) ^ 4
        ≤ 2 * (L : ℝ) ^ 3 * (Real.pi / (4 * (L : ℝ))) ^ 4 :=
          mul_le_mul_of_nonneg_left hsin_pow (by positivity)
    _ = 2 * (Real.pi / 4) ^ 4 / (L : ℝ) := by
          field_simp [hL_pos.ne']

/-- **Spatial-Gibbs ratio test for a prescribed transverse band.**
    This structure records two positive probability lower bounds at a single scale.
    A cutoff-uniform result requires a common positive lower bound for each ratio
    along the chosen family at prescribed geometric thresholds. -/
structure PrescribedTransverseBandUniformGibbsRatio
    (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) (α δ : ℝ) where
  p_lo : ℝ
  p_hi : ℝ
  hp_lo : 0 < p_lo
  hp_hi : 0 < p_hi
  band_ratio_ge :
    p_lo ≤ deficitPartition (spatialTorus3D L) β
      (zeroModeFull (L := L) n α ⁻¹' transverseBandSet δ) /
      deficitPartition (spatialTorus3D L) β Set.univ
  compl_ratio_ge :
    p_hi ≤ deficitPartition (spatialTorus3D L) β
      (zeroModeFull (L := L) n α ⁻¹' (transverseBandSet δ)ᶜ) /
      deficitPartition (spatialTorus3D L) β Set.univ

/-- Any witness to `PrescribedTransverseBandUniformGibbsRatio` immediately yields
    `JointRefMedianBandNoncollapse` on `transverseBandSet δ` and reference variance `≥ p_lo * p_hi`. -/
theorem jointRef_noncollapse_and_var_of_gibbsRatio
    {L : ℕ} [NeZero L] {β : ℝ} {n : ℕ} {α δ : ℝ}
    (H : PrescribedTransverseBandUniformGibbsRatio L β n α δ) :
    JointRefMedianBandNoncollapse L β n α (transverseBandSet δ) H.p_lo H.p_hi ∧
      H.p_lo * H.p_hi ≤ probVar (jointRefMeasure L β n α) (transverseBandInd δ) := by
  have hB := measurableSet_transverseBandSet δ
  have hmeasZ := measurable_zeroModeFull (L := L) n α
  have h1 : (jointRefMeasure L β n α).real (transverseBandSet δ) =
      deficitPartition (spatialTorus3D L) β (zeroModeFull (L := L) n α ⁻¹' transverseBandSet δ) /
        deficitPartition (spatialTorus3D L) β Set.univ := by
    rw [Measure.real, jointRefMeasure, Measure.map_apply hmeasZ hB]
    exact spatialGibbsMeasure_real_eq_deficitPartition_ratio (spatialTorus3D L) β (hmeasZ hB)
  have h2 : (jointRefMeasure L β n α).real (transverseBandSet δ)ᶜ =
      deficitPartition (spatialTorus3D L) β (zeroModeFull (L := L) n α ⁻¹' (transverseBandSet δ)ᶜ) /
        deficitPartition (spatialTorus3D L) β Set.univ := by
    rw [Measure.real, jointRefMeasure, Measure.map_apply hmeasZ hB.compl]
    exact spatialGibbsMeasure_real_eq_deficitPartition_ratio (spatialTorus3D L) β (hmeasZ hB.compl)
  have hNC : JointRefMedianBandNoncollapse L β n α (transverseBandSet δ) H.p_lo H.p_hi :=
    ⟨hB, H.hp_lo, H.hp_hi, h1 ▸ H.band_ratio_ge, h2 ▸ H.compl_ratio_ge⟩
  refine ⟨hNC, ?_⟩
  have hvar := probVar_bandIndicator_ge_of_medianBand n α hNC
  exact hvar

end ActionDeficitAndScaling

-- ============================================================================
-- Axiom Audits
-- ============================================================================

#print axioms spatialGibbsMeasure_open_pos
#print axioms jointRef_transverseBand_pos
#print axioms jointRef_transverseBand_compl_pos
#print axioms probVar_jointRef_transverseBandInd_pos
#print axioms probVar_jointRef_transverseBandInd_pos_n0
#print axioms exists_transverseBand_noncollapse_jointRef
#print axioms moving_median_inadequate_counterexample
#print axioms spatialGibbsMeasure_real_eq_deficitPartition_ratio
#print axioms spatialGibbsMeasure_real_ge_exp_deficit_mul_haar
#print axioms spatialActionDeficit_abelianToron_eq_zero
#print axioms spatialActionDeficit_nonAbelianSlice_eq
#print axioms spatialActionDeficit_nonAbelianSlice_le
#print axioms jointRef_noncollapse_and_var_of_gibbsRatio

end

end MathIR.YM.SU2JointRefTransverseBand
