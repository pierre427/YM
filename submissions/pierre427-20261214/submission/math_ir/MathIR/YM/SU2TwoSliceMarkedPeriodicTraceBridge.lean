/-
  MathIR/YM/SU2TwoSliceMarkedPeriodicTraceBridge.lean
  ---------------------------------------------------
  Actual All-Links 4D Periodic Wilson Marked H0 Identity for Genuine Bounded Two-Slice (`d = 1`,
  One Temporal Step) Gauge-Invariant Marks, Exact Time-Reflection Adjoint Order (`R = Θ - 2d`),
  Automatic `h0/h1/h2` Summability (NO Self-Adjointness, NO `R = 1`), End-to-End Marked DF
  First-Difference Bound (`1 ≤ t`, `t + s ≤ R - 1`), Exact Degeneration to the Single-Slice
  Theorem (`d = 1 → d = 0`), and Concrete Bare Temporal Plaquette Instantiation (`B = 1`,
  `K = 1` mesh-independent) (`seq 3662`, 2026-12-02;
  `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`, zero
  `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_TWO_SLICE_MARKED_H0_2026_12_02.md`.
  Pinned source conventions: `proofs/reports/ym-wilson-temporal-marked-kernels.md` §1–§2
  (October source `3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `BridgeTwoMarkedThermalToVacuum`).

  What IS formally proved (all KERNEL-CHECKED, `0 ≤ β`, `Θ ≥ 4`, `R = Θ - 2 ≥ 2`, NO `R = 1`):

  1. **Bounded Two-Slice (`d = 1`) Gauge-Invariant Marks & Time Reflection (`Section 1`):**
     - `BoundedTwoSliceMark S`: measurable `F : SpatialConfig S → GaugeGroup S → SpatialConfig S → ℝ`
       with uniform bound `|F x v y| ≤ F.bound`.
     - `IsTwoSliceGaugeInvariant S F`:
       `F (gaugeAct S g₀ x) (fun s => g₀ s * v s * (g₁ s)⁻¹) (gaugeAct S g₁ y) = F x v y`.
     - `reflectTwoSliceMark S F x v y := F y (fun s => (v s)⁻¹) x` (exact time-reflection
       convention of `ym-wilson-temporal-marked-kernels.md` §2: reverse spatial endpoints and
       invert temporal links). Proved involutive and gauge-invariance preserving.
     - `markedStepKernel S β F (x, y) := ∫ v, F x v y * wilsonTransferKernel S β x (gaugeAct S v y) ∂(gaugeHaar S)`:
       separately gauge-invariant in `x` and `y`, bounded by `F.bound * physIterKernel S β 1 (x, y)`,
       and satisfies the exact kernel adjoint identity
       `markedStepKernel S β (reflectTwoSliceMark S F) (x, y) = markedStepKernel S β F (y, x)`.

  2. **Marked Step Operator, Normalized Mark Norm (`‖A_norm‖ ≤ B`), and Adjoint Weights (`Section 2`):**
     - `markedStepOpL2 S β F` (`kernelOp` on `L²(sliceHaar S)`), `markedStepPhysOp S β F hF`
       (restriction to `physSubspace S`), and `markedStepNormPhysOp S β E F hF := E.r0⁻¹ • markedStepPhysOp S β F hF`.
     - Exact adjoint identity:
       `⟪markedStepNormPhysOp S β E (reflectTwoSliceMark S F) hF.reflect x, y⟫ = ⟪x, markedStepNormPhysOp S β E F hF y⟫`.
     - Uniform operator norm bound (`markedStepNormPhysOp_norm_le`, `0 ≤ β`):
       `‖markedStepNormPhysOp S β E F hF x‖ ≤ F.bound * ‖x‖` (independent of `β, S, a, Θ, t`
       for bare marks with fixed `F.bound`; for renormalized October source words, `F.bound`
       grows as a mesh-dependent power of `a_N⁻¹`).
     - `twoSliceMarkWeights S hβ E F hF j i := ⟪e_j, A_norm e_i⟫²`: nonnegative,
       `twoSliceMarkWeights ... (reflect F) j i = twoSliceMarkWeights ... F i j = adjW w j i`,
       uniform column bound `col w i ≤ ‖A_norm e_i‖² ≤ B²` AND uniform row bound `∑' i, w j i ≤ B²`.

  3. **All-Links 4D Periodic Wilson Two-Slice Marked Integral & `R = Θ - 2` H0 Identity (`Section 3`):**
     - `full4DTwoSliceMarkedIntegral S β F Θ t ht`: inserts `reflectTwoSliceMark S F` on step
       `0 → 1` and `F` on step `(t + 1) → (t + 2)` in the all-links 4D periodic Wilson integral
       on `Fin Θ` (`Θ ≥ 4`, `R = Θ - 2`, `0 ≤ t ≤ R - 1`). For `1 ≤ t ≤ R - 1`,
       the trace has order `Tr(T^{R - t} A_F^* T^t A_F)` (matching
       `BridgeTwoMarkedThermalToVacuum.perNum` and
       `D^vac(t) = ⟨A_norm ψ₀, T_norm^t A_norm ψ₀⟩`).
     - Reversed insertion (`F` at `0 → 1`, `reflect F` at `t + 1 → t + 2`) equals
       `full4DTwoSliceMarkedIntegral S β (reflectTwoSliceMark S F) Θ t ht`, giving
       `perNum E (adjW w_F) (Θ - 2) t`.
     - `full4DTwoSliceMarkedIntegral_div_r0_eq_perNum` (**ACTUAL TWO-SLICE MARKED H0 IDENTITY**,
       `1 ≤ t ≤ Θ - 3`, i.e., `1 ≤ t ≤ R - 1` with `R = Θ - 2`):
       `full4DTwoSliceMarkedIntegral S β F Θ t ht / E.r0 ^ Θ = perNum (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF) ((Θ - 2 : ℕ) : ℝ) (t : ℝ)`.
     - Note on `t = 0`: `full4DTwoSliceMarkedIntegral_eq_seamRSlice` holds for all `0 ≤ t ≤ Θ - 3`
       including `t = 0`; the `t = 0` endpoint trace split with the nonnegative `ker(T)` Parseval
       remainder (analogous to single-slice `full4DMarkedPeriodicWilsonIntegral_zero_div_r0_eq_perNum_add_ker`)
       is NOT formalized in this module and is not needed for the strictly interior DF range
       `1 ≤ t`, `t + s ≤ R - 1`.

  4. **Automatic `h0/h1/h2` Summability & End-to-End Two-Slice DF Bound (`Section 4`):**
     - `twoSliceMark_df_summable_h0` & `twoSliceMark_df_summable_interior`: discharges `h0, h1, h2`
       without self-adjointness and without `R = 1` (using both column and row bounds `≤ B²`).
     - `full4DTwoSliceMarked_firstDiff_le_bounded`: for `0 ≤ β`, `Θ ≥ 4`, `R = Θ - 2`,
       **strictly interior `1 ≤ t`, `t + s ≤ R - 1`** (`t ≥ 1` only; at `t = 0` the nonnegative
       kernel endpoint correction contributes), proves the exact `BridgeTwoPeriodicFirstDifference`
       bound directly on `full4DTwoSliceMarkedIntegral / full4DPeriodicWilsonPartition` with
       `K = F.bound ^ 2` and `M = physExcitationGap S β` (and an `N`-uniform strong-coupling
       corollary on `spatialTorus3D N` with `M_sc = -log((7/√3) β)`).

  5. **Exact Degeneration to the Single-Slice Theorem (`Section 5`, `d = 1 → d = 0`):**
     - `leftSliceTwoSliceMark S f B hB0 hB`: `F x v y := f x`.
     - `markedStepPhysOp_leftSlice`: `A_F = sliceMulPhysOp S f hf ∘L physTransferOpL2 S β`.
     - `twoSliceMarkWeights_leftSlice`: `w_F j i = exp(-2 * E_i) * sliceMulWeights j i`.
     - `perNum_leftSlice_eq_singleSlice`: `perNum E w_F (Θ - 2) t = perNum E (sliceMulWeights ...) Θ t`.
     - `full4DTwoSliceMarkedIntegral_leftSlice_eq_singleSlice`: exact all-links equality with
       `full4DMarkedPeriodicWilsonIntegral S β f Θ ⟨t, _⟩` by cyclic time shift on `Fin Θ`.

  6. **Concrete Bare Temporal Plaquette Instantiation (`Section 6`, `B = 1`, `K = 1`):**
     - `bareTemporalPlaquetteMark S e`: `halfReTr (x e * v (S.dst e) * (y e)⁻¹ * (v (S.src e))⁻¹)`,
       proved gauge-invariant with `F.bound = 1` (`K = 1` independent of `a, S, Θ, t`).
     - `bareTemporalPlaquette_marked_H0_and_firstDiff`: concrete bare temporal plaquette H0
       identity and `t ≥ 1` DF first-difference bound.

  classification: derived_lemma (actual all-links 4D periodic Wilson marked H0 identity for
    genuine bounded two-slice `d = 1` gauge-invariant marks, `R = Θ - 2`, reflected adjoint order,
    degeneration to `d = 0`, and bare temporal plaquette instantiation).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Bare fixed-depth (`d = 1`) marks vs. renormalized October source words:** The uniform norm
    bound `‖A_norm‖ ≤ F.bound` (`K = F.bound²`) is mesh-independent ONLY when `F.bound` is
    mesh-independent (e.g. `bareTemporalPlaquetteMark` with `F.bound = 1`). Renormalized October
    source words carry mesh-dependent prefactors (`a_N^{-k}`), so their `F.bound` diverges as
    `a_N → 0`; cutoff-uniform mark norms for renormalized source words remain open.
  - **First-difference upper bound holds for `1 ≤ t`, `t + s ≤ Θ - 3` only:** At `t = 0`, the
    nonnegative kernel endpoint correction `∑' i, exp(-(Θ - 2) E_i) (‖A_norm e_i‖² - col w_F i)`
    can contribute to the actual marked numerator.
  - **No weak-coupling gap or continuum limit:** Uses the finite-volume Doeblin gap (or the
    strong-coupling lattice-unit gap `M_sc` for `0 < β < √3 / 7`). Weak-coupling volume-uniform
    spectral gap, moving-volume continuum limit `a → 0`, and 4D YM mass gap remain open.
  - **`R = 1` trace-class identity remains open** (not needed here; `Θ ≥ 4`, `R = Θ - 2 ≥ 2`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge
import MathIR.YM.SU2PhysicalStrongCouplingGapBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PhysicalStrongCouplingGap

namespace MathIR.YM.SU2TwoSliceMarkedPeriodicTrace

noncomputable section

-- ============================================================================
-- Section 1: Bounded Two-Slice (`d = 1`) Gauge-Invariant Marks, Time
--            Reflection, and Exact Marked Step Kernel
-- ============================================================================

section TwoSliceMarkAndKernel

variable (S : SpatialSlice)

/-- A bounded measurable two-slice (`d = 1`, one temporal step) observable
`F(x, v, y)` depending on the initial spatial slice `x : SpatialConfig S`,
the temporal links `v : GaugeGroup S` across the step, and the final spatial
slice `y : SpatialConfig S`. -/
structure BoundedTwoSliceMark (S : SpatialSlice) where
  toFun : SpatialConfig S → GaugeGroup S → SpatialConfig S → ℝ
  measurable' :
    Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S =>
      toFun p.1.1 p.1.2 p.2)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le : ∀ x v y, |toFun x v y| ≤ bound

/-- Two-slice gauge invariance for a one-step (`d = 1`) mark: under independent spatial gauge
transformations `g₀` at the initial slice and `g₁` at the final slice, the temporal link transforms
by `v s ↦ g₀ s * v s * (g₁ s)⁻¹`. -/
def IsTwoSliceGaugeInvariant (F : BoundedTwoSliceMark S) : Prop :=
  ∀ (g₀ g₁ : GaugeGroup S) (x : SpatialConfig S) (v : GaugeGroup S) (y : SpatialConfig S),
    F.toFun (gaugeAct S g₀ x) (fun s => g₀ s * v s * (g₁ s)⁻¹) (gaugeAct S g₁ y) = F.toFun x v y

/-- Time reflection of a one-step (`d = 1`) mark (following `ym-wilson-temporal-marked-kernels.md`
§2): reverse the two spatial endpoints and invert each temporal link. -/
def reflectTwoSliceMark (F : BoundedTwoSliceMark S) : BoundedTwoSliceMark S where
  toFun x v y := F.toFun y (fun s => (v s)⁻¹) x
  measurable' := by
    have hinv : Measurable (fun v : GaugeGroup S => fun s : S.Site => (v s)⁻¹) :=
      measurable_pi_lambda _ fun s => (measurable_pi_apply s).inv
    have hmap : Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S =>
        ((p.2, fun s : S.Site => (p.1.2 s)⁻¹), p.1.1)) :=
      (measurable_snd.prodMk (hinv.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_fst.comp measurable_fst)
    exact F.measurable'.comp hmap
  bound := F.bound
  bound_nonneg := F.bound_nonneg
  abs_le x v y := F.abs_le y (fun s => (v s)⁻¹) x

lemma reflectTwoSliceMark_involutive (F : BoundedTwoSliceMark S) :
    reflectTwoSliceMark S (reflectTwoSliceMark S F) = F := by
  cases F
  simp only [reflectTwoSliceMark, inv_inv]

lemma IsTwoSliceGaugeInvariant.reflect {F : BoundedTwoSliceMark S}
    (hF : IsTwoSliceGaugeInvariant S F) :
    IsTwoSliceGaugeInvariant S (reflectTwoSliceMark S F) := by
  intro g₀ g₁ x v y
  change F.toFun (gaugeAct S g₁ y) (fun s => (g₀ s * v s * (g₁ s)⁻¹)⁻¹) (gaugeAct S g₀ x) =
    F.toFun y (fun s => (v s)⁻¹) x
  have hinv : (fun s => (g₀ s * v s * (g₁ s)⁻¹)⁻¹) =
      fun s => g₁ s * (v s)⁻¹ * (g₀ s)⁻¹ := by
    funext s
    simp [mul_assoc]
  rw [hinv]
  exact hF g₁ g₀ y (fun s => (v s)⁻¹) x

/-- Exact one-step marked Wilson transfer kernel (integrating out the temporal links `v` across
the step): `markedStepKernel S β F (x, y) = ∫ v, F(x, v, y) * wilsonTransferKernel S β x (v · y) dv`. -/
def markedStepKernel (β : ℝ) (F : BoundedTwoSliceMark S)
    (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ v : GaugeGroup S, F.toFun p.1 v p.2 * wilsonTransferKernel S β p.1 (gaugeAct S v p.2)
    ∂(gaugeHaar S)

lemma measurable_gaugeAct_prod :
    Measurable (fun q : GaugeGroup S × SpatialConfig S => gaugeAct S q.1 q.2) := by
  refine measurable_pi_lambda _ fun e => ?_
  have h1 : Measurable (fun q : GaugeGroup S × SpatialConfig S => q.1 (S.src e)) :=
    (measurable_pi_apply (S.src e)).comp measurable_fst
  have h2 : Measurable (fun q : GaugeGroup S × SpatialConfig S => q.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have h3 : Measurable (fun q : GaugeGroup S × SpatialConfig S => (q.1 (S.dst e))⁻¹) :=
    ((measurable_pi_apply (S.dst e)).comp measurable_fst).inv
  exact (h1.mul h2).mul h3

lemma measurable_markedStepKernel (β : ℝ) (F : BoundedTwoSliceMark S) :
    Measurable (markedStepKernel S β F) := by
  unfold markedStepKernel
  have hm_prod : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
      F.toFun q.1.1 q.2 q.1.2 * wilsonTransferKernel S β q.1.1 (gaugeAct S q.2 q.1.2)) := by
    have hmF : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
        F.toFun q.1.1 q.2 q.1.2) :=
      F.measurable'.comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
    have hmK : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
        wilsonTransferKernel S β q.1.1 (gaugeAct S q.2 q.1.2)) :=
      (measurable_wilsonTransferKernel S β).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_gaugeAct_prod S).comp
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact hmF.mul hmK
  exact hm_prod.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_gaugeAct_of_right (y : SpatialConfig S) :
    Measurable (fun v : GaugeGroup S => gaugeAct S v y) := by
  refine measurable_pi_lambda _ fun e => ?_
  exact ((measurable_pi_apply (S.src e)).mul measurable_const).mul
    ((measurable_pi_apply (S.dst e)).inv)

/-- Pointwise domination of `markedStepKernel` by `F.bound * physIterKernel S β 1`:
`|markedStepKernel S β F (x, y)| ≤ F.bound * physIterKernel S β 1 (x, y)`. -/
theorem markedStepKernel_abs_le_physIterKernel (β : ℝ) (F : BoundedTwoSliceMark S)
    (x y : SpatialConfig S) :
    |markedStepKernel S β F (x, y)| ≤ F.bound * physIterKernel S β 1 (x, y) := by
  have hphys : physIterKernel S β 1 (x, y) =
      ∫ v : GaugeGroup S, wilsonTransferKernel S β x (gaugeAct S v y) ∂(gaugeHaar S) := rfl
  rw [hphys]
  unfold markedStepKernel
  have hmK : Measurable (fun v : GaugeGroup S => wilsonTransferKernel S β x (gaugeAct S v y)) :=
    measurable_wilsonTransferKernel_comp S β measurable_const (measurable_gaugeAct_of_right S y)
  have hmF : Measurable (fun v : GaugeGroup S => F.toFun x v y) :=
    F.measurable'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have hint_rhs : Integrable (fun v : GaugeGroup S =>
      F.bound * wilsonTransferKernel S β x (gaugeAct S v y)) (gaugeHaar S) := by
    refine Integrable.of_bound (measurable_const.mul hmK).aestronglyMeasurable
      (F.bound * kernelCMax S |β|) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg F.bound_nonneg,
      abs_of_pos (wilsonTransferKernel_pos S β _ _)]
    exact mul_le_mul_of_nonneg_left (wilsonTransferKernel_bounds_abs S β _ _).2 F.bound_nonneg
  have hint_lhs : Integrable (fun v : GaugeGroup S =>
      |F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y)|) (gaugeHaar S) := by
    refine Integrable.of_bound (hmF.mul hmK).abs.aestronglyMeasurable
      (F.bound * kernelCMax S |β|) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
    exact mul_le_mul (F.abs_le x v y) (wilsonTransferKernel_bounds_abs S β _ _).2
      (wilsonTransferKernel_pos S β _ _).le F.bound_nonneg
  calc |∫ v, F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) ∂(gaugeHaar S)|
      ≤ ∫ v, |F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y)| ∂(gaugeHaar S) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, F.bound * wilsonTransferKernel S β x (gaugeAct S v y) ∂(gaugeHaar S) := by
        refine integral_mono hint_lhs hint_rhs fun v => ?_
        rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
        exact mul_le_mul_of_nonneg_right (F.abs_le x v y) (wilsonTransferKernel_pos S β _ _).le
    _ = F.bound * ∫ v, wilsonTransferKernel S β x (gaugeAct S v y) ∂(gaugeHaar S) :=
        integral_const_mul _ _

lemma markedStepKernel_abs_le_const (β : ℝ) (F : BoundedTwoSliceMark S)
    (x y : SpatialConfig S) :
    |markedStepKernel S β F (x, y)| ≤ F.bound * kernelCMax S |β| := by
  calc |markedStepKernel S β F (x, y)|
      ≤ F.bound * physIterKernel S β 1 (x, y) :=
        markedStepKernel_abs_le_physIterKernel S β F x y
    _ ≤ F.bound * kernelCMax S |β| := by
        have h := physIterKernel_abs_le S β 1 le_rfl x y
        rw [pow_one] at h
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) F.bound_nonneg

/-- `su2Haar` is invariant under group inversion `g ↦ g⁻¹`. -/
lemma measurePreserving_su2Haar_inv :
    MeasurePreserving (fun g : SU2Mat => g⁻¹) su2Haar su2Haar := by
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

/-- Helper: componentwise inversion `v ↦ v⁻¹` preserves `gaugeHaar S`. -/
lemma measurePreserving_gaugeHaar_inv :
    MeasurePreserving (fun v : GaugeGroup S => fun s : S.Site => (v s)⁻¹)
      (gaugeHaar S) (gaugeHaar S) :=
  MeasureTheory.measurePreserving_pi
    (fun _ : S.Site => su2Haar) (fun _ : S.Site => su2Haar) (fun _ => measurePreserving_su2Haar_inv)

/-- Helper: right multiplication `v ↦ v * h` preserves `gaugeHaar S`. -/
lemma measurePreserving_gaugeHaar_mulRight (h : GaugeGroup S) :
    MeasurePreserving (fun v : GaugeGroup S => fun s : S.Site => v s * h s)
      (gaugeHaar S) (gaugeHaar S) :=
  MeasureTheory.measurePreserving_pi
    (fun _ : S.Site => su2Haar) (fun _ : S.Site => su2Haar)
    (fun s => MeasureTheory.measurePreserving_mul_right su2Haar (h s))

/-- Helper: left multiplication `v ↦ h * v` preserves `gaugeHaar S`. -/
lemma measurePreserving_gaugeHaar_mulLeft (h : GaugeGroup S) :
    MeasurePreserving (fun v : GaugeGroup S => fun s : S.Site => h s * v s)
      (gaugeHaar S) (gaugeHaar S) :=
  MeasureTheory.measurePreserving_pi
    (fun _ : S.Site => su2Haar) (fun _ : S.Site => su2Haar)
    (fun s => MeasureTheory.measurePreserving_mul_left su2Haar (h s))

/-- **Exact Kernel Adjoint Identity (`ym-wilson-temporal-marked-kernels.md` §2):**
`markedStepKernel S β (reflectTwoSliceMark S F) (x, y) = markedStepKernel S β F (y, x)`. -/
theorem markedStepKernel_reflect (β : ℝ) (F : BoundedTwoSliceMark S)
    (x y : SpatialConfig S) :
    markedStepKernel S β (reflectTwoSliceMark S F) (x, y) = markedStepKernel S β F (y, x) := by
  unfold markedStepKernel reflectTwoSliceMark
  dsimp only
  have hmp := measurePreserving_gaugeHaar_inv S
  have hm : Measurable (fun v : GaugeGroup S =>
      F.toFun y (fun s => (v s)⁻¹) x * wilsonTransferKernel S β x (gaugeAct S v y)) := by
    have hinv : Measurable (fun v : GaugeGroup S => fun s : S.Site => (v s)⁻¹) :=
      measurable_pi_lambda _ fun s => (measurable_pi_apply s).inv
    have hmF : Measurable (fun v : GaugeGroup S => F.toFun y (fun s => (v s)⁻¹) x) :=
      F.measurable'.comp ((measurable_const.prodMk hinv).prodMk measurable_const)
    have hmK : Measurable (fun v : GaugeGroup S => wilsonTransferKernel S β x (gaugeAct S v y)) :=
      measurable_wilsonTransferKernel_comp S β measurable_const (measurable_gaugeAct_of_right S y)
    exact hmF.mul hmK
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun v : GaugeGroup S =>
      F.toFun y (fun s => (v s)⁻¹) x * wilsonTransferKernel S β x (gaugeAct S v y))
    (φ := fun v : GaugeGroup S => fun s : S.Site => (v s)⁻¹)
    hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hinv_inv : (fun s : S.Site => ((v s)⁻¹)⁻¹) = v := by funext s; simp
  have hK : wilsonTransferKernel S β x (gaugeAct S (fun s => (v s)⁻¹) y) =
      wilsonTransferKernel S β y (gaugeAct S v x) := by
    have hgi := wilsonTransferKernel_gauge_invariant S β v x (gaugeAct S (fun s => (v s)⁻¹) y)
    have hcancel : gaugeAct S v (gaugeAct S (fun s => (v s)⁻¹) y) = y := by
      rw [← gaugeAct_mul]; funext e; simp [gaugeAct]
    rw [hcancel] at hgi
    rw [← hgi, wilsonTransferKernel_symm]
  rw [hinv_inv, hK]

/-- **Separate Left & Right Gauge Invariance of `markedStepKernel`:**
if `IsTwoSliceGaugeInvariant S F`, then `markedStepKernel S β F` is invariant under independent
gauge transformations on its left and right spatial endpoints. -/
theorem markedStepKernel_gauge_invariant (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (g₀ g₁ : GaugeGroup S) (x y : SpatialConfig S) :
    markedStepKernel S β F (gaugeAct S g₀ x, gaugeAct S g₁ y) = markedStepKernel S β F (x, y) := by
  unfold markedStepKernel
  dsimp only
  let φ : GaugeGroup S → GaugeGroup S := fun v s => g₀ s * v s * (g₁ s)⁻¹
  have hmp : MeasurePreserving φ (gaugeHaar S) (gaugeHaar S) := by
    have hcomp : φ = (fun v s => v s * (g₁ s)⁻¹) ∘ (fun v s => g₀ s * v s) := by
      funext v s; rfl
    rw [hcomp]
    exact (measurePreserving_gaugeHaar_mulRight S (fun s => (g₁ s)⁻¹)).comp
      (measurePreserving_gaugeHaar_mulLeft S g₀)
  have hm : Measurable (fun v : GaugeGroup S =>
      F.toFun (gaugeAct S g₀ x) v (gaugeAct S g₁ y) *
        wilsonTransferKernel S β (gaugeAct S g₀ x) (gaugeAct S v (gaugeAct S g₁ y))) := by
    have hmF : Measurable (fun v : GaugeGroup S => F.toFun (gaugeAct S g₀ x) v (gaugeAct S g₁ y)) :=
      F.measurable'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hmK : Measurable (fun v : GaugeGroup S =>
        wilsonTransferKernel S β (gaugeAct S g₀ x) (gaugeAct S v (gaugeAct S g₁ y))) :=
      measurable_wilsonTransferKernel_comp S β measurable_const
        (measurable_gaugeAct_of_right S (gaugeAct S g₁ y))
    exact hmF.mul hmK
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun v : GaugeGroup S =>
      F.toFun (gaugeAct S g₀ x) v (gaugeAct S g₁ y) *
        wilsonTransferKernel S β (gaugeAct S g₀ x) (gaugeAct S v (gaugeAct S g₁ y)))
    (φ := φ) hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have h1 : F.toFun (gaugeAct S g₀ x) (φ v) (gaugeAct S g₁ y) = F.toFun x v y :=
    hF g₀ g₁ x v y
  have h2 : gaugeAct S (φ v) (gaugeAct S g₁ y) = gaugeAct S g₀ (gaugeAct S v y) := by
    rw [← gaugeAct_mul, ← gaugeAct_mul]
    funext e
    simp [gaugeAct, φ, mul_assoc]
  rw [h1, h2, wilsonTransferKernel_gauge_invariant]

end TwoSliceMarkAndKernel

-- ============================================================================
-- Section 2: Marked Step Operator, Normalized Mark Norm (`‖A_norm‖ ≤ B`),
--            and Adjoint Eigenbasis Weights
-- ============================================================================

section MarkedStepOperatorAndWeights

variable (S : SpatialSlice)

/-- Hilbert–Schmidt one-step marked operator `A_F : L²(sliceHaar S) →L[ℝ] L²(sliceHaar S)`
induced by `markedStepKernel S β F`. -/
def markedStepOpL2 (β : ℝ) (F : BoundedTwoSliceMark S) :
    Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
  kernelOp (sliceHaar S) (markedStepKernel S β F)
    (measurable_markedStepKernel S β F)
    (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
    (markedStepKernel_abs_le_const S β F)

/-- Exact `L²` adjoint identity: `⟪A_{reflect F} u, w⟫ = ⟪u, A_F w⟫`. -/
theorem markedStepOpL2_adjoint (β : ℝ) (F : BoundedTwoSliceMark S)
    (u w : Lp ℝ 2 (sliceHaar S)) :
    ⟪markedStepOpL2 S β (reflectTwoSliceMark S F) u, w⟫ = ⟪u, markedStepOpL2 S β F w⟫ := by
  have hswap := kernelOp_inner_eq_swap (sliceHaar S)
    (markedStepKernel S β (reflectTwoSliceMark S F))
    (measurable_markedStepKernel S β (reflectTwoSliceMark S F))
    (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
    (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F)) u w
  have heq : (fun p : SpatialConfig S × SpatialConfig S =>
        markedStepKernel S β (reflectTwoSliceMark S F) (p.2, p.1)) =
      markedStepKernel S β F := by
    funext p
    exact markedStepKernel_reflect S β F p.2 p.1
  have hop : kernelOp (sliceHaar S)
        (fun p : SpatialConfig S × SpatialConfig S =>
          markedStepKernel S β (reflectTwoSliceMark S F) (p.2, p.1))
        ((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp measurable_swap)
        (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
        (fun U V => markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) V U) =
      markedStepOpL2 S β F := by
    unfold markedStepOpL2
    congr 1
  rw [hop] at hswap
  exact hswap

/-- On any `BoundedMeasurableObs g`, `markedStepOpL2 S β F (obsToL2 S g)` equals `obsToL2` of the
bounded measurable kernel integral `x ↦ ∫ y, markedStepKernel (x, y) * g y dy`. -/
lemma markedStepOpL2_obsToL2_mem_physSubspace (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (g : BoundedMeasurableObs (SpatialConfig S)) :
    markedStepOpL2 S β F (obsToL2 S g) ∈ physSubspace S := by
  obtain ⟨Bg, hBg0, hBg⟩ := g.nonneg_bound
  let hobs : BoundedMeasurableObs (SpatialConfig S) := {
    toFun := fun x => ∫ y, markedStepKernel S β F (x, y) * g y ∂(sliceHaar S)
    measurable' := by
      have hm : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
          markedStepKernel S β F p * g p.2) :=
        (measurable_markedStepKernel S β F).mul (g.measurable'.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    bounded' := ⟨F.bound * kernelCMax S |β| * Bg, fun x => by
      have hK_nn : 0 ≤ F.bound * kernelCMax S |β| :=
        mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le
      have hint : Integrable (fun y => |markedStepKernel S β F (x, y) * g y|) (sliceHaar S) := by
        have hm : Measurable (fun y => |markedStepKernel S β F (x, y) * g y|) :=
          (((measurable_markedStepKernel S β F).comp (measurable_const.prodMk measurable_id)).mul
            g.measurable').abs
        refine Integrable.of_bound hm.aestronglyMeasurable (F.bound * kernelCMax S |β| * Bg)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_abs, abs_mul]
        exact mul_le_mul (markedStepKernel_abs_le_const S β F x y) (hBg y) (abs_nonneg _) hK_nn
      calc |∫ y, markedStepKernel S β F (x, y) * g y ∂(sliceHaar S)|
          ≤ ∫ y, |markedStepKernel S β F (x, y) * g y| ∂(sliceHaar S) := abs_integral_le_integral_abs
        _ ≤ ∫ _y, (F.bound * kernelCMax S |β| * Bg) ∂(sliceHaar S) :=
            integral_mono hint (integrable_const _) fun y => by
              rw [abs_mul]
              exact mul_le_mul (markedStepKernel_abs_le_const S β F x y) (hBg y) (abs_nonneg _) hK_nn
        _ = F.bound * kernelCMax S |β| * Bg := by rw [integral_const, probReal_univ, one_smul]⟩
  }
  have heq : markedStepOpL2 S β F (obsToL2 S g) = obsToL2 S hobs := by
    apply Lp.ext
    filter_upwards [kernelOp_coeFn_ae (sliceHaar S) (markedStepKernel S β F)
      (measurable_markedStepKernel S β F)
      (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
      (markedStepKernel_abs_le_const S β F) (obsToL2 S g),
      obsToL2_coeFn_ae S hobs] with x hx1 hx2
    change (kernelOp (sliceHaar S) (markedStepKernel S β F) _ _ _ (obsToL2 S g)) x =
      (obsToL2 S hobs) x
    rw [hx1, hx2, L2.inner_def]
    refine integral_congr_ae ?_
    have hslice : (kernelSlice (sliceHaar S) (markedStepKernel S β F)
        (measurable_markedStepKernel S β F)
        (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
        (markedStepKernel_abs_le_const S β F) x) =ᵐ[sliceHaar S]
        fun y => markedStepKernel S β F (x, y) := MemLp.coeFn_toLp _
    filter_upwards [hslice, obsToL2_coeFn_ae S g] with y hy1 hy2
    rw [RCLike.inner_apply, conj_trivial, hy1, hy2, mul_comm]
  have hgi : gaugeProj S hobs = hobs := by
    ext x
    change ∫ g0, hobs (gaugeAct S g0 x) ∂(gaugeHaar S) = hobs x
    have hpt : ∀ g0 : GaugeGroup S, hobs (gaugeAct S g0 x) = hobs x := fun g0 => by
      change ∫ y, markedStepKernel S β F (gaugeAct S g0 x, y) * g y ∂(sliceHaar S) =
        ∫ y, markedStepKernel S β F (x, y) * g y ∂(sliceHaar S)
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h1 := markedStepKernel_gauge_invariant S β F hF g0 (fun _ => 1) x y
      have h1y : gaugeAct S (fun _ => 1) y = y := by funext e; simp [gaugeAct]
      rw [h1y] at h1
      dsimp only
      rw [h1]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
  rw [mem_physSubspace_iff, heq, gaugeProjL2_obsToL2, hgi]

/-- For any two-slice gauge-invariant `F`, `markedStepOpL2 S β F u ∈ physSubspace S`. -/
lemma markedStepOpL2_mem_physSubspace (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (u : Lp ℝ 2 (sliceHaar S)) :
    markedStepOpL2 S β F u ∈ physSubspace S := by
  rw [mem_physSubspace_iff]
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  have hfun := hdense.equalizer
    ((gaugeProjL2 S).continuous.comp (markedStepOpL2 S β F).continuous)
    (markedStepOpL2 S β F).continuous
    (funext fun f => by
      dsimp only [Function.comp_apply]
      rw [continuousMap_toLp_eq_obsToL2]
      exact (mem_physSubspace_iff S _).mp
        (markedStepOpL2_obsToL2_mem_physSubspace S β F hF _))
  exact congrFun hfun u

/-- Restriction of `markedStepOpL2 S β F` to `physSubspace S`. -/
def markedStepPhysOp (β : ℝ) (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F) :
    physSubspace S →L[ℝ] physSubspace S :=
  ((markedStepOpL2 S β F).comp (physSubspace S).subtypeL).codRestrict
    (physSubspace S) (fun x => markedStepOpL2_mem_physSubspace S β F hF x.1)

lemma markedStepPhysOp_apply_coe (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (x : physSubspace S) :
    ((markedStepPhysOp S β F hF x : physSubspace S) : Lp ℝ 2 (sliceHaar S)) =
      markedStepOpL2 S β F x.1 := rfl

lemma markedStepPhysOp_adjoint (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (x y : physSubspace S) :
    ⟪markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect x, y⟫ =
      ⟪x, markedStepPhysOp S β F hF y⟫ :=
  markedStepOpL2_adjoint S β F x.1 y.1

/-- `gaugeProjL2 S` is a contraction (`‖gaugeProjL2 S u‖ ≤ ‖u‖`). -/
lemma gaugeProjL2_norm_le (u : Lp ℝ 2 (sliceHaar S)) : ‖gaugeProjL2 S u‖ ≤ ‖u‖ := by
  have hsq : ‖gaugeProjL2 S u‖ ^ 2 ≤ ‖u‖ * ‖gaugeProjL2 S u‖ := by
    calc ‖gaugeProjL2 S u‖ ^ 2
        = ⟪gaugeProjL2 S u, gaugeProjL2 S u⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u, gaugeProjL2 S (gaugeProjL2 S u)⟫ := gaugeProjL2_selfAdjoint S u (gaugeProjL2 S u)
      _ = ⟪u, gaugeProjL2 S u⟫ := by
            rw [show gaugeProjL2 S (gaugeProjL2 S u) = gaugeProjL2 S u from
              ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) u]
      _ ≤ ‖u‖ * ‖gaugeProjL2 S u‖ := real_inner_le_norm u (gaugeProjL2 S u)
  by_cases h0 : ‖gaugeProjL2 S u‖ = 0
  · rw [h0]; exact norm_nonneg u
  · have hpos : 0 < ‖gaugeProjL2 S u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Normalized physical transfer operator norm bound: for `0 ≤ β`,
`‖physTransferOpL2 S β v‖ ≤ E.r0 * ‖v‖` for every `v : physSubspace S`. -/
lemma physTransferOpL2_norm_le {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) :
    ‖physTransferOpL2 S β v‖ ≤ E.r0 * ‖v‖ := by
  have hspec := physTransferOpL2_spectral S hβ
  calc ‖physTransferOpL2 S β v‖
      ≤ ‖physTransferOpL2 S β‖ * ‖v‖ := (physTransferOpL2 S β).le_opNorm v
    _ = E.r0 * ‖v‖ := by rw [← hspec.2.1, (physEigenval_zero_eq_r0 S hβ E).1]

/-- **Uniform Operator Norm Bound for `markedStepOpL2`:**
for `0 ≤ β`, `‖markedStepOpL2 S β F u‖ ≤ F.bound * E.r0 * ‖u‖` for all `u : Lp ℝ 2 (sliceHaar S)`. -/
theorem markedStepOpL2_norm_le {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (u : Lp ℝ 2 (sliceHaar S)) :
    ‖markedStepOpL2 S β F u‖ ≤ F.bound * E.r0 * ‖u‖ := by
  have hu_abs_mem : MemLp (fun y : SpatialConfig S => |u y|) 2 (sliceHaar S) :=
    (Lp.memLp u).norm
  let uAbs : Lp ℝ 2 (sliceHaar S) := hu_abs_mem.toLp (fun y => |u y|)
  have huAbs_ae : uAbs =ᵐ[sliceHaar S] fun y => |u y| := hu_abs_mem.coeFn_toLp
  have huAbs_norm : ‖uAbs‖ = ‖u‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [huAbs_ae] with y hy
    rw [hy, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
  let g : physSubspace S := ⟨gaugeProjL2 S uAbs, by
    rw [mem_physSubspace_iff]
    exact ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) uAbs⟩
  have hg_norm : ‖g‖ ≤ ‖u‖ :=
    (gaugeProjL2_norm_le S uAbs).trans_eq huAbs_norm
  have hker_T : (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S)) =
      (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ 1)) uAbs := by
    rw [pow_one, ContinuousLinearMap.comp_apply]
    change transferOpL2 S β (gaugeProjL2 S uAbs) = gaugeProjL2 S (transferOpL2 S β uAbs)
    exact ContinuousLinearMap.ext_iff.mp (transferOpL2_comm_gaugeProjL2 S β) uAbs
  have hker_T_eq : (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S)) =
      kernelOp (sliceHaar S) (physIterKernel S β 1)
        (measurable_physIterKernel S β 1 le_rfl)
        (pow_nonneg (kernelCMax_pos S |β|).le 1)
        (physIterKernel_abs_le S β 1 le_rfl) uAbs := by
    rw [hker_T, gaugeProjL2_comp_transferOpL2_pow S β 1 le_rfl]
  have hpt_ae : ∀ᵐ x ∂(sliceHaar S),
      ‖(markedStepOpL2 S β F u) x‖ ≤ ‖F.bound * (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S)) x‖ := by
    have h1 := kernelOp_coeFn_ae (sliceHaar S) (markedStepKernel S β F)
      (measurable_markedStepKernel S β F)
      (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
      (markedStepKernel_abs_le_const S β F) u
    have h2 := kernelOp_coeFn_ae (sliceHaar S) (physIterKernel S β 1)
      (measurable_physIterKernel S β 1 le_rfl)
      (pow_nonneg (kernelCMax_pos S |β|).le 1)
      (physIterKernel_abs_le S β 1 le_rfl) uAbs
    rw [← hker_T_eq] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    have hx1' : (markedStepOpL2 S β F u) x =
        ∫ y, markedStepKernel S β F (x, y) * u y ∂(sliceHaar S) := by
      change (kernelOp (sliceHaar S) (markedStepKernel S β F) _ _ _ u) x = _
      rw [hx1, L2.inner_def]
      refine integral_congr_ae ?_
      have hslice : (kernelSlice (sliceHaar S) (markedStepKernel S β F)
          (measurable_markedStepKernel S β F)
          (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
          (markedStepKernel_abs_le_const S β F) x) =ᵐ[sliceHaar S]
          fun y => markedStepKernel S β F (x, y) := MemLp.coeFn_toLp _
      filter_upwards [hslice] with y hy
      rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]
    have hx2' : (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S)) x =
        ∫ y, physIterKernel S β 1 (x, y) * uAbs y ∂(sliceHaar S) := by
      rw [hx2, L2.inner_def]
      refine integral_congr_ae ?_
      have hslice : (kernelSlice (sliceHaar S) (physIterKernel S β 1)
          (measurable_physIterKernel S β 1 le_rfl)
          (pow_nonneg (kernelCMax_pos S |β|).le 1)
          (physIterKernel_abs_le S β 1 le_rfl) x) =ᵐ[sliceHaar S]
          fun y => physIterKernel S β 1 (x, y) := MemLp.coeFn_toLp _
      filter_upwards [hslice] with y hy
      rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]
    rw [hx1', hx2', Real.norm_eq_abs, Real.norm_eq_abs]
    have hK_nn : ∀ y, 0 ≤ physIterKernel S β 1 (x, y) := fun y =>
      (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) 1)
        (physIterKernel_bounds S β 1 le_rfl x y).1).le
    have hRHS_nn : 0 ≤ F.bound * ∫ y, physIterKernel S β 1 (x, y) * uAbs y ∂(sliceHaar S) := by
      refine mul_nonneg F.bound_nonneg (integral_nonneg_of_ae ?_)
      filter_upwards [huAbs_ae] with y hy
      rw [hy]
      exact mul_nonneg (hK_nn y) (abs_nonneg _)
    rw [abs_of_nonneg hRHS_nn, ← integral_const_mul]
    have hint_L : Integrable (fun y => |markedStepKernel S β F (x, y) * u y|) (sliceHaar S) := by
      have hm : AEStronglyMeasurable (fun y => |markedStepKernel S β F (x, y) * u y|) (sliceHaar S) :=
        (((measurable_markedStepKernel S β F).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable u)).norm
      have hdom : Integrable (fun y => (F.bound * kernelCMax S |β|) * |u y|) (sliceHaar S) :=
        ((Lp.memLp u).integrable one_le_two).norm.const_mul _
      refine hdom.mono' hm (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (markedStepKernel_abs_le_const S β F x y) (abs_nonneg _)
    have hint_R : Integrable (fun y => F.bound * (physIterKernel S β 1 (x, y) * uAbs y)) (sliceHaar S) := by
      have hm : AEStronglyMeasurable (fun y => F.bound * (physIterKernel S β 1 (x, y) * uAbs y)) (sliceHaar S) :=
        aestronglyMeasurable_const.mul
          (((measurable_physIterKernel S β 1 le_rfl).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable uAbs))
      have hdom : Integrable (fun y => (F.bound * kernelCMax S |β|) * |uAbs y|) (sliceHaar S) :=
        ((Lp.memLp uAbs).integrable one_le_two).norm.const_mul _
      refine hdom.mono' hm (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg F.bound_nonneg]
      have hbd := physIterKernel_abs_le S β 1 le_rfl x y
      rw [pow_one] at hbd
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)) F.bound_nonneg
    calc |∫ y, markedStepKernel S β F (x, y) * u y ∂(sliceHaar S)|
        ≤ ∫ y, |markedStepKernel S β F (x, y) * u y| ∂(sliceHaar S) := abs_integral_le_integral_abs
      _ ≤ ∫ y, F.bound * (physIterKernel S β 1 (x, y) * uAbs y) ∂(sliceHaar S) := by
          refine integral_mono_ae hint_L hint_R ?_
          filter_upwards [huAbs_ae] with y hy
          rw [hy, abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (markedStepKernel_abs_le_physIterKernel S β F x y) (abs_nonneg _)
  have hnorm_le : ‖markedStepOpL2 S β F u‖ ≤ ‖F.bound • (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S))‖ := by
    have hsmul_ae : (F.bound • (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S))) =ᵐ[sliceHaar S]
        fun x => F.bound * (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S)) x :=
      Lp.coeFn_smul F.bound (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S))
    have hpt2 : ∀ᵐ x ∂(sliceHaar S),
        ‖(markedStepOpL2 S β F u) x‖ ≤
          ‖(F.bound • (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S))) x‖ := by
      filter_upwards [hpt_ae, hsmul_ae] with x hx1 hx2
      rwa [hx2]
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae hpt2)
  calc ‖markedStepOpL2 S β F u‖
      ≤ ‖F.bound • (physTransferOpL2 S β g : Lp ℝ 2 (sliceHaar S))‖ := hnorm_le
    _ = F.bound * ‖physTransferOpL2 S β g‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg F.bound_nonneg]; rfl
    _ ≤ F.bound * (E.r0 * ‖g‖) :=
        mul_le_mul_of_nonneg_left (physTransferOpL2_norm_le S hβ E g) F.bound_nonneg
    _ ≤ F.bound * (E.r0 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_norm E.r0_pos.le) F.bound_nonneg
    _ = F.bound * E.r0 * ‖u‖ := by ring

/-- Normalized one-step marked operator `A_norm := r0⁻¹ • A_F : physSubspace S →L[ℝ] physSubspace S`. -/
def markedStepNormPhysOp (β : ℝ) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F) :
    physSubspace S →L[ℝ] physSubspace S :=
  E.r0⁻¹ • markedStepPhysOp S β F hF

/-- **Mesh-Independent Operator Norm Bound for Bare Marks:**
`‖markedStepNormPhysOp S β E F hF x‖ ≤ F.bound * ‖x‖`. -/
theorem markedStepNormPhysOp_norm_le {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F) (x : physSubspace S) :
    ‖markedStepNormPhysOp S β E F hF x‖ ≤ F.bound * ‖x‖ := by
  change ‖E.r0⁻¹ • markedStepPhysOp S β F hF x‖ ≤ F.bound * ‖x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr E.r0_pos)]
  have h := markedStepOpL2_norm_le S hβ E F x.1
  calc E.r0⁻¹ * ‖markedStepPhysOp S β F hF x‖
      = E.r0⁻¹ * ‖markedStepOpL2 S β F x.1‖ := rfl
    _ ≤ E.r0⁻¹ * (F.bound * E.r0 * ‖x‖) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr E.r0_pos).le
    _ = F.bound * ‖x‖ := by field_simp [E.r0_pos.ne']

/-- Exact adjoint identity for the normalized marked operator. -/
theorem markedStepNormPhysOp_adjoint (β : ℝ) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F) (x y : physSubspace S) :
    ⟪markedStepNormPhysOp S β E (reflectTwoSliceMark S F) hF.reflect x, y⟫ =
      ⟪x, markedStepNormPhysOp S β E F hF y⟫ := by
  have hL : ⟪markedStepNormPhysOp S β E (reflectTwoSliceMark S F) hF.reflect x, y⟫ =
      E.r0⁻¹ * ⟪markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect x, y⟫ := by
    change ⟪E.r0⁻¹ • (markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect x), y⟫ = _
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
  have hR : ⟪x, markedStepNormPhysOp S β E F hF y⟫ =
      E.r0⁻¹ * ⟪x, markedStepPhysOp S β F hF y⟫ := by
    change ⟪x, E.r0⁻¹ • (markedStepPhysOp S β F hF y)⟫ = _
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  rw [hL, hR, markedStepPhysOp_adjoint]

/-- Eigenbasis transition weights `w_F j i = ⟪e_j, A_norm e_i⟫²` for a bounded two-slice mark. -/
def twoSliceMarkWeights {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    (j i : physPosIdx S hβ) : ℝ :=
  ⟪physEigenvec S hβ j.1, markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1)⟫ ^ 2

lemma twoSliceMarkWeights_nonneg {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    (j i : physPosIdx S hβ) :
    0 ≤ twoSliceMarkWeights S hβ E F hF j i :=
  sq_nonneg _

/-- Exact adjoint weight reversal: reflecting `F` transposes `twoSliceMarkWeights` into `adjW`. -/
theorem twoSliceMarkWeights_reflect {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    (j i : physPosIdx S hβ) :
    twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect j i =
      BridgeTwoMarkedThermalToVacuum.adjW (twoSliceMarkWeights S hβ E F hF) j i := by
  unfold twoSliceMarkWeights BridgeTwoMarkedThermalToVacuum.adjW
  rw [real_inner_comm, markedStepNormPhysOp_adjoint]

/-- Uniform column-sum bound `col w_F i ≤ ‖A_norm e_i‖² ≤ F.bound²`. -/
theorem twoSliceMarkWeights_col_le {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    (i : physPosIdx S hβ) :
    BridgeTwoMarkedThermalToVacuum.col (twoSliceMarkWeights S hβ E F hF) i ≤
        ‖markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1)‖ ^ 2 ∧
      ‖markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1)‖ ^ 2 ≤ F.bound ^ 2 := by
  have hspec := physTransferOpL2_spectral S hβ
  have hparseval := physTransferOpL2_endpoint_parseval_split S hβ
    (markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1))
  have hcol_eq : BridgeTwoMarkedThermalToVacuum.col (twoSliceMarkWeights S hβ E F hF) i =
      ∑' j : physPosIdx S hβ,
        ⟪physEigenvec S hβ j.1, markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1)⟫ ^ 2 := rfl
  constructor
  · rw [hcol_eq]
    obtain ⟨_, _, _, _, hker_nn, hsplit⟩ := hparseval
    linarith
  · have h1 := markedStepNormPhysOp_norm_le S hβ E F hF (physEigenvec S hβ i.1)
    have hunit : ‖physEigenvec S hβ i.1‖ = 1 := hspec.2.2.2.2.1.1 i
    rw [hunit, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Uniform row-sum bound `∑' i, w_F j i ≤ F.bound²` (via `reflectTwoSliceMark`, no self-adjointness). -/
theorem twoSliceMarkWeights_row_le {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    (j : physPosIdx S hβ) :
    (∑' i : physPosIdx S hβ, twoSliceMarkWeights S hβ E F hF j i) ≤ F.bound ^ 2 := by
  have hrew : (fun i : physPosIdx S hβ => twoSliceMarkWeights S hβ E F hF j i) =
      fun i => twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect i j := by
    funext i
    exact (twoSliceMarkWeights_reflect S hβ E F hF i j).symm
  rw [hrew]
  have hcol := twoSliceMarkWeights_col_le S hβ E (reflectTwoSliceMark S F) hF.reflect j
  exact hcol.1.trans hcol.2

end MarkedStepOperatorAndWeights

-- ============================================================================
-- Section 3: Actual All-Links 4D Periodic Wilson Two-Slice Marked Integral,
--            `R = Θ - 2` Interior H0 Identity, and `t = 0` Endpoint Split
-- ============================================================================

section AllLinksTwoSliceMarkedH0

variable (S : SpatialSlice)

/-- **Actual All-Links 4D Periodic Wilson Two-Slice (`d = 1`) Marked Integral:**
On a periodic 4D lattice of temporal period `Θ ≥ 4` (`R = Θ - 2 ≥ 2`) and separation `t` with
`t + 2 < Θ` (covering both `t = 0` and all interior `1 ≤ t ≤ R - 1`), inserts the time-reflected
mark `reflectTwoSliceMark S F` on step `0 → 1` and the forward mark `F` on step `(t + 1) → (t + 2)`
into the all-links 4D periodic Wilson integral.
For `1 ≤ t ≤ Θ - 3`, this insertion order yields
`Tr(T^{R - t} A_F^* T^t A_F) = E.r0 ^ Θ * perNum E w_F R t`
(matching `BridgeTwoMarkedThermalToVacuum.perNum` and `D^vac(t) = ⟨A_norm ψ₀, T_norm^t A_norm ψ₀⟩`). -/
def full4DTwoSliceMarkedIntegral (β : ℝ) (F : BoundedTwoSliceMark S)
    (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) : ℝ :=
  ∫ p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ,
    (reflectTwoSliceMark S F).toFun (p.1 0) (p.2 0) (p.1 ⟨1, by omega⟩) *
    F.toFun (p.1 ⟨t + 1, by omega⟩) (p.2 ⟨t + 1, by omega⟩) (p.1 ⟨t + 2, by omega⟩) *
    Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2)
    ∂(full4DPeriodicHaar S Θ)

/-- Reversed-order all-links two-slice marked integral (`F` on step `0 → 1`, `reflectTwoSliceMark S F`
on step `(t + 1) → (t + 2)`), corresponding to `Tr(T^{R - t} A_F T^t A_F^*)` and `adjW w_F`. -/
def full4DTwoSliceMarkedIntegralReversed (β : ℝ) (F : BoundedTwoSliceMark S)
    (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) : ℝ :=
  ∫ p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ,
    F.toFun (p.1 0) (p.2 0) (p.1 ⟨1, by omega⟩) *
    (reflectTwoSliceMark S F).toFun (p.1 ⟨t + 1, by omega⟩) (p.2 ⟨t + 1, by omega⟩)
      (p.1 ⟨t + 2, by omega⟩) *
    Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2)
    ∂(full4DPeriodicHaar S Θ)

/-- Reversing the insertion order is literally replacing `F` by `reflectTwoSliceMark S F`
(hence transposing `w_F` to `adjW w_F`). -/
theorem full4DTwoSliceMarkedIntegralReversed_eq_reflect (β : ℝ) (F : BoundedTwoSliceMark S)
    (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) :
    full4DTwoSliceMarkedIntegralReversed S β F Θ t ht =
      full4DTwoSliceMarkedIntegral S β (reflectTwoSliceMark S F) Θ t ht := by
  unfold full4DTwoSliceMarkedIntegralReversed full4DTwoSliceMarkedIntegral
  rw [reflectTwoSliceMark_involutive]

/-- Seam-gauge `Θ`-slice integral with temporal links inside both marks gauge-fixed to `1`. -/
def twoSliceSeamRSliceIntegral (β : ℝ) (F : BoundedTwoSliceMark S)
    (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) : ℝ :=
  ∫ g : GaugeGroup S,
    ∫ U : Fin Θ → SpatialConfig S,
      (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
      F.toFun (U ⟨t + 1, by omega⟩) (fun _ => 1) (U ⟨t + 2, by omega⟩) *
      (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
      ∂(periodicSliceHaar S Θ) ∂(gaugeHaar S)

/-- **Step 3A (All-Links Temporal-Gauge Pushforward for Two-Slice Marks):**
Composes `full4DPeriodic_integral_eq_seamGauge_integral` with `IsTwoSliceGaugeInvariant S F` on
steps `0 → 1` and `(t + 1) → (t + 2)` (neither touches the seam step `Θ - 1 → 0` because
`t + 2 < Θ`), eliminating all temporal links inside both marks. -/
theorem full4DTwoSliceMarkedIntegral_eq_seamRSlice (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) :
    full4DTwoSliceMarkedIntegral S β F Θ t ht =
      twoSliceSeamRSliceIntegral S β F Θ t ht := by
  let h0 : (0 : Fin Θ).val + 1 < Θ := by simp; omega
  let ht1 : (⟨t + 1, by omega⟩ : Fin Θ).val + 1 < Θ := by dsimp; omega
  have h0_succ : ((0 : Fin Θ) + 1) = ⟨1, by omega⟩ := by
    ext
    have h1 : (1 : Fin Θ).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_zero, h1, zero_add, Nat.mod_eq_of_lt (by omega)]
  have ht1_succ : ((⟨t + 1, by omega⟩ : Fin Θ) + 1) = ⟨t + 2, by omega⟩ := by
    ext
    have h1 : (1 : Fin Θ).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
  let G : (Fin Θ → SpatialConfig S) × GaugeGroup S → ℝ := fun q =>
    (reflectTwoSliceMark S F).toFun (q.1 0) (fun _ => 1) (q.1 ⟨1, by omega⟩) *
    F.toFun (q.1 ⟨t + 1, by omega⟩) (fun _ => 1) (q.1 ⟨t + 2, by omega⟩) *
    Real.exp (β * seamGaugePeriodicAction S Θ q.2 q.1)
  have hG_meas : Measurable G := by
    have hm1 : Measurable (fun q : (Fin Θ → SpatialConfig S) × GaugeGroup S =>
        (reflectTwoSliceMark S F).toFun (q.1 0) (fun _ => 1) (q.1 ⟨1, by omega⟩)) := by
      have hm_arg : Measurable (fun q : (Fin Θ → SpatialConfig S) × GaugeGroup S =>
          ((q.1 0, (fun _ : S.Site => (1 : SU2Mat))), q.1 ⟨1, by omega⟩)) :=
        (((measurable_pi_apply (0 : Fin Θ)).comp measurable_fst).prodMk measurable_const).prodMk
          ((measurable_pi_apply (⟨1, by omega⟩ : Fin Θ)).comp measurable_fst)
      exact (reflectTwoSliceMark S F).measurable'.comp hm_arg
    have hm2 : Measurable (fun q : (Fin Θ → SpatialConfig S) × GaugeGroup S =>
        F.toFun (q.1 ⟨t + 1, by omega⟩) (fun _ => 1) (q.1 ⟨t + 2, by omega⟩)) := by
      have hm_arg : Measurable (fun q : (Fin Θ → SpatialConfig S) × GaugeGroup S =>
          ((q.1 ⟨t + 1, by omega⟩, (fun _ : S.Site => (1 : SU2Mat))), q.1 ⟨t + 2, by omega⟩)) :=
        (((measurable_pi_apply (⟨t + 1, by omega⟩ : Fin Θ)).comp measurable_fst).prodMk
            measurable_const).prodMk
          ((measurable_pi_apply (⟨t + 2, by omega⟩ : Fin Θ)).comp measurable_fst)
      exact F.measurable'.comp hm_arg
    exact (hm1.mul hm2).mul (measurable_exp_seamGaugePeriodicAction_pair S β Θ)
  have hG_int : Integrable G ((periodicSliceHaar S Θ).prod (seamGaugeHaar S)) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable
      (F.bound * F.bound * (kernelCMax S |β|) ^ Θ) (Eventually.of_forall fun q => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      ← seamGaugeKernelProduct_eq_exp_action S β Θ q.2 q.1]
    have hprod_le : (∏ k : Fin Θ, wilsonTransferKernel S β (q.1 k) (seamNextSlice S Θ q.2 q.1 k)) ≤
        (kernelCMax S |β|) ^ Θ := by
      calc ∏ k : Fin Θ, wilsonTransferKernel S β (q.1 k) (seamNextSlice S Θ q.2 q.1 k)
          ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
            Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ Θ := by simp
    exact mul_le_mul
      (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
        (abs_nonneg _) F.bound_nonneg)
      hprod_le
      (Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le)
      (mul_nonneg F.bound_nonneg F.bound_nonneg)
  have hpush := full4DPeriodic_integral_eq_seamGauge_integral S Θ G hG_int
  have hpt : ∀ p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ,
      (reflectTwoSliceMark S F).toFun (p.1 0) (p.2 0) (p.1 ⟨1, by omega⟩) *
      F.toFun (p.1 ⟨t + 1, by omega⟩) (p.2 ⟨t + 1, by omega⟩) (p.1 ⟨t + 2, by omega⟩) *
      Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2) =
      G (temporalGaugeMap S Θ p) := by
    intro ⟨U, V⟩
    dsimp only [G, temporalGaugeMap]
    have hmark0 : (reflectTwoSliceMark S F).toFun
          (gaugeFixedSpatial S Θ V U 0) (fun _ => 1) (gaugeFixedSpatial S Θ V U ⟨1, by omega⟩) =
        (reflectTwoSliceMark S F).toFun (U 0) (V 0) (U ⟨1, by omega⟩) := by
      have hg1 : sliceGaugePrefix S Θ V ⟨1, by omega⟩ =
          fun s => sliceGaugePrefix S Θ V 0 s * V 0 s := by
        funext s; rw [← h0_succ]; exact sliceGaugePrefix_step S Θ V 0 h0 s
      have h1 : (fun s : S.Site =>
            sliceGaugePrefix S Θ V 0 s * V 0 s * (sliceGaugePrefix S Θ V ⟨1, by omega⟩ s)⁻¹) =
          fun _ => 1 := by
        funext s; rw [hg1]; simp
      have hgi := IsTwoSliceGaugeInvariant.reflect S hF
        (sliceGaugePrefix S Θ V 0) (sliceGaugePrefix S Θ V ⟨1, by omega⟩)
        (U 0) (V 0) (U ⟨1, by omega⟩)
      rw [h1] at hgi
      exact hgi
    have hmarkt : F.toFun (gaugeFixedSpatial S Θ V U ⟨t + 1, by omega⟩) (fun _ => 1)
          (gaugeFixedSpatial S Θ V U ⟨t + 2, by omega⟩) =
        F.toFun (U ⟨t + 1, by omega⟩) (V ⟨t + 1, by omega⟩) (U ⟨t + 2, by omega⟩) := by
      have hg2 : sliceGaugePrefix S Θ V ⟨t + 2, by omega⟩ =
          fun s => sliceGaugePrefix S Θ V ⟨t + 1, by omega⟩ s * V ⟨t + 1, by omega⟩ s := by
        funext s; rw [← ht1_succ]; exact sliceGaugePrefix_step S Θ V ⟨t + 1, by omega⟩ ht1 s
      have h1 : (fun s : S.Site =>
            sliceGaugePrefix S Θ V ⟨t + 1, by omega⟩ s * V ⟨t + 1, by omega⟩ s *
              (sliceGaugePrefix S Θ V ⟨t + 2, by omega⟩ s)⁻¹) = fun _ => 1 := by
        funext s; rw [hg2]; simp
      have hgi := hF (sliceGaugePrefix S Θ V ⟨t + 1, by omega⟩)
        (sliceGaugePrefix S Θ V ⟨t + 2, by omega⟩)
        (U ⟨t + 1, by omega⟩) (V ⟨t + 1, by omega⟩) (U ⟨t + 2, by omega⟩)
      rw [h1] at hgi
      exact hgi
    rw [hmark0, hmarkt, full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
  unfold full4DTwoSliceMarkedIntegral twoSliceSeamRSliceIntegral
  simp_rw [hpt]
  rw [hpush]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only [G]
  rw [← seamGaugeKernelProduct_eq_exp_action]

/-- Simultaneous gauge invariance of `iterKernel S β n` (`n ≥ 1`). -/
lemma iterKernel_simultaneous_gauge_invariant (β : ℝ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (g : GaugeGroup S) (x y : SpatialConfig S),
      iterKernel S β n (gaugeAct S g x) (gaugeAct S g y) = iterKernel S β n x y
  | 0, hn, _, _, _ => absurd hn (by omega)
  | 1, _, g, x, y => wilsonTransferKernel_gauge_invariant S β g x y
  | n + 2, _, g, x, y => by
    rw [iterKernel_add S β (n + 1) 1 (by omega) le_rfl (gaugeAct S g x) (gaugeAct S g y),
      iterKernel_add S β (n + 1) 1 (by omega) le_rfl x y]
    have hmp := measurePreserving_gaugeAct S g
    have hm : Measurable (fun W : SpatialConfig S =>
        iterKernel S β (n + 1) (gaugeAct S g x) W * iterKernel S β 1 W (gaugeAct S g y)) :=
      ((iterKernel_bounds_and_meas S β (n + 1) (by omega)).1.comp
          (measurable_const.prodMk measurable_id)).mul
        (measurable_wilsonTransferKernel_comp S β measurable_id measurable_const)
    have hmap := integral_map (μ := sliceHaar S)
      (f := fun W => iterKernel S β (n + 1) (gaugeAct S g x) W * iterKernel S β 1 W (gaugeAct S g y))
      (φ := gaugeAct S g) hmp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    dsimp only
    rw [iterKernel_simultaneous_gauge_invariant β (n + 1) (by omega) g x W,
      iterKernel_simultaneous_gauge_invariant β 1 le_rfl g W y]

/-- Helper: `physIterKernel S β n` is gauge-invariant in BOTH arguments (`n ≥ 1`). -/
lemma physIterKernel_gauge_invariant (β : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (g₀ g₁ : GaugeGroup S) (x y : SpatialConfig S) :
    physIterKernel S β n (gaugeAct S g₀ x, gaugeAct S g₁ y) = physIterKernel S β n (x, y) := by
  unfold physIterKernel
  dsimp only
  let φ : GaugeGroup S → GaugeGroup S := fun h s => g₀ s * h s * (g₁ s)⁻¹
  have hmp : MeasurePreserving φ (gaugeHaar S) (gaugeHaar S) := by
    have hcomp : φ = (fun h s => h s * (g₁ s)⁻¹) ∘ (fun h s => g₀ s * h s) := by
      funext h s; rfl
    rw [hcomp]
    exact (measurePreserving_gaugeHaar_mulRight S (fun s => (g₁ s)⁻¹)).comp
      (measurePreserving_gaugeHaar_mulLeft S g₀)
  have hm : Measurable (fun h : GaugeGroup S =>
      iterKernel S β n (gaugeAct S g₀ x) (gaugeAct S h (gaugeAct S g₁ y))) :=
    (iterKernel_bounds_and_meas S β n hn).1.comp
      (measurable_const.prodMk (measurable_gaugeAct_of_right S (gaugeAct S g₁ y)))
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun h : GaugeGroup S =>
      iterKernel S β n (gaugeAct S g₀ x) (gaugeAct S h (gaugeAct S g₁ y)))
    (φ := φ) hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  dsimp only
  have hact : gaugeAct S (φ h) (gaugeAct S g₁ y) = gaugeAct S g₀ (gaugeAct S h y) := by
    rw [← gaugeAct_mul, ← gaugeAct_mul]
    funext e
    simp [gaugeAct, φ, mul_assoc]
  rw [hact, iterKernel_simultaneous_gauge_invariant S β n hn g₀]

/-- Helper: upgrading a gauge-fixed mark `F(x, 1, y) * K(x, y)` integrated against any
right-gauge-invariant bounded measurable function `h(y)` to `markedStepKernel S β F (x, y)`. -/
lemma integral_mark_one_eq_markedStepKernel_right (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (x : SpatialConfig S)
    (h : SpatialConfig S → ℝ) (hmh : Measurable h) {Bh : ℝ} (_hBh0 : 0 ≤ Bh)
    (hBh : ∀ y, |h y| ≤ Bh) (hgi : ∀ g y, h (gaugeAct S g y) = h y) :
    (∫ y, F.toFun x (fun _ => 1) y * wilsonTransferKernel S β x y * h y ∂(sliceHaar S)) =
      ∫ y, markedStepKernel S β F (x, y) * h y ∂(sliceHaar S) := by
  have hint_prod : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      F.toFun x p.2 p.1 * wilsonTransferKernel S β x (gaugeAct S p.2 p.1) * h p.1)
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hmF : Measurable (fun p : SpatialConfig S × GaugeGroup S => F.toFun x p.2 p.1) :=
      F.measurable'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    have hm_ga : Measurable (fun p : SpatialConfig S × GaugeGroup S => gaugeAct S p.2 p.1) := by
      refine measurable_pi_lambda _ fun e => ?_
      exact (((measurable_pi_apply (S.src e)).comp measurable_snd).mul
        ((measurable_pi_apply e).comp measurable_fst)).mul
        (((measurable_pi_apply (S.dst e)).comp measurable_snd).inv)
    have hmK : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        wilsonTransferKernel S β x (gaugeAct S p.2 p.1)) :=
      measurable_wilsonTransferKernel_comp S β measurable_const hm_ga
    refine Integrable.of_bound ((hmF.mul hmK).mul (hmh.comp measurable_fst)).aestronglyMeasurable
      (F.bound * kernelCMax S |β| * Bh) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
    exact mul_le_mul
      (mul_le_mul (F.abs_le _ _ _) (wilsonTransferKernel_bounds_abs S β _ _).2
        (wilsonTransferKernel_pos S β _ _).le F.bound_nonneg)
      (hBh _) (abs_nonneg _) (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
  have hRHS : (∫ y, markedStepKernel S β F (x, y) * h y ∂(sliceHaar S)) =
      ∫ v, ∫ y, F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) * h y
        ∂(sliceHaar S) ∂(gaugeHaar S) := by
    have h1 : (∫ y, markedStepKernel S β F (x, y) * h y ∂(sliceHaar S)) =
        ∫ y, ∫ v, F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) * h y
          ∂(gaugeHaar S) ∂(sliceHaar S) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      unfold markedStepKernel
      dsimp only
      rw [← integral_mul_const]
    rw [h1, integral_integral_swap hint_prod]
  rw [hRHS]
  have hinner : ∀ v : GaugeGroup S,
      (∫ y, F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) * h y ∂(sliceHaar S)) =
      ∫ y, F.toFun x (fun _ => 1) y * wilsonTransferKernel S β x y * h y ∂(sliceHaar S) := by
    intro v
    have hmp := measurePreserving_gaugeAct S (fun s => (v s)⁻¹)
    have hm : Measurable (fun y : SpatialConfig S =>
        F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) * h y) :=
      ((F.measurable'.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)).mul
        (measurable_wilsonTransferKernel_comp S β measurable_const
          (measurePreserving_gaugeAct S v).measurable)).mul hmh
    have hmap := integral_map (μ := sliceHaar S)
      (f := fun y => F.toFun x v y * wilsonTransferKernel S β x (gaugeAct S v y) * h y)
      (φ := gaugeAct S (fun s => (v s)⁻¹)) hmp.measurable.aemeasurable hm.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hcancel : gaugeAct S v (gaugeAct S (fun s => (v s)⁻¹) y) = y := by
      rw [← gaugeAct_mul]; funext e; simp [gaugeAct]
    have hFv : F.toFun x v (gaugeAct S (fun s => (v s)⁻¹) y) = F.toFun x (fun _ => 1) y := by
      have h1 := hF (fun _ => 1) v x v (gaugeAct S (fun s => (v s)⁻¹) y)
      have hx1 : gaugeAct S (fun _ => 1) x = x := by funext e; simp [gaugeAct]
      have hv1 : (fun s : S.Site => (1 : SU2Mat) * v s * (v s)⁻¹) = fun _ => 1 := by
        funext s; simp
      rw [hx1, hv1, hcancel] at h1
      exact h1.symm
    rw [hFv, hcancel, hgi]
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- Helper: upgrading a gauge-fixed mark `F(x, 1, y) * K(x, y)` integrated over `x` against any
left-gauge-invariant bounded measurable function `h(x)` to `markedStepKernel S β F (x, y)`. -/
lemma integral_mark_one_eq_markedStepKernel_left (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) (y : SpatialConfig S)
    (h : SpatialConfig S → ℝ) (hmh : Measurable h) {Bh : ℝ} (hBh0 : 0 ≤ Bh)
    (hBh : ∀ x, |h x| ≤ Bh) (hgi : ∀ g x, h (gaugeAct S g x) = h x) :
    (∫ x, F.toFun x (fun _ => 1) y * wilsonTransferKernel S β x y * h x ∂(sliceHaar S)) =
      ∫ x, markedStepKernel S β F (x, y) * h x ∂(sliceHaar S) := by
  have h1 := integral_mark_one_eq_markedStepKernel_right S β (reflectTwoSliceMark S F) hF.reflect
    y h hmh hBh0 hBh hgi
  have hLHS : (∫ x, (reflectTwoSliceMark S F).toFun y (fun _ => 1) x *
        wilsonTransferKernel S β y x * h x ∂(sliceHaar S)) =
      ∫ x, F.toFun x (fun _ => 1) y * wilsonTransferKernel S β x y * h x ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hinv1 : (fun _ : S.Site => (1 : SU2Mat)⁻¹) = fun _ => 1 := by funext s; simp
    change F.toFun x (fun _ => (1 : SU2Mat)⁻¹) y * wilsonTransferKernel S β y x * h x = _
    rw [hinv1, wilsonTransferKernel_symm]
  have hRHS : (∫ x, markedStepKernel S β (reflectTwoSliceMark S F) (y, x) * h x ∂(sliceHaar S)) =
      ∫ x, markedStepKernel S β F (x, y) * h x ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [markedStepKernel_reflect]
  rw [← hLHS, ← hRHS]
  exact h1

/-- Exact 4-slice cyclic marked kernel integral for `1 ≤ t`, `t + 2 < Θ` (`R = Θ - 2 ≥ 2`). -/
def twoSliceFourSliceIntegral (β : ℝ) (F : BoundedTwoSliceMark S) (Θ t : ℕ) : ℝ :=
  ∫ U₀ : SpatialConfig S,
    ∫ U₁ : SpatialConfig S,
      ∫ U₂ : SpatialConfig S,
        ∫ U₃ : SpatialConfig S,
          markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
          iterKernel S β t U₁ U₂ *
          markedStepKernel S β F (U₂, U₃) *
          physIterKernel S β (Θ - 2 - t) (U₃, U₀)
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)

/-- Fixed-`g` reduction of the `Θ`-slice seam integral to a 4-slice integral over `(U₀, U₁, U₂, U₃)`
by splitting `Fin Θ` into the two exterior legs of lengths `t` and `Θ - 2 - t`. -/
private lemma twoSliceSeamRSlice_fix_g (β : ℝ) (F : BoundedTwoSliceMark S)
    {Θ t : ℕ} [NeZero Θ] (ht : 1 ≤ t) (htΘ : t + 2 < Θ) (g : GaugeGroup S) :
    (∫ U : Fin Θ → SpatialConfig S,
      (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
      F.toFun (U ⟨t + 1, by omega⟩) (fun _ => 1) (U ⟨t + 2, by omega⟩) *
      (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
      ∂(periodicSliceHaar S Θ)) =
    ∫ U₀ : SpatialConfig S, ∫ U₁ : SpatialConfig S, ∫ U₂ : SpatialConfig S, ∫ U₃ : SpatialConfig S,
      (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
      iterKernel S β t U₁ U₂ *
      (F.toFun U₂ (fun _ => 1) U₃ * wilsonTransferKernel S β U₂ U₃ *
        iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
      ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
  have hRt : 1 ≤ Θ - 2 - t := by omega
  set t₁ : ℕ := t - 1
  set t₂ : ℕ := Θ - 2 - t - 1
  have ht_eq : t₁ + 1 = t := by omega
  have hRt_eq : t₂ + 1 = Θ - 2 - t := by omega
  have hΘ_eq : (t₁ + 2) + (t₂ + 2) = Θ := by omega
  let eCast : Fin ((t₁ + 2) + (t₂ + 2)) ≃ Fin Θ := finCongr hΘ_eq
  let eLeg1 : (Fin (t₁ + 2) → SpatialConfig S) ≃ᵐ
      SpatialConfig S × (SpatialConfig S × (Fin t₁ → SpatialConfig S)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 2) => SpatialConfig S) 0).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0))
  let eLeg2 : (Fin (t₂ + 2) → SpatialConfig S) ≃ᵐ
      SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 2) => SpatialConfig S) 0).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0))
  let eΘ : (Fin Θ → SpatialConfig S) ≃ᵐ
      (SpatialConfig S × (SpatialConfig S × (Fin t₁ → SpatialConfig S))) ×
      (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) :=
    ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast).symm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialConfig S)))).trans
    (eLeg1.prodCongr eLeg2)
  have heLeg1_mp : MeasurePreserving eLeg1 (Measure.pi fun _ : Fin (t₁ + 2) => sliceHaar S)
      ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₁))) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (t₁ + 2) => sliceHaar S) 0).trans
      ((MeasurePreserving.id (sliceHaar S)).prod
        (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (t₁ + 1) => sliceHaar S) 0))
  have heLeg2_mp : MeasurePreserving eLeg2 (Measure.pi fun _ : Fin (t₂ + 2) => sliceHaar S)
      ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (t₂ + 2) => sliceHaar S) 0).trans
      ((MeasurePreserving.id (sliceHaar S)).prod
        (MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (t₂ + 1) => sliceHaar S) 0))
  have heΘ_mp : MeasurePreserving eΘ (periodicSliceHaar S Θ)
      (((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₁))).prod
        ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast).symm
        (periodicSliceHaar S Θ)
        (periodicSliceHaar S ((t₁ + 2) + (t₂ + 2))) :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin Θ => sliceHaar S) eCast).symm
    have h2 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv).symm
        (periodicSliceHaar S ((t₁ + 2) + (t₂ + 2)))
        (Measure.pi fun _ : Fin (t₁ + 2) ⊕ Fin (t₂ + 2) => sliceHaar S) :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin ((t₁ + 2) + (t₂ + 2)) => sliceHaar S) finSumFinEquiv).symm
    have h3 := MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin (t₁ + 2) ⊕ Fin (t₂ + 2) => sliceHaar S)
    exact ((h1.trans h2).trans h3).trans (heLeg1_mp.prod heLeg2_mp)
  let mkU := eΘ.symm
  have hmkU_inl : ∀ p (i : Fin (t₁ + 2)),
      mkU p (eCast (finSumFinEquiv (Sum.inl i))) =
        Fin.cons (α := fun _ => SpatialConfig S) p.1.1
          (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2) i := by
    intro p i
    change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
      ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi _).symm (eLeg1.symm p.1, eLeg2.symm p.2)))
      (eCast (finSumFinEquiv (Sum.inl i))) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 2) => SpatialConfig S) 0).symm
      (p.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm
        (p.1.2.1, p.1.2.2))) i = _
    rw [piFinSuccAbove_zero_symm_eq_cons, piFinSuccAbove_zero_symm_eq_cons]
  have hmkU_inr : ∀ p (j : Fin (t₂ + 2)),
      mkU p (eCast (finSumFinEquiv (Sum.inr j))) =
        Fin.cons (α := fun _ => SpatialConfig S) p.2.1
          (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) j := by
    intro p j
    change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
      ((MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
        ((MeasurableEquiv.sumPiEquivProdPi _).symm (eLeg1.symm p.1, eLeg2.symm p.2)))
      (eCast (finSumFinEquiv (Sum.inr j))) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 2) => SpatialConfig S) 0).symm
      (p.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm
        (p.2.2.1, p.2.2.2))) j = _
    rw [piFinSuccAbove_zero_symm_eq_cons, piFinSuccAbove_zero_symm_eq_cons]
  have he_inl : ∀ i : Fin (t₁ + 2), (eCast (finSumFinEquiv (Sum.inl i))).val = i.val :=
    fun i => by simp [eCast]
  have he_inr : ∀ j : Fin (t₂ + 2),
      (eCast (finSumFinEquiv (Sum.inr j))).val = (t₁ + 2) + j.val :=
    fun j => by simp [eCast]
  have hidx0 : eCast (finSumFinEquiv (Sum.inl (0 : Fin (t₁ + 2)))) = 0 := by
    ext; rw [he_inl]; simp
  have hidx1 : eCast (finSumFinEquiv (Sum.inl (Fin.succ (0 : Fin (t₁ + 1))))) = ⟨1, by omega⟩ := by
    ext; rw [he_inl]; simp
  have hidxt1 : eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 2)))) = ⟨t + 1, by omega⟩ := by
    ext; rw [he_inr]; simp; omega
  have hidxt2 : eCast (finSumFinEquiv (Sum.inr (Fin.succ (0 : Fin (t₂ + 1))))) = ⟨t + 2, by omega⟩ := by
    ext; rw [he_inr]; simp; omega
  have h1val : (1 : Fin Θ).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hwt : ∀ p : (SpatialConfig S × (SpatialConfig S × (Fin t₁ → SpatialConfig S))) ×
      (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))),
      (reflectTwoSliceMark S F).toFun (mkU p 0) (fun _ => 1) (mkU p ⟨1, by omega⟩) *
      F.toFun (mkU p ⟨t + 1, by omega⟩) (fun _ => 1) (mkU p ⟨t + 2, by omega⟩) *
      (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)) =
      ((reflectTwoSliceMark S F).toFun p.1.1 (fun _ => 1) p.1.2.1 *
        wilsonTransferKernel S β p.1.1 p.1.2.1 *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2 (Fin.last t₁)) p.2.1)) *
      (F.toFun p.2.1 (fun _ => 1) p.2.2.1 *
        wilsonTransferKernel S β p.2.1 p.2.2.1 *
        (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1))) := by
    intro p
    have hU0 : mkU p 0 = p.1.1 := by rw [← hidx0, hmkU_inl]; simp
    have hU1 : mkU p ⟨1, by omega⟩ = p.1.2.1 := by rw [← hidx1, hmkU_inl]; simp
    have hUt1 : mkU p ⟨t + 1, by omega⟩ = p.2.1 := by rw [← hidxt1, hmkU_inr]; simp
    have hUt2 : mkU p ⟨t + 2, by omega⟩ = p.2.2.1 := by rw [← hidxt2, hmkU_inr]; simp
    rw [hU0, hU1, hUt1, hUt2]
    have hprod_split : (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)) =
        (∏ i : Fin (t₁ + 2), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inl i))))
          (seamNextSlice S Θ g (mkU p) (eCast (finSumFinEquiv (Sum.inl i))))) *
        (∏ j : Fin (t₂ + 2), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inr j))))
          (seamNextSlice S Θ g (mkU p) (eCast (finSumFinEquiv (Sum.inr j))))) := by
      rw [← Fintype.prod_equiv (finSumFinEquiv.trans eCast) _ _ (fun _ => rfl),
        Fintype.prod_sum_type]; rfl
    have hleg1 : (∏ i : Fin (t₁ + 2), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inl i))))
          (seamNextSlice S Θ g (mkU p) (eCast (finSumFinEquiv (Sum.inl i))))) =
        wilsonTransferKernel S β p.1.1 p.1.2.1 *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2 (Fin.last t₁)) p.2.1) := by
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [hmkU_inl]; simp only [Fin.cons_zero]
        have hne : eCast (finSumFinEquiv (Sum.inl (0 : Fin (t₁ + 2)))) + 1 ≠ 0 := by
          intro h; have hv := congrArg Fin.val h
          rw [Fin.val_add, he_inl, h1val, Fin.val_zero, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnext : eCast (finSumFinEquiv (Sum.inl (0 : Fin (t₁ + 2)))) + 1 =
            eCast (finSumFinEquiv (Sum.inl (Fin.succ (0 : Fin (t₁ + 1))))) := by
          ext; rw [Fin.val_add, he_inl, he_inl, h1val, Fin.val_zero, Fin.val_succ, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)]
        unfold seamNextSlice
        rw [if_neg hne, hnext, hmkU_inl]; simp
      · rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) ?_ ?_
        · unfold openPathWeight
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [hmkU_inl]; simp only [Fin.cons_succ]
          have hne : eCast (finSumFinEquiv (Sum.inl i.castSucc.succ)) + 1 ≠ 0 := by
            intro h; have hv := congrArg Fin.val h
            rw [Fin.val_add, he_inl, h1val, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hnext : eCast (finSumFinEquiv (Sum.inl i.castSucc.succ)) + 1 =
              eCast (finSumFinEquiv (Sum.inl i.succ.succ)) := by
            ext; rw [Fin.val_add, he_inl, he_inl, h1val, Fin.val_succ, Fin.val_castSucc,
              Fin.val_succ, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]
          unfold seamNextSlice
          rw [if_neg hne, hnext, hmkU_inl]; simp
        · rw [hmkU_inl]; simp only [Fin.cons_succ]
          have hne : eCast (finSumFinEquiv (Sum.inl (Fin.last t₁).succ)) + 1 ≠ 0 := by
            intro h; have hv := congrArg Fin.val h
            rw [Fin.val_add, he_inl, h1val, Fin.val_zero, Fin.val_succ, Fin.val_last,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hnext : eCast (finSumFinEquiv (Sum.inl (Fin.last t₁).succ)) + 1 =
              eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 2)))) := by
            ext; rw [Fin.val_add, he_inl, he_inr, h1val, Fin.val_succ, Fin.val_last, Fin.val_zero,
              Nat.mod_eq_of_lt (by omega)]
          unfold seamNextSlice
          rw [if_neg hne, hnext, hmkU_inr]; simp
    have hleg2 : (∏ j : Fin (t₂ + 2), wilsonTransferKernel S β
          (mkU p (eCast (finSumFinEquiv (Sum.inr j))))
          (seamNextSlice S Θ g (mkU p) (eCast (finSumFinEquiv (Sum.inr j))))) =
        wilsonTransferKernel S β p.2.1 p.2.2.1 *
        (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1)) := by
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [hmkU_inr]; simp only [Fin.cons_zero]
        have hne : eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 2)))) + 1 ≠ 0 := by
          intro h; have hv := congrArg Fin.val h
          rw [Fin.val_add, he_inr, h1val, Fin.val_zero, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hnext : eCast (finSumFinEquiv (Sum.inr (0 : Fin (t₂ + 2)))) + 1 =
            eCast (finSumFinEquiv (Sum.inr (Fin.succ (0 : Fin (t₂ + 1))))) := by
          ext; rw [Fin.val_add, he_inr, he_inr, h1val, Fin.val_zero, Fin.val_succ, Fin.val_zero,
            Nat.mod_eq_of_lt (by omega)]
        unfold seamNextSlice
        rw [if_neg hne, hnext, hmkU_inr]; simp
      · rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) ?_ ?_
        · unfold openPathWeight
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [hmkU_inr]; simp only [Fin.cons_succ]
          have hne : eCast (finSumFinEquiv (Sum.inr j.castSucc.succ)) + 1 ≠ 0 := by
            intro h; have hv := congrArg Fin.val h
            rw [Fin.val_add, he_inr, h1val, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
          have hnext : eCast (finSumFinEquiv (Sum.inr j.castSucc.succ)) + 1 =
              eCast (finSumFinEquiv (Sum.inr j.succ.succ)) := by
            ext; rw [Fin.val_add, he_inr, he_inr, h1val, Fin.val_succ, Fin.val_castSucc,
              Fin.val_succ, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]; omega
          unfold seamNextSlice
          rw [if_neg hne, hnext, hmkU_inr]; simp
        · rw [hmkU_inr]; simp only [Fin.cons_succ]
          have heq0 : eCast (finSumFinEquiv (Sum.inr (Fin.last t₂).succ)) + 1 = 0 := by
            ext
            rw [Fin.val_add, he_inr, h1val, Fin.val_zero, Fin.val_succ, Fin.val_last]
            have hsum : t₁ + 2 + (t₂ + 1) + 1 = Θ := by omega
            rw [hsum, Nat.mod_self]
          unfold seamNextSlice
          rw [if_pos heq0, hU0]
    rw [hprod_split, hleg1, hleg2]; ring
  let G : (Fin Θ → SpatialConfig S) → ℝ := fun U =>
    (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
    F.toFun (U ⟨t + 1, by omega⟩) (fun _ => 1) (U ⟨t + 2, by omega⟩) *
    (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
  have hmG : Measurable G := by
    have hm1 : Measurable (fun U : Fin Θ → SpatialConfig S =>
        (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩)) := by
      have hm_arg : Measurable (fun U : Fin Θ → SpatialConfig S =>
          ((U 0, (fun _ : S.Site => (1 : SU2Mat))), U ⟨1, by omega⟩)) :=
        ((measurable_pi_apply (0 : Fin Θ)).prodMk measurable_const).prodMk
          (measurable_pi_apply (⟨1, by omega⟩ : Fin Θ))
      exact (reflectTwoSliceMark S F).measurable'.comp hm_arg
    have hm2 : Measurable (fun U : Fin Θ → SpatialConfig S =>
        F.toFun (U ⟨t + 1, by omega⟩) (fun _ => 1) (U ⟨t + 2, by omega⟩)) := by
      have hm_arg : Measurable (fun U : Fin Θ → SpatialConfig S =>
          ((U ⟨t + 1, by omega⟩, (fun _ : S.Site => (1 : SU2Mat))), U ⟨t + 2, by omega⟩)) :=
        ((measurable_pi_apply (⟨t + 1, by omega⟩ : Fin Θ)).prodMk measurable_const).prodMk
          (measurable_pi_apply (⟨t + 2, by omega⟩ : Fin Θ))
      exact F.measurable'.comp hm_arg
    refine (hm1.mul hm2).mul (Finset.measurable_prod Finset.univ fun k _ => ?_)
    unfold seamNextSlice
    split_ifs
    · exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k)
        ((measurePreserving_gaugeAct S g).measurable.comp (measurable_pi_apply 0))
    · exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k)
        (measurable_pi_apply (k + 1))
  have hmap : (∫ U, G U ∂(periodicSliceHaar S Θ)) =
      ∫ p, G (mkU p) ∂(((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₁))).prod
        ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
    have h1 := integral_map (μ := ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₁))).prod
        ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))))
      (f := G) (φ := mkU) heΘ_mp.symm.measurable.aemeasurable hmG.aestronglyMeasurable
    rw [heΘ_mp.symm.map_eq] at h1
    exact h1
  change (∫ U, G U ∂(periodicSliceHaar S Θ)) = _
  rw [hmap]
  simp_rw [show ∀ p, G (mkU p) = _ from hwt]
  have hint_prod : Integrable (fun p :
      (SpatialConfig S × (SpatialConfig S × (Fin t₁ → SpatialConfig S))) ×
      (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
      ((reflectTwoSliceMark S F).toFun p.1.1 (fun _ => 1) p.1.2.1 *
        wilsonTransferKernel S β p.1.1 p.1.2.1 *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.1.2.1 p.1.2.2 (Fin.last t₁)) p.2.1)) *
      (F.toFun p.2.1 (fun _ => 1) p.2.2.1 *
        wilsonTransferKernel S β p.2.1 p.2.2.1 *
        (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
            (gaugeAct S g p.1.1))))
      (((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₁))).prod
        ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
    have hm' : Measurable (fun p => G (mkU p)) := hmG.comp eΘ.symm.measurable
    have hm_eq : (fun p => G (mkU p)) = _ := funext hwt
    rw [hm_eq] at hm'
    refine Integrable.of_bound hm'.aestronglyMeasurable
      (F.bound * F.bound * (kernelCMax S |β|) ^ Θ) (Eventually.of_forall fun p => ?_)
    rw [← hwt p, Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    have hprod_le : (∏ k : Fin Θ, |wilsonTransferKernel S β (mkU p k)
          (seamNextSlice S Θ g (mkU p) k)|) ≤ (kernelCMax S |β|) ^ Θ := by
      calc ∏ k : Fin Θ, |wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)|
          ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
              rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
              exact (wilsonTransferKernel_bounds_abs S β _ _).2
        _ = (kernelCMax S |β|) ^ Θ := by simp
    exact mul_le_mul
      (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
        (abs_nonneg _) F.bound_nonneg)
      hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (mul_nonneg F.bound_nonneg F.bound_nonneg)
  rw [integral_prod _ hint_prod]
  have houter1 := hint_prod.integral_prod_left
  rw [integral_prod _ houter1]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  have houter2 : Integrable (fun q : SpatialConfig S × (Fin t₁ → SpatialConfig S) =>
      ∫ r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)),
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) q.1 *
          wilsonTransferKernel S β U₀ q.1 *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₁)) r.1)) *
        (F.toFun r.1 (fun _ => 1) r.2.1 *
          wilsonTransferKernel S β r.1 r.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2 (Fin.last t₂))
              (gaugeAct S g U₀)))
        ∂((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))))
      ((sliceHaar S).prod (pathHaar S t₁)) := by
    -- Bounded measurable on probability space
    have hcons1 : Measurable (fun q : SpatialConfig S × (Fin t₁ → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) := by
      have heq : (fun q : SpatialConfig S × (Fin t₁ → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm := by
        funext q; exact (piFinSuccAbove_zero_symm_eq_cons q).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hcons2 : Measurable (fun r : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) r.1 r.2) := by
      have heq : (fun r : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) r.1 r.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm := by
        funext r; exact (piFinSuccAbove_zero_symm_eq_cons r).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hm_joint : Measurable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
        (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) z.1.1 *
          wilsonTransferKernel S β U₀ z.1.1 *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2 (Fin.last t₁)) z.2.1)) *
        (F.toFun z.2.1 (fun _ => 1) z.2.2.1 *
          wilsonTransferKernel S β z.2.1 z.2.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2 (Fin.last t₂))
              (gaugeAct S g U₀)))) := by
      have h1 : Measurable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
          (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) z.1.1 *
            wilsonTransferKernel S β U₀ z.1.1) :=
        ((reflectTwoSliceMark S F).measurable'.comp
            ((measurable_const.prodMk measurable_const).prodMk (measurable_fst.comp measurable_fst))).mul
          (measurable_wilsonTransferKernel_comp S β measurable_const (measurable_fst.comp measurable_fst))
      have h2 : Measurable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
          (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
          openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2 (Fin.last t₁)) z.2.1) :=
        (Finset.measurable_prod Finset.univ fun i _ =>
            measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply i.castSucc).comp (hcons1.comp measurable_fst))
              ((measurable_pi_apply i.succ).comp (hcons1.comp measurable_fst))).mul
          (measurable_wilsonTransferKernel_comp S β
            ((measurable_pi_apply (Fin.last t₁)).comp (hcons1.comp measurable_fst))
            (measurable_fst.comp measurable_snd))
      have h3 : Measurable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
          (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
          F.toFun z.2.1 (fun _ => 1) z.2.2.1 * wilsonTransferKernel S β z.2.1 z.2.2.1) :=
        (F.measurable'.comp
            (((measurable_fst.comp measurable_snd).prodMk measurable_const).prodMk
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))).mul
          (measurable_wilsonTransferKernel_comp S β
            (measurable_fst.comp measurable_snd)
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      have h4 : Measurable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
          (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
          openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2 (Fin.last t₂))
              (gaugeAct S g U₀)) :=
        (Finset.measurable_prod Finset.univ fun j _ =>
            measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply j.castSucc).comp (hcons2.comp (measurable_snd.comp measurable_snd)))
              ((measurable_pi_apply j.succ).comp (hcons2.comp (measurable_snd.comp measurable_snd)))).mul
          (measurable_wilsonTransferKernel_comp S β
            ((measurable_pi_apply (Fin.last t₂)).comp (hcons2.comp (measurable_snd.comp measurable_snd)))
            measurable_const)
      exact (h1.mul h2).mul (h3.mul h4)
    have hint_joint : Integrable (fun z : (SpatialConfig S × (Fin t₁ → SpatialConfig S)) ×
        (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) z.1.1 *
          wilsonTransferKernel S β U₀ z.1.1 *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.1.1 z.1.2 (Fin.last t₁)) z.2.1)) *
        (F.toFun z.2.1 (fun _ => 1) z.2.2.1 *
          wilsonTransferKernel S β z.2.1 z.2.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) z.2.2.1 z.2.2.2 (Fin.last t₂))
              (gaugeAct S g U₀))))
        (((sliceHaar S).prod (pathHaar S t₁)).prod
          ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
      refine Integrable.of_bound hm_joint.aestronglyMeasurable
        (F.bound * F.bound * (kernelCMax S |β|) ^ Θ) (Eventually.of_forall fun z => ?_)
      rw [← hwt ((U₀, z.1), z.2), Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have hprod_le : (∏ k : Fin Θ, |wilsonTransferKernel S β (mkU ((U₀, z.1), z.2) k)
            (seamNextSlice S Θ g (mkU ((U₀, z.1), z.2)) k)|) ≤ (kernelCMax S |β|) ^ Θ := by
        calc ∏ k : Fin Θ, |wilsonTransferKernel S β _ _|
            ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
                rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
                exact (wilsonTransferKernel_bounds_abs S β _ _).2
          _ = (kernelCMax S |β|) ^ Θ := by simp
      exact mul_le_mul
        (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
          (abs_nonneg _) F.bound_nonneg)
        hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg F.bound_nonneg F.bound_nonneg)
    exact hint_joint.integral_prod_left
  dsimp only
  rw [integral_prod _ houter2]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  -- Integrate out `W₂` inside `r = (U₂, (U₃, W₂))`, then swap `W₁` with `(U₂, U₃)`
  have hstep_W2 : ∀ W₁ : Fin t₁ → SpatialConfig S,
      (∫ r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)),
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) r.1)) *
        (F.toFun r.1 (fun _ => 1) r.2.1 *
          wilsonTransferKernel S β r.1 r.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2 (Fin.last t₂))
              (gaugeAct S g U₀)))
        ∂((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) =
      ∫ U₂ : SpatialConfig S, ∫ U₃ : SpatialConfig S,
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
        (F.toFun U₂ (fun _ => 1) U₃ *
          wilsonTransferKernel S β U₂ U₃ *
          iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) := by
    intro W₁
    have hcons2 : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) := by
      have heq : (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm := by
        funext q; exact (piFinSuccAbove_zero_symm_eq_cons q).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hint_r : Integrable (fun r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) r.1)) *
        (F.toFun r.1 (fun _ => 1) r.2.1 *
          wilsonTransferKernel S β r.1 r.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2 (Fin.last t₂))
              (gaugeAct S g U₀))))
        ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))) := by
      have hm : Measurable (fun r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) r.1)) *
          (F.toFun r.1 (fun _ => 1) r.2.1 *
            wilsonTransferKernel S β r.1 r.2.1 *
            (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2 (Fin.last t₂))
                (gaugeAct S g U₀)))) := by
        have h1 : Measurable (fun r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
            (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
              (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
                wilsonTransferKernel S β
                  (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) r.1)) :=
          measurable_const.mul (measurable_const.mul
            (measurable_wilsonTransferKernel_comp S β measurable_const measurable_fst))
        have h2 : Measurable (fun r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
            F.toFun r.1 (fun _ => 1) r.2.1 * wilsonTransferKernel S β r.1 r.2.1) :=
          (F.measurable'.comp
              ((measurable_fst.prodMk measurable_const).prodMk (measurable_fst.comp measurable_snd))).mul
            (measurable_wilsonTransferKernel_comp S β measurable_fst (measurable_fst.comp measurable_snd))
        have h3 : Measurable (fun r : SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S)) =>
            openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) r.2.1 r.2.2 (Fin.last t₂))
                (gaugeAct S g U₀)) :=
          (Finset.measurable_prod Finset.univ fun j _ =>
              measurable_wilsonTransferKernel_comp S β
                ((measurable_pi_apply j.castSucc).comp (hcons2.comp measurable_snd))
                ((measurable_pi_apply j.succ).comp (hcons2.comp measurable_snd))).mul
            (measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply (Fin.last t₂)).comp (hcons2.comp measurable_snd))
              measurable_const)
        exact h1.mul (h2.mul h3)
      refine Integrable.of_bound hm.aestronglyMeasurable
        (F.bound * F.bound * (kernelCMax S |β|) ^ Θ) (Eventually.of_forall fun r => ?_)
      rw [← hwt ((U₀, (U₁, W₁)), r), Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have hprod_le : (∏ k : Fin Θ, |wilsonTransferKernel S β (mkU ((U₀, (U₁, W₁)), r) k)
            (seamNextSlice S Θ g (mkU ((U₀, (U₁, W₁)), r)) k)|) ≤ (kernelCMax S |β|) ^ Θ := by
        calc ∏ k : Fin Θ, |wilsonTransferKernel S β _ _|
            ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
                rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
                exact (wilsonTransferKernel_bounds_abs S β _ _).2
          _ = (kernelCMax S |β|) ^ Θ := by simp
      exact mul_le_mul
        (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
          (abs_nonneg _) F.bound_nonneg)
        hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg F.bound_nonneg F.bound_nonneg)
    rw [integral_prod _ hint_r]
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    have hint_r2 : Integrable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
        (F.toFun U₂ (fun _ => 1) q.1 *
          wilsonTransferKernel S β U₂ q.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
              (gaugeAct S g U₀))))
        ((sliceHaar S).prod (pathHaar S t₂)) := by
      have hm : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
          (F.toFun U₂ (fun _ => 1) q.1 *
            wilsonTransferKernel S β U₂ q.1 *
            (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
                (gaugeAct S g U₀)))) := by
        have h2 : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
            F.toFun U₂ (fun _ => 1) q.1 * wilsonTransferKernel S β U₂ q.1) :=
          (F.measurable'.comp
              ((measurable_const.prodMk measurable_const).prodMk measurable_fst)).mul
            (measurable_wilsonTransferKernel_comp S β measurable_const measurable_fst)
        have h3 : Measurable (fun q : SpatialConfig S × (Fin t₂ → SpatialConfig S) =>
            openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) q.1 q.2 (Fin.last t₂))
                (gaugeAct S g U₀)) :=
          (Finset.measurable_prod Finset.univ fun j _ =>
              measurable_wilsonTransferKernel_comp S β
                ((measurable_pi_apply j.castSucc).comp hcons2)
                ((measurable_pi_apply j.succ).comp hcons2)).mul
            (measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply (Fin.last t₂)).comp hcons2) measurable_const)
        exact measurable_const.mul (h2.mul h3)
      refine Integrable.of_bound hm.aestronglyMeasurable
        (F.bound * F.bound * (kernelCMax S |β|) ^ Θ) (Eventually.of_forall fun q => ?_)
      rw [← hwt ((U₀, (U₁, W₁)), (U₂, q)), Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
      have hprod_le : (∏ k : Fin Θ, |wilsonTransferKernel S β (mkU ((U₀, (U₁, W₁)), (U₂, q)) k)
            (seamNextSlice S Θ g (mkU ((U₀, (U₁, W₁)), (U₂, q))) k)|) ≤ (kernelCMax S |β|) ^ Θ := by
        calc ∏ k : Fin Θ, |wilsonTransferKernel S β _ _|
            ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
                rw [abs_of_pos (wilsonTransferKernel_pos S β _ _)]
                exact (wilsonTransferKernel_bounds_abs S β _ _).2
          _ = (kernelCMax S |β|) ^ Θ := by simp
      exact mul_le_mul
        (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
          (abs_nonneg _) F.bound_nonneg)
        hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg F.bound_nonneg F.bound_nonneg)
    dsimp only
    rw [integral_prod _ hint_r2]
    refine integral_congr_ae (Eventually.of_forall fun U₃ => ?_)
    dsimp only
    rw [integral_const_mul, integral_const_mul,
      pathIntegral_chain_eq_iterKernel S β t₂ U₃ (gaugeAct S g U₀), hRt_eq]
  dsimp only
  rw [integral_congr_ae (Eventually.of_forall hstep_W2)]
  -- Now swap `W₁` with `U₂`, then with `U₃`, and integrate out `W₁`
  have hcons1 : Measurable (fun W₁ : Fin t₁ → SpatialConfig S =>
      Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) := by
    have heq : (fun W₁ : Fin t₁ → SpatialConfig S =>
        Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₁ + 1) => SpatialConfig S) 0).symm ∘
          fun W₁ => (U₁, W₁) := by
      funext W₁; exact (piFinSuccAbove_zero_symm_eq_cons (U₁, W₁)).symm
    rw [heq]
    exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  have hint_W1_U2U3 : Integrable (fun z : (Fin t₁ → SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
      ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
        wilsonTransferKernel S β U₀ U₁ *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1)) *
      (F.toFun z.2.1 (fun _ => 1) z.2.2 *
        wilsonTransferKernel S β z.2.1 z.2.2 *
        iterKernel S β (Θ - 2 - t) z.2.2 (gaugeAct S g U₀)))
      ((pathHaar S t₁).prod ((sliceHaar S).prod (sliceHaar S))) := by
    have hm : Measurable (fun z : (Fin t₁ → SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1)) *
        (F.toFun z.2.1 (fun _ => 1) z.2.2 *
          wilsonTransferKernel S β z.2.1 z.2.2 *
          iterKernel S β (Θ - 2 - t) z.2.2 (gaugeAct S g U₀))) := by
      have h1 : Measurable (fun z : (Fin t₁ → SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1)) :=
        measurable_const.mul ((Finset.measurable_prod (Finset.univ : Finset (Fin t₁)) fun i _ =>
            measurable_wilsonTransferKernel_comp S β
              ((measurable_pi_apply i.castSucc).comp (hcons1.comp measurable_fst))
              ((measurable_pi_apply i.succ).comp (hcons1.comp measurable_fst))).mul
          (measurable_wilsonTransferKernel_comp S β
            ((measurable_pi_apply (Fin.last t₁)).comp (hcons1.comp measurable_fst))
            (measurable_fst.comp measurable_snd)))
      have h2 : Measurable (fun z : (Fin t₁ → SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
          F.toFun z.2.1 (fun _ => 1) z.2.2 * wilsonTransferKernel S β z.2.1 z.2.2 *
            iterKernel S β (Θ - 2 - t) z.2.2 (gaugeAct S g U₀)) :=
        ((F.measurable'.comp
            (((measurable_fst.comp measurable_snd).prodMk
                (measurable_const (a := (fun _ : S.Site => (1 : SU2Mat))))).prodMk
              (measurable_snd.comp measurable_snd))).mul
          (measurable_wilsonTransferKernel_comp S β
            (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))).mul
          ((iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).1.comp
            ((measurable_snd.comp measurable_snd).prodMk measurable_const))
      exact h1.mul h2
    refine Integrable.of_bound hm.aestronglyMeasurable
      (F.bound * kernelCMax S |β| * ((kernelCMax S |β|) ^ t₁ * kernelCMax S |β|) *
        (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2 - t)))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have hK0 := wilsonTransferKernel_bounds_abs S β U₀ U₁
    have hK0p := wilsonTransferKernel_pos S β U₀ U₁
    have hK1 := wilsonTransferKernel_bounds_abs S β
      (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1
    have hK1p := wilsonTransferKernel_pos S β
      (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1
    have hK2 := wilsonTransferKernel_bounds_abs S β z.2.1 z.2.2
    have hK2p := wilsonTransferKernel_pos S β z.2.1 z.2.2
    have hI := (iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).2 z.2.2 (gaugeAct S g U₀)
    have hIp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (Θ - 2 - t)) hI.1
    have hop_nn : 0 ≤ openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) :=
      Finset.prod_nonneg fun _ _ => (wilsonTransferKernel_pos S β _ _).le
    have hop_le : openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) ≤
        (kernelCMax S |β|) ^ t₁ := by
      calc openPathWeight S β t₁ _ ≤ ∏ _i : Fin t₁, kernelCMax S |β| :=
            Finset.prod_le_prod (fun _ _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun _ _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ t₁ := by simp
    rw [abs_of_pos hK0p, abs_of_nonneg hop_nn, abs_of_pos hK1p, abs_of_pos hK2p, abs_of_pos hIp]
    have hA : |(reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁| * wilsonTransferKernel S β U₀ U₁ ≤
        F.bound * kernelCMax S |β| :=
      mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) hK0.2 hK0p.le F.bound_nonneg
    have hB : openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1) *
        wilsonTransferKernel S β (Fin.cons (α := fun _ => SpatialConfig S) U₁ z.1 (Fin.last t₁)) z.2.1 ≤
        (kernelCMax S |β|) ^ t₁ * kernelCMax S |β| :=
      mul_le_mul hop_le hK1.2 hK1p.le (pow_nonneg (kernelCMax_pos S |β|).le t₁)
    have hC : |F.toFun z.2.1 (fun _ => 1) z.2.2| * wilsonTransferKernel S β z.2.1 z.2.2 ≤
        F.bound * kernelCMax S |β| :=
      mul_le_mul (F.abs_le _ _ _) hK2.2 hK2p.le F.bound_nonneg
    exact mul_le_mul
      (mul_le_mul hA hB (mul_nonneg hop_nn hK1p.le) (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
      (mul_le_mul hC hI.2 hIp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hK2p.le) hIp.le)
      (mul_nonneg (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
        (mul_nonneg (pow_nonneg (kernelCMax_pos S |β|).le t₁) (kernelCMax_pos S |β|).le))
  have hswap1 : (∫ W₁, ∫ U₂, ∫ U₃,
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
        (F.toFun U₂ (fun _ => 1) U₃ *
          wilsonTransferKernel S β U₂ U₃ *
          iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(pathHaar S t₁)) =
      ∫ U₂, ∫ U₃, ∫ W₁,
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
        (F.toFun U₂ (fun _ => 1) U₃ *
          wilsonTransferKernel S β U₂ U₃ *
          iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
        ∂(pathHaar S t₁) ∂(sliceHaar S) ∂(sliceHaar S) := by
    have hL : (∫ W₁, ∫ q : SpatialConfig S × SpatialConfig S,
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) q.1)) *
          (F.toFun q.1 (fun _ => 1) q.2 *
            wilsonTransferKernel S β q.1 q.2 *
            iterKernel S β (Θ - 2 - t) q.2 (gaugeAct S g U₀))
          ∂((sliceHaar S).prod (sliceHaar S)) ∂(pathHaar S t₁)) =
        ∫ q : SpatialConfig S × SpatialConfig S, ∫ W₁,
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) q.1)) *
          (F.toFun q.1 (fun _ => 1) q.2 *
            wilsonTransferKernel S β q.1 q.2 *
            iterKernel S β (Θ - 2 - t) q.2 (gaugeAct S g U₀))
          ∂(pathHaar S t₁) ∂((sliceHaar S).prod (sliceHaar S)) :=
      integral_integral_swap hint_W1_U2U3
    have hL_eq : (∫ W₁, ∫ U₂, ∫ U₃,
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
          (F.toFun U₂ (fun _ => 1) U₃ *
            wilsonTransferKernel S β U₂ U₃ *
            iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(pathHaar S t₁)) =
        ∫ W₁, ∫ q : SpatialConfig S × SpatialConfig S,
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
            wilsonTransferKernel S β U₀ U₁ *
            (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
              wilsonTransferKernel S β
                (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) q.1)) *
          (F.toFun q.1 (fun _ => 1) q.2 *
            wilsonTransferKernel S β q.1 q.2 *
            iterKernel S β (Θ - 2 - t) q.2 (gaugeAct S g U₀))
          ∂((sliceHaar S).prod (sliceHaar S)) ∂(pathHaar S t₁) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_W1_U2U3.prod_right_ae] with W₁ hW₁
      exact (integral_prod _ hW₁).symm
    rw [hL_eq, hL, integral_prod _ hint_W1_U2U3.integral_prod_right]
  rw [hswap1]
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₃ => ?_)
  have hrew : (fun W₁ : Fin t₁ → SpatialConfig S =>
      ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
        wilsonTransferKernel S β U₀ U₁ *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂)) *
      (F.toFun U₂ (fun _ => 1) U₃ *
        wilsonTransferKernel S β U₂ U₃ *
        iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))) =
      fun W₁ =>
        ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁ *
          (F.toFun U₂ (fun _ => 1) U₃ *
            wilsonTransferKernel S β U₂ U₃ *
            iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))) *
        (openPathWeight S β t₁ (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ W₁ (Fin.last t₁)) U₂) := by
    funext W₁; ring
  dsimp only
  rw [hrew, integral_const_mul, pathIntegral_chain_eq_iterKernel S β t₁ U₁ U₂, ht_eq]
  ring

/-- **Step 3B (Interior `Θ`-Slice Fubini Reduction to the 4-Slice Marked Kernel Integral):**
For `Θ ≥ 4`, `1 ≤ t`, `t + 2 < Θ` (`R = Θ - 2 ≥ 2`, `1 ≤ t ≤ R - 1`), splits `Fin Θ` into the
two exterior legs of lengths `t` and `Θ - 2 - t`, integrates out all interior spatial slices via
`pathIntegral_chain_eq_iterKernel`, integrates the seam gauge `g` into `physIterKernel`, and
upgrades both gauge-fixed marks to `markedStepKernel`. -/
theorem twoSliceSeamRSlice_eq_fourSlice (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ t : ℕ} [NeZero Θ] (ht : 1 ≤ t) (htΘ : t + 2 < Θ) :
    twoSliceSeamRSliceIntegral S β F Θ t htΘ =
      twoSliceFourSliceIntegral S β F Θ t := by
  have hRt : 1 ≤ Θ - 2 - t := by omega
  unfold twoSliceSeamRSliceIntegral twoSliceFourSliceIntegral
  simp_rw [twoSliceSeamRSlice_fix_g S β F ht htΘ]
  -- Move `g` inside the 4-fold `sliceHaar` integral
  have hint_g4 : Integrable (fun z : GaugeGroup S ×
      ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) =>
      (reflectTwoSliceMark S F).toFun z.2.1.1 (fun _ => 1) z.2.1.2 *
      wilsonTransferKernel S β z.2.1.1 z.2.1.2 *
      iterKernel S β t z.2.1.2 z.2.2.1 *
      (F.toFun z.2.2.1 (fun _ => 1) z.2.2.2 *
        wilsonTransferKernel S β z.2.2.1 z.2.2.2 *
        iterKernel S β (Θ - 2 - t) z.2.2.2 (gaugeAct S z.1 z.2.1.1)))
      ((gaugeHaar S).prod (((sliceHaar S).prod (sliceHaar S)).prod ((sliceHaar S).prod (sliceHaar S)))) := by
    have hm : Measurable (fun z : GaugeGroup S ×
        ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) =>
        (reflectTwoSliceMark S F).toFun z.2.1.1 (fun _ => 1) z.2.1.2 *
        wilsonTransferKernel S β z.2.1.1 z.2.1.2 *
        iterKernel S β t z.2.1.2 z.2.2.1 *
        (F.toFun z.2.2.1 (fun _ => 1) z.2.2.2 *
          wilsonTransferKernel S β z.2.2.1 z.2.2.2 *
          iterKernel S β (Θ - 2 - t) z.2.2.2 (gaugeAct S z.1 z.2.1.1))) := by
      have mU0 : Measurable (fun z : GaugeGroup S ×
          ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) => z.2.1.1) :=
        measurable_fst.comp (measurable_fst.comp measurable_snd)
      have mU1 : Measurable (fun z : GaugeGroup S ×
          ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) => z.2.1.2) :=
        measurable_snd.comp (measurable_fst.comp measurable_snd)
      have mU2 : Measurable (fun z : GaugeGroup S ×
          ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) => z.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have mU3 : Measurable (fun z : GaugeGroup S ×
          ((SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S)) => z.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have h1 := (((reflectTwoSliceMark S F).measurable'.comp
          ((mU0.prodMk (measurable_const (a := (fun _ : S.Site => (1 : SU2Mat))))).prodMk mU1)).mul
        (measurable_wilsonTransferKernel_comp S β mU0 mU1)).mul
        ((iterKernel_bounds_and_meas S β t ht).1.comp (mU1.prodMk mU2))
      have h2 := ((F.measurable'.comp
          ((mU2.prodMk (measurable_const (a := (fun _ : S.Site => (1 : SU2Mat))))).prodMk mU3)).mul
        (measurable_wilsonTransferKernel_comp S β mU2 mU3)).mul
        ((iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).1.comp
          (mU3.prodMk ((measurable_gaugeAct_prod S).comp (measurable_fst.prodMk mU0))))
      exact h1.mul h2
    refine Integrable.of_bound hm.aestronglyMeasurable
      (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ t *
        (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2 - t)))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have hK0 := wilsonTransferKernel_bounds_abs S β z.2.1.1 z.2.1.2
    have hK0p := wilsonTransferKernel_pos S β z.2.1.1 z.2.1.2
    have hIt := (iterKernel_bounds_and_meas S β t ht).2 z.2.1.2 z.2.2.1
    have hItp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1
    have hK2 := wilsonTransferKernel_bounds_abs S β z.2.2.1 z.2.2.2
    have hK2p := wilsonTransferKernel_pos S β z.2.2.1 z.2.2.2
    have hIRt := (iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).2 z.2.2.2 (gaugeAct S z.1 z.2.1.1)
    have hIRtp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (Θ - 2 - t)) hIRt.1
    rw [abs_of_pos hK0p, abs_of_pos hItp, abs_of_pos hK2p, abs_of_pos hIRtp]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) hK0.2 hK0p.le F.bound_nonneg)
        hIt.2 hItp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
      (mul_le_mul (mul_le_mul (F.abs_le _ _ _) hK2.2 hK2p.le F.bound_nonneg)
        hIRt.2 hIRtp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hK2p.le) hIRtp.le)
      (mul_nonneg (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
        (pow_nonneg (kernelCMax_pos S |β|).le t))
  have hmove_g : (∫ g, ∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃,
        (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
        iterKernel S β t U₁ U₂ *
        (F.toFun U₂ (fun _ => 1) U₃ * wilsonTransferKernel S β U₂ U₃ *
          iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S)) =
      ∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃,
        (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
        iterKernel S β t U₁ U₂ *
        (F.toFun U₂ (fun _ => 1) U₃ * wilsonTransferKernel S β U₂ U₃ *
          physIterKernel S β (Θ - 2 - t) (U₃, U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    have hL : (∫ g, ∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃,
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ U₂ *
          (F.toFun U₂ (fun _ => 1) U₃ * wilsonTransferKernel S β U₂ U₃ *
            iterKernel S β (Θ - 2 - t) U₃ (gaugeAct S g U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S)) =
        ∫ g, ∫ q : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S),
          (reflectTwoSliceMark S F).toFun q.1.1 (fun _ => 1) q.1.2 * wilsonTransferKernel S β q.1.1 q.1.2 *
          iterKernel S β t q.1.2 q.2.1 *
          (F.toFun q.2.1 (fun _ => 1) q.2.2 * wilsonTransferKernel S β q.2.1 q.2.2 *
            iterKernel S β (Θ - 2 - t) q.2.2 (gaugeAct S g q.1.1))
          ∂(((sliceHaar S).prod (sliceHaar S)).prod ((sliceHaar S).prod (sliceHaar S))) ∂(gaugeHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_g4.prod_right_ae] with g hg
      rw [integral_prod _ hg, integral_prod _ hg.integral_prod_left]
      refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
      refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
      have hg2 : Integrable (fun r : SpatialConfig S × SpatialConfig S =>
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ r.1 *
          (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
            iterKernel S β (Θ - 2 - t) r.2 (gaugeAct S g U₀)))
          ((sliceHaar S).prod (sliceHaar S)) := by
        have hm : Measurable (fun r : SpatialConfig S × SpatialConfig S =>
            (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            iterKernel S β t U₁ r.1 *
            (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
              iterKernel S β (Θ - 2 - t) r.2 (gaugeAct S g U₀))) :=
          (measurable_const.mul ((iterKernel_bounds_and_meas S β t ht).1.comp
            (measurable_const.prodMk measurable_fst))).mul
          (((F.measurable'.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
            (measurable_wilsonTransferKernel_comp S β measurable_fst measurable_snd)).mul
            ((iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).1.comp
              (measurable_snd.prodMk measurable_const)))
        refine Integrable.of_bound hm.aestronglyMeasurable
          (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ t *
            (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2 - t)))
          (Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
        have hK0 := wilsonTransferKernel_bounds_abs S β U₀ U₁
        have hK0p := wilsonTransferKernel_pos S β U₀ U₁
        have hIt := (iterKernel_bounds_and_meas S β t ht).2 U₁ r.1
        have hItp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1
        have hK2 := wilsonTransferKernel_bounds_abs S β r.1 r.2
        have hK2p := wilsonTransferKernel_pos S β r.1 r.2
        have hIRt := (iterKernel_bounds_and_meas S β (Θ - 2 - t) hRt).2 r.2 (gaugeAct S g U₀)
        have hIRtp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (Θ - 2 - t)) hIRt.1
        rw [abs_of_pos hK0p, abs_of_pos hItp, abs_of_pos hK2p, abs_of_pos hIRtp]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) hK0.2 hK0p.le F.bound_nonneg)
            hIt.2 hItp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
          (mul_le_mul (mul_le_mul (F.abs_le _ _ _) hK2.2 hK2p.le F.bound_nonneg)
            hIRt.2 hIRtp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
          (mul_nonneg (mul_nonneg (abs_nonneg _) hK2p.le) hIRtp.le)
          (mul_nonneg (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
            (pow_nonneg (kernelCMax_pos S |β|).le t))
      dsimp only
      exact (integral_prod _ hg2).symm
    rw [hL, integral_integral_swap hint_g4]
    have hint_q := hint_g4.integral_prod_right
    rw [integral_prod _ hint_q, integral_prod _ hint_q.integral_prod_left]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    have hint_r : Integrable (fun r : SpatialConfig S × SpatialConfig S =>
        ∫ g, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ r.1 *
          (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
            iterKernel S β (Θ - 2 - t) r.2 (gaugeAct S g U₀)) ∂(gaugeHaar S))
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hrew : (fun r : SpatialConfig S × SpatialConfig S =>
          ∫ g, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            iterKernel S β t U₁ r.1 *
            (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
              iterKernel S β (Θ - 2 - t) r.2 (gaugeAct S g U₀)) ∂(gaugeHaar S)) =
          fun r => (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            iterKernel S β t U₁ r.1 *
            (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
              physIterKernel S β (Θ - 2 - t) (r.2, U₀)) := by
        funext r
        rw [integral_const_mul, integral_const_mul]; rfl
      rw [hrew]
      have hm : Measurable (fun r : SpatialConfig S × SpatialConfig S =>
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ r.1 *
          (F.toFun r.1 (fun _ => 1) r.2 * wilsonTransferKernel S β r.1 r.2 *
            physIterKernel S β (Θ - 2 - t) (r.2, U₀))) :=
        (measurable_const.mul ((iterKernel_bounds_and_meas S β t ht).1.comp
          (measurable_const.prodMk measurable_fst))).mul
        (((F.measurable'.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
          (measurable_wilsonTransferKernel_comp S β measurable_fst measurable_snd)).mul
          ((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp
            (measurable_snd.prodMk measurable_const)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ t *
          (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2 - t)))
        (Eventually.of_forall fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
      have hK0 := wilsonTransferKernel_bounds_abs S β U₀ U₁
      have hK0p := wilsonTransferKernel_pos S β U₀ U₁
      have hIt := (iterKernel_bounds_and_meas S β t ht).2 U₁ r.1
      have hItp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1
      have hK2 := wilsonTransferKernel_bounds_abs S β r.1 r.2
      have hK2p := wilsonTransferKernel_pos S β r.1 r.2
      have hPRt := physIterKernel_abs_le S β (Θ - 2 - t) hRt r.2 U₀
      rw [abs_of_pos hK0p, abs_of_pos hItp, abs_of_pos hK2p]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) hK0.2 hK0p.le F.bound_nonneg)
          hIt.2 hItp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
        (mul_le_mul (mul_le_mul (F.abs_le _ _ _) hK2.2 hK2p.le F.bound_nonneg)
          hPRt (abs_nonneg _) (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
        (mul_nonneg (mul_nonneg (abs_nonneg _) hK2p.le) (abs_nonneg _))
        (mul_nonneg (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
          (pow_nonneg (kernelCMax_pos S |β|).le t))
    dsimp only
    rw [integral_prod _ hint_r]
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U₃ => ?_)
    dsimp only
    rw [integral_const_mul, integral_const_mul]; rfl
  rw [hmove_g]
  -- Step 1: upgrade `F(U₂, 1, U₃) * K(U₂, U₃)` → `markedStepKernel S β F (U₂, U₃)` in the inner `U₃` integral
  have hup_U3 : ∀ U₀ U₁ U₂ : SpatialConfig S,
      (∫ U₃, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ U₂ *
          (F.toFun U₂ (fun _ => 1) U₃ * wilsonTransferKernel S β U₂ U₃ *
            physIterKernel S β (Θ - 2 - t) (U₃, U₀)) ∂(sliceHaar S)) =
      ∫ U₃, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) *
            physIterKernel S β (Θ - 2 - t) (U₃, U₀)) ∂(sliceHaar S) := by
    intro U₀ U₁ U₂
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_mark_one_eq_markedStepKernel_right S β F hF U₂
      (fun U₃ => physIterKernel S β (Θ - 2 - t) (U₃, U₀))
      ((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp
        (measurable_id.prodMk measurable_const))
      (pow_nonneg (kernelCMax_pos S |β|).le (Θ - 2 - t))
      (fun U₃ => physIterKernel_abs_le S β (Θ - 2 - t) hRt U₃ U₀)
      (fun g U₃ => by
        have h1 := physIterKernel_gauge_invariant S β (Θ - 2 - t) hRt g (fun _ => 1) U₃ U₀
        have h0 : gaugeAct S (fun _ => 1) U₀ = U₀ := by funext e; simp [gaugeAct]
        rwa [h0] at h1)
  simp_rw [hup_U3]
  -- Step 2: swap `U₀` to the inside, upgrade `(reflect F)(U₀, 1, U₁) * K(U₀, U₁)` → `markedStepKernel (reflect F) (U₀, U₁)`, swap back!
  have hswap_U0 : ∀ (K1 : SpatialConfig S → SpatialConfig S → ℝ)
      (hmK1 : Measurable (Function.uncurry K1)) {M1 : ℝ} (hM10 : 0 ≤ M1)
      (hK1b : ∀ x y, |K1 x y| ≤ M1),
      (∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃,
          K1 U₀ U₁ * iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₂, ∫ U₃, ∫ U₀,
          K1 U₀ U₁ * iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    intro K1 hmK1 M1 hM10 hK1b
    have hint_all : Integrable (fun z : SpatialConfig S ×
        (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) =>
        K1 z.1 z.2.1 * iterKernel S β t z.2.1 z.2.2.1 *
        (markedStepKernel S β F (z.2.2.1, z.2.2.2) *
          physIterKernel S β (Θ - 2 - t) (z.2.2.2, z.1)))
        ((sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (sliceHaar S)))) := by
      have m0 : Measurable (fun z : SpatialConfig S ×
          (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => z.1) := measurable_fst
      have m1 : Measurable (fun z : SpatialConfig S ×
          (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => z.2.1) :=
        measurable_fst.comp measurable_snd
      have m2 : Measurable (fun z : SpatialConfig S ×
          (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => z.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have m3 : Measurable (fun z : SpatialConfig S ×
          (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => z.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have hm : Measurable (fun z : SpatialConfig S ×
          (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) =>
          K1 z.1 z.2.1 * iterKernel S β t z.2.1 z.2.2.1 *
          (markedStepKernel S β F (z.2.2.1, z.2.2.2) *
            physIterKernel S β (Θ - 2 - t) (z.2.2.2, z.1))) :=
        ((hmK1.comp (m0.prodMk m1)).mul ((iterKernel_bounds_and_meas S β t ht).1.comp (m1.prodMk m2))).mul
        (((measurable_markedStepKernel S β F).comp (m2.prodMk m3)).mul
          ((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp (m3.prodMk m0)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (M1 * (kernelCMax S |β|) ^ t * (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2 - t)))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hIt := (iterKernel_bounds_and_meas S β t ht).2 z.2.1 z.2.2.1
      have hItp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1
      rw [abs_of_pos hItp]
      exact mul_le_mul
        (mul_le_mul (hK1b _ _) hIt.2 hItp.le hM10)
        (mul_le_mul (markedStepKernel_abs_le_const S β F _ _)
          (physIterKernel_abs_le S β (Θ - 2 - t) hRt _ _)
          (abs_nonneg _) (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hM10 (pow_nonneg (kernelCMax_pos S |β|).le t))
    have hL : (∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃,
          K1 U₀ U₁ * iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
        ∫ U₀, ∫ q : SpatialConfig S × (SpatialConfig S × SpatialConfig S),
          K1 U₀ q.1 * iterKernel S β t q.1 q.2.1 *
          (markedStepKernel S β F (q.2.1, q.2.2) * physIterKernel S β (Θ - 2 - t) (q.2.2, U₀))
          ∂((sliceHaar S).prod ((sliceHaar S).prod (sliceHaar S))) ∂(sliceHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_all.prod_right_ae] with U₀ hU₀
      rw [integral_prod _ hU₀]
      refine integral_congr_ae ?_
      filter_upwards [hU₀.prod_right_ae] with U₁ hU₁
      exact (integral_prod _ hU₁).symm
    rw [hL, integral_integral_swap hint_all]
    have hq := hint_all.integral_prod_right
    rw [integral_prod _ hq]
    refine integral_congr_ae ?_
    filter_upwards [hq.prod_right_ae] with U₁ hU₁
    exact integral_prod _ hU₁
  rw [hswap_U0 (fun U₀ U₁ => (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁)
    (((reflectTwoSliceMark S F).measurable'.comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
      (measurable_wilsonTransferKernel_comp S β measurable_fst measurable_snd))
    (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
    (fun U₀ U₁ => by
      rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
      exact mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _)
        (wilsonTransferKernel_bounds_abs S β _ _).2 (wilsonTransferKernel_pos S β _ _).le F.bound_nonneg)]
  have hup_U0 : ∀ U₁ U₂ U₃ : SpatialConfig S,
      (∫ U₀, ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁) *
          iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀)) ∂(sliceHaar S)) =
      ∫ U₀, markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
          iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀)) ∂(sliceHaar S) := by
    intro U₁ U₂ U₃
    have hrew1 : (fun U₀ => ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ *
          wilsonTransferKernel S β U₀ U₁) * iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀))) =
        fun U₀ => (iterKernel S β t U₁ U₂ * markedStepKernel S β F (U₂, U₃)) *
          ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            physIterKernel S β (Θ - 2 - t) (U₃, U₀)) := by funext U₀; ring
    have hrew2 : (fun U₀ => markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
          iterKernel S β t U₁ U₂ *
          (markedStepKernel S β F (U₂, U₃) * physIterKernel S β (Θ - 2 - t) (U₃, U₀))) =
        fun U₀ => (iterKernel S β t U₁ U₂ * markedStepKernel S β F (U₂, U₃)) *
          (markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
            physIterKernel S β (Θ - 2 - t) (U₃, U₀)) := by funext U₀; ring
    rw [hrew1, hrew2, integral_const_mul, integral_const_mul]
    congr 1
    exact integral_mark_one_eq_markedStepKernel_left S β (reflectTwoSliceMark S F) hF.reflect U₁
      (fun U₀ => physIterKernel S β (Θ - 2 - t) (U₃, U₀))
      ((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp
        (measurable_const.prodMk measurable_id))
      (pow_nonneg (kernelCMax_pos S |β|).le (Θ - 2 - t))
      (fun U₀ => physIterKernel_abs_le S β (Θ - 2 - t) hRt U₃ U₀)
      (fun g U₀ => by
        have h1 := physIterKernel_gauge_invariant S β (Θ - 2 - t) hRt (fun _ => 1) g U₃ U₀
        have h0 : gaugeAct S (fun _ => 1) U₃ = U₃ := by funext e; simp [gaugeAct]
        rwa [h0] at h1)
  simp_rw [hup_U0]
  rw [← hswap_U0 (fun U₀ U₁ => markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁))
    (measurable_markedStepKernel S β (reflectTwoSliceMark S F))
    (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
    (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F))]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₃ => by ring)

/-- Helper: composition of two bounded `kernelOp`s is a `kernelOp` with the convolved kernel
`K₁₂(x, z) = ∫ y, K₁(x, y) * K₂(y, z) ∂μ`. -/
lemma kernelOp_comp_kernelOp (K₁ K₂ : SpatialConfig S × SpatialConfig S → ℝ)
    (hK₁m : Measurable K₁) (hK₂m : Measurable K₂)
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hK₁b : ∀ x y, |K₁ (x, y)| ≤ M₁) (hK₂b : ∀ y z, |K₂ (y, z)| ≤ M₂) :
    (kernelOp (sliceHaar S) K₁ hK₁m hM₁0 hK₁b) ∘L (kernelOp (sliceHaar S) K₂ hK₂m hM₂0 hK₂b) =
      kernelOp (sliceHaar S)
        (fun p => ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂(sliceHaar S))
        ((hK₁m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hK₂m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
            |>.stronglyMeasurable.integral_prod_right'.measurable)
        (mul_nonneg hM₁0 hM₂0)
        (fun x z => by
          dsimp only
          have hint : Integrable (fun y => |K₁ (x, y) * K₂ (y, z)|) (sliceHaar S) := by
            have hm : Measurable (fun y => |K₁ (x, y) * K₂ (y, z)|) :=
              ((hK₁m.comp (measurable_const.prodMk measurable_id)).mul
                (hK₂m.comp (measurable_id.prodMk measurable_const))).abs
            refine Integrable.of_bound hm.aestronglyMeasurable (M₁ * M₂)
              (Eventually.of_forall fun y => ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul (hK₁b x y) (hK₂b y z) (abs_nonneg _) hM₁0
          calc |∫ y, K₁ (x, y) * K₂ (y, z) ∂(sliceHaar S)|
              ≤ ∫ y, |K₁ (x, y) * K₂ (y, z)| ∂(sliceHaar S) := abs_integral_le_integral_abs
            _ ≤ ∫ _y, (M₁ * M₂) ∂(sliceHaar S) :=
                integral_mono hint (integrable_const _) fun y => by
                  rw [abs_mul]; exact mul_le_mul (hK₁b x y) (hK₂b y z) (abs_nonneg _) hM₁0
            _ = M₁ * M₂ := by rw [integral_const, probReal_univ, one_smul]) := by
  ext1 u
  apply Lp.ext
  have hK₁₂_m : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
      ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂(sliceHaar S)) :=
    ((hK₁m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hK₂m.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        |>.stronglyMeasurable.integral_prod_right'.measurable)
  have hK₁₂_b : ∀ x z, |∫ y, K₁ (x, y) * K₂ (y, z) ∂(sliceHaar S)| ≤ M₁ * M₂ := fun x z => by
    have hint : Integrable (fun y => |K₁ (x, y) * K₂ (y, z)|) (sliceHaar S) := by
      have hm : Measurable (fun y => |K₁ (x, y) * K₂ (y, z)|) :=
        ((hK₁m.comp (measurable_const.prodMk measurable_id)).mul
          (hK₂m.comp (measurable_id.prodMk measurable_const))).abs
      refine Integrable.of_bound hm.aestronglyMeasurable (M₁ * M₂)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul (hK₁b x y) (hK₂b y z) (abs_nonneg _) hM₁0
    calc |∫ y, K₁ (x, y) * K₂ (y, z) ∂(sliceHaar S)|
        ≤ ∫ y, |K₁ (x, y) * K₂ (y, z)| ∂(sliceHaar S) := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (M₁ * M₂) ∂(sliceHaar S) :=
          integral_mono hint (integrable_const _) fun y => by
            rw [abs_mul]; exact mul_le_mul (hK₁b x y) (hK₂b y z) (abs_nonneg _) hM₁0
      _ = M₁ * M₂ := by rw [integral_const, probReal_univ, one_smul]
  have h1 := kernelOp_coeFn_ae (sliceHaar S) K₁ hK₁m hM₁0 hK₁b
    (kernelOp (sliceHaar S) K₂ hK₂m hM₂0 hK₂b u)
  have h2 := kernelOp_coeFn_ae (sliceHaar S) K₂ hK₂m hM₂0 hK₂b u
  have h3 := kernelOp_coeFn_ae (sliceHaar S)
    (fun p => ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂(sliceHaar S)) hK₁₂_m (mul_nonneg hM₁0 hM₂0) hK₁₂_b u
  filter_upwards [h1, h3] with x hx1 hx3
  change (kernelOp (sliceHaar S) K₁ hK₁m hM₁0 hK₁b
    (kernelOp (sliceHaar S) K₂ hK₂m hM₂0 hK₂b u)) x = _
  rw [hx1, hx3, L2.inner_def, L2.inner_def]
  have hL : (∫ y, ⟪(kernelSlice (sliceHaar S) K₁ hK₁m hM₁0 hK₁b x) y,
        (kernelOp (sliceHaar S) K₂ hK₂m hM₂0 hK₂b u) y⟫ ∂(sliceHaar S)) =
      ∫ y, ∫ z, K₁ (x, y) * K₂ (y, z) * u z ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    have hsl1 : (kernelSlice (sliceHaar S) K₁ hK₁m hM₁0 hK₁b x) =ᵐ[sliceHaar S] fun y => K₁ (x, y) :=
      MemLp.coeFn_toLp _
    filter_upwards [hsl1, h2] with y hy1 hy2
    rw [RCLike.inner_apply, conj_trivial, hy1, hy2, mul_comm, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hsl2 : (kernelSlice (sliceHaar S) K₂ hK₂m hM₂0 hK₂b y) =ᵐ[sliceHaar S] fun z => K₂ (y, z) :=
      MemLp.coeFn_toLp _
    filter_upwards [hsl2] with z hz
    rw [RCLike.inner_apply, conj_trivial, hz]; ring
  have hR : (∫ z, ⟪(kernelSlice (sliceHaar S)
        (fun p => ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂(sliceHaar S)) hK₁₂_m
        (mul_nonneg hM₁0 hM₂0) hK₁₂_b x) z, u z⟫ ∂(sliceHaar S)) =
      ∫ z, ∫ y, K₁ (x, y) * K₂ (y, z) * u z ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    have hsl12 : (kernelSlice (sliceHaar S)
        (fun p => ∫ y, K₁ (p.1, y) * K₂ (y, p.2) ∂(sliceHaar S)) hK₁₂_m
        (mul_nonneg hM₁0 hM₂0) hK₁₂_b x) =ᵐ[sliceHaar S]
        fun z => ∫ y, K₁ (x, y) * K₂ (y, z) ∂(sliceHaar S) := MemLp.coeFn_toLp _
    filter_upwards [hsl12] with z hz
    rw [RCLike.inner_apply, conj_trivial, hz, mul_comm, ← integral_mul_const]
  rw [hL, hR]
  have hint_prod : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      K₁ (x, p.1) * K₂ (p.1, p.2) * u p.2) ((sliceHaar S).prod (sliceHaar S)) := by
    have hm : AEStronglyMeasurable (fun p : SpatialConfig S × SpatialConfig S =>
        K₁ (x, p.1) * K₂ (p.1, p.2) * u p.2) ((sliceHaar S).prod (sliceHaar S)) :=
      (((hK₁m.comp (measurable_const.prodMk measurable_fst)).mul hK₂m).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable u).comp_snd)
    have hdom : Integrable (fun p : SpatialConfig S × SpatialConfig S => (M₁ * M₂) * |u p.2|)
        ((sliceHaar S).prod (sliceHaar S)) := by
      have h1 : Integrable (fun _ : SpatialConfig S => (1 : ℝ)) (sliceHaar S) := integrable_const _
      have h2 : Integrable (fun z : SpatialConfig S => |u z|) (sliceHaar S) :=
        ((Lp.memLp u).integrable one_le_two).norm
      simpa [one_mul] using (h1.mul_prod h2).const_mul (M₁ * M₂)
    refine hdom.mono' hm (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hK₁b x p.1) (hK₂b p.1 p.2) (abs_nonneg _) hM₁0) (abs_nonneg _)
  exact integral_integral_swap hint_prod

/-- **Step 3C (Exact Interior Physical Trace Identity for Two-Slice Marks, `0 ≤ β`, `1 ≤ t`, `t + 2 < Θ`):**
`twoSliceFourSliceIntegral S β F Θ t = ∑' i, λ_i^(Θ - 2 - t) * ∑' j, λ_j^t * ⟪e_j, A_F e_i⟫²`. -/
theorem twoSliceFourSlice_eq_physTrace {β : ℝ} (hβ : 0 ≤ β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ t : ℕ} (ht : 1 ≤ t) (htΘ : t + 2 < Θ) :
    twoSliceFourSliceIntegral S β F Θ t =
      ∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ (Θ - 2 - t) *
          (∑' j : physPosIdx S hβ,
            (physEigenval S hβ j.1) ^ t *
              ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2) := by
  have hRt : 1 ≤ Θ - 2 - t := by omega
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b_phys := combineSubspaceOrthoBasis K b_pos b_ker
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  let b := combinePhysOrthoBasis S b_phys b_perp
  set M_Rt : ℝ := (kernelCMax S |β|) ^ (Θ - 2 - t)
  set M_t : ℝ := (kernelCMax S |β|) ^ t
  set M_F : ℝ := F.bound * kernelCMax S |β|
  have hM_Rt0 : 0 ≤ M_Rt := pow_nonneg (kernelCMax_pos S |β|).le _
  have hM_t0 : 0 ≤ M_t := pow_nonneg (kernelCMax_pos S |β|).le _
  have hM_F0 : 0 ≤ M_F := mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le
  let K1_op := (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (Θ - 2 - t))) ∘L
    markedStepOpL2 S β (reflectTwoSliceMark S F)
  let K2_op := ((transferOpL2 S β) ^ t) ∘L markedStepOpL2 S β F
  let A_op := K1_op ∘L K2_op
  have hK1_ker := kernelOp_comp_kernelOp S
    (physIterKernel S β (Θ - 2 - t))
    (markedStepKernel S β (reflectTwoSliceMark S F))
    (measurable_physIterKernel S β (Θ - 2 - t) hRt)
    (measurable_markedStepKernel S β (reflectTwoSliceMark S F))
    hM_Rt0 hM_F0
    (physIterKernel_abs_le S β (Θ - 2 - t) hRt)
    (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F))
  have hK2_ker := kernelOp_comp_kernelOp S
    (Function.uncurry (iterKernel S β t))
    (markedStepKernel S β F)
    (iterKernel_bounds_and_meas S β t ht).1
    (measurable_markedStepKernel S β F)
    hM_t0 hM_F0
    (fun U V => by
      dsimp only [Function.uncurry]
      have hbd := (iterKernel_bounds_and_meas S β t ht).2 U V
      rw [abs_of_pos (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hbd.1)]
      exact hbd.2)
    (markedStepKernel_abs_le_const S β F)
  have hK1_eq := hK1_ker
  rw [← gaugeProjL2_comp_transferOpL2_pow S β (Θ - 2 - t) hRt] at hK1_eq
  have hK2_eq := hK2_ker
  rw [← transferOpL2_pow_eq_iterKernel S β t ht] at hK2_eq
  have hK1m : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
      ∫ y, physIterKernel S β (Θ - 2 - t) (p.1, y) *
        markedStepKernel S β (reflectTwoSliceMark S F) (y, p.2) ∂(sliceHaar S)) :=
    (((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable
  have hK1b : ∀ x z, |∫ y, physIterKernel S β (Θ - 2 - t) (x, y) *
      markedStepKernel S β (reflectTwoSliceMark S F) (y, z) ∂(sliceHaar S)| ≤ M_Rt * M_F := fun x z => by
    have hint : Integrable (fun y => |physIterKernel S β (Θ - 2 - t) (x, y) *
        markedStepKernel S β (reflectTwoSliceMark S F) (y, z)|) (sliceHaar S) := by
      have hm : Measurable (fun y => |physIterKernel S β (Θ - 2 - t) (x, y) *
          markedStepKernel S β (reflectTwoSliceMark S F) (y, z)|) :=
        (((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp
            (measurable_id.prodMk measurable_const))).abs
      refine Integrable.of_bound hm.aestronglyMeasurable (M_Rt * M_F) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul (physIterKernel_abs_le S β (Θ - 2 - t) hRt x y)
        (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) y z) (abs_nonneg _) hM_Rt0
    calc |∫ y, physIterKernel S β (Θ - 2 - t) (x, y) *
            markedStepKernel S β (reflectTwoSliceMark S F) (y, z) ∂(sliceHaar S)|
        ≤ ∫ y, |physIterKernel S β (Θ - 2 - t) (x, y) *
            markedStepKernel S β (reflectTwoSliceMark S F) (y, z)| ∂(sliceHaar S) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, (M_Rt * M_F) ∂(sliceHaar S) :=
          integral_mono hint (integrable_const _) fun y => by
            rw [abs_mul]
            exact mul_le_mul (physIterKernel_abs_le S β (Θ - 2 - t) hRt x y)
              (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) y z) (abs_nonneg _) hM_Rt0
      _ = M_Rt * M_F := by rw [integral_const, probReal_univ, one_smul]
  have hK2m : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
      ∫ y, Function.uncurry (iterKernel S β t) (p.1, y) *
        markedStepKernel S β F (y, p.2) ∂(sliceHaar S)) :=
    (((iterKernel_bounds_and_meas S β t ht).1.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_markedStepKernel S β F).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable
  have hK2b : ∀ x z, |∫ y, Function.uncurry (iterKernel S β t) (x, y) *
      markedStepKernel S β F (y, z) ∂(sliceHaar S)| ≤ M_t * M_F := fun x z => by
    have hint : Integrable (fun y => |Function.uncurry (iterKernel S β t) (x, y) *
        markedStepKernel S β F (y, z)|) (sliceHaar S) := by
      have hm : Measurable (fun y => |Function.uncurry (iterKernel S β t) (x, y) *
          markedStepKernel S β F (y, z)|) :=
        (((iterKernel_bounds_and_meas S β t ht).1.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_markedStepKernel S β F).comp (measurable_id.prodMk measurable_const))).abs
      refine Integrable.of_bound hm.aestronglyMeasurable (M_t * M_F) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      have hbd := (iterKernel_bounds_and_meas S β t ht).2 x y
      rw [Function.uncurry, abs_of_pos (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hbd.1)]
      exact mul_le_mul hbd.2 (markedStepKernel_abs_le_const S β F y z) (abs_nonneg _) hM_t0
    calc |∫ y, Function.uncurry (iterKernel S β t) (x, y) *
            markedStepKernel S β F (y, z) ∂(sliceHaar S)|
        ≤ ∫ y, |Function.uncurry (iterKernel S β t) (x, y) *
            markedStepKernel S β F (y, z)| ∂(sliceHaar S) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, (M_t * M_F) ∂(sliceHaar S) :=
          integral_mono hint (integrable_const _) fun y => by
            rw [abs_mul]
            have hbd := (iterKernel_bounds_and_meas S β t ht).2 x y
            rw [Function.uncurry, abs_of_pos (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hbd.1)]
            exact mul_le_mul hbd.2 (markedStepKernel_abs_le_const S β F y z) (abs_nonneg _) hM_t0
      _ = M_t * M_F := by rw [integral_const, probReal_univ, one_smul]
  have htr_ker := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (fun p => ∫ y, physIterKernel S β (Θ - 2 - t) (p.1, y) *
      markedStepKernel S β (reflectTwoSliceMark S F) (y, p.2) ∂(sliceHaar S))
    (fun p => ∫ y, Function.uncurry (iterKernel S β t) (p.1, y) *
      markedStepKernel S β F (y, p.2) ∂(sliceHaar S))
    hK1m hK2m (mul_nonneg hM_Rt0 hM_F0) (mul_nonneg hM_t0 hM_F0) hK1b hK2b b
  rw [← hK1_eq, ← hK2_eq] at htr_ker
  have hF_sum : Summable (fun x => ⟪b x, A_op (b x)⟫) := Summable.of_abs htr_ker.1
  -- `b_perp` vanishes since `A_op` maps into `physSubspace S`
  have hperp0 : ∀ j : w_perp, ⟪b (Sum.inr j), A_op (b (Sum.inr j))⟫ = 0 := by
    intro j
    have hb_eq : b (Sum.inr j) = (b_perp j : Lp ℝ 2 (sliceHaar S)) :=
      combinePhysOrthoBasis_inr S b_phys b_perp j
    rw [hb_eq]
    have hmem : A_op (b_perp j : Lp ℝ 2 (sliceHaar S)) ∈ physSubspace S := by
      rw [mem_physSubspace_iff]
      exact ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) _
    rw [real_inner_comm]
    exact (b_perp j).2 _ hmem
  -- On `b_phys`, `A_op` restricts to `T_phys^(Θ-2-t) ∘ A_F^* ∘ T_phys^t ∘ A_F`
  have hA_phys : ∀ x : physSubspace S,
      ⟪(x : Lp ℝ 2 (sliceHaar S)), A_op (x : Lp ℝ 2 (sliceHaar S))⟫ =
      ⟪x, ((physTransferOpL2 S β) ^ (Θ - 2 - t))
        (markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
          (((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF x)))⟫ := by
    intro x
    have hpow_coe : ∀ (m : ℕ) (y : physSubspace S),
        (((physTransferOpL2 S β) ^ m) y : Lp ℝ 2 (sliceHaar S)) = ((transferOpL2 S β) ^ m) y.1 := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ r ih =>
        intro y
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change transferOpL2 S β (((physTransferOpL2 S β) ^ r) y : Lp ℝ 2 (sliceHaar S)) = _
        rw [ih y]
    change ⟪(x : Lp ℝ 2 (sliceHaar S)),
      gaugeProjL2 S (((transferOpL2 S β) ^ (Θ - 2 - t)) (markedStepOpL2 S β (reflectTwoSliceMark S F)
        (((transferOpL2 S β) ^ t) (markedStepOpL2 S β F x.1))))⟫ = _
    have h1 : (((transferOpL2 S β) ^ t) (markedStepOpL2 S β F x.1)) =
        ((((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF x) : physSubspace S) :
          Lp ℝ 2 (sliceHaar S)) := (hpow_coe t (markedStepPhysOp S β F hF x)).symm
    rw [h1]
    have h2 : markedStepOpL2 S β (reflectTwoSliceMark S F)
        ((((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF x) : physSubspace S) :
          Lp ℝ 2 (sliceHaar S)) =
        ((markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
          (((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF x)) : physSubspace S) :
          Lp ℝ 2 (sliceHaar S)) := rfl
    rw [h2, ← hpow_coe (Θ - 2 - t)]
    have hmem := (((physTransferOpL2 S β) ^ (Θ - 2 - t))
      (markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
        (((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF x)))).2
    rw [(mem_physSubspace_iff S _).mp hmem]
    rfl
  -- Evaluate the trace sum over `b = (b_pos ⊕ b_ker) ⊕ b_perp`
  have htr_lhs : (∑' x, ⟪b x, A_op (b x)⟫) =
      ∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ (Θ - 2 - t) *
          (∑' j : physPosIdx S hβ,
            (physEigenval S hβ j.1) ^ t *
              ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2) := by
    have hsp1 := (hF_sum.comp_injective Sum.inl_injective).tsum_sum
      (hF_sum.comp_injective Sum.inr_injective)
    rw [hsp1, tsum_congr hperp0, tsum_zero, add_zero]
    have hF_phys : Summable (fun y => ⟪b (Sum.inl y), A_op (b (Sum.inl y))⟫) :=
      hF_sum.comp_injective Sum.inl_injective
    have hsp2 := (hF_phys.comp_injective Sum.inl_injective).tsum_sum
      (hF_phys.comp_injective Sum.inr_injective)
    rw [hsp2]
    have hpow_sa : ∀ (m : ℕ) (x y : physSubspace S),
        ⟪((physTransferOpL2 S β) ^ m) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ m) y⟫ := by
      intro m
      induction m with
      | zero => intro x y; rfl
      | succ r ih =>
        intro x y
        calc ⟪((physTransferOpL2 S β) ^ (r + 1)) x, y⟫
            = ⟪((physTransferOpL2 S β) ^ r) (physTransferOpL2 S β x), y⟫ := by
                rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          _ = ⟪physTransferOpL2 S β x, ((physTransferOpL2 S β) ^ r) y⟫ := ih _ _
          _ = ⟪x, physTransferOpL2 S β (((physTransferOpL2 S β) ^ r) y)⟫ :=
                physTransferOpL2_selfAdjoint S β _ _
          _ = ⟪x, ((physTransferOpL2 S β) ^ (r + 1)) y⟫ := by
                rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hker0 : ∀ j : w_ker,
        ⟪b (Sum.inl (Sum.inr j)), A_op (b (Sum.inl (Sum.inr j)))⟫ = 0 := by
      intro j
      have hb_eq : b (Sum.inl (Sum.inr j)) = ((b_ker j : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
        rw [combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inr]
      rw [hb_eq, hA_phys, ← hpow_sa (Θ - 2 - t)]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Θ - 2 - t ≠ 0)
      rw [hr, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hx0 : physTransferOpL2 S β (b_ker j).1 = 0 := (b_ker j).2
      rw [hx0, map_zero, inner_zero_left]
    rw [tsum_congr hker0, tsum_zero, add_zero]
    refine tsum_congr fun i => ?_
    have hb_eq : b (Sum.inl (Sum.inl i)) = ((physEigenvec S hβ i.1 : physSubspace S) : Lp ℝ 2 (sliceHaar S)) := by
      rw [combinePhysOrthoBasis_inl, combineSubspaceOrthoBasis_inl, hb_pos i]
    rw [hb_eq, hA_phys, ← hpow_sa (Θ - 2 - t)]
    have hpow_eig : ∀ (n m : ℕ),
        ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
          (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
      intro n m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
          hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
    rw [hpow_eig i.1 (Θ - 2 - t)]
    have hsmul : ⟪(physEigenval S hβ i.1) ^ (Θ - 2 - t) • physEigenvec S hβ i.1,
        markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
          (((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF (physEigenvec S hβ i.1)))⟫ =
        (physEigenval S hβ i.1) ^ (Θ - 2 - t) *
          ⟪physEigenvec S hβ i.1,
            markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
              (((physTransferOpL2 S β) ^ t) (markedStepPhysOp S β F hF (physEigenvec S hβ i.1)))⟫ := by
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
    rw [hsmul]
    congr 1
    rw [real_inner_comm, markedStepPhysOp_adjoint S β F hF, real_inner_comm]
    exact physTransferOpL2_pow_quadratic_eq_tsum S hβ t ht
      (markedStepPhysOp S β F hF (physEigenvec S hβ i.1))
  have htr_eq : (∑' x, ⟪b x, A_op (b x)⟫) =
      ∫ U₁, ∫ U₃,
        (∫ U₀, physIterKernel S β (Θ - 2 - t) (U₃, U₀) *
          markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) ∂(sliceHaar S)) *
        (∫ U₂, iterKernel S β t U₁ U₂ * markedStepKernel S β F (U₂, U₃) ∂(sliceHaar S))
        ∂(sliceHaar S) ∂(sliceHaar S) := htr_ker.2
  rw [← htr_lhs, htr_eq]
  -- Match the 4-fold integral by 3 applications of Fubini (`integral_integral_swap`):
  -- `(U₀, U₁, U₂, U₃) ↦ (U₁, U₀, U₂, U₃) ↦ (U₁, U₀, U₃, U₂) ↦ (U₁, U₃, U₀, U₂)`.
  unfold twoSliceFourSliceIntegral
  let G : SpatialConfig S → SpatialConfig S → SpatialConfig S → SpatialConfig S → ℝ :=
    fun U₀ U₁ U₂ U₃ =>
      markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
      iterKernel S β t U₁ U₂ *
      markedStepKernel S β F (U₂, U₃) *
      physIterKernel S β (Θ - 2 - t) (U₃, U₀)
  have hG_bound : ∀ U₀ U₁ U₂ U₃, ‖G U₀ U₁ U₂ U₃‖ ≤ M_F * M_t * M_F * M_Rt := by
    intro U₀ U₁ U₂ U₃
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hIt := (iterKernel_bounds_and_meas S β t ht).2 U₁ U₂
    rw [abs_of_pos (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1)]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) _ _)
          hIt.2 (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) t) hIt.1).le hM_F0)
        (markedStepKernel_abs_le_const S β F _ _) (abs_nonneg _) (mul_nonneg hM_F0 hM_t0))
      (physIterKernel_abs_le S β (Θ - 2 - t) hRt _ _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hM_F0 hM_t0) hM_F0)
  have hG_meas : Measurable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
      G z.1.1 z.1.2 z.2.1 z.2.2) := by
    have m0 : Measurable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) => z.1.1) :=
      measurable_fst.comp measurable_fst
    have m1 : Measurable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) => z.1.2) :=
      measurable_snd.comp measurable_fst
    have m2 : Measurable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have m3 : Measurable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) => z.2.2) :=
      measurable_snd.comp measurable_snd
    exact ((((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp (m0.prodMk m1)).mul
      ((iterKernel_bounds_and_meas S β t ht).1.comp (m1.prodMk m2))).mul
      ((measurable_markedStepKernel S β F).comp (m2.prodMk m3))).mul
      ((measurable_physIterKernel S β (Θ - 2 - t) hRt).comp (m3.prodMk m0))
  have hG_int_23 : ∀ U₀ U₁, Integrable (Function.uncurry fun U₂ U₃ => G U₀ U₁ U₂ U₃)
      ((sliceHaar S).prod (sliceHaar S)) := fun U₀ U₁ => by
    have hm23 : Measurable (Function.uncurry fun U₂ U₃ => G U₀ U₁ U₂ U₃) :=
      hG_meas.comp ((measurable_const (a := (U₀, U₁))).prodMk measurable_id)
    refine Integrable.of_bound hm23.aestronglyMeasurable
      (M_F * M_t * M_F * M_Rt) (Eventually.of_forall fun p => hG_bound U₀ U₁ p.1 p.2)
  have hG_int_01 : Integrable (Function.uncurry fun U₀ U₁ =>
        ∫ U₂, ∫ U₃, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S))
      ((sliceHaar S).prod (sliceHaar S)) := by
    have hint4 : Integrable (fun z : (SpatialConfig S × SpatialConfig S) × (SpatialConfig S × SpatialConfig S) =>
        G z.1.1 z.1.2 z.2.1 z.2.2)
        (((sliceHaar S).prod (sliceHaar S)).prod ((sliceHaar S).prod (sliceHaar S))) :=
      Integrable.of_bound hG_meas.aestronglyMeasurable (M_F * M_t * M_F * M_Rt)
        (Eventually.of_forall fun z => hG_bound z.1.1 z.1.2 z.2.1 z.2.2)
    refine hint4.integral_prod_left.congr (Eventually.of_forall fun p => ?_)
    exact integral_prod _ (hG_int_23 p.1 p.2)
  have hswap1 : (∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₀, ∫ U₂, ∫ U₃, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) :=
    integral_integral_swap hG_int_01
  have hswap2 : (∫ U₁, ∫ U₀, ∫ U₂, ∫ U₃, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₀, ∫ U₃, ∫ U₂, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    exact integral_integral_swap (hG_int_23 U₀ U₁)
  have hswap3 : (∫ U₁, ∫ U₀, ∫ U₃, ∫ U₂, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₃, ∫ U₀, ∫ U₂, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    have hG_int_03 : Integrable (Function.uncurry fun U₀ U₃ => ∫ U₂, G U₀ U₁ U₂ U₃ ∂(sliceHaar S))
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm032 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          G q.1.1 U₁ q.2 q.1.2) :=
        hG_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      have hint032 : Integrable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          G q.1.1 U₁ q.2 q.1.2) (((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S)) :=
        Integrable.of_bound hm032.aestronglyMeasurable (M_F * M_t * M_F * M_Rt)
          (Eventually.of_forall fun q => hG_bound q.1.1 U₁ q.2 q.1.2)
      exact hint032.integral_prod_left
    exact integral_integral_swap hG_int_03
  change (∫ U₀, ∫ U₁, ∫ U₂, ∫ U₃, G U₀ U₁ U₂ U₃ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) = _
  rw [hswap1, hswap2, hswap3]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₃ => ?_)
  have hfactor : ∀ U₀, (∫ U₂, G U₀ U₁ U₂ U₃ ∂(sliceHaar S)) =
      (physIterKernel S β (Θ - 2 - t) (U₃, U₀) *
        markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁)) *
      (∫ U₂, iterKernel S β t U₁ U₂ * markedStepKernel S β F (U₂, U₃) ∂(sliceHaar S)) := by
    intro U₀
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    dsimp only [G]; ring
  simp_rw [hfactor]
  rw [integral_mul_const]

/-- Helper: `(λ_i / r0)^k = exp(-(k * E_i))` for `i : physPosIdx S hβ`. -/
lemma physEigenval_div_r0_pow_eq_exp_neg_energy {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (i : physPosIdx S hβ) (k : ℕ) :
    (physEigenval S hβ i.1 / E.r0) ^ k =
      Real.exp (-((k : ℝ) * physExcitationEnergy S hβ E i)) := by
  unfold physExcitationEnergy
  rw [mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log (div_pos i.2 E.r0_pos)]

/-- **MAIN THEOREM 1 (ACTUAL ALL-LINKS TWO-SLICE MARKED H0 IDENTITY, `0 ≤ β`, `Θ ≥ 4`, `R = Θ - 2`, `1 ≤ t ≤ R - 1`):**
$$\frac{\mathrm{full4DTwoSliceMarkedIntegral}(S, \beta, F, \Theta, t)}{E.r_0^{\Theta}}
  = \mathrm{perNum}\bigl(E_{\mathrm{spec}}, w_F, \Theta - 2, t\bigr).$$ -/
theorem full4DTwoSliceMarkedIntegral_div_r0_eq_perNum {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ t : ℕ} [NeZero Θ] (ht : 1 ≤ t) (htΘ : t + 2 < Θ) :
    full4DTwoSliceMarkedIntegral S β F Θ t htΘ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy S hβ E)
        (twoSliceMarkWeights S hβ E F hF)
        ((Θ - 2 : ℕ) : ℝ) (t : ℝ) := by
  rw [full4DTwoSliceMarkedIntegral_eq_seamRSlice S β F hF Θ t htΘ,
    twoSliceSeamRSlice_eq_fourSlice S β F hF ht htΘ,
    twoSliceFourSlice_eq_physTrace S hβ F hF ht htΘ]
  unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
  rw [div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  have hΘ_split : E.r0 ^ Θ = E.r0 ^ (Θ - 2 - t) * (E.r0 ^ t * E.r0 ^ 2) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hfactor : (physEigenval S hβ i.1) ^ (Θ - 2 - t) *
        (∑' j : physPosIdx S hβ,
          (physEigenval S hβ j.1) ^ t *
            ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2) *
        (E.r0 ^ Θ)⁻¹ =
      ((physEigenval S hβ i.1) ^ (Θ - 2 - t) * (E.r0 ^ (Θ - 2 - t))⁻¹) *
        (∑' j : physPosIdx S hβ,
          ((physEigenval S hβ j.1) ^ t * (E.r0 ^ t)⁻¹) *
            ((E.r0⁻¹) ^ 2 *
              ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2)) := by
    rw [hΘ_split, mul_inv, mul_inv]
    have hpull : (physEigenval S hβ i.1) ^ (Θ - 2 - t) *
        (∑' j : physPosIdx S hβ,
          (physEigenval S hβ j.1) ^ t *
            ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2) *
        ((E.r0 ^ (Θ - 2 - t))⁻¹ * ((E.r0 ^ t)⁻¹ * (E.r0 ^ 2)⁻¹)) =
      ((physEigenval S hβ i.1) ^ (Θ - 2 - t) * (E.r0 ^ (Θ - 2 - t))⁻¹) *
        ((∑' j : physPosIdx S hβ,
          (physEigenval S hβ j.1) ^ t *
            ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2) *
          ((E.r0 ^ t)⁻¹ * (E.r0 ^ 2)⁻¹)) := by ring
    rw [hpull, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun j => ?_
    rw [inv_pow]; ring
  rw [hfactor]
  have h1 : (physEigenval S hβ i.1) ^ (Θ - 2 - t) * (E.r0 ^ (Θ - 2 - t))⁻¹ =
      Real.exp (-((((Θ - 2 : ℕ) : ℝ) - (t : ℝ)) * physExcitationEnergy S hβ E i)) := by
    have hsub : ((Θ - 2 : ℕ) : ℝ) - (t : ℝ) = ((Θ - 2 - t : ℕ) : ℝ) :=
      (Nat.cast_sub (by omega : t ≤ Θ - 2)).symm
    rw [hsub, ← div_eq_mul_inv, ← div_pow,
      physEigenval_div_r0_pow_eq_exp_neg_energy S hβ E i (Θ - 2 - t)]
  rw [h1]
  congr 1
  refine tsum_congr fun j => ?_
  have h2 : (physEigenval S hβ j.1) ^ t * (E.r0 ^ t)⁻¹ =
      Real.exp (-((t : ℝ) * physExcitationEnergy S hβ E j)) := by
    rw [← div_eq_mul_inv, ← div_pow, physEigenval_div_r0_pow_eq_exp_neg_energy S hβ E j t]
  have h3 : (E.r0⁻¹) ^ 2 *
        ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ ^ 2 =
      twoSliceMarkWeights S hβ E F hF j i := by
    unfold twoSliceMarkWeights markedStepNormPhysOp
    have hsm : ⟪physEigenvec S hβ j.1,
        (E.r0⁻¹ • markedStepPhysOp S β F hF) (physEigenvec S hβ i.1)⟫ =
        E.r0⁻¹ * ⟪physEigenvec S hβ j.1, markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ := by
      change ⟪physEigenvec S hβ j.1, E.r0⁻¹ • markedStepPhysOp S β F hF (physEigenvec S hβ i.1)⟫ = _
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
    rw [hsm, mul_pow]
  rw [h2, h3]

/-- **Reversed-Order Corollary (`F` at `0 → 1`, `reflect F` at `t + 1 → t + 2`):**
yields `perNum` with the transposed adjoint weights `adjW (twoSliceMarkWeights ...)`. -/
theorem full4DTwoSliceMarkedIntegralReversed_div_r0_eq_perNum_adjW {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ t : ℕ} [NeZero Θ] (ht : 1 ≤ t) (htΘ : t + 2 < Θ) :
    full4DTwoSliceMarkedIntegralReversed S β F Θ t htΘ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy S hβ E)
        (BridgeTwoMarkedThermalToVacuum.adjW (twoSliceMarkWeights S hβ E F hF))
        ((Θ - 2 : ℕ) : ℝ) (t : ℝ) := by
  rw [full4DTwoSliceMarkedIntegralReversed_eq_reflect,
    full4DTwoSliceMarkedIntegral_div_r0_eq_perNum S hβ E (reflectTwoSliceMark S F) hF.reflect ht htΘ]
  have hw : twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect =
      BridgeTwoMarkedThermalToVacuum.adjW (twoSliceMarkWeights S hβ E F hF) := by
    funext j i; exact twoSliceMarkWeights_reflect S hβ E F hF j i
  rw [hw]

end AllLinksTwoSliceMarkedH0

-- ============================================================================
-- Section 4: Automatic `h0/h1/h2` Summability (NO Self-Adjointness, NO `R = 1`)
--            & End-to-End Two-Slice DF First-Difference Bounds (`R = Θ - 2`)
-- ============================================================================

section TwoSliceDFBounds

variable (S : SpatialSlice)

/-- Generic product summability helper from uniform column bound + marginal summability. -/
private lemma summable_coef_of_col_le {ι : Type*} (E_spec : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hws : ∀ i, Summable fun j => w j i) (K : ℝ) (_hK0 : 0 ≤ K)
    (hK : ∀ i, BridgeTwoMarkedThermalToVacuum.col w i ≤ K)
    {R : ℝ} (hZ : Summable fun i => Real.exp (-(R * E_spec i))) :
    Summable (BridgeTwoPeriodicFirstDifference.coef E_spec w R) := by
  have hnn : ∀ p : ι × ι, 0 ≤ BridgeTwoPeriodicFirstDifference.coef E_spec w R p := fun p =>
    mul_nonneg (Real.exp_pos _).le (hw p.2 p.1)
  have hfiber : ∀ i : ι, Summable (fun j => BridgeTwoPeriodicFirstDifference.coef E_spec w R (i, j)) :=
    fun i => by
      unfold BridgeTwoPeriodicFirstDifference.coef
      dsimp only
      exact (hws i).mul_left _
  have htsum_le : ∀ i : ι,
      (∑' j, BridgeTwoPeriodicFirstDifference.coef E_spec w R (i, j)) ≤
        K * Real.exp (-(R * E_spec i)) := fun i => by
    unfold BridgeTwoPeriodicFirstDifference.coef
    dsimp only
    rw [tsum_mul_left, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK i) (Real.exp_pos _).le
  have htsum_s : Summable (fun i => ∑' j, BridgeTwoPeriodicFirstDifference.coef E_spec w R (i, j)) :=
    (hZ.mul_left K).of_nonneg_of_le (fun i => tsum_nonneg fun j => hnn (i, j)) htsum_le
  exact (summable_prod_of_nonneg hnn).mpr ⟨hfiber, htsum_s⟩

/-- Automatic `h0` summability (`R ≥ 2`, `0 ≤ β`) for any bounded two-slice mark `F`
(uses column bound `col w_F i ≤ F.bound²` only; NO `R = 1` premise). -/
theorem twoSliceMark_df_summable_h0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F) {R : ℕ} (hR : 2 ≤ R) :
    Summable (BridgeTwoPeriodicFirstDifference.coef
      (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF) (R : ℝ)) := by
  haveI : NeZero R := ⟨by omega⟩
  have hZ := (physZth_eq_normalized_seamGauge S hβ E R hR).1
  refine summable_coef_of_col_le (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF)
    (twoSliceMarkWeights_nonneg S hβ E F hF)
    (fun i => (physTransferOpL2_endpoint_parseval_split S hβ
      (markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1))).1)
    (F.bound ^ 2) (sq_nonneg _)
    (fun i => (twoSliceMarkWeights_col_le S hβ E F hF i).1.trans
      (twoSliceMarkWeights_col_le S hβ E F hF i).2) hZ

/-- Automatic interior summability (`R ≥ 2`, `1 ≤ u ≤ R - 1`, `0 ≤ β`) for any bounded two-slice
mark `F`, WITHOUT requiring self-adjointness (`w j i = w i j`) or `R = 1`:
uses AM–GM together with BOTH the column bound `col w_F i ≤ B²` and the row bound
`∑' i, w_F j i ≤ B²` (via `reflectTwoSliceMark`). -/
theorem twoSliceMark_df_summable_interior {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (F : BoundedTwoSliceMark S) (hF : IsTwoSliceGaugeInvariant S F)
    {R u : ℕ} (hR : 2 ≤ R) (hu1 : 1 ≤ u) (huR : u ≤ R - 1) :
    Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      BridgeTwoPeriodicFirstDifference.coef
        (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF) (R : ℝ) p *
        Real.exp (-((u : ℝ) * BridgeTwoPeriodicFirstDifference.omega
          (physExcitationEnergy S hβ E) p))) := by
  have hZ2 := (physZth_eq_normalized_seamGauge S hβ E 2 le_rfl).1
  have hcol_s : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) *
        twoSliceMarkWeights S hβ E F hF p.2 p.1) :=
    summable_coef_of_col_le (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF)
      (twoSliceMarkWeights_nonneg S hβ E F hF)
      (fun i => (physTransferOpL2_endpoint_parseval_split S hβ
        (markedStepNormPhysOp S β E F hF (physEigenvec S hβ i.1))).1)
      (F.bound ^ 2) (sq_nonneg _)
      (fun i => (twoSliceMarkWeights_col_le S hβ E F hF i).1.trans
        (twoSliceMarkWeights_col_le S hβ E F hF i).2) hZ2
  have hrow_s : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) *
        twoSliceMarkWeights S hβ E F hF p.2 p.1) := by
    have hrefl := summable_coef_of_col_le (physExcitationEnergy S hβ E)
      (twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect)
      (twoSliceMarkWeights_nonneg S hβ E (reflectTwoSliceMark S F) hF.reflect)
      (fun j => (physTransferOpL2_endpoint_parseval_split S hβ
        (markedStepNormPhysOp S β E (reflectTwoSliceMark S F) hF.reflect
          (physEigenvec S hβ j.1))).1)
      (F.bound ^ 2) (sq_nonneg _)
      (fun j => (twoSliceMarkWeights_col_le S hβ E (reflectTwoSliceMark S F) hF.reflect j).1.trans
        (twoSliceMarkWeights_col_le S hβ E (reflectTwoSliceMark S F) hF.reflect j).2) hZ2
    have hswap : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
        BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ E)
          (twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect) (2 : ℝ) (p.2, p.1)) :=
      hrefl.comp_injective Prod.swap_injective
    refine hswap.congr fun p => ?_
    unfold BridgeTwoPeriodicFirstDifference.coef
    rw [twoSliceMarkWeights_reflect S hβ E F hF]
    rfl
  have hdom : Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      (1 / 2 : ℝ) * (Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) *
          twoSliceMarkWeights S hβ E F hF p.2 p.1 +
        Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) *
          twoSliceMarkWeights S hβ E F hF p.2 p.1)) :=
    (hcol_s.add hrow_s).mul_left (1 / 2)
  refine hdom.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
  · unfold BridgeTwoPeriodicFirstDifference.coef
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (twoSliceMarkWeights_nonneg S hβ E F hF _ _))
      (Real.exp_pos _).le
  · unfold BridgeTwoPeriodicFirstDifference.coef BridgeTwoPeriodicFirstDifference.omega
    have hE1 : 0 ≤ physExcitationEnergy S hβ E p.1 := physExcitationEnergy_nonneg S hβ E p.1
    have hE2 : 0 ≤ physExcitationEnergy S hβ E p.2 := physExcitationEnergy_nonneg S hβ E p.2
    have hRu : (1 : ℝ) ≤ (R : ℝ) - (u : ℝ) := by
      have : (1 : ℕ) + u ≤ R := by omega
      have hcast : (1 : ℝ) + (u : ℝ) ≤ (R : ℝ) := by exact_mod_cast this
      linarith
    have hu1' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hexp_eq : Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E p.1)) *
          twoSliceMarkWeights S hβ E F hF p.2 p.1 *
          Real.exp (-((u : ℝ) * (physExcitationEnergy S hβ E p.2 - physExcitationEnergy S hβ E p.1))) =
        (Real.exp (-(((R : ℝ) - (u : ℝ)) * physExcitationEnergy S hβ E p.1)) *
          Real.exp (-((u : ℝ) * physExcitationEnergy S hβ E p.2))) *
          twoSliceMarkWeights S hβ E F hF p.2 p.1 := by
      rw [mul_right_comm, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [hexp_eq]
    have h1 : Real.exp (-(((R : ℝ) - (u : ℝ)) * physExcitationEnergy S hβ E p.1)) ≤
        Real.exp (-physExcitationEnergy S hβ E p.1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-((u : ℝ) * physExcitationEnergy S hβ E p.2)) ≤
        Real.exp (-physExcitationEnergy S hβ E p.2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le : Real.exp (-(((R : ℝ) - (u : ℝ)) * physExcitationEnergy S hβ E p.1)) *
          Real.exp (-((u : ℝ) * physExcitationEnergy S hβ E p.2)) ≤
        Real.exp (-physExcitationEnergy S hβ E p.1) * Real.exp (-physExcitationEnergy S hβ E p.2) :=
      mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
    have hamgm : Real.exp (-physExcitationEnergy S hβ E p.1) *
          Real.exp (-physExcitationEnergy S hβ E p.2) ≤
        (1 / 2 : ℝ) * (Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) +
          Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2))) := by
      have hsq : 0 ≤ (Real.exp (-physExcitationEnergy S hβ E p.1) -
          Real.exp (-physExcitationEnergy S hβ E p.2)) ^ 2 := sq_nonneg _
      have he1 : Real.exp (-physExcitationEnergy S hβ E p.1) ^ 2 =
          Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-physExcitationEnergy S hβ E p.2) ^ 2 =
          Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
    have hw_nn : 0 ≤ twoSliceMarkWeights S hβ E F hF p.2 p.1 :=
      twoSliceMarkWeights_nonneg S hβ E F hF p.2 p.1
    calc (Real.exp (-(((R : ℝ) - (u : ℝ)) * physExcitationEnergy S hβ E p.1)) *
            Real.exp (-((u : ℝ) * physExcitationEnergy S hβ E p.2))) *
            twoSliceMarkWeights S hβ E F hF p.2 p.1
        ≤ ((1 / 2 : ℝ) * (Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) +
            Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)))) *
            twoSliceMarkWeights S hβ E F hF p.2 p.1 :=
          mul_le_mul_of_nonneg_right (hprod_le.trans hamgm) hw_nn
      _ = (1 / 2 : ℝ) * (Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.1)) *
            twoSliceMarkWeights S hβ E F hF p.2 p.1 +
          Real.exp (-((2 : ℝ) * physExcitationEnergy S hβ E p.2)) *
            twoSliceMarkWeights S hβ E F hF p.2 p.1) := by ring

/-- **MAIN THEOREM 2 (End-to-End All-Links Two-Slice Marked DF First-Difference Bound, `R = Θ - 2`, `1 ≤ t`, `t + s ≤ Θ - 3`):**
For any finite spatial slice `S`, `0 ≤ β`, `Θ ≥ 4`, bounded two-slice gauge-invariant mark `F`,
and strictly interior `1 ≤ t`, `t + s ≤ Θ - 3` (`t ≥ 1` only; at `t = 0` the nonnegative kernel
endpoint correction can contribute), the actual all-links periodic correlator satisfies the exact
`BridgeTwoPeriodicFirstDifference` bound with `R = Θ - 2`, `K = F.bound²`, and `M = physExcitationGap S β`. -/
theorem full4DTwoSliceMarked_firstDiff_le_bounded {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ t s : ℕ} [NeZero Θ]
    (ht : 1 ≤ t) (hts : t + s + 2 < Θ) :
    full4DTwoSliceMarkedIntegral S β F Θ t (by omega) / full4DPeriodicWilsonPartition S β Θ -
      full4DTwoSliceMarkedIntegral S β F Θ (t + s) hts / full4DPeriodicWilsonPartition S β Θ ≤
      F.bound ^ 2 *
        (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) ((Θ - 2 : ℕ) : ℝ) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E)
              ((Θ - 2 : ℕ) : ℝ) (physZeroIdx S hβ E)) /
        BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (Θ : ℝ) := by
  have hΘ2 : 2 ≤ Θ := by omega
  have hR2 : 2 ≤ Θ - 2 := by omega
  have hZΘ_eq := (physZth_eq_normalized_seamGauge S hβ E Θ hΘ2).2.1
  have hZΘ_ge := (physZth_eq_normalized_seamGauge S hβ E Θ hΘ2).2.2
  have hZΘ_pos : 0 < BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (Θ : ℝ) := by
    linarith
  have hpart_eq : full4DPeriodicWilsonPartition S β Θ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (Θ : ℝ) := by
    rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral, hZΘ_eq]
  have hratio_t : full4DTwoSliceMarkedIntegral S β F Θ t (by omega) / full4DPeriodicWilsonPartition S β Θ =
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E)
        (twoSliceMarkWeights S hβ E F hF) ((Θ - 2 : ℕ) : ℝ) (t : ℝ) (Θ : ℝ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [← full4DTwoSliceMarkedIntegral_div_r0_eq_perNum S hβ E F hF ht (by omega), ← hpart_eq,
      div_div_div_cancel_right₀ (pow_pos E.r0_pos Θ).ne']
  have hratio_ts : full4DTwoSliceMarkedIntegral S β F Θ (t + s) hts / full4DPeriodicWilsonPartition S β Θ =
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ E)
        (twoSliceMarkWeights S hβ E F hF) ((Θ - 2 : ℕ) : ℝ) ((t : ℝ) + (s : ℝ)) (Θ : ℝ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [show (t : ℝ) + (s : ℝ) = ((t + s : ℕ) : ℝ) by push_cast; ring]
    rw [← full4DTwoSliceMarkedIntegral_div_r0_eq_perNum S hβ E F hF (by omega) hts, ← hpart_eq,
      div_div_div_cancel_right₀ (pow_pos E.r0_pos Θ).ne']
  rw [hratio_t, hratio_ts]
  have hgap := physExcitationEnergy_ge_gap S hβ E
  haveI : NeZero (Θ - 2) := ⟨by omega⟩
  exact BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded
    (physExcitationEnergy S hβ E) (twoSliceMarkWeights S hβ E F hF)
    (twoSliceMarkWeights_nonneg S hβ E F hF)
    (physExcitationEnergy_nonneg S hβ E)
    (physExcitationEnergy_zero S hβ E)
    (physExcitationGap_pos S hβ).le
    (fun i hi => hgap i hi)
    (fun i => (twoSliceMarkWeights_col_le S hβ E F hF i).1.trans
      (twoSliceMarkWeights_col_le S hβ E F hF i).2)
    (Nat.cast_nonneg t) (Nat.cast_nonneg s) hZΘ_pos
    (physZth_eq_normalized_seamGauge S hβ E (Θ - 2) hR2).1
    (twoSliceMark_df_summable_h0 S hβ E F hF hR2)
    (twoSliceMark_df_summable_interior S hβ E F hF hR2 ht (by omega))
    (by
      have hts_s := twoSliceMark_df_summable_interior S hβ E F hF hR2 (u := t + s) (by omega) (by omega)
      simpa [Nat.cast_add] using hts_s)

/-- **Strong-Coupling `N`-Uniform Rate Corollary (`spatialTorus3D N`, `N ≥ 3`, `0 < β < √3 / 7`):**
Replaces the finite-volume Doeblin gap with the `N`-uniform strong-coupling lattice-unit gap
`M_sc = -Real.log (scRate β) > 0` from `SU2PhysicalStrongCouplingGapBridge`. -/
theorem full4DTwoSliceMarked_strongCoupling_firstDiff_le_bounded
    {N : ℕ} [NeZero N] (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β) (hβ_lt : 7 * β < Real.sqrt 3)
    (E : PrincipalEigenpair (spatialTorus3D N) β)
    (F : BoundedTwoSliceMark (spatialTorus3D N))
    (hF : IsTwoSliceGaugeInvariant (spatialTorus3D N) F)
    {Θ t s : ℕ} [NeZero Θ] (ht : 1 ≤ t) (hts : t + s + 2 < Θ) :
    full4DTwoSliceMarkedIntegral (spatialTorus3D N) β F Θ t (by omega) /
        full4DPeriodicWilsonPartition (spatialTorus3D N) β Θ -
      full4DTwoSliceMarkedIntegral (spatialTorus3D N) β F Θ (t + s) hts /
        full4DPeriodicWilsonPartition (spatialTorus3D N) β Θ ≤
      F.bound ^ 2 *
        (Real.exp (-((t : ℝ) * (-Real.log (scRate β)))) *
            BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy (spatialTorus3D N) hβ.le E)
              ((Θ - 2 : ℕ) : ℝ) +
          (1 - Real.exp (-((s : ℝ) * (-Real.log (scRate β))))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy (spatialTorus3D N) hβ.le E)
              ((Θ - 2 : ℕ) : ℝ) (physZeroIdx (spatialTorus3D N) hβ.le E)) /
        BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy (spatialTorus3D N) hβ.le E) (Θ : ℝ) := by
  have hΘ2 : 2 ≤ Θ := by omega
  have hR2 : 2 ≤ Θ - 2 := by omega
  have hZΘ_eq := (physZth_eq_normalized_seamGauge (spatialTorus3D N) hβ.le E Θ hΘ2).2.1
  have hZΘ_ge := (physZth_eq_normalized_seamGauge (spatialTorus3D N) hβ.le E Θ hΘ2).2.2
  have hZΘ_pos : 0 < BridgeTwoMarkedThermalToVacuum.Zth
      (physExcitationEnergy (spatialTorus3D N) hβ.le E) (Θ : ℝ) := by linarith
  have hpart_eq : full4DPeriodicWilsonPartition (spatialTorus3D N) β Θ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy (spatialTorus3D N) hβ.le E) (Θ : ℝ) := by
    rw [full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral, hZΘ_eq]
  have hratio_t : full4DTwoSliceMarkedIntegral (spatialTorus3D N) β F Θ t (by omega) /
        full4DPeriodicWilsonPartition (spatialTorus3D N) β Θ =
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy (spatialTorus3D N) hβ.le E)
        (twoSliceMarkWeights (spatialTorus3D N) hβ.le E F hF) ((Θ - 2 : ℕ) : ℝ) (t : ℝ) (Θ : ℝ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [← full4DTwoSliceMarkedIntegral_div_r0_eq_perNum (spatialTorus3D N) hβ.le E F hF ht (by omega),
      ← hpart_eq, div_div_div_cancel_right₀ (pow_pos E.r0_pos Θ).ne']
  have hratio_ts : full4DTwoSliceMarkedIntegral (spatialTorus3D N) β F Θ (t + s) hts /
        full4DPeriodicWilsonPartition (spatialTorus3D N) β Θ =
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy (spatialTorus3D N) hβ.le E)
        (twoSliceMarkWeights (spatialTorus3D N) hβ.le E F hF) ((Θ - 2 : ℕ) : ℝ)
        ((t : ℝ) + (s : ℝ)) (Θ : ℝ) := by
    unfold BridgeTwoMarkedThermalToVacuum.perGram
    rw [show (t : ℝ) + (s : ℝ) = ((t + s : ℕ) : ℝ) by push_cast; ring]
    rw [← full4DTwoSliceMarkedIntegral_div_r0_eq_perNum (spatialTorus3D N) hβ.le E F hF (by omega) hts,
      ← hpart_eq, div_div_div_cancel_right₀ (pow_pos E.r0_pos Θ).ne']
  rw [hratio_t, hratio_ts]
  have hM_nn : 0 ≤ -Real.log (scRate β) :=
    neg_nonneg.mpr (Real.log_nonpos (scRate_pos hβ).le (scRate_lt_one hβ_lt).le)
  haveI : NeZero (Θ - 2) := ⟨by omega⟩
  exact BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded
    (physExcitationEnergy (spatialTorus3D N) hβ.le E)
    (twoSliceMarkWeights (spatialTorus3D N) hβ.le E F hF)
    (twoSliceMarkWeights_nonneg (spatialTorus3D N) hβ.le E F hF)
    (physExcitationEnergy_nonneg (spatialTorus3D N) hβ.le E)
    (physExcitationEnergy_zero (spatialTorus3D N) hβ.le E)
    hM_nn
    (fun i hi => (physExcitationEnergy_ge_strongCoupling hN hβ hβ_lt E).2 i hi)
    (fun i => (twoSliceMarkWeights_col_le (spatialTorus3D N) hβ.le E F hF i).1.trans
      (twoSliceMarkWeights_col_le (spatialTorus3D N) hβ.le E F hF i).2)
    (Nat.cast_nonneg t) (Nat.cast_nonneg s) hZΘ_pos
    (physZth_eq_normalized_seamGauge (spatialTorus3D N) hβ.le E (Θ - 2) hR2).1
    (twoSliceMark_df_summable_h0 (spatialTorus3D N) hβ.le E F hF hR2)
    (twoSliceMark_df_summable_interior (spatialTorus3D N) hβ.le E F hF hR2 ht (by omega))
    (by
      have hts_s := twoSliceMark_df_summable_interior (spatialTorus3D N) hβ.le E F hF hR2
        (u := t + s) (by omega) (by omega)
      simpa [Nat.cast_add] using hts_s)

end TwoSliceDFBounds

-- ============================================================================
-- Section 5: Exact Degeneration to the Single-Slice Theorem (`d = 1 → d = 0`)
-- ============================================================================

section DegenerationToSingleSlice

variable (S : SpatialSlice)

/-- Embed a bounded measurable single-slice observable `f` (`|f x| ≤ B`) as a degenerate two-slice
(`d = 1`) mark depending only on the left spatial slice `x`: `F(x, v, y) = f(x)`. -/
def leftSliceTwoSliceMark (f : BoundedMeasurableObs (SpatialConfig S))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) : BoundedTwoSliceMark S where
  toFun x _ _ := f x
  measurable' := f.measurable'.comp (measurable_fst.comp measurable_fst)
  bound := B
  bound_nonneg := hB0
  abs_le x _ _ := hB x

lemma leftSliceTwoSliceMark_gaugeInvariant (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    IsTwoSliceGaugeInvariant S (leftSliceTwoSliceMark S f B hB0 hB) :=
  fun g₀ _ x _ _ => hf g₀ x

/-- For a degenerate left-slice mark `F(x, v, y) = f(x)`, the marked step operator factors
identically as `markedStepPhysOp = sliceMulPhysOp S f hf ∘L physTransferOpL2 S β`. -/
theorem markedStepPhysOp_leftSlice (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    markedStepPhysOp S β (leftSliceTwoSliceMark S f B hB0 hB)
        (leftSliceTwoSliceMark_gaugeInvariant S f hf B hB0 hB) =
      (sliceMulPhysOp S f hf) ∘L (physTransferOpL2 S β) := by
  ext1 x
  apply Subtype.ext
  apply Lp.ext
  have hker_eq : markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB) =
      fun p => f p.1 * physIterKernel S β 1 p := by
    funext ⟨U, V⟩
    unfold markedStepKernel leftSliceTwoSliceMark physIterKernel
    dsimp only
    rw [integral_const_mul]; rfl
  have hLHS := kernelOp_coeFn_ae (sliceHaar S)
    (markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB))
    (measurable_markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB))
    (mul_nonneg (leftSliceTwoSliceMark S f B hB0 hB).bound_nonneg (kernelCMax_pos S |β|).le)
    (markedStepKernel_abs_le_const S β (leftSliceTwoSliceMark S f B hB0 hB)) x.1
  have hT_eq : (physTransferOpL2 S β x : Lp ℝ 2 (sliceHaar S)) =
      kernelOp (sliceHaar S) (physIterKernel S β 1)
        (measurable_physIterKernel S β 1 le_rfl)
        (pow_nonneg (kernelCMax_pos S |β|).le 1)
        (physIterKernel_abs_le S β 1 le_rfl) x.1 := by
    have h1 : (physTransferOpL2 S β x : Lp ℝ 2 (sliceHaar S)) =
        (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ 1)) x.1 := by
      rw [pow_one, ContinuousLinearMap.comp_apply]
      have hx : gaugeProjL2 S x.1 = x.1 := (mem_physSubspace_iff S x.1).mp x.2
      change transferOpL2 S β x.1 = gaugeProjL2 S (transferOpL2 S β x.1)
      have hc := ContinuousLinearMap.ext_iff.mp (transferOpL2_comm_gaugeProjL2 S β) x.1
      change transferOpL2 S β (gaugeProjL2 S x.1) = gaugeProjL2 S (transferOpL2 S β x.1) at hc
      rwa [hx] at hc
    rw [h1, gaugeProjL2_comp_transferOpL2_pow S β 1 le_rfl]
  have hRHS1 := sliceMulOpL2_coeFn_ae S f (physTransferOpL2 S β x : Lp ℝ 2 (sliceHaar S))
  have hRHS2 := kernelOp_coeFn_ae (sliceHaar S) (physIterKernel S β 1)
    (measurable_physIterKernel S β 1 le_rfl) (pow_nonneg (kernelCMax_pos S |β|).le 1)
    (physIterKernel_abs_le S β 1 le_rfl) x.1
  rw [← hT_eq] at hRHS2
  filter_upwards [hLHS, hRHS1, hRHS2] with U hU1 hU2 hU3
  change (kernelOp (sliceHaar S) (markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB))
    _ _ _ x.1) U = (sliceMulOpL2 S f (physTransferOpL2 S β x : Lp ℝ 2 (sliceHaar S))) U
  rw [hU2, hU1, hU3, L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hsl1 : (kernelSlice (sliceHaar S)
      (markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB))
      (measurable_markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB))
      (mul_nonneg (leftSliceTwoSliceMark S f B hB0 hB).bound_nonneg (kernelCMax_pos S |β|).le)
      (markedStepKernel_abs_le_const S β (leftSliceTwoSliceMark S f B hB0 hB)) U) =ᵐ[sliceHaar S]
      fun V => markedStepKernel S β (leftSliceTwoSliceMark S f B hB0 hB) (U, V) := MemLp.coeFn_toLp _
  have hsl2 : (kernelSlice (sliceHaar S) (physIterKernel S β 1)
      (measurable_physIterKernel S β 1 le_rfl)
      (pow_nonneg (kernelCMax_pos S |β|).le 1)
      (physIterKernel_abs_le S β 1 le_rfl) U) =ᵐ[sliceHaar S]
      fun V => physIterKernel S β 1 (U, V) := MemLp.coeFn_toLp _
  filter_upwards [hsl1, hsl2] with V hV1 hV2
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hV1, hV2, hker_eq]
  dsimp only; ring

/-- Exact eigenbasis weight degeneration: `w_{leftSlice} j i = exp(-2 E_i) * sliceMulWeights j i`. -/
theorem twoSliceMarkWeights_leftSlice {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) (j i : physPosIdx S hβ) :
    twoSliceMarkWeights S hβ E (leftSliceTwoSliceMark S f B hB0 hB)
        (leftSliceTwoSliceMark_gaugeInvariant S f hf B hB0 hB) j i =
      Real.exp (-(2 * physExcitationEnergy S hβ E i)) * sliceMulWeights S hβ f hf j i := by
  unfold twoSliceMarkWeights markedStepNormPhysOp sliceMulWeights
  rw [markedStepPhysOp_leftSlice S β f hf B hB0 hB]
  have hspec := physTransferOpL2_spectral S hβ
  have heig : physTransferOpL2 S β (physEigenvec S hβ i.1) =
      physEigenval S hβ i.1 • physEigenvec S hβ i.1 := hspec.2.2.2.1 i.1
  have h1 : ((E.r0⁻¹ • (sliceMulPhysOp S f hf ∘L physTransferOpL2 S β)) (physEigenvec S hβ i.1)) =
      (physEigenval S hβ i.1 / E.r0) • (sliceMulPhysOp S f hf (physEigenvec S hβ i.1)) := by
    change E.r0⁻¹ • sliceMulPhysOp S f hf (physTransferOpL2 S β (physEigenvec S hβ i.1)) = _
    rw [heig, map_smul, smul_smul, div_eq_inv_mul]
  rw [h1]
  have h2 : ⟪physEigenvec S hβ j.1,
      (physEigenval S hβ i.1 / E.r0) • sliceMulPhysOp S f hf (physEigenvec S hβ i.1)⟫ =
      (physEigenval S hβ i.1 / E.r0) *
        ⟪physEigenvec S hβ j.1, sliceMulPhysOp S f hf (physEigenvec S hβ i.1)⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  rw [h2, mul_pow, physEigenval_div_r0_pow_eq_exp_neg_energy S hβ E i 2]
  norm_num

/-- **Exact `perNum` Degeneration (`R = Θ - 2` absorbs `2d = 2` back into `Θ`):**
`perNum E w_{leftSlice} (Θ - 2) t = perNum E (sliceMulWeights ...) Θ t`. -/
theorem perNum_leftSlice_eq_singleSlice {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) {Θ : ℕ} (hΘ : 2 ≤ Θ) (t : ℝ) :
    BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
        (twoSliceMarkWeights S hβ E (leftSliceTwoSliceMark S f B hB0 hB)
          (leftSliceTwoSliceMark_gaugeInvariant S f hf B hB0 hB))
        ((Θ - 2 : ℕ) : ℝ) t =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
        (sliceMulWeights S hβ f hf) (Θ : ℝ) t := by
  unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
  refine tsum_congr fun i => ?_
  simp_rw [twoSliceMarkWeights_leftSlice S hβ E f hf B hB0 hB _ i,
    mul_left_comm (Real.exp (-(t * _))), tsum_mul_left, ← mul_assoc, ← Real.exp_add]
  congr 2
  have hcast : ((Θ - 2 : ℕ) : ℝ) = (Θ : ℝ) - 2 := by rw [Nat.cast_sub hΘ]; norm_num
  rw [hcast]; ring

/-- **Exact All-Links Integral Degeneration (`d = 1 → d = 0`):**
When `F(x, v, y) = f(x)` depends only on the left spatial slice, the two-slice all-links marked
integral `full4DTwoSliceMarkedIntegral S β (leftSliceTwoSliceMark ...) Θ t ht` recovers the exact
single-slice all-links integral `full4DMarkedPeriodicWilsonIntegral S β f Θ ⟨t, _⟩` by cyclic
time translation `k ↦ k + 1` on `Fin Θ`. -/
theorem full4DTwoSliceMarkedIntegral_leftSlice_eq_singleSlice (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B)
    (Θ : ℕ) [NeZero Θ] (t : ℕ) (ht : t + 2 < Θ) :
    full4DTwoSliceMarkedIntegral S β (leftSliceTwoSliceMark S f B hB0 hB) Θ t ht =
      full4DMarkedPeriodicWilsonIntegral S β f Θ ⟨t, by omega⟩ := by
  unfold full4DTwoSliceMarkedIntegral full4DMarkedPeriodicWilsonIntegral
  let shift : Fin Θ ≃ Fin Θ := Equiv.addRight (1 : Fin Θ)
  let shiftCfg : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ ≃ᵐ
      (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin Θ => SpatialConfig S) shift.symm).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin Θ => GaugeGroup S) shift.symm)
  have hmp : MeasurePreserving shiftCfg (full4DPeriodicHaar S Θ) (full4DPeriodicHaar S Θ) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin Θ => sliceHaar S) shift.symm).prod
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin Θ => seamGaugeHaar S) shift.symm)
  have hshift_apply : ∀ p (k : Fin Θ), (shiftCfg p).1 k = p.1 (k + 1) ∧ (shiftCfg p).2 k = p.2 (k + 1) := by
    intro p k
    have hk : k = shift.symm (k + 1) := (shift.symm_apply_apply k).symm
    constructor
    · conv_lhs => rw [hk]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin Θ => SpatialConfig S) shift.symm p.1 (k + 1)
    · conv_lhs => rw [hk]
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin Θ => GaugeGroup S) shift.symm p.2 (k + 1)
  have hact_shift : ∀ p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ,
      full4DPeriodicWilsonAction S Θ (shiftCfg p).1 (shiftCfg p).2 =
        full4DPeriodicWilsonAction S Θ p.1 p.2 := by
    intro p
    unfold full4DPeriodicWilsonAction
    exact Fintype.sum_equiv shift _ _ fun k => by
      change spatialWilsonAction S ((shiftCfg p).1 k) + _ = spatialWilsonAction S (p.1 (k + 1)) + _
      refine congrArg₂ (· + ·) (by rw [(hshift_apply p k).1]) ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold temporalPlaqHolonomy
      rw [(hshift_apply p k).1, (hshift_apply p k).2, (hshift_apply p (k + 1)).1]
      rfl
  have h1val : (1 : Fin Θ).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h0_add : ((0 : Fin Θ) + 1) = ⟨1, by omega⟩ := by
    ext; rw [Fin.val_add, Fin.val_zero, h1val, zero_add, Nat.mod_eq_of_lt (by omega)]
  have ht_add : ((⟨t, by omega⟩ : Fin Θ) + 1) = ⟨t + 1, by omega⟩ := by
    ext; rw [Fin.val_add, h1val]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
  have hm_rhs : Measurable (fun p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ =>
      f (p.1 0) * f (p.1 ⟨t, by omega⟩) * Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2)) := by
    have hm_act : Measurable (fun p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ =>
        Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2)) := by
      have heq : (fun p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ =>
          Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2)) =
          (fun q => Real.exp (β * seamGaugePeriodicAction S Θ q.2 q.1)) ∘ temporalGaugeMap S Θ := by
        funext ⟨U, V⟩
        simp only [Function.comp_apply, temporalGaugeMap, full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
      rw [heq]
      exact (measurable_exp_seamGaugePeriodicAction_pair S β Θ).comp
        (continuous_temporalGaugeMap S Θ).measurable
    exact ((f.measurable'.comp ((measurable_pi_apply (0 : Fin Θ)).comp measurable_fst)).mul
      (f.measurable'.comp ((measurable_pi_apply (⟨t, by omega⟩ : Fin Θ)).comp measurable_fst))).mul hm_act
  have hmap := integral_map (μ := full4DPeriodicHaar S Θ)
    (f := fun p : (Fin Θ → SpatialConfig S) × PeriodicTemporalConfig S Θ =>
      f (p.1 0) * f (p.1 ⟨t, by omega⟩) * Real.exp (β * full4DPeriodicWilsonAction S Θ p.1 p.2))
    (φ := shiftCfg) hmp.measurable.aemeasurable hm_rhs.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only [reflectTwoSliceMark, leftSliceTwoSliceMark]
  rw [(hshift_apply p 0).1, (hshift_apply p ⟨t, by omega⟩).1, h0_add, ht_add, hact_shift p]

end DegenerationToSingleSlice

-- ============================================================================
-- Section 6: Concrete Bare Temporal Plaquette Instantiation (`B = 1`, `K = 1`)
-- ============================================================================

section BareTemporalPlaquette

variable (S : SpatialSlice)

/-- **Bare Temporal Plaquette Two-Slice (`d = 1`) Mark:**
`bareTemporalPlaquetteMark S e (x, v, y) = halfReTr (x e * v (S.dst e) * (y e)⁻¹ * (v (S.src e))⁻¹)`,
with uniform mesh-independent bound `bound = 1` (`K = 1` independent of `a, S, Θ, t`).
(Renormalized October source words carry mesh-dependent prefactors `a_N^{-k}` and are distinct.) -/
def bareTemporalPlaquetteMark (e : S.Edge) : BoundedTwoSliceMark S where
  toFun x v y := halfReTr (x e * v (S.dst e) * (y e)⁻¹ * (v (S.src e))⁻¹)
  measurable' := by
    have h1 : Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S => p.1.1 e) :=
      (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S => p.1.2 (S.dst e)) :=
      (measurable_pi_apply (S.dst e)).comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S => (p.2 e)⁻¹) :=
      ((measurable_pi_apply e).comp measurable_snd).inv
    have h4 : Measurable (fun p : (SpatialConfig S × GaugeGroup S) × SpatialConfig S => (p.1.2 (S.src e))⁻¹) :=
      ((measurable_pi_apply (S.src e)).comp (measurable_snd.comp measurable_fst)).inv
    exact continuous_halfReTr.measurable.comp (((h1.mul h2).mul h3).mul h4)
  bound := 1
  bound_nonneg := zero_le_one
  abs_le x v y := abs_le.mpr (halfReTr_mem_Icc _)

/-- `bareTemporalPlaquetteMark S e` is strictly two-slice gauge-invariant. -/
theorem bareTemporalPlaquetteMark_gaugeInvariant (e : S.Edge) :
    IsTwoSliceGaugeInvariant S (bareTemporalPlaquetteMark S e) := by
  intro g₀ g₁ x v y
  change halfReTr (gaugeAct S g₀ x e * (g₀ (S.dst e) * v (S.dst e) * (g₁ (S.dst e))⁻¹) *
      (gaugeAct S g₁ y e)⁻¹ * (g₀ (S.src e) * v (S.src e) * (g₁ (S.src e))⁻¹)⁻¹) =
    halfReTr (x e * v (S.dst e) * (y e)⁻¹ * (v (S.src e))⁻¹)
  have hprod : gaugeAct S g₀ x e * (g₀ (S.dst e) * v (S.dst e) * (g₁ (S.dst e))⁻¹) *
        (gaugeAct S g₁ y e)⁻¹ * (g₀ (S.src e) * v (S.src e) * (g₁ (S.src e))⁻¹)⁻¹ =
      g₀ (S.src e) * (x e * v (S.dst e) * (y e)⁻¹ * (v (S.src e))⁻¹) * (g₀ (S.src e))⁻¹ := by
    simp [gaugeAct, mul_assoc]
  rw [hprod, halfReTr_conj]

/-- **Concrete Bare Temporal Plaquette H0 Identity & `t ≥ 1` DF First-Difference Bound (`K = 1`):**
Instantiates both the actual all-links two-slice marked H0 identity (`R = Θ - 2`) and the
unconditional `t ≥ 1` DF first-difference bound on `bareTemporalPlaquetteMark S e` (`B = 1`, `K = 1`
independent of `a, S, Θ, t`). -/
theorem bareTemporalPlaquette_marked_H0_and_firstDiff {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (e : S.Edge) {Θ t s : ℕ} [NeZero Θ]
    (ht : 1 ≤ t) (hts : t + s + 2 < Θ) :
    full4DTwoSliceMarkedIntegral S β (bareTemporalPlaquetteMark S e) Θ t (by omega) / E.r0 ^ Θ =
        BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E)
          (twoSliceMarkWeights S hβ E (bareTemporalPlaquetteMark S e)
            (bareTemporalPlaquetteMark_gaugeInvariant S e))
          ((Θ - 2 : ℕ) : ℝ) (t : ℝ) ∧
      full4DTwoSliceMarkedIntegral S β (bareTemporalPlaquetteMark S e) Θ t (by omega) /
          full4DPeriodicWilsonPartition S β Θ -
        full4DTwoSliceMarkedIntegral S β (bareTemporalPlaquetteMark S e) Θ (t + s) hts /
          full4DPeriodicWilsonPartition S β Θ ≤
        (Real.exp (-((t : ℝ) * physExcitationGap S β)) *
            BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) ((Θ - 2 : ℕ) : ℝ) +
          (1 - Real.exp (-((s : ℝ) * physExcitationGap S β))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ E)
              ((Θ - 2 : ℕ) : ℝ) (physZeroIdx S hβ E)) /
          BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ E) (Θ : ℝ) := by
  refine ⟨full4DTwoSliceMarkedIntegral_div_r0_eq_perNum S hβ E
      (bareTemporalPlaquetteMark S e) (bareTemporalPlaquetteMark_gaugeInvariant S e) ht (by omega), ?_⟩
  have h := full4DTwoSliceMarked_firstDiff_le_bounded S hβ E
    (bareTemporalPlaquetteMark S e) (bareTemporalPlaquetteMark_gaugeInvariant S e) ht hts
  simpa [bareTemporalPlaquetteMark] using h

end BareTemporalPlaquette

end
end MathIR.YM.SU2TwoSliceMarkedPeriodicTrace

#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.markedStepKernel_reflect
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.markedStepKernel_gauge_invariant
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.markedStepOpL2_adjoint
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.markedStepNormPhysOp_norm_le
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMarkWeights_reflect
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMarkWeights_col_le
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMarkWeights_row_le
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarkedIntegral_eq_seamRSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceSeamRSlice_eq_fourSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceFourSlice_eq_physTrace
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarkedIntegral_div_r0_eq_perNum
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarkedIntegralReversed_div_r0_eq_perNum_adjW
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMark_df_summable_h0
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMark_df_summable_interior
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarked_firstDiff_le_bounded
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarked_strongCoupling_firstDiff_le_bounded
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.markedStepPhysOp_leftSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.twoSliceMarkWeights_leftSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.perNum_leftSlice_eq_singleSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.full4DTwoSliceMarkedIntegral_leftSlice_eq_singleSlice
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.bareTemporalPlaquetteMark_gaugeInvariant
#print axioms MathIR.YM.SU2TwoSliceMarkedPeriodicTrace.bareTemporalPlaquette_marked_H0_and_firstDiff
