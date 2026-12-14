import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NovemberBridge.WilsonTimeAxisReconciliation

/-!
# Multi-Slice Cyclic Wilson Trace Composition with Integrated Polyakov Seam (`P_phys`)

This module proves exact finite-volume (`L ≥ 3`, all `β : ℝ`) cyclic composition of arbitrary
ordered, disjoint, seam-avoiding multi-slice marked-slab operators with the periodic 4D `SU(2)`
Wilson trace on November's `YM.Wilson.law NovSUtwo l β` and `YangMills.wilsonLaw`, retaining the
integrated Polyakov seam (`gaugeProjL2 S`, `P_phys`) explicitly throughout, with **zero phase,
spectral-gap, simplicity, or seam-free premises**.

Engineering field grade `d` (in November's `Family.O`) is kept strictly separate from temporal
slab width `w` (the number of temporal steps spanned by a slab `[a, a + w]`).

## Structure

1. **Section 1 — Shared Multi-Slice Marked-Slab Interface (`BoundedSlabMark`, `MarkedSlabData`,
   `ComplexSlabData`) & Width / Insertion-Order Arithmetic:**
   - Defines `BoundedSlabMark S w` (arbitrary temporal width `w : ℕ`), `IsSlabGaugeInvariant S w M`,
     and exact time reflection `reflectSlabMark S w M`.
   - Defines the interior-integrated temporal-gauge slab kernel `slabMarkKernelTF S β w M` and
     gauge-averaged physical slab kernel `slabMarkKernel S β w M` (`w ≥ 1`), proving pointwise
     domination by `M.bound * iterKernel` / `M.bound * physIterKernel`, joint/separate gauge
     invariance, and exact OS-adjoint reflection `K[M^θ](x, y) = K[M](y, x)`.
   - Defines the `L²(sliceHaar S)` operators `slabMarkOpTF` and `slabMarkOpL2` for all `w : ℕ`
     (multiplication by `M` at `w = 0`; Hilbert–Schmidt `kernelOp` at `w ≥ 1`), proving exact
     `P_phys` commutation, exact Hilbert-space adjointness, and explicit operator-norm bounds
     (both `M.bound * (kernelCMax S |β|)^w` for all `β` and `M.bound * E.r0^w` for `0 ≤ β`).
   - Packages the shared `MarkedSlabData l β` and `ComplexSlabData l β` (`ℂ`-valued) interfaces
     so downstream one-slab `Family.O` constructions plug directly into the cyclic trace theorems.

2. **Section 2 — General `k`-Slab & Two-Slab Cyclic Wilson Trace Composition (`L ≥ 3`):**
   - Defines the inductive ordered slab chain `SlabChain S` with exact width/gap/wrap-around
     cycle-length arithmetic (`chainSpan C + R_wrap = L`, `∑ w_i + ∑ Δ_i + R_wrap = L`).
   - Proves exact open-chain Fubini kernel collapse (`SlabChain.opTF_eq_kernelOp`) and exact periodic
     closing with the integrated Polyakov seam (`novWilsonLaw_multiSlab_eq_physTrace_ratio`,
     `novWilsonLaw_time3_multiSlab_eq_physTrace_ratio`, and `YangMills.wilsonLaw` counterparts)
     for ANY finite number `k ≥ 1` of disjoint seam-avoiding slabs on `[a₁, b₁], ..., [a_k, b_k]`
     (`0 ≤ a₁ ≤ b₁ ≤ ... ≤ b_k < L`, `L ≥ 3`, all `β : ℝ`).
   - Specializes to two-slab composition (`novWilsonLaw_time3_twoSlab_eq_physTrace_ratio`,
     `novWilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio`, and `YangMills.wilsonLaw` versions),
     plus the reflected-adjoint (`M^θ, M`) spectral expansion (`0 ≤ β`) with nonnegative weights
     and explicit nonnegative `ker(T)` Parseval remainder at zero separation `Δt = 0`.

3. **Section 3 — Concrete 3-Ordered Single-Slice Spectator Cyclic Trace (`0 ≤ t₁ < t₂ < t₃ < L`)
   & Concrete `d_slab = 0` / `d_slab = 1` Instantiations:**
   - Proves the exact 3-ordered single-slice-mark cyclic trace identity on native `YM.timeAxis = 3`
     for `F₁` at `t₁`, `F₂` at `t₂`, and an explicit phase spectator mark `S_spec` at `t₃`
     (`novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio`,
     `yangMills_wilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio`), together with its
     exact physical-eigenbasis expansion (`0 ≤ β`) and constant-spectator reduction, explicitly
     distinguishing the periodic seam trace ratio from a positive selected-vacuum diagonal.
   - Embeds verified `d_slab = 0` (`spatialPlaqMark`) and `d_slab = 1` (`bareTemporalPlaquetteMark`)
     marks into `BoundedSlabMark`, proving concrete 3-slice and mixed `(d_slab = 0, d_slab = 1)`
     cyclic trace identities.

4. **Section 4 — Honest Scope & Remaining Work:**
   - Summarizes exact finite-volume coverage and explicitly lists remaining open problems.

`what_it_does_not_establish`:
  - Does NOT duplicate one-slab `Family.O` operator construction or `a_N^{-d}` normalization
    (provided by the shared `MarkedSlabData` / `ComplexSlabData` interface).
  - Does NOT establish cutoff-uniform (`a → 0`) mark-norm bounds, volume-uniform spectral gap,
    infinite-volume (`L → ∞`) limits, or seam-crossing (`b_k ≥ L`) insertions.
  - Does NOT identify the 3-ordered periodic spectator trace ratio with a positive selected-vacuum
    diagonal without additional phase-selection / large-`L` input (`scope: "exploratory_research"`).
-/

set_option maxHeartbeats 800000
set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint
open MathIR.YM

private abbrev L2Slice (S : SpatialSlice) := Lp ℝ 2 (sliceHaar S)

-- ============================================================================
-- Section 1: Shared Multi-Slice Marked-Slab Interface (`BoundedSlabMark`,
--            `MarkedSlabData`, `ComplexSlabData`) & Width Arithmetic
-- ============================================================================

section MultiSliceSlabInterface

variable (S : SpatialSlice)

/-- A bounded measurable `w`-step multi-slice observable `M(U, V)` depending on `w + 1`
consecutive spatial slices `U : Fin (w + 1) → SpatialConfig S` and the `w` intervening temporal
link slices `V : Fin w → GaugeGroup S`. The temporal slab width `w` is strictly separate from any
engineering field grade `d`. -/
structure BoundedSlabMark (w : ℕ) where
  toFun : (Fin (w + 1) → SpatialConfig S) → (Fin w → GaugeGroup S) → ℝ
  measurable' :
    Measurable (fun p : (Fin (w + 1) → SpatialConfig S) × (Fin w → GaugeGroup S) =>
      toFun p.1 p.2)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le : ∀ U V, |toFun U V| ≤ bound

/-- 4D slab gauge invariance for a `w`-step multi-slice mark: under arbitrary independent spatial
gauge transformations `g : Fin (w + 1) → GaugeGroup S` on the `w + 1` slices, each temporal link
slice transforms by `V j s ↦ g j.castSucc s * V j s * (g j.succ s)⁻¹`. -/
def IsSlabGaugeInvariant {w : ℕ} (M : BoundedSlabMark S w) : Prop :=
  ∀ (g : Fin (w + 1) → GaugeGroup S)
    (U : Fin (w + 1) → SpatialConfig S) (V : Fin w → GaugeGroup S),
    M.toFun
      (fun k => gaugeAct S (g k) (U k))
      (fun j s => g j.castSucc s * V j s * (g j.succ s)⁻¹) =
    M.toFun U V

/-- Time-reflection of a `w`-step multi-slice mark: reverses the `w + 1` spatial slices
(`k ↦ Fin.rev k`) and reverses and inverts the `w` temporal link slices
(`j ↦ (V (Fin.rev j))⁻¹`). -/
def reflectSlabMark {w : ℕ} (M : BoundedSlabMark S w) : BoundedSlabMark S w where
  toFun U V := M.toFun (fun k => U k.rev) (fun j s => (V j.rev s)⁻¹)
  measurable' := by
    have hU : Measurable (fun p : (Fin (w + 1) → SpatialConfig S) × (Fin w → GaugeGroup S) =>
        fun k : Fin (w + 1) => p.1 k.rev) :=
      measurable_pi_lambda _ fun k => (measurable_pi_apply k.rev).comp measurable_fst
    have hV : Measurable (fun p : (Fin (w + 1) → SpatialConfig S) × (Fin w → GaugeGroup S) =>
        fun j : Fin w => fun s : S.Site => (p.2 j.rev s)⁻¹) :=
      measurable_pi_lambda _ fun j =>
        measurable_pi_lambda _ fun s =>
          continuous_inv.measurable.comp
            ((measurable_pi_apply s).comp ((measurable_pi_apply j.rev).comp measurable_snd))
    exact M.measurable'.comp (hU.prodMk hV)
  bound := M.bound
  bound_nonneg := M.bound_nonneg
  abs_le U V := M.abs_le _ _

theorem reflectSlabMark_involutive {w : ℕ} (M : BoundedSlabMark S w) :
    reflectSlabMark S (reflectSlabMark S M) = M := by
  cases M
  simp only [reflectSlabMark, Fin.rev_rev, inv_inv]

theorem IsSlabGaugeInvariant.reflect {w : ℕ} {M : BoundedSlabMark S w}
    (hM : IsSlabGaugeInvariant S M) :
    IsSlabGaugeInvariant S (reflectSlabMark S M) := by
  intro g U V
  change M.toFun
      (fun k => gaugeAct S (g k.rev) (U k.rev))
      (fun j s => (g j.rev.castSucc s * V j.rev s * (g j.rev.succ s)⁻¹)⁻¹) =
    M.toFun (fun k => U k.rev) (fun j s => (V j.rev s)⁻¹)
  have hrev_cast : ∀ j : Fin w, j.rev.castSucc = j.succ.rev := fun j => by
    ext; simp [Fin.val_rev]
  have hrev_succ : ∀ j : Fin w, j.rev.succ = j.castSucc.rev := fun j => by
    ext; simp [Fin.val_rev]; omega
  have hV :
      (fun (j : Fin w) (s : S.Site) =>
        (g j.rev.castSucc s * V j.rev s * (g j.rev.succ s)⁻¹)⁻¹) =
      fun j s => g j.castSucc.rev s * (V j.rev s)⁻¹ * (g j.succ.rev s)⁻¹ := by
    funext j s
    rw [hrev_cast j, hrev_succ j]
    simp [mul_assoc]
  rw [hV]
  exact hM (fun k => g k.rev) (fun k => U k.rev) (fun j s => (V j.rev s)⁻¹)

/-- Negation of a bounded slab mark (used for imaginary-part OS conjugation `star`). -/
def negSlabMark {w : ℕ} (M : BoundedSlabMark S w) : BoundedSlabMark S w where
  toFun U V := -(M.toFun U V)
  measurable' := M.measurable'.neg
  bound := M.bound
  bound_nonneg := M.bound_nonneg
  abs_le U V := by rw [abs_neg]; exact M.abs_le U V

theorem IsSlabGaugeInvariant.neg {w : ℕ} {M : BoundedSlabMark S w}
    (hM : IsSlabGaugeInvariant S M) :
    IsSlabGaugeInvariant S (negSlabMark S M) := by
  intro g U V
  change -(M.toFun _ _) = -(M.toFun U V)
  rw [hM g U V]

/-- Assemble `m + 2` spatial slices `(x, U_int 0, ..., U_int (m - 1), y)` from boundary slices
`x, y` and `m` interior slices `U_int : Fin m → SpatialConfig S`. -/
def slabSlices {m : ℕ} (x : SpatialConfig S) (U_int : Fin m → SpatialConfig S)
    (y : SpatialConfig S) : Fin (m + 2) → SpatialConfig S :=
  Fin.snoc (α := fun _ => SpatialConfig S) (Fin.cons (α := fun _ => SpatialConfig S) x U_int) y

lemma slabSlices_zero {m : ℕ} (x : SpatialConfig S) (U_int : Fin m → SpatialConfig S)
    (y : SpatialConfig S) :
    slabSlices S x U_int y 0 = x := by
  unfold slabSlices
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  rw [h0, Fin.snoc_castSucc, Fin.cons_zero]

lemma slabSlices_last {m : ℕ} (x : SpatialConfig S) (U_int : Fin m → SpatialConfig S)
    (y : SpatialConfig S) :
    slabSlices S x U_int y (Fin.last (m + 1)) = y := by
  unfold slabSlices
  exact Fin.snoc_last _ _

lemma slabSlices_interior {m : ℕ} (x : SpatialConfig S) (U_int : Fin m → SpatialConfig S)
    (y : SpatialConfig S) (j : Fin m) :
    slabSlices S x U_int y j.succ.castSucc = U_int j := by
  unfold slabSlices
  rw [Fin.snoc_castSucc, Fin.cons_succ]

lemma measurable_slabSlices (m : ℕ) :
    Measurable (fun q : (SpatialConfig S × SpatialConfig S) × (Fin m → SpatialConfig S) =>
      slabSlices S q.1.1 q.2 q.1.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · simp_rw [slabSlices_last]
    exact measurable_snd.comp measurable_fst
  · refine Fin.cases ?_ (fun j => ?_) k'
    · have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
      simp_rw [h0, slabSlices_zero]
      exact measurable_fst.comp measurable_fst
    · simp_rw [slabSlices_interior]
      exact (measurable_pi_apply j).comp measurable_snd

/-- Unmarked `(m + 1)`-step Wilson transfer weight connecting boundary `x`, interior slices
`U_int : Fin m → SpatialConfig S`, and boundary `y` in temporal gauge `V ≡ 1`. -/
def slabPathWeight (β : ℝ) (m : ℕ) (x : SpatialConfig S)
    (U_int : Fin m → SpatialConfig S) (y : SpatialConfig S) : ℝ :=
  openPathWeight S β m (Fin.cons (α := fun _ => SpatialConfig S) x U_int) *
    wilsonTransferKernel S β
      (Fin.cons (α := fun _ => SpatialConfig S) x U_int (Fin.last m)) y

lemma slabPathWeight_eq_prod (β : ℝ) (m : ℕ) (x : SpatialConfig S)
    (U_int : Fin m → SpatialConfig S) (y : SpatialConfig S) :
    slabPathWeight S β m x U_int y =
      ∏ j : Fin (m + 1),
        wilsonTransferKernel S β
          (slabSlices S x U_int y j.castSucc) (slabSlices S x U_int y j.succ) := by
  unfold slabPathWeight openPathWeight slabSlices
  rw [Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : j.castSucc.castSucc = (j.castSucc : Fin (m + 1)).castSucc := rfl
    have h2 : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
    rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [Fin.snoc_castSucc, h1, Fin.snoc_last]

lemma slabPathWeight_pos (β : ℝ) (m : ℕ) (x : SpatialConfig S)
    (U_int : Fin m → SpatialConfig S) (y : SpatialConfig S) :
    0 < slabPathWeight S β m x U_int y := by
  rw [slabPathWeight_eq_prod]
  exact Finset.prod_pos fun j _ => wilsonTransferKernel_pos S β _ _

lemma slabPathWeight_le (β : ℝ) (m : ℕ) (x : SpatialConfig S)
    (U_int : Fin m → SpatialConfig S) (y : SpatialConfig S) :
    slabPathWeight S β m x U_int y ≤ (kernelCMax S |β|) ^ (m + 1) := by
  rw [slabPathWeight_eq_prod]
  calc ∏ j : Fin (m + 1),
          wilsonTransferKernel S β
            (slabSlices S x U_int y j.castSucc) (slabSlices S x U_int y j.succ)
      ≤ ∏ _j : Fin (m + 1), kernelCMax S |β| :=
        Finset.prod_le_prod
          (fun j _ => (wilsonTransferKernel_pos S β _ _).le)
          (fun j _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
    _ = (kernelCMax S |β|) ^ (m + 1) := by simp

lemma measurable_slabPathWeight (β : ℝ) (m : ℕ) :
    Measurable (fun q : (SpatialConfig S × SpatialConfig S) × (Fin m → SpatialConfig S) =>
      slabPathWeight S β m q.1.1 q.2 q.1.2) := by
  have heq :
      (fun q : (SpatialConfig S × SpatialConfig S) × (Fin m → SpatialConfig S) =>
        slabPathWeight S β m q.1.1 q.2 q.1.2) =
      fun q => ∏ j : Fin (m + 1),
        wilsonTransferKernel S β
          (slabSlices S q.1.1 q.2 q.1.2 j.castSucc)
          (slabSlices S q.1.1 q.2 q.1.2 j.succ) :=
    funext fun q => slabPathWeight_eq_prod S β m q.1.1 q.2 q.1.2
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_wilsonTransferKernel_comp S β
    ((measurable_pi_apply j.castSucc).comp (measurable_slabSlices S m))
    ((measurable_pi_apply j.succ).comp (measurable_slabSlices S m))

lemma measurable_slabSlices_int {m : ℕ} (x y : SpatialConfig S) :
    Measurable (fun U_int : Fin m → SpatialConfig S => slabSlices S x U_int y) := by
  refine measurable_pi_lambda _ fun k => ?_
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · simp_rw [slabSlices_last]; exact measurable_const
  · refine Fin.cases ?_ (fun j => ?_) k'
    · have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
      simp_rw [h0, slabSlices_zero]; exact measurable_const
    · simp_rw [slabSlices_interior]; exact measurable_pi_apply j

lemma measurable_slabPathWeight_int (β : ℝ) {m : ℕ} (x y : SpatialConfig S) :
    Measurable (fun U_int : Fin m → SpatialConfig S => slabPathWeight S β m x U_int y) := by
  have heq : (fun U_int : Fin m → SpatialConfig S => slabPathWeight S β m x U_int y) =
      fun U_int => ∏ j : Fin (m + 1),
        wilsonTransferKernel S β
          (slabSlices S x U_int y j.castSucc) (slabSlices S x U_int y j.succ) :=
    funext fun U_int => slabPathWeight_eq_prod S β m x U_int y
  rw [heq]
  refine Finset.measurable_prod Finset.univ fun j _ => ?_
  exact measurable_wilsonTransferKernel_comp S β
    ((measurable_pi_apply j.castSucc).comp (measurable_slabSlices_int S x y))
    ((measurable_pi_apply j.succ).comp (measurable_slabSlices_int S x y))

/-- Integrating `slabPathWeight` over the `m` interior slices yields `iterKernel S β (m + 1)`. -/
lemma integral_slabPathWeight_eq_iterKernel (β : ℝ) (m : ℕ) (x y : SpatialConfig S) :
    ∫ U_int : Fin m → SpatialConfig S, slabPathWeight S β m x U_int y ∂(pathHaar S m) =
      iterKernel S β (m + 1) x y :=
  pathIntegral_chain_eq_iterKernel S β m x y

/-- Temporal-gauge-fixed `(m + 1)`-step marked-slab integral kernel: integrates the mark `M`
(evaluated at temporal links `V ≡ 1`) against `slabPathWeight` over the `m` interior spatial
slices between `x = U_in` and `y = U_out`. -/
def slabMarkKernelTF (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ U_int : Fin m → SpatialConfig S,
    M.toFun (slabSlices S p.1 U_int p.2) (fun _ => 1) * slabPathWeight S β m p.1 U_int p.2
    ∂(pathHaar S m)

/-- Gauge-averaged physical `(m + 1)`-step marked-slab integral kernel:
`slabMarkKernel S β M (x, y) = ∫ v, slabMarkKernelTF S β M (x, v · y) ∂(gaugeHaar S)`. -/
def slabMarkKernel (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ v : GaugeGroup S, slabMarkKernelTF S β M (p.1, gaugeAct S v p.2) ∂(gaugeHaar S)

lemma measurable_slabMarkKernelTF (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1)) :
    Measurable (slabMarkKernelTF S β M) := by
  unfold slabMarkKernelTF
  have hm : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × (Fin m → SpatialConfig S) =>
      M.toFun (slabSlices S q.1.1 q.2 q.1.2) (fun _ => 1) * slabPathWeight S β m q.1.1 q.2 q.1.2) :=
    (M.measurable'.comp ((measurable_slabSlices S m).prodMk measurable_const)).mul
      (measurable_slabPathWeight S β m)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_slabMarkKernelTF_comp (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    {α : Type*} [MeasurableSpace α] {f g : α → SpatialConfig S}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => slabMarkKernelTF S β M (f a, g a)) :=
  (measurable_slabMarkKernelTF S β M).comp (hf.prodMk hg)

lemma measurable_slabMarkKernel (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1)) :
    Measurable (slabMarkKernel S β M) := by
  unfold slabMarkKernel
  have hm1 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
      gaugeAct S q.2 q.1.2) := by
    refine measurable_pi_lambda _ fun e => ?_
    have h1 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S => q.2 (S.src e)) :=
      (measurable_pi_apply (S.src e)).comp measurable_snd
    have h2 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S => q.1.2 e) :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S => (q.2 (S.dst e))⁻¹) :=
      continuous_inv.measurable.comp ((measurable_pi_apply (S.dst e)).comp measurable_snd)
    exact (h1.mul h2).mul h3
  have hm : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × GaugeGroup S =>
      slabMarkKernelTF S β M (q.1.1, gaugeAct S q.2 q.1.2)) :=
    measurable_slabMarkKernelTF_comp S β M (measurable_fst.comp measurable_fst) hm1
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- **Pointwise kernel domination (temporal-gauge slab kernel):**
`|slabMarkKernelTF S β M (x, y)| ≤ M.bound * iterKernel S β (m + 1) x y`. -/
theorem slabMarkKernelTF_abs_le_iterKernel (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    |slabMarkKernelTF S β M (x, y)| ≤ M.bound * iterKernel S β (m + 1) x y := by
  rw [← integral_slabPathWeight_eq_iterKernel S β m x y]
  unfold slabMarkKernelTF
  have hmW : Measurable (fun U_int : Fin m → SpatialConfig S => slabPathWeight S β m x U_int y) :=
    measurable_slabPathWeight_int S β x y
  have hmM : Measurable (fun U_int : Fin m → SpatialConfig S =>
      M.toFun (slabSlices S x U_int y) (fun _ => 1)) :=
    M.measurable'.comp ((measurable_slabSlices_int S x y).prodMk measurable_const)
  have hint_lhs : Integrable (fun U_int : Fin m → SpatialConfig S =>
      |M.toFun (slabSlices S x U_int y) (fun _ => 1) * slabPathWeight S β m x U_int y|)
      (pathHaar S m) := by
    refine Integrable.of_bound (hmM.mul hmW).abs.aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1)) (Eventually.of_forall fun U_int => ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (slabPathWeight_pos S β m x U_int y)]
    exact mul_le_mul (M.abs_le _ _) (slabPathWeight_le S β m x U_int y)
      (slabPathWeight_pos S β m x U_int y).le M.bound_nonneg
  have hint_rhs : Integrable (fun U_int : Fin m → SpatialConfig S =>
      M.bound * slabPathWeight S β m x U_int y) (pathHaar S m) := by
    refine Integrable.of_bound (measurable_const.mul hmW).aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1)) (Eventually.of_forall fun U_int => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg M.bound_nonneg,
      abs_of_pos (slabPathWeight_pos S β m x U_int y)]
    exact mul_le_mul_of_nonneg_left (slabPathWeight_le S β m x U_int y) M.bound_nonneg
  calc |∫ U_int, M.toFun (slabSlices S x U_int y) (fun _ => 1) *
          slabPathWeight S β m x U_int y ∂(pathHaar S m)|
      ≤ ∫ U_int, |M.toFun (slabSlices S x U_int y) (fun _ => 1) *
          slabPathWeight S β m x U_int y| ∂(pathHaar S m) := abs_integral_le_integral_abs
    _ ≤ ∫ U_int, M.bound * slabPathWeight S β m x U_int y ∂(pathHaar S m) := by
        refine integral_mono hint_lhs hint_rhs fun U_int => ?_
        rw [abs_mul, abs_of_pos (slabPathWeight_pos S β m x U_int y)]
        exact mul_le_mul_of_nonneg_right (M.abs_le _ _) (slabPathWeight_pos S β m x U_int y).le
    _ = M.bound * ∫ U_int, slabPathWeight S β m x U_int y ∂(pathHaar S m) :=
        integral_const_mul _ _

lemma slabMarkKernelTF_abs_le_const (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    |slabMarkKernelTF S β M (x, y)| ≤ M.bound * (kernelCMax S |β|) ^ (m + 1) := by
  calc |slabMarkKernelTF S β M (x, y)|
      ≤ M.bound * iterKernel S β (m + 1) x y := slabMarkKernelTF_abs_le_iterKernel S β M x y
    _ ≤ M.bound * (kernelCMax S |β|) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left
          ((iterKernel_bounds_and_meas S β (m + 1) (Nat.succ_pos m)).2 x y).2 M.bound_nonneg

/-- **Pointwise kernel domination (gauge-averaged physical slab kernel):**
`|slabMarkKernel S β M (x, y)| ≤ M.bound * physIterKernel S β (m + 1) (x, y)`. -/
theorem slabMarkKernel_abs_le_physIterKernel (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    |slabMarkKernel S β M (x, y)| ≤ M.bound * physIterKernel S β (m + 1) (x, y) := by
  unfold slabMarkKernel physIterKernel
  have hmL : Measurable (fun v : GaugeGroup S =>
      |slabMarkKernelTF S β M (x, gaugeAct S v y)|) :=
    ((measurable_slabMarkKernelTF S β M).comp
      (measurable_const.prodMk (measurable_gaugeAct_of_right S y))).abs
  have hmR : Measurable (fun v : GaugeGroup S =>
      M.bound * iterKernel S β (m + 1) x (gaugeAct S v y)) :=
    measurable_const.mul
      ((iterKernel_bounds_and_meas S β (m + 1) (Nat.succ_pos m)).1.comp
        (measurable_const.prodMk (measurable_gaugeAct_of_right S y)))
  have hint_lhs : Integrable (fun v : GaugeGroup S =>
      |slabMarkKernelTF S β M (x, gaugeAct S v y)|) (gaugeHaar S) :=
    Integrable.of_bound hmL.aestronglyMeasurable (M.bound * (kernelCMax S |β|) ^ (m + 1))
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_abs]
        exact slabMarkKernelTF_abs_le_const S β M x (gaugeAct S v y))
  have hint_rhs : Integrable (fun v : GaugeGroup S =>
      M.bound * iterKernel S β (m + 1) x (gaugeAct S v y)) (gaugeHaar S) :=
    Integrable.of_bound hmR.aestronglyMeasurable (M.bound * (kernelCMax S |β|) ^ (m + 1))
      (Eventually.of_forall fun v => by
        have hbd := (iterKernel_bounds_and_meas S β (m + 1) (Nat.succ_pos m)).2 x (gaugeAct S v y)
        have hpos : 0 < iterKernel S β (m + 1) x (gaugeAct S v y) :=
          lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hbd.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg M.bound_nonneg, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left hbd.2 M.bound_nonneg)
  calc |∫ v, slabMarkKernelTF S β M (x, gaugeAct S v y) ∂(gaugeHaar S)|
      ≤ ∫ v, |slabMarkKernelTF S β M (x, gaugeAct S v y)| ∂(gaugeHaar S) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, M.bound * iterKernel S β (m + 1) x (gaugeAct S v y) ∂(gaugeHaar S) :=
        integral_mono hint_lhs hint_rhs fun v =>
          slabMarkKernelTF_abs_le_iterKernel S β M x (gaugeAct S v y)
    _ = M.bound * ∫ v, iterKernel S β (m + 1) x (gaugeAct S v y) ∂(gaugeHaar S) :=
        integral_const_mul _ _

lemma slabMarkKernel_abs_le_const (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    |slabMarkKernel S β M (x, y)| ≤ M.bound * (kernelCMax S |β|) ^ (m + 1) := by
  calc |slabMarkKernel S β M (x, y)|
      ≤ M.bound * physIterKernel S β (m + 1) (x, y) :=
        slabMarkKernel_abs_le_physIterKernel S β M x y
    _ ≤ M.bound * (kernelCMax S |β|) ^ (m + 1) :=
        mul_le_mul_of_nonneg_left
          (physIterKernel_bounds S β (m + 1) (Nat.succ_pos m) x y).2 M.bound_nonneg

/-- Joint diagonal gauge invariance of `slabMarkKernelTF`:
`slabMarkKernelTF S β M (g · x, g · y) = slabMarkKernelTF S β M (x, y)`. -/
theorem slabMarkKernelTF_gauge_invariant (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (hM : IsSlabGaugeInvariant S M) (g : GaugeGroup S) (x y : SpatialConfig S) :
    slabMarkKernelTF S β M (gaugeAct S g x, gaugeAct S g y) = slabMarkKernelTF S β M (x, y) := by
  unfold slabMarkKernelTF
  have hmp : MeasurePreserving
      (fun U_int : Fin m → SpatialConfig S => fun j => gaugeAct S g (U_int j))
      (pathHaar S m) (pathHaar S m) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin m => sliceHaar S)
      (fun _ : Fin m => sliceHaar S) (fun _ => measurePreserving_gaugeAct S g)
  have hmM : Measurable (fun U_int : Fin m → SpatialConfig S =>
      M.toFun (slabSlices S (gaugeAct S g x) U_int (gaugeAct S g y)) (fun _ => 1)) :=
    M.measurable'.comp
      ((measurable_slabSlices_int S (gaugeAct S g x) (gaugeAct S g y)).prodMk measurable_const)
  have hmW : Measurable (fun U_int : Fin m → SpatialConfig S =>
      slabPathWeight S β m (gaugeAct S g x) U_int (gaugeAct S g y)) :=
    measurable_slabPathWeight_int S β (gaugeAct S g x) (gaugeAct S g y)
  have hm : Measurable (fun U_int : Fin m → SpatialConfig S =>
      M.toFun (slabSlices S (gaugeAct S g x) U_int (gaugeAct S g y)) (fun _ => 1) *
        slabPathWeight S β m (gaugeAct S g x) U_int (gaugeAct S g y)) :=
    hmM.mul hmW
  have hmap := integral_map (μ := pathHaar S m)
    (f := fun U_int : Fin m → SpatialConfig S =>
      M.toFun (slabSlices S (gaugeAct S g x) U_int (gaugeAct S g y)) (fun _ => 1) *
        slabPathWeight S β m (gaugeAct S g x) U_int (gaugeAct S g y))
    (φ := fun U_int j => gaugeAct S g (U_int j))
    hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun U_int => ?_)
  dsimp only
  have hsl : slabSlices S (gaugeAct S g x) (fun j => gaugeAct S g (U_int j)) (gaugeAct S g y) =
      fun k => gaugeAct S g (slabSlices S x U_int y k) := by
    funext k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [slabSlices_last]
    · refine Fin.cases ?_ (fun j => ?_) k'
      · have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
        simp only [h0, slabSlices_zero]
      · simp only [slabSlices_interior]
  have h1 : M.toFun (slabSlices S (gaugeAct S g x) (fun j => gaugeAct S g (U_int j))
        (gaugeAct S g y)) (fun _ => 1) =
      M.toFun (slabSlices S x U_int y) (fun _ => 1) := by
    rw [hsl]
    have hconst : (fun (_ : Fin (m + 1)) (s : S.Site) => g s * ((1 : GaugeGroup S) s) * (g s)⁻¹) =
        fun _ => (1 : GaugeGroup S) := by
      funext _ s; simp
    have hi := hM (fun _ => g) (slabSlices S x U_int y) (fun _ => 1)
    rwa [hconst] at hi
  have h2 : slabPathWeight S β m (gaugeAct S g x) (fun j => gaugeAct S g (U_int j))
        (gaugeAct S g y) =
      slabPathWeight S β m x U_int y := by
    rw [slabPathWeight_eq_prod, slabPathWeight_eq_prod, hsl]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact wilsonTransferKernel_gauge_invariant S β g _ _
  rw [h1, h2]

/-- **Separate Left & Right Gauge Invariance of `slabMarkKernel`:**
`slabMarkKernel S β M (g₀ · x, g₁ · y) = slabMarkKernel S β M (x, y)` for arbitrary independent
boundary gauge transformations `g₀, g₁ : GaugeGroup S`. -/
theorem slabMarkKernel_gauge_invariant (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (hM : IsSlabGaugeInvariant S M) (g₀ g₁ : GaugeGroup S) (x y : SpatialConfig S) :
    slabMarkKernel S β M (gaugeAct S g₀ x, gaugeAct S g₁ y) = slabMarkKernel S β M (x, y) := by
  unfold slabMarkKernel
  dsimp only
  let φ : GaugeGroup S → GaugeGroup S := fun v s => g₀ s * v s * (g₁ s)⁻¹
  have hmp : MeasurePreserving φ (gaugeHaar S) (gaugeHaar S) := by
    have hcomp : φ = (fun v s => v s * (g₁ s)⁻¹) ∘ (fun v s => g₀ s * v s) := by
      funext v s; rfl
    rw [hcomp]
    exact (measurePreserving_gaugeHaar_mulRight S (fun s => (g₁ s)⁻¹)).comp
      (measurePreserving_gaugeHaar_mulLeft S g₀)
  have hm : Measurable (fun v : GaugeGroup S =>
      slabMarkKernelTF S β M (gaugeAct S g₀ x, gaugeAct S v (gaugeAct S g₁ y))) :=
    (measurable_slabMarkKernelTF S β M).comp
      (measurable_const.prodMk (measurable_gaugeAct_of_right S (gaugeAct S g₁ y)))
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun v : GaugeGroup S =>
      slabMarkKernelTF S β M (gaugeAct S g₀ x, gaugeAct S v (gaugeAct S g₁ y)))
    (φ := φ) hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hact : gaugeAct S (φ v) (gaugeAct S g₁ y) = gaugeAct S g₀ (gaugeAct S v y) := by
    rw [← gaugeAct_mul, ← gaugeAct_mul]
    funext e
    simp [gaugeAct, φ, mul_assoc]
  rw [hact]
  exact slabMarkKernelTF_gauge_invariant S β M hM g₀ x (gaugeAct S v y)

private lemma slabSlices_rev {m : ℕ} (x : SpatialConfig S) (U_int : Fin m → SpatialConfig S)
    (y : SpatialConfig S) (k : Fin (m + 2)) :
    slabSlices S x (fun j => U_int j.rev) y k.rev = slabSlices S y U_int x k := by
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · have hrev : (Fin.last (m + 1)).rev = 0 := by ext; simp
    rw [hrev, slabSlices_zero, slabSlices_last]
  · refine Fin.cases ?_ (fun j => ?_) k'
    · have h0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
      have hrev : (0 : Fin (m + 2)).rev = Fin.last (m + 1) := by ext; simp
      rw [h0, hrev, slabSlices_last, slabSlices_zero]
    · have hrev : j.succ.castSucc.rev = j.rev.succ.castSucc := by
        ext; simp [Fin.val_rev]; omega
      rw [hrev, slabSlices_interior, slabSlices_interior, Fin.rev_rev]

/-- **Exact Temporal-Gauge Kernel Reflection Identity:**
`slabMarkKernelTF S β (reflectSlabMark S M) (x, y) = slabMarkKernelTF S β M (y, x)`. -/
theorem slabMarkKernelTF_reflect (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    slabMarkKernelTF S β (reflectSlabMark S M) (x, y) = slabMarkKernelTF S β M (y, x) := by
  unfold slabMarkKernelTF
  dsimp only
  have hmp : MeasurePreserving
      (fun U_int : Fin m → SpatialConfig S => fun j => U_int j.rev)
      (pathHaar S m) (pathHaar S m) := by
    have hfun :
        (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => SpatialConfig S) Fin.revPerm)) =
          fun (U_int : Fin m → SpatialConfig S) (j : Fin m) => U_int j.rev := by
      funext U_int j
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
      rfl
    rw [← hfun]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m => sliceHaar S) Fin.revPerm
  have hmM : Measurable (fun U_int : Fin m → SpatialConfig S =>
      (reflectSlabMark S M).toFun (slabSlices S x U_int y) (fun _ => 1)) :=
    (reflectSlabMark S M).measurable'.comp
      ((measurable_slabSlices_int S x y).prodMk measurable_const)
  have hmW : Measurable (fun U_int : Fin m → SpatialConfig S => slabPathWeight S β m x U_int y) :=
    measurable_slabPathWeight_int S β x y
  have hm : Measurable (fun U_int : Fin m → SpatialConfig S =>
      (reflectSlabMark S M).toFun (slabSlices S x U_int y) (fun _ => 1) *
        slabPathWeight S β m x U_int y) :=
    hmM.mul hmW
  have hmap := integral_map (μ := pathHaar S m)
    (f := fun U_int : Fin m → SpatialConfig S =>
      (reflectSlabMark S M).toFun (slabSlices S x U_int y) (fun _ => 1) *
        slabPathWeight S β m x U_int y)
    (φ := fun U_int j => U_int j.rev)
    hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun U_int => ?_)
  dsimp only
  have hM_eq : (reflectSlabMark S M).toFun (slabSlices S x (fun j => U_int j.rev) y) (fun _ => 1) =
      M.toFun (slabSlices S y U_int x) (fun _ => 1) := by
    unfold reflectSlabMark
    dsimp only
    have h1 : (fun k => slabSlices S x (fun j => U_int j.rev) y k.rev) =
        slabSlices S y U_int x := funext (slabSlices_rev S x U_int y)
    have h2 : (fun (_ : Fin (m + 1)) (s : S.Site) => ((1 : GaugeGroup S) s)⁻¹) =
        fun _ => (1 : GaugeGroup S) := by
      funext _ s; simp
    rw [h1, h2]
  have hW_eq : slabPathWeight S β m x (fun j => U_int j.rev) y =
      slabPathWeight S β m y U_int x := by
    rw [slabPathWeight_eq_prod, slabPathWeight_eq_prod]
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hc : (Fin.revPerm j).castSucc = j.succ.rev := by
      ext; simp [Fin.revPerm, Fin.val_rev]
    have hs : (Fin.revPerm j).succ = j.castSucc.rev := by
      ext; simp [Fin.revPerm, Fin.val_rev]; omega
    rw [hc, hs, slabSlices_rev, slabSlices_rev, wilsonTransferKernel_symm]
  rw [hM_eq, hW_eq]

/-- **Exact Physical Kernel Reflection / OS-Adjoint Identity:**
`slabMarkKernel S β (reflectSlabMark S M) (x, y) = slabMarkKernel S β M (y, x)`. -/
theorem slabMarkKernel_reflect (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (hM : IsSlabGaugeInvariant S M) (x y : SpatialConfig S) :
    slabMarkKernel S β (reflectSlabMark S M) (x, y) = slabMarkKernel S β M (y, x) := by
  unfold slabMarkKernel
  dsimp only
  have hmp := measurePreserving_gaugeHaar_inv S
  have hm : Measurable (fun v : GaugeGroup S =>
      slabMarkKernelTF S β (reflectSlabMark S M) (x, gaugeAct S v y)) :=
    (measurable_slabMarkKernelTF S β (reflectSlabMark S M)).comp
      (measurable_const.prodMk (measurable_gaugeAct_of_right S y))
  have hmap := integral_map (μ := gaugeHaar S)
    (f := fun v : GaugeGroup S =>
      slabMarkKernelTF S β (reflectSlabMark S M) (x, gaugeAct S v y))
    (φ := fun v s => (v s)⁻¹)
    hmp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [slabMarkKernelTF_reflect]
  have hgi := slabMarkKernelTF_gauge_invariant S β M hM v (gaugeAct S (fun s => (v s)⁻¹) y) x
  have hcancel : gaugeAct S v (gaugeAct S (fun s => (v s)⁻¹) y) = y := by
    rw [← gaugeAct_mul]; funext e; simp [gaugeAct]
  rw [hcancel] at hgi
  exact hgi.symm

/-- Extract the underlying single-slice `BoundedMeasurableObs` from a `w = 0` slab mark. -/
def zeroSlabToObs (M : BoundedSlabMark S 0) : BoundedMeasurableObs (SpatialConfig S) where
  toFun x := M.toFun (fun _ => x) Fin.elim0
  measurable' := by
    have hU : Measurable (fun x : SpatialConfig S => fun _ : Fin 1 => x) :=
      measurable_pi_lambda _ fun _ => measurable_id
    exact M.measurable'.comp (hU.prodMk measurable_const)
  bounded' := ⟨M.bound, fun x => M.abs_le _ _⟩

lemma zeroSlabToObs_gaugeInvariant {M : BoundedSlabMark S 0}
    (hM : IsSlabGaugeInvariant S M) :
    IsGaugeInvariantObs S (zeroSlabToObs S M) := by
  intro g x
  change M.toFun (fun _ => gaugeAct S g x) Fin.elim0 = M.toFun (fun _ => x) Fin.elim0
  have hi := hM (fun _ => g) (fun _ => x) Fin.elim0
  have hV : (fun (j : Fin 0) (s : S.Site) =>
      g s * ((Fin.elim0 : Fin 0 → GaugeGroup S) j) s * (g s)⁻¹) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rwa [hV] at hi

/-- Temporal-gauge `L²(sliceHaar S)` operator associated with a `w`-step slab mark:
multiplication by `zeroSlabToObs S M` at `w = 0`, and `kernelOp (slabMarkKernelTF S β M)` at
`w = m + 1 ≥ 1`. -/
def slabMarkOpTF (β : ℝ) : ∀ {w : ℕ}, BoundedSlabMark S w → (L2Slice S →L[ℝ] L2Slice S)
  | 0, M => sliceMulOpL2 S (zeroSlabToObs S M)
  | _ + 1, M =>
      kernelOp (sliceHaar S) (slabMarkKernelTF S β M)
        (measurable_slabMarkKernelTF S β M)
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le _))
        (slabMarkKernelTF_abs_le_const S β M)

/-- Physical gauge-averaged `L²(sliceHaar S)` operator associated with a `w`-step slab mark:
`sliceMulOpL2 S (zeroSlabToObs S M)` at `w = 0`, and `kernelOp (slabMarkKernel S β M)` at
`w = m + 1 ≥ 1`. -/
def slabMarkOpL2 (β : ℝ) : ∀ {w : ℕ}, BoundedSlabMark S w → (L2Slice S →L[ℝ] L2Slice S)
  | 0, M => sliceMulOpL2 S (zeroSlabToObs S M)
  | _ + 1, M =>
      kernelOp (sliceHaar S) (slabMarkKernel S β M)
        (measurable_slabMarkKernel S β M)
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le _))
        (slabMarkKernel_abs_le_const S β M)

/-- **Exact `L²` Adjoint Identity (`slabMarkOpTF`):**
`⟪slabMarkOpTF S β (reflectSlabMark S M) u, v⟫ = ⟪u, slabMarkOpTF S β M v⟫` for ALL `w : ℕ`. -/
theorem slabMarkOpTF_adjoint (β : ℝ) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (u v : L2Slice S),
      ⟪slabMarkOpTF S β (reflectSlabMark S M) u, v⟫ = ⟪u, slabMarkOpTF S β M v⟫
  | 0, M, u, v => by
      have heq : zeroSlabToObs S (reflectSlabMark S M) = zeroSlabToObs S M := by
        ext x
        have hV : (fun (j : Fin 0) (s : S.Site) =>
            ((Fin.elim0 : Fin 0 → GaugeGroup S) j.rev s)⁻¹) = Fin.elim0 :=
          funext fun j => Fin.elim0 j
        change M.toFun (fun _ => x) _ = M.toFun (fun _ => x) Fin.elim0
        rw [hV]
      dsimp only [slabMarkOpTF]
      rw [heq]
      exact sliceMulOpL2_selfAdjoint S (zeroSlabToObs S M) u v
  | m + 1, M, u, v => by
      unfold slabMarkOpTF
      have hswap := kernelOp_inner_eq_swap (sliceHaar S)
        (slabMarkKernelTF S β (reflectSlabMark S M))
        (measurable_slabMarkKernelTF S β (reflectSlabMark S M))
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
        (slabMarkKernelTF_abs_le_const S β (reflectSlabMark S M)) u v
      have hker : (fun p : SpatialConfig S × SpatialConfig S =>
            slabMarkKernelTF S β (reflectSlabMark S M) (p.2, p.1)) =
          slabMarkKernelTF S β M :=
        funext fun p => slabMarkKernelTF_reflect S β M p.2 p.1
      have hop : kernelOp (sliceHaar S)
            (fun p => slabMarkKernelTF S β (reflectSlabMark S M) (p.2, p.1))
            ((measurable_slabMarkKernelTF S β (reflectSlabMark S M)).comp measurable_swap)
            (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
            (fun x y => slabMarkKernelTF_abs_le_const S β (reflectSlabMark S M) y x) =
          kernelOp (sliceHaar S) (slabMarkKernelTF S β M)
            (measurable_slabMarkKernelTF S β M)
            (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
            (slabMarkKernelTF_abs_le_const S β M) := by
        congr 1
      rw [hop] at hswap
      exact hswap

/-- **Exact `L²` Adjoint Identity (`slabMarkOpL2`):**
`⟪slabMarkOpL2 S β (reflectSlabMark S M) u, v⟫ = ⟪u, slabMarkOpL2 S β M v⟫` for ALL `w : ℕ`. -/
theorem slabMarkOpL2_adjoint (β : ℝ) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (_hM : IsSlabGaugeInvariant S M) (u v : L2Slice S),
      ⟪slabMarkOpL2 S β (reflectSlabMark S M) u, v⟫ = ⟪u, slabMarkOpL2 S β M v⟫
  | 0, M, _, u, v => slabMarkOpTF_adjoint S β M u v
  | m + 1, M, hM, u, v => by
      unfold slabMarkOpL2
      have hswap := kernelOp_inner_eq_swap (sliceHaar S)
        (slabMarkKernel S β (reflectSlabMark S M))
        (measurable_slabMarkKernel S β (reflectSlabMark S M))
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
        (slabMarkKernel_abs_le_const S β (reflectSlabMark S M)) u v
      have hker : (fun p : SpatialConfig S × SpatialConfig S =>
            slabMarkKernel S β (reflectSlabMark S M) (p.2, p.1)) =
          slabMarkKernel S β M :=
        funext fun p => slabMarkKernel_reflect S β M hM p.2 p.1
      have hop : kernelOp (sliceHaar S)
            (fun p => slabMarkKernel S β (reflectSlabMark S M) (p.2, p.1))
            ((measurable_slabMarkKernel S β (reflectSlabMark S M)).comp measurable_swap)
            (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
            (fun x y => slabMarkKernel_abs_le_const S β (reflectSlabMark S M) y x) =
          kernelOp (sliceHaar S) (slabMarkKernel S β M)
            (measurable_slabMarkKernel S β M)
            (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
            (slabMarkKernel_abs_le_const S β M) := by
        congr 1
      rw [hop] at hswap
      exact hswap

/-- For `w = m + 1 ≥ 1`, `slabMarkOpTF S β M ∘L gaugeProjL2 S = slabMarkOpL2 S β M`. -/
theorem slabMarkOpTF_comp_gaugeProjL2 (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1)) :
    slabMarkOpTF S β M ∘L gaugeProjL2 S = slabMarkOpL2 S β M := by
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  ext1 x
  refine congrFun (hdense.equalizer (by fun_prop) (by fun_prop) (funext fun h => ?_)) x
  dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [continuousMap_toLp_eq_obsToL2, gaugeProjL2_obsToL2]
  apply Lp.ext
  filter_upwards [
    kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernelTF S β M)
      (measurable_slabMarkKernelTF S β M)
      (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
      (slabMarkKernelTF_abs_le_const S β M) (obsToL2 S (gaugeProj S (contToObs S h))),
    kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernel S β M)
      (measurable_slabMarkKernel S β M)
      (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
      (slabMarkKernel_abs_le_const S β M) (obsToL2 S (contToObs S h))] with U h1 h2
  change (kernelOp (sliceHaar S) (slabMarkKernelTF S β M) _ _ _ _) U =
    (kernelOp (sliceHaar S) (slabMarkKernel S β M) _ _ _ _) U
  rw [h1, h2, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  have hL : (∫ V, slabMarkKernelTF S β M (U, V) *
        (obsToL2 S (gaugeProj S (contToObs S h))) V ∂(sliceHaar S)) =
      ∫ V, slabMarkKernelTF S β M (U, V) *
        (∫ g : GaugeGroup S, (contToObs S h) (gaugeAct S g V) ∂(gaugeHaar S)) ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S (gaugeProj S (contToObs S h))] with V hV
    rw [hV]; rfl
  have hR : (∫ V, slabMarkKernel S β M (U, V) * (obsToL2 S (contToObs S h)) V ∂(sliceHaar S)) =
      ∫ V, (∫ g : GaugeGroup S, slabMarkKernelTF S β M (U, gaugeAct S g V) ∂(gaugeHaar S)) *
        (contToObs S h) V ∂(sliceHaar S) := by
    refine integral_congr_ae ?_
    filter_upwards [obsToL2_coeFn_ae S (contToObs S h)] with V hV
    rw [hV]; rfl
  rw [hL, hR]
  obtain ⟨Ch, hCh0, hCh⟩ := (contToObs S h).nonneg_bound
  have hC_nn : 0 ≤ M.bound * (kernelCMax S |β|) ^ (m + 1) :=
    mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le _)
  have hprod1 : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      slabMarkKernelTF S β M (U, p.1) * (contToObs S h) (gaugeAct S p.2 p.1))
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        slabMarkKernelTF S β M (U, p.1) * (contToObs S h) (gaugeAct S p.2 p.1)) :=
      ((measurable_slabMarkKernelTF S β M).comp (measurable_const.prodMk measurable_fst)).mul
        ((contToObs S h).measurable'.comp (measurable_gaugeAct_swap S))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1) * Ch) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (slabMarkKernelTF_abs_le_const S β M U p.1) (hCh _) (abs_nonneg _) hC_nn
  have hprod2 : Integrable (fun p : SpatialConfig S × GaugeGroup S =>
      slabMarkKernelTF S β M (U, gaugeAct S p.2 p.1) * (contToObs S h) p.1)
      ((sliceHaar S).prod (gaugeHaar S)) := by
    have hm : Measurable (fun p : SpatialConfig S × GaugeGroup S =>
        slabMarkKernelTF S β M (U, gaugeAct S p.2 p.1) * (contToObs S h) p.1) :=
      ((measurable_slabMarkKernelTF S β M).comp
        (measurable_const.prodMk (measurable_gaugeAct_swap S))).mul
        ((contToObs S h).measurable'.comp measurable_fst)
    refine Integrable.of_bound hm.aestronglyMeasurable
      (M.bound * (kernelCMax S |β|) ^ (m + 1) * Ch) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (slabMarkKernelTF_abs_le_const S β M U _) (hCh _) (abs_nonneg _) hC_nn
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap hprod1]
  conv_rhs => rw [integral_integral_swap hprod2]
  have hinv_g :
      (∫ g : GaugeGroup S, ∫ V : SpatialConfig S,
          slabMarkKernelTF S β M (U, gaugeAct S g V) * (contToObs S h) V ∂(sliceHaar S)
          ∂(gaugeHaar S)) =
      ∫ g : GaugeGroup S, ∫ V : SpatialConfig S,
          slabMarkKernelTF S β M (U, V) * (contToObs S h) (gaugeAct S g V) ∂(sliceHaar S)
          ∂(gaugeHaar S) := by
    have hmp := measurePreserving_gaugeHaar_inv S
    have hinner : ∀ g : GaugeGroup S,
        (∫ V : SpatialConfig S,
            slabMarkKernelTF S β M (U, gaugeAct S g V) * (contToObs S h) V ∂(sliceHaar S)) =
        ∫ V : SpatialConfig S,
            slabMarkKernelTF S β M (U, V) *
              (contToObs S h) (gaugeAct S (fun s => (g s)⁻¹) V) ∂(sliceHaar S) := by
      intro g
      have hmpV := measurePreserving_gaugeAct S (fun s => (g s)⁻¹)
      have hmV : Measurable (fun V : SpatialConfig S =>
          slabMarkKernelTF S β M (U, gaugeAct S g V) * (contToObs S h) V) :=
        ((measurable_slabMarkKernelTF S β M).comp
          (measurable_const.prodMk (measurePreserving_gaugeAct S g).measurable)).mul
          (contToObs S h).measurable'
      have hmap := integral_map (μ := sliceHaar S)
        (f := fun V : SpatialConfig S =>
          slabMarkKernelTF S β M (U, gaugeAct S g V) * (contToObs S h) V)
        (φ := gaugeAct S (fun s => (g s)⁻¹))
        hmpV.measurable.aemeasurable hmV.aestronglyMeasurable
      rw [hmpV.map_eq] at hmap
      rw [hmap]
      refine integral_congr_ae (Eventually.of_forall fun V => ?_)
      dsimp only
      have hcancel : gaugeAct S g (gaugeAct S (fun s => (g s)⁻¹) V) = V := by
        rw [← gaugeAct_mul]; funext e; simp [gaugeAct]
      rw [hcancel]
    simp_rw [hinner]
    have hmg : Measurable (fun g : GaugeGroup S =>
        ∫ V : SpatialConfig S,
          slabMarkKernelTF S β M (U, V) * (contToObs S h) (gaugeAct S g V) ∂(sliceHaar S)) := by
      have hm1 : Measurable (fun q : GaugeGroup S × SpatialConfig S =>
          slabMarkKernelTF S β M (U, q.2) * (contToObs S h) (gaugeAct S q.1 q.2)) :=
        ((measurable_slabMarkKernelTF S β M).comp (measurable_const.prodMk measurable_snd)).mul
          ((contToObs S h).measurable'.comp (measurable_gaugeAct_prod S))
      exact hm1.stronglyMeasurable.integral_prod_right'.measurable
    have hmap := integral_map (μ := gaugeHaar S)
      (f := fun g : GaugeGroup S =>
        ∫ V : SpatialConfig S,
          slabMarkKernelTF S β M (U, V) * (contToObs S h) (gaugeAct S g V) ∂(sliceHaar S))
      (φ := fun g s => (g s)⁻¹)
      hmp.measurable.aemeasurable hmg.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  exact hinv_g.symm

/-- **Exact `P_phys` Commutation (`slabMarkOpTF`):**
for any gauge-invariant `w`-step slab mark `M`, `P_phys ∘ A_TF = A_TF ∘ P_phys` on `L²(sliceHaar S)`. -/
theorem gaugeProjL2_comp_slabMarkOpTF (β : ℝ) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (_hM : IsSlabGaugeInvariant S M),
      gaugeProjL2 S ∘L slabMarkOpTF S β M = slabMarkOpTF S β M ∘L gaugeProjL2 S
  | 0, M, hM =>
      gaugeProjL2_comp_sliceMulOpL2 S (zeroSlabToObs S M) (zeroSlabToObs_gaugeInvariant S hM)
  | m + 1, M, hM => by
      -- Prove via adjoints: both sides have the same inner product against every `u, v : L2Slice S`
      apply ContinuousLinearMap.ext
      intro v
      apply ext_inner_left ℝ
      intro u
      change ⟪u, gaugeProjL2 S (slabMarkOpTF S β M v)⟫ =
        ⟪u, slabMarkOpTF S β M (gaugeProjL2 S v)⟫
      rw [← gaugeProjL2_selfAdjoint S u, ← slabMarkOpTF_adjoint S β M,
        show slabMarkOpTF S β (reflectSlabMark S M) (gaugeProjL2 S u) =
            slabMarkOpL2 S β (reflectSlabMark S M) u from
          ContinuousLinearMap.ext_iff.mp
            (slabMarkOpTF_comp_gaugeProjL2 S β (reflectSlabMark S M)) u,
        slabMarkOpL2_adjoint S β M hM u v,
        ← ContinuousLinearMap.ext_iff.mp (slabMarkOpTF_comp_gaugeProjL2 S β M) v]
      rfl

/-- **Exact `P_phys` Commutation (`slabMarkOpL2`):**
for any gauge-invariant `w`-step slab mark `M`, `P_phys ∘ A_M = A_M ∘ P_phys` on `L²(sliceHaar S)`. -/
theorem gaugeProjL2_comp_slabMarkOpL2 (β : ℝ) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (_hM : IsSlabGaugeInvariant S M),
      gaugeProjL2 S ∘L slabMarkOpL2 S β M = slabMarkOpL2 S β M ∘L gaugeProjL2 S
  | 0, M, hM =>
      gaugeProjL2_comp_sliceMulOpL2 S (zeroSlabToObs S M) (zeroSlabToObs_gaugeInvariant S hM)
  | m + 1, M, hM => by
      rw [← slabMarkOpTF_comp_gaugeProjL2 S β M, ← ContinuousLinearMap.comp_assoc,
        gaugeProjL2_comp_slabMarkOpTF S β M hM, ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]

/-- For `w ≥ 1`, `gaugeProjL2 S ∘L slabMarkOpL2 S β M = slabMarkOpL2 S β M`. -/
theorem gaugeProjL2_comp_slabMarkOpL2_succ (β : ℝ) {m : ℕ} (M : BoundedSlabMark S (m + 1))
    (hM : IsSlabGaugeInvariant S M) :
    gaugeProjL2 S ∘L slabMarkOpL2 S β M = slabMarkOpL2 S β M := by
  rw [← slabMarkOpTF_comp_gaugeProjL2 S β M, ← ContinuousLinearMap.comp_assoc,
    gaugeProjL2_comp_slabMarkOpTF S β M hM, ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]

/-- **Explicit `L²` Operator Norm Bound (all `β : ℝ`):**
`‖slabMarkOpL2 S β M u‖ ≤ M.bound * (kernelCMax S |β|) ^ w * ‖u‖`. -/
theorem slabMarkOpL2_norm_le_cmax (β : ℝ) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (u : L2Slice S),
      ‖slabMarkOpL2 S β M u‖ ≤ M.bound * (kernelCMax S |β|) ^ w * ‖u‖
  | 0, M, u => by
      simp only [pow_zero, mul_one]
      exact sliceMulOpL2_norm_le S (zeroSlabToObs S M) M.bound_nonneg (fun x => M.abs_le _ _) u
  | m + 1, M, u => by
      unfold slabMarkOpL2
      exact (LinearMap.mkContinuous_norm_le _
        (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1))) _).trans_eq rfl
        |> fun h => le_trans ((kernelOp (sliceHaar S) (slabMarkKernel S β M)
          (measurable_slabMarkKernel S β M)
          (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
          (slabMarkKernel_abs_le_const S β M)).le_opNorm u)
          (mul_le_mul_of_nonneg_right h (norm_nonneg u))

/-- **Explicit `L²` Operator Norm Bound (`0 ≤ β`, in terms of principal eigenvalue `E.r0`):**
`‖slabMarkOpL2 S β M u‖ ≤ M.bound * E.r0 ^ w * ‖u‖`. -/
theorem slabMarkOpL2_norm_le_r0 {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) :
    ∀ {w : ℕ} (M : BoundedSlabMark S w) (u : L2Slice S),
      ‖slabMarkOpL2 S β M u‖ ≤ M.bound * E.r0 ^ w * ‖u‖
  | 0, M, u => by
      simp only [pow_zero, mul_one]
      exact sliceMulOpL2_norm_le S (zeroSlabToObs S M) M.bound_nonneg (fun x => M.abs_le _ _) u
  | m + 1, M, u => by
      have hu_abs_mem : MemLp (fun y : SpatialConfig S => |u y|) 2 (sliceHaar S) :=
        (Lp.memLp u).norm
      let uAbs : L2Slice S := hu_abs_mem.toLp (fun y => |u y|)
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
      have hpow_norm : ∀ (n : ℕ) (v : physSubspace S),
          ‖((physTransferOpL2 S β) ^ n) v‖ ≤ E.r0 ^ n * ‖v‖ := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ k ih =>
          intro v
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, pow_succ']
          calc ‖physTransferOpL2 S β (((physTransferOpL2 S β) ^ k) v)‖
              ≤ E.r0 * ‖((physTransferOpL2 S β) ^ k) v‖ := physTransferOpL2_norm_le S hβ E _
            _ ≤ E.r0 * (E.r0 ^ k * ‖v‖) := mul_le_mul_of_nonneg_left (ih v) E.r0_pos.le
            _ = E.r0 * E.r0 ^ k * ‖v‖ := by ring
      have hker_T : ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S) =
          (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (m + 1))) uAbs := by
        rw [physTransferOpL2_pow_coe S β (m + 1) g, ContinuousLinearMap.comp_apply]
        change ((transferOpL2 S β) ^ (m + 1)) (gaugeProjL2 S uAbs) =
          gaugeProjL2 S (((transferOpL2 S β) ^ (m + 1)) uAbs)
        exact (ContinuousLinearMap.ext_iff.mp
          (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β (m + 1) (Nat.succ_pos m)).1 uAbs).symm
      have hker_T_eq : ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S) =
          kernelOp (sliceHaar S) (physIterKernel S β (m + 1))
            (measurable_physIterKernel S β (m + 1) (Nat.succ_pos m))
            (pow_nonneg (kernelCMax_pos S |β|).le (m + 1))
            (physIterKernel_abs_le S β (m + 1) (Nat.succ_pos m)) uAbs := by
        rw [hker_T, gaugeProjL2_comp_transferOpL2_pow S β (m + 1) (Nat.succ_pos m)]
      have hpt_ae : ∀ᵐ x ∂(sliceHaar S),
          ‖(slabMarkOpL2 S β M u) x‖ ≤
            ‖M.bound * ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S) x‖ := by
        have h1 := kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernel S β M)
          (measurable_slabMarkKernel S β M)
          (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
          (slabMarkKernel_abs_le_const S β M) u
        have h2 := kernelOp_coeFn_ae (sliceHaar S) (physIterKernel S β (m + 1))
          (measurable_physIterKernel S β (m + 1) (Nat.succ_pos m))
          (pow_nonneg (kernelCMax_pos S |β|).le (m + 1))
          (physIterKernel_abs_le S β (m + 1) (Nat.succ_pos m)) uAbs
        rw [← hker_T_eq] at h2
        filter_upwards [h1, h2] with x hx1 hx2
        have hx1' : (slabMarkOpL2 S β M u) x =
            ∫ y, slabMarkKernel S β M (x, y) * u y ∂(sliceHaar S) := by
          change (kernelOp (sliceHaar S) (slabMarkKernel S β M) _ _ _ u) x = _
          rw [hx1, L2.inner_def]
          refine integral_congr_ae ?_
          have hslice : (kernelSlice (sliceHaar S) (slabMarkKernel S β M)
              (measurable_slabMarkKernel S β M)
              (mul_nonneg M.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
              (slabMarkKernel_abs_le_const S β M) x) =ᵐ[sliceHaar S]
              fun y => slabMarkKernel S β M (x, y) := MemLp.coeFn_toLp _
          filter_upwards [hslice] with y hy
          rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]
        have hx2' : ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S) x =
            ∫ y, physIterKernel S β (m + 1) (x, y) * uAbs y ∂(sliceHaar S) := by
          rw [hx2, L2.inner_def]
          refine integral_congr_ae ?_
          have hslice : (kernelSlice (sliceHaar S) (physIterKernel S β (m + 1))
              (measurable_physIterKernel S β (m + 1) (Nat.succ_pos m))
              (pow_nonneg (kernelCMax_pos S |β|).le (m + 1))
              (physIterKernel_abs_le S β (m + 1) (Nat.succ_pos m)) x) =ᵐ[sliceHaar S]
              fun y => physIterKernel S β (m + 1) (x, y) := MemLp.coeFn_toLp _
          filter_upwards [hslice] with y hy
          rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]
        rw [hx1', hx2', Real.norm_eq_abs, Real.norm_eq_abs]
        have hK_nn : ∀ y, 0 ≤ physIterKernel S β (m + 1) (x, y) := fun y =>
          (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (m + 1))
            (physIterKernel_bounds S β (m + 1) (Nat.succ_pos m) x y).1).le
        have hRHS_nn : 0 ≤ M.bound *
            ∫ y, physIterKernel S β (m + 1) (x, y) * uAbs y ∂(sliceHaar S) := by
          refine mul_nonneg M.bound_nonneg (integral_nonneg_of_ae ?_)
          filter_upwards [huAbs_ae] with y hy
          rw [hy]
          exact mul_nonneg (hK_nn y) (abs_nonneg _)
        rw [abs_of_nonneg hRHS_nn, ← integral_const_mul]
        have hint_L : Integrable (fun y => |slabMarkKernel S β M (x, y) * u y|) (sliceHaar S) := by
          have hm : AEStronglyMeasurable (fun y => |slabMarkKernel S β M (x, y) * u y|) (sliceHaar S) :=
            (((measurable_slabMarkKernel S β M).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable u)).norm
          have hdom : Integrable (fun y => (M.bound * (kernelCMax S |β|) ^ (m + 1)) * |u y|)
              (sliceHaar S) := ((Lp.memLp u).integrable one_le_two).norm.const_mul _
          refine hdom.mono' hm (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (slabMarkKernel_abs_le_const S β M x y) (abs_nonneg _)
        have hint_R : Integrable (fun y => M.bound * (physIterKernel S β (m + 1) (x, y) * uAbs y))
            (sliceHaar S) := by
          have hm : AEStronglyMeasurable
              (fun y => M.bound * (physIterKernel S β (m + 1) (x, y) * uAbs y)) (sliceHaar S) :=
            aestronglyMeasurable_const.mul
              (((measurable_physIterKernel S β (m + 1) (Nat.succ_pos m)).comp
                (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                  (Lp.aestronglyMeasurable uAbs))
          have hdom : Integrable (fun y => (M.bound * (kernelCMax S |β|) ^ (m + 1)) * |uAbs y|)
              (sliceHaar S) := ((Lp.memLp uAbs).integrable one_le_two).norm.const_mul _
          refine hdom.mono' hm (Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg M.bound_nonneg, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (physIterKernel_abs_le S β (m + 1) (Nat.succ_pos m) x y) (abs_nonneg _))
            M.bound_nonneg
        calc |∫ y, slabMarkKernel S β M (x, y) * u y ∂(sliceHaar S)|
            ≤ ∫ y, |slabMarkKernel S β M (x, y) * u y| ∂(sliceHaar S) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y, M.bound * (physIterKernel S β (m + 1) (x, y) * uAbs y) ∂(sliceHaar S) := by
              refine integral_mono_ae hint_L hint_R ?_
              filter_upwards [huAbs_ae] with y hy
              rw [hy, abs_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (slabMarkKernel_abs_le_physIterKernel S β M x y) (abs_nonneg _)
      have hnorm_le : ‖slabMarkOpL2 S β M u‖ ≤
          ‖M.bound • ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S)‖ := by
        have hsmul_ae := Lp.coeFn_smul M.bound
          ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S)
        have hpt2 : ∀ᵐ x ∂(sliceHaar S),
            ‖(slabMarkOpL2 S β M u) x‖ ≤
              ‖(M.bound • ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S)) x‖ := by
          filter_upwards [hpt_ae, hsmul_ae] with x hx1 hx2
          rwa [hx2]
        rw [Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae hpt2)
      calc ‖slabMarkOpL2 S β M u‖
          ≤ ‖M.bound • ((((physTransferOpL2 S β) ^ (m + 1)) g : physSubspace S) : L2Slice S)‖ :=
            hnorm_le
        _ = M.bound * ‖((physTransferOpL2 S β) ^ (m + 1)) g‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg M.bound_nonneg]; rfl
        _ ≤ M.bound * (E.r0 ^ (m + 1) * ‖g‖) :=
            mul_le_mul_of_nonneg_left (hpow_norm (m + 1) g) M.bound_nonneg
        _ ≤ M.bound * (E.r0 ^ (m + 1) * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg_norm (pow_nonneg E.r0_pos.le _)) M.bound_nonneg
        _ = M.bound * E.r0 ^ (m + 1) * ‖u‖ := by ring

/-- Restriction of a gauge-invariant `slabMarkOpL2 S β M` to `physSubspace S`. -/
def slabMarkPhysOp (β : ℝ) {w : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M) :
    physSubspace S →L[ℝ] physSubspace S :=
  ((slabMarkOpL2 S β M).comp (physSubspace S).subtypeL).codRestrict (physSubspace S) (fun x => by
    rw [mem_physSubspace_iff]
    change gaugeProjL2 S (slabMarkOpL2 S β M x.1) = slabMarkOpL2 S β M x.1
    have hcomm := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpL2 S β M hM) x.1
    dsimp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [hcomm, (mem_physSubspace_iff S x.1).mp x.2])

lemma slabMarkPhysOp_apply_coe (β : ℝ) {w : ℕ} (M : BoundedSlabMark S w)
    (hM : IsSlabGaugeInvariant S M) (x : physSubspace S) :
    ((slabMarkPhysOp S β M hM x : physSubspace S) : L2Slice S) = slabMarkOpL2 S β M x.1 := rfl

lemma slabMarkPhysOp_adjoint (β : ℝ) {w : ℕ} (M : BoundedSlabMark S w)
    (hM : IsSlabGaugeInvariant S M) (x y : physSubspace S) :
    ⟪slabMarkPhysOp S β (reflectSlabMark S M) hM.reflect x, y⟫ =
      ⟪x, slabMarkPhysOp S β M hM y⟫ :=
  slabMarkOpL2_adjoint S β M hM x.1 y.1

-- ----------------------------------------------------------------------------
-- Complexified Slab Marks, Operators, Adjoint, and Trace (`ℂ`-valued interface)
-- ----------------------------------------------------------------------------

/-- A `ℂ`-valued bounded measurable gauge-invariant `w`-step slab mark, stored cleanly via its
real and imaginary `BoundedSlabMark` components so all `MathIR.YM` real `L²` spectral and
Hilbert–Schmidt trace theorems apply directly without duplication. -/
structure ComplexSlabMark (w : ℕ) where
  rePart : BoundedSlabMark S w
  imPart : BoundedSlabMark S w
  re_gaugeInvariant : IsSlabGaugeInvariant S rePart
  im_gaugeInvariant : IsSlabGaugeInvariant S imPart

/-- Complex evaluation of a `ComplexSlabMark`. -/
def ComplexSlabMark.toFun {S : SpatialSlice} {w : ℕ} (M : ComplexSlabMark S w)
    (U : Fin (w + 1) → SpatialConfig S) (V : Fin w → GaugeGroup S) : ℂ :=
  ⟨M.rePart.toFun U V, M.imPart.toFun U V⟩

/-- OS-adjoint reflection of a `ComplexSlabMark`: `M^θ(U, V) = star (M (rev U) (revInv V))`. -/
def reflectComplexSlabMark {w : ℕ} (M : ComplexSlabMark S w) : ComplexSlabMark S w where
  rePart := reflectSlabMark S M.rePart
  imPart := negSlabMark S (reflectSlabMark S M.imPart)
  re_gaugeInvariant := M.re_gaugeInvariant.reflect
  im_gaugeInvariant := M.im_gaugeInvariant.reflect.neg

theorem reflectComplexSlabMark_toFun {w : ℕ} (M : ComplexSlabMark S w)
    (U : Fin (w + 1) → SpatialConfig S) (V : Fin w → GaugeGroup S) :
    (reflectComplexSlabMark S M).toFun U V =
      star (M.toFun (fun k => U k.rev) (fun j s => (V j.rev s)⁻¹)) := by
  apply Complex.ext <;> rfl

/-- Complexified `w`-step physical slab kernel `K_M(x, y) : ℂ` (`w = m + 1 ≥ 1`). -/
def complexSlabMarkKernel (β : ℝ) {m : ℕ} (M : ComplexSlabMark S (m + 1))
    (p : SpatialConfig S × SpatialConfig S) : ℂ :=
  ⟨slabMarkKernel S β M.rePart p, slabMarkKernel S β M.imPart p⟩

/-- **Exact Complex OS-Adjoint Kernel Identity:**
`complexSlabMarkKernel S β (reflectComplexSlabMark S M) (x, y) = star (complexSlabMarkKernel S β M (y, x))`. -/
theorem complexSlabMarkKernel_reflect (β : ℝ) {m : ℕ} (M : ComplexSlabMark S (m + 1))
    (x y : SpatialConfig S) :
    complexSlabMarkKernel S β (reflectComplexSlabMark S M) (x, y) =
      star (complexSlabMarkKernel S β M (y, x)) := by
  apply Complex.ext
  · exact slabMarkKernel_reflect S β M.rePart M.re_gaugeInvariant x y
  · change slabMarkKernel S β (negSlabMark S (reflectSlabMark S M.imPart)) (x, y) =
      -(slabMarkKernel S β M.imPart (y, x))
    rw [← slabMarkKernel_reflect S β M.imPart M.im_gaugeInvariant x y]
    unfold slabMarkKernel slabMarkKernelTF negSlabMark
    simp_rw [neg_mul, integral_neg]

/-- Complexified bounded linear operator `A = A_re + i A_im` acting on the complexification of
`L²(sliceHaar S)`. -/
structure ComplexL2Op where
  reOp : L2Slice S →L[ℝ] L2Slice S
  imOp : L2Slice S →L[ℝ] L2Slice S

/-- Embed a real bounded operator on `L²(sliceHaar S)` as a `ComplexL2Op` with zero imaginary part. -/
def ComplexL2Op.ofReal {S : SpatialSlice} (A : L2Slice S →L[ℝ] L2Slice S) : ComplexL2Op S :=
  ⟨A, 0⟩

/-- Composition `(A_re + i A_im) ∘ (B_re + i B_im)`. -/
def ComplexL2Op.comp {S : SpatialSlice} (A B : ComplexL2Op S) : ComplexL2Op S where
  reOp := A.reOp ∘L B.reOp - A.imOp ∘L B.imOp
  imOp := A.reOp ∘L B.imOp + A.imOp ∘L B.reOp

/-- Scalar multiplication by `c : ℂ` (exposing e.g. `Family.O` mesh prefactors `((C.S.a N : ℂ)^d)⁻¹`). -/
def ComplexL2Op.smul {S : SpatialSlice} (c : ℂ) (A : ComplexL2Op S) : ComplexL2Op S where
  reOp := c.re • A.reOp - c.im • A.imOp
  imOp := c.re • A.imOp + c.im • A.reOp

/-- Complex matrix element `⟨u, A v⟩_ℂ = ⟨u, A_re v⟩ + i ⟨u, A_im v⟩` on real vectors `u, v`. -/
def ComplexL2Op.matrixElem {S : SpatialSlice} (A : ComplexL2Op S) (u v : L2Slice S) : ℂ :=
  ⟨⟪u, A.reOp v⟫, ⟪u, A.imOp v⟫⟩

/-- Complex Hilbert-basis trace `Tr_b(A) = ∑' i, ⟨b i, A_re (b i)⟩ + i ∑' i, ⟨b i, A_im (b i)⟩`. -/
def ComplexL2Op.trace {S : SpatialSlice} {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice S))
    (A : ComplexL2Op S) : ℂ :=
  ⟨∑' i, ⟪b i, A.reOp (b i)⟫, ∑' i, ⟪b i, A.imOp (b i)⟫⟩

/-- Complexified `L²` slab operator associated with a `ComplexSlabMark`. -/
def complexSlabMarkOpL2 (β : ℝ) {w : ℕ} (M : ComplexSlabMark S w) : ComplexL2Op S where
  reOp := slabMarkOpL2 S β M.rePart
  imOp := slabMarkOpL2 S β M.imPart

/-- **Exact Complex Matrix-Element Adjoint Identity:**
`⟨u, A_{M^θ} v⟩_ℂ = star ⟨v, A_M u⟩_ℂ`. -/
theorem complexSlabMarkOpL2_matrixElem_reflect (β : ℝ) {w : ℕ} (M : ComplexSlabMark S w)
    (u v : L2Slice S) :
    (complexSlabMarkOpL2 S β (reflectComplexSlabMark S M)).matrixElem u v =
      star ((complexSlabMarkOpL2 S β M).matrixElem v u) := by
  apply Complex.ext
  · change ⟪u, slabMarkOpL2 S β (reflectSlabMark S M.rePart) v⟫ =
      ⟪v, slabMarkOpL2 S β M.rePart u⟫
    rw [real_inner_comm, slabMarkOpL2_adjoint S β M.rePart M.re_gaugeInvariant v u, real_inner_comm]
  · change ⟪u, slabMarkOpL2 S β (negSlabMark S (reflectSlabMark S M.imPart)) v⟫ =
      -⟪v, slabMarkOpL2 S β M.imPart u⟫
    have hneg : ∀ (N : BoundedSlabMark S w) (x y : L2Slice S),
        ⟪x, slabMarkOpL2 S β (negSlabMark S N) y⟫ = -⟪x, slabMarkOpL2 S β N y⟫ := by
      cases w with
      | zero =>
        intro N x y
        have hnegOp : sliceMulOpL2 S (zeroSlabToObs S (negSlabMark S N)) =
            -(sliceMulOpL2 S (zeroSlabToObs S N)) := by
          ext1 z; apply Lp.ext
          rw [FunLike.coe_neg, Pi.neg_apply]
          filter_upwards [sliceMulOpL2_coeFn_ae S (zeroSlabToObs S (negSlabMark S N)) z,
            Lp.coeFn_neg (sliceMulOpL2 S (zeroSlabToObs S N) z),
            sliceMulOpL2_coeFn_ae S (zeroSlabToObs S N) z] with U h1 h2 h3
          rw [h1, h2, Pi.neg_apply, h3]; change -(N.toFun _ _) * z U = -(N.toFun _ _ * z U); ring
        dsimp only [slabMarkOpL2]
        rw [hnegOp, FunLike.coe_neg, Pi.neg_apply, inner_neg_right]
      | succ m =>
        intro N x y
        have hnegOp : slabMarkOpL2 S β (negSlabMark S N) = -(slabMarkOpL2 S β N) := by
          ext1 z; apply Lp.ext
          rw [FunLike.coe_neg, Pi.neg_apply]
          dsimp only [slabMarkOpL2]
          filter_upwards [
            kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernel S β (negSlabMark S N))
              (measurable_slabMarkKernel S β (negSlabMark S N))
              (mul_nonneg (negSlabMark S N).bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
              (slabMarkKernel_abs_le_const S β (negSlabMark S N)) z,
            Lp.coeFn_neg (kernelOp (sliceHaar S) (slabMarkKernel S β N)
              (measurable_slabMarkKernel S β N)
              (mul_nonneg N.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
              (slabMarkKernel_abs_le_const S β N) z),
            kernelOp_coeFn_ae (sliceHaar S) (slabMarkKernel S β N)
              (measurable_slabMarkKernel S β N)
              (mul_nonneg N.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le (m + 1)))
              (slabMarkKernel_abs_le_const S β N) z] with U h1 h2 h3
          rw [h1, h2, Pi.neg_apply, h3, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral,
            ← integral_neg]
          refine integral_congr_ae (Eventually.of_forall fun V => ?_)
          dsimp only
          have hk : slabMarkKernel S β (negSlabMark S N) (U, V) =
              -(slabMarkKernel S β N (U, V)) := by
            unfold slabMarkKernel slabMarkKernelTF negSlabMark
            simp_rw [neg_mul, integral_neg]
          rw [hk]; ring
        rw [hnegOp, FunLike.coe_neg, Pi.neg_apply, inner_neg_right]
    rw [hneg (reflectSlabMark S M.imPart) u v, real_inner_comm,
      slabMarkOpL2_adjoint S β M.imPart M.im_gaugeInvariant v u, real_inner_comm]

end MultiSliceSlabInterface

-- ============================================================================
-- Shared Slab-Data Interface for Native November Observables (`YM.timeAxis = 3`)
-- ============================================================================

section SharedSlabDataInterface

/-- Pullback of a `w`-step slab mark `M` placed on `[a, a + w]` (`a + w < l.val`) along canonical
axis `0` onto November's 4D configuration space `YM.Wilson.Config NovSUtwo l`. -/
def novSlabMark (l : ℕ+) {w : ℕ} (a : ℕ) (ha : a + w < l.val)
    (M : BoundedSlabMark (NovSpatialTorus l) w) (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  M.toFun
    (fun k => novSliceCfg l ⟨a + k.val, by omega⟩ U)
    (fun j => novTemporalSliceCfg l ⟨a + j.val, by omega⟩ U)

/-- Pullback of a `w`-step slab mark `M` placed on `[a, a + w]` (`a + w < l.val`) along native
`YM.timeAxis = 3` (via `permCfgEquiv timeAxisPerm l`). -/
def novTime3SlabMark (l : ℕ+) {w : ℕ} (a : ℕ) (ha : a + w < l.val)
    (M : BoundedSlabMark (NovSpatialTorus l) w) (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  novSlabMark l a ha M (permCfgEquiv timeAxisPerm l U)

/-- Pullback of a `ℂ`-valued `w`-step slab mark placed on `[a, a + w]` along native
`YM.timeAxis = 3`. -/
def novTime3ComplexSlabMark (l : ℕ+) {w : ℕ} (a : ℕ) (ha : a + w < l.val)
    (M : ComplexSlabMark (NovSpatialTorus l) w) (U : YM.Wilson.Config NovSUtwo l) : ℂ :=
  ⟨novTime3SlabMark l a ha M.rePart U, novTime3SlabMark l a ha M.imPart U⟩

/-- **Shared Real Marked-Slab Data Interface** (consumable by downstream one-slab `Family.O`
constructions without duplicating cyclic trace composition): packages a temporal slab width `w`,
a bounded gauge-invariant `w`-step slab mark, and any native `YM.timeAxis = 3` observable `obs`
that agrees pointwise with `novTime3SlabMark` on `[a, a + w]`. -/
structure MarkedSlabData (l : ℕ+) (β : ℝ) where
  width : ℕ
  mark : BoundedSlabMark (NovSpatialTorus l) width
  gaugeInvariant : IsSlabGaugeInvariant (NovSpatialTorus l) mark

/-- Operator associated with `MarkedSlabData`. -/
def MarkedSlabData.op {l : ℕ+} {β : ℝ} (D : MarkedSlabData l β) :
    L2Slice (NovSpatialTorus l) →L[ℝ] L2Slice (NovSpatialTorus l) :=
  slabMarkOpL2 (NovSpatialTorus l) β D.mark

/-- **Shared Complex Marked-Slab Data Interface** (`ℂ`-valued, directly compatible with `Family.O`
insertions `C.O N p v o` of arbitrary engineering grade `d` and temporal slab width `w`). -/
structure ComplexSlabData (l : ℕ+) (β : ℝ) where
  width : ℕ
  mark : ComplexSlabMark (NovSpatialTorus l) width

/-- Complexified `L²` operator associated with `ComplexSlabData`. -/
def ComplexSlabData.op {l : ℕ+} {β : ℝ} (D : ComplexSlabData l β) :
    ComplexL2Op (NovSpatialTorus l) :=
  complexSlabMarkOpL2 (NovSpatialTorus l) β D.mark

/-- Exact 4D gauge invariance of `novSlabMark` under November's `YM.Lattice.gauge`. -/
theorem novSlabMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) {w : ℕ} (a : ℕ) (ha : a + w < l.val)
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
    YM.Lattice.GaugeInvariant (novSlabMark l a ha M) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  intro g U
  unfold novSlabMark
  have h1val : (1 : Fin l.val).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hU : (fun k : Fin (w + 1) => novSliceCfg l ⟨a + k.val, by omega⟩ (YM.Lattice.gauge g U)) =
      fun k => gaugeAct (NovSpatialTorus l) (novSliceGauge l ⟨a + k.val, by omega⟩ g)
        (novSliceCfg l ⟨a + k.val, by omega⟩ U) :=
    funext fun k => novSliceCfg_gauge l hl ⟨a + k.val, by omega⟩ g U
  have hV : (fun j : Fin w => novTemporalSliceCfg l ⟨a + j.val, by omega⟩ (YM.Lattice.gauge g U)) =
      fun j s => novSliceGauge l ⟨a + j.castSucc.val, by omega⟩ g s *
        novTemporalSliceCfg l ⟨a + j.val, by omega⟩ U s *
        (novSliceGauge l ⟨a + j.succ.val, by omega⟩ g s)⁻¹ := by
    funext j s
    rw [novTemporalSliceCfg_gauge l hl ⟨a + j.val, by omega⟩ g U s]
    have hsucc : (⟨a + j.val, by omega⟩ : Fin l.val) + 1 = ⟨a + j.succ.val, by omega⟩ := by
      ext; rw [Fin.val_add, h1val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsucc]; rfl
  rw [hU, hV]
  exact hM (fun k => novSliceGauge l ⟨a + k.val, by omega⟩ g)
    (fun k => novSliceCfg l ⟨a + k.val, by omega⟩ U)
    (fun j => novTemporalSliceCfg l ⟨a + j.val, by omega⟩ U)

/-- Exact 4D gauge invariance of `novTime3SlabMark` on native `YM.timeAxis = 3`. -/
theorem novTime3SlabMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) {w : ℕ} (a : ℕ)
    (ha : a + w < l.val) (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) :
    YM.Lattice.GaugeInvariant (novTime3SlabMark l a ha M) :=
  gaugeInvariant_comp_permCfgEquivG timeAxisPerm l (novSlabMark_gaugeInvariant l hl a ha M hM)

end SharedSlabDataInterface

-- ============================================================================
-- Section 2: General `k`-Slab & Two-Slab Cyclic Wilson Trace Composition
--            with Integrated Polyakov Seam (`P_phys`, `L ≥ 3`, all `β : ℝ`)
-- ============================================================================

section MultiSlabCyclicTrace

variable (S : SpatialSlice)

-- ----------------------------------------------------------------------------
-- Part 2A: Helper Lemmas for `sliceMulOpL2` / `kernelOp` & `Fin (a + b)` Splitting
-- ----------------------------------------------------------------------------

/-- Left composition of a bounded slice multiplication operator with a bounded `kernelOp`. -/
lemma sliceMulOpL2_comp_kernelOp (f : BoundedMeasurableObs (SpatialConfig S))
    {Bf : ℝ} (hBf0 : 0 ≤ Bf) (hBf : ∀ x, |f x| ≤ Bf)
    (K : SpatialConfig S × SpatialConfig S → ℝ) (hKm : Measurable K)
    {MK : ℝ} (hMK0 : 0 ≤ MK) (hKb : ∀ x y, |K (x, y)| ≤ MK) :
    (sliceMulOpL2 S f) ∘L (kernelOp (sliceHaar S) K hKm hMK0 hKb) =
      kernelOp (sliceHaar S) (fun p => f p.1 * K p)
        ((f.measurable'.comp measurable_fst).mul hKm)
        (mul_nonneg hBf0 hMK0)
        (fun x y => by
          dsimp only; rw [abs_mul]
          exact mul_le_mul (hBf x) (hKb x y) (abs_nonneg _) hBf0) := by
  ext1 u
  apply Lp.ext
  have hL := sliceMulOpL2_coeFn_ae S f (kernelOp (sliceHaar S) K hKm hMK0 hKb u)
  have hK := kernelOp_coeFn_ae (sliceHaar S) K hKm hMK0 hKb u
  have hR := kernelOp_coeFn_ae (sliceHaar S) (fun p => f p.1 * K p)
    ((f.measurable'.comp measurable_fst).mul hKm) (mul_nonneg hBf0 hMK0)
    (fun x y => by
      dsimp only; rw [abs_mul]
      exact mul_le_mul (hBf x) (hKb x y) (abs_nonneg _) hBf0) u
  filter_upwards [hL, hK, hR] with x hxL hxK hxR
  change (sliceMulOpL2 S f (kernelOp (sliceHaar S) K hKm hMK0 hKb u)) x = _
  rw [hxL, hxK, hxR, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- Right composition of a bounded `kernelOp` with a bounded slice multiplication operator. -/
lemma kernelOp_comp_sliceMulOpL2 (K : SpatialConfig S × SpatialConfig S → ℝ) (hKm : Measurable K)
    {MK : ℝ} (hMK0 : 0 ≤ MK) (hKb : ∀ x y, |K (x, y)| ≤ MK)
    (f : BoundedMeasurableObs (SpatialConfig S))
    {Bf : ℝ} (hBf0 : 0 ≤ Bf) (hBf : ∀ x, |f x| ≤ Bf) :
    (kernelOp (sliceHaar S) K hKm hMK0 hKb) ∘L (sliceMulOpL2 S f) =
      kernelOp (sliceHaar S) (fun p => K p * f p.2)
        (hKm.mul (f.measurable'.comp measurable_snd))
        (mul_nonneg hMK0 hBf0)
        (fun x y => by
          dsimp only; rw [abs_mul]
          exact mul_le_mul (hKb x y) (hBf y) (abs_nonneg _) hMK0) := by
  ext1 u
  apply Lp.ext
  have hL := kernelOp_coeFn_ae (sliceHaar S) K hKm hMK0 hKb (sliceMulOpL2 S f u)
  have hR := kernelOp_coeFn_ae (sliceHaar S) (fun p => K p * f p.2)
    (hKm.mul (f.measurable'.comp measurable_snd)) (mul_nonneg hMK0 hBf0)
    (fun x y => by
      dsimp only; rw [abs_mul]
      exact mul_le_mul (hKb x y) (hBf y) (abs_nonneg _) hMK0) u
  filter_upwards [hL, hR] with x hxL hxR
  change (kernelOp (sliceHaar S) K hKm hMK0 hKb (sliceMulOpL2 S f u)) x = _
  rw [hxL, hxR, inner_kernelSlice_eq_integral, inner_kernelSlice_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [sliceMulOpL2_coeFn_ae S f u] with y hy
  rw [hy]; ring

/-- Composition of two bounded slice multiplication operators is multiplication by their product. -/
lemma sliceMulOpL2_comp_sliceMulOpL2 (f g : BoundedMeasurableObs (SpatialConfig S)) :
    (sliceMulOpL2 S f) ∘L (sliceMulOpL2 S g) =
      sliceMulOpL2 S ⟨fun x => f x * g x, f.measurable'.mul g.measurable', by
        obtain ⟨Bf, hBf0, hBf⟩ := f.nonneg_bound
        obtain ⟨Bg, _, hBg⟩ := g.nonneg_bound
        exact ⟨Bf * Bg, fun x => by
          rw [abs_mul]; exact mul_le_mul (hBf x) (hBg x) (abs_nonneg _) hBf0⟩⟩ := by
  ext1 u
  apply Lp.ext
  filter_upwards [sliceMulOpL2_coeFn_ae S f (sliceMulOpL2 S g u),
    sliceMulOpL2_coeFn_ae S g u,
    sliceMulOpL2_coeFn_ae S ⟨fun x => f x * g x, _, _⟩ u] with x h1 h2 h3
  change (sliceMulOpL2 S f (sliceMulOpL2 S g u)) x = _
  rw [h1, h2, h3]
  change f x * (g x * u x) = (f x * g x) * u x
  ring

/-- Measure-preserving splitting of `Fin (a + b) → SpatialConfig S` into
`(Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)`. -/
def finAddSplitEquiv (a b : ℕ) :
    (Fin (a + b) → SpatialConfig S) ≃ᵐ
      (Fin a → SpatialConfig S) × (Fin b → SpatialConfig S) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => SpatialConfig S) finSumFinEquiv).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => SpatialConfig S))

lemma measurePreserving_finAddSplitEquiv (a b : ℕ) :
    MeasurePreserving (finAddSplitEquiv S a b)
      (pathHaar S (a + b)) ((pathHaar S a).prod (pathHaar S b)) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => SpatialConfig S) finSumFinEquiv).symm
      (pathHaar S (a + b)) (Measure.pi fun _ : Fin a ⊕ Fin b => sliceHaar S) :=
    (MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (a + b) => sliceHaar S) finSumFinEquiv).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => SpatialConfig S))
      (Measure.pi fun _ : Fin a ⊕ Fin b => sliceHaar S)
      ((pathHaar S a).prod (pathHaar S b)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => sliceHaar S)
  exact h2.comp h1

lemma finAddSplitEquiv_symm_addNat {a b : ℕ}
    (p : (Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)) (j : Fin b) :
    (finAddSplitEquiv S a b).symm p (Fin.natAdd a j) = p.2 j := by
  change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialConfig S)).symm p)
    (finSumFinEquiv (Sum.inr j)) = p.2 j
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

lemma finAddSplitEquiv_symm_castAdd {a b : ℕ}
    (p : (Fin a → SpatialConfig S) × (Fin b → SpatialConfig S)) (i : Fin a) :
    (finAddSplitEquiv S a b).symm p (Fin.castAdd b i) = p.1 i := by
  change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) finSumFinEquiv)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialConfig S)).symm p)
    (finSumFinEquiv (Sum.inl i)) = p.1 i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

-- ----------------------------------------------------------------------------
-- Part 2B: Inductive Ordered Slab Chain `SlabChain` & Width Arithmetic
-- ----------------------------------------------------------------------------

/-- An ordered finite chain of `k ≥ 1` disjoint seam-avoiding multi-slice slabs with intervening
unmarked gaps `gap ≥ 0`. Each slab carries its own temporal width `w` (strictly separate from
engineering field grade `d`) and 4D slab gauge invariance. -/
inductive SlabChain (S : SpatialSlice) : Type
  | single {w : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M) : SlabChain S
  | cons {w : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
      (gap : ℕ) (rest : SlabChain S) : SlabChain S

/-- Number of marked slabs `k ≥ 1` in a `SlabChain`. -/
def SlabChain.slabCount {S : SpatialSlice} : SlabChain S → ℕ
  | .single _ _ => 1
  | .cons _ _ _ rest => 1 + rest.slabCount

/-- Sum of temporal slab widths `∑ w_i` in a `SlabChain`. -/
def SlabChain.widthSum {S : SpatialSlice} : SlabChain S → ℕ
  | @SlabChain.single _ w _ _ => w
  | @SlabChain.cons _ w _ _ _ rest => w + rest.widthSum

/-- Sum of intervening unmarked gaps `∑ Δ_i` in a `SlabChain`. -/
def SlabChain.gapSum {S : SpatialSlice} : SlabChain S → ℕ
  | .single _ _ => 0
  | .cons _ _ gap rest => gap + rest.gapSum

/-- Total temporal span `b_k - a_1` of a `SlabChain`. -/
def SlabChain.span {S : SpatialSlice} : SlabChain S → ℕ
  | @SlabChain.single _ w _ _ => w
  | @SlabChain.cons _ w _ _ gap rest => w + gap + rest.span

/-- **Exact Width & Gap Arithmetic:** `C.span = C.widthSum + C.gapSum`. -/
theorem SlabChain.span_eq_widthSum_add_gapSum {S : SpatialSlice} (C : SlabChain S) :
    C.span = C.widthSum + C.gapSum := by
  induction C with
  | single _ _ => simp [SlabChain.span, SlabChain.widthSum, SlabChain.gapSum]
  | cons _ _ gap rest ih =>
    simp only [SlabChain.span, SlabChain.widthSum, SlabChain.gapSum, ih]
    omega

/-- **Exact Cycle-Length Arithmetic (`∑ w_i + ∑ Δ_i + R_wrap = L`, `1 ≤ R_wrap`):**
for any seam-avoiding placement `a + C.span < L`, the wrap-around length `R_wrap := L - C.span`
satisfies `1 ≤ R_wrap` and `C.widthSum + C.gapSum + R_wrap = L`. -/
theorem SlabChain.total_steps_eq {S : SpatialSlice} (C : SlabChain S) {L a : ℕ}
    (ha : a + C.span < L) :
    1 ≤ L - C.span ∧ C.span + (L - C.span) = L ∧ C.widthSum + C.gapSum + (L - C.span) = L := by
  have hsp := C.span_eq_widthSum_add_gapSum
  omega

/-- Product of uniform bounds `∏ M_i.bound` along a `SlabChain`. -/
def SlabChain.bound {S : SpatialSlice} : SlabChain S → ℝ
  | .single M _ => M.bound
  | .cons M _ _ rest => M.bound * rest.bound

lemma SlabChain.bound_nonneg {S : SpatialSlice} (C : SlabChain S) : 0 ≤ C.bound := by
  induction C with
  | single M _ => exact M.bound_nonneg
  | cons M _ _ rest ih => exact mul_nonneg M.bound_nonneg ih

/-- Evaluate the product of all marks in `C` (at temporal links `V ≡ 1`) on a spatial path
`U : Fin (C.span + 1) → SpatialConfig S`. -/
def SlabChain.evalPath {S : SpatialSlice} :
    (C : SlabChain S) → (Fin (C.span + 1) → SpatialConfig S) → ℝ
  | .single M _, U => M.toFun U (fun _ => 1)
  | @SlabChain.cons _ w M _ gap rest, U =>
      M.toFun (fun k => U ⟨k.val, by simp [SlabChain.span]; omega⟩) (fun _ => 1) *
        rest.evalPath (fun k => U ⟨w + gap + k.val, by simp [SlabChain.span]; omega⟩)

lemma SlabChain.measurable_evalPath {S : SpatialSlice} (C : SlabChain S) :
    Measurable C.evalPath := by
  induction C with
  | single M _ =>
    exact M.measurable'.comp (measurable_id.prodMk measurable_const)
  | @cons w M _ gap rest ih =>
    have h1 : Measurable (fun U : Fin (w + gap + rest.span + 1) → SpatialConfig S =>
        M.toFun (fun k : Fin (w + 1) => U ⟨k.val, by omega⟩) (fun _ => 1)) :=
      M.measurable'.comp
        ((measurable_pi_lambda _ fun k => measurable_pi_apply (⟨k.val, by omega⟩ : Fin _)).prodMk
          measurable_const)
    have h2 : Measurable (fun U : Fin (w + gap + rest.span + 1) → SpatialConfig S =>
        rest.evalPath (fun k : Fin (rest.span + 1) => U ⟨w + gap + k.val, by omega⟩)) :=
      ih.comp (measurable_pi_lambda _ fun k =>
        measurable_pi_apply (⟨w + gap + k.val, by omega⟩ : Fin _))
    exact h1.mul h2

lemma SlabChain.abs_evalPath_le {S : SpatialSlice} (C : SlabChain S)
    (U : Fin (C.span + 1) → SpatialConfig S) :
    |C.evalPath U| ≤ C.bound := by
  induction C with
  | single M _ => exact M.abs_le _ _
  | @cons w M _ gap rest ih =>
    dsimp only [SlabChain.evalPath, SlabChain.bound]
    rw [abs_mul]
    exact mul_le_mul (M.abs_le _ _) (ih _) (abs_nonneg _) M.bound_nonneg

/-- Temporal-gauge `L²` operator composition along a `SlabChain`:
`A_1^{TF} ∘ T^{Δ_1} ∘ A_2^{TF} ∘ ... ∘ A_k^{TF}`. -/
def SlabChain.opTF {S : SpatialSlice} (β : ℝ) : SlabChain S → (L2Slice S →L[ℝ] L2Slice S)
  | .single M _ => slabMarkOpTF S β M
  | .cons M _ gap rest => slabMarkOpTF S β M ∘L ((transferOpL2 S β) ^ gap) ∘L rest.opTF β

/-- Physical gauge-averaged `L²` operator composition along a `SlabChain`:
`A_1 ∘ T^{Δ_1} ∘ A_2 ∘ ... ∘ A_k`. -/
def SlabChain.opL2 {S : SpatialSlice} (β : ℝ) : SlabChain S → (L2Slice S →L[ℝ] L2Slice S)
  | .single M _ => slabMarkOpL2 S β M
  | .cons M _ gap rest => slabMarkOpL2 S β M ∘L ((transferOpL2 S β) ^ gap) ∘L rest.opL2 β

private lemma gaugeProjL2_comp_transferOpL2_pow_comm (β : ℝ) (n : ℕ) :
    gaugeProjL2 S ∘L ((transferOpL2 S β) ^ n) = ((transferOpL2 S β) ^ n) ∘L gaugeProjL2 S := by
  cases n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ m => exact (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders S β (m + 1) (Nat.succ_pos m)).1

/-- `P_phys` commutes with `C.opTF β` for every `SlabChain C`. -/
theorem SlabChain.gaugeProjL2_comp_opTF {S : SpatialSlice} (β : ℝ) (C : SlabChain S) :
    gaugeProjL2 S ∘L C.opTF β = C.opTF β ∘L gaugeProjL2 S := by
  induction C with
  | single M hM => exact gaugeProjL2_comp_slabMarkOpTF S β M hM
  | cons M hM gap rest ih =>
    ext1 u
    change gaugeProjL2 S (slabMarkOpTF S β M (((transferOpL2 S β) ^ gap) (rest.opTF β u))) =
      slabMarkOpTF S β M (((transferOpL2 S β) ^ gap) (rest.opTF β (gaugeProjL2 S u)))
    have h1 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpTF S β M hM)
      (((transferOpL2 S β) ^ gap) (rest.opTF β u))
    have h2 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_transferOpL2_pow_comm S β gap)
      (rest.opTF β u)
    have h3 := ContinuousLinearMap.ext_iff.mp ih u
    dsimp only [ContinuousLinearMap.comp_apply] at h1 h2 h3
    rw [h1, h2, h3]

/-- Inside the gauge-projected trace, `P_phys ∘ C.opTF β = P_phys ∘ C.opL2 β`. -/
theorem SlabChain.gaugeProjL2_comp_opTF_eq_opL2 {S : SpatialSlice} (β : ℝ) (C : SlabChain S) :
    gaugeProjL2 S ∘L C.opTF β = gaugeProjL2 S ∘L C.opL2 β := by
  have hsingle : ∀ {w : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M) (v : L2Slice S),
      gaugeProjL2 S (slabMarkOpTF S β M v) = gaugeProjL2 S (slabMarkOpL2 S β M v) := by
    intro w M hM v
    cases w with
    | zero => rfl
    | succ m =>
      have h1 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpTF S β M hM) v
      have h2 := ContinuousLinearMap.ext_iff.mp (slabMarkOpTF_comp_gaugeProjL2 S β M) v
      have h3 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpL2_succ S β M hM) v
      dsimp only [ContinuousLinearMap.comp_apply] at h1 h2 h3
      rw [h1, h2, h3]
  induction C with
  | single M hM => ext1 u; exact hsingle M hM u
  | cons M hM gap rest ih =>
    ext1 u
    change gaugeProjL2 S (slabMarkOpTF S β M (((transferOpL2 S β) ^ gap) (rest.opTF β u))) =
      gaugeProjL2 S (slabMarkOpL2 S β M (((transferOpL2 S β) ^ gap) (rest.opL2 β u)))
    rw [hsingle M hM]
    have h1 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpL2 S β M hM)
      (((transferOpL2 S β) ^ gap) (rest.opTF β u))
    have h1' := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_slabMarkOpL2 S β M hM)
      (((transferOpL2 S β) ^ gap) (rest.opL2 β u))
    have h2 := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_transferOpL2_pow_comm S β gap)
      (rest.opTF β u)
    have h2' := ContinuousLinearMap.ext_iff.mp (gaugeProjL2_comp_transferOpL2_pow_comm S β gap)
      (rest.opL2 β u)
    have h3 := ContinuousLinearMap.ext_iff.mp ih u
    dsimp only [ContinuousLinearMap.comp_apply] at h1 h1' h2 h2' h3
    rw [h1, h1', h2, h2', h3]

-- ----------------------------------------------------------------------------
-- Part 2C: Open-Chain Fubini Kernel Collapse (`SlabChain.opTF_eq_kernelOp`)
-- ----------------------------------------------------------------------------

/-- Zero-span (`C.span = 0`) single-slice observable extracted from a `SlabChain`. -/
def SlabChain.zeroObs {S : SpatialSlice} (C : SlabChain S) (_h0 : C.span = 0) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun x := C.evalPath (fun _ => x)
  measurable' := C.measurable_evalPath.comp (measurable_pi_lambda _ fun _ => measurable_id)
  bounded' := ⟨C.bound, fun _ => C.abs_evalPath_le _⟩

/-- Positive-span (`1 ≤ C.span`) open-chain temporal-gauge integral kernel: integrates
`C.evalPath` against the `C.span` transfer kernels over the `C.span - 1` interior spatial slices. -/
def SlabChain.kernelTF {S : SpatialSlice} (β : ℝ) (C : SlabChain S) (hspan : 1 ≤ C.span)
    (p : SpatialConfig S × SpatialConfig S) : ℝ :=
  ∫ U_int : Fin (C.span - 1) → SpatialConfig S,
    C.evalPath (slabSlices S p.1 U_int p.2 ∘ finCongr (by omega : C.span + 1 = (C.span - 1) + 2)) *
      slabPathWeight S β (C.span - 1) p.1 U_int p.2
    ∂(pathHaar S (C.span - 1))

lemma SlabChain.measurable_kernelTF {S : SpatialSlice} (β : ℝ) (C : SlabChain S)
    (hspan : 1 ≤ C.span) : Measurable (C.kernelTF β hspan) := by
  unfold SlabChain.kernelTF
  have heq : (C.span - 1) + 2 = C.span + 1 := by omega
  have h1 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) ×
        (Fin (C.span - 1) → SpatialConfig S) =>
      C.evalPath (slabSlices S q.1.1 q.2 q.1.2 ∘ finCongr heq.symm)) :=
    C.measurable_evalPath.comp
      (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply (finCongr heq.symm k)).comp (measurable_slabSlices S (C.span - 1)))
  have hm := h1.mul (measurable_slabPathWeight S β (C.span - 1))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma SlabChain.kernelTF_abs_le {S : SpatialSlice} (β : ℝ) (C : SlabChain S)
    (hspan : 1 ≤ C.span) (x y : SpatialConfig S) :
    |C.kernelTF β hspan (x, y)| ≤ C.bound * (kernelCMax S |β|) ^ C.span := by
  unfold SlabChain.kernelTF
  have heq : (C.span - 1) + 2 = C.span + 1 := by omega
  have hm1 : Measurable (fun U_int : Fin (C.span - 1) → SpatialConfig S =>
      C.evalPath (slabSlices S x U_int y ∘ finCongr heq.symm)) :=
    C.measurable_evalPath.comp
      (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply (finCongr heq.symm k)).comp (measurable_slabSlices_int S x y))
  have hmW := measurable_slabPathWeight_int S β (m := C.span - 1) x y
  have hpow : (kernelCMax S |β|) ^ ((C.span - 1) + 1) = (kernelCMax S |β|) ^ C.span := by
    congr 1; omega
  have hint : Integrable (fun U_int : Fin (C.span - 1) → SpatialConfig S =>
      |C.evalPath (slabSlices S x U_int y ∘ finCongr heq.symm) *
        slabPathWeight S β (C.span - 1) x U_int y|) (pathHaar S (C.span - 1)) := by
    refine Integrable.of_bound (hm1.mul hmW).abs.aestronglyMeasurable
      (C.bound * (kernelCMax S |β|) ^ C.span) (Eventually.of_forall fun U_int => ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (slabPathWeight_pos S β _ x U_int y)]
    exact mul_le_mul (C.abs_evalPath_le _)
      ((slabPathWeight_le S β _ x U_int y).trans_eq hpow)
      (slabPathWeight_pos S β _ x U_int y).le C.bound_nonneg
  calc |∫ U_int, C.evalPath (slabSlices S x U_int y ∘ finCongr heq.symm) *
          slabPathWeight S β (C.span - 1) x U_int y ∂(pathHaar S (C.span - 1))|
      ≤ ∫ U_int, |C.evalPath (slabSlices S x U_int y ∘ finCongr heq.symm) *
          slabPathWeight S β (C.span - 1) x U_int y| ∂(pathHaar S (C.span - 1)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _U_int, (C.bound * (kernelCMax S |β|) ^ C.span) ∂(pathHaar S (C.span - 1)) :=
        integral_mono hint (integrable_const _) fun U_int => by
          rw [abs_mul, abs_of_pos (slabPathWeight_pos S β _ x U_int y)]
          exact mul_le_mul (C.abs_evalPath_le _)
            ((slabPathWeight_le S β _ x U_int y).trans_eq hpow)
            (slabPathWeight_pos S β _ x U_int y).le C.bound_nonneg
    _ = C.bound * (kernelCMax S |β|) ^ C.span := by rw [integral_const, probReal_univ, one_smul]

/-- Helper: splitting `m₁ + 1 + m₂` interior slices at the junction slice `z` factors
`slabPathWeight S β (m₁ + 1 + m₂) x U_int y` into
`slabPathWeight S β m₁ x U₁ z * slabPathWeight S β m₂ z U₂ y`. -/
private lemma slabPathWeight_split (β : ℝ) (m₁ m₂ : ℕ)
    (x y : SpatialConfig S) (U₁ : Fin m₁ → SpatialConfig S) (z : SpatialConfig S)
    (U₂ : Fin m₂ → SpatialConfig S) :
    let U_int : Fin (m₁ + (m₂ + 1)) → SpatialConfig S :=
      (finAddSplitEquiv S m₁ (m₂ + 1)).symm (U₁, Fin.cons z U₂)
    slabPathWeight S β (m₁ + (m₂ + 1)) x U_int y =
      slabPathWeight S β m₁ x U₁ z * slabPathWeight S β m₂ z U₂ y := by
  intro U_int
  rw [slabPathWeight_eq_prod, slabPathWeight_eq_prod, slabPathWeight_eq_prod]
  have hcast : m₁ + (m₂ + 1) + 1 = (m₁ + 1) + (m₂ + 1) := by omega
  let e : Fin ((m₁ + 1) + (m₂ + 1)) ≃ Fin (m₁ + (m₂ + 1) + 1) := finCongr hcast.symm
  rw [← Equiv.prod_comp e]
  rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  have hU_left : ∀ k : Fin (m₁ + 2),
      slabSlices S x U_int y ⟨k.val, by omega⟩ = slabSlices S x U₁ z k := by
    intro k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hidx : (⟨(Fin.last (m₁ + 1)).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
          (Fin.natAdd m₁ (0 : Fin (m₂ + 1))).succ.castSucc := by ext; simp
      rw [hidx, slabSlices_interior, slabSlices_last]
      dsimp only [U_int]
      rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_zero]
    · refine Fin.cases ?_ (fun j => ?_) k'
      · have hidx : (⟨((0 : Fin (m₁ + 1)).castSucc).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) = 0 := by
          ext; simp
        have h0 : (0 : Fin (m₁ + 1)).castSucc = 0 := rfl
        rw [hidx, h0, slabSlices_zero, slabSlices_zero]
      · have hidx : (⟨j.succ.castSucc.val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
            (Fin.castAdd (m₂ + 1) j).succ.castSucc := by ext; simp
        rw [hidx, slabSlices_interior, slabSlices_interior]
        dsimp only [U_int]
        rw [finAddSplitEquiv_symm_castAdd]
  have hU_right : ∀ k : Fin (m₂ + 2),
      slabSlices S x U_int y ⟨m₁ + 1 + k.val, by omega⟩ = slabSlices S z U₂ y k := by
    intro k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · have hidx : (⟨m₁ + 1 + (Fin.last (m₂ + 1)).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
          Fin.last (m₁ + (m₂ + 1) + 1) := by ext; simp; omega
      rw [hidx, slabSlices_last, slabSlices_last]
    · refine Fin.cases ?_ (fun j => ?_) k'
      · have hidx : (⟨m₁ + 1 + ((0 : Fin (m₂ + 1)).castSucc).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
            (Fin.natAdd m₁ (0 : Fin (m₂ + 1))).succ.castSucc := by ext; simp
        have h0 : (0 : Fin (m₂ + 1)).castSucc = 0 := rfl
        rw [hidx, h0, slabSlices_interior, slabSlices_zero]
        dsimp only [U_int]
        rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_zero]
      · have hidx : (⟨m₁ + 1 + j.succ.castSucc.val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
            (Fin.natAdd m₁ j.succ).succ.castSucc := by ext; simp; omega
        rw [hidx, slabSlices_interior, slabSlices_interior]
        dsimp only [U_int]
        rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_succ]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · have h1 : (e (finSumFinEquiv (Sum.inl j))).castSucc = ⟨j.castSucc.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]
    have h2 : (e (finSumFinEquiv (Sum.inl j))).succ = ⟨j.succ.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]
    rw [h1, h2, hU_left j.castSucc, hU_left j.succ]
  · have h1 : (e (finSumFinEquiv (Sum.inr j))).castSucc = ⟨m₁ + 1 + j.castSucc.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]
    have h2 : (e (finSumFinEquiv (Sum.inr j))).succ = ⟨m₁ + 1 + j.succ.val, by omega⟩ := by
      ext; simp [e, finSumFinEquiv]; omega
    rw [h1, h2, hU_right j.castSucc, hU_right j.succ]

/-- Helper: general path-integral Fubini convolution identity across a junction slice `z`. -/
private lemma integral_slabPathWeight_split (β : ℝ) (m₁ m₂ : ℕ)
    (F₁ : (Fin (m₁ + 2) → SpatialConfig S) → ℝ) (hF₁m : Measurable F₁)
    {B₁ : ℝ} (hB₁0 : 0 ≤ B₁) (hF₁b : ∀ U, |F₁ U| ≤ B₁)
    (F₂ : (Fin (m₂ + 2) → SpatialConfig S) → ℝ) (hF₂m : Measurable F₂)
    {B₂ : ℝ} (hB₂0 : 0 ≤ B₂) (hF₂b : ∀ U, |F₂ U| ≤ B₂)
    (x y : SpatialConfig S) :
    (∫ U_int : Fin (m₁ + (m₂ + 1)) → SpatialConfig S,
      F₁ (fun k => slabSlices S x U_int y ⟨k.val, by omega⟩) *
      F₂ (fun k => slabSlices S x U_int y ⟨m₁ + 1 + k.val, by omega⟩) *
      slabPathWeight S β (m₁ + (m₂ + 1)) x U_int y
      ∂(pathHaar S (m₁ + (m₂ + 1)))) =
    ∫ z : SpatialConfig S,
      (∫ U₁ : Fin m₁ → SpatialConfig S,
        F₁ (slabSlices S x U₁ z) * slabPathWeight S β m₁ x U₁ z ∂(pathHaar S m₁)) *
      (∫ U₂ : Fin m₂ → SpatialConfig S,
        F₂ (slabSlices S z U₂ y) * slabPathWeight S β m₂ z U₂ y ∂(pathHaar S m₂))
      ∂(sliceHaar S) := by
  let eSplit : (Fin (m₁ + (m₂ + 1)) → SpatialConfig S) ≃ᵐ
      (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) :=
    (finAddSplitEquiv S m₁ (m₂ + 1)).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0))
  have hmp : MeasurePreserving eSplit (pathHaar S (m₁ + (m₂ + 1)))
      ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂))) :=
    ((MeasurePreserving.id _).prod
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m₂ + 1) => sliceHaar S) 0)).comp
      (measurePreserving_finAddSplitEquiv S m₁ (m₂ + 1))
  let G : (Fin (m₁ + (m₂ + 1)) → SpatialConfig S) → ℝ := fun U_int =>
    F₁ (fun k => slabSlices S x U_int y ⟨k.val, by omega⟩) *
    F₂ (fun k => slabSlices S x U_int y ⟨m₁ + 1 + k.val, by omega⟩) *
    slabPathWeight S β (m₁ + (m₂ + 1)) x U_int y
  have hGm : Measurable G := by
    have hm1 : Measurable (fun U_int : Fin (m₁ + (m₂ + 1)) → SpatialConfig S =>
        F₁ (fun k : Fin (m₁ + 2) => slabSlices S x U_int y ⟨k.val, by omega⟩)) :=
      hF₁m.comp (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply (⟨k.val, by omega⟩ : Fin _)).comp (measurable_slabSlices_int S x y))
    have hm2 : Measurable (fun U_int : Fin (m₁ + (m₂ + 1)) → SpatialConfig S =>
        F₂ (fun k : Fin (m₂ + 2) => slabSlices S x U_int y ⟨m₁ + 1 + k.val, by omega⟩)) :=
      hF₂m.comp (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply (⟨m₁ + 1 + k.val, by omega⟩ : Fin _)).comp
          (measurable_slabSlices_int S x y))
    exact (hm1.mul hm2).mul (measurable_slabPathWeight_int S β x y)
  have hmap := integral_map
    (μ := (pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂)))
    (f := G) (φ := eSplit.symm) hmp.symm.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [hmp.symm.map_eq] at hmap
  change ∫ U_int, G U_int ∂(pathHaar S (m₁ + (m₂ + 1))) = _
  rw [hmap]
  have hpt : ∀ p : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)),
      G (eSplit.symm p) =
        (F₁ (slabSlices S x p.1 p.2.1) * slabPathWeight S β m₁ x p.1 p.2.1) *
        (F₂ (slabSlices S p.2.1 p.2.2 y) * slabPathWeight S β m₂ p.2.1 p.2.2 y) := by
    rintro ⟨U₁, z, U₂⟩
    have hsymm : eSplit.symm (U₁, z, U₂) =
        (finAddSplitEquiv S m₁ (m₂ + 1)).symm (U₁, Fin.cons z U₂) := by
      change (finAddSplitEquiv S m₁ (m₂ + 1)).symm
        (U₁, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0).symm (z, U₂)) = _
      congr 1; exact Prod.ext rfl (piFinSuccAbove_zero_symm_eq_cons (z, U₂))
    dsimp only [G]
    rw [hsymm, slabPathWeight_split S β m₁ m₂ x y U₁ z U₂]
    have hL : (fun k : Fin (m₁ + 2) =>
        slabSlices S x ((finAddSplitEquiv S m₁ (m₂ + 1)).symm (U₁, Fin.cons z U₂)) y ⟨k.val, by omega⟩) =
        slabSlices S x U₁ z := by
      funext k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hidx : (⟨(Fin.last (m₁ + 1)).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
            (Fin.natAdd m₁ (0 : Fin (m₂ + 1))).succ.castSucc := by ext; simp
        rw [hidx, slabSlices_interior, slabSlices_last, finAddSplitEquiv_symm_addNat]
        simp only [Fin.cons_zero]
      · refine Fin.cases ?_ (fun j => ?_) k'
        · have hidx : (⟨((0 : Fin (m₁ + 1)).castSucc).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) = 0 := by
            ext; simp
          have h0 : (0 : Fin (m₁ + 1)).castSucc = 0 := rfl
          rw [hidx, h0, slabSlices_zero, slabSlices_zero]
        · have hidx : (⟨j.succ.castSucc.val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
              (Fin.castAdd (m₂ + 1) j).succ.castSucc := by ext; simp
          rw [hidx, slabSlices_interior, slabSlices_interior, finAddSplitEquiv_symm_castAdd]
    have hR : (fun k : Fin (m₂ + 2) =>
        slabSlices S x ((finAddSplitEquiv S m₁ (m₂ + 1)).symm (U₁, Fin.cons z U₂)) y
          ⟨m₁ + 1 + k.val, by omega⟩) =
        slabSlices S z U₂ y := by
      funext k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hidx : (⟨m₁ + 1 + (Fin.last (m₂ + 1)).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
            Fin.last (m₁ + (m₂ + 1) + 1) := by ext; simp; omega
        rw [hidx, slabSlices_last, slabSlices_last]
      · refine Fin.cases ?_ (fun j => ?_) k'
        · have hidx : (⟨m₁ + 1 + ((0 : Fin (m₂ + 1)).castSucc).val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
              (Fin.natAdd m₁ (0 : Fin (m₂ + 1))).succ.castSucc := by ext; simp
          have h0 : (0 : Fin (m₂ + 1)).castSucc = 0 := rfl
          rw [hidx, h0, slabSlices_interior, slabSlices_zero, finAddSplitEquiv_symm_addNat]
          simp only [Fin.cons_zero]
        · have hidx : (⟨m₁ + 1 + j.succ.castSucc.val, by omega⟩ : Fin (m₁ + (m₂ + 1) + 2)) =
              (Fin.natAdd m₁ j.succ).succ.castSucc := by ext; simp; omega
          rw [hidx, slabSlices_interior, slabSlices_interior, finAddSplitEquiv_symm_addNat]
          simp only [Fin.cons_succ]
    rw [hL, hR]; ring
  simp_rw [hpt]
  have hint_all : Integrable (fun p : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
      (F₁ (slabSlices S x p.1 p.2.1) * slabPathWeight S β m₁ x p.1 p.2.1) *
      (F₂ (slabSlices S p.2.1 p.2.2 y) * slabPathWeight S β m₂ p.2.1 p.2.2 y))
      ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂))) := by
    have hcomp_m : Measurable (fun p : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        G (eSplit.symm p)) := hGm.comp eSplit.symm.measurable
    have hm_eq : (fun p : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        (F₁ (slabSlices S x p.1 p.2.1) * slabPathWeight S β m₁ x p.1 p.2.1) *
        (F₂ (slabSlices S p.2.1 p.2.2 y) * slabPathWeight S β m₂ p.2.1 p.2.2 y)) =
        fun p => G (eSplit.symm p) := funext fun p => (hpt p).symm
    rw [hm_eq]
    refine Integrable.of_bound hcomp_m.aestronglyMeasurable
      (B₁ * B₂ * (kernelCMax S |β|) ^ (m₁ + (m₂ + 1) + 1)) (Eventually.of_forall fun p => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (slabPathWeight_pos S β _ _ _ _)]
    exact mul_le_mul
      (mul_le_mul (hF₁b _) (hF₂b _) (abs_nonneg _) hB₁0)
      (slabPathWeight_le S β _ _ _ _)
      (slabPathWeight_pos S β _ _ _ _).le (mul_nonneg hB₁0 hB₂0)
  rw [integral_prod_symm _ hint_all]
  have hint_zU₂ : Integrable (fun q : SpatialConfig S × (Fin m₂ → SpatialConfig S) =>
      ∫ U₁ : Fin m₁ → SpatialConfig S,
        (F₁ (slabSlices S x U₁ q.1) * slabPathWeight S β m₁ x U₁ q.1) *
        (F₂ (slabSlices S q.1 q.2 y) * slabPathWeight S β m₂ q.1 q.2 y) ∂(pathHaar S m₁))
      ((sliceHaar S).prod (pathHaar S m₂)) := hint_all.integral_prod_right
  rw [integral_prod _ hint_zU₂]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp_rw [integral_mul_const]
  rw [integral_const_mul]

/-- **Open-Chain Fubini Kernel Representation (`SlabChain.opTF`):**
- If `C.span = 0`, `C.opTF β = sliceMulOpL2 S (C.zeroObs h0)`.
- If `1 ≤ C.span`, `C.opTF β = kernelOp (sliceHaar S) (C.kernelTF β hspan) ...`. -/
theorem SlabChain.opTF_eq_zeroObs {S : SpatialSlice} (β : ℝ) (C : SlabChain S) (h0 : C.span = 0) :
    C.opTF β = sliceMulOpL2 S (C.zeroObs h0) := by
  induction C with
  | @single w M hM =>
    have hw : w = 0 := h0
    subst hw
    dsimp only [SlabChain.opTF, slabMarkOpTF]
    congr 1
    ext x
    change M.toFun (fun _ => x) Fin.elim0 = M.toFun (fun _ => x) (fun _ => 1)
    congr 1; funext j; exact Fin.elim0 j
  | @cons w M hM gap rest ih =>
    have hw : w = 0 := by simp [SlabChain.span] at h0; omega
    have hgap : gap = 0 := by simp [SlabChain.span] at h0; omega
    have hrest : rest.span = 0 := by simp [SlabChain.span] at h0; omega
    subst hw; subst hgap
    simp only [SlabChain.opTF, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ih hrest]
    dsimp only [slabMarkOpTF]
    rw [sliceMulOpL2_comp_sliceMulOpL2]
    congr 1
    ext x
    change M.toFun (fun _ => x) Fin.elim0 * rest.evalPath (fun _ => x) =
      M.toFun (fun _ => x) (fun _ => 1) * rest.evalPath (fun _ => x)
    congr 1; congr 1; funext j; exact Fin.elim0 j

private lemma slabSlices_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (x y : SpatialConfig S)
    (U : Fin m₁ → SpatialConfig S) (k : Fin (m₂ + 2)) :
    slabSlices S x (fun j : Fin m₂ => U (j.cast h.symm)) y k =
      slabSlices S x U y (k.cast (by omega)) := by
  subst h; rfl

private lemma slabPathWeight_cast (β : ℝ) {m₁ m₂ : ℕ} (h : m₁ = m₂) (x y : SpatialConfig S)
    (U : Fin m₁ → SpatialConfig S) :
    slabPathWeight S β m₂ x (fun j : Fin m₂ => U (j.cast h.symm)) y =
      slabPathWeight S β m₁ x U y := by
  subst h; rfl

private lemma integral_pathHaar_congr_eq {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (f₁ : (Fin m₁ → SpatialConfig S) → ℝ) (f₂ : (Fin m₂ → SpatialConfig S) → ℝ)
    (hf : ∀ U : Fin m₁ → SpatialConfig S, f₁ U = f₂ (fun j => U (j.cast h.symm))) :
    ∫ U, f₁ U ∂(pathHaar S m₁) = ∫ U, f₂ U ∂(pathHaar S m₂) := by
  subst h
  exact integral_congr_ae (Eventually.of_forall fun U => hf U)

theorem SlabChain.opTF_eq_kernelOp {S : SpatialSlice} (β : ℝ) (C : SlabChain S)
    (hspan : 1 ≤ C.span) :
    C.opTF β =
      kernelOp (sliceHaar S) (C.kernelTF β hspan)
        (C.measurable_kernelTF β hspan)
        (mul_nonneg C.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le C.span))
        (C.kernelTF_abs_le β hspan) := by
  induction C with
  | @single w M hM =>
    cases w with
    | zero => simp [SlabChain.span] at hspan
    | succ m =>
      dsimp only [SlabChain.opTF, slabMarkOpTF]
      have hker : (SlabChain.single M hM).kernelTF β hspan = slabMarkKernelTF S β M := by
        funext ⟨x, y⟩
        unfold SlabChain.kernelTF slabMarkKernelTF
        exact integral_congr_ae (Eventually.of_forall fun _ => rfl)
      congr 1
  | @cons w M hM gap rest ih =>
    simp only [SlabChain.opTF]
    by_cases hrest : 1 ≤ rest.span
    · rw [ih hrest]
      by_cases hgap : 1 ≤ gap
      · rw [transferOpL2_pow_eq_iterKernel S β gap hgap, kernelOp_comp_kernelOp]
        cases w with
        | zero =>
          dsimp only [slabMarkOpTF]
          rw [sliceMulOpL2_comp_kernelOp S (zeroSlabToObs S M) M.bound_nonneg (fun _ => M.abs_le _ _)]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF, Function.uncurry]
            have hF1 : ∀ z : SpatialConfig S,
                iterKernel S β gap x z =
                  ∫ U₁ : Fin (gap - 1) → SpatialConfig S,
                    (1 : ℝ) * slabPathWeight S β (gap - 1) x U₁ z ∂(pathHaar S (gap - 1)) := fun z => by
              simp_rw [one_mul]
              have := (integral_slabPathWeight_eq_iterKernel S β (gap - 1) x z).symm
              rwa [show gap - 1 + 1 = gap by omega] at this
            simp_rw [hF1]
            rw [← integral_slabPathWeight_split S β (gap - 1) (rest.span - 1)
              (fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ => by norm_num)
              (fun U => rest.evalPath (U ∘ finCongr (by omega)))
              (rest.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _))
              rest.bound_nonneg (fun _ => rest.abs_evalPath_le _) x y,
              ← integral_const_mul]
            refine integral_pathHaar_congr_eq S
              (by simp [SlabChain.span]; omega : (gap - 1) + ((rest.span - 1) + 1) = (SlabChain.cons M hM gap rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have h0 : zeroSlabToObs S M x =
                M.toFun (fun k : Fin 1 =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                    ⟨k.val, by simp [SlabChain.span]⟩)
                  (fun _ => 1) := by
              change M.toFun (fun _ => x) Fin.elim0 = _
              congr 1
              · funext k; have hk : k = 0 := Fin.ext (by omega); subst hk
                change x = slabSlices S x _ y 0; rw [slabSlices_zero]
              · funext j; exact Fin.elim0 j
            have hrest_arg :
                ((fun k : Fin (rest.span - 1 + 2) => slabSlices S x U_int y ⟨gap - 1 + 1 + k.val, by omega⟩) ∘
                  finCongr (by omega : rest.span + 1 = rest.span - 1 + 2)) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                  ⟨0 + gap + k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              congr 1; ext; dsimp; omega
            rw [h0, hrest_arg]; ring
          · simp [SlabChain.bound, SlabChain.span, pow_add]; ring
        | succ m =>
          dsimp only [slabMarkOpTF]
          rw [kernelOp_comp_kernelOp]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [Function.uncurry]
            have hF2 : ∀ z : SpatialConfig S,
                (∫ w_sl : SpatialConfig S,
                  iterKernel S β gap z w_sl * rest.kernelTF β hrest (w_sl, y) ∂(sliceHaar S)) =
                ∫ U₂ : Fin ((gap - 1) + ((rest.span - 1) + 1)) → SpatialConfig S,
                  rest.evalPath ((fun k : Fin (rest.span - 1 + 2) => slabSlices S z U₂ y ⟨gap - 1 + 1 + k.val, by omega⟩) ∘ finCongr (by omega)) *
                    slabPathWeight S β ((gap - 1) + ((rest.span - 1) + 1)) z U₂ y
                  ∂(pathHaar S ((gap - 1) + ((rest.span - 1) + 1))) := by
              intro z
              have h1 : ∀ w_sl : SpatialConfig S,
                  iterKernel S β gap z w_sl =
                    ∫ Ua : Fin (gap - 1) → SpatialConfig S,
                      (1 : ℝ) * slabPathWeight S β (gap - 1) z Ua w_sl ∂(pathHaar S (gap - 1)) := fun w_sl => by
                simp_rw [one_mul]
                have := (integral_slabPathWeight_eq_iterKernel S β (gap - 1) z w_sl).symm
                rwa [show gap - 1 + 1 = gap by omega] at this
              simp_rw [h1]
              have hsp := (integral_slabPathWeight_split S β (gap - 1) (rest.span - 1)
                (fun _ => (1 : ℝ)) measurable_const zero_le_one (fun _ => by norm_num)
                (fun U => rest.evalPath (U ∘ finCongr (by omega)))
                (rest.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _))
                rest.bound_nonneg (fun _ => rest.abs_evalPath_le _) z y).symm
              simpa only [SlabChain.kernelTF, one_mul] using hsp
            simp_rw [hF2]
            dsimp only [SlabChain.kernelTF]
            unfold slabMarkKernelTF
            rw [← integral_slabPathWeight_split S β m ((gap - 1) + ((rest.span - 1) + 1))
              (fun U => M.toFun U (fun _ => 1))
              (M.measurable'.comp (measurable_id.prodMk measurable_const))
              M.bound_nonneg (fun _ => M.abs_le _ _)
              (fun U => rest.evalPath ((fun k : Fin (rest.span - 1 + 2) => U ⟨gap - 1 + 1 + k.val, by omega⟩) ∘ finCongr (by omega)))
              (rest.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _))
              rest.bound_nonneg (fun _ => rest.abs_evalPath_le _) x y]
            refine integral_pathHaar_congr_eq S
              (by simp [SlabChain.span]; omega : m + (((gap - 1) + ((rest.span - 1) + 1)) + 1) = (SlabChain.cons M hM gap rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have hM_arg : (fun k : Fin (m + 2) => slabSlices S x U_int y ⟨k.val, by omega⟩) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                  ⟨k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              rfl
            have hrest_arg :
                ((fun k : Fin (rest.span - 1 + 2) =>
                  slabSlices S x U_int y ⟨m + 1 + (gap - 1 + 1 + k.val), by omega⟩) ∘
                    finCongr (by omega : rest.span + 1 = rest.span - 1 + 2)) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                  ⟨m + 1 + gap + k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              congr 1; ext; dsimp; omega
            rw [hM_arg, hrest_arg]
          · simp [SlabChain.bound, SlabChain.span, pow_add]; ring
      · have hgap0 : gap = 0 := by omega
        subst hgap0
        simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        cases w with
        | zero =>
          dsimp only [slabMarkOpTF]
          rw [sliceMulOpL2_comp_kernelOp S (zeroSlabToObs S M) M.bound_nonneg (fun _ => M.abs_le _ _)]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF]
            rw [← integral_const_mul]
            refine integral_pathHaar_congr_eq S (by simp [SlabChain.span] : rest.span - 1 = (SlabChain.cons M hM 0 rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span])]
            have h0 : zeroSlabToObs S M x =
                M.toFun (fun k : Fin 1 =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                    ⟨k.val, by simp [SlabChain.span]⟩)
                  (fun _ => 1) := by
              change M.toFun (fun _ => x) Fin.elim0 = _
              congr 1
              · funext k; have hk : k = 0 := Fin.ext (by omega); subst hk
                change x = slabSlices S x _ y 0; rw [slabSlices_zero]
              · funext j; exact Fin.elim0 j
            have hrest_arg : (slabSlices S x U_int y ∘ finCongr (by omega)) =
                fun k : Fin (rest.span + 1) =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                    ⟨0 + 0 + k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span])]
              congr 1; ext; dsimp; omega
            rw [h0, hrest_arg]; ring
          · simp [SlabChain.bound, SlabChain.span]; ring
        | succ m =>
          dsimp only [slabMarkOpTF]
          rw [kernelOp_comp_kernelOp]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF]
            unfold slabMarkKernelTF
            rw [← integral_slabPathWeight_split S β m (rest.span - 1)
              (fun U => M.toFun U (fun _ => 1))
              (M.measurable'.comp (measurable_id.prodMk measurable_const))
              M.bound_nonneg (fun _ => M.abs_le _ _)
              (fun U => rest.evalPath (U ∘ finCongr (by omega)))
              (rest.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _))
              rest.bound_nonneg (fun _ => rest.abs_evalPath_le _) x y]
            refine integral_pathHaar_congr_eq S (by simp [SlabChain.span]; omega : m + ((rest.span - 1) + 1) = (SlabChain.cons M hM 0 rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have hM_arg : (fun k : Fin (m + 2) => slabSlices S x U_int y ⟨k.val, by omega⟩) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                  ⟨k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              rfl
            have hrest_arg :
                ((fun k : Fin (rest.span - 1 + 2) => slabSlices S x U_int y ⟨m + 1 + k.val, by omega⟩) ∘
                  finCongr (by omega : rest.span + 1 = rest.span - 1 + 2)) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                  ⟨m + 1 + 0 + k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              congr 1
            rw [hM_arg, hrest_arg]
          · simp [SlabChain.bound, SlabChain.span, pow_add]; ring
    · have hrest0 : rest.span = 0 := by omega
      rw [rest.opTF_eq_zeroObs β hrest0]
      by_cases hgap : 1 ≤ gap
      · rw [transferOpL2_pow_eq_iterKernel S β gap hgap,
          kernelOp_comp_sliceMulOpL2 S _ _ _ _ (rest.zeroObs hrest0) rest.bound_nonneg
            (fun _ => rest.abs_evalPath_le _)]
        cases w with
        | zero =>
          dsimp only [slabMarkOpTF]
          rw [sliceMulOpL2_comp_kernelOp S (zeroSlabToObs S M) M.bound_nonneg (fun _ => M.abs_le _ _)]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF, Function.uncurry]
            have hiter : iterKernel S β gap x y =
                ∫ U_int : Fin (gap - 1) → SpatialConfig S,
                  slabPathWeight S β (gap - 1) x U_int y ∂(pathHaar S (gap - 1)) := by
              have := (integral_slabPathWeight_eq_iterKernel S β (gap - 1) x y).symm
              rwa [show gap - 1 + 1 = gap by omega] at this
            rw [hiter, ← integral_mul_const, ← integral_const_mul]
            refine integral_pathHaar_congr_eq S (by simp [SlabChain.span]; omega : gap - 1 = (SlabChain.cons M hM gap rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have h0 : zeroSlabToObs S M x =
                M.toFun (fun k : Fin 1 =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                    ⟨k.val, by simp [SlabChain.span]⟩)
                  (fun _ => 1) := by
              change M.toFun (fun _ => x) Fin.elim0 = _
              congr 1
              · funext k; have hk : k = 0 := Fin.ext (by omega); subst hk
                change x = slabSlices S x _ y 0; rw [slabSlices_zero]
              · funext j; exact Fin.elim0 j
            have hlast : rest.zeroObs hrest0 y =
                rest.evalPath (fun k : Fin (rest.span + 1) =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                    ⟨0 + gap + k.val, by simp [SlabChain.span]; omega⟩) := by
              change rest.evalPath (fun _ => y) = _
              congr 1; funext k; have hk : k.val = 0 := by omega
              have hL : (finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2)
                  ⟨0 + gap + k.val, by simp [SlabChain.span]; omega⟩ : Fin (((SlabChain.cons M hM gap rest).span - 1) + 2)) =
                  Fin.last _ := by ext; change 0 + gap + k.val = _; simp [SlabChain.span]; omega
              change y = slabSlices S x _ y (finCongr _ _); rw [hL, slabSlices_last]
            rw [h0, hlast]; ring
          · simp [SlabChain.bound, SlabChain.span, hrest0]; ring
        | succ m =>
          dsimp only [slabMarkOpTF]
          rw [kernelOp_comp_kernelOp]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF, Function.uncurry]
            have h1 : ∀ z : SpatialConfig S,
                iterKernel S β gap z y * rest.zeroObs hrest0 y =
                  ∫ U₂ : Fin (gap - 1) → SpatialConfig S,
                    rest.evalPath (fun _ => y) * slabPathWeight S β (gap - 1) z U₂ y
                    ∂(pathHaar S (gap - 1)) := fun z => by
              rw [integral_const_mul, mul_comm]
              change rest.evalPath (fun _ => y) * iterKernel S β gap z y = _
              congr 1
              have := (integral_slabPathWeight_eq_iterKernel S β (gap - 1) z y).symm
              rwa [show gap - 1 + 1 = gap by omega] at this
            simp_rw [h1]
            unfold slabMarkKernelTF
            rw [← integral_slabPathWeight_split S β m (gap - 1)
              (fun U => M.toFun U (fun _ => 1))
              (M.measurable'.comp (measurable_id.prodMk measurable_const))
              M.bound_nonneg (fun _ => M.abs_le _ _)
              (fun _ => rest.evalPath (fun _ => y)) measurable_const
              rest.bound_nonneg (fun _ => rest.abs_evalPath_le _) x y]
            refine integral_pathHaar_congr_eq S (by simp [SlabChain.span]; omega : m + ((gap - 1) + 1) = (SlabChain.cons M hM gap rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have hM_arg : (fun k : Fin (m + 2) => slabSlices S x U_int y ⟨k.val, by omega⟩) =
                fun k => (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                  ⟨k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              rfl
            have hlast : (fun _ : Fin (rest.span + 1) => y) = fun k : Fin (rest.span + 1) =>
                (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                  finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2))
                  ⟨m + 1 + gap + k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; have hk : k.val = 0 := by omega
              have hL : (finCongr (by omega : (SlabChain.cons M hM gap rest).span + 1 = ((SlabChain.cons M hM gap rest).span - 1) + 2)
                  ⟨m + 1 + gap + k.val, by simp [SlabChain.span]; omega⟩ :
                  Fin (((SlabChain.cons M hM gap rest).span - 1) + 2)) = Fin.last _ := by
                ext; change m + 1 + gap + k.val = _; simp [SlabChain.span]; omega
              change y = slabSlices S x _ y (finCongr _ _); rw [hL, slabSlices_last]
            rw [hM_arg, hlast]
          · simp [SlabChain.bound, SlabChain.span, hrest0, pow_add]; ring
      · have hgap0 : gap = 0 := by omega
        subst hgap0
        simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
        cases w with
        | zero => simp [SlabChain.span] at hspan; omega
        | succ m =>
          dsimp only [slabMarkOpTF]
          rw [kernelOp_comp_sliceMulOpL2 S _ _ _ _ (rest.zeroObs hrest0) rest.bound_nonneg
            (fun _ => rest.abs_evalPath_le _)]
          congr 1
          · funext ⟨x, y⟩
            dsimp only [SlabChain.kernelTF]
            unfold slabMarkKernelTF
            rw [← integral_mul_const]
            refine integral_pathHaar_congr_eq S (by simp [SlabChain.span]; omega : m = (SlabChain.cons M hM 0 rest).span - 1) _ _ fun U_int => ?_
            dsimp only [SlabChain.evalPath]
            rw [slabPathWeight_cast S β (by simp [SlabChain.span]; omega)]
            have hM_arg : slabSlices S x U_int y =
                fun k : Fin (m + 2) =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                    ⟨k.val, by simp [SlabChain.span]; omega⟩ := by
              funext k; dsimp only [Function.comp_apply, finCongr_apply]
              rw [slabSlices_cast S (by simp [SlabChain.span]; omega)]
              rfl
            have hlast : rest.zeroObs hrest0 y =
                rest.evalPath (fun k : Fin (rest.span + 1) =>
                  (slabSlices S x (fun j => U_int (j.cast (by simp [SlabChain.span]; omega))) y ∘
                    finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2))
                    ⟨m + 1 + 0 + k.val, by simp [SlabChain.span]; omega⟩) := by
              change rest.evalPath (fun _ => y) = _
              congr 1; funext k; have hk : k.val = 0 := by omega
              have hL : (finCongr (by omega : (SlabChain.cons M hM 0 rest).span + 1 = ((SlabChain.cons M hM 0 rest).span - 1) + 2)
                  ⟨m + 1 + 0 + k.val, by simp [SlabChain.span]; omega⟩ :
                  Fin (((SlabChain.cons M hM 0 rest).span - 1) + 2)) = Fin.last _ := by
                ext; change m + 1 + 0 + k.val = _; simp [SlabChain.span]; omega
              change y = slabSlices S x _ y (finCongr _ _); rw [hL, slabSlices_last]
            rw [hM_arg, hlast]; ring
          · simp [SlabChain.bound, SlabChain.span, hrest0]; ring

-- ----------------------------------------------------------------------------
-- Part 2D: Periodic Closing with Integrated Polyakov Seam (`P_phys`),
--          General `k`-Slab & Two-Slab Cyclic Trace Theorems (`L ≥ 3`)
-- ----------------------------------------------------------------------------

/-- Evaluate all marks in `C : SlabChain S` on an all-links 4D periodic configuration `(U, V)`
starting at slice `a` (`a + C.span < L`). -/
def SlabChain.evalAllLinks {S : SpatialSlice} (L : ℕ) :
    (a : ℕ) → (C : SlabChain S) → (a + C.span < L) →
      (Fin L → SpatialConfig S) → PeriodicTemporalConfig S L → ℝ
  | a, @SlabChain.single _ w M _, ha, U, V =>
      M.toFun
        (fun k : Fin (w + 1) => U ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
        (fun j : Fin w => V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩)
  | a, @SlabChain.cons _ w M _ gap rest, ha, U, V =>
      M.toFun
        (fun k : Fin (w + 1) => U ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
        (fun j : Fin w => V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩) *
      rest.evalAllLinks L (a + w + gap) (by simp [SlabChain.span] at ha; omega) U V

/-- **Temporal-gauge elimination on any seam-avoiding `SlabChain` (`a + C.span < L`):**
because every slab lies strictly before the closing seam `L - 1 → 0`, applying
`gaugeFixedSpatial S L V U` eliminates all temporal links inside every slab simultaneously! -/
theorem SlabChain.evalAllLinks_eq_temporalGauge {S : SpatialSlice} (L : ℕ) [NeZero L]
    (a : ℕ) (C : SlabChain S) (ha : a + C.span < L)
    (U : Fin L → SpatialConfig S) (V : PeriodicTemporalConfig S L) :
    C.evalAllLinks L a ha U V =
      C.evalPath (fun k => gaugeFixedSpatial S L V U ⟨a + k.val, by omega⟩) := by
  have h1val : ∀ {N : ℕ} [NeZero N], 2 ≤ N → (1 : Fin N).val = 1 := fun hN => by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  induction C generalizing a with
  | @single w M hM =>
    dsimp only [SlabChain.evalAllLinks, SlabChain.evalPath]
    have hg := hM
      (fun k : Fin (w + 1) => sliceGaugePrefix S L V ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
      (fun k : Fin (w + 1) => U ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
      (fun j : Fin w => V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩)
    rw [← hg]
    congr 1
    funext j s
    have hj := j.isLt
    have hL2 : 2 ≤ L := by simp [SlabChain.span] at ha; omega
    have hstep := sliceGaugePrefix_step S L V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩
      (by simp [SlabChain.span] at ha; dsimp; omega) s
    have hsucc : (⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩ : Fin L) + 1 =
        ⟨a + j.succ.val, by simp [SlabChain.span] at ha; omega⟩ := by
      ext; rw [Fin.val_add, h1val hL2]; dsimp; rw [Nat.mod_eq_of_lt (by simp [SlabChain.span] at ha; omega)]; omega
    rw [hsucc] at hstep
    change sliceGaugePrefix S L V ⟨a + j.val, _⟩ s * V ⟨a + j.val, _⟩ s *
        (sliceGaugePrefix S L V ⟨a + j.succ.val, _⟩ s)⁻¹ = (1 : SU2Mat)
    rw [hstep]; group
  | @cons w M hM gap rest ih =>
    dsimp only [SlabChain.evalAllLinks, SlabChain.evalPath]
    have hrest := ih (a + w + gap) (by simp [SlabChain.span] at ha; omega)
    rw [hrest]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hg := hM
        (fun k : Fin (w + 1) => sliceGaugePrefix S L V ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
        (fun k : Fin (w + 1) => U ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩)
        (fun j : Fin w => V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩)
      rw [← hg]
      congr 1
      funext j s
      have hj := j.isLt
      have hL2 : 2 ≤ L := by simp [SlabChain.span] at ha; omega
      have hstep := sliceGaugePrefix_step S L V ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩
        (by simp [SlabChain.span] at ha; dsimp; omega) s
      have hsucc : (⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩ : Fin L) + 1 =
          ⟨a + j.succ.val, by simp [SlabChain.span] at ha; omega⟩ := by
        ext; rw [Fin.val_add, h1val hL2]; dsimp; rw [Nat.mod_eq_of_lt (by simp [SlabChain.span] at ha; omega)]; omega
      rw [hsucc] at hstep
      change sliceGaugePrefix S L V ⟨a + j.val, _⟩ s * V ⟨a + j.val, _⟩ s *
          (sliceGaugePrefix S L V ⟨a + j.succ.val, _⟩ s)⁻¹ = (1 : SU2Mat)
      rw [hstep]; group
    · congr 1; funext k; congr 1; ext; dsimp; omega

/-- Helper: at fixed seam gauge `g`, collapse the periodic `L`-slice integral of `C.evalPath`
(placed on `[0, C.span]` with `1 ≤ C.span < L`, `R_wrap = L - C.span ≥ 1`) into
`∫ U₀, ∫ U_n, C.kernelTF (U₀, U_n) * iterKernel R_wrap U_n (g · U₀)`. -/
private lemma slabChain_seamSlice_pos_fix_g (β : ℝ) (L : ℕ) [NeZero L]
    (C : SlabChain S) (hspan : 1 ≤ C.span) (hC : C.span < L) (g : GaugeGroup S) :
    (∫ U : Fin L → SpatialConfig S,
      C.evalPath (fun k => U ⟨k.val, by omega⟩) *
      (∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k))
      ∂(periodicSliceHaar S L)) =
    ∫ U₀ : SpatialConfig S, ∫ U_n : SpatialConfig S,
      C.kernelTF β hspan (U₀, U_n) * iterKernel S β (L - C.span) U_n (gaugeAct S g U₀)
      ∂(sliceHaar S) ∂(sliceHaar S) := by
  set m₁ : ℕ := C.span - 1
  set m₂ : ℕ := L - C.span - 1
  have hL_eq : (m₁ + (m₂ + 1)) + 1 = L := by omega
  have h1val : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  let eCast : Fin ((m₁ + (m₂ + 1)) + 1) ≃ Fin L := finCongr hL_eq
  let eL : (Fin L → SpatialConfig S) ≃ᵐ
      SpatialConfig S × ((Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S))) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin L => SpatialConfig S) eCast).symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m₁ + (m₂ + 1)) + 1) => SpatialConfig S) 0).trans
        ((MeasurableEquiv.refl _).prodCongr
          ((finAddSplitEquiv S m₁ (m₂ + 1)).trans
            ((MeasurableEquiv.refl _).prodCongr
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0)))))
  have heL_mp : MeasurePreserving eL (periodicSliceHaar S L)
      ((sliceHaar S).prod ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂)))) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin L => SpatialConfig S) eCast).symm
        (periodicSliceHaar S L) (periodicSliceHaar S ((m₁ + (m₂ + 1)) + 1)) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin L => sliceHaar S) eCast).symm
    have h2 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((m₁ + (m₂ + 1)) + 1) => sliceHaar S) 0
    have h3 := measurePreserving_finAddSplitEquiv S m₁ (m₂ + 1)
    have h4 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m₂ + 1) => sliceHaar S) 0
    exact (((MeasurePreserving.id _).prod
      (((MeasurePreserving.id _).prod h4).comp h3)).comp h2).comp h1
  let G : (Fin L → SpatialConfig S) → ℝ := fun U =>
    C.evalPath (fun k => U ⟨k.val, by omega⟩) *
    (∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k))
  have hGm : Measurable G := by
    have hm1 : Measurable (fun U : Fin L → SpatialConfig S =>
        C.evalPath (fun k : Fin (C.span + 1) => U ⟨k.val, by omega⟩)) :=
      C.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)
    have hm2 : Measurable (fun U : Fin L → SpatialConfig S =>
        ∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k)) := by
      refine Finset.measurable_prod Finset.univ fun k _ => ?_
      have hnext : Measurable (fun U : Fin L → SpatialConfig S => seamNextSlice S L g U k) := by
        unfold seamNextSlice
        by_cases hk : k + 1 = 0
        · simp only [if_pos hk]
          exact (measurePreserving_gaugeAct S g).measurable.comp (measurable_pi_apply 0)
        · simp only [if_neg hk]; exact measurable_pi_apply (k + 1)
      exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k) hnext
    exact hm1.mul hm2
  have hmap := integral_map
    (μ := (sliceHaar S).prod ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂))))
    (f := G) (φ := eL.symm) heL_mp.symm.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [heL_mp.symm.map_eq] at hmap
  change ∫ U, G U ∂(periodicSliceHaar S L) = _
  rw [hmap]
  have hpt : ∀ p : SpatialConfig S × ((Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S))),
      G (eL.symm p) =
        (C.evalPath (slabSlices S p.1 p.2.1 p.2.2.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ p.1 p.2.1 p.2.2.1) *
        slabPathWeight S β m₂ p.2.2.1 p.2.2.2 (gaugeAct S g p.1) := by
    rintro ⟨U₀, U₁, U_n, U₂⟩
    set W : Fin L → SpatialConfig S := eL.symm (U₀, U₁, U_n, U₂)
    have hW_eval : ∀ i : Fin ((m₁ + (m₂ + 1)) + 1),
        W (eCast i) =
          Fin.cons (α := fun _ => SpatialConfig S) U₀
            ((finAddSplitEquiv S m₁ (m₂ + 1)).symm (U₁, Fin.cons (α := fun _ => SpatialConfig S) U_n U₂)) i := by
      intro i
      change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m₁ + (m₂ + 1)) + 1) => SpatialConfig S) 0).symm
          (U₀, (finAddSplitEquiv S m₁ (m₂ + 1)).symm
            (U₁, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0).symm (U_n, U₂))))
        (eCast i) = _
      rw [MeasurableEquiv.piCongrLeft_apply_apply, piFinSuccAbove_zero_symm_eq_cons,
        piFinSuccAbove_zero_symm_eq_cons]
    have hW0 : W 0 = U₀ := by
      have h0 : (0 : Fin L) = eCast 0 := by ext; simp [eCast]
      rw [h0, hW_eval]; simp only [Fin.cons_zero]
    have hW_left : ∀ k : Fin (m₁ + 2),
        W ⟨k.val, by omega⟩ = slabSlices S U₀ U₁ U_n k := by
      intro k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · have hk : (⟨(Fin.last (m₁ + 1)).val, by omega⟩ : Fin L) =
            eCast (Fin.succ (Fin.natAdd m₁ (0 : Fin (m₂ + 1)))) := by ext; simp [eCast]
        rw [hk, hW_eval, slabSlices_last]; simp only [Fin.cons_succ]
        rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_zero]
      · refine Fin.cases ?_ (fun j => ?_) k'
        · have h0 : (0 : Fin (m₁ + 1)).castSucc = 0 := rfl
          rw [h0, slabSlices_zero]; exact hW0
        · have hk : (⟨j.succ.castSucc.val, by omega⟩ : Fin L) =
              eCast (Fin.succ (Fin.castAdd (m₂ + 1) j)) := by ext; simp [eCast]
          rw [hk, hW_eval, slabSlices_interior]; simp only [Fin.cons_succ]
          rw [finAddSplitEquiv_symm_castAdd]
    have hW_right : ∀ k : Fin (m₂ + 1),
        W ⟨C.span + k.val, by omega⟩ = slabSlices S U_n U₂ (gaugeAct S g U₀) k.castSucc := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · have hk : (⟨C.span + (0 : Fin (m₂ + 1)).val, by omega⟩ : Fin L) =
            eCast (Fin.succ (Fin.natAdd m₁ (0 : Fin (m₂ + 1)))) := by ext; simp [eCast]; omega
        have h0 : (0 : Fin (m₂ + 1)).castSucc = 0 := rfl
        rw [hk, hW_eval, h0, slabSlices_zero]; simp only [Fin.cons_succ]
        rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_zero]
      · have hk : (⟨C.span + j.succ.val, by omega⟩ : Fin L) =
            eCast (Fin.succ (Fin.natAdd m₁ j.succ)) := by ext; simp [eCast]; omega
        rw [hk, hW_eval, slabSlices_interior]; simp only [Fin.cons_succ]
        rw [finAddSplitEquiv_symm_addNat]; simp only [Fin.cons_succ]
    have hprod : (∏ k : Fin L, wilsonTransferKernel S β (W k) (seamNextSlice S L g W k)) =
        slabPathWeight S β m₁ U₀ U₁ U_n * slabPathWeight S β m₂ U_n U₂ (gaugeAct S g U₀) := by
      rw [slabPathWeight_eq_prod, slabPathWeight_eq_prod]
      let eProd : Fin ((m₁ + 1) + (m₂ + 1)) ≃ Fin L := finCongr (by omega)
      rw [← Equiv.prod_comp eProd, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
      · have hne0 : eProd (finSumFinEquiv (Sum.inl j)) + 1 ≠ 0 := by
          intro h; have := congrArg Fin.val h
          rw [Fin.val_add, h1val, Fin.val_zero] at this
          simp only [eProd, finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        have hadd : eProd (finSumFinEquiv (Sum.inl j)) + 1 = ⟨j.succ.val, by omega⟩ := by
          ext; rw [Fin.val_add, h1val]
          simp only [eProd, finCongr_apply, finSumFinEquiv_apply_left, Fin.val_cast, Fin.val_castAdd, Fin.val_succ]
          exact Nat.mod_eq_of_lt (by omega)
        have hcur : eProd (finSumFinEquiv (Sum.inl j)) = ⟨j.castSucc.val, by omega⟩ := by
          ext; simp [eProd, finSumFinEquiv]
        unfold seamNextSlice
        rw [if_neg hne0, hadd, hcur, hW_left j.castSucc, hW_left j.succ]
      · by_cases hlast : j.val = m₂
        · have heq0 : eProd (finSumFinEquiv (Sum.inr j)) + 1 = 0 := by
            ext; rw [Fin.val_add, h1val, Fin.val_zero]
            simp only [eProd, finCongr_apply, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd]
            rw [show m₁ + 1 + j.val + 1 = L by omega, Nat.mod_self]
          have hcur : eProd (finSumFinEquiv (Sum.inr j)) = ⟨C.span + j.val, by omega⟩ := by
            ext; simp only [eProd, finCongr_apply, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd]; omega
          have hjsucc : j.succ = Fin.last (m₂ + 1) := by ext; simp; omega
          unfold seamNextSlice
          rw [if_pos heq0, hcur, hW0, hW_right j, hjsucc, slabSlices_last]
        · have hne0 : eProd (finSumFinEquiv (Sum.inr j)) + 1 ≠ 0 := by
            intro h; have := congrArg Fin.val h
            rw [Fin.val_add, h1val, Fin.val_zero] at this
            simp only [eProd, finCongr_apply, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd] at this
            rw [Nat.mod_eq_of_lt (by omega)] at this; omega
          have hcur : eProd (finSumFinEquiv (Sum.inr j)) = ⟨C.span + j.val, by omega⟩ := by
            ext; simp only [eProd, finCongr_apply, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd]; omega
          have hadd : eProd (finSumFinEquiv (Sum.inr j)) + 1 = ⟨C.span + (j.val + 1), by omega⟩ := by
            ext; rw [Fin.val_add, h1val]
            simp only [eProd, finCongr_apply, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hnext_cast : j.succ = (⟨j.val + 1, by omega⟩ : Fin (m₂ + 1)).castSucc := by ext; simp
          unfold seamNextSlice
          rw [if_neg hne0, hadd, hcur, hW_right j, hnext_cast, hW_right ⟨j.val + 1, by omega⟩]
    have heval : (fun k : Fin (C.span + 1) => W ⟨k.val, by omega⟩) =
        slabSlices S U₀ U₁ U_n ∘ finCongr (by omega) := by
      funext k
      have hk := hW_left (finCongr (by omega) k)
      simpa [Function.comp_apply, finCongr_apply] using hk
    dsimp only [G]
    rw [heval, hprod]; ring
  simp_rw [hpt]
  have hint_all : Integrable
      (fun p : SpatialConfig S × ((Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S))) =>
        (C.evalPath (slabSlices S p.1 p.2.1 p.2.2.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ p.1 p.2.1 p.2.2.1) *
        slabPathWeight S β m₂ p.2.2.1 p.2.2.2 (gaugeAct S g p.1))
      ((sliceHaar S).prod ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂)))) := by
    have hm_eq :
        (fun p : SpatialConfig S × ((Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S))) =>
          (C.evalPath (slabSlices S p.1 p.2.1 p.2.2.1 ∘ finCongr (by omega)) *
            slabPathWeight S β m₁ p.1 p.2.1 p.2.2.1) *
          slabPathWeight S β m₂ p.2.2.1 p.2.2.2 (gaugeAct S g p.1)) =
        fun p => G (eL.symm p) := funext fun p => (hpt p).symm
    rw [hm_eq]
    refine Integrable.of_bound (hGm.comp eL.symm.measurable).aestronglyMeasurable
      (C.bound * (kernelCMax S |β|) ^ L) (Eventually.of_forall fun p => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul]
    have hprod_le : |∏ k : Fin L, wilsonTransferKernel S β (eL.symm p k) (seamNextSlice S L g (eL.symm p) k)| ≤
        (kernelCMax S |β|) ^ L := by
      rw [abs_of_pos (Finset.prod_pos fun k _ => wilsonTransferKernel_pos S β _ _)]
      calc ∏ k : Fin L, wilsonTransferKernel S β (eL.symm p k) (seamNextSlice S L g (eL.symm p) k)
          ≤ ∏ _k : Fin L, kernelCMax S |β| :=
            Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ L := by simp
    exact mul_le_mul (C.abs_evalPath_le _) hprod_le (abs_nonneg _) C.bound_nonneg
  rw [integral_prod _ hint_all]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  have hint_U₀ : Integrable
      (fun q : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        (C.evalPath (slabSlices S U₀ q.1 q.2.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ U₀ q.1 q.2.1) *
        slabPathWeight S β m₂ q.2.1 q.2.2 (gaugeAct S g U₀))
      ((pathHaar S m₁).prod ((sliceHaar S).prod (pathHaar S m₂))) := by
    have hbd : ∀ q : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)),
        ‖(C.evalPath (slabSlices S U₀ q.1 q.2.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ U₀ q.1 q.2.1) *
        slabPathWeight S β m₂ q.2.1 q.2.2 (gaugeAct S g U₀)‖ ≤ C.bound * (kernelCMax S |β|) ^ L := fun q => by
      have := hpt (U₀, q)
      rw [← this]; dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Finset.prod_pos fun k _ => wilsonTransferKernel_pos S β _ _)]
      refine mul_le_mul (C.abs_evalPath_le _) ?_ (Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le) C.bound_nonneg
      calc ∏ k : Fin L, wilsonTransferKernel S β (eL.symm (U₀, q) k) (seamNextSlice S L g (eL.symm (U₀, q)) k)
          ≤ ∏ _k : Fin L, kernelCMax S |β| :=
            Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ L := by simp
    have hq_m : Measurable (fun q : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        G (eL.symm (U₀, q))) := hGm.comp (eL.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hm_eq : (fun q : (Fin m₁ → SpatialConfig S) × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        (C.evalPath (slabSlices S U₀ q.1 q.2.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ U₀ q.1 q.2.1) *
        slabPathWeight S β m₂ q.2.1 q.2.2 (gaugeAct S g U₀)) = fun q => G (eL.symm (U₀, q)) :=
      funext fun q => (hpt (U₀, q)).symm
    rw [hm_eq]
    exact Integrable.of_bound hq_m.aestronglyMeasurable (C.bound * (kernelCMax S |β|) ^ L)
      (Eventually.of_forall fun q => by rw [hpt (U₀, q)]; exact hbd q)
  dsimp only
  rw [integral_prod_symm _ hint_U₀]
  have hint_UnU₂ : Integrable (fun r : SpatialConfig S × (Fin m₂ → SpatialConfig S) =>
      ∫ U₁ : Fin m₁ → SpatialConfig S,
        (C.evalPath (slabSlices S U₀ U₁ r.1 ∘ finCongr (by omega)) *
          slabPathWeight S β m₁ U₀ U₁ r.1) *
        slabPathWeight S β m₂ r.1 r.2 (gaugeAct S g U₀) ∂(pathHaar S m₁))
      ((sliceHaar S).prod (pathHaar S m₂)) := hint_U₀.integral_prod_right
  rw [integral_prod _ hint_UnU₂]
  refine integral_congr_ae (Eventually.of_forall fun U_n => ?_)
  simp_rw [integral_mul_const]
  rw [integral_const_mul]
  have hiter := integral_slabPathWeight_eq_iterKernel S β m₂ U_n (gaugeAct S g U₀)
  rw [show m₂ + 1 = L - C.span by omega] at hiter
  rw [hiter]; rfl

/-- Helper: at fixed seam gauge `g`, collapse the periodic `L`-slice integral (`3 ≤ L`) of a
zero-span `SlabChain` (`C.span = 0`) into
`∫ U₀, ∫ U₁, (C.zeroObs h0 U₀ * wilsonTransferKernel S β U₀ U₁) * iterKernel S β (L - 1) U₁ (g · U₀)`. -/
private lemma slabChain_seamSlice_zero_fix_g (β : ℝ) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (C : SlabChain S) (h0 : C.span = 0) (g : GaugeGroup S) :
    (∫ U : Fin L → SpatialConfig S,
      C.evalPath (fun k => U ⟨k.val, by omega⟩) *
      (∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k))
      ∂(periodicSliceHaar S L)) =
    ∫ U₀ : SpatialConfig S, ∫ U₁ : SpatialConfig S,
      (C.zeroObs h0 U₀ * wilsonTransferKernel S β U₀ U₁) *
        iterKernel S β (L - 1) U₁ (gaugeAct S g U₀)
      ∂(sliceHaar S) ∂(sliceHaar S) := by
  set m₂ : ℕ := L - 2
  have hL_eq : (m₂ + 1) + 1 = L := by omega
  have h1val : (1 : Fin L).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  let eCast : Fin ((m₂ + 1) + 1) ≃ Fin L := finCongr hL_eq
  let eL : (Fin L → SpatialConfig S) ≃ᵐ
      SpatialConfig S × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) :=
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin L => SpatialConfig S) eCast).symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m₂ + 1) + 1) => SpatialConfig S) 0).trans
        ((MeasurableEquiv.refl _).prodCongr
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0)))
  have heL_mp : MeasurePreserving eL (periodicSliceHaar S L)
      ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S m₂))) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin L => SpatialConfig S) eCast).symm
        (periodicSliceHaar S L) (periodicSliceHaar S ((m₂ + 1) + 1)) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin L => sliceHaar S) eCast).symm
    have h2 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((m₂ + 1) + 1) => sliceHaar S) 0
    have h3 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m₂ + 1) => sliceHaar S) 0
    exact (((MeasurePreserving.id _).prod h3).comp h2).comp h1
  let G : (Fin L → SpatialConfig S) → ℝ := fun U =>
    C.evalPath (fun k => U ⟨k.val, by omega⟩) *
    (∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k))
  have hGm : Measurable G := by
    have hm1 : Measurable (fun U : Fin L → SpatialConfig S =>
        C.evalPath (fun k : Fin (C.span + 1) => U ⟨k.val, by omega⟩)) :=
      C.measurable_evalPath.comp (measurable_pi_lambda _ fun k => measurable_pi_apply _)
    have hm2 : Measurable (fun U : Fin L → SpatialConfig S =>
        ∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k)) := by
      refine Finset.measurable_prod Finset.univ fun k _ => ?_
      have hnext : Measurable (fun U : Fin L → SpatialConfig S => seamNextSlice S L g U k) := by
        unfold seamNextSlice
        by_cases hk : k + 1 = 0
        · simp only [if_pos hk]
          exact (measurePreserving_gaugeAct S g).measurable.comp (measurable_pi_apply 0)
        · simp only [if_neg hk]; exact measurable_pi_apply (k + 1)
      exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k) hnext
    exact hm1.mul hm2
  have hmap := integral_map
    (μ := (sliceHaar S).prod ((sliceHaar S).prod (pathHaar S m₂)))
    (f := G) (φ := eL.symm) heL_mp.symm.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [heL_mp.symm.map_eq] at hmap
  change ∫ U, G U ∂(periodicSliceHaar S L) = _
  rw [hmap]
  have hpt : ∀ p : SpatialConfig S × (SpatialConfig S × (Fin m₂ → SpatialConfig S)),
      G (eL.symm p) =
        (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2.1) *
          slabPathWeight S β m₂ p.2.1 p.2.2 (gaugeAct S g p.1) := by
    rintro ⟨U₀, U₁, U₂⟩
    set W : Fin L → SpatialConfig S := eL.symm (U₀, U₁, U₂)
    have hW_eval : ∀ i : Fin ((m₂ + 1) + 1),
        W (eCast i) =
          Fin.cons (α := fun _ => SpatialConfig S) U₀
            (Fin.cons (α := fun _ => SpatialConfig S) U₁ U₂) i := by
      intro i
      change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m₂ + 1) + 1) => SpatialConfig S) 0).symm
          (U₀, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₂ + 1) => SpatialConfig S) 0).symm (U₁, U₂)))
        (eCast i) = _
      rw [MeasurableEquiv.piCongrLeft_apply_apply, piFinSuccAbove_zero_symm_eq_cons,
        piFinSuccAbove_zero_symm_eq_cons]
    have hW0 : W 0 = U₀ := by
      have h0' : (0 : Fin L) = eCast 0 := by ext; simp [eCast]
      rw [h0', hW_eval]; simp only [Fin.cons_zero]
    have hW1 : W ⟨1, by omega⟩ = U₁ := by
      have h1' : (⟨1, by omega⟩ : Fin L) = eCast (Fin.succ 0) := by ext; simp [eCast]
      rw [h1', hW_eval]; simp only [Fin.cons_succ, Fin.cons_zero]
    have hW_right : ∀ k : Fin (m₂ + 1),
        W ⟨1 + k.val, by omega⟩ = slabSlices S U₁ U₂ (gaugeAct S g U₀) k.castSucc := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · have h0' : (0 : Fin (m₂ + 1)).castSucc = 0 := rfl
        rw [h0', slabSlices_zero]; simpa using hW1
      · have hk : (⟨1 + j.succ.val, by omega⟩ : Fin L) = eCast (Fin.succ j.succ) := by
          ext; simp [eCast]; omega
        rw [hk, hW_eval, slabSlices_interior]; simp only [Fin.cons_succ]
    have hprod : (∏ k : Fin L, wilsonTransferKernel S β (W k) (seamNextSlice S L g W k)) =
        wilsonTransferKernel S β U₀ U₁ * slabPathWeight S β m₂ U₁ U₂ (gaugeAct S g U₀) := by
      rw [slabPathWeight_eq_prod]
      rw [← Equiv.prod_comp eCast, Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · have hne0 : eCast 0 + 1 ≠ 0 := by
          intro h; have := congrArg Fin.val h
          rw [Fin.val_add, h1val, Fin.val_zero] at this
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_zero, zero_add] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        have hadd : eCast 0 + 1 = ⟨1, by omega⟩ := by
          ext; rw [Fin.val_add, h1val]
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_zero, zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have hcur : eCast 0 = 0 := by ext; simp [eCast]
        unfold seamNextSlice; rw [if_neg hne0, hadd, hcur, hW0, hW1]
      · refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hlast : j.val = m₂
        · have heq0 : eCast j.succ + 1 = 0 := by
            ext; rw [Fin.val_add, h1val, Fin.val_zero]
            simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ]
            rw [show j.val + 1 + 1 = L by omega, Nat.mod_self]
          have hcur : eCast j.succ = ⟨1 + j.val, by omega⟩ := by
            ext; simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ]; omega
          have hjsucc : j.succ = Fin.last (m₂ + 1) := by ext; simp; omega
          unfold seamNextSlice
          rw [if_pos heq0, hcur, hW0, hW_right j, hjsucc, slabSlices_last]
        · have hne0 : eCast j.succ + 1 ≠ 0 := by
            intro h; have := congrArg Fin.val h
            rw [Fin.val_add, h1val, Fin.val_zero] at this
            simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ] at this
            rw [Nat.mod_eq_of_lt (by omega)] at this; omega
          have hcur : eCast j.succ = ⟨1 + j.val, by omega⟩ := by
            ext; simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ]; omega
          have hadd : eCast j.succ + 1 = ⟨1 + (j.val + 1), by omega⟩ := by
            ext; rw [Fin.val_add, h1val]
            simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hnext_cast : j.succ = (⟨j.val + 1, by omega⟩ : Fin (m₂ + 1)).castSucc := by ext; simp
          unfold seamNextSlice
          rw [if_neg hne0, hadd, hcur, hW_right j, hnext_cast, hW_right ⟨j.val + 1, by omega⟩]
    have heval : C.evalPath (fun k => W ⟨k.val, by omega⟩) = C.zeroObs h0 U₀ := by
      change C.evalPath (fun k => W ⟨k.val, by omega⟩) = C.evalPath (fun _ => U₀)
      congr 1; funext k; have hk : k.val = 0 := by omega
      have hkz : (⟨k.val, by omega⟩ : Fin L) = 0 := by ext; exact hk
      rw [hkz, hW0]
    dsimp only [G]
    rw [heval, hprod]; ring
  simp_rw [hpt]
  have hint_all : Integrable
      (fun p : SpatialConfig S × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
        (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2.1) *
          slabPathWeight S β m₂ p.2.1 p.2.2 (gaugeAct S g p.1))
      ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S m₂))) := by
    have hm_eq :
        (fun p : SpatialConfig S × (SpatialConfig S × (Fin m₂ → SpatialConfig S)) =>
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2.1) *
            slabPathWeight S β m₂ p.2.1 p.2.2 (gaugeAct S g p.1)) =
        fun p => G (eL.symm p) := funext fun p => (hpt p).symm
    rw [hm_eq]
    refine Integrable.of_bound (hGm.comp eL.symm.measurable).aestronglyMeasurable
      (C.bound * (kernelCMax S |β|) ^ L) (Eventually.of_forall fun p => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Finset.prod_pos fun k _ => wilsonTransferKernel_pos S β _ _)]
    refine mul_le_mul (C.abs_evalPath_le _) ?_ (Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le) C.bound_nonneg
    calc ∏ k : Fin L, wilsonTransferKernel S β (eL.symm p k) (seamNextSlice S L g (eL.symm p) k)
        ≤ ∏ _k : Fin L, kernelCMax S |β| :=
          Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
            (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
      _ = (kernelCMax S |β|) ^ L := by simp
  rw [integral_prod _ hint_all]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  have hint_U₀ : Integrable
      (fun q : SpatialConfig S × (Fin m₂ → SpatialConfig S) =>
        (C.zeroObs h0 U₀ * wilsonTransferKernel S β U₀ q.1) *
          slabPathWeight S β m₂ q.1 q.2 (gaugeAct S g U₀))
      ((sliceHaar S).prod (pathHaar S m₂)) := by
    have hm_eq :
        (fun q : SpatialConfig S × (Fin m₂ → SpatialConfig S) =>
          (C.zeroObs h0 U₀ * wilsonTransferKernel S β U₀ q.1) *
            slabPathWeight S β m₂ q.1 q.2 (gaugeAct S g U₀)) =
        fun q => G (eL.symm (U₀, q)) := funext fun q => (hpt (U₀, q)).symm
    rw [hm_eq]
    refine Integrable.of_bound
      (hGm.comp (eL.symm.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (C.bound * (kernelCMax S |β|) ^ L) (Eventually.of_forall fun q => ?_)
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Finset.prod_pos fun k _ => wilsonTransferKernel_pos S β _ _)]
    refine mul_le_mul (C.abs_evalPath_le _) ?_ (Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le) C.bound_nonneg
    calc ∏ k : Fin L, wilsonTransferKernel S β (eL.symm (U₀, q) k) (seamNextSlice S L g (eL.symm (U₀, q)) k)
        ≤ ∏ _k : Fin L, kernelCMax S |β| :=
          Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
            (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
      _ = (kernelCMax S |β|) ^ L := by simp
  dsimp only
  rw [integral_prod _ hint_U₀]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  dsimp only
  rw [integral_const_mul]
  have hiter := integral_slabPathWeight_eq_iterKernel S β m₂ U₁ (gaugeAct S g U₀)
  rw [show m₂ + 1 = L - 1 by omega] at hiter
  rw [hiter]

/-- **Master Periodic Closing Theorem (`L ≥ 3`, ALL `β : ℝ`, ANY `SlabChain C` with `C.span < L`):**
for ANY Hilbert basis `b` of `L²(sliceHaar S)`, the all-links periodic marked integral equals the
absolutely summable operator trace `Tr(P_phys · C.opL2 β · T^{L - C.span})` with explicit
integrated Polyakov seam `P_phys = gaugeProjL2 S`. -/
theorem SlabChain.periodicIntegral_eq_physTrace (β : ℝ) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (C : SlabChain S) (hC : C.span < L)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice S)) :
    Summable (fun i =>
      |⟪b i, (gaugeProjL2 S ∘L C.opL2 β ∘L ((transferOpL2 S β) ^ (L - C.span))) (b i)⟫|) ∧
    (∫ p : (Fin L → SpatialConfig S) × PeriodicTemporalConfig S L,
      C.evalAllLinks L 0 (by omega) p.1 p.2 *
        Real.exp (β * full4DPeriodicWilsonAction S L p.1 p.2)
      ∂(full4DPeriodicHaar S L)) =
    ∑' i, ⟪b i, (gaugeProjL2 S ∘L C.opL2 β ∘L ((transferOpL2 S β) ^ (L - C.span))) (b i)⟫ := by
  -- Step 1: Temporal-gauge Haar pushforward eliminating all temporal links inside `C`
  let F : (Fin L → SpatialConfig S) × GaugeGroup S → ℝ := fun q =>
    C.evalPath (fun k => q.1 ⟨k.val, by omega⟩) * Real.exp (β * seamGaugePeriodicAction S L q.2 q.1)
  have hFm : Measurable F := by
    have hm1 : Measurable (fun q : (Fin L → SpatialConfig S) × GaugeGroup S =>
        C.evalPath (fun k : Fin (C.span + 1) => q.1 ⟨k.val, by omega⟩)) :=
      C.measurable_evalPath.comp (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply _).comp measurable_fst)
    exact hm1.mul (measurable_exp_seamGaugePeriodicAction_pair S β L)
  have hFint : Integrable F ((periodicSliceHaar S L).prod (seamGaugeHaar S)) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (C.bound * (kernelCMax S |β|) ^ L)
      (Eventually.of_forall fun q => ?_)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ← seamGaugeKernelProduct_eq_exp_action S β L q.2 q.1]
    refine mul_le_mul (C.abs_evalPath_le _) ?_
      (Finset.prod_nonneg fun k _ => (wilsonTransferKernel_pos S β _ _).le) C.bound_nonneg
    calc ∏ k : Fin L, wilsonTransferKernel S β (q.1 k) (seamNextSlice S L q.2 q.1 k)
        ≤ ∏ _k : Fin L, kernelCMax S |β| :=
          Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
            (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
      _ = (kernelCMax S |β|) ^ L := by simp
  have hrew : ∀ p : (Fin L → SpatialConfig S) × PeriodicTemporalConfig S L,
      C.evalAllLinks L 0 (by omega) p.1 p.2 *
        Real.exp (β * full4DPeriodicWilsonAction S L p.1 p.2) =
      F (temporalGaugeMap S L p) := fun p => by
    dsimp only [F, temporalGaugeMap]
    rw [C.evalAllLinks_eq_temporalGauge L 0 (by omega) p.1 p.2,
      full4DPeriodicWilsonAction_eq_seamGaugePeriodicAction]
    congr 2; funext k; simp
  have hpush : (∫ p : (Fin L → SpatialConfig S) × PeriodicTemporalConfig S L,
      C.evalAllLinks L 0 (by omega) p.1 p.2 *
        Real.exp (β * full4DPeriodicWilsonAction S L p.1 p.2)
      ∂(full4DPeriodicHaar S L)) =
    ∫ g : GaugeGroup S,
      (∫ U : Fin L → SpatialConfig S,
        C.evalPath (fun k => U ⟨k.val, by omega⟩) *
          (∏ k : Fin L, wilsonTransferKernel S β (U k) (seamNextSlice S L g U k))
        ∂(periodicSliceHaar S L))
      ∂(gaugeHaar S) := by
    simp_rw [hrew]
    rw [full4DPeriodic_integral_eq_seamGauge_integral S L F hFint]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only [F]; rw [seamGaugeKernelProduct_eq_exp_action]
  -- Helper: equate `gaugeProjL2 ∘ C.opL2 ∘ T^R` with `C.opTF ∘ (gaugeProjL2 ∘ T^R)`
  have hop_eq : gaugeProjL2 S ∘L (C.opL2 β ∘L ((transferOpL2 S β) ^ (L - C.span))) =
      C.opTF β ∘L (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (L - C.span))) := by
    ext1 u
    have h1 := ContinuousLinearMap.ext_iff.mp (C.gaugeProjL2_comp_opTF_eq_opL2 β)
      (((transferOpL2 S β) ^ (L - C.span)) u)
    have h2 := ContinuousLinearMap.ext_iff.mp (C.gaugeProjL2_comp_opTF β)
      (((transferOpL2 S β) ^ (L - C.span)) u)
    dsimp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
    rw [← h1, h2]
  -- Case split on `1 ≤ C.span` vs `C.span = 0`
  by_cases hspan : 1 ≤ C.span
  · have hR : 1 ≤ L - C.span := by omega
    have htr := kernelOp_comp_trace_eq_integral (sliceHaar S)
      (C.kernelTF β hspan) (physIterKernel S β (L - C.span))
      (C.measurable_kernelTF β hspan) (measurable_physIterKernel S β (L - C.span) hR)
      (mul_nonneg C.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le C.span))
      (pow_nonneg (kernelCMax_pos S |β|).le (L - C.span))
      (C.kernelTF_abs_le β hspan) (physIterKernel_abs_le S β (L - C.span) hR) b
    rw [← C.opTF_eq_kernelOp β hspan, ← gaugeProjL2_comp_transferOpL2_pow S β (L - C.span) hR,
      ← hop_eq] at htr
    refine ⟨htr.1, ?_⟩
    rw [hpush, htr.2]
    simp_rw [slabChain_seamSlice_pos_fix_g S β L C hspan hC]
    -- Swap `∫ g` inside `∫ U₀, ∫ U_n` to form `physIterKernel`
    have hm_g : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
        C.kernelTF β hspan (q.2.1, q.2.2) *
          iterKernel S β (L - C.span) q.2.2 (gaugeAct S q.1 q.2.1)) := by
      have hm_act : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
          gaugeAct S q.1 q.2.1) := by
        refine measurable_pi_lambda _ fun e => ?_
        have h1 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => q.1 (S.src e)) :=
          (measurable_pi_apply (S.src e)).comp measurable_fst
        have h2 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => q.2.1 e) :=
          (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
        have h3 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => (q.1 (S.dst e))⁻¹) :=
          continuous_inv.measurable.comp ((measurable_pi_apply (S.dst e)).comp measurable_fst)
        exact (h1.mul h2).mul h3
      exact ((C.measurable_kernelTF β hspan).comp measurable_snd).mul
        ((iterKernel_bounds_and_meas S β (L - C.span) hR).1.comp
          ((measurable_snd.comp measurable_snd).prodMk hm_act))
    have hint_g : Integrable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
        C.kernelTF β hspan (q.2.1, q.2.2) *
          iterKernel S β (L - C.span) q.2.2 (gaugeAct S q.1 q.2.1))
        ((gaugeHaar S).prod ((sliceHaar S).prod (sliceHaar S))) := by
      refine Integrable.of_bound hm_g.aestronglyMeasurable
        (C.bound * (kernelCMax S |β|) ^ C.span * (kernelCMax S |β|) ^ (L - C.span))
        (Eventually.of_forall fun q => ?_)
      have hbd := (iterKernel_bounds_and_meas S β (L - C.span) hR).2 q.2.2 (gaugeAct S q.1 q.2.1)
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hbd.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact mul_le_mul (C.kernelTF_abs_le β hspan _ _) hbd.2 hpos.le
        (mul_nonneg C.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le C.span))
    have hrew_prod' : (∫ g : GaugeGroup S, ∫ U₀ : SpatialConfig S, ∫ U_n : SpatialConfig S,
          C.kernelTF β hspan (U₀, U_n) * iterKernel S β (L - C.span) U_n (gaugeAct S g U₀)
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S)) =
        ∫ p : SpatialConfig S × SpatialConfig S, ∫ g : GaugeGroup S,
          C.kernelTF β hspan (p.1, p.2) * iterKernel S β (L - C.span) p.2 (gaugeAct S g p.1)
          ∂(gaugeHaar S) ∂((sliceHaar S).prod (sliceHaar S)) := by
      have h1 : ∀ g : GaugeGroup S,
          (∫ U₀ : SpatialConfig S, ∫ U_n : SpatialConfig S,
            C.kernelTF β hspan (U₀, U_n) * iterKernel S β (L - C.span) U_n (gaugeAct S g U₀)
            ∂(sliceHaar S) ∂(sliceHaar S)) =
          ∫ p : SpatialConfig S × SpatialConfig S,
            C.kernelTF β hspan (p.1, p.2) * iterKernel S β (L - C.span) p.2 (gaugeAct S g p.1)
            ∂((sliceHaar S).prod (sliceHaar S)) := fun g => by
        have hint_p : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
            C.kernelTF β hspan (p.1, p.2) * iterKernel S β (L - C.span) p.2 (gaugeAct S g p.1))
            ((sliceHaar S).prod (sliceHaar S)) := by
          have hm_p : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
              C.kernelTF β hspan (p.1, p.2) * iterKernel S β (L - C.span) p.2 (gaugeAct S g p.1)) :=
            (C.measurable_kernelTF β hspan).mul
              ((iterKernel_bounds_and_meas S β (L - C.span) hR).1.comp
                (measurable_snd.prodMk ((measurePreserving_gaugeAct S g).measurable.comp measurable_fst)))
          refine Integrable.of_bound hm_p.aestronglyMeasurable
            (C.bound * (kernelCMax S |β|) ^ C.span * (kernelCMax S |β|) ^ (L - C.span))
            (Eventually.of_forall fun p => ?_)
          have hbd := (iterKernel_bounds_and_meas S β (L - C.span) hR).2 p.2 (gaugeAct S g p.1)
          have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hbd.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
          exact mul_le_mul (C.kernelTF_abs_le β hspan _ _) hbd.2 hpos.le
            (mul_nonneg C.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le C.span))
        exact (integral_prod _ hint_p).symm
      simp_rw [h1]
      exact integral_integral_swap hint_g
    rw [hrew_prod']
    have hint_phys : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
        C.kernelTF β hspan (p.1, p.2) * physIterKernel S β (L - C.span) (p.2, p.1))
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm_ph : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
          C.kernelTF β hspan (p.1, p.2) * physIterKernel S β (L - C.span) (p.2, p.1)) :=
        (C.measurable_kernelTF β hspan).mul
          ((measurable_physIterKernel S β (L - C.span) hR).comp measurable_swap)
      refine Integrable.of_bound hm_ph.aestronglyMeasurable
        (C.bound * (kernelCMax S |β|) ^ C.span * (kernelCMax S |β|) ^ (L - C.span))
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (C.kernelTF_abs_le β hspan _ _)
        (physIterKernel_abs_le S β (L - C.span) hR _ _) (abs_nonneg _)
        (mul_nonneg C.bound_nonneg (pow_nonneg (kernelCMax_pos S |β|).le C.span))
    have hcongr_p : (∫ p : SpatialConfig S × SpatialConfig S, ∫ g : GaugeGroup S,
          C.kernelTF β hspan (p.1, p.2) * iterKernel S β (L - C.span) p.2 (gaugeAct S g p.1)
          ∂(gaugeHaar S) ∂((sliceHaar S).prod (sliceHaar S))) =
        ∫ p : SpatialConfig S × SpatialConfig S,
          C.kernelTF β hspan (p.1, p.2) * physIterKernel S β (L - C.span) (p.2, p.1)
          ∂((sliceHaar S).prod (sliceHaar S)) := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only; rw [integral_const_mul]; rfl
    rw [hcongr_p, integral_prod_symm _ hint_phys]
  · -- Case `C.span = 0`: `L - C.span = L ≥ 3`, split `T^L = T^1 ∘ T^{L - 1}`
    have h0 : C.span = 0 := by omega
    have hL1 : 1 ≤ L - 1 := by omega
    have hsub0 : L - C.span = L := by omega
    have hK1_op : C.opTF β ∘L transferOpL2 S β =
        kernelOp (sliceHaar S)
          (fun p : SpatialConfig S × SpatialConfig S => C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2)
          (((C.zeroObs h0).measurable'.comp measurable_fst).mul (measurable_wilsonTransferKernel S β))
          (mul_nonneg C.bound_nonneg (kernelCMax_pos S |β|).le)
          (fun x y => by
            dsimp only; rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β x y)]
            exact mul_le_mul (C.abs_evalPath_le _) (wilsonTransferKernel_bounds_abs S β x y).2
              (wilsonTransferKernel_pos S β x y).le C.bound_nonneg) := by
      rw [C.opTF_eq_zeroObs β h0]
      unfold transferOpL2
      exact sliceMulOpL2_comp_kernelOp S (C.zeroObs h0) C.bound_nonneg (fun _ => C.abs_evalPath_le _)
        (Function.uncurry (wilsonTransferKernel S β)) (measurable_wilsonTransferKernel S β)
        (kernelCMax_pos S |β|).le (fun x y => by
          dsimp only [Function.uncurry]; rw [abs_of_pos (wilsonTransferKernel_pos S β x y)]
          exact (wilsonTransferKernel_bounds_abs S β x y).2)
    have htr := kernelOp_comp_trace_eq_integral (sliceHaar S)
      (fun p : SpatialConfig S × SpatialConfig S => C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2)
      (physIterKernel S β (L - 1))
      (((C.zeroObs h0).measurable'.comp measurable_fst).mul (measurable_wilsonTransferKernel S β))
      (measurable_physIterKernel S β (L - 1) hL1)
      (mul_nonneg C.bound_nonneg (kernelCMax_pos S |β|).le)
      (pow_nonneg (kernelCMax_pos S |β|).le (L - 1))
      (fun x y => by
        dsimp only; rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β x y)]
        exact mul_le_mul (C.abs_evalPath_le _) (wilsonTransferKernel_bounds_abs S β x y).2
          (wilsonTransferKernel_pos S β x y).le C.bound_nonneg)
      (physIterKernel_abs_le S β (L - 1) hL1) b
    have hop_split : (C.opTF β ∘L transferOpL2 S β) ∘L (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (L - 1))) =
        gaugeProjL2 S ∘L (C.opL2 β ∘L ((transferOpL2 S β) ^ (L - C.span))) := by
      rw [hop_eq, hsub0]
      ext1 u
      have hcomm := ContinuousLinearMap.ext_iff.mp (transferOpL2_comm_gaugeProjL2 S β)
        (((transferOpL2 S β) ^ (L - 1)) u)
      dsimp only [ContinuousLinearMap.comp_apply] at hcomm ⊢
      rw [hcomm]
      have hpow : (transferOpL2 S β) (((transferOpL2 S β) ^ (L - 1)) u) = ((transferOpL2 S β) ^ L) u := by
        have hEq : L = (L - 1) + 1 := by omega
        conv_rhs => rw [hEq, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hpow]
    rw [← hK1_op, ← gaugeProjL2_comp_transferOpL2_pow S β (L - 1) hL1, hop_split] at htr
    refine ⟨htr.1, ?_⟩
    rw [hpush, htr.2]
    simp_rw [slabChain_seamSlice_zero_fix_g S β L hL C h0]
    have hm_g : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
        (C.zeroObs h0 q.2.1 * wilsonTransferKernel S β q.2.1 q.2.2) *
          iterKernel S β (L - 1) q.2.2 (gaugeAct S q.1 q.2.1)) := by
      have hm_act : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
          gaugeAct S q.1 q.2.1) := by
        refine measurable_pi_lambda _ fun e => ?_
        have h1 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => q.1 (S.src e)) :=
          (measurable_pi_apply (S.src e)).comp measurable_fst
        have h2 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => q.2.1 e) :=
          (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
        have h3 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) => (q.1 (S.dst e))⁻¹) :=
          continuous_inv.measurable.comp ((measurable_pi_apply (S.dst e)).comp measurable_fst)
        exact (h1.mul h2).mul h3
      exact ((((C.zeroObs h0).measurable'.comp (measurable_fst.comp measurable_snd)).mul
          ((measurable_wilsonTransferKernel S β).comp measurable_snd))).mul
        ((iterKernel_bounds_and_meas S β (L - 1) hL1).1.comp
          ((measurable_snd.comp measurable_snd).prodMk hm_act))
    have hint_g : Integrable (fun q : GaugeGroup S × (SpatialConfig S × SpatialConfig S) =>
        (C.zeroObs h0 q.2.1 * wilsonTransferKernel S β q.2.1 q.2.2) *
          iterKernel S β (L - 1) q.2.2 (gaugeAct S q.1 q.2.1))
        ((gaugeHaar S).prod ((sliceHaar S).prod (sliceHaar S))) := by
      refine Integrable.of_bound hm_g.aestronglyMeasurable
        (C.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (L - 1))
        (Eventually.of_forall fun q => ?_)
      have hbd := (iterKernel_bounds_and_meas S β (L - 1) hL1).2 q.2.2 (gaugeAct S q.1 q.2.1)
      have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hbd.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _),
        abs_of_pos hpos]
      exact mul_le_mul
        (mul_le_mul (C.abs_evalPath_le _) (wilsonTransferKernel_bounds_abs S β _ _).2
          (wilsonTransferKernel_pos S β _ _).le C.bound_nonneg)
        hbd.2 hpos.le (mul_nonneg C.bound_nonneg (kernelCMax_pos S |β|).le)
    have h1 : ∀ g : GaugeGroup S,
        (∫ U₀ : SpatialConfig S, ∫ U₁ : SpatialConfig S,
          (C.zeroObs h0 U₀ * wilsonTransferKernel S β U₀ U₁) *
            iterKernel S β (L - 1) U₁ (gaugeAct S g U₀) ∂(sliceHaar S) ∂(sliceHaar S)) =
        ∫ p : SpatialConfig S × SpatialConfig S,
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
            iterKernel S β (L - 1) p.2 (gaugeAct S g p.1) ∂((sliceHaar S).prod (sliceHaar S)) := fun g => by
      have hint_p : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
            iterKernel S β (L - 1) p.2 (gaugeAct S g p.1))
          ((sliceHaar S).prod (sliceHaar S)) := by
        have hm_p : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
            (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
              iterKernel S β (L - 1) p.2 (gaugeAct S g p.1)) :=
          (((C.zeroObs h0).measurable'.comp measurable_fst).mul (measurable_wilsonTransferKernel S β)).mul
            ((iterKernel_bounds_and_meas S β (L - 1) hL1).1.comp
              (measurable_snd.prodMk ((measurePreserving_gaugeAct S g).measurable.comp measurable_fst)))
        refine Integrable.of_bound hm_p.aestronglyMeasurable
          (C.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (L - 1))
          (Eventually.of_forall fun p => ?_)
        have hbd := (iterKernel_bounds_and_meas S β (L - 1) hL1).2 p.2 (gaugeAct S g p.1)
        have hpos := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) hbd.1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _),
          abs_of_pos hpos]
        exact mul_le_mul
          (mul_le_mul (C.abs_evalPath_le _) (wilsonTransferKernel_bounds_abs S β _ _).2
            (wilsonTransferKernel_pos S β _ _).le C.bound_nonneg)
          hbd.2 hpos.le (mul_nonneg C.bound_nonneg (kernelCMax_pos S |β|).le)
      exact (integral_prod _ hint_p).symm
    simp_rw [h1]
    rw [integral_integral_swap hint_g]
    have hcongr_p : (∫ p : SpatialConfig S × SpatialConfig S, ∫ g : GaugeGroup S,
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
            iterKernel S β (L - 1) p.2 (gaugeAct S g p.1)
          ∂(gaugeHaar S) ∂((sliceHaar S).prod (sliceHaar S))) =
        ∫ p : SpatialConfig S × SpatialConfig S,
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
            physIterKernel S β (L - 1) (p.2, p.1)
          ∂((sliceHaar S).prod (sliceHaar S)) := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only; rw [integral_const_mul]; rfl
    have hint_phys : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
        (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
          physIterKernel S β (L - 1) (p.2, p.1))
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm_ph : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
          (C.zeroObs h0 p.1 * wilsonTransferKernel S β p.1 p.2) *
            physIterKernel S β (L - 1) (p.2, p.1)) :=
        (((C.zeroObs h0).measurable'.comp measurable_fst).mul (measurable_wilsonTransferKernel S β)).mul
          ((measurable_physIterKernel S β (L - 1) hL1).comp measurable_swap)
      refine Integrable.of_bound hm_ph.aestronglyMeasurable
        (C.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (L - 1))
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β _ _)]
      exact mul_le_mul
        (mul_le_mul (C.abs_evalPath_le _) (wilsonTransferKernel_bounds_abs S β _ _).2
          (wilsonTransferKernel_pos S β _ _).le C.bound_nonneg)
        (physIterKernel_abs_le S β (L - 1) hL1 _ _) (abs_nonneg _)
        (mul_nonneg C.bound_nonneg (kernelCMax_pos S |β|).le)
    rw [hcongr_p, integral_prod_symm _ hint_phys]

end MultiSlabCyclicTrace

-- ============================================================================
-- Main Cyclic Trace Theorems on `YM.Wilson.law` and `YangMills.wilsonLaw`
-- (Canonical Axis `0` and Native `YM.timeAxis = 3`)
-- ============================================================================

section MainWilsonTraceComposition

/-- Evaluate a `SlabChain` on November's `YM.Wilson.Config NovSUtwo l` along canonical axis `0`
starting at slice `a` (`a + C.span < l.val`). -/
def SlabChain.evalNov (l : ℕ+) :
    (a : ℕ) → (C : SlabChain (NovSpatialTorus l)) → (a + C.span < l.val) →
      YM.Wilson.Config NovSUtwo l → ℝ
  | a, @SlabChain.single _ w M _, ha, U => novSlabMark l a (by simp [SlabChain.span] at ha; omega) M U
  | a, @SlabChain.cons _ w M _ gap rest, ha, U =>
      novSlabMark l a (by simp [SlabChain.span] at ha; omega) M U *
        rest.evalNov l (a + w + gap) (by simp [SlabChain.span] at ha; omega) U

/-- Evaluate a `SlabChain` on November's `YM.Wilson.Config NovSUtwo l` along native `YM.timeAxis = 3`
starting at slice `a` (`a + C.span < l.val`). -/
def SlabChain.evalTime3 (l : ℕ+) (a : ℕ) (C : SlabChain (NovSpatialTorus l))
    (ha : a + C.span < l.val) (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  C.evalNov l a ha (permCfgEquiv timeAxisPerm l U)

lemma SlabChain.evalNov_eq_evalAllLinks (l : ℕ+) (a : ℕ) (C : SlabChain (NovSpatialTorus l))
    (ha : a + C.span < l.val) (U : YM.Wilson.Config NovSUtwo l) :
    C.evalNov l a ha U =
      C.evalAllLinks l.val a ha (torusSplitEquiv l (cfgEquiv l U)).1
        (torusSplitEquiv l (cfgEquiv l U)).2 := by
  induction C generalizing a with
  | single M _ => rfl
  | cons M _ gap rest ih =>
    dsimp only [SlabChain.evalNov, SlabChain.evalAllLinks]
    rw [ih (a + _ + gap) (by simp [SlabChain.span] at ha; omega)]
    rfl

lemma SlabChain.measurable_evalNov (l : ℕ+) (a : ℕ) (C : SlabChain (NovSpatialTorus l))
    (ha : a + C.span < l.val) : Measurable (C.evalNov l a ha) := by
  induction C generalizing a with
  | @single w M _ =>
    change Measurable (novSlabMark l a (by simp [SlabChain.span] at ha; omega) M)
    unfold novSlabMark
    exact M.measurable'.comp
      ((measurable_pi_lambda _ fun k => measurable_novSliceCfg l ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩).prodMk
        (measurable_pi_lambda _ fun j => measurable_novTemporalSliceCfg l ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩))
  | @cons w M _ gap rest ih =>
    change Measurable (fun U =>
      novSlabMark l a (by simp [SlabChain.span] at ha; omega) M U *
        rest.evalNov l (a + w + gap) (by simp [SlabChain.span] at ha; omega) U)
    have hm1 : Measurable (novSlabMark l a (by simp [SlabChain.span] at ha; omega) M) := by
      unfold novSlabMark
      exact M.measurable'.comp
        ((measurable_pi_lambda _ fun k => measurable_novSliceCfg l ⟨a + k.val, by simp [SlabChain.span] at ha; omega⟩).prodMk
          (measurable_pi_lambda _ fun j => measurable_novTemporalSliceCfg l ⟨a + j.val, by simp [SlabChain.span] at ha; omega⟩))
    exact hm1.mul (ih (a + w + gap) (by simp [SlabChain.span] at ha; omega))

lemma SlabChain.evalNov_translate (l : ℕ+) (a : ℕ) (C : SlabChain (NovSpatialTorus l))
    (ha : a + C.span < l.val) (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    C.evalNov l 0 (by omega) (YM.Lattice.translate (timeShiftSite l ⟨a, by omega⟩) U) =
      C.evalNov l a ha U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hshift_single : ∀ {w : ℕ} (b : ℕ) (hb : b + w < l.val) (hb0 : a + b + w < l.val)
      (M : BoundedSlabMark (NovSpatialTorus l) w),
      novSlabMark l b hb M (YM.Lattice.translate (timeShiftSite l ⟨a, by omega⟩) U) =
        novSlabMark l (a + b) hb0 M U := by
    intro w b hb hb0 M
    unfold novSlabMark
    congr 1
    · funext k
      rw [novSliceCfg_translate l ⟨b + k.val, by omega⟩ ⟨a, by omega⟩ U]
      congr 1; ext; rw [Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · funext j
      rw [novTemporalSliceCfg_translate l ⟨b + j.val, by omega⟩ ⟨a, by omega⟩ U]
      congr 1; ext; rw [Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hgen : ∀ (b : ℕ) (C' : SlabChain (NovSpatialTorus l)) (hb : b + C'.span < l.val)
      (hb0 : a + b + C'.span < l.val),
      C'.evalNov l b hb (YM.Lattice.translate (timeShiftSite l ⟨a, by omega⟩) U) =
        C'.evalNov l (a + b) hb0 U := by
    intro b C'
    induction C' generalizing b with
    | @single w M _ =>
      intro hb hb0
      exact hshift_single b (by simp [SlabChain.span] at hb; omega)
        (by simp [SlabChain.span] at hb0; omega) M
    | @cons w M _ gap rest ih =>
      intro hb hb0
      dsimp only [SlabChain.evalNov]
      rw [hshift_single b (by simp [SlabChain.span] at hb; omega)
        (by simp [SlabChain.span] at hb0; omega) M,
        ih (b + w + gap) (by simp [SlabChain.span] at hb; omega)
          (by simp [SlabChain.span] at hb0; omega)]
      congr 1
      have hcongr_a : ∀ {c1 c2 : ℕ} (h : c1 = c2) (h1 : c1 + rest.span < l.val) (h2 : c2 + rest.span < l.val),
          rest.evalNov l c1 h1 U = rest.evalNov l c2 h2 U := by
        rintro c1 _ rfl _ _; rfl
      exact hcongr_a (by omega) _ _
  simpa using hgen 0 C (by omega) (by omega)

/-- **MAIN THEOREM 1 (General `k`-Slab Cyclic Wilson Trace Ratio on Canonical Axis `0`, `L ≥ 3`, all `β : ℝ`):**
for ANY finite ordered chain `C` of `k ≥ 1` disjoint seam-avoiding multi-slice marks placed on
`[a, a + C.span]` (`a + C.span < L`), with wrap-around `R_wrap = L - C.span ≥ 1` and integrated
Polyakov seam `gaugeProjL2 S` (`P_phys`) explicit in BOTH numerator and denominator. -/
theorem novWilsonLaw_multiSlab_eq_physTrace_ratio (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (a : ℕ) (C : SlabChain (NovSpatialTorus l)) (ha : a + C.span < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    ∫ U, C.evalNov l a ha U ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L C.opL2 β ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ (l.val - C.span))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ l.val)) (b i)⟫) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  -- Shift `a ↦ 0` by exact time-translation invariance of `YM.Wilson.law`
  have hmp := YM.Wilson.law_translate (G := NovSUtwo) (n := l) β (timeShiftSite l ⟨a, by omega⟩)
  have hshift : ∫ U, C.evalNov l a ha U ∂(YM.Wilson.law NovSUtwo l β) =
      ∫ U, C.evalNov l 0 (by omega) U ∂(YM.Wilson.law NovSUtwo l β) := by
    have htr := (integral_map (μ := YM.Wilson.law NovSUtwo l β) hmp.measurable.aemeasurable
      (C.measurable_evalNov l 0 (by omega)).aestronglyMeasurable).symm
    rw [hmp.map_eq] at htr
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact (C.evalNov_translate l a ha U).symm
  rw [hshift]
  have hmaster := wilsonLaw_integral_eq_full4DPeriodic_div_partition l hl β
    (fun p => C.evalAllLinks l.val 0 (by omega) p.1 p.2)
  have hrew : (fun U => C.evalNov l 0 (by omega) U) =
      fun U => C.evalAllLinks l.val 0 (by omega) (torusSplitEquiv l (cfgEquiv l U)).1
        (torusSplitEquiv l (cfgEquiv l U)).2 :=
    funext fun U => C.evalNov_eq_evalAllLinks l 0 (by omega) U
  rw [hrew, hmaster]
  rw [(C.periodicIntegral_eq_physTrace (NovSpatialTorus l) β l.val hl (by omega) b).2,
    ← wilsonZ_eq_full4DPeriodicWilsonPartition l hl β,
    (wilsonZ_eq_physTrace l hl β b).2]

/-- **MAIN THEOREM 2 (General `k`-Slab Cyclic Wilson Trace Ratio on Native `YM.timeAxis = 3`, `L ≥ 3`, all `β : ℝ`):**
transports `novWilsonLaw_multiSlab_eq_physTrace_ratio` literally onto November's native time axis
`YM.timeAxis = 3` via `timeAxisPerm`. -/
theorem novWilsonLaw_time3_multiSlab_eq_physTrace_ratio (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (a : ℕ) (C : SlabChain (NovSpatialTorus l)) (ha : a + C.span < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    ∫ U, C.evalTime3 l a ha U ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L C.opL2 β ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ (l.val - C.span))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ l.val)) (b i)⟫) := by
  unfold SlabChain.evalTime3
  rw [wilsonLaw_integral_permCfgEquiv timeAxisPerm l β (C.evalNov l a ha)]
  exact novWilsonLaw_multiSlab_eq_physTrace_ratio l hl β a C ha b

/-- **Public `YangMills.wilsonLaw` General `k`-Slab Cyclic Trace Ratio on Native `YM.timeAxis = 3` (`L ≥ 3`, all `β : ℝ`).** -/
theorem yangMills_wilsonLaw_time3_multiSlab_eq_physTrace_ratio
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (a : ℕ) (C : SlabChain (NovSpatialTorus l)) (ha : a + C.span < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    ∫ U, C.evalTime3 l a ha (hg ▸ U) ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L C.opL2 β ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ (l.val - C.span))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ l.val)) (b i)⟫) := by
  have hcast : ∀ {G : YM.Gauge} (hG : G = NovSUtwo),
      ∫ U, C.evalTime3 l a ha (hG ▸ U) ∂(YM.Wilson.law G l β) =
        ∫ U, C.evalTime3 l a ha U ∂(YM.Wilson.law NovSUtwo l β) := by
    intro G hG; subst hG; rfl
  rw [YangMills.law_eq l β]
  change ∫ U : YM.Wilson.Config g.core l, C.evalTime3 l a ha (hg ▸ U) ∂(YM.Wilson.law g.core l β) = _
  rw [hcast hg]
  exact novWilsonLaw_time3_multiSlab_eq_physTrace_ratio l hl β a C ha b

/-- **MAIN THEOREM 3 (Two-Slab Cyclic Wilson Trace Ratio on Native `YM.timeAxis = 3`, `L ≥ 3`, all `β : ℝ`):**
for two disjoint seam-avoiding multi-slice marks `M₁` on `[a₁, a₁ + w₁]` and `M₂` on
`[a₂, a₂ + w₂]` (`a₁ + w₁ ≤ a₂`, `a₂ + w₂ < L`, gap `Δ₁ = a₂ - (a₁ + w₁)`, wrap-around
`R_wrap = L - (a₂ + w₂ - a₁) ≥ 1`, `w₁ + Δ₁ + w₂ + R_wrap = L`). -/
theorem novWilsonLaw_time3_twoSlab_eq_physTrace_ratio (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    {w₁ w₂ : ℕ} (M₁ : BoundedSlabMark (NovSpatialTorus l) w₁)
    (hM₁ : IsSlabGaugeInvariant (NovSpatialTorus l) M₁)
    (M₂ : BoundedSlabMark (NovSpatialTorus l) w₂)
    (hM₂ : IsSlabGaugeInvariant (NovSpatialTorus l) M₂)
    {a₁ a₂ : ℕ} (hord : a₁ + w₁ ≤ a₂) (hbound : a₂ + w₂ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    ∫ U, novTime3SlabMark l a₁ (by omega) M₁ U * novTime3SlabMark l a₂ hbound M₂ U
        ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          (slabMarkOpL2 (NovSpatialTorus l) β M₁ ∘L
            ((transferOpL2 (NovSpatialTorus l) β) ^ (a₂ - (a₁ + w₁))) ∘L
            slabMarkOpL2 (NovSpatialTorus l) β M₂) ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ (l.val - (a₂ + w₂ - a₁)))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          ((transferOpL2 (NovSpatialTorus l) β) ^ l.val)) (b i)⟫) := by
  let C : SlabChain (NovSpatialTorus l) :=
    SlabChain.cons M₁ hM₁ (a₂ - (a₁ + w₁)) (SlabChain.single M₂ hM₂)
  have hspan : C.span = a₂ + w₂ - a₁ := by simp [C, SlabChain.span]; omega
  have hha : a₁ + C.span < l.val := by omega
  have hmain := novWilsonLaw_time3_multiSlab_eq_physTrace_ratio l hl β a₁ C hha b
  have heval : ∀ U : YM.Wilson.Config NovSUtwo l,
      C.evalTime3 l a₁ hha U =
        novTime3SlabMark l a₁ (by omega) M₁ U * novTime3SlabMark l a₂ hbound M₂ U := by
    intro U
    unfold SlabChain.evalTime3 SlabChain.evalNov novTime3SlabMark
    congr 1
    have hcongr_a : ∀ {c1 c2 : ℕ} (h : c1 = c2) (h1 : c1 + w₂ < l.val) (h2 : c2 + w₂ < l.val),
        novSlabMark l c1 h1 M₂ ((permCfgEquiv timeAxisPerm l) U) =
          novSlabMark l c2 h2 M₂ ((permCfgEquiv timeAxisPerm l) U) := by
      rintro c1 _ rfl _ _; rfl
    exact hcongr_a (by omega) _ _
  simp_rw [heval] at hmain
  simpa only [C, SlabChain.opL2, hspan] using hmain

/-- **MAIN THEOREM 4 (Complex Two-Slab Cyclic Wilson Trace Ratio on Native `YM.timeAxis = 3`, `L ≥ 3`, all `β : ℝ`):**
directly composes any two `ComplexSlabData` / `ComplexSlabMark` operators (such as two `Family.O`
slab operators) with the periodic Wilson trace retaining the integrated Polyakov seam `P_phys`! -/
theorem novWilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    {w₁ w₂ : ℕ} (M₁ : ComplexSlabMark (NovSpatialTorus l) w₁)
    (M₂ : ComplexSlabMark (NovSpatialTorus l) w₂)
    {a₁ a₂ : ℕ} (hord : a₁ + w₁ ≤ a₂) (hbound : a₂ + w₂ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let Δ₁ := a₂ - (a₁ + w₁)
    let R_wrap := l.val - (a₂ + w₂ - a₁)
    let A_tot : ComplexL2Op S :=
      (ComplexL2Op.ofReal (gaugeProjL2 S)).comp
        (((complexSlabMarkOpL2 S β M₁).comp
          ((ComplexL2Op.ofReal ((transferOpL2 S β) ^ Δ₁)).comp (complexSlabMarkOpL2 S β M₂))).comp
          (ComplexL2Op.ofReal ((transferOpL2 S β) ^ R_wrap)))
    ∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ U * novTime3ComplexSlabMark l a₂ hbound M₂ U
        ∂(YM.Wilson.law NovSUtwo l β) =
      A_tot.trace b /
        ((∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫ : ℝ) : ℂ) := by
  intro S Δ₁ R_wrap A_tot
  -- Split the complex Bochner integral into real and imaginary parts
  have hm_re1 : Measurable (novTime3SlabMark l a₁ (by omega) M₁.rePart) :=
    ((SlabChain.single M₁.rePart M₁.re_gaugeInvariant).measurable_evalNov l a₁ (by simp [SlabChain.span]; omega)).comp
      (permCfgEquiv timeAxisPerm l).measurable
  have hm_im1 : Measurable (novTime3SlabMark l a₁ (by omega) M₁.imPart) :=
    ((SlabChain.single M₁.imPart M₁.im_gaugeInvariant).measurable_evalNov l a₁ (by simp [SlabChain.span]; omega)).comp
      (permCfgEquiv timeAxisPerm l).measurable
  have hm_re2 : Measurable (novTime3SlabMark l a₂ hbound M₂.rePart) :=
    ((SlabChain.single M₂.rePart M₂.re_gaugeInvariant).measurable_evalNov l a₂ (by simp [SlabChain.span]; omega)).comp
      (permCfgEquiv timeAxisPerm l).measurable
  have hm_im2 : Measurable (novTime3SlabMark l a₂ hbound M₂.imPart) :=
    ((SlabChain.single M₂.imPart M₂.im_gaugeInvariant).measurable_evalNov l a₂ (by simp [SlabChain.span]; omega)).comp
      (permCfgEquiv timeAxisPerm l).measurable
  have hint_prod : ∀ {f g : YM.Wilson.Config NovSUtwo l → ℝ} (hf : Measurable f) (hg : Measurable g)
      {Bf Bg : ℝ} (hBf0 : 0 ≤ Bf) (hBf : ∀ U, |f U| ≤ Bf) (hBg : ∀ U, |g U| ≤ Bg),
      Integrable (fun U => f U * g U) (YM.Wilson.law NovSUtwo l β) := by
    intro f g hf hg Bf Bg hBf0 hBf hBg
    refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable (Bf * Bg) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hBf U) (hBg U) (abs_nonneg _) hBf0
  have hint_rr := hint_prod hm_re1 hm_re2 M₁.rePart.bound_nonneg (fun U => M₁.rePart.abs_le _ _) (fun U => M₂.rePart.abs_le _ _)
  have hint_ii := hint_prod hm_im1 hm_im2 M₁.imPart.bound_nonneg (fun U => M₁.imPart.abs_le _ _) (fun U => M₂.imPart.abs_le _ _)
  have hint_ri := hint_prod hm_re1 hm_im2 M₁.rePart.bound_nonneg (fun U => M₁.rePart.abs_le _ _) (fun U => M₂.imPart.abs_le _ _)
  have hint_ir := hint_prod hm_im1 hm_re2 M₁.imPart.bound_nonneg (fun U => M₁.imPart.abs_le _ _) (fun U => M₂.rePart.abs_le _ _)
  have hint_c : Integrable (fun U =>
      novTime3ComplexSlabMark l a₁ (by omega) M₁ U * novTime3ComplexSlabMark l a₂ hbound M₂ U)
      (YM.Wilson.law NovSUtwo l β) := by
    have hm_c1 : Measurable (novTime3ComplexSlabMark l a₁ (by omega) M₁) := by
      have heq : novTime3ComplexSlabMark l a₁ (by omega) M₁ = fun U =>
          (novTime3SlabMark l a₁ (by omega) M₁.rePart U : ℂ) +
            (novTime3SlabMark l a₁ (by omega) M₁.imPart U : ℂ) * Complex.I := by
        funext U; apply Complex.ext <;> simp [novTime3ComplexSlabMark]
      rw [heq]
      exact (Complex.continuous_ofReal.measurable.comp hm_re1).add
        ((Complex.continuous_ofReal.measurable.comp hm_im1).mul measurable_const)
    have hm_c2 : Measurable (novTime3ComplexSlabMark l a₂ hbound M₂) := by
      have heq : novTime3ComplexSlabMark l a₂ hbound M₂ = fun U =>
          (novTime3SlabMark l a₂ hbound M₂.rePart U : ℂ) +
            (novTime3SlabMark l a₂ hbound M₂.imPart U : ℂ) * Complex.I := by
        funext U; apply Complex.ext <;> simp [novTime3ComplexSlabMark]
      rw [heq]
      exact (Complex.continuous_ofReal.measurable.comp hm_re2).add
        ((Complex.continuous_ofReal.measurable.comp hm_im2).mul measurable_const)
    refine Integrable.of_bound (hm_c1.mul hm_c2).aestronglyMeasurable
      ((M₁.rePart.bound + M₁.imPart.bound) * (M₂.rePart.bound + M₂.imPart.bound))
      (Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    have h1 : ‖novTime3ComplexSlabMark l a₁ (by omega) M₁ U‖ ≤ M₁.rePart.bound + M₁.imPart.bound :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add (M₁.rePart.abs_le _ _) (M₁.imPart.abs_le _ _))
    have h2 : ‖novTime3ComplexSlabMark l a₂ hbound M₂ U‖ ≤ M₂.rePart.bound + M₂.imPart.bound :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add (M₂.rePart.abs_le _ _) (M₂.imPart.abs_le _ _))
    exact mul_le_mul h1 h2 (norm_nonneg _) (add_nonneg M₁.rePart.bound_nonneg M₁.imPart.bound_nonneg)
  have htr_rr := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β M₁.rePart M₁.re_gaugeInvariant M₂.rePart M₂.re_gaugeInvariant hord hbound b
  have htr_ii := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β M₁.imPart M₁.im_gaugeInvariant M₂.imPart M₂.im_gaugeInvariant hord hbound b
  have htr_ri := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β M₁.rePart M₁.re_gaugeInvariant M₂.imPart M₂.im_gaugeInvariant hord hbound b
  have htr_ir := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β M₁.imPart M₁.im_gaugeInvariant M₂.rePart M₂.re_gaugeInvariant hord hbound b
  have hsum_rr := ((SlabChain.cons M₁.rePart M₁.re_gaugeInvariant Δ₁ (SlabChain.single M₂.rePart M₂.re_gaugeInvariant)).periodicIntegral_eq_physTrace S β l.val hl (by simp [SlabChain.span]; omega) b).1.of_abs
  have hsum_ii := ((SlabChain.cons M₁.imPart M₁.im_gaugeInvariant Δ₁ (SlabChain.single M₂.imPart M₂.im_gaugeInvariant)).periodicIntegral_eq_physTrace S β l.val hl (by simp [SlabChain.span]; omega) b).1.of_abs
  have hsum_ri := ((SlabChain.cons M₁.rePart M₁.re_gaugeInvariant Δ₁ (SlabChain.single M₂.imPart M₂.im_gaugeInvariant)).periodicIntegral_eq_physTrace S β l.val hl (by simp [SlabChain.span]; omega) b).1.of_abs
  have hsum_ir := ((SlabChain.cons M₁.imPart M₁.im_gaugeInvariant Δ₁ (SlabChain.single M₂.rePart M₂.re_gaugeInvariant)).periodicIntegral_eq_physTrace S β l.val hl (by simp [SlabChain.span]; omega) b).1.of_abs
  have hsp_eq : (SlabChain.cons M₁.rePart M₁.re_gaugeInvariant Δ₁ (SlabChain.single M₂.rePart M₂.re_gaugeInvariant)).span =
      a₂ + w₂ - a₁ := by simp [SlabChain.span]; omega
  rw [hsp_eq] at hsum_rr
  have hsp_ii : (SlabChain.cons M₁.imPart M₁.im_gaugeInvariant Δ₁ (SlabChain.single M₂.imPart M₂.im_gaugeInvariant)).span =
      a₂ + w₂ - a₁ := by simp [SlabChain.span]; omega
  rw [hsp_ii] at hsum_ii
  have hsp_ri : (SlabChain.cons M₁.rePart M₁.re_gaugeInvariant Δ₁ (SlabChain.single M₂.imPart M₂.im_gaugeInvariant)).span =
      a₂ + w₂ - a₁ := by simp [SlabChain.span]; omega
  rw [hsp_ri] at hsum_ri
  have hsp_ir : (SlabChain.cons M₁.imPart M₁.im_gaugeInvariant Δ₁ (SlabChain.single M₂.rePart M₂.re_gaugeInvariant)).span =
      a₂ + w₂ - a₁ := by simp [SlabChain.span]; omega
  rw [hsp_ir] at hsum_ir
  set Z : ℝ := ∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫
  apply Complex.ext
  · have hre_int : (∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
        novTime3ComplexSlabMark l a₂ hbound M₂ U ∂(YM.Wilson.law NovSUtwo l β)).re =
        ∫ U, (novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
          novTime3ComplexSlabMark l a₂ hbound M₂ U).re ∂(YM.Wilson.law NovSUtwo l β) :=
      (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre_int, Complex.div_ofReal_re]
    have hre_fn : (fun U => (novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
        novTime3ComplexSlabMark l a₂ hbound M₂ U).re) =
        fun U => novTime3SlabMark l a₁ (by omega) M₁.rePart U * novTime3SlabMark l a₂ hbound M₂.rePart U -
          novTime3SlabMark l a₁ (by omega) M₁.imPart U * novTime3SlabMark l a₂ hbound M₂.imPart U := by
      funext U; simp [novTime3ComplexSlabMark, Complex.mul_re]
    rw [hre_fn, integral_sub hint_rr hint_ii, htr_rr, htr_ii, ← sub_div]
    congr 1
    change _ = ∑' i, ⟪b i, A_tot.reOp (b i)⟫
    have hre_term : ∀ i, ⟪b i, A_tot.reOp (b i)⟫ =
        ⟪b i, (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.rePart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.rePart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i)⟫ -
        ⟪b i, (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.imPart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.imPart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i)⟫ := by
      intro i
      have hA : A_tot.reOp (b i) =
          (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.rePart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.rePart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i) -
          (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.imPart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.imPart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i) := by
        simp [A_tot, ComplexL2Op.comp, ComplexL2Op.ofReal, complexSlabMarkOpL2]
      rw [hA, inner_sub_right]
    simp_rw [hre_term]
    exact (hsum_rr.tsum_sub hsum_ii).symm
  · have him_int : (∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
        novTime3ComplexSlabMark l a₂ hbound M₂ U ∂(YM.Wilson.law NovSUtwo l β)).im =
        ∫ U, (novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
          novTime3ComplexSlabMark l a₂ hbound M₂ U).im ∂(YM.Wilson.law NovSUtwo l β) :=
      (Complex.imCLM.integral_comp_comm hint_c).symm
    rw [him_int, Complex.div_ofReal_im]
    have him_fn : (fun U => (novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
        novTime3ComplexSlabMark l a₂ hbound M₂ U).im) =
        fun U => novTime3SlabMark l a₁ (by omega) M₁.rePart U * novTime3SlabMark l a₂ hbound M₂.imPart U +
          novTime3SlabMark l a₁ (by omega) M₁.imPart U * novTime3SlabMark l a₂ hbound M₂.rePart U := by
      funext U; simp [novTime3ComplexSlabMark, Complex.mul_im]
    rw [him_fn, integral_add hint_ri hint_ir, htr_ri, htr_ir, ← add_div]
    congr 1
    change _ = ∑' i, ⟪b i, A_tot.imOp (b i)⟫
    have him_term : ∀ i, ⟪b i, A_tot.imOp (b i)⟫ =
        ⟪b i, (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.rePart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.imPart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i)⟫ +
        ⟪b i, (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.imPart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.rePart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i)⟫ := by
      intro i
      have hA : A_tot.imOp (b i) =
          (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.rePart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.imPart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i) +
          (gaugeProjL2 S ∘L (slabMarkOpL2 S β M₁.imPart ∘L ((transferOpL2 S β) ^ Δ₁) ∘L slabMarkOpL2 S β M₂.rePart) ∘L ((transferOpL2 S β) ^ R_wrap)) (b i) := by
        simp [A_tot, ComplexL2Op.comp, ComplexL2Op.ofReal, complexSlabMarkOpL2]
      rw [hA, inner_add_right]
    simp_rw [him_term]
    exact (hsum_ri.tsum_add hsum_ir).symm

/-- **Public `YangMills.wilsonLaw` Complex Two-Slab Cyclic Trace Ratio on Native `YM.timeAxis = 3` (`L ≥ 3`, all `β : ℝ`).** -/
theorem yangMills_wilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    {w₁ w₂ : ℕ} (M₁ : ComplexSlabMark (NovSpatialTorus l) w₁)
    (M₂ : ComplexSlabMark (NovSpatialTorus l) w₂)
    {a₁ a₂ : ℕ} (hord : a₁ + w₁ ≤ a₂) (hbound : a₂ + w₂ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let Δ₁ := a₂ - (a₁ + w₁)
    let R_wrap := l.val - (a₂ + w₂ - a₁)
    let A_tot : ComplexL2Op S :=
      (ComplexL2Op.ofReal (gaugeProjL2 S)).comp
        (((complexSlabMarkOpL2 S β M₁).comp
          ((ComplexL2Op.ofReal ((transferOpL2 S β) ^ Δ₁)).comp (complexSlabMarkOpL2 S β M₂))).comp
          (ComplexL2Op.ofReal ((transferOpL2 S β) ^ R_wrap)))
    ∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ (hg ▸ U) *
          novTime3ComplexSlabMark l a₂ hbound M₂ (hg ▸ U)
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      A_tot.trace b /
        ((∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫ : ℝ) : ℂ) := by
  have hcast : ∀ {G : YM.Gauge} (hG : G = NovSUtwo),
      ∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ (hG ▸ U) *
            novTime3ComplexSlabMark l a₂ hbound M₂ (hG ▸ U) ∂(YM.Wilson.law G l β) =
        ∫ U, novTime3ComplexSlabMark l a₁ (by omega) M₁ U *
            novTime3ComplexSlabMark l a₂ hbound M₂ U ∂(YM.Wilson.law NovSUtwo l β) := by
    intro G hG; subst hG; rfl
  rw [YangMills.law_eq l β]
  change ∫ U : YM.Wilson.Config g.core l,
      novTime3ComplexSlabMark l a₁ (by omega) M₁ (hg ▸ U) *
        novTime3ComplexSlabMark l a₂ hbound M₂ (hg ▸ U) ∂(YM.Wilson.law g.core l β) = _
  rw [hcast hg]
  exact novWilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio l hl β M₁ M₂ hord hbound b

end MainWilsonTraceComposition

-- ============================================================================
-- Part 2E: Reflected-Adjoint Two-Slab Spectral Expansion (`0 ≤ β`, `Δt ≥ 1` & `Δt = 0`)
-- ============================================================================

section ReflectedTwoSlabSpectral

variable {S : SpatialSlice}

/-- Helper: evaluate the physical trace `∑' x, ⟪b x, (P_phys ∘ A ∘ T^R) (b x)⟫` in the
canonical physical eigenbasis `b = b_pos ⊕ b_ker ⊕ b_perp` for any `0 ≤ β`, `R ≥ 1`, and any
bounded linear operator `A` on `L²(sliceHaar S)` preserving `physSubspace S`. -/
theorem physTrace_eq_tsum_physPosIdx {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R)
    (A : L2Slice S →L[ℝ] L2Slice S)
    (hA_phys : ∀ v : physSubspace S, A (v : L2Slice S) ∈ physSubspace S)
    (hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (L2Slice S)),
      Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R)) (b x)⟫|)) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (L2Slice S)),
      (∑' x, ⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R)) (b x)⟫) =
        ∑' i : physPosIdx S hβ,
          (physEigenval S hβ i.1) ^ R *
            ⟪(physEigenvec S hβ i.1 : L2Slice S), A (physEigenvec S hβ i.1 : L2Slice S)⟫ ∧
      ∀ (L : ℕ), 2 ≤ L →
        (∑' x, ⟪b x, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ L)) (b x)⟫) =
          ∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ L := by
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b_phys := combineSubspaceOrthoBasis K b_pos b_ker
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  let b := combinePhysOrthoBasis S b_phys b_perp
  have hpow_eig : ∀ (n m : ℕ),
      ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
    intro n m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hT_pow_ker : ∀ (m : ℕ) (_hm : 1 ≤ m) (j : w_ker),
      ((transferOpL2 S β) ^ m) ((b_ker j : physSubspace S) : L2Slice S) = 0 := by
    intro m hm j
    rw [← physTransferOpL2_pow_coe S β m (b_ker j : physSubspace S)]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h0 : physTransferOpL2 S β (b_ker j : physSubspace S) = 0 := (b_ker j).2
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h0, map_zero,
      Submodule.coe_zero]
  have heval_general : ∀ (B : L2Slice S →L[ℝ] L2Slice S)
      (hB_phys : ∀ v : physSubspace S, B (v : L2Slice S) ∈ physSubspace S)
      (m : ℕ) (hm : 1 ≤ m)
      (hB_sum : Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b x)⟫|)),
      (∑' x, ⟪b x, (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b x)⟫) =
        ∑' i : physPosIdx S hβ,
          (physEigenval S hβ i.1) ^ m *
            ⟪(physEigenvec S hβ i.1 : L2Slice S), B (physEigenvec S hβ i.1 : L2Slice S)⟫ := by
    intro B hB_phys m hm hB_sum
    have hsum1 := hB_sum.of_abs
    have hsp1 := (hsum1.comp_injective Sum.inl_injective).tsum_sum (hsum1.comp_injective Sum.inr_injective)
    change ∑' x, ⟪b x, (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b x)⟫ = _
    rw [hsp1]
    have hperp0 : ∀ j : w_perp,
        ⟪b (Sum.inr j), (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b (Sum.inr j))⟫ = 0 := fun j => by
      have hbi : b (Sum.inr j) = (b_perp j : L2Slice S) := by simp [b, combinePhysOrthoBasis]
      rw [hbi]
      have hmem : (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b_perp j : L2Slice S) ∈ physSubspace S := by
        change gaugeProjL2 S _ ∈ physSubspace S
        exact (mem_physSubspace_iff S _).mpr (ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) _)
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (physSubspace S) (b_perp j : L2Slice S)).mp (b_perp j).2 _ hmem
    have hsum_inl := hsum1.comp_injective Sum.inl_injective
    have hsp2 := (hsum_inl.comp_injective Sum.inl_injective).tsum_sum
      (hsum_inl.comp_injective Sum.inr_injective)
    dsimp only [Function.comp_apply] at hsp2
    rw [tsum_congr hperp0, tsum_zero, add_zero, hsp2]
    have hker0 : ∀ j : w_ker,
        ⟪b (Sum.inl (Sum.inr j)), (gaugeProjL2 S ∘L B ∘L ((transferOpL2 S β) ^ m)) (b (Sum.inl (Sum.inr j)))⟫ = 0 := fun j => by
      have hbi : b (Sum.inl (Sum.inr j)) = ((b_ker j : physSubspace S) : L2Slice S) := by
        simp [b, combinePhysOrthoBasis, b_phys, combineSubspaceOrthoBasis]
      rw [hbi]
      change ⟪_, gaugeProjL2 S (B (((transferOpL2 S β) ^ m) ((b_ker j : physSubspace S) : L2Slice S)))⟫ = 0
      rw [hT_pow_ker m hm j, map_zero, map_zero, inner_zero_right]
    rw [tsum_congr hker0, tsum_zero, add_zero]
    refine tsum_congr fun i => ?_
    have hbi : b (Sum.inl (Sum.inl i)) = (physEigenvec S hβ i.1 : L2Slice S) := by
      simp [b, combinePhysOrthoBasis, b_phys, combineSubspaceOrthoBasis, hb_pos]
    rw [hbi]
    change ⟪(physEigenvec S hβ i.1 : L2Slice S),
      gaugeProjL2 S (B (((transferOpL2 S β) ^ m) (physEigenvec S hβ i.1 : L2Slice S)))⟫ = _
    rw [← physTransferOpL2_pow_coe S β m (physEigenvec S hβ i.1), hpow_eig i.1 m,
      Submodule.coe_smul, map_smul, map_smul,
      (mem_physSubspace_iff S _).mp (hB_phys (physEigenvec S hβ i.1)),
      real_inner_smul_right]
  refine ⟨_, b, heval_general A hA_phys R hR (hsum b), fun L hL => ?_⟩
  haveI : NeZero L := ⟨by omega⟩
  have h1_sum : Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L (1 : L2Slice S →L[ℝ] L2Slice S) ∘L ((transferOpL2 S β) ^ L)) (b x)⟫|) := by
    have htr := (phys_transferOp_pow_trace_eq_seamGauge S β L hL b).1
    simpa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using htr
  have hZ := heval_general (1 : L2Slice S →L[ℝ] L2Slice S) (fun v => v.2) L (by omega) h1_sum
  have hZ_lhs : (∑' x, ⟪b x, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ L)) (b x)⟫) =
      ∑' x, ⟪b x, (gaugeProjL2 S ∘L (1 : L2Slice S →L[ℝ] L2Slice S) ∘L ((transferOpL2 S β) ^ L)) (b x)⟫ := by
    refine tsum_congr fun x => ?_; rfl
  rw [hZ_lhs, hZ]
  refine tsum_congr fun i => ?_
  have hnorm1 : ⟪(physEigenvec S hβ i.1 : L2Slice S), (physEigenvec S hβ i.1 : L2Slice S)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← Submodule.coe_norm, hspec.2.2.2.2.1.1 i, one_pow]
  change (physEigenval S hβ i.1) ^ L * ⟪(physEigenvec S hβ i.1 : L2Slice S), (physEigenvec S hβ i.1 : L2Slice S)⟫ = _
  rw [hnorm1, mul_one]

/-- Helper: for `0 ≤ β`, `m ≥ 1`, and any `v : physSubspace S`,
`⟪v, ((physTransferOpL2 S β) ^ m) v⟫ = ∑' j : physPosIdx S hβ, r_j^m * ⟪φ_j, v⟫²`. -/
theorem physTransferOpL2_pow_inner_spectral {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m)
    (v : physSubspace S) :
    ⟪v, ((physTransferOpL2 S β) ^ m) v⟫ =
      ∑' j : physPosIdx S hβ,
        (physEigenval S hβ j.1) ^ m * ⟪physEigenvec S hβ j.1, v⟫ ^ 2 := by
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b := combineSubspaceOrthoBasis K b_pos b_ker
  have hpow_eig : ∀ (n k : ℕ),
      ((physTransferOpL2 S β) ^ k) (physEigenvec S hβ n) =
        (physEigenval S hβ n) ^ k • physEigenvec S hβ n := by
    intro n k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
  have hpow_sa : ∀ (k : ℕ) (x y : physSubspace S),
      ⟪((physTransferOpL2 S β) ^ k) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ k) y⟫ := by
    intro k
    induction k with
    | zero => intro x y; simp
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
  have hhs : HasSum (fun i => ⟪(b.repr v) i, (b.repr (((physTransferOpL2 S β) ^ m) v)) i⟫)
      ⟪b.repr v, b.repr (((physTransferOpL2 S β) ^ m) v)⟫ :=
    lp.hasSum_inner (b.repr v) (b.repr (((physTransferOpL2 S β) ^ m) v))
  rw [LinearIsometryEquiv.inner_map_map] at hhs
  have hhs' : HasSum (fun i => ⟪b i, v⟫ * ⟪b i, ((physTransferOpL2 S β) ^ m) v⟫)
      ⟪v, ((physTransferOpL2 S β) ^ m) v⟫ := by
    refine hhs.congr_fun fun i => ?_
    rw [RCLike.inner_apply, conj_trivial, b.repr_apply_apply, b.repr_apply_apply, mul_comm]
  rw [← hhs'.tsum_eq,
    (hhs'.summable.comp_injective Sum.inl_injective).tsum_sum
      (hhs'.summable.comp_injective Sum.inr_injective)]
  have hker0 : ∀ j : w_ker,
      ⟪b (Sum.inr j), v⟫ * ⟪b (Sum.inr j), ((physTransferOpL2 S β) ^ m) v⟫ = 0 := fun j => by
    rw [combineSubspaceOrthoBasis_inr K b_pos b_ker j, ← hpow_sa m]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h0 : physTransferOpL2 S β (b_ker j : physSubspace S) = 0 := (b_ker j).2
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h0, map_zero,
      inner_zero_left, mul_zero]
  rw [tsum_congr hker0, tsum_zero, add_zero]
  refine tsum_congr fun j => ?_
  rw [combineSubspaceOrthoBasis_inl K b_pos b_ker j, hb_pos j, ← hpow_sa m, hpow_eig j.1 m]
  have hsmul : ⟪(physEigenval S hβ j.1) ^ m • physEigenvec S hβ j.1, v⟫ =
      (physEigenval S hβ j.1) ^ m * ⟪physEigenvec S hβ j.1, v⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
  rw [hsmul]; ring

theorem reflectedSlab_inner_spectral (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    {w d : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    (hd : 1 ≤ d) (i : physPosIdx S hβ) :
    ⟪(physEigenvec S hβ i.1 : L2Slice S), slabMarkOpL2 S β (reflectSlabMark S M)
        (((transferOpL2 S β) ^ d) (slabMarkOpL2 S β M (physEigenvec S hβ i.1 : L2Slice S)))⟫ =
      ∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ d *
        ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2 := by
  rw [real_inner_comm, slabMarkOpL2_adjoint S β M hM, real_inner_comm]
  have h1 : slabMarkOpL2 S β M (physEigenvec S hβ i.1 : L2Slice S) =
      (slabMarkPhysOp S β M hM (physEigenvec S hβ i.1) : L2Slice S) := rfl
  rw [h1, ← physTransferOpL2_pow_coe S β d, ← Submodule.coe_inner]
  exact physTransferOpL2_pow_inner_spectral hβ hd (slabMarkPhysOp S β M hM (physEigenvec S hβ i.1))

/-- **MAIN THEOREM 5 (Reflected-Adjoint Two-Slab Spectral Expansion for `Δt ≥ 1`, `0 ≤ β`, native `YM.timeAxis = 3`):**
for ANY gauge-invariant `w`-step slab mark `M`, placed as `(M^θ, M)` on `[a₁, a₁ + w]` and
`[a₂, a₂ + w]` with gap `Δt = a₂ - (a₁ + w) ≥ 1` and wrap-around `R_wrap = l.val - (a₂ + w - a₁) ≥ 1`,
the periodic Wilson expectation equals the manifestly nonnegative physical eigenbasis ratio
`∑' i, r_i^{R_wrap} * (∑' j, r_j^{Δt} * ⟪φ_j, A_M φ_i⟫²) / ∑' i, r_i^L`! -/
theorem novWilsonLaw_time3_reflectedTwoSlab_spectral_pos (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    {a₁ a₂ : ℕ} (hgap : a₁ + w < a₂) (hbound : a₂ + w < l.val) :
    let S := NovSpatialTorus l
    let Δt := a₂ - (a₁ + w)
    let R_wrap := l.val - (a₂ + w - a₁)
    ∫ U, novTime3SlabMark l a₁ (by omega) (reflectSlabMark S M) U *
          novTime3SlabMark l a₂ hbound M U ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ R_wrap *
          (∑' j : physPosIdx S hβ,
            (physEigenval S hβ j.1) ^ Δt *
              ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2)) /
      (∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ l.val) := by
  intro S Δt R_wrap
  have hMθ : IsSlabGaugeInvariant S (reflectSlabMark S M) := hM.reflect
  let C : SlabChain S := SlabChain.cons (reflectSlabMark S M) hMθ Δt (SlabChain.single M hM)
  have hspan : C.span = a₂ + w - a₁ := by simp [C, SlabChain.span, Δt]; omega
  let A : L2Slice S →L[ℝ] L2Slice S :=
    slabMarkOpL2 S β (reflectSlabMark S M) ∘L ((transferOpL2 S β) ^ Δt) ∘L slabMarkOpL2 S β M
  have hA_phys : ∀ v : physSubspace S, A (v : L2Slice S) ∈ physSubspace S := fun v => by
    change slabMarkOpL2 S β (reflectSlabMark S M) (((transferOpL2 S β) ^ Δt) (slabMarkOpL2 S β M (v : L2Slice S))) ∈ physSubspace S
    have h1 : slabMarkOpL2 S β M (v : L2Slice S) = (slabMarkPhysOp S β M hM v : L2Slice S) := rfl
    rw [h1, ← physTransferOpL2_pow_coe S β Δt (slabMarkPhysOp S β M hM v)]
    exact (slabMarkPhysOp S β (reflectSlabMark S M) hMθ (((physTransferOpL2 S β) ^ Δt) (slabMarkPhysOp S β M hM v))).2
  have hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (L2Slice S)),
      Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R_wrap)) (b x)⟫|) := fun b => by
    have h := (C.periodicIntegral_eq_physTrace S β l.val hl (by rw [hspan]; omega) b).1
    simpa only [C, SlabChain.opL2, hspan, A, R_wrap] using h
  obtain ⟨ι, b, hnum, hden⟩ := physTrace_eq_tsum_physPosIdx hβ (by omega : 1 ≤ R_wrap) A hA_phys hsum
  have hbase := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β
    (reflectSlabMark S M) hMθ M hM (a₁ := a₁) (a₂ := a₂) (by omega) hbound b
  rw [hbase, hnum, hden l.val (by omega)]
  congr 1
  refine tsum_congr fun i => ?_
  congr 1
  exact reflectedSlab_inner_spectral S hβ M hM (by omega : 1 ≤ Δt) i

/-- Unnormalized reflected moment on the actual rectangular all-links Wilson cylinder.
The spatial slice is fixed while the temporal period varies independently. -/
noncomputable def reflectedSlabCylinderIntegral (S : SpatialSlice) (β : ℝ) {w : ℕ}
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    (R d : ℕ) [NeZero R] (hfit : 2 * w + d < R) : ℝ :=
  let C := SlabChain.cons (reflectSlabMark S M) hM.reflect d (SlabChain.single M hM)
  ∫ p : (Fin R → SpatialConfig S) × PeriodicTemporalConfig S R,
    C.evalAllLinks R 0 (by simp [C, SlabChain.span]; omega) p.1 p.2 *
      Real.exp (β * full4DPeriodicWilsonAction S R p.1 p.2)
    ∂(full4DPeriodicHaar S R)

/-- The rectangular reflected integral has the positive physical transfer
expansion at its own temporal period. -/
theorem reflectedSlabCylinderIntegral_eq_spectral (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    {w : ℕ} (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {R d : ℕ} [NeZero R] (hR : 3 ≤ R) (hd : 1 ≤ d) (hfit : 2 * w + d < R) :
    reflectedSlabCylinderIntegral S β M hM R d hfit =
      ∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ (R - 2 * w - d) *
        (∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ d *
          ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2) := by
  let Δt := d
  let R_wrap := R - 2 * w - d
  change _ = ∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ R_wrap *
    (∑' j : physPosIdx S hβ, (physEigenval S hβ j.1) ^ Δt *
      ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2)
  have hMθ : IsSlabGaugeInvariant S (reflectSlabMark S M) := hM.reflect
  let C : SlabChain S := SlabChain.cons (reflectSlabMark S M) hMθ Δt (SlabChain.single M hM)
  have hspan : C.span = 2 * w + Δt := by simp [C, SlabChain.span, Δt]; omega
  let A : L2Slice S →L[ℝ] L2Slice S :=
    slabMarkOpL2 S β (reflectSlabMark S M) ∘L ((transferOpL2 S β) ^ Δt) ∘L slabMarkOpL2 S β M
  have hA_phys : ∀ v : physSubspace S, A (v : L2Slice S) ∈ physSubspace S := fun v => by
    change slabMarkOpL2 S β (reflectSlabMark S M) (((transferOpL2 S β) ^ Δt) (slabMarkOpL2 S β M (v : L2Slice S))) ∈ physSubspace S
    have h1 : slabMarkOpL2 S β M (v : L2Slice S) = (slabMarkPhysOp S β M hM v : L2Slice S) := rfl
    rw [h1, ← physTransferOpL2_pow_coe S β Δt (slabMarkPhysOp S β M hM v)]
    exact (slabMarkPhysOp S β (reflectSlabMark S M) hMθ (((physTransferOpL2 S β) ^ Δt) (slabMarkPhysOp S β M hM v))).2
  have hwrap : R - (2 * w + Δt) = R_wrap := by dsimp [R_wrap, Δt]; omega
  have hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (L2Slice S)),
      Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R_wrap)) (b x)⟫|) := fun b => by
    have h := (C.periodicIntegral_eq_physTrace S β R hR (by rw [hspan]; omega) b).1
    simpa only [C, SlabChain.opL2, hspan, hwrap, A] using h
  obtain ⟨ι, b, hnum, _⟩ := physTrace_eq_tsum_physPosIdx hβ (by dsimp [R_wrap]; omega : 1 ≤ R_wrap) A hA_phys hsum
  have hbase := (C.periodicIntegral_eq_physTrace S β R hR (by rw [hspan]; dsimp [Δt]; omega) b).2
  change reflectedSlabCylinderIntegral S β M hM R d hfit = _ at hbase
  simp only [C, SlabChain.opL2, hspan, hwrap] at hbase
  rw [hbase, hnum]
  refine tsum_congr fun i => ?_
  congr 1
  exact reflectedSlab_inner_spectral S hβ M hM (by omega : 1 ≤ Δt) i

#print axioms reflectedSlabCylinderIntegral_eq_spectral

/-- **MAIN THEOREM 6 (Reflected-Adjoint Two-Slab Zero-Separation Endpoint Spectral Expansion, `Δt = 0`, `0 ≤ β`):**
when `a₂ = a₁ + w` (adjacent reflected slabs, `Δt = 0`, `T^0 = I`, `R_wrap = l.val - 2 * w ≥ 1`),
the numerator equals `∑' i, r_i^{R_wrap} * ‖A_M φ_i‖²`, AND decomposes explicitly as the
positive-spectrum Parseval sum PLUS a nonnegative `ker(T)` remainder (no silent truncation of
zero-eigenvalue intermediate states!). -/
theorem novWilsonLaw_time3_reflectedTwoSlab_spectral_zeroSep (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M)
    {a₁ : ℕ} (hbound : a₁ + w + w < l.val) :
    let S := NovSpatialTorus l
    let R_wrap := l.val - (a₁ + w + w - a₁)
    (∫ U, novTime3SlabMark l a₁ (by omega) (reflectSlabMark S M) U *
          novTime3SlabMark l (a₁ + w) hbound M U ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ R_wrap *
          ‖slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)‖ ^ 2) /
      (∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ l.val)) ∧
    (∀ i : physPosIdx S hβ,
      ∃ kerRem : ℝ, 0 ≤ kerRem ∧
        ‖slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)‖ ^ 2 =
          (∑' j : physPosIdx S hβ,
            ⟪physEigenvec S hβ j.1, slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2) +
          kerRem) := by
  intro S R_wrap
  constructor
  · have hMθ : IsSlabGaugeInvariant S (reflectSlabMark S M) := hM.reflect
    let C : SlabChain S := SlabChain.cons (reflectSlabMark S M) hMθ 0 (SlabChain.single M hM)
    have hspan : C.span = a₁ + w + w - a₁ := by simp [C, SlabChain.span]; omega
    let A : L2Slice S →L[ℝ] L2Slice S :=
      slabMarkOpL2 S β (reflectSlabMark S M) ∘L ((transferOpL2 S β) ^ 0) ∘L slabMarkOpL2 S β M
    have hA_phys : ∀ v : physSubspace S, A (v : L2Slice S) ∈ physSubspace S := fun v => by
      dsimp only [A, ContinuousLinearMap.comp_apply]
      rw [pow_zero, one_apply_eq_self]
      have h1 : slabMarkOpL2 S β M (v : L2Slice S) = (slabMarkPhysOp S β M hM v : L2Slice S) := rfl
      rw [h1]
      exact (slabMarkPhysOp S β (reflectSlabMark S M) hMθ (slabMarkPhysOp S β M hM v)).2
    have hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (L2Slice S)),
        Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R_wrap)) (b x)⟫|) := fun b => by
      have h := (C.periodicIntegral_eq_physTrace S β l.val hl (by rw [hspan]; omega) b).1
      simpa only [C, SlabChain.opL2, hspan, A, R_wrap] using h
    obtain ⟨ι, b, hnum, hden⟩ := physTrace_eq_tsum_physPosIdx hβ (by omega : 1 ≤ R_wrap) A hA_phys hsum
    have hbase := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β
      (reflectSlabMark S M) hMθ M hM (le_refl (a₁ + w)) hbound b
    have hΔ0 : a₁ + w - (a₁ + w) = 0 := Nat.sub_self _
    rw [hΔ0] at hbase
    rw [hbase, hnum, hden l.val (by omega)]
    congr 1
    refine tsum_congr fun i => ?_
    congr 1
    dsimp only [A, ContinuousLinearMap.comp_apply]
    rw [pow_zero, one_apply_eq_self, real_inner_comm, slabMarkOpL2_adjoint S β M hM,
      real_inner_self_eq_norm_sq]
    rfl
  · intro i
    obtain ⟨_, _, ι_ker, b_ker, _, hsplit⟩ :=
      physTransferOpL2_endpoint_parseval_split S hβ (slabMarkPhysOp S β M hM (physEigenvec S hβ i.1))
    exact ⟨∑' j : ι_ker, ⟪(b_ker j : physSubspace S), slabMarkPhysOp S β M hM (physEigenvec S hβ i.1)⟫ ^ 2,
      tsum_nonneg fun j => sq_nonneg _, hsplit⟩

end ReflectedTwoSlabSpectral

-- ============================================================================
-- Section 3: Concrete 3-Ordered Single-Slice Spectator Cyclic Trace (`YM.timeAxis = 3`)
--            & Concrete `d_slab = 0` / `d_slab = 1` Instantiations
-- ============================================================================

section ThreeSliceSpectatorAndConcreteInstantiations

variable {S : SpatialSlice}

/-- Embed any single-slice bounded measurable observable (`d_slab = 0`) as a `w = 0`
`BoundedSlabMark`. -/
def singleSliceToSlabMark (f : BoundedMeasurableObs (SpatialConfig S)) : BoundedSlabMark S 0 where
  toFun := fun U _ => f (U 0)
  measurable' := f.measurable'.comp ((measurable_pi_apply 0).comp measurable_fst)
  bound := max 0 (Classical.choose f.bounded')
  bound_nonneg := le_max_left _ _
  abs_le := fun U _ => (Classical.choose_spec f.bounded' (U 0)).trans (le_max_right _ _)

lemma singleSliceToSlabMark_gaugeInvariant (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) :
    IsSlabGaugeInvariant S (singleSliceToSlabMark f) := by
  intro g U _
  exact hf (g 0) (U 0)

lemma slabMarkOpL2_singleSliceToSlabMark (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    slabMarkOpL2 S β (singleSliceToSlabMark f) = sliceMulOpL2 S f := by
  change sliceMulOpL2 S (zeroSlabToObs S (singleSliceToSlabMark f)) = sliceMulOpL2 S f
  congr 1

lemma novTime3SlabMark_singleSliceToSlabMark (l : ℕ+) (t : ℕ) (ht : t < l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (U : YM.Wilson.Config NovSUtwo l) :
    novTime3SlabMark l t (by omega) (singleSliceToSlabMark f) U =
      novTime3SliceMark l ⟨t, ht⟩ f U := by
  unfold novTime3SlabMark novSlabMark singleSliceToSlabMark novTime3SliceMark
  rfl

/-- Embed any two-slice bounded measurable mark (`d_slab = 1`) as a `w = 1`
`BoundedSlabMark`. -/
def twoSliceToSlabMark (F : BoundedTwoSliceMark S) : BoundedSlabMark S 1 where
  toFun := fun U V => F.toFun (U 0) (V 0) (U 1)
  measurable' := by
    have hm : Measurable (fun p : (Fin 2 → SpatialConfig S) × (Fin 1 → GaugeGroup S) =>
        ((p.1 0, p.2 0), p.1 1)) :=
      (((measurable_pi_apply (0 : Fin 2)).comp measurable_fst).prodMk
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)).prodMk
          ((measurable_pi_apply (1 : Fin 2)).comp measurable_fst)
    exact F.measurable'.comp hm
  bound := F.bound
  bound_nonneg := F.bound_nonneg
  abs_le := fun U V => F.abs_le (U 0) (V 0) (U 1)

lemma twoSliceToSlabMark_gaugeInvariant (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) :
    IsSlabGaugeInvariant S (twoSliceToSlabMark F) := by
  intro g U V
  simpa [twoSliceToSlabMark] using hF (g 0) (g 1) (U 0) (V 0) (U 1)

lemma novTime3SlabMark_twoSliceToSlabMark (l : ℕ+) (t : ℕ) (ht : t + 1 < l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (U : YM.Wilson.Config NovSUtwo l) :
    novTime3SlabMark l t ht (twoSliceToSlabMark F) U =
      novTime3TwoSliceMark l ⟨t, by omega⟩ F U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have h1val : (1 : Fin l.val).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  unfold novTime3SlabMark novSlabMark twoSliceToSlabMark novTime3TwoSliceMark
  have hidx1 : (⟨t + (1 : Fin 2).val, by omega⟩ : Fin l.val) = (⟨t, by omega⟩ : Fin l.val) + 1 := by
    ext; rw [Fin.val_add, h1val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  have hidx0 : (⟨t + (0 : Fin 2).val, by omega⟩ : Fin l.val) = ⟨t, by omega⟩ := by ext; simp
  have hidx0v : (⟨t + (0 : Fin 1).val, by omega⟩ : Fin l.val) = ⟨t, by omega⟩ := by ext; simp
  change F.toFun (novTime3SliceCfg l ⟨t + (0 : Fin 2).val, _⟩ U)
      (novTime3TemporalSliceCfg l ⟨t + (0 : Fin 1).val, _⟩ U)
      (novTime3SliceCfg l ⟨t + (1 : Fin 2).val, _⟩ U) = _
  rw [hidx0, hidx0v, hidx1]

/-- **MAIN THEOREM 7 (Concrete 3-Ordered Single-Slice-Mark Spectator Cyclic Trace on Native `YM.timeAxis = 3`):**
for `L ≥ 3`, ANY `β : ℝ`, three strictly ordered time slices `0 ≤ t₁ < t₂ < t₃ < L`, two
gauge-invariant single-slice marks `F₁, F₂` at `t₁, t₂`, and an explicit gauge-invariant phase
spectator mark `S_spec` at `t₃`, the periodic Wilson expectation on `YM.Wilson.law` equals the
exact cyclic operator-trace ratio retaining the integrated Polyakov seam `P_phys = gaugeProjL2 S`
(with exact gap arithmetic `(t₂ - t₁) + (t₃ - t₂) + (L - (t₃ - t₁)) = L`, and ZERO assumption
that the trace reduces to a positive selected-vacuum diagonal!). -/
theorem novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F₁ F₂ S_spec : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hF₁ : IsGaugeInvariantObs (NovSpatialTorus l) F₁)
    (hF₂ : IsGaugeInvariantObs (NovSpatialTorus l) F₂)
    (hS : IsGaugeInvariantObs (NovSpatialTorus l) S_spec)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3L : t₃ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let Δ₁ := t₂ - t₁
    let Δ₂ := t₃ - t₂
    let R_wrap := l.val - (t₃ - t₁)
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
          (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U *
           novTime3SliceMark l ⟨t₃, h3L⟩ S_spec U) ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L
          (sliceMulOpL2 S F₁ ∘L ((transferOpL2 S β) ^ Δ₁) ∘L
            (sliceMulOpL2 S F₂ ∘L ((transferOpL2 S β) ^ Δ₂) ∘L sliceMulOpL2 S S_spec)) ∘L
          ((transferOpL2 S β) ^ R_wrap)) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫) := by
  intro S Δ₁ Δ₂ R_wrap
  let C : SlabChain S :=
    SlabChain.cons (singleSliceToSlabMark F₁) (singleSliceToSlabMark_gaugeInvariant F₁ hF₁) Δ₁
      (SlabChain.cons (singleSliceToSlabMark F₂) (singleSliceToSlabMark_gaugeInvariant F₂ hF₂) Δ₂
        (SlabChain.single (singleSliceToSlabMark S_spec) (singleSliceToSlabMark_gaugeInvariant S_spec hS)))
  have hspan : C.span = t₃ - t₁ := by simp [C, SlabChain.span, Δ₁, Δ₂]; omega
  have hha : t₁ + C.span < l.val := by omega
  have hmain := novWilsonLaw_time3_multiSlab_eq_physTrace_ratio l hl β t₁ C hha b
  have heval : ∀ U : YM.Wilson.Config NovSUtwo l,
      C.evalTime3 l t₁ hha U =
        novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
          (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U *
           novTime3SliceMark l ⟨t₃, h3L⟩ S_spec U) := by
    intro U
    unfold SlabChain.evalTime3 SlabChain.evalNov
    have h1 := novTime3SlabMark_singleSliceToSlabMark l t₁ (by omega) F₁ U
    have h2 := novTime3SlabMark_singleSliceToSlabMark l t₂ (by omega) F₂ U
    have h3 := novTime3SlabMark_singleSliceToSlabMark l t₃ h3L S_spec U
    have hcongr_sl : ∀ {c1 c2 : ℕ} (h : c1 = c2) (h1 : c1 + 0 < l.val) (h2 : c2 + 0 < l.val)
        (f : BoundedMeasurableObs (SpatialConfig S)),
        novSlabMark l c1 h1 (singleSliceToSlabMark f) ((permCfgEquiv timeAxisPerm l) U) =
          novSlabMark l c2 h2 (singleSliceToSlabMark f) ((permCfgEquiv timeAxisPerm l) U) := by
      rintro c1 _ rfl _ _ _; rfl
    change novTime3SlabMark l t₁ (by omega) (singleSliceToSlabMark F₁) U *
        (novSlabMark l (t₁ + 0 + Δ₁) _ (singleSliceToSlabMark F₂) ((permCfgEquiv timeAxisPerm l) U) *
         novSlabMark l (t₁ + 0 + Δ₁ + 0 + Δ₂) _ (singleSliceToSlabMark S_spec) ((permCfgEquiv timeAxisPerm l) U)) = _
    rw [h1, hcongr_sl (by omega : t₁ + 0 + Δ₁ = t₂) _ (by omega) F₂,
      hcongr_sl (by omega : t₁ + 0 + Δ₁ + 0 + Δ₂ = t₃) _ (by omega) S_spec]
    change novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
        (novTime3SlabMark l t₂ (by omega) (singleSliceToSlabMark F₂) U *
         novTime3SlabMark l t₃ (by omega) (singleSliceToSlabMark S_spec) U) = _
    rw [h2, h3]
  simp_rw [heval] at hmain
  simpa only [C, SlabChain.opL2, hspan, slabMarkOpL2_singleSliceToSlabMark] using hmain

/-- **Public `YangMills.wilsonLaw` 3-Ordered Single-Slice Spectator Cyclic Trace on Native `YM.timeAxis = 3`.** -/
theorem yangMills_wilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F₁ F₂ S_spec : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hF₁ : IsGaugeInvariantObs (NovSpatialTorus l) F₁)
    (hF₂ : IsGaugeInvariantObs (NovSpatialTorus l) F₂)
    (hS : IsGaugeInvariantObs (NovSpatialTorus l) S_spec)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3L : t₃ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let Δ₁ := t₂ - t₁
    let Δ₂ := t₃ - t₂
    let R_wrap := l.val - (t₃ - t₁)
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ (hg ▸ U) *
          (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ (hg ▸ U) *
           novTime3SliceMark l ⟨t₃, h3L⟩ S_spec (hg ▸ U))
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L
          (sliceMulOpL2 S F₁ ∘L ((transferOpL2 S β) ^ Δ₁) ∘L
            (sliceMulOpL2 S F₂ ∘L ((transferOpL2 S β) ^ Δ₂) ∘L sliceMulOpL2 S S_spec)) ∘L
          ((transferOpL2 S β) ^ R_wrap)) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫) := by
  have hcast : ∀ {G : YM.Gauge} (hG : G = NovSUtwo),
      ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ (hG ▸ U) *
            (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ (hG ▸ U) *
             novTime3SliceMark l ⟨t₃, h3L⟩ S_spec (hG ▸ U)) ∂(YM.Wilson.law G l β) =
        ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
            (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U *
             novTime3SliceMark l ⟨t₃, h3L⟩ S_spec U) ∂(YM.Wilson.law NovSUtwo l β) := by
    intro G hG; subst hG; rfl
  rw [YangMills.law_eq l β]
  change ∫ U : YM.Wilson.Config g.core l,
      novTime3SliceMark l ⟨t₁, by omega⟩ F₁ (hg ▸ U) *
        (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ (hg ▸ U) *
         novTime3SliceMark l ⟨t₃, h3L⟩ S_spec (hg ▸ U)) ∂(YM.Wilson.law g.core l β) = _
  rw [hcast hg]
  exact novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio l hl β F₁ F₂ S_spec hF₁ hF₂ hS h12 h23 h3L b

/-- **3-Ordered Single-Slice Spectator Physical-Eigenbasis Expansion (`0 ≤ β`, native `YM.timeAxis = 3`):**
explicitly displays the full physical-spectrum sum `∑' i, r_i^{R_wrap} * ⟪φ_i, M_{F₁} T^{Δ₁} M_{F₂} T^{Δ₂} M_{S_spec} φ_i⟫ / ∑' i, r_i^L`.
Note that for a general (non-constant) phase spectator `S_spec`, this periodic seam trace ratio
involves ALL physical eigenstates `φ_i` weighted by `r_i^{R_wrap}` and cross-couplings through
`M_{S_spec}`, and is NOT a positive selected-vacuum diagonal `⟪Ω, ... Ω⟫`! -/
theorem novWilsonLaw_time3_threeSlice_spectator_spectral
    (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (F₁ F₂ S_spec : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hF₁ : IsGaugeInvariantObs (NovSpatialTorus l) F₁)
    (hF₂ : IsGaugeInvariantObs (NovSpatialTorus l) F₂)
    (hS : IsGaugeInvariantObs (NovSpatialTorus l) S_spec)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3L : t₃ < l.val) :
    let S := NovSpatialTorus l
    let Δ₁ := t₂ - t₁
    let Δ₂ := t₃ - t₂
    let R_wrap := l.val - (t₃ - t₁)
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
          (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U *
           novTime3SliceMark l ⟨t₃, h3L⟩ S_spec U) ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ R_wrap *
          ⟪(physEigenvec S hβ i.1 : L2Slice S),
            (sliceMulOpL2 S F₁ ∘L ((transferOpL2 S β) ^ Δ₁) ∘L
              (sliceMulOpL2 S F₂ ∘L ((transferOpL2 S β) ^ Δ₂) ∘L sliceMulOpL2 S S_spec))
              (physEigenvec S hβ i.1 : L2Slice S)⟫) /
      (∑' i : physPosIdx S hβ, (physEigenval S hβ i.1) ^ l.val) := by
  intro S Δ₁ Δ₂ R_wrap
  let C : SlabChain S :=
    SlabChain.cons (singleSliceToSlabMark F₁) (singleSliceToSlabMark_gaugeInvariant F₁ hF₁) Δ₁
      (SlabChain.cons (singleSliceToSlabMark F₂) (singleSliceToSlabMark_gaugeInvariant F₂ hF₂) Δ₂
        (SlabChain.single (singleSliceToSlabMark S_spec) (singleSliceToSlabMark_gaugeInvariant S_spec hS)))
  have hspan : C.span = t₃ - t₁ := by simp [C, SlabChain.span, Δ₁, Δ₂]; omega
  let A : L2Slice S →L[ℝ] L2Slice S :=
    sliceMulOpL2 S F₁ ∘L ((transferOpL2 S β) ^ Δ₁) ∘L
      (sliceMulOpL2 S F₂ ∘L ((transferOpL2 S β) ^ Δ₂) ∘L sliceMulOpL2 S S_spec)
  have hA_phys : ∀ v : physSubspace S, A (v : L2Slice S) ∈ physSubspace S := fun v => by
    have hmul_phys : ∀ (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
        (w : physSubspace S), sliceMulOpL2 S f (w : L2Slice S) ∈ physSubspace S := fun f hf w => by
      rw [← slabMarkOpL2_singleSliceToSlabMark β f]
      exact (slabMarkPhysOp S β (singleSliceToSlabMark f) (singleSliceToSlabMark_gaugeInvariant f hf) w).2
    have h1 : sliceMulOpL2 S S_spec (v : L2Slice S) ∈ physSubspace S := hmul_phys S_spec hS v
    let v1 : physSubspace S := ⟨sliceMulOpL2 S S_spec (v : L2Slice S), h1⟩
    have h2 : ((transferOpL2 S β) ^ Δ₂) (v1 : L2Slice S) ∈ physSubspace S := by
      rw [← physTransferOpL2_pow_coe S β Δ₂ v1]; exact (((physTransferOpL2 S β) ^ Δ₂) v1).2
    let v2 : physSubspace S := ⟨((transferOpL2 S β) ^ Δ₂) (v1 : L2Slice S), h2⟩
    have h3 : sliceMulOpL2 S F₂ (v2 : L2Slice S) ∈ physSubspace S := hmul_phys F₂ hF₂ v2
    let v3 : physSubspace S := ⟨sliceMulOpL2 S F₂ (v2 : L2Slice S), h3⟩
    have h4 : ((transferOpL2 S β) ^ Δ₁) (v3 : L2Slice S) ∈ physSubspace S := by
      rw [← physTransferOpL2_pow_coe S β Δ₁ v3]; exact (((physTransferOpL2 S β) ^ Δ₁) v3).2
    let v4 : physSubspace S := ⟨((transferOpL2 S β) ^ Δ₁) (v3 : L2Slice S), h4⟩
    exact hmul_phys F₁ hF₁ v4
  have hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (L2Slice S)),
      Summable (fun x => |⟪b x, (gaugeProjL2 S ∘L A ∘L ((transferOpL2 S β) ^ R_wrap)) (b x)⟫|) := fun b => by
    have h := (C.periodicIntegral_eq_physTrace S β l.val hl (by rw [hspan]; omega) b).1
    simpa only [C, SlabChain.opL2, hspan, slabMarkOpL2_singleSliceToSlabMark, A, R_wrap] using h
  obtain ⟨ι, b, hnum, hden⟩ := physTrace_eq_tsum_physPosIdx hβ (by omega : 1 ≤ R_wrap) A hA_phys hsum
  rw [novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio l hl β F₁ F₂ S_spec hF₁ hF₂ hS h12 h23 h3L b,
    hnum, hden l.val (by omega)]

/-- **Constant-Spectator Reduction:** when the spectator mark is constant `S_spec ≡ c`, the
3-ordered cyclic trace collapses to `c` times the two-point periodic trace ratio, contrasting with
the non-factorized spectator insertion when `S_spec` is non-constant! -/
theorem novWilsonLaw_time3_threeSlice_const_spectator_eq_twoPoint
    (l : ℕ+) (hl : 3 ≤ l.val) (β c : ℝ)
    (F₁ F₂ : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hF₁ : IsGaugeInvariantObs (NovSpatialTorus l) F₁)
    (hF₂ : IsGaugeInvariantObs (NovSpatialTorus l) F₂)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3L : t₃ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let cObs : BoundedMeasurableObs (SpatialConfig S) :=
      { toFun := fun _ => c
        measurable' := measurable_const
        bounded' := ⟨|c|, fun _ => le_refl |c|⟩ }
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
          (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U *
           novTime3SliceMark l ⟨t₃, h3L⟩ cObs U) ∂(YM.Wilson.law NovSUtwo l β) =
      c * ((∑' i, ⟪b i, (gaugeProjL2 S ∘L
          (sliceMulOpL2 S F₁ ∘L ((transferOpL2 S β) ^ (t₂ - t₁)) ∘L sliceMulOpL2 S F₂) ∘L
          ((transferOpL2 S β) ^ (l.val - (t₂ - t₁)))) (b i)⟫) /
        (∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫)) := by
  intro S cObs
  have hrew : (fun U => novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U *
        (novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U * novTime3SliceMark l ⟨t₃, h3L⟩ cObs U)) =
      fun U => c * (novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U * novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U) := by
    funext U; change _ * (_ * c) = _; ring
  rw [hrew, integral_const_mul]
  congr 1
  have h2 := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β
    (singleSliceToSlabMark F₁) (singleSliceToSlabMark_gaugeInvariant F₁ hF₁)
    (singleSliceToSlabMark F₂) (singleSliceToSlabMark_gaugeInvariant F₂ hF₂)
    (by omega : t₁ + 0 ≤ t₂) (by omega : t₂ + 0 < l.val) b
  have hpt : ∀ U, novTime3SlabMark l t₁ (by omega) (singleSliceToSlabMark F₁) U *
        novTime3SlabMark l t₂ (by omega) (singleSliceToSlabMark F₂) U =
      novTime3SliceMark l ⟨t₁, by omega⟩ F₁ U * novTime3SliceMark l ⟨t₂, by omega⟩ F₂ U := fun U => by
    rw [novTime3SlabMark_singleSliceToSlabMark l t₁ (by omega) F₁ U,
      novTime3SlabMark_singleSliceToSlabMark l t₂ (by omega) F₂ U]
  simp_rw [hpt] at h2
  simpa only [add_zero, slabMarkOpL2_singleSliceToSlabMark] using h2

/-- **Concrete `d_slab = 0` Instantiation:** 3-ordered cyclic spectator trace for three native
spatial plaquettes (`spatialPlaqMark l s₁, s₂, s₃`) on `YM.timeAxis = 3`. -/
theorem novWilsonLaw_time3_threeSlice_spatialPlaq_spectator_eq_physTrace_ratio
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (s₁ s₂ s₃ : (NovSpatialTorus l).Site)
    {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂) (h23 : t₂ < t₃) (h3L : t₃ < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ (spatialPlaqMark l s₁) U *
          (novTime3SliceMark l ⟨t₂, by omega⟩ (spatialPlaqMark l s₂) U *
           novTime3SliceMark l ⟨t₃, h3L⟩ (spatialPlaqMark l s₃) U)
        ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L
          (sliceMulOpL2 S (spatialPlaqMark l s₁) ∘L ((transferOpL2 S β) ^ (t₂ - t₁)) ∘L
            (sliceMulOpL2 S (spatialPlaqMark l s₂) ∘L ((transferOpL2 S β) ^ (t₃ - t₂)) ∘L
              sliceMulOpL2 S (spatialPlaqMark l s₃))) ∘L
          ((transferOpL2 S β) ^ (l.val - (t₃ - t₁)))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫) :=
  novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio l hl β
    (spatialPlaqMark l s₁) (spatialPlaqMark l s₂) (spatialPlaqMark l s₃)
    (spatialPlaqMark_gaugeInvariant l s₁) (spatialPlaqMark_gaugeInvariant l s₂)
    (spatialPlaqMark_gaugeInvariant l s₃) h12 h23 h3L b

/-- **Concrete Mixed `d_slab = 0` + `d_slab = 1` Instantiation:** two-slab cyclic trace composing
a `w = 0` spatial plaquette (`spatialPlaqMark l s`) at `t₁` with a `w = 1` bare temporal plaquette
(`bareTemporalPlaquetteMark (NovSpatialTorus l) e`) on `[t₂, t₂ + 1]` on native `YM.timeAxis = 3`. -/
theorem novWilsonLaw_time3_spatialPlaq_temporalPlaq_twoSlab_eq_physTrace_ratio
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (s : (NovSpatialTorus l).Site) (e : (NovSpatialTorus l).Edge)
    {t₁ t₂ : ℕ} (hord : t₁ ≤ t₂) (hbound : t₂ + 1 < l.val)
    {ι : Type*} (b : HilbertBasis ι ℝ (L2Slice (NovSpatialTorus l))) :
    let S := NovSpatialTorus l
    let M₂ := twoSliceToSlabMark (bareTemporalPlaquetteMark S e)
    ∫ U, novTime3SliceMark l ⟨t₁, by omega⟩ (spatialPlaqMark l s) U *
          novTime3TwoSliceMark l ⟨t₂, by omega⟩ (bareTemporalPlaquetteMark S e) U
        ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L
          (sliceMulOpL2 S (spatialPlaqMark l s) ∘L
            ((transferOpL2 S β) ^ (t₂ - t₁)) ∘L
            slabMarkOpL2 S β M₂) ∘L
          ((transferOpL2 S β) ^ (l.val - (t₂ + 1 - t₁)))) (b i)⟫) /
      (∑' i, ⟪b i, (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ l.val)) (b i)⟫) := by
  intro S M₂
  let M₁ := singleSliceToSlabMark (spatialPlaqMark l s)
  have h2 := novWilsonLaw_time3_twoSlab_eq_physTrace_ratio l hl β
    M₁ (singleSliceToSlabMark_gaugeInvariant _ (spatialPlaqMark_gaugeInvariant l s))
    M₂ (twoSliceToSlabMark_gaugeInvariant _ (bareTemporalPlaquetteMark_gaugeInvariant S e))
    (by omega : t₁ + 0 ≤ t₂) hbound b
  have hpt : ∀ U, novTime3SlabMark l t₁ (by omega) M₁ U * novTime3SlabMark l t₂ hbound M₂ U =
      novTime3SliceMark l ⟨t₁, by omega⟩ (spatialPlaqMark l s) U *
        novTime3TwoSliceMark l ⟨t₂, by omega⟩ (bareTemporalPlaquetteMark S e) U := fun U => by
    rw [novTime3SlabMark_singleSliceToSlabMark l t₁ (by omega),
      novTime3SlabMark_twoSliceToSlabMark l t₂ hbound]
  simp_rw [hpt] at h2
  simpa only [add_zero, M₁, slabMarkOpL2_singleSliceToSlabMark] using h2

end ThreeSliceSpectatorAndConcreteInstantiations

-- ============================================================================
-- Section 4: Honest Scope Boundary & Complete Axiom Audit
-- ============================================================================

/-
  Honest Scope & What Remains Open:
  - This module operates strictly in `scope: "exploratory_research"` and makes zero claims
    about `src/mlx2/` runtime code.
  - Engineering field grade `d` (`Family.O`'s scaling dimension) and temporal slab width `w`
    (number of temporal steps in a slab) are kept strictly separate throughout.
  - Zero phase, spectral-gap, simplicity, or seam-free assumptions are used anywhere.
  - What IS discharged: exact `w`-step marked-slab operators (kernel domination, `L²` norm bounds,
    exact `P_phys` commutation, exact OS-adjoint reflection), exact `k`-slab & two-slab cyclic
    Wilson trace composition on `YM.Wilson.law` and `YangMills.wilsonLaw` retaining the integrated
    Polyakov seam `P_phys`, reflected-adjoint (`M^θ, M`) spectral expansions (`0 ≤ β`, both `Δt ≥ 1`
    and `Δt = 0` with explicit nonnegative `ker(T)` Parseval remainder), and the concrete 3-ordered
    single-slice spectator cyclic trace (`0 ≤ t₁ < t₂ < t₃ < L`, native `YM.timeAxis = 3`) plus
    concrete `d_slab = 0` (`spatialPlaqMark`) and `d_slab = 1` (`bareTemporalPlaquetteMark`)
    instantiations.
  - What remains OPEN downstream:
    1. Wiring Wave 7's concrete `Family.O` one-slab `markedSlabKernel` / `grade4MagCurvSqSlabOp`
       directly into `ComplexSlabData` / `novWilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio`.
    2. Uniform-in-volume / continuum scaling bounds (mass gap, thermodynamic limit, infinite-volume
       vacuum selection / cluster decomposition) for multi-slice `Family.O` correlators.
-/

#print axioms NovemberBridge.slabMarkKernel_abs_le_physIterKernel
#print axioms NovemberBridge.slabMarkOpL2_adjoint
#print axioms NovemberBridge.gaugeProjL2_comp_slabMarkOpL2
#print axioms NovemberBridge.slabMarkOpL2_norm_le_r0
#print axioms NovemberBridge.SlabChain.total_steps_eq
#print axioms NovemberBridge.SlabChain.periodicIntegral_eq_physTrace
#print axioms NovemberBridge.novWilsonLaw_multiSlab_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_multiSlab_eq_physTrace_ratio
#print axioms NovemberBridge.yangMills_wilsonLaw_time3_multiSlab_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_twoSlab_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio
#print axioms NovemberBridge.yangMills_wilsonLaw_time3_twoComplexSlab_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_reflectedTwoSlab_spectral_pos
#print axioms NovemberBridge.novWilsonLaw_time3_reflectedTwoSlab_spectral_zeroSep
#print axioms NovemberBridge.novWilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio
#print axioms NovemberBridge.yangMills_wilsonLaw_time3_threeSlice_spectator_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_threeSlice_spectator_spectral
#print axioms NovemberBridge.novWilsonLaw_time3_threeSlice_const_spectator_eq_twoPoint
#print axioms NovemberBridge.novWilsonLaw_time3_threeSlice_spatialPlaq_spectator_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_time3_spatialPlaq_temporalPlaq_twoSlab_eq_physTrace_ratio

end NovemberBridge
