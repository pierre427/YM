/-
  MathIR/YM/SU2TwoSliceMarkedZeroSepEndpointBridge.lean
  -----------------------------------------------------
  Zero-Separation (`t = 0`) Spectral Endpoint for Actual Bounded Two-Slice (`d = 1`) Gauge-Invariant
  Wilson Marks at `Θ ≥ 4` (`R = Θ - 2 ≥ 2`): Trace-Class Product, Exact Nonnegative `ker(T)`
  Parseval Correction in the Reflected Adjoint Order, Reversed-Order `adjW` Corollary,
  Constant-Mark Check (Zero `ker(T)` Remainder), and `β = 0` Rank-One Variance Split
  (`seq 3734`, 2026-12-02; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_TWO_SLICE_ZERO_SEP_ENDPOINT_2026_12_02.md`.
  Builds directly on `MathIR.YM.SU2TwoSliceMarkedPeriodicTraceBridge` (`68851830a`) without
  modifying existing files.

  What IS formally proved (all KERNEL-CHECKED, `0 ≤ β`, `Θ ≥ 4`, `R = Θ - 2 ≥ 2`, NO `R = 1`):

  1. **All-Links `t = 0` Seam Collapse to the 3-Slice Integral (`Section 1`):**
     - `twoSliceThreeSliceZeroIntegral S β F Θ`:
       `∫ U₀, ∫ U₁, ∫ U₂, K[θ F](U₀, U₁) * K[F](U₁, U₂) * physIterKernel (Θ - 2) (U₂, U₀)`.
     - `full4DTwoSliceMarkedIntegral_zero_eq_threeSlice`:
       At `t = 0`, the two marks `(θ F)` on step `0 → 1` and `F` on step `1 → 2` have disjoint
       temporal-link support while sharing slice `1`. Temporal-gauge pushforward + collapse of the
       `Θ - 2 ≥ 2` unmarked steps `2 → ⋯ → Θ - 1 → 0` + gauge-integration upgrade of both marks
       yields `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ = twoSliceThreeSliceZeroIntegral S β F Θ`.

  2. **Trace-Class Product & Exact Nonnegative `ker(T)` Parseval Split (`Section 2`):**
     - `twoSliceThreeSliceZero_eq_physTrace` (`0 ≤ β`, `Θ ≥ 4`):
       By `kernelOp_comp_trace_eq_integral` applied to
       `K1_op = (P_phys T^{Θ - 2}) ∘ A_{θ F}` and `K2_op = A_F`, the product `K1_op ∘ K2_op` is
       trace-class on `L²(sliceHaar S)` with
       `twoSliceThreeSliceZeroIntegral S β F Θ = ∑' i : physPosIdx, λ_i^{Θ - 2} * ‖A_F e_i‖²`
       (using the exact reflected adjoint identity `A_{θ F} = A_F*`).
     - `full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker` (**MAIN THEOREM**, `0 ≤ β`, `Θ ≥ 4`):
       1. `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ = ∑' i, exp(-(Θ - 2) * E_i) * ‖A_norm e_i‖²`,
       2. Exact `ker(T)` Parseval split:
          `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ = perNum E w_F (Θ - 2) 0 + ∑' i, exp(-(Θ - 2) * E_i) * (‖A_norm e_i‖² - col w_F i)`,
          with `∀ i, 0 ≤ ‖A_norm e_i‖² - col w_F i` (each term equals the `ker(T)` Parseval tail by
          `physTransferOpL2_endpoint_parseval_split`) and `0 ≤ ∑' i, ...`,
       3. Two-sided endpoint bounds:
          `perNum E w_F (Θ - 2) 0 ≤ full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ` and
          `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ ≤ F.bound ^ 2 * (full4DPeriodicWilsonPartition S β (Θ - 2) / E.r0 ^ (Θ - 2))`.
     - `full4DTwoSliceMarkedIntegralReversed_zero_div_r0_eq_perNum_adjW_add_ker`:
       Reversed insertion (`F` at `0 → 1`, `θ F` at `1 → 2`) yields `perNum E (adjW w_F) (Θ - 2) 0`
       plus the nonnegative `ker(T)` Parseval remainder for `A_norm* = A_{θ F, norm}`.

  3. **Immediate Sanity Checks (`Section 3`):**
     - **Constant-mark check (`constTwoSliceMark S c`):**
       `markedStepPhysOp_const` (`A_c = c • T_phys`), `constTwoSliceMark_ker_remainder_eq_zero`
       (the `ker(T)` remainder vanishes identically for every `i : physPosIdx`), and
       `full4DTwoSliceMarkedIntegral_zero_const_eq`
       (`full4DTwoSliceMarkedIntegral S β (constTwoSliceMark S c) Θ 0 htΘ = c ^ 2 * full4DPeriodicWilsonPartition S β Θ`,
       matching `perNum E w_c (Θ - 2) 0` with zero remainder).
     - **`β = 0` rank-one check (`physTransferOpL2_beta_zero_rank_one`, `full4DTwoSliceMarkedIntegral_zero_beta_zero_variance_split`):**
       At `β = 0`, `wilsonTransferKernel S 0 x y = 1`, `E.r0 = 1`, `physTransferOpL2 S 0` is rank-one
       (`∀ i : physPosIdx S le_rfl, i.1 = 0`), and at `t = 0` (`Θ ≥ 4`):
       - `full4DTwoSliceMarkedIntegral S 0 F Θ 0 htΘ = ∫ x, (∫ y, K[F](x, y))²`,
       - `perNum E w_F (Θ - 2) 0 = (∫ x, ∫ y, K[F](x, y))²`,
       - `ker(T)` Parseval remainder = `∫ x, (∫ y, K[F](x, y))² - (∫ x, ∫ y, K[F](x, y))² ≥ 0`
         (the exact variance of the right-averaged mark). Strict positivity when that mark is
         not slice-Haar-a.e. constant is the standard variance fact, not a theorem of this module.

  classification: derived_lemma (zero-separation `t = 0` spectral endpoint for bounded two-slice
    `d = 1` Wilson marks at `Θ ≥ 4`, trace-class product, nonnegative `ker(T)` Parseval split,
    constant-mark and `β = 0` rank-one checks).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **General depth `d ≥ 2`:** Remains outside this unit (`d = 1`, `R = Θ - 2` only).
  - **Continuum-renormalized source words / weak-coupling gap:** The bound `F.bound²` is
    mesh-independent when the chosen mark bound is uniform, for example for bare fixed-depth marks.
  - **`R = 1` / `Θ ≤ 3`:** Requires `Θ ≥ 4` (`R = Θ - 2 ≥ 2`).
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
import MathIR.YM.SU2TwoSliceMarkedPeriodicTraceBridge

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
open MathIR.YM.SU2TwoSliceMarkedPeriodicTrace

namespace MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint

private noncomputable abbrev L2Slice (S : SpatialSlice) := Lp ℝ 2 (sliceHaar S)

-- ============================================================================
-- Section 1: All-Links `t = 0` Seam Collapse to the 3-Slice Integral (`Θ ≥ 4`)
-- ============================================================================

section ZeroSepCollapse

variable (S : SpatialSlice)

/-- The 3-slice integral at zero separation `t = 0` (`Θ ≥ 4`, `R = Θ - 2 ≥ 2`):
`∫ U₀, ∫ U₁, ∫ U₂, K[θ F](U₀, U₁) * K[F](U₁, U₂) * physIterKernel (Θ - 2) (U₂, U₀)`. -/
noncomputable def twoSliceThreeSliceZeroIntegral (β : ℝ) (F : BoundedTwoSliceMark S) (Θ : ℕ) : ℝ :=
  ∫ U₀ : SpatialConfig S, ∫ U₁ : SpatialConfig S, ∫ U₂ : SpatialConfig S,
    markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
    markedStepKernel S β F (U₁, U₂) *
    physIterKernel S β (Θ - 2) (U₂, U₀)
    ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)

/-- Helper: at fixed seam gauge `g` and `t = 0` (`Θ ≥ 4`), collapse the `Θ - 2` unmarked steps
`2 → ⋯ → Θ - 1 → 0` into `iterKernel S β (Θ - 2) U₂ (gaugeAct S g U₀)`. -/
private lemma twoSliceSeamRSlice_zero_fix_g (β : ℝ) (F : BoundedTwoSliceMark S)
    {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) (g : GaugeGroup S) :
    (∫ U : Fin Θ → SpatialConfig S,
      (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
      F.toFun (U ⟨1, by omega⟩) (fun _ => 1) (U ⟨2, by omega⟩) *
      (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
      ∂(periodicSliceHaar S Θ)) =
    ∫ U₀ : SpatialConfig S, ∫ U₁ : SpatialConfig S, ∫ U₂ : SpatialConfig S,
      (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
      (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
        iterKernel S β (Θ - 2) U₂ (gaugeAct S g U₀))
      ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
  set t₂ : ℕ := Θ - 3
  have ht₂_eq : t₂ + 1 = Θ - 2 := by omega
  have hΘ_eq : t₂ + 3 = Θ := by omega
  let eCast : Fin (t₂ + 3) ≃ Fin Θ := finCongr hΘ_eq
  let eΘ : (Fin Θ → SpatialConfig S) ≃ᵐ
      SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) :=
    (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 3) => SpatialConfig S) 0).trans
        ((MeasurableEquiv.refl _).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 2) => SpatialConfig S) 0).trans
            ((MeasurableEquiv.refl _).prodCongr
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0)))))
  have heΘ_mp : MeasurePreserving eΘ (periodicSliceHaar S Θ)
      ((sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast).symm
        (periodicSliceHaar S Θ)
        (periodicSliceHaar S (t₂ + 3)) :=
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin Θ => sliceHaar S) eCast).symm
    have h2 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (t₂ + 3) => sliceHaar S) 0
    have h3 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (t₂ + 2) => sliceHaar S) 0
    have h4 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (t₂ + 1) => sliceHaar S) 0
    exact h1.trans (h2.trans ((MeasurePreserving.id _).prod
      (h3.trans ((MeasurePreserving.id _).prod h4))))
  let mkU := eΘ.symm
  have hmkU : ∀ (p : SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))))
      (i : Fin (t₂ + 3)),
      mkU p (eCast i) =
        Fin.cons (α := fun _ => SpatialConfig S) p.1
          (Fin.cons (α := fun _ => SpatialConfig S) p.2.1
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2)) i := by
    intro p i
    change (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eCast)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 3) => SpatialConfig S) 0).symm
        (p.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 2) => SpatialConfig S) 0).symm
          (p.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t₂ + 1) => SpatialConfig S) 0).symm
            (p.2.2.1, p.2.2.2)))) (eCast i) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [piFinSuccAbove_zero_symm_eq_cons, piFinSuccAbove_zero_symm_eq_cons,
      piFinSuccAbove_zero_symm_eq_cons]
  have hidx0 : eCast (0 : Fin (t₂ + 3)) = 0 := by ext; simp [eCast]
  have hidx1 : eCast (Fin.succ (0 : Fin (t₂ + 2))) = ⟨1, by omega⟩ := by ext; simp [eCast]
  have hidx2 : eCast (Fin.succ (Fin.succ (0 : Fin (t₂ + 1)))) = ⟨2, by omega⟩ := by ext; simp [eCast]
  have h1val : (1 : Fin Θ).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hwt : ∀ p : SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))),
      (reflectTwoSliceMark S F).toFun (mkU p 0) (fun _ => 1) (mkU p ⟨1, by omega⟩) *
      F.toFun (mkU p ⟨1, by omega⟩) (fun _ => 1) (mkU p ⟨2, by omega⟩) *
      (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)) =
      (reflectTwoSliceMark S F).toFun p.1 (fun _ => 1) p.2.1 * wilsonTransferKernel S β p.1 p.2.1 *
      (F.toFun p.2.1 (fun _ => 1) p.2.2.1 * wilsonTransferKernel S β p.2.1 p.2.2.1 *
        (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
            (gaugeAct S g p.1))) := by
    intro p
    have hm0 : mkU p 0 = p.1 := by rw [← hidx0, hmkU]; simp only [Fin.cons_zero]
    have hm1 : mkU p ⟨1, by omega⟩ = p.2.1 := by rw [← hidx1, hmkU]; simp only [Fin.cons_succ, Fin.cons_zero]
    have hm2 : mkU p ⟨2, by omega⟩ = p.2.2.1 := by rw [← hidx2, hmkU]; simp only [Fin.cons_succ, Fin.cons_zero]
    have hprod : (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)) =
        wilsonTransferKernel S β p.1 p.2.1 *
        (wilsonTransferKernel S β p.2.1 p.2.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
              (gaugeAct S g p.1))) := by
      rw [← Fintype.prod_equiv eCast _ _ (fun _ => rfl)]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have hf0 : wilsonTransferKernel S β (mkU p (eCast 0)) (seamNextSlice S Θ g (mkU p) (eCast 0)) =
          wilsonTransferKernel S β p.1 p.2.1 := by
        have hadd : eCast (0 : Fin (t₂ + 3)) + 1 = eCast (Fin.succ 0) := by
          ext; rw [Fin.val_add, h1val]; simp [eCast, Nat.mod_eq_of_lt (by omega : 1 < Θ)]
        have hne0 : eCast (0 : Fin (t₂ + 3)) + 1 ≠ 0 := by
          rw [hadd]; intro h; have := congrArg Fin.val h; simp [eCast] at this
        unfold seamNextSlice
        rw [if_neg hne0, hadd, hmkU, hmkU]; simp only [Fin.cons_zero, Fin.cons_succ]
      have hf1 : wilsonTransferKernel S β (mkU p (eCast (Fin.succ 0)))
            (seamNextSlice S Θ g (mkU p) (eCast (Fin.succ 0))) =
          wilsonTransferKernel S β p.2.1 p.2.2.1 := by
        have hadd : eCast (Fin.succ (0 : Fin (t₂ + 2))) + 1 = eCast (Fin.succ (Fin.succ 0)) := by
          ext; rw [Fin.val_add, h1val]
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero]
          exact Nat.mod_eq_of_lt (by omega)
        have hne0 : eCast (Fin.succ (0 : Fin (t₂ + 2))) + 1 ≠ 0 := by
          rw [hadd]; intro h; have := congrArg Fin.val h
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero] at this
          omega
        unfold seamNextSlice
        rw [if_neg hne0, hadd, hmkU, hmkU]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hf0, hf1]
      congr 1; congr 1
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold openPathWeight
        refine Finset.prod_congr rfl fun j _ => ?_
        have hadd : eCast (Fin.succ (Fin.succ j.castSucc)) + 1 =
            eCast (Fin.succ (Fin.succ j.succ)) := by
          ext; rw [Fin.val_add, h1val]
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
          exact Nat.mod_eq_of_lt (by omega)
        have hne0 : eCast (Fin.succ (Fin.succ j.castSucc)) + 1 ≠ 0 := by
          rw [hadd]; intro h; have := congrArg Fin.val h; simp [eCast] at this
        unfold seamNextSlice
        rw [if_neg hne0, hadd, hmkU, hmkU]
        simp only [Fin.cons_succ]
      · have heq0 : eCast (Fin.succ (Fin.succ (Fin.last t₂))) + 1 = 0 := by
          ext; rw [Fin.val_add, h1val, Fin.val_zero]
          simp only [eCast, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_last]
          have : t₂ + 1 + 1 + 1 = Θ := by omega
          rw [this, Nat.mod_self]
        unfold seamNextSlice
        rw [if_pos heq0, hm0, hmkU]
        simp only [Fin.cons_succ]
    rw [hm0, hm1, hm2, hprod]; ring
  let G : (Fin Θ → SpatialConfig S) → ℝ := fun U =>
    (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
    F.toFun (U ⟨1, by omega⟩) (fun _ => 1) (U ⟨2, by omega⟩) *
    (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
  have hGm : Measurable G := by
    have h0 : Measurable (fun U : Fin Θ → SpatialConfig S => U 0) := measurable_pi_apply 0
    have h1 : Measurable (fun U : Fin Θ → SpatialConfig S => U ⟨1, by omega⟩) :=
      measurable_pi_apply (⟨1, by omega⟩ : Fin Θ)
    have h2 : Measurable (fun U : Fin Θ → SpatialConfig S => U ⟨2, by omega⟩) :=
      measurable_pi_apply (⟨2, by omega⟩ : Fin Θ)
    have hm1 : Measurable (fun U : Fin Θ → SpatialConfig S =>
        (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩)) :=
      (reflectTwoSliceMark S F).measurable'.comp ((h0.prodMk measurable_const).prodMk h1)
    have hm2 : Measurable (fun U : Fin Θ → SpatialConfig S =>
        F.toFun (U ⟨1, by omega⟩) (fun _ => 1) (U ⟨2, by omega⟩)) :=
      F.measurable'.comp ((h1.prodMk measurable_const).prodMk h2)
    have hm3 : Measurable (fun U : Fin Θ → SpatialConfig S =>
        ∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k)) := by
      refine Finset.measurable_prod Finset.univ fun k _ => ?_
      have hnext : Measurable (fun U : Fin Θ → SpatialConfig S => seamNextSlice S Θ g U k) := by
        unfold seamNextSlice
        by_cases hk : k + 1 = 0
        · simp only [if_pos hk]
          exact (measurePreserving_gaugeAct S g).measurable.comp (measurable_pi_apply 0)
        · simp only [if_neg hk]; exact measurable_pi_apply (k + 1)
      exact measurable_wilsonTransferKernel_comp S β (measurable_pi_apply k) hnext
    exact (hm1.mul hm2).mul hm3
  have hmap := integral_map
    (μ := (sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))))
    (f := G) (φ := mkU) heΘ_mp.symm.measurable.aemeasurable hGm.aestronglyMeasurable
  rw [heΘ_mp.symm.map_eq] at hmap
  change ∫ U, G U ∂(periodicSliceHaar S Θ) = _
  rw [hmap]
  have hrew : (∫ p, G (mkU p)
        ∂((sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂))))) =
      ∫ p : SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))),
        (reflectTwoSliceMark S F).toFun p.1 (fun _ => 1) p.2.1 * wilsonTransferKernel S β p.1 p.2.1 *
        (F.toFun p.2.1 (fun _ => 1) p.2.2.1 * wilsonTransferKernel S β p.2.1 p.2.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
              (gaugeAct S g p.1)))
        ∂((sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) :=
    integral_congr_ae (Eventually.of_forall fun p => hwt p)
  rw [hrew]
  have hGb : ∀ p : SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))),
      ‖(reflectTwoSliceMark S F).toFun p.1 (fun _ => 1) p.2.1 * wilsonTransferKernel S β p.1 p.2.1 *
        (F.toFun p.2.1 (fun _ => 1) p.2.2.1 * wilsonTransferKernel S β p.2.1 p.2.2.1 *
          (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
            wilsonTransferKernel S β
              (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
              (gaugeAct S g p.1)))‖ ≤
        F.bound * F.bound * (kernelCMax S |β|) ^ Θ := by
    intro p
    rw [← hwt p]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hKpos : 0 < ∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k) :=
      Finset.prod_pos fun k _ => wilsonTransferKernel_pos S β _ _
    rw [abs_of_pos hKpos]
    have hKle : (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k)) ≤
        (kernelCMax S |β|) ^ Θ := by
      calc (∏ k : Fin Θ, wilsonTransferKernel S β (mkU p k) (seamNextSlice S Θ g (mkU p) k))
          ≤ ∏ _k : Fin Θ, kernelCMax S |β| :=
            Finset.prod_le_prod (fun k _ => (wilsonTransferKernel_pos S β _ _).le)
              (fun k _ => (wilsonTransferKernel_bounds_abs S β _ _).2)
        _ = (kernelCMax S |β|) ^ Θ := by simp
    exact mul_le_mul
      (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) (F.abs_le _ _ _)
        (abs_nonneg _) F.bound_nonneg)
      hKle hKpos.le (mul_nonneg F.bound_nonneg F.bound_nonneg)
  have hint_all : Integrable (fun p : SpatialConfig S × (SpatialConfig S × (SpatialConfig S × (Fin t₂ → SpatialConfig S))) =>
      (reflectTwoSliceMark S F).toFun p.1 (fun _ => 1) p.2.1 * wilsonTransferKernel S β p.1 p.2.1 *
      (F.toFun p.2.1 (fun _ => 1) p.2.2.1 * wilsonTransferKernel S β p.2.1 p.2.2.1 *
        (openPathWeight S β t₂ (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2) *
          wilsonTransferKernel S β
            (Fin.cons (α := fun _ => SpatialConfig S) p.2.2.1 p.2.2.2 (Fin.last t₂))
            (gaugeAct S g p.1))))
      ((sliceHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (pathHaar S t₂)))) := by
    refine Integrable.of_bound ?_ (F.bound * F.bound * (kernelCMax S |β|) ^ Θ)
      (Eventually.of_forall hGb)
    exact (hGm.comp heΘ_mp.symm.measurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun p => hwt p)
  rw [integral_prod _ hint_all]
  refine integral_congr_ae ?_
  filter_upwards [hint_all.prod_right_ae] with U₀ hU₀
  rw [integral_prod _ hU₀]
  refine integral_congr_ae ?_
  filter_upwards [hU₀.prod_right_ae] with U₁ hU₁
  rw [integral_prod _ hU₁]
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  congr 1; congr 1
  rw [← ht₂_eq]
  exact pathIntegral_chain_eq_iterKernel S β t₂ U₂ (gaugeAct S g U₀)

/-- **Step 1B (Zero-Separation 3-Slice Kernel Collapse, `Θ ≥ 4`):**
Integrates out the seam gauge `g` to form `physIterKernel S β (Θ - 2) (U₂, U₀)` and upgrades both
gauge-fixed marks to `markedStepKernel`. -/
theorem twoSliceSeamRSlice_zero_eq_threeSlice (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    twoSliceSeamRSliceIntegral S β F Θ 0 (by omega) =
      twoSliceThreeSliceZeroIntegral S β F Θ := by
  have hR : 1 ≤ Θ - 2 := by omega
  unfold twoSliceSeamRSliceIntegral twoSliceThreeSliceZeroIntegral
  have hstep1 : (∫ g : GaugeGroup S,
      ∫ U : Fin Θ → SpatialConfig S,
        (reflectTwoSliceMark S F).toFun (U 0) (fun _ => 1) (U ⟨1, by omega⟩) *
        F.toFun (U ⟨0 + 1, by omega⟩) (fun _ => 1) (U ⟨0 + 2, by omega⟩) *
        (∏ k : Fin Θ, wilsonTransferKernel S β (U k) (seamNextSlice S Θ g U k))
        ∂(periodicSliceHaar S Θ) ∂(gaugeHaar S)) =
      ∫ g : GaugeGroup S, ∫ U₀, ∫ U₁, ∫ U₂,
        (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
        (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
          iterKernel S β (Θ - 2) U₂ (gaugeAct S g U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact twoSliceSeamRSlice_zero_fix_g S β F hΘ g
  rw [hstep1]
  -- Swap `g` inside to form `physIterKernel S β (Θ - 2) (U₂, U₀)`
  have hint_g3 : Integrable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) =>
      (reflectTwoSliceMark S F).toFun q.2.1 (fun _ => 1) q.2.2.1 * wilsonTransferKernel S β q.2.1 q.2.2.1 *
      (F.toFun q.2.2.1 (fun _ => 1) q.2.2.2 * wilsonTransferKernel S β q.2.2.1 q.2.2.2 *
        iterKernel S β (Θ - 2) q.2.2.2 (gaugeAct S q.1 q.2.1)))
      ((gaugeHaar S).prod ((sliceHaar S).prod ((sliceHaar S).prod (sliceHaar S)))) := by
    have mg : Measurable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => q.1) :=
      measurable_fst
    have m0 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => q.2.1) :=
      measurable_fst.comp measurable_snd
    have m1 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => q.2.2.1) :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have m2 : Measurable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) => q.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hm : Measurable (fun q : GaugeGroup S × (SpatialConfig S × (SpatialConfig S × SpatialConfig S)) =>
        (reflectTwoSliceMark S F).toFun q.2.1 (fun _ => 1) q.2.2.1 * wilsonTransferKernel S β q.2.1 q.2.2.1 *
        (F.toFun q.2.2.1 (fun _ => 1) q.2.2.2 * wilsonTransferKernel S β q.2.2.1 q.2.2.2 *
          iterKernel S β (Θ - 2) q.2.2.2 (gaugeAct S q.1 q.2.1))) :=
      (((reflectTwoSliceMark S F).measurable'.comp ((m0.prodMk measurable_const).prodMk m1)).mul
        (measurable_wilsonTransferKernel_comp S β m0 m1)).mul
      (((F.measurable'.comp ((m1.prodMk measurable_const).prodMk m2)).mul
        (measurable_wilsonTransferKernel_comp S β m1 m2)).mul
        ((iterKernel_bounds_and_meas S β (Θ - 2) hR).1.comp
          (m2.prodMk ((measurable_gaugeAct_prod S).comp (mg.prodMk m0)))))
    refine Integrable.of_bound hm.aestronglyMeasurable
      (F.bound * kernelCMax S |β| * (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2)))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
    have hK0 := wilsonTransferKernel_bounds_abs S β q.2.1 q.2.2.1
    have hK0p := wilsonTransferKernel_pos S β q.2.1 q.2.2.1
    have hK1 := wilsonTransferKernel_bounds_abs S β q.2.2.1 q.2.2.2
    have hK1p := wilsonTransferKernel_pos S β q.2.2.1 q.2.2.2
    have hIR := (iterKernel_bounds_and_meas S β (Θ - 2) hR).2 q.2.2.2 (gaugeAct S q.1 q.2.1)
    have hIRp := lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) (Θ - 2)) hIR.1
    rw [abs_of_pos hK0p, abs_of_pos hK1p, abs_of_pos hIRp]
    exact mul_le_mul
      (mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _) hK0.2 hK0p.le F.bound_nonneg)
      (mul_le_mul (mul_le_mul (F.abs_le _ _ _) hK1.2 hK1p.le F.bound_nonneg)
        hIR.2 hIRp.le (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hK1p.le) hIRp.le)
      (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
  have hmove_g : (∫ g, ∫ U₀, ∫ U₁, ∫ U₂,
        (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
        (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
          iterKernel S β (Θ - 2) U₂ (gaugeAct S g U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S)) =
      ∫ U₀, ∫ U₁, ∫ U₂,
        (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
        (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
          physIterKernel S β (Θ - 2) (U₂, U₀))
        ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    have hL : (∫ g, ∫ U₀, ∫ U₁, ∫ U₂,
          (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
            iterKernel S β (Θ - 2) U₂ (gaugeAct S g U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) ∂(gaugeHaar S)) =
        ∫ g, ∫ q : SpatialConfig S × (SpatialConfig S × SpatialConfig S),
          (reflectTwoSliceMark S F).toFun q.1 (fun _ => 1) q.2.1 * wilsonTransferKernel S β q.1 q.2.1 *
          (F.toFun q.2.1 (fun _ => 1) q.2.2 * wilsonTransferKernel S β q.2.1 q.2.2 *
            iterKernel S β (Θ - 2) q.2.2 (gaugeAct S g q.1))
          ∂((sliceHaar S).prod ((sliceHaar S).prod (sliceHaar S))) ∂(gaugeHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_g3.prod_right_ae] with g hg
      rw [integral_prod _ hg]
      refine integral_congr_ae ?_
      filter_upwards [hg.prod_right_ae] with U₀ hU₀
      exact (integral_prod _ hU₀).symm
    rw [hL, integral_integral_swap hint_g3]
    have hint_q := hint_g3.integral_prod_right
    rw [integral_prod _ hint_q]
    refine integral_congr_ae ?_
    filter_upwards [hint_q.prod_right_ae] with U₀ hU₀
    rw [integral_prod _ hU₀]
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
    dsimp only
    rw [integral_const_mul, integral_const_mul]; rfl
  rw [hmove_g]
  -- Step 1: upgrade `F(U₁, 1, U₂) * K(U₁, U₂)` → `markedStepKernel S β F (U₁, U₂)` in the inner `U₂` integral
  have hup_U2 : ∀ U₀ U₁ : SpatialConfig S,
      (∫ U₂, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          (F.toFun U₁ (fun _ => 1) U₂ * wilsonTransferKernel S β U₁ U₂ *
            physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S)) =
      ∫ U₂, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
          (markedStepKernel S β F (U₁, U₂) *
            physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S) := by
    intro U₀ U₁
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_mark_one_eq_markedStepKernel_right S β F hF U₁
      (fun U₂ => physIterKernel S β (Θ - 2) (U₂, U₀))
      ((measurable_physIterKernel S β (Θ - 2) hR).comp
        (measurable_id.prodMk measurable_const))
      (pow_nonneg (kernelCMax_pos S |β|).le (Θ - 2))
      (fun U₂ => physIterKernel_abs_le S β (Θ - 2) hR U₂ U₀)
      (fun g U₂ => by
        have h1 := physIterKernel_gauge_invariant S β (Θ - 2) hR g (fun _ => 1) U₂ U₀
        have h0 : gaugeAct S (fun _ => 1) U₀ = U₀ := by funext e; simp [gaugeAct]
        rwa [h0] at h1)
  simp_rw [hup_U2]
  -- Step 2: swap `U₀` to the inside, upgrade `(reflect F)(U₀, 1, U₁) * K(U₀, U₁)` → `markedStepKernel (reflect F) (U₀, U₁)`, swap back!
  have hswap_U0 : ∀ (K1 : SpatialConfig S → SpatialConfig S → ℝ)
      (hmK1 : Measurable (Function.uncurry K1)) {M1 : ℝ} (hM10 : 0 ≤ M1)
      (hK1b : ∀ x y, |K1 x y| ≤ M1),
      (∫ U₀, ∫ U₁, ∫ U₂,
          K1 U₀ U₁ * (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₂, ∫ U₀,
          K1 U₀ U₁ * (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    intro K1 hmK1 M1 hM10 hK1b
    have hint_all : Integrable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) =>
        K1 z.1 z.2.1 * (markedStepKernel S β F (z.2.1, z.2.2) *
          physIterKernel S β (Θ - 2) (z.2.2, z.1)))
        ((sliceHaar S).prod ((sliceHaar S).prod (sliceHaar S))) := by
      have m0 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.1) :=
        measurable_fst
      have m1 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.1) :=
        measurable_fst.comp measurable_snd
      have m2 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.2) :=
        measurable_snd.comp measurable_snd
      have hm : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) =>
          K1 z.1 z.2.1 * (markedStepKernel S β F (z.2.1, z.2.2) *
            physIterKernel S β (Θ - 2) (z.2.2, z.1))) :=
        (hmK1.comp (m0.prodMk m1)).mul
        (((measurable_markedStepKernel S β F).comp (m1.prodMk m2)).mul
          ((measurable_physIterKernel S β (Θ - 2) hR).comp (m2.prodMk m0)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (M1 * (F.bound * kernelCMax S |β| * (kernelCMax S |β|) ^ (Θ - 2)))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (hK1b _ _)
        (mul_le_mul (markedStepKernel_abs_le_const S β F _ _)
          (physIterKernel_abs_le S β (Θ - 2) hR _ _)
          (abs_nonneg _) (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM10
    have hL : (∫ U₀, ∫ U₁, ∫ U₂,
          K1 U₀ U₁ * (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀))
          ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
        ∫ U₀, ∫ q : SpatialConfig S × SpatialConfig S,
          K1 U₀ q.1 * (markedStepKernel S β F (q.1, q.2) * physIterKernel S β (Θ - 2) (q.2, U₀))
          ∂((sliceHaar S).prod (sliceHaar S)) ∂(sliceHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [hint_all.prod_right_ae] with U₀ hU₀
      exact (integral_prod _ hU₀).symm
    rw [hL, integral_integral_swap hint_all]
    exact integral_prod _ hint_all.integral_prod_right
  have hm_raw : Measurable (Function.uncurry fun U₀ U₁ =>
      (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁) :=
    ((reflectTwoSliceMark S F).measurable'.comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
    (measurable_wilsonTransferKernel_comp S β measurable_fst measurable_snd)
  have hb_raw : ∀ x y, |(reflectTwoSliceMark S F).toFun x (fun _ => 1) y *
      wilsonTransferKernel S β x y| ≤ F.bound * kernelCMax S |β| := fun x y => by
    rw [abs_mul, abs_of_pos (wilsonTransferKernel_pos S β x y)]
    exact mul_le_mul ((reflectTwoSliceMark S F).abs_le _ _ _)
      (wilsonTransferKernel_bounds_abs S β x y).2
      (wilsonTransferKernel_pos S β x y).le F.bound_nonneg
  rw [hswap_U0 _ hm_raw (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le) hb_raw]
  have hup_U0 : ∀ U₁ U₂ : SpatialConfig S,
      (∫ U₀, ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁) *
          (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S)) =
      ∫ U₀, markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
          (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S) := by
    intro U₁ U₂
    have hpull1 : (∫ U₀, ((reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁) *
          (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S)) =
        markedStepKernel S β F (U₁, U₂) *
          ∫ U₀, (reflectTwoSliceMark S F).toFun U₀ (fun _ => 1) U₁ * wilsonTransferKernel S β U₀ U₁ *
            physIterKernel S β (Θ - 2) (U₂, U₀) ∂(sliceHaar S) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U₀ => by ring)
    have hpull2 : (∫ U₀, markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
          (markedStepKernel S β F (U₁, U₂) * physIterKernel S β (Θ - 2) (U₂, U₀)) ∂(sliceHaar S)) =
        markedStepKernel S β F (U₁, U₂) *
          ∫ U₀, markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
            physIterKernel S β (Θ - 2) (U₂, U₀) ∂(sliceHaar S) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U₀ => by ring)
    rw [hpull1, hpull2]
    congr 1
    exact integral_mark_one_eq_markedStepKernel_left S β (reflectTwoSliceMark S F) hF.reflect U₁
      (fun U₀ => physIterKernel S β (Θ - 2) (U₂, U₀))
      ((measurable_physIterKernel S β (Θ - 2) hR).comp
        (measurable_const.prodMk measurable_id))
      (pow_nonneg (kernelCMax_pos S |β|).le (Θ - 2))
      (fun U₀ => physIterKernel_abs_le S β (Θ - 2) hR U₂ U₀)
      (fun g U₀ => by
        have h1 := physIterKernel_gauge_invariant S β (Θ - 2) hR (fun _ => 1) g U₂ U₀
        have h0 : gaugeAct S (fun _ => 1) U₂ = U₂ := by funext e; simp [gaugeAct]
        rwa [h0] at h1)
  simp_rw [hup_U0]
  rw [← hswap_U0 (fun U₀ U₁ => markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁))
    (measurable_markedStepKernel S β (reflectTwoSliceMark S F))
    (mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le)
    (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F))]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₂ => by ring)

/-- **Combined Step 1 (All-Links `t = 0` Identity to 3-Slice Integral, `Θ ≥ 4`):** -/
theorem full4DTwoSliceMarkedIntegral_zero_eq_threeSlice (β : ℝ) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    full4DTwoSliceMarkedIntegral S β F Θ 0 (by omega) =
      twoSliceThreeSliceZeroIntegral S β F Θ := by
  rw [full4DTwoSliceMarkedIntegral_eq_seamRSlice S β F hF Θ 0 (by omega)]
  exact twoSliceSeamRSlice_zero_eq_threeSlice S β F hF hΘ

end ZeroSepCollapse

-- ============================================================================
-- Section 2: Trace-Class Product at `Θ ≥ 4` & Exact Nonnegative `ker(T)` Split
-- ============================================================================

section ZeroSepTraceAndKernelSplit

variable (S : SpatialSlice)

/-- **Step 2A (Trace-Class Product at `t = 0`, `Θ ≥ 4`, `0 ≤ β`):**
Applies `kernelOp_comp_trace_eq_integral` to `K1_op = (P_phys T^{Θ - 2}) ∘ A_{θ F}` and
`K2_op = A_F`, yielding:
`twoSliceThreeSliceZeroIntegral S β F Θ = ∑' i : physPosIdx, λ_i^{Θ - 2} * ‖A_F e_i‖²`. -/
theorem twoSliceThreeSliceZero_eq_physTrace {β : ℝ} (hβ : 0 ≤ β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} (hΘ : 4 ≤ Θ) :
    twoSliceThreeSliceZeroIntegral S β F Θ =
      ∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ (Θ - 2) *
          ‖markedStepPhysOp S β F hF (physEigenvec S hβ i.1)‖ ^ 2 := by
  have hR : 1 ≤ Θ - 2 := by omega
  have hspec := physTransferOpL2_spectral S hβ
  set K : Submodule ℝ (physSubspace S) := LinearMap.ker (physTransferOpL2 S β).toLinearMap
  obtain ⟨b_pos, hb_pos⟩ := hspec.2.2.2.2.2.2.2.2
  haveI : CompleteSpace K := (physTransferOpL2 S β).isClosed_ker.completeSpace_coe
  obtain ⟨w_ker, b_ker, _⟩ := exists_hilbertBasis ℝ K
  let b_phys := combineSubspaceOrthoBasis K b_pos b_ker
  obtain ⟨w_perp, b_perp, _⟩ := exists_hilbertBasis ℝ (physSubspace S)ᗮ
  let b := combinePhysOrthoBasis S b_phys b_perp
  set M_R : ℝ := (kernelCMax S |β|) ^ (Θ - 2)
  set M_F : ℝ := F.bound * kernelCMax S |β|
  have hM_R0 : 0 ≤ M_R := pow_nonneg (kernelCMax_pos S |β|).le _
  have hM_F0 : 0 ≤ M_F := mul_nonneg F.bound_nonneg (kernelCMax_pos S |β|).le
  let K1_op := (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (Θ - 2))) ∘L
    markedStepOpL2 S β (reflectTwoSliceMark S F)
  let K2_op := markedStepOpL2 S β F
  let A_op := K1_op ∘L K2_op
  have hK1_ker := kernelOp_comp_kernelOp S
    (physIterKernel S β (Θ - 2))
    (markedStepKernel S β (reflectTwoSliceMark S F))
    (measurable_physIterKernel S β (Θ - 2) hR)
    (measurable_markedStepKernel S β (reflectTwoSliceMark S F))
    hM_R0 hM_F0
    (physIterKernel_abs_le S β (Θ - 2) hR)
    (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F))
  have hK1_eq := hK1_ker
  rw [← gaugeProjL2_comp_transferOpL2_pow S β (Θ - 2) hR] at hK1_eq
  have hK1m : Measurable (fun p : SpatialConfig S × SpatialConfig S =>
      ∫ y, physIterKernel S β (Θ - 2) (p.1, y) *
        markedStepKernel S β (reflectTwoSliceMark S F) (y, p.2) ∂(sliceHaar S)) :=
    (((measurable_physIterKernel S β (Θ - 2) hR).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable
  have hK1b : ∀ x z, |∫ y, physIterKernel S β (Θ - 2) (x, y) *
      markedStepKernel S β (reflectTwoSliceMark S F) (y, z) ∂(sliceHaar S)| ≤ M_R * M_F := fun x z => by
    have hint : Integrable (fun y => |physIterKernel S β (Θ - 2) (x, y) *
        markedStepKernel S β (reflectTwoSliceMark S F) (y, z)|) (sliceHaar S) := by
      have hm : Measurable (fun y => |physIterKernel S β (Θ - 2) (x, y) *
          markedStepKernel S β (reflectTwoSliceMark S F) (y, z)|) :=
        (((measurable_physIterKernel S β (Θ - 2) hR).comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp
            (measurable_id.prodMk measurable_const))).abs
      refine Integrable.of_bound hm.aestronglyMeasurable (M_R * M_F) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul (physIterKernel_abs_le S β (Θ - 2) hR x y)
        (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) y z) (abs_nonneg _) hM_R0
    calc |∫ y, physIterKernel S β (Θ - 2) (x, y) *
            markedStepKernel S β (reflectTwoSliceMark S F) (y, z) ∂(sliceHaar S)|
        ≤ ∫ y, |physIterKernel S β (Θ - 2) (x, y) *
            markedStepKernel S β (reflectTwoSliceMark S F) (y, z)| ∂(sliceHaar S) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, (M_R * M_F) ∂(sliceHaar S) :=
          integral_mono hint (integrable_const _) fun y => by
            rw [abs_mul]
            exact mul_le_mul (physIterKernel_abs_le S β (Θ - 2) hR x y)
              (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) y z) (abs_nonneg _) hM_R0
      _ = M_R * M_F := by rw [integral_const, probReal_univ, one_smul]
  have htr_ker := kernelOp_comp_trace_eq_integral (sliceHaar S)
    (fun p => ∫ y, physIterKernel S β (Θ - 2) (p.1, y) *
      markedStepKernel S β (reflectTwoSliceMark S F) (y, p.2) ∂(sliceHaar S))
    (markedStepKernel S β F)
    hK1m (measurable_markedStepKernel S β F)
    (mul_nonneg hM_R0 hM_F0) hM_F0 hK1b (markedStepKernel_abs_le_const S β F) b
  have hA_eq : kernelOp (sliceHaar S)
        (fun p => ∫ y, physIterKernel S β (Θ - 2) (p.1, y) *
          markedStepKernel S β (reflectTwoSliceMark S F) (y, p.2) ∂(sliceHaar S))
        hK1m (mul_nonneg hM_R0 hM_F0) hK1b ∘L
      kernelOp (sliceHaar S) (markedStepKernel S β F)
        (measurable_markedStepKernel S β F) hM_F0 (markedStepKernel_abs_le_const S β F) = A_op := by
    change _ = K1_op ∘L K2_op
    rw [← hK1_eq]; rfl
  rw [hA_eq] at htr_ker
  -- Evaluate `∑' x, ⟪b x, A_op (b x)⟫` on the orthogonal decomposition `b = b_pos ⊕ b_ker ⊕ b_perp`
  have hA_on_phys : ∀ v : physSubspace S,
      A_op (v : L2Slice S) =
        (((physTransferOpL2 S β) ^ (Θ - 2))
          (markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
            (markedStepPhysOp S β F hF v)) : L2Slice S) := by
    intro v
    change (gaugeProjL2 S ∘L ((transferOpL2 S β) ^ (Θ - 2)))
      (markedStepOpL2 S β (reflectTwoSliceMark S F) (markedStepOpL2 S β F (v : L2Slice S))) = _
    have hv1 : markedStepOpL2 S β F (v : L2Slice S) = (markedStepPhysOp S β F hF v : L2Slice S) := rfl
    rw [hv1]
    have hv2 : markedStepOpL2 S β (reflectTwoSliceMark S F) (markedStepPhysOp S β F hF v : L2Slice S) =
        (markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
          (markedStepPhysOp S β F hF v) : L2Slice S) := rfl
    rw [hv2]
    set w : physSubspace S :=
      markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect (markedStepPhysOp S β F hF v)
    change gaugeProjL2 S (((transferOpL2 S β) ^ (Θ - 2)) (w : L2Slice S)) =
      (((physTransferOpL2 S β) ^ (Θ - 2)) w : L2Slice S)
    rw [← physTransferOpL2_pow_coe S β (Θ - 2) w]
    exact (mem_physSubspace_iff S _).mp (((physTransferOpL2 S β) ^ (Θ - 2)) w).2
  have htr_lhs : (∑' x, ⟪b x, A_op (b x)⟫) =
      ∑' i : physPosIdx S hβ,
        (physEigenval S hβ i.1) ^ (Θ - 2) *
          ‖markedStepPhysOp S β F hF (physEigenvec S hβ i.1)‖ ^ 2 := by
    have hsum1 : Summable (fun x => ⟪b x, A_op (b x)⟫) := htr_ker.1.of_abs
    have hsp1 := (hsum1.comp_injective Sum.inl_injective).tsum_sum (hsum1.comp_injective Sum.inr_injective)
    change ∑' x, ⟪b x, A_op (b x)⟫ = _
    rw [hsp1]
    have hperp0 : ∀ j : w_perp, ⟪b (Sum.inr j), A_op (b (Sum.inr j))⟫ = 0 := fun j => by
      have hbi : b (Sum.inr j) = (b_perp j : L2Slice S) := by
        simp [b, combinePhysOrthoBasis]
      rw [hbi]
      have hmem : A_op (b_perp j : L2Slice S) ∈ physSubspace S := by
        change gaugeProjL2 S _ ∈ physSubspace S
        exact (mem_physSubspace_iff S _).mpr (ContinuousLinearMap.ext_iff.mp (gaugeProjL2_idem S) _)
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (physSubspace S) (b_perp j : L2Slice S)).mp (b_perp j).2 _ hmem
    have hsum_inl : Summable (fun x => ⟪b (Sum.inl x), A_op (b (Sum.inl x))⟫) :=
      hsum1.comp_injective Sum.inl_injective
    have hsp2 := (hsum_inl.comp_injective Sum.inl_injective).tsum_sum
      (hsum_inl.comp_injective Sum.inr_injective)
    rw [tsum_congr hperp0, tsum_zero, add_zero, hsp2]
    have hpow_sa : ∀ (m : ℕ) (x y : physSubspace S),
        ⟪((physTransferOpL2 S β) ^ m) x, y⟫ = ⟪x, ((physTransferOpL2 S β) ^ m) y⟫ := by
      intro m
      induction m with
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
    have hker0 : ∀ j : w_ker, ⟪b (Sum.inl (Sum.inr j)), A_op (b (Sum.inl (Sum.inr j)))⟫ = 0 := fun j => by
      have hbi : b (Sum.inl (Sum.inr j)) = ((b_ker j : physSubspace S) : L2Slice S) := by
        simp [b, combinePhysOrthoBasis, b_phys, combineSubspaceOrthoBasis]
      rw [hbi, hA_on_phys, ← Submodule.coe_inner, ← hpow_sa (Θ - 2)]
      have hTker : ((physTransferOpL2 S β) ^ (Θ - 2)) (b_ker j : physSubspace S) = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Θ - 2 ≠ 0)
        rw [hm, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        have h0 : physTransferOpL2 S β (b_ker j : physSubspace S) = 0 := (b_ker j).2
        rw [h0, map_zero]
      rw [hTker, inner_zero_left]
    rw [tsum_congr hker0, tsum_zero, add_zero]
    refine tsum_congr fun i => ?_
    have hbi : b (Sum.inl (Sum.inl i)) = (physEigenvec S hβ i.1 : L2Slice S) := by
      simp [b, combinePhysOrthoBasis, b_phys, combineSubspaceOrthoBasis, hb_pos]
    have hpow_eig : ∀ (n m : ℕ),
        ((physTransferOpL2 S β) ^ m) (physEigenvec S hβ n) =
          (physEigenval S hβ n) ^ m • physEigenvec S hβ n := by
      intro n m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
          hspec.2.2.2.1 n, smul_smul, pow_succ, mul_comm]
    rw [hbi, hA_on_phys, ← Submodule.coe_inner, ← hpow_sa (Θ - 2), hpow_eig i.1 (Θ - 2)]
    have hsmul : ⟪(physEigenval S hβ i.1) ^ (Θ - 2) • physEigenvec S hβ i.1,
        markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
          (markedStepPhysOp S β F hF (physEigenvec S hβ i.1))⟫ =
        (physEigenval S hβ i.1) ^ (Θ - 2) *
          ⟪physEigenvec S hβ i.1,
            markedStepPhysOp S β (reflectTwoSliceMark S F) hF.reflect
              (markedStepPhysOp S β F hF (physEigenvec S hβ i.1))⟫ := by
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
    rw [hsmul]
    congr 1
    rw [real_inner_comm, markedStepPhysOp_adjoint S β F hF, real_inner_self_eq_norm_sq]
  have htr_eq : (∑' x, ⟪b x, A_op (b x)⟫) =
      ∫ U₁, ∫ U₂,
        (∫ U₀, physIterKernel S β (Θ - 2) (U₂, U₀) *
          markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) ∂(sliceHaar S)) *
        markedStepKernel S β F (U₁, U₂)
        ∂(sliceHaar S) ∂(sliceHaar S) := htr_ker.2
  rw [← htr_lhs, htr_eq]
  -- Match the 3-fold integral by 2 applications of Fubini (`integral_integral_swap`):
  -- `(U₀, U₁, U₂) ↦ (U₁, U₀, U₂) ↦ (U₁, U₂, U₀)`.
  unfold twoSliceThreeSliceZeroIntegral
  let G : SpatialConfig S → SpatialConfig S → SpatialConfig S → ℝ :=
    fun U₀ U₁ U₂ =>
      markedStepKernel S β (reflectTwoSliceMark S F) (U₀, U₁) *
      markedStepKernel S β F (U₁, U₂) *
      physIterKernel S β (Θ - 2) (U₂, U₀)
  have hG_bound : ∀ U₀ U₁ U₂, ‖G U₀ U₁ U₂‖ ≤ M_F * M_F * M_R := fun U₀ U₁ U₂ => by
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul
      (mul_le_mul (markedStepKernel_abs_le_const S β (reflectTwoSliceMark S F) _ _)
        (markedStepKernel_abs_le_const S β F _ _) (abs_nonneg _) hM_F0)
      (physIterKernel_abs_le S β (Θ - 2) hR _ _) (abs_nonneg _) (mul_nonneg hM_F0 hM_F0)
  have hG_meas : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) =>
      G z.1 z.2.1 z.2.2) := by
    have m0 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.1) :=
      measurable_fst
    have m1 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.1) :=
      measurable_fst.comp measurable_snd
    have m2 : Measurable (fun z : SpatialConfig S × (SpatialConfig S × SpatialConfig S) => z.2.2) :=
      measurable_snd.comp measurable_snd
    exact (((measurable_markedStepKernel S β (reflectTwoSliceMark S F)).comp (m0.prodMk m1)).mul
      ((measurable_markedStepKernel S β F).comp (m1.prodMk m2))).mul
      ((measurable_physIterKernel S β (Θ - 2) hR).comp (m2.prodMk m0))
  have hG_int_01 : Integrable (Function.uncurry fun U₀ U₁ => ∫ U₂, G U₀ U₁ U₂ ∂(sliceHaar S))
      ((sliceHaar S).prod (sliceHaar S)) := by
    have hm012 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
        G q.1.1 q.1.2 q.2) :=
      hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hint012 : Integrable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
        G q.1.1 q.1.2 q.2) (((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S)) :=
      Integrable.of_bound hm012.aestronglyMeasurable (M_F * M_F * M_R)
        (Eventually.of_forall fun q => hG_bound q.1.1 q.1.2 q.2)
    exact hint012.integral_prod_left
  have hswap1 : (∫ U₀, ∫ U₁, ∫ U₂, G U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₀, ∫ U₂, G U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) :=
    integral_integral_swap hG_int_01
  have hswap2 : (∫ U₁, ∫ U₀, ∫ U₂, G U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) =
      ∫ U₁, ∫ U₂, ∫ U₀, G U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S) := by
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    have hG_int_02 : Integrable (Function.uncurry fun U₀ U₂ => G U₀ U₁ U₂)
        ((sliceHaar S).prod (sliceHaar S)) := by
      have hm02 : Measurable (Function.uncurry fun U₀ U₂ => G U₀ U₁ U₂) :=
        hG_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      exact Integrable.of_bound hm02.aestronglyMeasurable (M_F * M_F * M_R)
        (Eventually.of_forall fun p => hG_bound p.1 U₁ p.2)
    exact integral_integral_swap hG_int_02
  change (∫ U₀, ∫ U₁, ∫ U₂, G U₀ U₁ U₂ ∂(sliceHaar S) ∂(sliceHaar S) ∂(sliceHaar S)) = _
  rw [hswap1, hswap2]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  refine integral_congr_ae (Eventually.of_forall fun U₂ => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  dsimp only [G]; ring

/-- **MAIN THEOREM (Actual All-Links `t = 0` Spectral Endpoint, Exact Nonnegative `ker(T)` Parseval
Split, and Two-Sided Endpoint Bounds for Genuine Bounded Two-Slice Marks, `0 ≤ β`, `Θ ≥ 4`):**
Let `w := twoSliceMarkWeights S hβ E F hF`, `A_norm := markedStepNormPhysOp S β E F hF`, and
`R := Θ - 2 ≥ 2`. Then:
1. **Exact spectral trace identity:**
   `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ = ∑' i, exp(-(Θ - 2) * E_i) * ‖A_norm e_i‖²`.
2. **Exact nonnegative `ker(T)` Parseval split:**
   `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ = perNum E w (Θ - 2) 0 + ∑' i, exp(-(Θ - 2) * E_i) * (‖A_norm e_i‖² - col w i)`
   with `∀ i, 0 ≤ ‖A_norm e_i‖² - col w i` and `0 ≤ ∑' i, exp(-(Θ - 2) * E_i) * (‖A_norm e_i‖² - col w i)`.
3. **Two-sided endpoint bounds:**
   `perNum E w (Θ - 2) 0 ≤ full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ`
   AND
   `full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ ≤ F.bound ^ 2 * (full4DPeriodicWilsonPartition S β (Θ - 2) / E.r0 ^ (Θ - 2))`. -/
theorem full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    let w := twoSliceMarkWeights S hβ E F hF
    let A_norm := markedStepNormPhysOp S β E F hF
    let htΘ : 0 + 2 < Θ := by omega
    haveI : NeZero (Θ - 2) := ⟨by omega⟩
    full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ =
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 ∧
    full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 +
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) ∧
    (∀ i : physPosIdx S hβ,
      0 ≤ ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) ∧
    0 ≤ ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) ∧
    BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 ≤
      full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ ∧
    full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ ≤
      F.bound ^ 2 * (full4DPeriodicWilsonPartition S β (Θ - 2) / E.r0 ^ (Θ - 2)) := by
  intro w A_norm htΘ
  haveI : NeZero (Θ - 2) := ⟨by omega⟩
  have h1 : full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ =
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 := by
    rw [full4DTwoSliceMarkedIntegral_zero_eq_threeSlice S β F hF hΘ,
      twoSliceThreeSliceZero_eq_physTrace S hβ F hF hΘ,
      div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    have hΘ_split : E.r0 ^ Θ = E.r0 ^ (Θ - 2) * E.r0 ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hnorm_sm : ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 =
        (E.r0⁻¹) ^ 2 * ‖markedStepPhysOp S β F hF (physEigenvec S hβ i.1)‖ ^ 2 := by
      change ‖E.r0⁻¹ • markedStepPhysOp S β F hF (physEigenvec S hβ i.1)‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr E.r0_pos.le), mul_pow]
    rw [hnorm_sm, hΘ_split, mul_inv, inv_pow, ← physEigenval_div_r0_pow_eq_exp_neg_energy S hβ E i (Θ - 2),
      div_pow, div_eq_mul_inv]
    ring
  have hZ := physZth_eq_normalized_seamGauge S hβ E (Θ - 2) (by omega)
  have hspec := physTransferOpL2_spectral S hβ
  have hnorm_le : ∀ i : physPosIdx S hβ, ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 ≤ F.bound ^ 2 := fun i => by
    have hbd := markedStepNormPhysOp_norm_le S hβ E F hF (physEigenvec S hβ i.1)
    rw [hspec.2.2.2.2.1.1 i, mul_one] at hbd
    exact sq_le_sq' (by linarith [norm_nonneg (A_norm (physEigenvec S hβ i.1))]) hbd
  have hcol_le : ∀ i : physPosIdx S hβ,
      BridgeTwoMarkedThermalToVacuum.col w i ≤ ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 := fun i =>
    (twoSliceMarkWeights_col_le S hβ E F hF i).1
  have hker_pt_nn : ∀ i : physPosIdx S hβ,
      0 ≤ ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i := fun i =>
    sub_nonneg.mpr (hcol_le i)
  have hcol_nn : ∀ i : physPosIdx S hβ, 0 ≤ BridgeTwoMarkedThermalToVacuum.col w i := fun i =>
    tsum_nonneg fun j => twoSliceMarkWeights_nonneg S hβ E F hF j i
  have hs_col : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
        BridgeTwoMarkedThermalToVacuum.col w i) :=
    (hZ.1.mul_right (F.bound ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (hcol_nn i))
      (fun i => mul_le_mul_of_nonneg_left ((hcol_le i).trans (hnorm_le i)) (Real.exp_pos _).le)
  have hs_ker : Summable (fun i : physPosIdx S hβ =>
      Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
        (‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i)) :=
    (hZ.1.mul_right (F.bound ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_pos _).le (hker_pt_nn i))
      (fun i => mul_le_mul_of_nonneg_left (by linarith [hnorm_le i, hcol_nn i]) (Real.exp_pos _).le)
  have hper0 : BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 =
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          BridgeTwoMarkedThermalToVacuum.col w i := by
    unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
      BridgeTwoMarkedThermalToVacuum.col
    refine tsum_congr fun i => ?_
    simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
  have h2 : full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 +
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) := by
    rw [h1, hper0, ← hs_col.tsum_add hs_ker]
    refine tsum_congr fun i => by ring
  have hker_nn : 0 ≤ ∑' i : physPosIdx S hβ,
      Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
        (‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) :=
    tsum_nonneg fun i => mul_nonneg (Real.exp_pos _).le (hker_pt_nn i)
  have hlb : BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 ≤
      full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ := by
    linarith [h2, hker_nn]
  have hub : full4DTwoSliceMarkedIntegral S β F Θ 0 htΘ / E.r0 ^ Θ ≤
      F.bound ^ 2 * (full4DPeriodicWilsonPartition S β (Θ - 2) / E.r0 ^ (Θ - 2)) := by
    rw [h1, full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral S β (Θ - 2),
      ← hZ.2.1]
    unfold BridgeTwoMarkedThermalToVacuum.Zth
    rw [← tsum_mul_left]
    have hs_norm : Summable (fun i : physPosIdx S hβ =>
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2) :=
      (hZ.1.mul_right (F.bound ^ 2)).of_nonneg_of_le
        (fun i => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (fun i => mul_le_mul_of_nonneg_left (hnorm_le i) (Real.exp_pos _).le)
    refine Summable.tsum_le_tsum (fun i => ?_) hs_norm (hZ.1.mul_left (F.bound ^ 2))
    rw [mul_comm (F.bound ^ 2)]
    exact mul_le_mul_of_nonneg_left (hnorm_le i) (Real.exp_pos _).le
  exact ⟨h1, h2, hker_pt_nn, hker_nn, hlb, hub⟩

/-- **Reversed-Order `t = 0` Corollary (`F` at `0 → 1`, `θ F` at `1 → 2`):**
Yields `perNum E (adjW w_F) (Θ - 2) 0` plus the nonnegative `ker(T)` Parseval remainder for
`A_{θ F, norm} = A_norm*`. -/
theorem full4DTwoSliceMarkedIntegralReversed_zero_div_r0_eq_perNum_adjW_add_ker {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    let w := BridgeTwoMarkedThermalToVacuum.adjW (twoSliceMarkWeights S hβ E F hF)
    let A_adj := markedStepNormPhysOp S β E (reflectTwoSliceMark S F) hF.reflect
    let htΘ : 0 + 2 < Θ := by omega
    full4DTwoSliceMarkedIntegralReversed S β F Θ 0 htΘ / E.r0 ^ Θ =
      BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S hβ E) w ((Θ - 2 : ℕ) : ℝ) 0 +
      ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖A_adj (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) ∧
    0 ≤ ∑' i : physPosIdx S hβ,
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S hβ E i)) *
          (‖A_adj (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i) := by
  intro w A_adj htΘ
  have hmain := full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker S hβ E
    (reflectTwoSliceMark S F) hF.reflect hΘ
  have hw : twoSliceMarkWeights S hβ E (reflectTwoSliceMark S F) hF.reflect = w := by
    funext j i; exact twoSliceMarkWeights_reflect S hβ E F hF j i
  rw [full4DTwoSliceMarkedIntegralReversed_eq_reflect]
  have h2 := hmain.2.1
  have h4 := hmain.2.2.2.1
  rw [hw] at h2 h4
  exact ⟨h2, h4⟩

end ZeroSepTraceAndKernelSplit

-- ============================================================================
-- Section 3: Immediate Checks — Constant Mark & `β = 0` Rank-One Variance Split
-- ============================================================================

section ImmediateChecks

variable (S : SpatialSlice)

/-- Constant two-slice mark `F x v y := c` with uniform bound `|c|`. -/
def constTwoSliceMark (c : ℝ) : BoundedTwoSliceMark S where
  toFun := fun _ _ _ => c
  measurable' := measurable_const
  bound := |c|
  bound_nonneg := abs_nonneg c
  abs_le := fun _ _ _ => le_rfl

lemma constTwoSliceMark_gaugeInvariant (c : ℝ) :
    IsTwoSliceGaugeInvariant S (constTwoSliceMark S c) :=
  fun _ _ _ _ _ => rfl

lemma reflectTwoSliceMark_const (c : ℝ) :
    reflectTwoSliceMark S (constTwoSliceMark S c) = constTwoSliceMark S c := rfl

/-- For a constant mark `c`, `markedStepPhysOp S β (constTwoSliceMark S c) = c • physTransferOpL2 S β`. -/
theorem markedStepPhysOp_const (β c : ℝ) :
    markedStepPhysOp S β (constTwoSliceMark S c) (constTwoSliceMark_gaugeInvariant S c) =
      c • physTransferOpL2 S β := by
  ext1 u
  apply Subtype.ext
  have hker_c : ∀ x y, markedStepKernel S β (constTwoSliceMark S c) (x, y) =
      c * physIterKernel S β 1 (x, y) := fun x y => by
    unfold markedStepKernel constTwoSliceMark physIterKernel
    dsimp only
    rw [integral_const_mul]; rfl
  have h1 := gaugeProjL2_comp_transferOpL2_pow S β 1 le_rfl
  have hop : markedStepOpL2 S β (constTwoSliceMark S c) (u : L2Slice S) =
      c • ((gaugeProjL2 S ∘L ((transferOpL2 S β) ^ 1)) (u : L2Slice S)) := by
    rw [h1]
    apply Lp.ext
    have ha := kernelOp_coeFn_ae (sliceHaar S)
      (markedStepKernel S β (constTwoSliceMark S c))
      (measurable_markedStepKernel S β (constTwoSliceMark S c))
      (mul_nonneg (abs_nonneg c) (kernelCMax_pos S |β|).le)
      (markedStepKernel_abs_le_const S β (constTwoSliceMark S c)) (u : L2Slice S)
    have hb := kernelOp_coeFn_ae (sliceHaar S)
      (physIterKernel S β 1)
      (measurable_physIterKernel S β 1 le_rfl)
      (pow_nonneg (kernelCMax_pos S |β|).le 1)
      (physIterKernel_abs_le S β 1 le_rfl) (u : L2Slice S)
    have hsm := Lp.coeFn_smul c
      (kernelOp (sliceHaar S) (physIterKernel S β 1)
        (measurable_physIterKernel S β 1 le_rfl)
        (pow_nonneg (kernelCMax_pos S |β|).le 1)
        (physIterKernel_abs_le S β 1 le_rfl) (u : L2Slice S))
    filter_upwards [ha, hb, hsm] with x hxa hxb hxsm
    change (kernelOp (sliceHaar S) (markedStepKernel S β (constTwoSliceMark S c))
      (measurable_markedStepKernel S β (constTwoSliceMark S c))
      (mul_nonneg (abs_nonneg c) (kernelCMax_pos S |β|).le)
      (markedStepKernel_abs_le_const S β (constTwoSliceMark S c)) (u : L2Slice S)) x = _
    rw [hxa, hxsm, Pi.smul_apply, smul_eq_mul, hxb, L2.inner_def, L2.inner_def, ← integral_const_mul]
    have hsl1 : (kernelSlice (sliceHaar S) (markedStepKernel S β (constTwoSliceMark S c))
        (measurable_markedStepKernel S β (constTwoSliceMark S c))
        (mul_nonneg (abs_nonneg c) (kernelCMax_pos S |β|).le)
        (markedStepKernel_abs_le_const S β (constTwoSliceMark S c)) x) =ᵐ[sliceHaar S]
        fun y => markedStepKernel S β (constTwoSliceMark S c) (x, y) := MemLp.coeFn_toLp _
    have hsl2 : (kernelSlice (sliceHaar S) (physIterKernel S β 1)
        (measurable_physIterKernel S β 1 le_rfl)
        (pow_nonneg (kernelCMax_pos S |β|).le 1)
        (physIterKernel_abs_le S β 1 le_rfl) x) =ᵐ[sliceHaar S]
        fun y => physIterKernel S β 1 (x, y) := MemLp.coeFn_toLp _
    refine integral_congr_ae ?_
    filter_upwards [hsl1, hsl2] with y hy1 hy2
    rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hy1, hy2, hker_c x y]
    ring
  change markedStepOpL2 S β (constTwoSliceMark S c) (u : L2Slice S) =
    c • (physTransferOpL2 S β u : L2Slice S)
  rw [hop]
  congr 1
  change gaugeProjL2 S (((transferOpL2 S β) ^ 1) (u : L2Slice S)) = (physTransferOpL2 S β u : L2Slice S)
  rw [← physTransferOpL2_pow_coe S β 1 u, pow_one]
  exact (mem_physSubspace_iff S _).mp (physTransferOpL2 S β u).2

/-- **Constant-Mark Check:** For `constTwoSliceMark S c`, the `ker(T)` Parseval remainder vanishes
identically for every `i : physPosIdx S hβ` (`‖A_norm e_i‖² - col w_c i = 0`), and at `t = 0`:
`full4DTwoSliceMarkedIntegral S β (constTwoSliceMark S c) Θ 0 htΘ = c ^ 2 * full4DPeriodicWilsonPartition S β Θ`. -/
theorem constTwoSliceMark_ker_remainder_eq_zero {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (c : ℝ) :
    let F := constTwoSliceMark S c
    let hF := constTwoSliceMark_gaugeInvariant S c
    let w := twoSliceMarkWeights S hβ E F hF
    let A_norm := markedStepNormPhysOp S β E F hF
    ∀ i : physPosIdx S hβ,
      ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i = 0 := by
  intro F hF w A_norm i
  have hspec := physTransferOpL2_spectral S hβ
  have hA_ei : A_norm (physEigenvec S hβ i.1) =
      (E.r0⁻¹ * c * physEigenval S hβ i.1) • physEigenvec S hβ i.1 := by
    change E.r0⁻¹ • markedStepPhysOp S β F hF (physEigenvec S hβ i.1) = _
    rw [markedStepPhysOp_const S β c]
    change E.r0⁻¹ • (c • physTransferOpL2 S β (physEigenvec S hβ i.1)) = _
    rw [hspec.2.2.2.1 i.1, smul_smul, smul_smul, mul_assoc]
  have hnorm_sq : ‖A_norm (physEigenvec S hβ i.1)‖ ^ 2 =
      (E.r0⁻¹ * c * physEigenval S hβ i.1) ^ 2 := by
    rw [hA_ei, norm_smul, hspec.2.2.2.2.1.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have hcol_eq : BridgeTwoMarkedThermalToVacuum.col w i =
      (E.r0⁻¹ * c * physEigenval S hβ i.1) ^ 2 := by
    unfold BridgeTwoMarkedThermalToVacuum.col
    have hw_j : ∀ j : physPosIdx S hβ, w j i =
        if j = i then (E.r0⁻¹ * c * physEigenval S hβ i.1) ^ 2 else 0 := fun j => by
      dsimp only [w, twoSliceMarkWeights]
      rw [hA_ei, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
        ← Submodule.coe_inner]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, real_inner_self_eq_norm_sq, hspec.2.2.2.2.1.1 j, one_pow, mul_one]
      · rw [if_neg hji]
        rw [hspec.2.2.2.2.1.2 hji, mul_zero, zero_pow two_ne_zero]
    simp_rw [hw_j]
    rw [tsum_ite_eq]
  rw [hnorm_sq, hcol_eq, sub_self]

/-- Direct all-links constant-mark identity at `t = 0`:
`full4DTwoSliceMarkedIntegral S β (constTwoSliceMark S c) Θ 0 htΘ = c ^ 2 * full4DPeriodicWilsonPartition S β Θ`. -/
theorem full4DTwoSliceMarkedIntegral_zero_const_eq (β c : ℝ) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    full4DTwoSliceMarkedIntegral S β (constTwoSliceMark S c) Θ 0 (by omega) =
      c ^ 2 * full4DPeriodicWilsonPartition S β Θ := by
  unfold full4DTwoSliceMarkedIntegral full4DPeriodicWilsonPartition constTwoSliceMark
    reflectTwoSliceMark
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => by ring)

-- ----------------------------------------------------------------------------
-- `β = 0` Rank-One Check & Exact Variance Formula for the `ker(T)` Remainder
-- ----------------------------------------------------------------------------

/-- At `β = 0`, `wilsonTransferKernel S 0 U V = 1` identically. -/
lemma wilsonTransferKernel_zero (U V : SpatialConfig S) :
    wilsonTransferKernel S 0 U V = 1 := by
  unfold wilsonTransferKernel
  simp

/-- At `β = 0`, `iterKernel S 0 m U V = 1` for every `m ≥ 1`. -/
lemma iterKernel_zero {m : ℕ} (hm : 1 ≤ m) (U V : SpatialConfig S) :
    iterKernel S 0 m U V = 1 := by
  induction m generalizing U V with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change wilsonTransferKernel S 0 U V = 1
      exact wilsonTransferKernel_zero S U V
    | succ k' =>
      rw [iterKernel_add S 0 (k' + 1) 1 (by omega) le_rfl]
      have h1 : ∀ W, iterKernel S 0 (k' + 1) U W * iterKernel S 0 1 W V = 1 := fun W => by
        rw [ih (by omega) U W, show iterKernel S 0 1 W V = wilsonTransferKernel S 0 W V from rfl,
          wilsonTransferKernel_zero S W V, mul_one]
      simp_rw [h1]
      rw [integral_const, probReal_univ, one_smul]

/-- At `β = 0`, `physIterKernel S 0 m (U, V) = 1` for every `m ≥ 1`. -/
lemma physIterKernel_zero {m : ℕ} (hm : 1 ≤ m) (U V : SpatialConfig S) :
    physIterKernel S 0 m (U, V) = 1 := by
  unfold physIterKernel
  simp_rw [iterKernel_zero S hm]
  rw [integral_const, probReal_univ, one_smul]

/-- At `β = 0`, `seamGaugeProjectedCyclicKernelIntegral S 0 R = 1` for every `R ≥ 2`. -/
lemma seamGaugeProjectedCyclicKernelIntegral_zero {R : ℕ} [NeZero R] (_hR : 2 ≤ R) :
    seamGaugeProjectedCyclicKernelIntegral S 0 R = 1 := by
  unfold seamGaugeProjectedCyclicKernelIntegral
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, one_smul]

/-- The constant-1 observable on `SpatialConfig S`. -/
private def constOneObs : BoundedMeasurableObs (SpatialConfig S) where
  toFun := fun _ => 1
  measurable' := measurable_const
  bounded' := ⟨1, fun _ => by norm_num⟩

/-- The constant-1 unit vector in `physSubspace S`. -/
noncomputable def constOnePhys : physSubspace S :=
  ⟨obsToL2 S (constOneObs S), by
    rw [mem_physSubspace_iff, gaugeProjL2_obsToL2]
    congr 1
    ext U
    change (∫ _g : GaugeGroup S, (1 : ℝ) ∂(gaugeHaar S)) = 1
    rw [integral_const, probReal_univ, one_smul]⟩

lemma constOnePhys_coeFn_ae :
    ((constOnePhys S : physSubspace S) : L2Slice S) =ᵐ[sliceHaar S] fun _ => (1 : ℝ) :=
  obsToL2_coeFn_ae S (constOneObs S)

lemma constOnePhys_norm : ‖constOnePhys S‖ = 1 := by
  have h1 : ‖(constOnePhys S : L2Slice S)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h := constOnePhys_coeFn_ae S
    have hrew : (∫ x, ⟪(constOnePhys S : L2Slice S) x, (constOnePhys S : L2Slice S) x⟫ ∂(sliceHaar S)) =
        ∫ _x, (1 : ℝ) ∂(sliceHaar S) := by
      refine integral_congr_ae ?_
      filter_upwards [h] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hrew, integral_const, probReal_univ, one_smul]
  change ‖(constOnePhys S : L2Slice S)‖ = 1
  nlinarith [norm_nonneg (constOnePhys S : L2Slice S)]

/-- At `β = 0`, `physTransferOpL2 S 0 u = (∫ y, u y) • constOnePhys S` (rank-one projection onto
constants). -/
lemma physTransferOpL2_beta_zero_apply (u : physSubspace S) :
    physTransferOpL2 S 0 u = (∫ y, (u : L2Slice S) y ∂(sliceHaar S)) • constOnePhys S := by
  apply Subtype.ext
  apply Lp.ext
  have hbd : ∀ U V, |Function.uncurry (wilsonTransferKernel S 0) (U, V)| ≤ kernelCMax S |0| :=
    fun U V => by
      dsimp only [Function.uncurry]
      rw [abs_of_pos (wilsonTransferKernel_pos S 0 U V)]
      exact (wilsonTransferKernel_bounds_abs S 0 U V).2
  have h1 := kernelOp_coeFn_ae (sliceHaar S)
    (Function.uncurry (wilsonTransferKernel S 0))
    (measurable_wilsonTransferKernel S 0)
    (kernelCMax_pos S |0|).le hbd (u : L2Slice S)
  have hsm := Lp.coeFn_smul (∫ y, (u : L2Slice S) y ∂(sliceHaar S)) (constOnePhys S : L2Slice S)
  have hone := constOnePhys_coeFn_ae S
  filter_upwards [h1, hsm, hone] with x hx1 hxsm hxone
  change (kernelOp (sliceHaar S) (Function.uncurry (wilsonTransferKernel S 0))
    (measurable_wilsonTransferKernel S 0) (kernelCMax_pos S |0|).le hbd (u : L2Slice S)) x =
    ((∫ y, (u : L2Slice S) y ∂(sliceHaar S)) • (constOnePhys S : L2Slice S)) x
  rw [hx1, hxsm, Pi.smul_apply, hxone, smul_eq_mul, mul_one, L2.inner_def]
  have hsl : (kernelSlice (sliceHaar S) (Function.uncurry (wilsonTransferKernel S 0))
      (measurable_wilsonTransferKernel S 0) (kernelCMax_pos S |0|).le hbd x) =ᵐ[sliceHaar S]
      fun y => wilsonTransferKernel S 0 x y := MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [hsl] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy, wilsonTransferKernel_zero S x y, mul_one]

/-- **`β = 0` Rank-One Theorem:**
At `β = 0`, `E.r0 = 1`, `physEigenval S le_rfl 0 = 1`, and `physTransferOpL2 S 0` is strictly
rank-one: every `i : physPosIdx S le_rfl` satisfies `i.1 = 0`. -/
theorem physTransferOpL2_beta_zero_rank_one (E : PrincipalEigenpair S 0) :
    E.r0 = 1 ∧
    physEigenval S (le_refl 0) 0 = 1 ∧
    (∀ i : physPosIdx S (le_refl 0), i.1 = 0) := by
  have hT_one : physTransferOpL2 S 0 (constOnePhys S) = constOnePhys S := by
    rw [physTransferOpL2_beta_zero_apply S (constOnePhys S)]
    have hint : (∫ y, (constOnePhys S : L2Slice S) y ∂(sliceHaar S)) = 1 := by
      have hrew : (∫ y, (constOnePhys S : L2Slice S) y ∂(sliceHaar S)) =
          ∫ _y, (1 : ℝ) ∂(sliceHaar S) :=
        integral_congr_ae (constOnePhys_coeFn_ae S)
      rw [hrew, integral_const, probReal_univ, one_smul]
    rw [hint, one_smul]
  have hnorm_le : ‖physTransferOpL2 S 0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    rw [physTransferOpL2_beta_zero_apply S u, norm_smul, constOnePhys_norm S, mul_one,
      Real.norm_eq_abs, one_mul]
    have hcs : |∫ y, (u : L2Slice S) y ∂(sliceHaar S)| ≤ ‖constOnePhys S‖ * ‖u‖ := by
      have hin : ⟪(constOnePhys S : L2Slice S), (u : L2Slice S)⟫ =
          ∫ y, (u : L2Slice S) y ∂(sliceHaar S) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [constOnePhys_coeFn_ae S] with y hy
        rw [RCLike.inner_apply, conj_trivial, hy, mul_one]
      rw [← hin]
      exact abs_real_inner_le_norm (constOnePhys S : L2Slice S) (u : L2Slice S)
    rwa [constOnePhys_norm S, one_mul] at hcs
  have hnorm_ge : 1 ≤ ‖physTransferOpL2 S 0‖ := by
    have h := (physTransferOpL2 S 0).le_opNorm (constOnePhys S)
    rw [hT_one, constOnePhys_norm S, mul_one] at h
    exact h
  have hnorm_eq : ‖physTransferOpL2 S 0‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hspec := physTransferOpL2_spectral S (le_refl 0)
  have hr0_eq : E.r0 = 1 := by
    have h0 := (physEigenval_zero_eq_r0 S (le_refl 0) E).1
    have h1 := hspec.2.1
    linarith [h0, h1, hnorm_eq]
  have hlam0_eq : physEigenval S (le_refl 0) 0 = 1 := by
    rw [(physEigenval_zero_eq_r0 S (le_refl 0) E).1, hr0_eq]
  have hrank1 : ∀ i : physPosIdx S (le_refl 0), i.1 = 0 := by
    intro i
    by_contra hne
    haveI : NeZero (2 : ℕ) := ⟨by omega⟩
    have hZ2 := physZth_eq_normalized_seamGauge S (le_refl 0) E 2 le_rfl
    have hZ2_eq : BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S (le_refl 0) E) (2 : ℝ) = 1 := by
      have h2 := hZ2.2.1
      rw [Nat.cast_ofNat] at h2
      rw [h2, seamGaugeProjectedCyclicKernelIntegral_zero S le_rfl, hr0_eq, one_pow, div_one]
    let i0 : physPosIdx S (le_refl 0) := ⟨0, by rw [hlam0_eq]; exact zero_lt_one⟩
    have hi_ne : i ≠ i0 := fun h => hne (congrArg Subtype.val h)
    have hpair_le :
        Real.exp (-((2 : ℝ) * physExcitationEnergy S (le_refl 0) E i0)) +
        Real.exp (-((2 : ℝ) * physExcitationEnergy S (le_refl 0) E i)) ≤
        BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S (le_refl 0) E) (2 : ℝ) := by
      unfold BridgeTwoMarkedThermalToVacuum.Zth
      have hsub := hZ2.1.sum_le_tsum ({i0, i} : Finset (physPosIdx S (le_refl 0)))
        (fun k _ => (Real.exp_pos _).le)
      rwa [Finset.sum_pair hi_ne.symm] at hsub
    have hE0 : physExcitationEnergy S (le_refl 0) E i0 = 0 := by
      unfold physExcitationEnergy
      rw [show i0.1 = 0 from rfl, hlam0_eq, hr0_eq, div_one, Real.log_one, neg_zero]
    rw [hE0, mul_zero, neg_zero, Real.exp_zero, hZ2_eq] at hpair_le
    linarith [Real.exp_pos (-((2 : ℝ) * physExcitationEnergy S (le_refl 0) E i))]
  exact ⟨hr0_eq, hlam0_eq, hrank1⟩

/-- **`β = 0` Rank-One Variance Split at `t = 0` (`Θ ≥ 4`):**
At `β = 0`, for any bounded gauge-invariant two-slice mark `F`:
1. `full4DTwoSliceMarkedIntegral S 0 F Θ 0 htΘ = ∫ x, (∫ y, markedStepKernel S 0 F (x, y))²`,
2. `perNum E w_F (Θ - 2) 0 = (∫ x, ∫ y, markedStepKernel S 0 F (x, y))²`,
3. The `ker(T)` Parseval remainder at `t = 0` is **EXACTLY** the variance of the slice-averaged
   mark `x ↦ ∫ y, markedStepKernel S 0 F (x, y)`:
   `∫ x, (∫ y, markedStepKernel S 0 F (x, y))² - (∫ x, ∫ y, markedStepKernel S 0 F (x, y))² ≥ 0`. -/
theorem full4DTwoSliceMarkedIntegral_zero_beta_zero_variance_split
    (E : PrincipalEigenpair S 0) (F : BoundedTwoSliceMark S)
    (hF : IsTwoSliceGaugeInvariant S F) {Θ : ℕ} [NeZero Θ] (hΘ : 4 ≤ Θ) :
    let w := twoSliceMarkWeights S (le_refl 0) E F hF
    let A_norm := markedStepNormPhysOp S 0 E F hF
    let htΘ : 0 + 2 < Θ := by omega
    full4DTwoSliceMarkedIntegral S 0 F Θ 0 htΘ =
      ∫ x : SpatialConfig S, (∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y) ∂(sliceHaar S)) ^ 2
        ∂(sliceHaar S) ∧
    BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S (le_refl 0) E) w ((Θ - 2 : ℕ) : ℝ) 0 =
      (∫ x : SpatialConfig S, ∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y)
        ∂(sliceHaar S) ∂(sliceHaar S)) ^ 2 ∧
    (∑' i : physPosIdx S (le_refl 0),
        Real.exp (-(((Θ - 2 : ℕ) : ℝ) * physExcitationEnergy S (le_refl 0) E i)) *
          (‖A_norm (physEigenvec S (le_refl 0) i.1)‖ ^ 2 - BridgeTwoMarkedThermalToVacuum.col w i)) =
      (∫ x : SpatialConfig S, (∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y) ∂(sliceHaar S)) ^ 2
        ∂(sliceHaar S)) -
      (∫ x : SpatialConfig S, ∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y)
        ∂(sliceHaar S) ∂(sliceHaar S)) ^ 2 := by
  intro w A_norm htΘ
  have hrank := physTransferOpL2_beta_zero_rank_one S E
  have hr0 : E.r0 = 1 := hrank.1
  have hlam0 : physEigenval S (le_refl 0) 0 = 1 := hrank.2.1
  have huniq : ∀ i : physPosIdx S (le_refl 0), i.1 = 0 := hrank.2.2
  have hspec := physTransferOpL2_spectral S (le_refl 0)
  let i0 : physPosIdx S (le_refl 0) := ⟨0, by rw [hlam0]; exact zero_lt_one⟩
  -- First: `e₀ = ± constOnePhys S` because `T e₀ = e₀ = (∫ e₀) • constOnePhys S` and `‖e₀‖ = 1`
  set c0 : ℝ := ∫ y, (physEigenvec S (le_refl 0) 0 : L2Slice S) y ∂(sliceHaar S)
  have he0_eq : physEigenvec S (le_refl 0) 0 = c0 • constOnePhys S := by
    have h1 := hspec.2.2.2.1 0
    rw [hlam0, one_smul] at h1
    rw [← h1, physTransferOpL2_beta_zero_apply S (physEigenvec S (le_refl 0) 0)]
  have hc0_sq : c0 ^ 2 = 1 := by
    have hn : ‖physEigenvec S (le_refl 0) 0‖ = 1 := hspec.2.2.2.2.1.1 i0
    rw [he0_eq, norm_smul, constOnePhys_norm S, mul_one, Real.norm_eq_abs] at hn
    rw [← sq_abs, hn, one_pow]
  -- Compute `(A_F (constOnePhys S)) x = ∫ y, markedStepKernel S 0 F (x, y)` a.e.
  have hA1_ae : ((markedStepPhysOp S 0 F hF (constOnePhys S) : physSubspace S) : L2Slice S) =ᵐ[sliceHaar S]
      fun x => ∫ y, markedStepKernel S 0 F (x, y) ∂(sliceHaar S) := by
    have h1 := kernelOp_coeFn_ae (sliceHaar S)
      (markedStepKernel S 0 F)
      (measurable_markedStepKernel S 0 F)
      (mul_nonneg F.bound_nonneg (kernelCMax_pos S |0|).le)
      (markedStepKernel_abs_le_const S 0 F) (constOnePhys S : L2Slice S)
    filter_upwards [h1] with x hx
    change (kernelOp (sliceHaar S) (markedStepKernel S 0 F)
      (measurable_markedStepKernel S 0 F)
      (mul_nonneg F.bound_nonneg (kernelCMax_pos S |0|).le)
      (markedStepKernel_abs_le_const S 0 F) (constOnePhys S : L2Slice S)) x = _
    rw [hx, L2.inner_def]
    have hsl : (kernelSlice (sliceHaar S) (markedStepKernel S 0 F)
        (measurable_markedStepKernel S 0 F)
        (mul_nonneg F.bound_nonneg (kernelCMax_pos S |0|).le)
        (markedStepKernel_abs_le_const S 0 F) x) =ᵐ[sliceHaar S]
        fun y => markedStepKernel S 0 F (x, y) := MemLp.coeFn_toLp _
    refine integral_congr_ae ?_
    filter_upwards [hsl, constOnePhys_coeFn_ae S] with y hy1 hy2
    rw [RCLike.inner_apply, conj_trivial, hy1, hy2, one_mul]
  -- 1. Direct evaluation of `full4DTwoSliceMarkedIntegral S 0 F Θ 0 htΘ`
  have h1 : full4DTwoSliceMarkedIntegral S 0 F Θ 0 htΘ =
      ∫ x : SpatialConfig S, (∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y) ∂(sliceHaar S)) ^ 2
        ∂(sliceHaar S) := by
    rw [full4DTwoSliceMarkedIntegral_zero_eq_threeSlice S 0 F hF hΘ]
    unfold twoSliceThreeSliceZeroIntegral
    simp_rw [physIterKernel_zero S (by omega : 1 ≤ Θ - 2), mul_one]
    -- Swap `U₀, U₁` so `U₁` is outer, then use `K[θ F](U₀, U₁) = K[F](U₁, U₀)`
    have hint01 : Integrable (Function.uncurry fun U₀ U₁ =>
          ∫ U₂, markedStepKernel S 0 (reflectTwoSliceMark S F) (U₀, U₁) *
            markedStepKernel S 0 F (U₁, U₂) ∂(sliceHaar S))
        ((sliceHaar S).prod (sliceHaar S)) := by
      set M_F := F.bound * kernelCMax S |0|
      have hM_F0 : 0 ≤ M_F := mul_nonneg F.bound_nonneg (kernelCMax_pos S |0|).le
      have hm012 : Measurable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          markedStepKernel S 0 (reflectTwoSliceMark S F) (q.1.1, q.1.2) *
          markedStepKernel S 0 F (q.1.2, q.2)) :=
        ((measurable_markedStepKernel S 0 (reflectTwoSliceMark S F)).comp measurable_fst).mul
          ((measurable_markedStepKernel S 0 F).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hint012 : Integrable (fun q : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
          markedStepKernel S 0 (reflectTwoSliceMark S F) (q.1.1, q.1.2) *
          markedStepKernel S 0 F (q.1.2, q.2))
          (((sliceHaar S).prod (sliceHaar S)).prod (sliceHaar S)) :=
        Integrable.of_bound hm012.aestronglyMeasurable (M_F * M_F) (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (markedStepKernel_abs_le_const S 0 (reflectTwoSliceMark S F) _ _)
            (markedStepKernel_abs_le_const S 0 F _ _) (abs_nonneg _) hM_F0)
      exact hint012.integral_prod_left
    rw [integral_integral_swap hint01]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hinner : ∀ U₀, (∫ U₂, markedStepKernel S 0 (reflectTwoSliceMark S F) (U₀, x) *
          markedStepKernel S 0 F (x, U₂) ∂(sliceHaar S)) =
        markedStepKernel S 0 F (x, U₀) *
          (∫ U₂, markedStepKernel S 0 F (x, U₂) ∂(sliceHaar S)) := fun U₀ => by
      rw [integral_const_mul, markedStepKernel_reflect S 0 F U₀ x]
    simp_rw [hinner]
    rw [integral_mul_const, sq]
  -- 2. Direct evaluation of `perNum E w (Θ - 2) 0` (only `i = i0`, `j = i0` exists!)
  have hsub : ∀ i : physPosIdx S (le_refl 0), i = i0 := fun i => Subtype.ext (huniq i)
  have hE0 : physExcitationEnergy S (le_refl 0) E i0 = 0 := by
    unfold physExcitationEnergy
    rw [show i0.1 = 0 from rfl, hlam0, hr0, div_one, Real.log_one, neg_zero]
  have hw00 : w i0 i0 =
      (∫ x : SpatialConfig S, ∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y)
        ∂(sliceHaar S) ∂(sliceHaar S)) ^ 2 := by
    dsimp only [w, twoSliceMarkWeights, markedStepNormPhysOp]
    change ⟪physEigenvec S (le_refl 0) 0,
      E.r0⁻¹ • markedStepPhysOp S 0 F hF (physEigenvec S (le_refl 0) 0)⟫ ^ 2 = _
    rw [hr0, inv_one, one_smul, he0_eq, map_smul, Submodule.coe_inner, Submodule.coe_smul,
      Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, hc0_sq, one_mul, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [constOnePhys_coeFn_ae S, hA1_ae] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_one]
  have h2 : BridgeTwoMarkedThermalToVacuum.perNum (physExcitationEnergy S (le_refl 0) E) w ((Θ - 2 : ℕ) : ℝ) 0 =
      (∫ x : SpatialConfig S, ∫ y : SpatialConfig S, markedStepKernel S 0 F (x, y)
        ∂(sliceHaar S) ∂(sliceHaar S)) ^ 2 := by
    unfold BridgeTwoMarkedThermalToVacuum.perNum BridgeTwoMarkedThermalToVacuum.inner
    rw [tsum_eq_single i0 (fun j hj => absurd (hsub j) hj),
      tsum_eq_single i0 (fun j hj => absurd (hsub j) hj)]
    rw [hE0, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_zero, neg_zero, Real.exp_zero, one_mul, hw00]
  -- 3. Variance formula for the `ker(T)` Parseval remainder follows immediately from the main theorem!
  have hmain := full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker S (le_refl 0) E F hF hΘ
  have hsplit := hmain.2.1
  rw [hr0, one_pow, div_one, h1, h2] at hsplit
  exact ⟨h1, h2, by linarith⟩

end ImmediateChecks

-- ============================================================================
-- Strict Standard-Axiom Audit (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

#print axioms twoSliceSeamRSlice_zero_eq_threeSlice
#print axioms full4DTwoSliceMarkedIntegral_zero_eq_threeSlice
#print axioms twoSliceThreeSliceZero_eq_physTrace
#print axioms full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker
#print axioms full4DTwoSliceMarkedIntegralReversed_zero_div_r0_eq_perNum_adjW_add_ker
#print axioms markedStepPhysOp_const
#print axioms constTwoSliceMark_ker_remainder_eq_zero
#print axioms full4DTwoSliceMarkedIntegral_zero_const_eq
#print axioms physTransferOpL2_beta_zero_rank_one
#print axioms full4DTwoSliceMarkedIntegral_zero_beta_zero_variance_split

end MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint
