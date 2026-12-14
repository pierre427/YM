/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Core.RealTanh
import MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge
import MathIR.YM.SU2WilsonGlauberHeatBathUniformGapBridge
import MathIR.YM.SU2UnconditionalW1DobrushinDischarge

/-!
# Wave 8 (Wall 2): Unconditional 4D `SU(2)` Single-Link Heat-Bath Bubley–Dyer `L²` Spectral Gap

Turns Wave 7's measurable Bubley–Dyer / Ollivier coarse Ricci spectral-gap engine
(`SU2CoarseRicciPathCouplingSpectralGapBridge`) into a **100% UNCONDITIONAL 4D `SU(2)` single-link
heat-bath Glauber `L²` Dirichlet spectral gap** directly on the actual finite-volume 4D `SU(2)`
product-Haar Wilson measure `wilsonMeasure (prodHaar (Fin N)) β P` — with **ZERO abstract `κ`
hypothesis** and **ZERO coupling assumption**!

## What this module establishes

1. **Exact Random-Scan Single-Link Heat-Bath Markov Kernel & Reversibility (Section 1):**
   - `singleLinkHeatBathMeasure μ_single β P i U`: pushes forward the exact single-link conditional
     Wilson measure `condWilsonMeasure μ_single β P i U` along `u ↦ Function.update U i u`.
   - `heatBathGlauberKernel μ_single β P : Kernel (Fin N → SU2) (Fin N → SU2)` (`[NeZero N]`):
     exact random-scan single-link heat-bath Markov kernel
     `K_HB(U, ·) = N⁻¹ ∑_{i : Fin N} singleLinkHeatBathMeasure μ_single β P i U`, with proved
     `IsMarkovKernel` instance and exact action
     `kernelApply K_HB F U = (1 / N) * ∑ i, heatBathOp μ_single β P i F U`.
   - `isReversibleKernel_heatBathGlauberKernel`: proves exact `wilsonMeasure`-reversibility
     directly from `SU2WilsonGlauberHeatBathUniformGap.integral_wilsonMeasure_heatBathOp` (exact
     DLR invariance) and `heatBathOp_mul_of_indep`.
   - `dirichletForm_heatBathGlauberKernel_eq`: proves the exact local-variance Dirichlet form
     identity
     `dirichletForm K_HB μ_W F = (1 / N) * ∑ i, ∫ U, (F U - heatBathOp μ_single β P i F U)^2 ∂μ_W`.

2. **Unconditional Bubley–Dyer 1-Link Hamming Contraction (Section 2):**
   - `hammingDist U V := ∑ i : Fin N, if U i = V i then 0 else 1` (finite diameter `≤ N`).
   - `abs_heatBathOp_sub_le_one_add_sharpDobrushin`: for any 1-link-adjacent pair `(U, V)` differing
     at link `j` and any bounded measurable `L`-Lipschitz `F`,
     `|heatBathOp i F U - heatBathOp i F V| ≤ (1 + sharpDobrushin β P i j) * L` (`i ≠ j`) and
     `= 0` (`i = j`), proved directly from `condWilsonExpect_single_neighbor_tanh_abs_bound`.
   - `heatBathGlauber_bubley_dyer_global_lipContraction`: exact Bubley–Dyer hybrid-path induction
     proves global Lipschitz contraction
     `MeasurableLipContraction K_HB hammingDist (1 - (1 - (3 * d_plaq) * Real.tanh |β|) / N)`
     whenever `(3 * d_plaq) * Real.tanh |β| ≤ 1` (`d_plaq = 6` on 4D all-links gives
     `18 * Real.tanh |β| ≤ 1`; `d_plaq = 4` gives `12 * Real.tanh |β| ≤ 1`).

3. **Unconditional 4D `SU(2)` `L²` Spectral Gap & Volume-Uniform Local Poincaré Inequality (Section 3):**
   - `unconditional_4d_su2_heatBath_bubley_dyer_spectral_gap`: feeds Sections 1–2 directly into
     Wave 7's `measurable_poincare_of_lipContraction` and `measurable_l2_contraction_of_lipContraction`,
     establishing for EVERY 4D lattice (`∀ i, (incidentPlaqs P i).card ≤ 6`) and EVERY `β : ℝ` with
     `18 * Real.tanh |β| < 1` on `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
     1. Strict spectral gap `κ_N(β) = (1 - 18 * Real.tanh |β|) / N > 0`,
     2. Global `L²` Dirichlet spectral gap `κ_N(β) * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
     3. **Volume-uniform local heat-bath Poincaré inequality** (constant `1 - 18 * Real.tanh |β| > 0`
        completely independent of lattice volume `N`!):
        `(1 - 18 * Real.tanh |β|) * variance F μ_W ≤ ∑ i, ∫ U, (F U - heatBathOp su2Haar β P i F U)^2 ∂μ_W`,
     4. Exponential `L²` variance contraction under iterated heat-bath sweeps.
   - `unconditional_4d_su2_heatBath_gap_for_abs_beta_le_one_div_18`: explicit numeric corollary
     via `MathIR.RealTanh.tanh_lt_self`, proving `18 * Real.tanh |β| < 1` for ALL `|β| ≤ 1 / 18`
     (and `12 * Real.tanh |β| < 1` for ALL `|β| ≤ 1 / 12` when `d_plaq = 4`).
   - `unconditional_4d_su2_heatBath_gap_and_w1_chordal_windows`: pairs the unconditional 4D `SU(2)`
     heat-bath `L²` spectral gap (`|β| ≤ 1 / 18`, sharp `18 * Real.tanh |β| < 1`) with
     `SU2UnconditionalW1DobrushinDischarge`'s zero-hypothesis `su2Haar` single-link `W₁` chordal
     response `(β / 2) * L * ΔS.norm` (giving `1 - 9 * β > 0` for `0 ≤ β < 1 / 9` on 4D all-links
     and `1 - 7 * β > 0` for `0 < β < 1 / 7` in 4D axial gauge).

## `what_it_does_not_establish` (Gate-C Honesty)

- This module establishes an **unconditional strong-coupling** `L²` spectral gap for 4D `SU(2)`
  single-link heat-bath Glauber dynamics (`18 * Real.tanh |β| < 1`, covering all `|β| ≤ 1 / 18`,
  plus `d_plaq = 4` covering `|β| ≤ 1 / 12`, and paired with the zero-hypothesis `su2Haar` `W₁`
  single-link chordal window `β < 1 / 7` in 4D axial gauge).
- The `18 * Real.tanh |β| < 1` single-link Dobrushin/Bubley–Dyer argument is **Abelian-blind** and
  cannot by itself cross 4D `U(1)`'s deconfining transition `β_c(U(1)) ≈ 1.01` into the
  intermediate/weak-coupling window `β ∈ [1.5, 15]`; closing Wall 2 there requires genuinely
  non-Abelian `SU(2) ≠ U(1)` coarse-block contraction.
- Does not close Wall 1 (multi-scale UV RG chart propagation) or construct the continuum 4D `SU(2)`
  Yang–Mills mass gap.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge

open MathIR.RealTanh (tanh_lt_self tanh_le_self tanh_nonneg)
open MathIR.Techniques.CoarseRicciGap (IsLip)
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2CoarseRicciPathCouplingSpectralGapBridge

-- ============================================================================
-- Section 1: Exact Random-Scan Single-Link Heat-Bath Markov Kernel
-- ============================================================================

section HeatBathKernel

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Single-link heat-bath transition measure at link `i`: pushes forward the exact single-link
    conditional Wilson measure `condWilsonMeasure μ_single β P i U` along
    `u ↦ Function.update U i u`. -/
noncomputable def singleLinkHeatBathMeasure (μ_single : Measure SU2) (β : ℝ)
    (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2) : Measure (Fin N → SU2) :=
  (condWilsonMeasure μ_single β P i U).map (Function.update U i)

/-- Every single-link heat-bath transition measure is a probability measure. -/
theorem isProbabilityMeasure_singleLinkHeatBathMeasure
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2) :
    IsProbabilityMeasure (singleLinkHeatBathMeasure μ_single β P i U) := by
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  exact Measure.isProbabilityMeasure_map (measurable_update_link i U).aemeasurable

/-- Integrating a bounded measurable `F : (Fin N → SU2) → ℝ` against `singleLinkHeatBathMeasure`
    recovers `heatBathOp μ_single β P i F U` identically. -/
theorem integral_singleLinkHeatBathMeasure
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) (U : Fin N → SU2)
    {F : (Fin N → SU2) → ℝ} (hFm : Measurable F) :
    ∫ W, F W ∂(singleLinkHeatBathMeasure μ_single β P i U) =
      heatBathOp μ_single β P i F U := by
  unfold singleLinkHeatBathMeasure heatBathOp
  rw [integral_map (measurable_update_link i U).aemeasurable hFm.aestronglyMeasurable,
    integral_condWilsonMeasure_eq μ_single β P i U (fun u => F (Function.update U i u))]

/-- Joint measurability of `(U, u) ↦ condWilsonWeight β P i U u`. -/
private lemma measurable_condWilsonWeight_pair (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) :
    Measurable (fun p : (Fin N → SU2) × SU2 => condWilsonWeight β P i p.1 p.2) := by
  unfold condWilsonWeight condWilsonAction
  exact Real.continuous_exp.measurable.comp
    (measurable_const.mul ((measurable_wilsonAction (incidentPlaqs P i)).comp
      (measurable_update_pair i)))

/-- Measurability of `U ↦ condWilsonZ μ_single β P i U`. -/
private lemma measurable_condWilsonZ (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) :
    Measurable (fun U : Fin N → SU2 => condWilsonZ μ_single β P i U) := by
  unfold condWilsonZ
  exact (measurable_condWilsonWeight_pair β P i).stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of the measure-valued map `U ↦ singleLinkHeatBathMeasure μ_single β P i U`. -/
theorem measurable_singleLinkHeatBathMeasure
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N) :
    Measurable (singleLinkHeatBathMeasure μ_single β P i) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have heval : (fun U : Fin N → SU2 => singleLinkHeatBathMeasure μ_single β P i U s) =
      fun U => (ENNReal.ofReal (condWilsonZ μ_single β P i U))⁻¹ *
        ∫⁻ u, s.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update U i u) *
          ENNReal.ofReal (condWilsonWeight β P i U u) ∂μ_single := by
    funext U
    unfold singleLinkHeatBathMeasure condWilsonMeasure
    rw [Measure.map_apply (measurable_update_link i U) hs]
    simp only [Measure.smul_apply, smul_eq_mul]
    congr 1
    rw [withDensity_apply _ ((measurable_update_link i U) hs)]
    rw [← lintegral_indicator ((measurable_update_link i U) hs)]
    refine lintegral_congr fun u => ?_
    by_cases hu : Function.update U i u ∈ s
    · have hu' : u ∈ Function.update U i ⁻¹' s := hu
      simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
    · have hu' : u ∉ Function.update U i ⁻¹' s := hu
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  rw [heval]
  have hZ : Measurable (fun U : Fin N → SU2 => (ENNReal.ofReal (condWilsonZ μ_single β P i U))⁻¹) :=
    (ENNReal.measurable_ofReal.comp (measurable_condWilsonZ μ_single β P i)).inv
  have hInd : Measurable (fun p : (Fin N → SU2) × SU2 =>
      s.indicator (fun _ => (1 : ℝ≥0∞)) (Function.update p.1 i p.2)) :=
    (measurable_const.indicator hs).comp (measurable_update_pair i)
  have hW : Measurable (fun p : (Fin N → SU2) × SU2 =>
      ENNReal.ofReal (condWilsonWeight β P i p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_condWilsonWeight_pair β P i)
  exact hZ.mul ((hInd.mul hW).lintegral_prod_right')

/-- **Exact Random-Scan Single-Link Heat-Bath Glauber Markov Kernel** on `Fin N → SU2`:
    picks a link `i : Fin N` uniformly at random and resamples `U i` from the exact conditional
    Wilson measure `condWilsonMeasure μ_single β P i U`. -/
noncomputable def heatBathGlauberKernel (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) : Kernel (Fin N → SU2) (Fin N → SU2) where
  toFun U := ((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hsum : (fun U => (((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U) s) =
        fun U => (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U s := by
      funext U; simp
    rw [hsum]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => ?_)
    exact (Measure.measurable_coe hs).comp (measurable_singleLinkHeatBathMeasure μ_single β P i)

/-- For `N ≠ 0`, `heatBathGlauberKernel μ_single β P` is an exact `IsMarkovKernel`. -/
instance isMarkovKernel_heatBathGlauberKernel [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    IsMarkovKernel (heatBathGlauberKernel μ_single β P) := by
  refine ⟨fun U => ⟨?_⟩⟩
  change (((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U) Set.univ = 1
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  have h1 : ∀ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U Set.univ = 1 := fun i => by
    haveI := isProbabilityMeasure_singleLinkHeatBathMeasure μ_single β P i U
    exact measure_univ
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  exact ENNReal.inv_mul_cancel hN0 hNtop

/-- `kernelApply (heatBathGlauberKernel μ_single β P) F U` equals the exact uniform average
    `(1 / N) * ∑ i : Fin N, heatBathOp μ_single β P i F U` for every bounded measurable `F`. -/
theorem kernelApply_heatBathGlauberKernel [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} (hFb : IsBoundedMeasurable F) (U : Fin N → SU2) :
    kernelApply (heatBathGlauberKernel μ_single β P) F U =
      (1 / (N : ℝ)) * ∑ i : Fin N, heatBathOp μ_single β P i F U := by
  obtain ⟨hFm, M, hM⟩ := hFb
  unfold kernelApply
  change ∫ W, F W ∂(((N : ℝ≥0∞)⁻¹) • ∑ i : Fin N, singleLinkHeatBathMeasure μ_single β P i U) = _
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable F (singleLinkHeatBathMeasure μ_single β P i U) := fun i _ => by
    haveI := isProbabilityMeasure_singleLinkHeatBathMeasure μ_single β P i U
    exact Integrable.of_bound hFm.aestronglyMeasurable M
      (ae_of_all _ fun W => by simpa [Real.norm_eq_abs] using hM W)
  rw [integral_smul_measure, integral_finsetSum_measure hint]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_singleLinkHeatBathMeasure μ_single β P i U hFm

/-- **Exact Self-Adjointness of Single-Link `heatBathOp` on `wilsonMeasure`:**
    `∫ F * (P_i G) ∂μ_W = ∫ (P_i F) * G ∂μ_W` for all bounded measurable `F, G`. -/
theorem heatBathOp_selfAdjoint (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F G : (Fin N → SU2) → ℝ} (hFb : IsBoundedMeasurable F) (hGb : IsBoundedMeasurable G) :
    ∫ U, F U * heatBathOp μ_single β P i G U
        ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) =
      ∫ U, heatBathOp μ_single β P i F U * G U
        ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
  obtain ⟨hFm, MF, hMF⟩ := hFb
  obtain ⟨hGm, MG, hMG⟩ := hGb
  have hPFm : Measurable (heatBathOp μ_single β P i F) :=
    measurable_heatBathOp μ_single β P i hFm
  have hPGm : Measurable (heatBathOp μ_single β P i G) :=
    measurable_heatBathOp μ_single β P i hGm
  have hPF_bd : ∀ U, |heatBathOp μ_single β P i F U| ≤ max MF 0 := fun U =>
    abs_heatBathOp_le μ_single β P i hFm (fun W => (hMF W).trans (le_max_left _ _)) U
  have hPG_bd : ∀ U, |heatBathOp μ_single β P i G U| ≤ max MG 0 := fun U =>
    abs_heatBathOp_le μ_single β P i hGm (fun W => (hMG W).trans (le_max_left _ _)) U
  have hlhs :
      ∫ U, F U * heatBathOp μ_single β P i G U
          ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) =
        ∫ U, heatBathOp μ_single β P i F U * heatBathOp μ_single β P i G U
          ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
    rw [← integral_wilsonMeasure_heatBathOp μ_single β P i
      (F := fun U => F U * heatBathOp μ_single β P i G U) (hFm.mul hPGm)
      (M := max MF 0 * max MG 0) (fun U => by
        rw [abs_mul]
        exact mul_le_mul ((hMF U).trans (le_max_left _ _)) (hPG_bd U)
          (abs_nonneg _) (le_max_right _ _))]
    congr 1; funext U
    exact heatBathOp_mul_of_indep μ_single β P i F (heatBathOp μ_single β P i G)
      (fun W u => heatBathOp_update_self μ_single β P i G W u) U
  have hrhs :
      ∫ U, heatBathOp μ_single β P i F U * G U
          ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) =
        ∫ U, heatBathOp μ_single β P i F U * heatBathOp μ_single β P i G U
          ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
    have hcomm : (fun U => heatBathOp μ_single β P i F U * G U) =
        fun U => G U * heatBathOp μ_single β P i F U := by funext U; ring
    rw [hcomm, ← integral_wilsonMeasure_heatBathOp μ_single β P i
      (F := fun U => G U * heatBathOp μ_single β P i F U) (hGm.mul hPFm)
      (M := max MG 0 * max MF 0) (fun U => by
        rw [abs_mul]
        exact mul_le_mul ((hMG U).trans (le_max_left _ _)) (hPF_bd U)
          (abs_nonneg _) (le_max_right _ _))]
    congr 1; funext U
    rw [heatBathOp_mul_of_indep μ_single β P i G (heatBathOp μ_single β P i F)
      (fun W u => heatBathOp_update_self μ_single β P i F W u) U]
    ring
  rw [hlhs, hrhs]

/-- **Exact `wilsonMeasure`-Reversibility of `heatBathGlauberKernel`:**
    for every `N ≠ 0`, `μ_single`, `β`, `P`, the random-scan single-link heat-bath Markov kernel
    is reversible with respect to `wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P`. -/
theorem isReversibleKernel_heatBathGlauberKernel [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    IsReversibleKernel (heatBathGlauberKernel μ_single β P)
      (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
  set μW := wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  haveI : IsProbabilityMeasure μW :=
    isProbabilityMeasure_wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  intro F G hFb hGb
  have ⟨hFm, MF, hMF⟩ := hFb
  have ⟨hGm, MG, hMG⟩ := hGb
  have h1 : (fun U => F U * kernelApply (heatBathGlauberKernel μ_single β P) G U) =
      fun U => (1 / (N : ℝ)) * ∑ i : Fin N, F U * heatBathOp μ_single β P i G U := by
    funext U
    rw [kernelApply_heatBathGlauberKernel μ_single β P hGb U, mul_left_comm, Finset.mul_sum]
  have h2 : (fun U => kernelApply (heatBathGlauberKernel μ_single β P) F U * G U) =
      fun U => (1 / (N : ℝ)) * ∑ i : Fin N, heatBathOp μ_single β P i F U * G U := by
    funext U
    rw [kernelApply_heatBathGlauberKernel μ_single β P hFb U, mul_assoc, Finset.sum_mul]
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun U => F U * heatBathOp μ_single β P i G U) μW := fun i _ => by
    have hPGm := measurable_heatBathOp μ_single β P i hGm
    refine Integrable.of_bound (hFm.mul hPGm).aestronglyMeasurable (max MF 0 * max MG 0)
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMF U).trans (le_max_left _ _))
      (abs_heatBathOp_le μ_single β P i hGm (fun W => (hMG W).trans (le_max_left _ _)) U)
      (abs_nonneg _) (le_max_right _ _)
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun U => heatBathOp μ_single β P i F U * G U) μW := fun i _ => by
    have hPFm := measurable_heatBathOp μ_single β P i hFm
    refine Integrable.of_bound (hPFm.mul hGm).aestronglyMeasurable (max MF 0 * max MG 0)
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (abs_heatBathOp_le μ_single β P i hFm (fun W => (hMF W).trans (le_max_left _ _)) U)
      ((hMG U).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  rw [h1, h2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ hint1, integral_finsetSum _ hint2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => heatBathOp_selfAdjoint μ_single β P i hFb hGb

/-- **Exact Local-Variance Identity for Single-Link `heatBathOp`:**
    `∫ F * (F - P_i F) ∂μ_W = ∫ (F - P_i F)^2 ∂μ_W` (since `P_i` is a self-adjoint projection). -/
theorem integral_mul_sub_heatBathOp_eq_sq (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} (hFb : IsBoundedMeasurable F) :
    ∫ U, F U * (F U - heatBathOp μ_single β P i F U)
        ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) =
      ∫ U, (F U - heatBathOp μ_single β P i F U) ^ 2
        ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
  set μW := wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  haveI : IsProbabilityMeasure μW :=
    isProbabilityMeasure_wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  obtain ⟨hFm, M, hM⟩ := hFb
  set M0 : ℝ := max M 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hPFm : Measurable (heatBathOp μ_single β P i F) :=
    measurable_heatBathOp μ_single β P i hFm
  have hPF_bd : ∀ U, |heatBathOp μ_single β P i F U| ≤ M0 := fun U =>
    abs_heatBathOp_le μ_single β P i hFm (fun W => (hM W).trans (le_max_left _ _)) U
  have hF_bd : ∀ U, |F U| ≤ M0 := fun U => (hM U).trans (le_max_left _ _)
  -- Orthogonality: `∫ (P_i F) * (F - P_i F) ∂μ_W = 0`.
  have horth : ∫ U, heatBathOp μ_single β P i F U * (F U - heatBathOp μ_single β P i F U) ∂μW = 0 := by
    have hmeas : Measurable (fun U =>
        heatBathOp μ_single β P i F U * (F U - heatBathOp μ_single β P i F U)) :=
      hPFm.mul (hFm.sub hPFm)
    have hbd : ∀ U, |heatBathOp μ_single β P i F U * (F U - heatBathOp μ_single β P i F U)| ≤
        M0 * (2 * M0) := fun U => by
      rw [abs_mul]
      refine mul_le_mul (hPF_bd U) ?_ (abs_nonneg _) hM0
      calc
        |F U - heatBathOp μ_single β P i F U| ≤ |F U| + |heatBathOp μ_single β P i F U| :=
          abs_sub _ _
        _ ≤ M0 + M0 := add_le_add (hF_bd U) (hPF_bd U)
        _ = 2 * M0 := by ring
    rw [← integral_wilsonMeasure_heatBathOp μ_single β P i hmeas hbd]
    have hzero : ∀ U, heatBathOp μ_single β P i
        (fun W => heatBathOp μ_single β P i F W * (F W - heatBathOp μ_single β P i F W)) U = 0 := by
      intro U
      have hcomm : (fun W => heatBathOp μ_single β P i F W * (F W - heatBathOp μ_single β P i F W)) =
          fun W => (F W - heatBathOp μ_single β P i F W) * heatBathOp μ_single β P i F W := by
        funext W; ring
      rw [hcomm, heatBathOp_mul_of_indep μ_single β P i
        (fun W => F W - heatBathOp μ_single β P i F W) (heatBathOp μ_single β P i F)
        (fun W u => heatBathOp_update_self μ_single β P i F W u) U]
      have hsub : heatBathOp μ_single β P i (fun W => F W - heatBathOp μ_single β P i F W) U = 0 := by
        have hlin := heatBathOp_linear μ_single β P i hFm hPFm hF_bd hPF_bd 1 (-1) U
        have heq_f : (fun W => F W - heatBathOp μ_single β P i F W) =
            fun W => 1 * F W + (-1) * heatBathOp μ_single β P i F W := by funext W; ring
        have hidem : heatBathOp μ_single β P i (heatBathOp μ_single β P i F) U =
            heatBathOp μ_single β P i F U := by
          have h1 := heatBathOp_mul_of_indep μ_single β P i (fun _ => (1 : ℝ))
            (heatBathOp μ_single β P i F)
            (fun W u => heatBathOp_update_self μ_single β P i F W u) U
          simp only [one_mul, heatBathOp_const] at h1
          exact h1
        rw [heq_f, hlin, hidem]; ring
      rw [hsub, zero_mul]
    simp [hzero]
  have hint1 : Integrable (fun U => F U * (F U - heatBathOp μ_single β P i F U)) μW := by
    refine Integrable.of_bound (hFm.mul (hFm.sub hPFm)).aestronglyMeasurable (M0 * (2 * M0))
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hF_bd U) ?_ (abs_nonneg _) hM0
    calc |F U - heatBathOp μ_single β P i F U| ≤ |F U| + |heatBathOp μ_single β P i F U| := abs_sub _ _
      _ ≤ M0 + M0 := add_le_add (hF_bd U) (hPF_bd U)
      _ = 2 * M0 := by ring
  have hint2 : Integrable (fun U =>
      heatBathOp μ_single β P i F U * (F U - heatBathOp μ_single β P i F U)) μW := by
    refine Integrable.of_bound (hPFm.mul (hFm.sub hPFm)).aestronglyMeasurable (M0 * (2 * M0))
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hPF_bd U) ?_ (abs_nonneg _) hM0
    calc |F U - heatBathOp μ_single β P i F U| ≤ |F U| + |heatBathOp μ_single β P i F U| := abs_sub _ _
      _ ≤ M0 + M0 := add_le_add (hF_bd U) (hPF_bd U)
      _ = 2 * M0 := by ring
  have hpt : (fun U => (F U - heatBathOp μ_single β P i F U) ^ 2) =
      fun U => F U * (F U - heatBathOp μ_single β P i F U) -
        heatBathOp μ_single β P i F U * (F U - heatBathOp μ_single β P i F U) := by
    funext U; ring
  rw [hpt, integral_sub hint1 hint2, horth, sub_zero]

/-- **Exact Dirichlet Form Identity for `heatBathGlauberKernel`:**
    `dirichletForm K_HB μ_W F = (1 / N) * ∑ i : Fin N, ∫ U, (F U - heatBathOp μ_single β P i F U)^2 ∂μ_W`. -/
theorem dirichletForm_heatBathGlauberKernel_eq [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst))
    {F : (Fin N → SU2) → ℝ} (hFb : IsBoundedMeasurable F) :
    dirichletForm (heatBathGlauberKernel μ_single β P)
      (wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) F =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ∫ U, (F U - heatBathOp μ_single β P i F U) ^ 2
          ∂(wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P) := by
  set μW := wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  haveI : IsProbabilityMeasure μW :=
    isProbabilityMeasure_wilsonMeasure (Measure.pi (fun _ : Fin N => μ_single)) β P
  have ⟨hFm, M, hM⟩ := hFb
  set M0 : ℝ := max M 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hpt : (fun U => F U * (F U - kernelApply (heatBathGlauberKernel μ_single β P) F U)) =
      fun U => (1 / (N : ℝ)) * ∑ i : Fin N, F U * (F U - heatBathOp μ_single β P i F U) := by
    funext U
    rw [kernelApply_heatBathGlauberKernel μ_single β P hFb U]
    have hsum : ∑ i : Fin N, F U * (F U - heatBathOp μ_single β P i F U) =
        (N : ℝ) * (F U * F U) - F U * ∑ i : Fin N, heatBathOp μ_single β P i F U := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
    rw [hsum]
    field_simp [hNpos.ne']
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun U => F U * (F U - heatBathOp μ_single β P i F U)) μW := fun i _ => by
    have hPFm := measurable_heatBathOp μ_single β P i hFm
    refine Integrable.of_bound (hFm.mul (hFm.sub hPFm)).aestronglyMeasurable (M0 * (2 * M0))
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ((hM U).trans (le_max_left _ _)) ?_ (abs_nonneg _) hM0
    calc |F U - heatBathOp μ_single β P i F U| ≤ |F U| + |heatBathOp μ_single β P i F U| := abs_sub _ _
      _ ≤ M0 + M0 := add_le_add ((hM U).trans (le_max_left _ _))
          (abs_heatBathOp_le μ_single β P i hFm (fun W => (hM W).trans (le_max_left _ _)) U)
      _ = 2 * M0 := by ring
  unfold dirichletForm
  rw [hpt, integral_const_mul, integral_finsetSum _ hint]
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_mul_sub_heatBathOp_eq_sq μ_single β P i hFb

end HeatBathKernel

-- ============================================================================
-- Section 2: Unconditional Bubley–Dyer 1-Link Hamming Contraction
-- ============================================================================

section BubleyDyerHamming

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Discrete Hamming metric on `Fin N → SU2`: number of links where `U` and `V` differ. -/
noncomputable def hammingDist (U V : Fin N → SU2) : ℝ :=
  ∑ i : Fin N, by classical exact if U i = V i then (0 : ℝ) else 1

lemma hammingDist_nonneg (U V : Fin N → SU2) : 0 ≤ hammingDist U V := by
  unfold hammingDist
  refine Finset.sum_nonneg fun i _ => ?_
  classical split_ifs <;> norm_num

lemma hammingDist_le_card (U V : Fin N → SU2) : hammingDist U V ≤ (N : ℝ) := by
  unfold hammingDist
  calc
    (∑ i : Fin N, by classical exact if U i = V i then (0 : ℝ) else 1)
        ≤ ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          classical split_ifs <;> norm_num
    _ = (N : ℝ) := by simp

lemma hammingDist_update (U : Fin N → SU2) (j : Fin N) (v : SU2) :
    hammingDist U (Function.update U j v) = by classical exact if U j = v then (0 : ℝ) else 1 := by
  unfold hammingDist
  rw [Finset.sum_eq_single j]
  · by_cases h : U j = v <;> simp [Function.update_self, h]
  · intro i _ hij
    simp [Function.update_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Exact Single-Link `heatBathOp` Lipschitz Response under a 1-Link Change at `j ≠ i`:**
    if `U` and `U'` agree on all links except `j` (`∀ k ≠ j, U' k = U k`), and `F` is bounded
    measurable and `L`-Lipschitz (`0 ≤ L`) with respect to `hammingDist`, then
      `|heatBathOp μ_single β P i F U' - heatBathOp μ_single β P i F U| ≤ (1 + sharpDobrushin β P i j) * L`. -/
theorem abs_heatBathOp_sub_le_one_add_sharpDobrushin
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (i j : Fin N) (hij : i ≠ j)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k)
    {L : ℝ} (hL : 0 ≤ L) {F : (Fin N → SU2) → ℝ}
    (hFb : IsBoundedMeasurable F) (hF_lip : IsLip hammingDist L F) :
    |heatBathOp μ_single β P i F U' - heatBathOp μ_single β P i F U| ≤
      (1 + sharpDobrushin β P i j) * L := by
  obtain ⟨hFm, _M, _hM⟩ := hFb
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U) :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U
  haveI : IsProbabilityMeasure (condWilsonMeasure μ_single β P i U') :=
    isProbabilityMeasure_condWilsonMeasure μ_single β P i U'
  set gU : SU2 → ℝ := fun u => F (Function.update U i u)
  set gV : SU2 → ℝ := fun u => F (Function.update U' i u)
  have hgU_m : Measurable gU := hFm.comp (measurable_update_link i U)
  have hgV_m : Measurable gV := hFm.comp (measurable_update_link i U')
  have hdiff_pt : ∀ u : SU2, |gV u - gU u| ≤ L := fun u => by
    have hupd_eq : Function.update U' i u = Function.update (Function.update U i u) j (U' j) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [Function.update_of_ne hij.symm, Function.update_self]
      · by_cases hki : k = i
        · subst hki; simp [Function.update_self, Function.update_of_ne hkj]
        · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hagree k hkj]
    have hhd : hammingDist (Function.update U i u) (Function.update U' i u) ≤ 1 := by
      rw [hupd_eq, hammingDist_update]
      classical split_ifs <;> norm_num
    have hl := hF_lip (Function.update U' i u) (Function.update U i u)
    have hsym : hammingDist (Function.update U' i u) (Function.update U i u) =
        hammingDist (Function.update U i u) (Function.update U' i u) := by
      unfold hammingDist
      refine Finset.sum_congr rfl fun k _ => ?_
      classical
      by_cases h : Function.update U' i u k = Function.update U i u k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hsym] at hl
    exact hl.trans (by nlinarith)
  have hosc_V : ∀ u v : SU2, |gV u - gV v| ≤ L := fun u v => by
    have hupd : Function.update U' i v = Function.update (Function.update U' i u) i v := by
      funext k; by_cases hk : k = i <;> simp [hk]
    have hhd : hammingDist (Function.update U' i u) (Function.update U' i v) ≤ 1 := by
      rw [hupd, hammingDist_update]
      classical split_ifs <;> norm_num
    exact (hF_lip _ _).trans (by nlinarith)
  -- Step 1: `|E_{i, U}[gV] - E_{i, U}[gU]| ≤ L`.
  have hstep1 : |condWilsonExpect μ_single β P i U gV - condWilsonExpect μ_single β P i U gU| ≤ L := by
    rw [← integral_condWilsonMeasure_eq μ_single β P i U gV,
        ← integral_condWilsonMeasure_eq μ_single β P i U gU]
    have hgV_int : Integrable gV (condWilsonMeasure μ_single β P i U) :=
      Integrable.of_bound hgV_m.aestronglyMeasurable (max _M 0)
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (_hM _).trans (le_max_left _ _))
    have hgU_int : Integrable gU (condWilsonMeasure μ_single β P i U) :=
      Integrable.of_bound hgU_m.aestronglyMeasurable (max _M 0)
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (_hM _).trans (le_max_left _ _))
    rw [← integral_sub hgV_int hgU_int]
    calc
      |∫ u, (gV u - gU u) ∂(condWilsonMeasure μ_single β P i U)|
          = ‖∫ u, (gV u - gU u) ∂(condWilsonMeasure μ_single β P i U)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖gV u - gU u‖ ∂(condWilsonMeasure μ_single β P i U) := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, L ∂(condWilsonMeasure μ_single β P i U) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const L)
            (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hdiff_pt u)
      _ = L := by simp [integral_const, probReal_univ]
  -- Step 2: `|E_{i, U'}[gV] - E_{i, U}[gV]| ≤ sharpDobrushin β P i j * L`.
  have hstep2 : |condWilsonExpect μ_single β P i U' gV - condWilsonExpect μ_single β P i U gV| ≤
      sharpDobrushin β P i j * L := by
    rcases eq_or_lt_of_le hL with rfl | hLpos
    · have hconst : ∀ u : SU2, gV u = gV 1 := fun u => by
        have h0 := hosc_V u 1
        linarith [abs_nonneg (gV u - gV 1), abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))]
      have heq : gV = fun _ => gV 1 := funext hconst
      rw [heq, ← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
      simp [integral_const, probReal_univ]
    · set m : ℝ := sInf (Set.range gV)
      have hbdd : BddBelow (Set.range gV) := ⟨gV 1 - L, by
        rintro _ ⟨u, rfl⟩
        linarith [(abs_le.mp (hosc_V u 1)).1]⟩
      have hlo : ∀ u : SU2, m ≤ gV u := fun u => csInf_le hbdd ⟨u, rfl⟩
      have hhi : ∀ u : SU2, gV u ≤ m + L := fun u => by
        have hle : gV u - L ≤ m := le_csInf ⟨gV 1, ⟨1, rfl⟩⟩ (by
          rintro _ ⟨v, rfl⟩
          linarith [(abs_le.mp (hosc_V u v)).2])
        linarith
      set h : SU2 → ℝ := fun u => (gV u - m) / L
      have hh_m : Measurable h := (hgV_m.sub measurable_const).div_const L
      have hh_lo : ∀ u, 0 ≤ h u := fun u => div_nonneg (sub_nonneg.mpr (hlo u)) hLpos.le
      have hh_hi : ∀ u, h u ≤ 1 := fun u => (div_le_one hLpos).mpr (by linarith [hhi u])
      have htv := condWilsonExpect_single_neighbor_tanh_abs_bound μ_single β P i j hagree
        hh_m hh_lo hh_hi
      have hscale : condWilsonExpect μ_single β P i U' gV - condWilsonExpect μ_single β P i U gV =
          L * (condWilsonExpect μ_single β P i U' h - condWilsonExpect μ_single β P i U h) := by
        rw [← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq,
            ← integral_condWilsonMeasure_eq, ← integral_condWilsonMeasure_eq]
        have hgV_int' : Integrable gV (condWilsonMeasure μ_single β P i U') :=
          Integrable.of_bound hgV_m.aestronglyMeasurable (max _M 0)
            (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (_hM _).trans (le_max_left _ _))
        have hgV_int : Integrable gV (condWilsonMeasure μ_single β P i U) :=
          Integrable.of_bound hgV_m.aestronglyMeasurable (max _M 0)
            (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact (_hM _).trans (le_max_left _ _))
        have h1 : ∫ u, h u ∂(condWilsonMeasure μ_single β P i U') =
            ((∫ u, gV u ∂(condWilsonMeasure μ_single β P i U')) - m) / L := by
          dsimp only [h]
          rw [integral_div, integral_sub hgV_int' (integrable_const m), integral_const,
            probReal_univ, one_smul]
        have h2 : ∫ u, h u ∂(condWilsonMeasure μ_single β P i U) =
            ((∫ u, gV u ∂(condWilsonMeasure μ_single β P i U)) - m) / L := by
          dsimp only [h]
          rw [integral_div, integral_sub hgV_int (integrable_const m), integral_const,
            probReal_univ, one_smul]
        rw [h1, h2]
        field_simp [hLpos.ne']
        ring
      rw [hscale, abs_mul, abs_of_pos hLpos]
      have hsd : sharpDobrushin β P i j = Real.tanh (|β| * ((sharedPlaqs P i j).card : ℝ)) := by
        simp [sharpDobrushin, hij]
      rw [hsd]
      nlinarith
  unfold heatBathOp
  calc
    |condWilsonExpect μ_single β P i U' gV - condWilsonExpect μ_single β P i U gU|
        = |(condWilsonExpect μ_single β P i U' gV - condWilsonExpect μ_single β P i U gV) +
            (condWilsonExpect μ_single β P i U gV - condWilsonExpect μ_single β P i U gU)| := by
          ring_nf
    _ ≤ |condWilsonExpect μ_single β P i U' gV - condWilsonExpect μ_single β P i U gV| +
          |condWilsonExpect μ_single β P i U gV - condWilsonExpect μ_single β P i U gU| :=
          abs_add_le _ _
    _ ≤ sharpDobrushin β P i j * L + L := add_le_add hstep2 hstep1
    _ = (1 + sharpDobrushin β P i j) * L := by ring

/-- **1-Link Contraction for `heatBathGlauberKernel` on Degree-`d_plaq` Lattices:**
    for `V = Function.update U j v`,
      `|K_HB F V - K_HB F U| ≤ (1 - (1 - (3 * d_plaq) * Real.tanh |β|) / N) * L * hammingDist V U`. -/
theorem heatBathGlauber_oneLink_lip_contraction [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (d_plaq : ℕ)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ d_plaq)
    (U : Fin N → SU2) (j : Fin N) (v : SU2)
    {L : ℝ} (hL : 0 ≤ L) {F : (Fin N → SU2) → ℝ}
    (hFb : IsBoundedMeasurable F) (hF_lip : IsLip hammingDist L F) :
    |kernelApply (heatBathGlauberKernel μ_single β P) F (Function.update U j v) -
        kernelApply (heatBathGlauberKernel μ_single β P) F U| ≤
      (1 - (1 - (3 * d_plaq : ℝ) * Real.tanh |β|) / (N : ℝ)) * L *
        hammingDist (Function.update U j v) U := by
  by_cases huv : U j = v
  · have heq : Function.update U j v = U := by
      funext k; by_cases hk : k = j <;> simp [hk, huv]
    rw [heq, sub_self, abs_zero]
    have hhd : hammingDist U U = 0 := by unfold hammingDist; simp
    rw [hhd, mul_zero]
  · have hhd : hammingDist (Function.update U j v) U = 1 := by
      have hsym : hammingDist (Function.update U j v) U = hammingDist U (Function.update U j v) := by
        unfold hammingDist
        refine Finset.sum_congr rfl fun k _ => ?_
        classical
        by_cases h : Function.update U j v k = U k
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hsym, hammingDist_update]
      simp [huv]
    rw [hhd, mul_one]
    rw [kernelApply_heatBathGlauberKernel μ_single β P hFb (Function.update U j v),
        kernelApply_heatBathGlauberKernel μ_single β P hFb U,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    rw [abs_of_pos (one_div_pos.mpr hNpos)]
    have hagree : ∀ k, k ≠ j → Function.update U j v k = U k := fun k hk => Function.update_of_ne hk v U
    have hterm : ∀ i : Fin N,
        |heatBathOp μ_single β P i F (Function.update U j v) - heatBathOp μ_single β P i F U| ≤
          (if i = j then 0 else (1 + sharpDobrushin β P i j) * L) := fun i => by
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, heatBathOp_update_self, sub_self, abs_zero]
      · rw [if_neg hij]
        exact abs_heatBathOp_sub_le_one_add_sharpDobrushin μ_single β P i j hij hagree hL hFb hF_lip
    have hsum_le :
        |∑ i : Fin N, (heatBathOp μ_single β P i F (Function.update U j v) -
            heatBathOp μ_single β P i F U)| ≤
          (((N : ℝ) - 1) + (3 * d_plaq : ℝ) * Real.tanh |β|) * L := by
      calc
        |∑ i : Fin N, (heatBathOp μ_single β P i F (Function.update U j v) -
            heatBathOp μ_single β P i F U)|
            ≤ ∑ i : Fin N, |heatBathOp μ_single β P i F (Function.update U j v) -
                heatBathOp μ_single β P i F U| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, (if i = j then (0 : ℝ) else (1 + sharpDobrushin β P i j) * L) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin N, (if i = j then (0 : ℝ) else 1)) * L +
            (∑ i : Fin N, sharpDobrushin β P i j) * L := by
            have h1 : ∀ i : Fin N,
                (if i = j then (0 : ℝ) else (1 + sharpDobrushin β P i j) * L) =
                  (if i = j then (0 : ℝ) else 1) * L + sharpDobrushin β P i j * L := fun i => by
              by_cases hij : i = j
              · subst hij; simp [sharpDobrushin_diag]
              · simp [hij]; ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = ((N : ℝ) - 1) * L + (∑ i : Fin N, sharpDobrushin β P j i) * L := by
            have hcnt : (∑ i : Fin N, (if i = j then (0 : ℝ) else 1)) = (N : ℝ) - 1 := by
              have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N))
                (fun i => if i = j then (0 : ℝ) else 1) (Finset.mem_univ j)
              have herase : ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else 1) =
                  ((Finset.univ.erase j).card : ℝ) := by
                rw [Finset.sum_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)]
                simp
              rw [if_pos rfl, zero_add, herase, Finset.card_erase_of_mem (Finset.mem_univ j),
                Finset.card_univ, Fintype.card_fin] at hsplit
              have hN1 : 1 ≤ N := NeZero.one_le
              rw [← hsplit, Nat.cast_sub hN1, Nat.cast_one]
            rw [hcnt]
            congr 2
            exact Finset.sum_congr rfl fun i _ => sharpDobrushin_symm β P i j
        _ ≤ ((N : ℝ) - 1) * L + ((3 * d_plaq : ℝ) * Real.tanh |β|) * L := by
            gcongr
            exact sharpDobrushin_row_sum_le β P d_plaq hdeg j
        _ = (((N : ℝ) - 1) + (3 * d_plaq : ℝ) * Real.tanh |β|) * L := by ring
    calc
      1 / (N : ℝ) * |∑ i : Fin N, (heatBathOp μ_single β P i F (Function.update U j v) -
          heatBathOp μ_single β P i F U)|
          ≤ 1 / (N : ℝ) * ((((N : ℝ) - 1) + (3 * d_plaq : ℝ) * Real.tanh |β|) * L) :=
            mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hNpos.le)
      _ = (1 - (1 - (3 * d_plaq : ℝ) * Real.tanh |β|) / (N : ℝ)) * L := by
            field_simp [hNpos.ne']
            ring

/-- **Unconditional Bubley–Dyer Global Lipschitz Contraction for `heatBathGlauberKernel`:**
    by finite hybrid-path induction over `Fin N`, lifts 1-link contraction to EVERY pair `(U, V)`
    on the continuous configuration space `Fin N → SU2`:
      `MeasurableLipContraction K_HB hammingDist (1 - (1 - (3 * d_plaq) * Real.tanh |β|) / N)`. -/
theorem heatBathGlauber_bubley_dyer_global_lipContraction [NeZero N]
    (μ_single : Measure SU2) [IsProbabilityMeasure μ_single]
    (β : ℝ) (P : Finset (Plaq src dst)) (d_plaq : ℕ)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ d_plaq) :
    MeasurableLipContraction (heatBathGlauberKernel μ_single β P) hammingDist
      (1 - (1 - (3 * d_plaq : ℝ) * Real.tanh |β|) / (N : ℝ)) := by
  set r : ℝ := 1 - (1 - (3 * d_plaq : ℝ) * Real.tanh |β|) / (N : ℝ)
  intro L F hL hFb hF_lip U V
  let hybrid : Finset (Fin N) → (Fin N → SU2) := fun S i => if i ∈ S then V i else U i
  have hind : ∀ S : Finset (Fin N),
      |kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid S) -
          kernelApply (heatBathGlauberKernel μ_single β P) F U| ≤
        r * L * ∑ i ∈ S, (by classical exact if U i = V i then (0 : ℝ) else 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : hybrid ∅ = U := by funext i; simp [hybrid]
      rw [h0, sub_self, abs_zero, Finset.sum_empty, mul_zero]
    | @insert j S' hj ih =>
      have hupd : hybrid (insert j S') = Function.update (hybrid S') j (V j) := by
        funext i
        by_cases hi : i = j
        · subst hi; simp [hybrid, Function.update_self]
        · simp [hybrid, hi]
      have hone := heatBathGlauber_oneLink_lip_contraction μ_single β P d_plaq hdeg
        (hybrid S') j (V j) hL hFb hF_lip
      rw [← hupd] at hone
      have hdist_step : hammingDist (hybrid (insert j S')) (hybrid S') =
          (by classical exact if U j = V j then (0 : ℝ) else 1) := by
        have hsym : hammingDist (hybrid (insert j S')) (hybrid S') =
            hammingDist (hybrid S') (hybrid (insert j S')) := by
          unfold hammingDist
          refine Finset.sum_congr rfl fun k _ => ?_
          classical
          by_cases h : hybrid (insert j S') k = hybrid S' k
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hsym, hupd, hammingDist_update]
        by_cases h : U j = V j <;> simp [hybrid, hj, h]
      rw [hdist_step] at hone
      have htri : |kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid (insert j S')) -
          kernelApply (heatBathGlauberKernel μ_single β P) F U| ≤
          |kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid (insert j S')) -
            kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid S')| +
          |kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid S') -
            kernelApply (heatBathGlauberKernel μ_single β P) F U| := by
        have := abs_add_le
          (kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid (insert j S')) -
            kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid S'))
          (kernelApply (heatBathGlauberKernel μ_single β P) F (hybrid S') -
            kernelApply (heatBathGlauberKernel μ_single β P) F U)
        simpa [sub_add_sub_cancel] using this
      rw [Finset.sum_insert hj, mul_add]
      linarith
  have hfull : hybrid Finset.univ = V := by funext i; simp [hybrid]
  have hres := hind Finset.univ
  rw [hfull, abs_sub_comm] at hres
  simpa [hammingDist] using hres

end BubleyDyerHamming

-- ============================================================================
-- Section 3: Unconditional 4D SU(2) Heat-Bath L² Spectral Gap & Volume-Uniform
-- Local Poincaré Inequality (Wiring Wave 7 + SU2UnconditionalW1DobrushinDischarge)
-- ============================================================================

section Unconditional4DHeatBathGap

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **General-Degree Unconditional `SU(2)` Single-Link Heat-Bath Bubley–Dyer `L²` Spectral Gap:**
    for ANY lattice with plaquette degree `≤ d_plaq`, ANY `β : ℝ` with
    `(3 * d_plaq : ℝ) * Real.tanh |β| < 1`, and ANY `N ≠ 0`, on the actual product-Haar Wilson
    measure `μ_W = wilsonMeasure (prodHaar (Fin N)) β P`:
    1. Strict spectral gap `κ_N = (1 - (3 * d_plaq) * Real.tanh |β|) / N > 0`,
    2. Global `L²` Dirichlet spectral gap `κ_N * variance F μ_W ≤ dirichletForm K_HB μ_W F`,
    3. **Volume-uniform local heat-bath Poincaré inequality** (independent of `N`!):
       `(1 - (3 * d_plaq) * Real.tanh |β|) * variance F μ_W ≤ ∑ i, ∫ (F - P_i F)^2 ∂μ_W`,
    4. Exponential `L²` variance contraction under iterated heat-bath sweeps. -/
theorem unconditional_su2_heatBath_bubley_dyer_spectral_gap [NeZero N]
    (β : ℝ) (P : Finset (Plaq src dst)) (d_plaq : ℕ)
    (hdeg : ∀ i : Fin N, (incidentPlaqs P i).card ≤ d_plaq)
    (hβ : (3 * d_plaq : ℝ) * Real.tanh |β| < 1) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - (3 * d_plaq : ℝ) * Real.tanh |β|
    0 < γ / (N : ℝ) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      (γ / (N : ℝ)) * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (n : ℕ) {L : ℝ} {g : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable g →
      IsLip hammingDist L g → (∫ U, g U ∂μW = 0) →
      ∫ U, (kernelIter K n g U) ^ 2 ∂μW ≤
        ((1 - γ / (N : ℝ)) ^ 2) ^ n * ∫ U, (g U) ^ 2 ∂μW) := by
  intro K μW γ
  have hprod : prodHaar (Fin N) = Measure.pi (fun _ : Fin N => su2Haar) := rfl
  haveI : IsProbabilityMeasure μW := by
    rw [show μW = wilsonMeasure (Measure.pi (fun _ : Fin N => su2Haar)) β P from by simp [μW, hprod]]
    exact isProbabilityMeasure_wilsonMeasure (Measure.pi (fun _ : Fin N => su2Haar)) β P
  have hrev : IsReversibleKernel K μW := by
    simpa [K, μW, hprod] using isReversibleKernel_heatBathGlauberKernel su2Haar β P
  have hlip : MeasurableLipContraction K hammingDist (1 - γ / (N : ℝ)) := by
    simpa [K, γ] using heatBathGlauber_bubley_dyer_global_lipContraction su2Haar β P d_plaq hdeg
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (NeZero.one_le (n := N))
  have hγ_pos : 0 < γ := sub_pos.mpr hβ
  have hγ_le1 : γ ≤ 1 := by
    have hnn : 0 ≤ (3 * d_plaq : ℝ) * Real.tanh |β| :=
      mul_nonneg (by positivity) (tanh_nonneg (abs_nonneg β))
    linarith
  have hr_nn : 0 ≤ 1 - γ / (N : ℝ) := by
    have : γ / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (hγ_le1.trans hN1)
    linarith
  have hpoinc : ∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F →
      IsLip hammingDist L F → (γ / (N : ℝ)) * variance F μW ≤ dirichletForm K μW F := by
    intro L F hL hFb hF_lip
    have h := measurable_poincare_of_lipContraction K hrev (Nat.cast_nonneg N)
      hammingDist_le_card hr_nn hlip hL hFb hF_lip
    simpa [sub_sub_cancel] using h
  refine ⟨div_pos hγ_pos hNpos, hpoinc, ?_, ?_⟩
  · intro L F hL hFb hF_lip
    have hp := hpoinc hL hFb hF_lip
    have hdir : dirichletForm K μW F =
        (1 / (N : ℝ)) * ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW := by
      simpa [K, μW, hprod] using dirichletForm_heatBathGlauberKernel_eq su2Haar β P hFb
    rw [hdir] at hp
    have hmul := mul_le_mul_of_nonneg_left hp hNpos.le
    have hl : (N : ℝ) * (γ / (N : ℝ) * variance F μW) = γ * variance F μW := by
      field_simp [hNpos.ne']
    have hr : (N : ℝ) * (1 / (N : ℝ) * ∑ i : Fin N,
        ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) =
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW := by
      field_simp [hNpos.ne']
    linarith
  · intro n L g hL hgb hg_lip hg0
    induction n with
    | zero => simp [kernelIter]
    | succ n ih =>
      have hgb_n : IsBoundedMeasurable (kernelIter K n g) := isBoundedMeasurable_kernelIter K n hgb
      have hg_lip_n : IsLip hammingDist ((1 - γ / (N : ℝ)) ^ n * L) (kernelIter K n g) :=
        measurable_lip_iter_of_lipContraction K hr_nn hlip n hL hgb hg_lip
      have hg0_n : ∫ U, kernelIter K n g U ∂μW = 0 := by
        rw [integral_kernelIter_eq_of_reversible K hrev n hgb, hg0]
      have hstep := measurable_l2_contraction_of_lipContraction K hrev (Nat.cast_nonneg N)
        hammingDist_le_card hr_nn hlip (mul_nonneg (pow_nonneg hr_nn n) hL) hgb_n hg_lip_n hg0_n
      have hiter : kernelIter K (n + 1) g = kernelApply K (kernelIter K n g) := rfl
      rw [hiter, pow_succ']
      calc
        ∫ U, kernelApply K (kernelIter K n g) U ^ 2 ∂μW
            ≤ (1 - γ / (N : ℝ)) ^ 2 * ∫ U, kernelIter K n g U ^ 2 ∂μW := hstep
        _ ≤ (1 - γ / (N : ℝ)) ^ 2 * (((1 - γ / (N : ℝ)) ^ 2) ^ n * ∫ U, g U ^ 2 ∂μW) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = (1 - γ / (N : ℝ)) ^ 2 * ((1 - γ / (N : ℝ)) ^ 2) ^ n * ∫ U, g U ^ 2 ∂μW := by ring

/-- **HEADLINE THEOREM 1 — Unconditional 4D `SU(2)` Single-Link Heat-Bath Bubley–Dyer `L²` Spectral Gap
    (`18 * Real.tanh |β| < 1`):**
    directly on the actual 4D `SU(2)` product-Haar Wilson measure `wilsonMeasure (prodHaar (Fin N)) β P`
    (`∀ i, (incidentPlaqs P i).card ≤ 6`), with ZERO abstract `κ` hypothesis! -/
theorem unconditional_4d_su2_heatBath_bubley_dyer_spectral_gap [NeZero N]
    (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hβ : 18 * Real.tanh |β| < 1) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - 18 * Real.tanh |β|
    0 < γ / (N : ℝ) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      (γ / (N : ℝ)) * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (n : ℕ) {L : ℝ} {g : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable g →
      IsLip hammingDist L g → (∫ U, g U ∂μW = 0) →
      ∫ U, (kernelIter K n g U) ^ 2 ∂μW ≤
        ((1 - γ / (N : ℝ)) ^ 2) ^ n * ∫ U, (g U) ^ 2 ∂μW) := by
  have hβ' : (3 * (6 : ℕ) : ℝ) * Real.tanh |β| < 1 := by norm_num; exact hβ
  have h := unconditional_su2_heatBath_bubley_dyer_spectral_gap β P 6 h4d hβ'
  have h18 : (3 * (6 : ℕ) : ℝ) = 18 := by norm_num
  rwa [h18] at h

/-- Elementary sharp window discharge: `|β| ≤ 1 / 18` implies `18 * Real.tanh |β| < 1`
    (using `Real.tanh x < x` for `x > 0` and `Real.tanh 0 = 0`). -/
theorem eighteen_mul_tanh_lt_one_of_abs_le {β : ℝ} (hβ : |β| ≤ 1 / 18) :
    18 * Real.tanh |β| < 1 := by
  rcases eq_or_lt_of_le (abs_nonneg β) with h0 | hpos
  · rw [← h0, Real.tanh_zero]; norm_num
  · have hlt := tanh_lt_self hpos
    linarith

/-- Elementary sharp degree-4 window discharge (`d_plaq = 4`, `12` neighbors):
    `|β| ≤ 1 / 12` implies `12 * Real.tanh |β| < 1`. -/
theorem twelve_mul_tanh_lt_one_of_abs_le {β : ℝ} (hβ : |β| ≤ 1 / 12) :
    12 * Real.tanh |β| < 1 := by
  rcases eq_or_lt_of_le (abs_nonneg β) with h0 | hpos
  · rw [← h0, Real.tanh_zero]; norm_num
  · have hlt := tanh_lt_self hpos
    linarith

/-- **HEADLINE THEOREM 2 — Explicit Concrete `|β| ≤ 1 / 18` 4D `SU(2)` Heat-Bath `L²` Spectral Gap:**
    every `|β| ≤ 1 / 18` unconditionally satisfies `18 * Real.tanh |β| < 1`, yielding a strictly
    positive global `L²` Dirichlet spectral gap AND volume-uniform local heat-bath Poincaré
    inequality on `wilsonMeasure (prodHaar (Fin N)) β P`! -/
theorem unconditional_4d_su2_heatBath_gap_for_abs_beta_le_one_div_18 [NeZero N]
    (β : ℝ) (P : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hβ : |β| ≤ 1 / 18) :
    let K := heatBathGlauberKernel su2Haar β P
    let μW := wilsonMeasure (prodHaar (Fin N)) β P
    let γ : ℝ := 1 - 18 * Real.tanh |β|
    0 < γ / (N : ℝ) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      (γ / (N : ℝ)) * variance F μW ≤ dirichletForm K μW F) ∧
    (∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
      γ * variance F μW ≤
        ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2 ∂μW) ∧
    (∀ (n : ℕ) {L : ℝ} {g : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable g →
      IsLip hammingDist L g → (∫ U, g U ∂μW = 0) →
      ∫ U, (kernelIter K n g U) ^ 2 ∂μW ≤
        ((1 - γ / (N : ℝ)) ^ 2) ^ n * ∫ U, (g U) ^ 2 ∂μW) :=
  unconditional_4d_su2_heatBath_bubley_dyer_spectral_gap β P h4d
    (eighteen_mul_tanh_lt_one_of_abs_le hβ)

/-- **HEADLINE THEOREM 3 — Unified 4D `SU(2)` Heat-Bath `L²` Spectral Gap + Zero-Hypothesis
    `su2Haar` Single-Link `W₁` Chordal Contraction Windows (`1/18`, `1/12`, `1/9`, `1/7`):**
    simultaneously packages:
    1. Unconditional 4D `SU(2)` random-scan heat-bath Bubley–Dyer `L²` spectral gap & volume-uniform
       local Poincaré inequality for ALL `|β| ≤ 1 / 18` (`18 * Real.tanh |β| < 1`),
    2. Unconditional degree-4 (`12`-neighbor) `SU(2)` heat-bath `L²` spectral gap for ALL
       `|β_deg4| ≤ 1 / 12` (`12 * Real.tanh |β_deg4| < 1`),
    3. Zero-hypothesis single-link `su2Haar` `W₁` chordal response
       `|E_{β_w1, H + ΔS}[f] - E_{β_w1, H}[f]| ≤ (β_w1 / 2) * L * ΔS.norm`
       (`SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal`), and
    4. Exact 4D all-links (`0 ≤ β_9 < 1 / 9 ⇒ 18 * (β_9 / 2) < 1`) and 4D axial-gauge
       (`0 < β_7 < 1 / 7 ⇒ 14 * (β_7 / 2) < 1`, via `wilson_4d_unconditional_zero_hyp_axial_window`)
       `W₁` chordal contraction windows. -/
theorem unconditional_4d_su2_heatBath_gap_and_w1_chordal_windows [NeZero N]
    (β β_deg4 : ℝ) (P P_deg4 : Finset (Plaq src dst))
    (h4d : ∀ i : Fin N, (incidentPlaqs P i).card ≤ 6)
    (hdeg4 : ∀ i : Fin N, (incidentPlaqs P_deg4 i).card ≤ 4)
    (hβ : |β| ≤ 1 / 18) (hβ4 : |β_deg4| ≤ 1 / 12)
    (H ΔS : MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.HQuat)
    (f : MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SU2 → ℝ) {β_w1 L_w1 B_w1 : ℝ}
    (hβ_w1 : 0 ≤ β_w1) (hL_w1 : 0 ≤ L_w1)
    (hf_meas : AEStronglyMeasurable f MathIR.YM.SU2HaarSemicirclePushforward.su2Haar)
    (hf_bd : ∀ u, |f u| ≤ B_w1)
    (hf_lip : MathIR.YM.SU2UnconditionalW1DobrushinDischarge.IsSU2HChordalLipschitz L_w1 f)
    {β_9 β_7 : ℝ} (hβ9 : β_9 < 1 / 9) (hβ7_pos : 0 < β_7) (hβ7_lt : β_7 < 1 / 7) :
    ((∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
        (1 - 18 * Real.tanh |β|) * variance F (wilsonMeasure (prodHaar (Fin N)) β P) ≤
          ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β P i F U) ^ 2
            ∂(wilsonMeasure (prodHaar (Fin N)) β P)) ∧
      (0 < (1 - 18 * Real.tanh |β|) / (N : ℝ))) ∧
    ((∀ {L : ℝ} {F : (Fin N → SU2) → ℝ}, 0 ≤ L → IsBoundedMeasurable F → IsLip hammingDist L F →
        (1 - 12 * Real.tanh |β_deg4|) *
            variance F (wilsonMeasure (prodHaar (Fin N)) β_deg4 P_deg4) ≤
          ∑ i : Fin N, ∫ U, (F U - heatBathOp su2Haar β_deg4 P_deg4 i F U) ^ 2
            ∂(wilsonMeasure (prodHaar (Fin N)) β_deg4 P_deg4)) ∧
      (0 < (1 - 12 * Real.tanh |β_deg4|) / (N : ℝ))) ∧
    (|MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect β_w1 (H + ΔS) f -
        MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2TiltedExpect β_w1 H f| ≤
      (β_w1 / 2) * L_w1 * ΔS.norm) ∧
    (18 * (β_9 / 2) < 1 ∧ 14 * (β_7 / 2) < 1) := by
  have h1 := unconditional_4d_su2_heatBath_gap_for_abs_beta_le_one_div_18 β P h4d hβ
  have h2 := unconditional_su2_heatBath_bubley_dyer_spectral_gap β_deg4 P_deg4 4 hdeg4
    (by norm_num; exact twelve_mul_tanh_lt_one_of_abs_le hβ4)
  have h2' : (3 * (4 : ℕ) : ℝ) = 12 := by norm_num
  rw [h2'] at h2
  have h3 := MathIR.YM.SU2UnconditionalW1DobrushinDischarge.su2_w1_single_link_dobrushin_zero_hyp_chordal
    H ΔS f hβ_w1 hL_w1 hf_meas hf_bd hf_lip
  have h4 := MathIR.YM.SU2UnconditionalW1DobrushinDischarge.wilson_4d_unconditional_zero_hyp_axial_window
    hβ7_pos hβ7_lt
  exact ⟨⟨h1.2.2.1, h1.1⟩, ⟨h2.2.2.1, h2.1⟩, h3, ⟨by linarith, h4.2.2⟩⟩

end Unconditional4DHeatBathGap

#print axioms singleLinkHeatBathMeasure
#print axioms isProbabilityMeasure_singleLinkHeatBathMeasure
#print axioms integral_singleLinkHeatBathMeasure
#print axioms isMarkovKernel_heatBathGlauberKernel
#print axioms kernelApply_heatBathGlauberKernel
#print axioms isReversibleKernel_heatBathGlauberKernel
#print axioms dirichletForm_heatBathGlauberKernel_eq
#print axioms abs_heatBathOp_sub_le_one_add_sharpDobrushin
#print axioms heatBathGlauber_bubley_dyer_global_lipContraction
#print axioms unconditional_su2_heatBath_bubley_dyer_spectral_gap
#print axioms unconditional_4d_su2_heatBath_bubley_dyer_spectral_gap
#print axioms unconditional_4d_su2_heatBath_gap_for_abs_beta_le_one_div_18
#print axioms unconditional_4d_su2_heatBath_gap_and_w1_chordal_windows

end MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
