/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import MathIR.YM.BalabanStage15Extension
import MathIR.YM.BalabanStage15RealDLR
import MathIR.YM.BalabanStage16SmallField
import MathIR.YM.BalabanStage17BackgroundField
import MathIR.YM.BalabanMultiScaleIRMatchingBridge
import MathIR.YM.WilsonContinuumLimitOSReconstruction

/-!
# Stage 15–17 Regional DLR & Arbitrary-Background Tail → Continuum OS Bridge (Wall 1, Round 5)

This module snaps together our Round 1–4 Wall 1 bridges with the Stage 15–17 exact `SU(2)`
regional DLR, derivative-free symmetrization, and background-field regularity machinery, and hands
off the strictly positive IR-matched mass gap directly into the continuum Osterwalder–Schrader
reconstruction engine `MathIR.YM.WilsonContinuumLimitOSReconstruction`:

1. `MathIR.YM.BalabanStage15Extension` (`condLaw5_DLR_region`, `exists_fill_of_extShell`,
   `condLaw5_bigT_le_shell`),
2. `MathIR.YM.BalabanStage15RealDLR` (`measurable_integral_specKV`),
3. `MathIR.YM.BalabanStage16SmallField` (`condLaw5_allBad_RShell_le`, `specKV_tail_sharp`),
4. `MathIR.YM.BalabanStage17BackgroundField` (`condLaw5_allBad_add_le`, `link_le_bAct`),
5. `MathIR.YM.BalabanMultiScaleChartPropagationBridge`
   (`specKV_nonflat_link_defect_fullCovariantThreshold`, `balabanFullCovariantLinkThreshold`),
6. `MathIR.YM.BalabanMultiScaleIRMatchingBridge`
   (`su2_multiblock_ir_matching_with_chart_tail_budget`),
7. `MathIR.YM.WilsonContinuumLimitOSReconstruction`
   (`exists_wilson_continuum_schwinger_limit`, `wilson_continuum_os_reconstruction_with_mass_gap`).

## What this module establishes

- **`stage15_region_dlr_and_shell_cert`:**
  Packages the exact regional DLR tower identity `condLaw5_DLR_region` for any region `R`, the
  collar-shell filling certificate `exists_fill_of_extShell`, and the one-step recursion
  `condLaw5_bigT_le_shell` on exact `SU2WilsonMeasureAndGauge.SU2` for arbitrary curved coarse
  fields `v`.
- **`stage16_17_background_contour_and_link_tail`:**
  Combines Stage 17's arbitrary-background contour bound `condLaw5_allBad_add_le` (for any nonempty
  region `R` and collar-small coarse field `v`) with Round 1's
  `specKV_nonflat_link_defect_fullCovariantThreshold` onto the concrete `1 / 73728` link threshold.
- **`wilson_continuum_os_gap_of_ir_matched_chart_budget`:**
  Feeds the strictly positive IR-matched mass gap `M_phys > 0` produced by
  `su2_multiblock_ir_matching_with_chart_tail_budget` directly as the spectral gap parameter
  `m := M_phys > 0` of `wilson_continuum_os_reconstruction_with_mass_gap`, yielding a subsequential
  continuum Schwinger limit `K_lim`, OS Hilbert space `OSHilbert F`, self-adjoint contraction `T`
  fixing `Ω_∞` with spectral gap `M_phys` on `vacOrtho Ω_∞`, exponential decay of all connected
  correlators, AND the scale-uniform chart-tail bound `B.eps J ≤ B.eps 0 + ∑' j, balabanErr ... j`.
- **`wilson_continuum_schwinger_limit_with_stage15_dlr`:**
  Pairs `exists_wilson_continuum_schwinger_limit` with `measurable_integral_specKV` and
  `condLaw5_DLR_region` on exact `SU2WilsonMeasureAndGauge.SU2`.

## `what_it_does_not_establish`

- This module does **not** derive the uniform lattice transfer-matrix spectral contraction
  `hGapNorm` at `m = M_phys`, the RG mass tower `m_tower`, or the per-scale chart-tail majorization
  `hB_dom` from the interacting 4D `SU(2)` Wilson path integral; those remain explicit hypotheses.
- Stage 16/17's two-threshold contour bound (`θ_L` vs `θ_S`) does not by itself close the
  intermediate-field band across all scales; this module does not close Wall 1 unconditionally or
  prove an unconditional 4D continuum Yang–Mills mass gap.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace MathIR.YM.BalabanStage15To17ContinuumOSBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2AsymptoticFreedomMassScaling
open MathIR.YM.WilsonTropicalDobrushinClustering
open MathIR.YM.BalabanStage1BlockPropagator
open MathIR.YM.BalabanStage3BackgroundField
open MathIR.YM.BalabanStage4Regularity
open MathIR.YM.BalabanStage5CoarseConditional
open MathIR.YM.BalabanStage8
open MathIR.YM.BalabanStage9
open MathIR.YM.BalabanStage12
open MathIR.YM.BalabanStage14
open MathIR.YM.BalabanStage15
open MathIR.YM.BalabanStage15RealDLR
open MathIR.YM.BalabanStage16
open MathIR.YM.BalabanStage17
open MathIR.YM.BalabanCoupledMultiBlockRGContraction
open MathIR.YM.BalabanSmallLargeFieldRG
open MathIR.YM.BalabanMultiScaleChartPropagationBridge
open MathIR.YM.BalabanMultiScaleIRMatchingBridge
open MathIR.YM.WilsonContinuumLimitOSReconstruction
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness

/-- **Theorem 1 (Stage 15 Regional DLR + Collar-Shell Filling Certificate + One-Step Recursion):**
Packages `condLaw5_DLR_region`, `exists_fill_of_extShell`, and `condLaw5_bigT_le_shell` on exact
`SU2WilsonMeasureAndGauge.SU2` for arbitrary curved coarse fields `v` and regions `R`. -/
theorem stage15_region_dlr_and_shell_cert {d s N : ℕ} [NeZero s] [NeZero N]
    {β θ θ₁ κ : ℝ} (hβ : 1 ≤ β) (hκ : 0 ≤ κ)
    (v : Block d N × Fin d → SU2) (q : Block d N) (R : Finset (Block d N))
    (hv : MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ W, F W ∂condLaw5 β v =
      ∫⁻ W, (∫⁻ a, F (mergeR v R a (extR R W)) ∂specKR β v R (extR R W)) ∂condLaw5 β v) ∧
    (∀ e ∈ ExtShell (s := s) v q θ₁, Tloc q (mergeV v q (fun _ => 1) e) ≤ thetaExt d s κ θ₁) ∧
    (condLaw5 β v (BigT (s := s) q θ) ≤
      ENNReal.ofReal (lfBound d s β θ (thetaExt d s κ θ₁)) +
        ∑ b ∈ shellBlocks q, condLaw5 β v (BigT (s := s) b θ₁)) :=
  ⟨condLaw5_DLR_region β v R F hF,
   fun _ he => exists_fill_of_extShell hκ hv he,
   condLaw5_bigT_le_shell hβ hκ v q hv⟩

/-- **Theorem 2 (Stage 16–17 Arbitrary-Background Contour Bound + Concrete `1/73728` Link Tail):**
Combines Stage 17's two-threshold background-field region contour bound `condLaw5_allBad_add_le`
with Round 1's `specKV_nonflat_link_defect_fullCovariantThreshold` onto `1 / 73728` for arbitrary
curved coarse backgrounds `v`. -/
theorem stage16_17_background_contour_and_link_tail {d s N : ℕ} [NeZero s] [NeZero N]
    (hs : 2 ≤ s) (hd : 2 ≤ d) {β κ θL θS t : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ)
    {R : Finset (Block d N)} (hR : R.Nonempty) {v : Block d N × Fin d → SU2}
    (hv : ∀ q ∈ R, MathIR.YM.BalabanCollarPlaqToBERegularity.CollarCoarseSmall κ q v)
    (q : Block d N) (e : EL d s N q → SU2) (a0 : BL d s N q → SU2)
    (r : Cell d s) (α : Fin d)
    (hbudget : 2 * (1 - SU2.halfTr (v (q, α))) +
      2 * regLen d s * s * (Tloc q (mergeV v q a0 e) + t) ≤
        balabanFullCovariantLinkThreshold) :
    (condLaw5 β v (⋂ q' ∈ R, BigT (s := s) q' θL) ≤
      ENNReal.ofReal (certRate d s β θL (thetaAdd d s κ θS) ^ R.card) +
        ∑ b ∈ outerShell R, condLaw5 β v (BigT (s := s) b θS)) ∧
    (specKV β v q e
      {a | balabanFullCovariantLinkThreshold <
          1 - SU2.halfTr ((mergeV v q a e) (siteEquiv s N d (q, r), α))} ≤
      ENNReal.ofReal (sharpBound d s β t)) :=
  ⟨condLaw5_allBad_add_le hs (by omega) hβ hκ hR hv,
   specKV_nonflat_link_defect_fullCovariantThreshold hs (by omega) hβ v q e a0 r α hbudget⟩

/-- **Theorem 3 (Continuum OS Reconstruction with Spectral Gap `M_phys` from IR-Matched Chart Budget):**
Feeds the strictly positive IR-matched mass gap `M_phys > 0` produced by
`su2_multiblock_ir_matching_with_chart_tail_budget` directly into
`wilson_continuum_os_reconstruction_with_mass_gap` (with `hGapNorm` taken as an explicit
lattice-level hypothesis), yielding a subsequential continuum Schwinger limit `K_lim`, OS Hilbert
space `OSHilbert F`, self-adjoint contraction `T` fixing `Ω_∞` with spectral gap `M_phys` on
`vacOrtho Ω_∞`, exponential decay of all connected correlators, AND the scale-uniform chart-tail
bound `B.eps J ≤ B.eps 0 + ∑' j, balabanErr ... j`. -/
theorem wilson_continuum_os_gap_of_ir_matched_chart_budget
    {β_IR Λ_lat L_max C_sf C_lf c_P μ γ_poly a_KP g₀ : ℝ}
    (hβ_IR_ne : β_IR ≠ 0) (hβ_IR_lt : |β_IR| < wilson4DDobrushinThreshold)
    (hL_max : 0 < L_max)
    (hCsf : 0 ≤ C_sf) (hClf : 0 ≤ C_lf) (hcP : 0 < c_P)
    (hμ : 0 < μ) (ha : 0 < a_KP) (hγ : a_KP + Real.log μ < γ_poly)
    (hg0_pos : 0 < g₀) (hg0_le : g₀ ≤ kpCouplingThreshold C_sf C_lf c_P μ γ_poly a_KP)
    (h0_le : balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) 0 ≤ 1 / 2)
    (β m_lat : ℕ → ℝ) (n : ℕ → ℕ) (m_tower ε : ℕ → ℕ → ℝ)
    (hL : ∀ k : ℕ, (2 : ℝ) ^ (n k) * latSpacing2Loop Λ_lat (β k) ≤ L_max)
    (hUV : ∀ k : ℕ, m_tower k 0 = m_lat k)
    (hIR : ∀ k : ℕ, wilson4DLatticeMass β_IR ≤ m_tower k (n k))
    (hε_nn : ∀ k j : ℕ, 0 ≤ ε k j)
    (hε_le : ∀ k j : ℕ, ε k j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (hstep : ∀ k : ℕ, ∀ j < n k, (1 - ε k j) * m_tower k (j + 1) ≤ 2 * m_tower k j)
    (B : MultiScaleChartTailBudget)
    (hB_dom : ∀ j, B.factor j * B.tail j ≤ balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)
    (W : WilsonLatticeSequence) {α : Type*} [Countable α]
    (obsPair : ∀ k, α → α → List (Plaq (W.src k) (W.dst k)))
    (i₀ : α) (hVacLoop : ∀ k, obsPair k i₀ i₀ = [])
    (T_op : (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hFix : T_op (Finsupp.single i₀ (1 : ℝ)) = Finsupp.single i₀ 1)
    (hSymm : ∀ k i j,
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j) =
      wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k j i))
    (hRP : ∀ k (c : α →₀ ℝ),
      0 ≤ kernelBilin (fun i j =>
        wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)) c c)
    (hOpSymm : ∀ k (x y : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) y = kernelBilin Kk x (T_op y))
    (hContr : ∀ k (x : α →₀ ℝ),
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      kernelBilin Kk (T_op x) (T_op x) ≤ kernelBilin Kk x x)
    (hGapNorm : ∀ k (x : α →₀ ℝ),
      let M_phys :=
        (wilson4DLatticeMass β_IR *
          Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
      let Kk := fun i j => wilsonLoopProductExpect (W.μ₀ k) (W.β k) (W.P k) (obsPair k i j)
      let x₀ := Finsupp.single i₀ (1 : ℝ)
      let xc := x - kernelBilin Kk x₀ x • x₀
      kernelBilin Kk (T_op xc) (T_op xc) ≤ Real.exp (-2 * M_phys) * kernelBilin Kk xc xc) :
    let M_phys :=
      (wilson4DLatticeMass β_IR *
        Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max
    0 < M_phys ∧
    (∀ J : ℕ, B.eps J ≤ B.eps 0 + ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j) ∧
    (∃ (φ : ℕ → ℕ) (K_lim : α → α → ℝ)
      (hSymm_lim : ∀ i j, K_lim i j = K_lim j i)
      (hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin K_lim c c)
      (T : OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim) →L[ℝ]
           OSHilbert (limitOSForm K_lim hSymm_lim hRP_lim)),
      let F := limitOSForm K_lim hSymm_lim hRP_lim
      let Ω := osToHilbert F (osMk F (Finsupp.single i₀ (1 : ℝ)))
      StrictMono φ ∧
      ‖Ω‖ = 1 ∧
      T Ω = Ω ∧
      (∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-M_phys) * ‖ψ‖) ∧
      (∀ (m_n : ℕ) (ψ φ' : OSHilbert F),
        |⟪ψ, (T ^ m_n) φ'⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ'⟫| ≤
          Real.exp (-M_phys * (m_n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ'‖)) := by
  dsimp only
  have hir := su2_multiblock_ir_matching_with_chart_tail_budget hβ_IR_ne hβ_IR_lt hL_max
    hCsf hClf hcP hμ ha hγ hg0_pos hg0_le h0_le β m_lat n m_tower ε
    hL hUV hIR hε_nn hε_le hstep B hB_dom
  have hm_pos : 0 < (wilson4DLatticeMass β_IR *
      Real.exp (-2 * ∑' j, balabanErr C_sf C_lf c_P b0_SU2 (g₀ ^ 2) j)) / L_max := hir.1
  obtain ⟨φ, K_lim, hSymm_lim, hRP_lim, T, hmono, _, _, hΩ, hTΩ, _, _, hgap, hdecay⟩ :=
    wilson_continuum_os_reconstruction_with_mass_gap W obsPair i₀ hVacLoop T_op hFix
      hm_pos hSymm hRP hOpSymm hContr hGapNorm
  exact ⟨hm_pos, hir.2.2, ⟨φ, K_lim, hSymm_lim, hRP_lim, T, hmono, hΩ, hTΩ, hgap, hdecay⟩⟩

/-- **Theorem 4 (Continuum Schwinger Limit Paired with Stage 15 Real DLR Measurability):**
Pairs `exists_wilson_continuum_schwinger_limit` with `measurable_integral_specKV` and
`condLaw5_DLR_region` on exact `SU2WilsonMeasureAndGauge.SU2`. -/
theorem wilson_continuum_schwinger_limit_with_stage15_dlr
    {d s N : ℕ} [NeZero s] [NeZero N] (β : ℝ) (v : Block d N × Fin d → SU2)
    (q : Block d N) (R : Finset (Block d N))
    (f : (BL d s N q → SU2) → ℝ) (hf : Measurable f)
    (F : (Link d s N → SU2) → ℝ≥0∞) (hF : Measurable F)
    (W : WilsonLatticeSequence) {ι : Type*} [Countable ι]
    (obs : ∀ k, ι → List (Plaq (W.src k) (W.dst k))) :
    Measurable (fun e : EL d s N q → SU2 => ∫ a, f a ∂specKV β v q e) ∧
    (∫⁻ U, F U ∂condLaw5 β v =
      ∫⁻ U, (∫⁻ a, F (mergeR v R a (extR R U)) ∂specKR β v R (extR R U)) ∂condLaw5 β v) ∧
    (∃ (φ : ℕ → ℕ) (S_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, |S_lim i| ≤ 1) ∧
      (∀ i, Tendsto
        (fun n => wilsonLoopProductExpect (W.μ₀ (φ n)) (W.β (φ n)) (W.P (φ n)) (obs (φ n) i))
        atTop (nhds (S_lim i)))) :=
  ⟨measurable_integral_specKV β v q f hf,
   condLaw5_DLR_region β v R F hF,
   exists_wilson_continuum_schwinger_limit W obs⟩

#print axioms stage15_region_dlr_and_shell_cert
#print axioms stage16_17_background_contour_and_link_tail
#print axioms wilson_continuum_os_gap_of_ir_matched_chart_budget
#print axioms wilson_continuum_schwinger_limit_with_stage15_dlr

end MathIR.YM.BalabanStage15To17ContinuumOSBridge
