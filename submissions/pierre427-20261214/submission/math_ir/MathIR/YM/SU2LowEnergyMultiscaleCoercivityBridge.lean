/-
  MathIR/YM/SU2LowEnergyMultiscaleCoercivityBridge.lean
  -----------------------------------------------------
  Gap 2: Volume- & Cutoff-Uniform Low-Energy Multiscale Coercivity, Spectral-Band Projection,
  and Exact Two-Anchor Conditional-Mean Variance Decomposition on 4D `SU(2)` Wilson
  (2026-12-03, Lean 4.32.0):

  Targets Gap 2 of the 4D `SU(2)` Yang–Mills mass gap program, aligning with Gap 1
  (`K`-scale RG exit into the strong-coupling window `0 < β_K < √3 / 7` with dimensional
  transmutation `2^{-K}`) and Gap 3 (lattice spectral gap `m_lat ≥ c * 2^{-K}` and
  unitary transfer to `transferOpNorm E` on `sliceHaar (spatialTorus3D L)`).

  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `native_decide`, zero `implemented_by`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Exact `K`-Scale Dyadic Telescoping Variance Identity & Closed-Form
     `L`-Independent Geometric Coercivity Bounds (`O(4^K)` and `O(2^K)`):**
     - `dyadic_telescoping_variance_identity` & `wilson_dyadic_telescoping_variance_identity`:
       exact `K`-scale decomposition `Var(f) = ∑_{j < K} V_j(f) + Var(E[f | ℱ_K])` on any
       probability space and instantiated directly on `groundStateMeasure E`.
     - `dyadic_coercivity_four_pow_bound`: exact closed-form `L`-independent `O(4^K)` bound
       `Var(f) ≤ ((C_loc / 3) * (4^K - 1) + C_term * 4^K) * D1 ≤ (C_loc / 3 + C_term) * 4^K * D1`
       for 1-step lattice / diffusive per-scale weights `c_j * 4^j` (`c_j ≤ C_loc`).
     - `dyadic_coercivity_two_pow_bound`: exact closed-form `L`-independent `O(2^K)` bound
       `Var(f) ≤ (C_loc * (2^K - 1) + C_term * 2^K) * D1 ≤ (C_loc + C_term) * 2^K * D1`
       for physical-time / relativistic per-scale weights `c_j * 2^j` (`c_j ≤ C_loc`).
     - `wilson_dyadic_strongCoupling_coercivity_two_pow`: direct instantiation on
       `groundStateMeasure E` wiring `SU2StrongCouplingTerminalTransferGap`
       (`C_term = 1 / (1 - (scRate β)^(2m))` on `0 < β < √3 / 7`, `3 ≤ L`).
     - `eigenval_le_exp_neg_of_coercivity`, `wilson_lowEnergy_lattice_mass_gap_two_pow`, and
       `transferOpNorm_contraction_of_coercivity`: converts any 1-step or physical-time
       coercivity inequality into the literal lattice spectral gap `m_lat = -log r ≥ c * 2^{-K}`,
       exponential contraction `r ≤ exp(-c * 2^{-K})`, and unitary `transferOpNorm E` contraction
       on `{ψ₀}⊥ ⊂ L²(sliceHaar (spatialTorus3D L))` (Gap 2 → Gap 3 interface).
  2. **Section 2 — Spectral-Band Projection Theorem & Low-Energy `hov` Escape:**
     - `l2NormSq_add_of_ortho`, `doobDissip_add_of_ortho`, `spectral_band_coercivity_split`:
       exact Pythagorean splitting of both `L²(π)` norm and `doobDissip E k` across any
       `P`-orthogonal decomposition `f = f_lo + f_hi`, combining an unconditional high-energy
       gap `doobDissip E k f_hi ≥ Λ * l2NormSq π f_hi` with low-energy coercivity on `f_lo`.
     - Explicit finite-eigenbasis spectral-band projection `lowBandPart` / `highBandPart` on
       `doobMarkovOp E`: proves `f = f_lo + f_hi`, exact `L²(π)` and `P^[k]` orthogonality,
       unconditional high-energy dissipation `highBandPart_doobDissip_ge_half` (`Λ = 1 / 2` for
       `k_phys ≥ 2^K`), and extends `sum_doobDissip_eigen_dyadic_le` from a single eigenfunction
       to the entire low-energy spectral subspace (`lowBandPart_sum_doobDissip_dyadic_le`).
     - `lowEnergy_hov_escape_block_absorption`: wires `SU2CellFiltrationRefinementAudit`'s
       `sum_one_sub_le_two_one_sub_prod` (`M_ov = 2`, zero `L³` volume blowup) into
       `SU2LocalAdditiveBlockAbsorption.local_additive_block_absorption`.
  3. **Section 3 — Exact Two-Anchor Conditional-Mean Variance Decomposition on Actual Wilson Laws:**
     - `law_of_total_variance_condExp`, `two_anchor_block_variance_decomposition`, and
       `single_scale_coercivity_from_pinned_and_anchor_cov`: exact Law of Total Variance and
       block-conditioned decomposition `Var(f | B) = E[Var(f | U_-, U_+, B)] + Var(E[f | U_-, U_+, B] | B)`,
       showing how an inner pinned residual bound + `O(a)` anchor-covariance bound closes the
       single-scale coercivity step without assuming geodesic convexity of the small-field collar.
     - Literal instantiation on the actual stationary three-slice Wilson law
       `VacuumThreeSliceLawWitness.threeSliceLaw E` (`wilson_threeSlice_midSlice_centeredVar`,
       `wilson_threeSlice_twoAnchor_total_variance`, `wilson_threeSlice_twoAnchor_block_coercivity`)
       with `σ(U_-, U_+, B)` and on `twoSliceLaw E` with `B = slabBlockStep L`
       (`wilson_twoSlice_slabAnchor_block_coercivity`).

  classification: derived_lemma (multiscale dyadic coercivity, closed-form O(4^K) and O(2^K)
    volume-uniform geometric bounds, finite-eigenbasis spectral-band projection, low-energy hov
    escape wiring, lattice mass-gap / unitary transfer-operator contraction interface, and exact
    two-anchor conditional-mean variance decomposition on actual three-slice and two-slice
    4D SU(2) Wilson laws).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the non-Abelian `O(a)` anchor-covariance bound on
    `Var(E[f(U₀) | U_-, U_+, B] | B)` at physical separation on the actual 4D `SU(2)` Wilson law
    at weak coupling `β ≫ 1` (this remains an explicit input hypothesis `h_anc`).
  - Does NOT prove the inner pinned Poincaré constant `C_pin` on `threeSliceLaw E` conditioned on
    `(U_-, U_+, B)` at `β > 0` without geodesic convexity (explicit input hypothesis `h_pin`).
  - Does NOT prove the eigenfunction-weighted localized bad-cube energy summation or per-cell
    local Dirichlet energy comparison (`hcell`, `hov` at `β > 0`) on the coupled 4D `SU(2)`
    Wilson measure `groundStateMeasure E` (explicit input hypotheses in the conditional closures).
  - Does NOT prove that the RG-blocked effective measure starting at weak coupling `β₀ ≫ 1`
    lands in the strong-coupling window `0 < β_K < √3 / 7` (addressed separately by Gap 1).
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.VacuumThreeSliceLawWitness
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge
import MathIR.YM.SU2LocalAdditiveBlockAbsorptionBridge
import MathIR.YM.SU2CellFiltrationRefinementAuditBridge
import MathIR.YM.SU2StrongCouplingTerminalTransferGapBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter ProbabilityTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2LocalAdditiveBlockAbsorption
open MathIR.YM.SU2SlabConfined4DBlocking
open MathIR.YM.SU2CellFiltrationRefinementAudit
open MathIR.YM.SU2StrongCouplingTerminalTransferGap

namespace MathIR.YM.SU2LowEnergyMultiscaleCoercivity

noncomputable section

-- ============================================================================
-- Section 1: K-Scale Dyadic Telescoping Variance Identity & Closed-Form
--            Volume-Uniform Geometric Coercivity Bounds (O(4^K) and O(2^K))
-- ============================================================================

section DyadicCoercivity

/-- Scale-`j` conditional-variance increment `V_j(f) := ∫ (μ[f | m_j] - μ[f | m_{j+1}])² dμ`
    for a decreasing `K`-step dyadic filtration `m : Fin (K + 1) → MeasurableSpace Ω`. -/
def dyadicScaleVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {K : ℕ} (m : Fin (K + 1) → MeasurableSpace Ω)
    (j : Fin K) (f : Ω → ℝ) : ℝ :=
  ∫ ω, (μ[f | m j.castSucc] ω - μ[f | m j.succ] ω) ^ 2 ∂μ

lemma dyadicScaleVar_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {K : ℕ} (m : Fin (K + 1) → MeasurableSpace Ω)
    (j : Fin K) (f : Ω → ℝ) :
    0 ≤ dyadicScaleVar μ m j f :=
  integral_nonneg fun _ => sq_nonneg _

/-- **Exact `K`-Scale Dyadic Telescoping Variance Identity:**
    For any probability measure `μ`, decreasing filtration `m : Fin (K + 1) → MeasurableSpace Ω`
    (`m 0 = mΩ`, `m j.succ ≤ m j.castSucc ≤ mΩ`), and `f ∈ L²(μ)`:
    `centeredVar μ f = (∑ j : Fin K, dyadicScaleVar μ m j f) + centeredVar μ (μ[f | m (Fin.last K)])`. -/
theorem dyadic_telescoping_variance_identity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace Ω)
    (hm0 : m 0 = mΩ) (hm_le : ∀ i, m i ≤ mΩ) (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    centeredVar μ f =
      (∑ j : Fin K, dyadicScaleVar μ m j f) +
        centeredVar μ (μ[f | m (Fin.last K)]) := by
  have hpyth := nested_condExp_pythagoras (μ := μ) m hm_le hm_anti hf (∫ ω, f ω ∂μ)
  have htop_ae : μ[f | m 0] =ᵐ[μ] f := by
    rw [hm0]
    have hsm := hf.aestronglyMeasurable
    have hmk : μ[hsm.mk f | mΩ] = hsm.mk f :=
      condExp_of_stronglyMeasurable le_rfl hsm.stronglyMeasurable_mk
        ((hf.integrable one_le_two).congr hsm.ae_eq_mk)
    exact (condExp_congr_ae hsm.ae_eq_mk).trans (by rw [hmk]; exact hsm.ae_eq_mk.symm)
  have hL : ∫ ω, (μ[f | m 0] ω - ∫ x, f x ∂μ) ^ 2 ∂μ = centeredVar μ f := by
    unfold centeredVar
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with ω hω
    rw [hω]
  have hmean : ∫ ω, μ[f | m (Fin.last K)] ω ∂μ = ∫ ω, f ω ∂μ :=
    integral_condExp (hm_le (Fin.last K))
  unfold dyadicScaleVar
  rw [hL] at hpyth
  rw [hpyth]
  congr 1
  unfold centeredVar
  rw [hmean]

/-- Direct instantiation of the `K`-scale dyadic telescoping variance identity on the actual
    stationary 4D `SU(2)` Wilson vacuum law `groundStateMeasure E`. -/
theorem wilson_dyadic_telescoping_variance_identity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    centeredVar (groundStateMeasure E) (fun U => f U) =
      (∑ j : Fin K, dyadicScaleVar (groundStateMeasure E) m j (fun U => f U)) +
        centeredVar (groundStateMeasure E)
          ((groundStateMeasure E)[fun U => f U | m (Fin.last K)]) :=
  dyadic_telescoping_variance_identity (groundStateMeasure E) m hm0 hm_le hm_anti
    (memLp_boundedObs (μ := groundStateMeasure E) f)

/-- **Closed-Form `O(4^K)` Volume-Uniform Dyadic Coercivity Bound (1-Step / Diffusive Scaling):**
    If each dyadic scale `j < K` satisfies `V_j(f) ≤ c_j * 4^j * D1` with `c_j ≤ C_loc` and the
    terminal scale satisfies `Var(E[f | ℱ_K]) ≤ C_term * 4^K * D1`, then:
    ```
    Var(f) ≤ ((C_loc / 3) * (4^K - 1) + C_term * 4^K) * D1
           ≤ ((C_loc / 3 + C_term) * 4^K) * D1
    ```
    strictly independent of spatial volume `L`. -/
theorem dyadic_coercivity_four_pow_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace Ω)
    (hm0 : m 0 = mΩ) (hm_le : ∀ i, m i ≤ mΩ) (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (c : Fin K → ℝ) {C_loc C_term D1 : ℝ}
    (hCloc : 0 ≤ C_loc) (hD1 : 0 ≤ D1)
    (hc_le : ∀ j : Fin K, c j ≤ C_loc)
    (hscale : ∀ j : Fin K, dyadicScaleVar μ m j f ≤ c j * (4 : ℝ) ^ (j : ℕ) * D1)
    (hterm : centeredVar μ (μ[f | m (Fin.last K)]) ≤ C_term * (4 : ℝ) ^ K * D1) :
    centeredVar μ f ≤ ((C_loc / 3) * ((4 : ℝ) ^ K - 1) + C_term * (4 : ℝ) ^ K) * D1 ∧
      centeredVar μ f ≤ ((C_loc / 3 + C_term) * (4 : ℝ) ^ K) * D1 := by
  have htel := dyadic_telescoping_variance_identity μ m hm0 hm_le hm_anti hf
  have hsum_le : ∑ j : Fin K, dyadicScaleVar μ m j f ≤
      (C_loc / 3) * ((4 : ℝ) ^ K - 1) * D1 := by
    have h4 := three_mul_sum_four_pow_fin K
    calc ∑ j : Fin K, dyadicScaleVar μ m j f
        ≤ ∑ j : Fin K, c j * (4 : ℝ) ^ (j : ℕ) * D1 :=
          Finset.sum_le_sum fun j _ => hscale j
      _ ≤ ∑ j : Fin K, C_loc * (4 : ℝ) ^ (j : ℕ) * D1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ (j : ℕ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_le j) h4nn) hD1
      _ = C_loc * (∑ j : Fin K, (4 : ℝ) ^ (j : ℕ)) * D1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (C_loc / 3) * ((4 : ℝ) ^ K - 1) * D1 := by
          have hsum_eq : ∑ j : Fin K, (4 : ℝ) ^ (j : ℕ) = ((4 : ℝ) ^ K - 1) / 3 := by linarith
          rw [hsum_eq]; ring
  have hsharp : centeredVar μ f ≤
      ((C_loc / 3) * ((4 : ℝ) ^ K - 1) + C_term * (4 : ℝ) ^ K) * D1 := by
    rw [htel]
    linarith
  have hclean : ((C_loc / 3) * ((4 : ℝ) ^ K - 1) + C_term * (4 : ℝ) ^ K) * D1 ≤
      ((C_loc / 3 + C_term) * (4 : ℝ) ^ K) * D1 := by
    have hsub : (C_loc / 3) * ((4 : ℝ) ^ K - 1) + C_term * (4 : ℝ) ^ K ≤
        (C_loc / 3 + C_term) * (4 : ℝ) ^ K := by linarith
    exact mul_le_mul_of_nonneg_right hsub hD1
  exact ⟨hsharp, hsharp.trans hclean⟩

/-- **Closed-Form `O(2^K)` Volume-Uniform Dyadic Coercivity Bound (Physical-Time / Relativistic):**
    If each dyadic scale `j < K` satisfies `V_j(f) ≤ c_j * 2^j * D1` with `c_j ≤ C_loc` and the
    terminal scale satisfies `Var(E[f | ℱ_K]) ≤ C_term * 2^K * D1`, then:
    ```
    Var(f) ≤ (C_loc * (2^K - 1) + C_term * 2^K) * D1
           ≤ ((C_loc + C_term) * 2^K) * D1
    ```
    strictly independent of spatial volume `L`, matching Gap 1's `2^{-K}` exit scale! -/
theorem dyadic_coercivity_two_pow_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ}
    (m : Fin (K + 1) → MeasurableSpace Ω)
    (hm0 : m 0 = mΩ) (hm_le : ∀ i, m i ≤ mΩ) (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (c : Fin K → ℝ) {C_loc C_term D1 : ℝ}
    (hCloc : 0 ≤ C_loc) (hD1 : 0 ≤ D1)
    (hc_le : ∀ j : Fin K, c j ≤ C_loc)
    (hscale : ∀ j : Fin K, dyadicScaleVar μ m j f ≤ c j * (2 : ℝ) ^ (j : ℕ) * D1)
    (hterm : centeredVar μ (μ[f | m (Fin.last K)]) ≤ C_term * (2 : ℝ) ^ K * D1) :
    centeredVar μ f ≤ (C_loc * ((2 : ℝ) ^ K - 1) + C_term * (2 : ℝ) ^ K) * D1 ∧
      centeredVar μ f ≤ ((C_loc + C_term) * (2 : ℝ) ^ K) * D1 := by
  have htel := dyadic_telescoping_variance_identity μ m hm0 hm_le hm_anti hf
  have hsum_le : ∑ j : Fin K, dyadicScaleVar μ m j f ≤
      C_loc * ((2 : ℝ) ^ K - 1) * D1 := by
    calc ∑ j : Fin K, dyadicScaleVar μ m j f
        ≤ ∑ j : Fin K, c j * (2 : ℝ) ^ (j : ℕ) * D1 :=
          Finset.sum_le_sum fun j _ => hscale j
      _ ≤ ∑ j : Fin K, C_loc * (2 : ℝ) ^ (j : ℕ) * D1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (j : ℕ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_le j) h2nn) hD1
      _ = C_loc * (∑ j : Fin K, (2 : ℝ) ^ (j : ℕ)) * D1 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = C_loc * ((2 : ℝ) ^ K - 1) * D1 := by rw [sum_two_pow_fin]
  have hsharp : centeredVar μ f ≤
      (C_loc * ((2 : ℝ) ^ K - 1) + C_term * (2 : ℝ) ^ K) * D1 := by
    rw [htel]
    linarith
  have hclean : (C_loc * ((2 : ℝ) ^ K - 1) + C_term * (2 : ℝ) ^ K) * D1 ≤
      ((C_loc + C_term) * (2 : ℝ) ^ K) * D1 := by
    have hsub : C_loc * ((2 : ℝ) ^ K - 1) + C_term * (2 : ℝ) ^ K ≤
        (C_loc + C_term) * (2 : ℝ) ^ K := by linarith
    exact mul_le_mul_of_nonneg_right hsub hD1
  exact ⟨hsharp, hsharp.trans hclean⟩

/-- Eigenfunction `k`-step dissipation is at most `k` times 1-step dissipation (`0 ≤ r ≤ 1`). -/
lemma doobDissip_eigen_le_mul_one {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    doobDissip E k f ≤ (k : ℝ) * doobDissip E 1 f := by
  rw [doobDissip_eigen_eq E k f r hf, doobDissip_eigen_eq E 1 f r hf, pow_one]
  have h1 := one_sub_pow_le_mul hr0 hr1 k
  have hnn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg _ _
  calc (1 - r ^ k) * l2NormSq (groundStateMeasure E) f
      ≤ ((k : ℝ) * (1 - r)) * l2NormSq (groundStateMeasure E) f :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = (k : ℝ) * ((1 - r) * l2NormSq (groundStateMeasure E) f) := by ring

/-- **Direct Strong-Coupling Terminal Instantiation on Actual `groundStateMeasure E` (`O(2^K)`):**
    Combines `dyadic_coercivity_two_pow_bound` with `strongCoupling_terminal_var_le_doobDissip_even`
    (`C_term = 1 / (1 - (scRate β)^(2m))` on `0 < β < √3 / 7`, `3 ≤ L`) and
    `doobDissip_even_coarse_triangle_coupling` for a bounded coarse representative `h_K` of
    `π[f | m (Fin.last K)]`, yielding an explicit `L`-independent `O(2^K)` 1-step coercivity bound. -/
theorem wilson_dyadic_strongCoupling_coercivity_two_pow {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < Real.sqrt 3)
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K m_step : ℕ}
    (hm_pos : 1 ≤ m_step) (hm_le_pow : 2 * m_step ≤ 2 ^ K)
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    (f h_K : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hh_K : (fun U => h_K U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last K)])
    (hh_K_gi : IsGaugeInvariantObs (spatialTorus3D L) h_K)
    (c : Fin K → ℝ) {C_loc : ℝ} (hCloc : 0 ≤ C_loc)
    (hc_le : ∀ j : Fin K, c j ≤ C_loc)
    (hscale : ∀ j : Fin K,
      dyadicScaleVar (groundStateMeasure E) m j (fun U => f U) ≤
        c j * (2 : ℝ) ^ (j : ℕ) * doobDissip E 1 f) :
    let C_term := 1 / (1 - (scRate β) ^ (2 * m_step))
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      ((C_loc + 2 * C_term * (1 + C_loc)) * (2 : ℝ) ^ K) * doobDissip E 1 f := by
  intro C_term
  let π := groundStateMeasure E
  have hD1_nn : 0 ≤ doobDissip E 1 f := doobDissip_nonneg E 1 f
  have hρ_pow_lt : (scRate β) ^ (2 * m_step) < 1 :=
    pow_lt_one₀ (scRate_pos hβ).le (scRate_lt_one h7) (by omega)
  have hC_term_pos : 0 < C_term := one_div_pos.mpr (by linarith)
  -- Sum of scale increments bounded by `C_loc * (2^K - 1) * D1 ≤ C_loc * 2^K * D1`
  have hsum_le : ∑ j : Fin K, dyadicScaleVar π m j (fun U => f U) ≤
      C_loc * (2 : ℝ) ^ K * doobDissip E 1 f := by
    have h1 : ∑ j : Fin K, dyadicScaleVar π m j (fun U => f U) ≤
        C_loc * ((2 : ℝ) ^ K - 1) * doobDissip E 1 f := by
      calc ∑ j : Fin K, dyadicScaleVar π m j (fun U => f U)
          ≤ ∑ j : Fin K, c j * (2 : ℝ) ^ (j : ℕ) * doobDissip E 1 f :=
            Finset.sum_le_sum fun j _ => hscale j
        _ ≤ ∑ j : Fin K, C_loc * (2 : ℝ) ^ (j : ℕ) * doobDissip E 1 f := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hc_le j) (by positivity)) hD1_nn
        _ = C_loc * (∑ j : Fin K, (2 : ℝ) ^ (j : ℕ)) * doobDissip E 1 f := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = C_loc * ((2 : ℝ) ^ K - 1) * doobDissip E 1 f := by rw [sum_two_pow_fin]
    have h2 : C_loc * ((2 : ℝ) ^ K - 1) ≤ C_loc * (2 : ℝ) ^ K := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hD1_nn)
  -- Terminal variance bounded via strong-coupling Poincaré + even-step triangle coupling
  have hsc := strongCoupling_terminal_var_le_doobDissip_even hL hβ h7 E hm_pos h_K hh_K_gi
  have htri := doobDissip_even_coarse_triangle_coupling E m hm0 hm_le hm_anti m_step f h_K hh_K
  have h2m_le : doobDissip E (2 * m_step) f ≤ (2 : ℝ) ^ K * doobDissip E 1 f := by
    have hlin := doobDissip_eigen_le_mul_one E (2 * m_step) f r hr0 hr1 hf
    have hcast : ((2 * m_step : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hm_le_pow
    exact hlin.trans (mul_le_mul_of_nonneg_right hcast hD1_nn)
  have hmean_eq : ∫ V, h_K V ∂π = ∫ V, π[fun U => f U | m (Fin.last K)] V ∂π :=
    integral_congr_ae hh_K
  have hvar_eq : centeredVar π (π[fun U => f U | m (Fin.last K)]) =
      centeredVar π (fun U => h_K U) := by
    unfold centeredVar
    rw [hmean_eq]
    refine integral_congr_ae ?_
    filter_upwards [hh_K] with U hU
    rw [hU]
  have hterm_le : centeredVar π (π[fun U => f U | m (Fin.last K)]) ≤
      (2 * C_term * (1 + C_loc)) * (2 : ℝ) ^ K * doobDissip E 1 f := by
    rw [hvar_eq]
    have htri' : doobDissip E (2 * m_step) h_K ≤
        2 * (1 + C_loc) * (2 : ℝ) ^ K * doobDissip E 1 f := by
      have hsum_eq : ∑ j : Fin K,
          ∫ U, (π[fun V => f V | m j.castSucc] U - π[fun V => f V | m j.succ] U) ^ 2 ∂π =
          ∑ j : Fin K, dyadicScaleVar π m j (fun U => f U) := rfl
      rw [hsum_eq] at htri
      linarith
    calc centeredVar π (fun U => h_K U)
        ≤ C_term * doobDissip E (2 * m_step) h_K := hsc
      _ ≤ C_term * (2 * (1 + C_loc) * (2 : ℝ) ^ K * doobDissip E 1 f) :=
          mul_le_mul_of_nonneg_left htri' hC_term_pos.le
      _ = (2 * C_term * (1 + C_loc)) * (2 : ℝ) ^ K * doobDissip E 1 f := by ring
  have hbound := (dyadic_coercivity_two_pow_bound π m hm0 hm_le hm_anti
    (memLp_boundedObs (μ := π) f) c hCloc hD1_nn hc_le hscale hterm_le).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using hbound

/-- **Gap 2 → Gap 3 Spectral-Gap & Exponential-Contraction Bridge:**
    Converts any 1-step coercivity bound `γ_lat * centeredVar π f ≤ doobDissip E 1 f` on a
    centered eigenfunction `P f = r • f` (`0 ≤ r ≤ 1`, `0 < centeredVar π f`) into:
    1. `r ≤ 1 - γ_lat`,
    2. `r ≤ Real.exp (-γ_lat)` (direct input for Gap 3's `UniformPhysicalTransferGap`),
    3. If `0 < r`, `γ_lat ≤ -Real.log r` (literal lattice mass gap `m_lat ≥ γ_lat`). -/
theorem eigenval_le_exp_neg_of_coercivity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {r γ_lat : ℝ}
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hmean : ∫ U, f U ∂(groundStateMeasure E) = 0)
    (hvar_pos : 0 < centeredVar (groundStateMeasure E) (fun U => f U))
    (hcoerc : γ_lat * centeredVar (groundStateMeasure E) (fun U => f U) ≤ doobDissip E 1 f) :
    r ≤ 1 - γ_lat ∧ r ≤ Real.exp (-γ_lat) ∧ (0 < r → γ_lat ≤ -Real.log r) := by
  let π := groundStateMeasure E
  have hvar_eq : centeredVar π (fun U => f U) = l2NormSq π f := by
    unfold centeredVar l2NormSq
    rw [hmean]
    simp
  rw [doobDissip_eigen_eq E 1 f r hf, pow_one, ← hvar_eq] at hcoerc
  have h1mr : γ_lat ≤ 1 - r := le_of_mul_le_mul_right hcoerc hvar_pos
  have hr_le : r ≤ 1 - γ_lat := by linarith
  have hexp : 1 - γ_lat ≤ Real.exp (-γ_lat) := by
    have h := Real.add_one_le_exp (-γ_lat)
    linarith
  have hr_exp : r ≤ Real.exp (-γ_lat) := hr_le.trans hexp
  refine ⟨hr_le, hr_exp, fun hr_pos => ?_⟩
  have hlog := Real.log_le_log hr_pos hr_exp
  rw [Real.log_exp] at hlog
  linarith

/-- **Gap 1 ↔ Gap 2 ↔ Gap 3 Lattice Mass Gap (`m_lat ≥ γ_phys * 2^{-K}`), conditional on the
    per-scale hypotheses `hHard`, `hBad` and `hTerm` (alignment note, lane L5a, 2026-12-03):**
    Combines `SU2MultiscaleEigenDyadicCompression.wilson_multiscale_dyadic_to_coarse_gap_closure`
    (taking Gap 1's exit scale `K ≥ 1`, reversed-index polymer decay `η₀ * q_AF ^ (K - 1 - j)`,
    and terminal strong-coupling gap `C_term`) at `2 * m_step = 2 ^ K` (`m_step = 2 ^ (K - 1)`)
    with `eigenval_le_exp_neg_of_coercivity`, yielding the exact `L`-uniform lattice mass gap:
    `γ_phys * ((2 : ℝ) ^ K)⁻¹ ≤ 1 - r`, `r ≤ Real.exp (-(γ_phys * ((2 : ℝ) ^ K)⁻¹))`, and
    `0 < r → γ_phys * ((2 : ℝ) ^ K)⁻¹ ≤ -Real.log r`. -/
theorem wilson_lowEnergy_lattice_mass_gap_two_pow {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) {K : ℕ} (hK : 1 ≤ K)
    (m : Fin (K + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin K, m j.succ ≤ m j.castSucc)
    (G : Fin K → Set (SpatialConfig (spatialTorus3D L)))
    (hG : ∀ j, MeasurableSet (G j))
    (f h_K : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hmean : ∫ U, f U ∂(groundStateMeasure E) = 0)
    (hvar_pos : 0 < centeredVar (groundStateMeasure E) (fun U => f U))
    (hh_K : (fun U => h_K U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last K)])
    {C₀ η₀ q_AF C_term ε_term : ℝ}
    (hC₀ : 0 ≤ C₀) (hη₀ : 0 ≤ η₀) (hq0 : 0 ≤ q_AF) (hq1 : q_AF < 1)
    (hC_term : 0 ≤ C_term)
    (hC_tot_pos : 0 < 2 * C₀ + 2 * C_term * (1 + 2 * C₀))
    (hHard : ∀ j : Fin K,
      ∫ U in G j, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C₀ * doobDissip E (2 ^ (j : ℕ)) f)
    (hBad : ∀ j : Fin K,
      ∫ U in (G j)ᶜ, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        η₀ * q_AF ^ (K - 1 - (j : ℕ)) *
          centeredVar (groundStateMeasure E) (fun U => f U))
    (hTerm :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last K)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_term * doobDissip E (2 * 2 ^ (K - 1)) h_K +
          ε_term * centeredVar (groundStateMeasure E) (fun U => f U)) :
    let γ_phys := min (1 / 2 : ℝ)
      ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
        (2 * C₀ + 2 * C_term * (1 + 2 * C₀)))
    let γ_lat := γ_phys * ((2 : ℝ) ^ K)⁻¹
    r ≤ 1 - γ_lat ∧ r ≤ Real.exp (-γ_lat) ∧ (0 < r → γ_lat ≤ -Real.log r) := by
  intro γ_phys γ_lat
  have h2K_eq : 2 * 2 ^ (K - 1) = 2 ^ K := by
    conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    ring
  have hk : 2 ^ K ≤ 2 * 2 ^ (K - 1) := by omega
  have hgap := wilson_multiscale_dyadic_to_coarse_gap_closure E hk m hm0 hm_le hm_anti G hG
    f h_K r hr0 hr1 hf hh_K hC₀ hη₀ hq0 hq1 hC_term hC_tot_pos hHard hBad hTerm
  have hlin := doobDissip_eigen_le_mul_one E (2 * 2 ^ (K - 1)) f r hr0 hr1 hf
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hcast : ((2 * 2 ^ (K - 1) : ℕ) : ℝ) = (2 : ℝ) ^ K := by
    rw [h2K_eq]; norm_cast
  rw [hcast] at hlin
  have hcoerc1 : γ_lat * centeredVar (groundStateMeasure E) (fun U => f U) ≤ doobDissip E 1 f := by
    dsimp only [γ_lat]
    have hcomb : γ_phys * centeredVar (groundStateMeasure E) (fun U => f U) ≤
        (2 : ℝ) ^ K * doobDissip E 1 f := hgap.trans hlin
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr h2K_pos.le)
    have hrewL : ((2 : ℝ) ^ K)⁻¹ * (γ_phys * centeredVar (groundStateMeasure E) (fun U => f U)) =
        γ_phys * ((2 : ℝ) ^ K)⁻¹ * centeredVar (groundStateMeasure E) (fun U => f U) := by ring
    have hrewR : ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ K * doobDissip E 1 f) = doobDissip E 1 f := by
      field_simp [h2K_pos.ne']
    linarith
  exact eigenval_le_exp_neg_of_coercivity E f hf hmean hvar_pos hcoerc1

/-- **Unitary Transfer to `transferOpNorm E` on `L²(sliceHaar (spatialTorus3D L))` (Gap 2 → Gap 3):**
    If `doobMarkovOp E` contracts centered observables by `1 - γ_lat` (`0 ≤ γ_lat ≤ 1`), then
    `transferOpNorm E` contracts `φ = E.ψ0 * h` (orthogonal to `E.ψ0`) by `Real.exp (-γ_lat)` in
    `L²(sliceHaar (spatialTorus3D L))`. -/
theorem transferOpNorm_contraction_of_coercivity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {γ_lat : ℝ} (hcontr : l2Norm (groundStateMeasure E) (doobMarkovOp E h) ≤
      (1 - γ_lat) * l2Norm (groundStateMeasure E) h) :
    l2Norm (sliceHaar (spatialTorus3D L)) (transferOpNorm E (E.ψ0 * h)) ≤
      Real.exp (-γ_lat) * l2Norm (sliceHaar (spatialTorus3D L)) (E.ψ0 * h) := by
  rw [doobUnitary_intertwines E h, doobUnitary_norm E (doobMarkovOp E h), doobUnitary_norm E h]
  have hexp : 1 - γ_lat ≤ Real.exp (-γ_lat) := by
    have h1 := Real.add_one_le_exp (-γ_lat)
    linarith
  exact hcontr.trans (mul_le_mul_of_nonneg_right hexp (l2Norm_nonneg _ _))

end DyadicCoercivity

-- ============================================================================
-- Section 2: Spectral-Band Projection Theorem & Low-Energy `hov` Escape
-- ============================================================================

section SpectralBandProjection

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Exact Pythagorean norm splitting for `L²(π)`-orthogonal observables. -/
theorem l2NormSq_add_of_ortho (E : PrincipalEigenpair (spatialTorus3D L) β)
    (a b : BoundedMeasurableObs Cfg)
    (hortho : l2Inner (groundStateMeasure E) a b = 0) :
    l2NormSq (groundStateMeasure E) (a + b) =
      l2NormSq (groundStateMeasure E) a + l2NormSq (groundStateMeasure E) b := by
  let π := groundStateMeasure E
  unfold l2NormSq
  have hpt : (fun U => (a + b) U ^ 2) =
      fun U => ((a U) ^ 2 + (b U) ^ 2) + 2 * (a * b) U := by
    ext U; change (a U + b U) ^ 2 = ((a U) ^ 2 + (b U) ^ 2) + 2 * (a U * b U); ring
  have ha2 : Integrable (fun U => (a U) ^ 2) π := (memLp_boundedObs (μ := π) a).integrable_sq
  have hb2 : Integrable (fun U => (b U) ^ 2) π := (memLp_boundedObs (μ := π) b).integrable_sq
  have ha2b2 : Integrable (fun U => (a U) ^ 2 + (b U) ^ 2) π := ha2.add hb2
  have hab : Integrable (fun U => 2 * (a * b) U) π := ((a * b).integrable π).const_mul 2
  rw [hpt, integral_add ha2b2 hab, integral_add ha2 hb2, integral_const_mul]
  change (∫ U, (a U) ^ 2 ∂π) + (∫ U, (b U) ^ 2 ∂π) + 2 * l2Inner π a b = _
  rw [hortho, mul_zero, add_zero]

/-- Exact Pythagorean dissipation splitting for `P^[k]`-orthogonal observables. -/
theorem doobDissip_add_of_ortho (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs Cfg)
    (hortho : l2Inner (groundStateMeasure E) a b = 0)
    (hPortho : l2Inner (groundStateMeasure E) a ((doobMarkovOp E)^[k] b) = 0) :
    doobDissip E k (a + b) = doobDissip E k a + doobDissip E k b := by
  let π := groundStateMeasure E
  let Pa := (doobMarkovOp E)^[k] a
  let Pb := (doobMarkovOp E)^[k] b
  have hPba : l2Inner π b Pa = 0 := by
    change l2Inner π b ((doobMarkovOp E)^[k] a) = 0
    rw [doobMarkovOp_iterate_selfAdjoint E k, l2Inner_comm]
    exact hPortho
  have h1 : doobDissip E k (a + b) = ∫ U, ((a + b) * ((a + b) - (Pa + Pb))) U ∂π := by
    unfold doobDissip l2Inner
    rw [doobMarkovOp_iterate_add E k a b]; rfl
  rw [h1]
  have hpt : (fun U => ((a + b) * ((a + b) - (Pa + Pb))) U) =
      fun U => (((a * (a - Pa)) U + (b * (b - Pb)) U) + (2 * (a * b) U)) -
        ((a * Pb) U + (b * Pa) U) := by
    ext U
    change (a U + b U) * ((a U + b U) - (Pa U + Pb U)) =
      ((a U * (a U - Pa U) + b U * (b U - Pb U)) + 2 * (a U * b U)) -
        (a U * Pb U + b U * Pa U)
    ring
  have hiA : Integrable (fun U => (a * (a - Pa)) U) π := (a * (a - Pa)).integrable π
  have hiB : Integrable (fun U => (b * (b - Pb)) U) π := (b * (b - Pb)).integrable π
  have hiAB_sum : Integrable (fun U => (a * (a - Pa)) U + (b * (b - Pb)) U) π := hiA.add hiB
  have hiAB : Integrable (fun U => 2 * (a * b) U) π := ((a * b).integrable π).const_mul 2
  have hiLHS : Integrable (fun U => ((a * (a - Pa)) U + (b * (b - Pb)) U) + 2 * (a * b) U) π :=
    hiAB_sum.add hiAB
  have hiAPb : Integrable (fun U => (a * Pb) U) π := (a * Pb).integrable π
  have hiBPa : Integrable (fun U => (b * Pa) U) π := (b * Pa).integrable π
  have hiRHS : Integrable (fun U => (a * Pb) U + (b * Pa) U) π := hiAPb.add hiBPa
  rw [hpt, integral_sub hiLHS hiRHS, integral_add hiAB_sum hiAB, integral_add hiA hiB,
    integral_add hiAPb hiBPa, integral_const_mul]
  change (doobDissip E k a + doobDissip E k b + 2 * l2Inner π a b) -
    (l2Inner π a Pb + l2Inner π b Pa) = _
  rw [hortho, hPortho, hPba]
  ring

/-- **Spectral-Band Projection Coercivity Theorem:**
    If an observable decomposes `f = f_lo + f_hi` into `L²(π)`- and `P^[k]`-orthogonal low- and
    high-energy parts, where:
    - `f_hi` unconditionally satisfies `Λ * l2NormSq π f_hi ≤ doobDissip E k f_hi` (`0 < Λ`), and
    - `f_lo` satisfies low-energy multiscale coercivity `l2NormSq π f_lo ≤ C_lo * doobDissip E k f_lo`,
    then `f` satisfies the global coercivity inequality:
    `l2NormSq π (f_lo + f_hi) ≤ max (1 / Λ) C_lo * doobDissip E k (f_lo + f_hi)`. -/
theorem spectral_band_coercivity_split (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f_lo f_hi : BoundedMeasurableObs Cfg)
    (hortho : l2Inner (groundStateMeasure E) f_lo f_hi = 0)
    (hPortho : l2Inner (groundStateMeasure E) f_lo ((doobMarkovOp E)^[k] f_hi) = 0)
    {Λ C_lo : ℝ} (hΛ : 0 < Λ)
    (hhi : Λ * l2NormSq (groundStateMeasure E) f_hi ≤ doobDissip E k f_hi)
    (hlo : l2NormSq (groundStateMeasure E) f_lo ≤ C_lo * doobDissip E k f_lo) :
    l2NormSq (groundStateMeasure E) (f_lo + f_hi) ≤
      max (1 / Λ) C_lo * doobDissip E k (f_lo + f_hi) := by
  rw [l2NormSq_add_of_ortho E f_lo f_hi hortho, doobDissip_add_of_ortho E k f_lo f_hi hortho hPortho]
  have hhi_inv : l2NormSq (groundStateMeasure E) f_hi ≤ (1 / Λ) * doobDissip E k f_hi := by
    rw [one_div_mul_eq_div, le_div_iff₀ hΛ]
    linarith
  have hd_lo : 0 ≤ doobDissip E k f_lo := doobDissip_nonneg E k f_lo
  have hd_hi : 0 ≤ doobDissip E k f_hi := doobDissip_nonneg E k f_hi
  have h1 : l2NormSq (groundStateMeasure E) f_lo ≤ max (1 / Λ) C_lo * doobDissip E k f_lo :=
    hlo.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd_lo)
  have h2 : l2NormSq (groundStateMeasure E) f_hi ≤ max (1 / Λ) C_lo * doobDissip E k f_hi :=
    hhi_inv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_hi)
  linarith

-- ---- Explicit Finite-Eigenbasis Spectral-Band Projection on `doobMarkovOp E` ----

/-- Helper: `l2Inner` is linear in the right argument on `Finset.sum`. -/
lemma l2Inner_sum_right {ι : Type*} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : Finset ι) (a : BoundedMeasurableObs Cfg) (b : ι → BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) a (∑ i ∈ s, b i) =
      ∑ i ∈ s, l2Inner (groundStateMeasure E) a (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold l2Inner
      simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      let π := groundStateMeasure E
      unfold l2Inner
      have hpt : (fun U => a U * (b i + ∑ j ∈ s, b j) U) =
          fun U => (a * b i) U + (a * ∑ j ∈ s, b j) U := by
        ext U
        change a U * (b i U + (∑ j ∈ s, b j) U) = a U * b i U + a U * (∑ j ∈ s, b j) U
        ring
      rw [hpt, integral_add ((a * b i).integrable π) ((a * ∑ j ∈ s, b j).integrable π)]
      rfl

/-- Helper: `l2Inner` is linear in the left argument on `Finset.sum`. -/
lemma l2Inner_sum_left {ι : Type*} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (s : Finset ι) (a : ι → BoundedMeasurableObs Cfg) (b : BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) (∑ i ∈ s, a i) b =
      ∑ i ∈ s, l2Inner (groundStateMeasure E) (a i) b := by
  rw [l2Inner_comm, l2Inner_sum_right]
  exact Finset.sum_congr rfl fun i _ => l2Inner_comm _ _ _

lemma l2Inner_smul_left (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (a b : BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) (c • a) b = c * l2Inner (groundStateMeasure E) a b := by
  unfold l2Inner
  have hpt : (fun U => (c • a) U * b U) = fun U => c * (a U * b U) := by
    ext U; change (c * a U) * b U = c * (a U * b U); ring
  rw [hpt, integral_const_mul]

lemma l2Inner_smul_right (E : PrincipalEigenpair (spatialTorus3D L) β)
    (c : ℝ) (a b : BoundedMeasurableObs Cfg) :
    l2Inner (groundStateMeasure E) a (c • b) = c * l2Inner (groundStateMeasure E) a b := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

lemma doobMarkovOp_iterate_zero_obs (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ) :
    (doobMarkovOp E)^[k] (0 : BoundedMeasurableObs Cfg) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext U
      rw [doobMarkovOp_apply]
      change (E.r0 * E.ψ0 U)⁻¹ *
          ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * 0) V
            ∂(sliceHaar (spatialTorus3D L)) = 0
      have h0 : (fun V => wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * 0) V) =
          fun _ => (0 : ℝ) := by
        ext V; change _ * (E.ψ0 V * 0) = 0; ring
      rw [h0, integral_zero, mul_zero]

lemma doobMarkovOp_iterate_sum {ι : Type*} (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (s : Finset ι) (b : ι → BoundedMeasurableObs Cfg) :
    (doobMarkovOp E)^[k] (∑ i ∈ s, b i) = ∑ i ∈ s, (doobMarkovOp E)^[k] (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, doobMarkovOp_iterate_zero_obs]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, doobMarkovOp_iterate_add, ih]

lemma doobMarkovOp_iterate_smul (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (c : ℝ) (a : BoundedMeasurableObs Cfg) :
    (doobMarkovOp E)^[k] (c • a) = c • (doobMarkovOp E)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- Low-energy spectral-band projection of `∑ i, a i • e i` onto `{i | 1/2 ≤ (r i)^(2^K)}`. -/
def lowBandPart {M : ℕ} (K : ℕ)
    (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ) : BoundedMeasurableObs Cfg :=
  ∑ i : Fin M, if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then a i • e i else 0

/-- High-energy spectral-band projection of `∑ i, a i • e i` onto `{i | (r i)^(2^K) < 1/2}`. -/
def highBandPart {M : ℕ} (K : ℕ)
    (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ) : BoundedMeasurableObs Cfg :=
  ∑ i : Fin M, if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then 0 else a i • e i

/-- Exact spectral-band sum identity: `∑ i, a i • e i = lowBandPart + highBandPart`. -/
theorem sum_eq_lowBandPart_add_highBandPart {M : ℕ} (K : ℕ)
    (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ) :
    (∑ i : Fin M, a i • e i) = lowBandPart K e r a + highBandPart K e r a := by
  unfold lowBandPart highBandPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Exact `L²(π)` norm evaluation of an orthogonal eigenbasis expansion. -/
lemma l2NormSq_eigenSum_eq {M : ℕ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (e : Fin M → BoundedMeasurableObs Cfg) (c : Fin M → ℝ)
    (hortho : ∀ i j : Fin M, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0) :
    l2NormSq (groundStateMeasure E) (∑ i : Fin M, c i • e i) =
      ∑ i : Fin M, (c i) ^ 2 * l2NormSq (groundStateMeasure E) (e i) := by
  let π := groundStateMeasure E
  have hnorm_inner : l2NormSq π (∑ i : Fin M, c i • e i) =
      l2Inner π (∑ i : Fin M, c i • e i) (∑ j : Fin M, c j • e j) := by
    unfold l2NormSq l2Inner
    refine integral_congr_ae (Eventually.of_forall fun U => by ring)
  rw [hnorm_inner, l2Inner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [l2Inner_sum_right, Finset.sum_eq_single i]
  · rw [l2Inner_smul_left, l2Inner_smul_right]
    have hsq : l2Inner π (e i) (e i) = l2NormSq π (e i) := by
      unfold l2Inner l2NormSq
      refine integral_congr_ae (Eventually.of_forall fun U => by ring)
    rw [hsq]; ring
  · intro j _ hji
    rw [l2Inner_smul_left, l2Inner_smul_right, hortho i j hji.symm, mul_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact `doobDissip E k` evaluation on an orthogonal eigenbasis expansion. -/
lemma doobDissip_eigenSum_eq {M : ℕ} (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (e : Fin M → BoundedMeasurableObs Cfg) (r c : Fin M → ℝ)
    (heig : ∀ i : Fin M, ∀ U, doobMarkovOp E (e i) U = r i * e i U)
    (hortho : ∀ i j : Fin M, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0) :
    doobDissip E k (∑ i : Fin M, c i • e i) =
      ∑ i : Fin M, (1 - (r i) ^ k) * ((c i) ^ 2 * l2NormSq (groundStateMeasure E) (e i)) := by
  let π := groundStateMeasure E
  have hPsum : (doobMarkovOp E)^[k] (∑ i : Fin M, c i • e i) =
      ∑ i : Fin M, (c i * (r i) ^ k) • e i := by
    rw [doobMarkovOp_iterate_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [doobMarkovOp_iterate_smul]
    ext U
    change c i * ((doobMarkovOp E)^[k] (e i)) U = (c i * (r i) ^ k) * e i U
    rw [doobMarkovOp_iterate_eigen E (e i) (r i) (heig i) k U]
    ring
  have hdiss_eq : doobDissip E k (∑ i : Fin M, c i • e i) =
      l2NormSq π (∑ i : Fin M, c i • e i) -
        l2Inner π (∑ i : Fin M, c i • e i) ((doobMarkovOp E)^[k] (∑ i : Fin M, c i • e i)) := by
    let g := ∑ i : Fin M, c i • e i
    unfold doobDissip l2Inner l2NormSq
    have hpt : (fun U => g U * (g - (doobMarkovOp E)^[k] g) U) =
        fun U => (g U) ^ 2 - (g * (doobMarkovOp E)^[k] g) U := by
      ext U; change g U * (g U - _) = (g U) ^ 2 - g U * _; ring
    rw [hpt, integral_sub ((memLp_boundedObs (μ := π) g).integrable_sq)
      ((g * (doobMarkovOp E)^[k] g).integrable π)]
    rfl
  rw [hdiss_eq, l2NormSq_eigenSum_eq E e c hortho, hPsum, l2Inner_sum_left]
  have hinner_eq : (∑ i : Fin M, l2Inner π (c i • e i) (∑ j : Fin M, (c j * (r j) ^ k) • e j)) =
      ∑ i : Fin M, (r i) ^ k * ((c i) ^ 2 * l2NormSq π (e i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [l2Inner_sum_right, Finset.sum_eq_single i]
    · rw [l2Inner_smul_left, l2Inner_smul_right]
      have hsq : l2Inner π (e i) (e i) = l2NormSq π (e i) := by
        unfold l2Inner l2NormSq
        refine integral_congr_ae (Eventually.of_forall fun U => by ring)
      rw [hsq]; ring
    · intro j _ hji
      rw [l2Inner_smul_left, l2Inner_smul_right, hortho i j hji.symm, mul_zero, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hinner_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact `L²(π)` and `P^[k]` orthogonality between `lowBandPart` and `highBandPart`. -/
theorem lowBandPart_highBandPart_ortho {M : ℕ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (K k : ℕ) (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ)
    (heig : ∀ i : Fin M, ∀ U, doobMarkovOp E (e i) U = r i * e i U)
    (hortho : ∀ i j : Fin M, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0) :
    l2Inner (groundStateMeasure E) (lowBandPart K e r a) (highBandPart K e r a) = 0 ∧
      l2Inner (groundStateMeasure E) (lowBandPart K e r a)
        ((doobMarkovOp E)^[k] (highBandPart K e r a)) = 0 := by
  let cLo : Fin M → ℝ := fun i => if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then a i else 0
  let cHi : Fin M → ℝ := fun i => if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then 0 else a i
  have hLo : lowBandPart K e r a = ∑ i : Fin M, cLo i • e i := by
    unfold lowBandPart; refine Finset.sum_congr rfl fun i _ => by dsimp only [cLo]; split_ifs <;> simp
  have hHi : highBandPart K e r a = ∑ i : Fin M, cHi i • e i := by
    unfold highBandPart; refine Finset.sum_congr rfl fun i _ => by dsimp only [cHi]; split_ifs <;> simp
  have hPHi : (doobMarkovOp E)^[k] (highBandPart K e r a) =
      ∑ i : Fin M, (cHi i * (r i) ^ k) • e i := by
    rw [hHi, doobMarkovOp_iterate_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [doobMarkovOp_iterate_smul]
    ext U
    change cHi i * ((doobMarkovOp E)^[k] (e i)) U = (cHi i * (r i) ^ k) * e i U
    rw [doobMarkovOp_iterate_eigen E (e i) (r i) (heig i) k U]; ring
  have hdisj : ∀ i : Fin M, cLo i * cHi i = 0 := fun i => by
    dsimp only [cLo, cHi]; split_ifs <;> ring
  constructor
  · rw [hLo, hHi, l2Inner_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [l2Inner_sum_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [l2Inner_smul_left, l2Inner_smul_right]
      have h0 : cLo i * (cHi i * l2Inner (groundStateMeasure E) (e i) (e i)) =
          (cLo i * cHi i) * l2Inner (groundStateMeasure E) (e i) (e i) := by ring
      rw [h0, hdisj i, zero_mul]
    · rw [l2Inner_smul_left, l2Inner_smul_right, hortho i j hij, mul_zero, mul_zero]
  · rw [hLo, hPHi, l2Inner_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [l2Inner_sum_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [l2Inner_smul_left, l2Inner_smul_right]
      have h0 : cLo i * (cHi i * (r i) ^ k * l2Inner (groundStateMeasure E) (e i) (e i)) =
          (cLo i * cHi i) * ((r i) ^ k * l2Inner (groundStateMeasure E) (e i) (e i)) := by ring
      rw [h0, hdisj i, zero_mul]
    · rw [l2Inner_smul_left, l2Inner_smul_right, hortho i j hij, mul_zero, mul_zero]

/-- **Unconditional High-Energy Spectral-Band Gap (`Λ = 1 / 2` for `k_phys ≥ 2 ^ K`):**
    The high-energy projection `highBandPart K e r a` unconditionally satisfies
    `(1 / 2) * l2NormSq π f_hi ≤ doobDissip E k_phys f_hi` for all `k_phys ≥ 2 ^ K`. -/
theorem highBandPart_doobDissip_ge_half {M : ℕ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    {K k_phys : ℕ} (hk : 2 ^ K ≤ k_phys)
    (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (heig : ∀ i : Fin M, ∀ U, doobMarkovOp E (e i) U = r i * e i U)
    (hortho : ∀ i j : Fin M, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0) :
    (1 / 2 : ℝ) * l2NormSq (groundStateMeasure E) (highBandPart K e r a) ≤
      doobDissip E k_phys (highBandPart K e r a) := by
  let cHi : Fin M → ℝ := fun i => if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then 0 else a i
  have hHi : highBandPart K e r a = ∑ i : Fin M, cHi i • e i := by
    unfold highBandPart; refine Finset.sum_congr rfl fun i _ => by dsimp only [cHi]; split_ifs <;> simp
  rw [hHi, l2NormSq_eigenSum_eq E e cHi hortho, doobDissip_eigenSum_eq E k_phys e r cHi heig hortho,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hlow : (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K)
  · dsimp only [cHi]; rw [if_pos hlow]; simp
  · have hlt : (r i) ^ (2 ^ K) < 1 / 2 := not_le.mp hlow
    have hpow : (r i) ^ k_phys ≤ (r i) ^ (2 ^ K) := pow_le_pow_of_le_one (hr0 i) (hr1 i) hk
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (r i) ^ k_phys := by linarith
    have hnn : 0 ≤ (cHi i) ^ 2 * l2NormSq (groundStateMeasure E) (e i) :=
      mul_nonneg (sq_nonneg _) (l2NormSq_nonneg _ _)
    exact mul_le_mul_of_nonneg_right hhalf hnn

/-- **Low-Energy Spectral Subspace Zero-Log-Loss Dyadic Compression:**
    Extends `SU2MultiscaleEigenDyadicCompression.sum_doobDissip_eigen_dyadic_le` from a single
    eigenfunction to the ENTIRE low-energy spectral subspace `lowBandPart K e r a`:
    `∑ j : Fin K, doobDissip E (2 ^ j) f_lo ≤ 2 * doobDissip E k_phys f_lo` (`2 ^ K ≤ k_phys`). -/
theorem lowBandPart_sum_doobDissip_dyadic_le {M : ℕ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    {K k_phys : ℕ} (hk : 2 ^ K ≤ k_phys)
    (e : Fin M → BoundedMeasurableObs Cfg) (r a : Fin M → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (heig : ∀ i : Fin M, ∀ U, doobMarkovOp E (e i) U = r i * e i U)
    (hortho : ∀ i j : Fin M, i ≠ j → l2Inner (groundStateMeasure E) (e i) (e j) = 0) :
    ∑ j : Fin K, doobDissip E (2 ^ (j : ℕ)) (lowBandPart K e r a) ≤
      2 * doobDissip E k_phys (lowBandPart K e r a) := by
  let cLo : Fin M → ℝ := fun i => if (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K) then a i else 0
  have hLo : lowBandPart K e r a = ∑ i : Fin M, cLo i • e i := by
    unfold lowBandPart; refine Finset.sum_congr rfl fun i _ => by dsimp only [cLo]; split_ifs <;> simp
  rw [hLo, doobDissip_eigenSum_eq E k_phys e r cLo heig hortho, Finset.mul_sum]
  have hrew : ∑ j : Fin K, doobDissip E (2 ^ (j : ℕ)) (∑ i : Fin M, cLo i • e i) =
      ∑ i : Fin M,
        (∑ j : Fin K, (1 - (r i) ^ (2 ^ (j : ℕ)))) *
          ((cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i)) := by
    have h1 : ∀ j : Fin K, doobDissip E (2 ^ (j : ℕ)) (∑ i : Fin M, cLo i • e i) =
        ∑ i : Fin M, (1 - (r i) ^ (2 ^ (j : ℕ))) *
          ((cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i)) := fun j =>
      doobDissip_eigenSum_eq E (2 ^ (j : ℕ)) e r cLo heig hortho
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  rw [hrew]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hlow : (1 / 2 : ℝ) ≤ (r i) ^ (2 ^ K)
  · have hdyad := sum_one_sub_pow_two_pow_le_two (hr0 i) (hr1 i) hlow
    have hpow : (r i) ^ k_phys ≤ (r i) ^ (2 ^ K) := pow_le_pow_of_le_one (hr0 i) (hr1 i) hk
    have hscal : ∑ j : Fin K, (1 - (r i) ^ (2 ^ (j : ℕ))) ≤ 2 * (1 - (r i) ^ k_phys) := by linarith
    have hnn : 0 ≤ (cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i) :=
      mul_nonneg (sq_nonneg _) (l2NormSq_nonneg _ _)
    calc (∑ j : Fin K, (1 - (r i) ^ (2 ^ (j : ℕ)))) *
            ((cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i))
        ≤ (2 * (1 - (r i) ^ k_phys)) *
            ((cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i)) :=
          mul_le_mul_of_nonneg_right hscal hnn
      _ = 2 * ((1 - (r i) ^ k_phys) *
            ((cLo i) ^ 2 * l2NormSq (groundStateMeasure E) (e i))) := by ring
  · dsimp only [cLo]; rw [if_neg hlow]; simp

/-- **Low-Energy `hov` Escape Wired into Local Additive Block Absorption (Zero `L³` Volume Loss):**
    Bypasses `SU2CellFiltrationRefinementAudit.hov_refuted_unrestricted_beta_zero` in the
    low-energy spectral window `1 / 2 ≤ ∏ c, lam c`: `sum_one_sub_le_two_one_sub_prod` supplies
    the universal `N`-independent overlap constant `M_ov = 2`, closing
    `SU2LocalAdditiveBlockAbsorption.local_additive_block_absorption` with ZERO `L³` blowup. -/
theorem lowEnergy_hov_escape_block_absorption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ}
    (m : Fin (N + 1) → MeasurableSpace Ω)
    (hm_le : ∀ i, m i ≤ mΩ)
    (hm_mono : ∀ c : Fin N, m c.castSucc ≤ m c.succ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (E_c lam : Fin N → ℝ) {E_norm E_global κ_good_inv ρ_cell p_enter : ℝ}
    (hκ0 : 0 ≤ κ_good_inv) (hρ1 : ρ_cell < 1) (hp0 : 0 ≤ p_enter) (hEn0 : 0 ≤ E_norm)
    (hlam0 : ∀ c, 0 ≤ lam c) (hlam1 : ∀ c, lam c ≤ 1)
    (hlow_prod : (1 / 2 : ℝ) ≤ ∏ c : Fin N, lam c)
    (hEc_le : ∀ c : Fin N, E_c c ≤ (1 - lam c) * E_norm)
    (hglob_ge : (1 - ∏ c : Fin N, lam c) * E_norm ≤ E_global)
    (hcell : ∀ c : Fin N,
      ∫ ω, (μ[f | m c.succ] ω - μ[f | m c.castSucc] ω) ^ 2 ∂μ ≤
        (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_c c) :
    ∫ ω, (μ[f | m (Fin.last N)] ω - μ[f | m 0] ω) ^ 2 ∂μ ≤
      2 * (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_global := by
  have hov : ∑ c : Fin N, E_c c ≤ 2 * E_global := by
    have hesc := sum_one_sub_le_two_one_sub_prod lam hlam0 hlam1 hlow_prod
    calc ∑ c : Fin N, E_c c
        ≤ ∑ c : Fin N, (1 - lam c) * E_norm := Finset.sum_le_sum fun c _ => hEc_le c
      _ = (∑ c : Fin N, (1 - lam c)) * E_norm := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (1 - ∏ c : Fin N, lam c)) * E_norm := mul_le_mul_of_nonneg_right hesc hEn0
      _ = 2 * ((1 - ∏ c : Fin N, lam c) * E_norm) := by ring
      _ ≤ 2 * E_global := by linarith
  exact local_additive_block_absorption μ m hm_le hm_mono hf E_c hκ0 hρ1 hp0 hcell hov

end SpectralBandProjection

-- ============================================================================
-- Section 3: Exact Two-Anchor Conditional-Mean Variance Decomposition on the
--            Actual Three-Slice and Two-Slice 4D `SU(2)` Wilson Laws
-- ============================================================================

section TwoAnchorDecomposition

/-- **Exact Law of Total Variance via Conditional Expectation:**
    For any probability measure `μ`, sub-σ-algebra `m ≤ mΩ`, and `f ∈ L²(μ)`:
    `Var(f) = E[(f - E[f | m])²] + Var(E[f | m])`. -/
theorem law_of_total_variance_condExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    centeredVar μ f =
      (∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ) + centeredVar μ (μ[f | m]) := by
  have h2 := twoStep_condExp_pythagoras (μ := μ) hm le_rfl hf (∫ ω, f ω ∂μ)
  have htop_ae : μ[f | mΩ] =ᵐ[μ] f := by
    have hsm := hf.aestronglyMeasurable
    have hmk : μ[hsm.mk f | mΩ] = hsm.mk f :=
      condExp_of_stronglyMeasurable le_rfl hsm.stronglyMeasurable_mk
        ((hf.integrable one_le_two).congr hsm.ae_eq_mk)
    exact (condExp_congr_ae hsm.ae_eq_mk).trans (by rw [hmk]; exact hsm.ae_eq_mk.symm)
  have hL : ∫ ω, (μ[f | mΩ] ω - ∫ x, f x ∂μ) ^ 2 ∂μ = centeredVar μ f := by
    unfold centeredVar
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with ω hω
    rw [hω]
  have hR1 : ∫ ω, (μ[f | mΩ] ω - μ[f | m] ω) ^ 2 ∂μ = ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with ω hω
    rw [hω]
  have hmean : ∫ ω, μ[f | m] ω ∂μ = ∫ ω, f ω ∂μ := integral_condExp hm
  have hR2 : ∫ ω, (μ[f | m] ω - ∫ x, f x ∂μ) ^ 2 ∂μ = centeredVar μ (μ[f | m]) := by
    unfold centeredVar; rw [hmean]
  rw [hL, hR1, hR2] at h2
  exact h2

/-- **Exact Block-Conditioned Two-Anchor Variance Decomposition:**
    For any probability measure `μ`, coarse block σ-algebra `m_B`, and two-anchor + block
    σ-algebra `m_anchorB` with `m_B ≤ m_anchorB ≤ mΩ`, and any `f ∈ L²(μ)`:
    ```
    E[(f - E[f | m_B])²] = E[(f - E[f | m_anchorB])²] + E[(E[f | m_anchorB] - E[f | m_B])²]
    ```
    Decomposes the single-scale block fluctuation variance into the **inner pinned residual**
    `E[Var(f | U_-, U_+, B)]` plus the **two-anchor conditional-mean variance**
    `E[Var(E[f | U_-, U_+, B] | B)]`. -/
theorem two_anchor_block_variance_decomposition {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_B m_anchorB : MeasurableSpace Ω} (hB_le : m_B ≤ m_anchorB) (hanc_le : m_anchorB ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (f ω - μ[f | m_B] ω) ^ 2 ∂μ =
      (∫ ω, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ) +
        ∫ ω, (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2 ∂μ := by
  have h3 := threeLevel_condExp_pythagoras (μ := μ) hB_le hanc_le le_rfl hf
  have htop_ae : μ[f | mΩ] =ᵐ[μ] f := by
    have hsm := hf.aestronglyMeasurable
    have hmk : μ[hsm.mk f | mΩ] = hsm.mk f :=
      condExp_of_stronglyMeasurable le_rfl hsm.stronglyMeasurable_mk
        ((hf.integrable one_le_two).congr hsm.ae_eq_mk)
    exact (condExp_congr_ae hsm.ae_eq_mk).trans (by rw [hmk]; exact hsm.ae_eq_mk.symm)
  have hL : ∫ ω, (μ[f | mΩ] ω - μ[f | m_B] ω) ^ 2 ∂μ = ∫ ω, (f ω - μ[f | m_B] ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [htop_ae] with ω hω; rw [hω]
  have hR1 : ∫ ω, (μ[f | mΩ] ω - μ[f | m_anchorB] ω) ^ 2 ∂μ =
      ∫ ω, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_; filter_upwards [htop_ae] with ω hω; rw [hω]
  rw [hL, hR1] at h3
  exact h3

/-- **Single-Scale Coercivity Closure from Inner Pinned Residual + `O(a)` Anchor Covariance
    (Zero Geodesic-Convexity Assumption):**
    Given `m_B ≤ m_anchorB ≤ mΩ`, if:
    1. Inner pinned residual satisfies `E[(f - E[f | m_anchorB])²] ≤ C_pin * E_dir`, and
    2. Two-anchor conditional-mean variance satisfies the `O(a)` anchor-covariance bound
       `E[(E[f | m_anchorB] - E[f | m_B])²] ≤ C_anc * E_dir + ε_anc * Var(f)`,
    then the single-scale block fluctuation variance satisfies:
    `E[(f - E[f | m_B])²] ≤ (C_pin + C_anc) * E_dir + ε_anc * Var(f)`. -/
theorem single_scale_coercivity_from_pinned_and_anchor_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_B m_anchorB : MeasurableSpace Ω} (hB_le : m_B ≤ m_anchorB) (hanc_le : m_anchorB ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) {E_dir C_pin C_anc ε_anc : ℝ}
    (h_pin : ∫ ω, (f ω - μ[f | m_anchorB] ω) ^ 2 ∂μ ≤ C_pin * E_dir)
    (h_anc : ∫ ω, (μ[f | m_anchorB] ω - μ[f | m_B] ω) ^ 2 ∂μ ≤
      C_anc * E_dir + ε_anc * centeredVar μ f) :
    ∫ ω, (f ω - μ[f | m_B] ω) ^ 2 ∂μ ≤
      (C_pin + C_anc) * E_dir + ε_anc * centeredVar μ f := by
  rw [two_anchor_block_variance_decomposition μ hB_le hanc_le hf]
  linarith

-- ---- Literal Instantiation on Actual Three-Slice & Two-Slice 4D `SU(2)` Wilson Laws ----

/-- Interior-slice observable lift `f(U₀)` on the three-slice space `((U_-, U₀), U_+)`. -/
def liftMidSlice {S : SpatialSlice}
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    (SpatialConfig S × SpatialConfig S) × SpatialConfig S → ℝ :=
  fun p => f p.1.2

lemma memLp_liftMidSlice {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    MemLp (liftMidSlice f) 2 (threeSliceLaw E) := by
  rcases f.bounded' with ⟨C, hC⟩
  have hm : AEStronglyMeasurable (liftMidSlice f) (threeSliceLaw E) :=
    (f.measurable'.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
  exact MemLp.of_bound hm C (Eventually.of_forall fun p =>
    (Real.norm_eq_abs _).trans_le (hC p.1.2))

/-- The middle-slice expectation under `threeSliceLaw E` equals the stationary vacuum
    expectation under `groundStateMeasure E`. -/
theorem wilson_threeSlice_midSlice_integral {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    ∫ p, liftMidSlice f p ∂(threeSliceLaw E) = ∫ U, f U ∂(groundStateMeasure E) := by
  have hchain := integral_threeSliceLaw_chain E 1 f 1
  have hL : (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S =>
      (1 : BoundedMeasurableObs (SpatialConfig S)) p.1.1 * f p.1.2 *
        (1 : BoundedMeasurableObs (SpatialConfig S)) p.2) = liftMidSlice f := by
    ext p; change 1 * f p.1.2 * 1 = f p.1.2; ring
  rw [hL, doobMarkovOp_one, mul_one_obs] at hchain
  have hR : (fun U : SpatialConfig S =>
      (1 : BoundedMeasurableObs (SpatialConfig S)) U * doobMarkovOp E f U) =
      fun U => doobMarkovOp E f U := by
    ext U; change 1 * doobMarkovOp E f U = doobMarkovOp E f U; ring
  rw [hR, integral_doobMarkovOp] at hchain
  exact hchain

/-- The middle-slice variance under `threeSliceLaw E` equals the exact vacuum variance
    `centeredVar (groundStateMeasure E) f`. -/
theorem wilson_threeSlice_midSlice_centeredVar {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    centeredVar (threeSliceLaw E) (liftMidSlice f) =
      centeredVar (groundStateMeasure E) (fun U => f U) := by
  let μ_f := ∫ U, f U ∂(groundStateMeasure E)
  let g : BoundedMeasurableObs (SpatialConfig S) :=
    (f - μ_f • (1 : BoundedMeasurableObs (SpatialConfig S))) *
      (f - μ_f • (1 : BoundedMeasurableObs (SpatialConfig S)))
  have hmean := wilson_threeSlice_midSlice_integral E f
  have hg := wilson_threeSlice_midSlice_integral E g
  unfold centeredVar
  rw [hmean]
  have hptL : (fun p => (liftMidSlice f p - μ_f) ^ 2) = liftMidSlice g := by
    ext p; change (f p.1.2 - μ_f) ^ 2 = (f p.1.2 - μ_f * 1) * (f p.1.2 - μ_f * 1); ring
  have hptR : (fun U => (f U - μ_f) ^ 2) = fun U => g U := by
    ext U; change (f U - μ_f) ^ 2 = (f U - μ_f * 1) * (f U - μ_f * 1); ring
  rw [hptL, hptR]
  exact hg

/-- Two-anchor + coarse-block σ-algebra `σ(U_-, U_+, B)` on the three-slice Wilson space
    `((U_-, U₀), U_+)`. -/
@[implicit_reducible]
def threeSliceAnchorBlockSigma {S : SpatialSlice} {β_B : Type*} [MeasurableSpace β_B]
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) :
    MeasurableSpace ((SpatialConfig S × SpatialConfig S) × SpatialConfig S) :=
  MeasurableSpace.comap (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S => p.1.1)
      inferInstance ⊔
    MeasurableSpace.comap (fun p : (SpatialConfig S × SpatialConfig S) × SpatialConfig S => p.2)
      inferInstance ⊔
    MeasurableSpace.comap B inferInstance

lemma threeSliceAnchorBlockSigma_le_ambient {S : SpatialSlice} {β_B : Type*} [MeasurableSpace β_B]
    {B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B} (hB : Measurable B) :
    threeSliceAnchorBlockSigma B ≤ (inferInstance : MeasurableSpace _) :=
  sup_le (sup_le (measurable_fst.comp measurable_fst).comap_le measurable_snd.comap_le) hB.comap_le

/-- **Exact Two-Anchor Law of Total Variance on Actual `threeSliceLaw E`:**
    Conditioning on `(U_-, U_+, B)` decomposes the exact 4D `SU(2)` Wilson vacuum variance:
    `Var_π(f) = E[(f(U₀) - E[f(U₀) | U_-, U_+, B])²] + Var(E[f(U₀) | U_-, U_+, B])`. -/
theorem wilson_threeSlice_twoAnchor_total_variance {S : SpatialSlice} {β : ℝ}
    {β_B : Type*} [MeasurableSpace β_B]
    (E : PrincipalEigenpair S β)
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) (hB : Measurable B)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    centeredVar (groundStateMeasure E) (fun U => f U) =
      (∫ p, (liftMidSlice f p -
          (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
          ∂(threeSliceLaw E)) +
        centeredVar (threeSliceLaw E)
          ((threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B]) := by
  rw [← wilson_threeSlice_midSlice_centeredVar E f]
  exact law_of_total_variance_condExp (threeSliceLaw E)
    (threeSliceAnchorBlockSigma_le_ambient hB) (memLp_liftMidSlice E f)

/-- **Exact Two-Anchor Block-Conditioned Single-Scale Coercivity on Actual `threeSliceLaw E`:**
    For any measurable coarse block field `B` on `((U_-, U₀), U_+)`, an inner pinned residual
    bound `C_pin * E_dir` (conditioned on `(U_-, U_+, B)`) plus an `O(a)` anchor-covariance
    bound `C_anc * E_dir + ε_anc * Var_π(f)` closes the single-scale block coercivity step
    `E[(f(U₀) - E[f(U₀) | B])²] ≤ (C_pin + C_anc) * E_dir + ε_anc * Var_π(f)` with zero
    geodesic-convexity hypothesis. -/
theorem wilson_threeSlice_twoAnchor_block_coercivity {S : SpatialSlice} {β : ℝ}
    {β_B : Type*} [MeasurableSpace β_B]
    (E : PrincipalEigenpair S β)
    (B : (SpatialConfig S × SpatialConfig S) × SpatialConfig S → β_B) (hB : Measurable B)
    (f : BoundedMeasurableObs (SpatialConfig S))
    {E_dir C_pin C_anc ε_anc : ℝ}
    (h_pin : ∫ p, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p) ^ 2
        ∂(threeSliceLaw E) ≤ C_pin * E_dir)
    (h_anc : ∫ p, ((threeSliceLaw E)[liftMidSlice f | threeSliceAnchorBlockSigma B] p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
        C_anc * E_dir + ε_anc * centeredVar (groundStateMeasure E) (fun U => f U)) :
    ∫ p, (liftMidSlice f p -
        (threeSliceLaw E)[liftMidSlice f | MeasurableSpace.comap B inferInstance] p) ^ 2
        ∂(threeSliceLaw E) ≤
      (C_pin + C_anc) * E_dir + ε_anc * centeredVar (groundStateMeasure E) (fun U => f U) := by
  rw [← wilson_threeSlice_midSlice_centeredVar E f] at h_anc ⊢
  exact single_scale_coercivity_from_pinned_and_anchor_cov (threeSliceLaw E)
    le_sup_right (threeSliceAnchorBlockSigma_le_ambient hB) (memLp_liftMidSlice E f) h_pin h_anc

/-- **Direct Two-Slice Slab-Anchor Instantiation on `twoSliceLaw E` with `B = slabBlockStep L`:**
    Conditioning on `(U₁, slabBlockStep L (U₀, U₁))` decomposes the literal `slabBlockStep L`
    conditional variance `∫ (f(U₀) - μ₂[f(U₀) | σ(slabBlockStep L)])² dμ₂` into the pinned
    slice-0 residual plus the slice-1 anchor conditional-mean variance. -/
theorem wilson_twoSlice_slabAnchor_block_coercivity {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L)) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L))))
    {E_dir C_pin C_anc ε_anc : ℝ}
    (h_pin : ∫ S, (liftSlice0 f S -
        (twoSliceLaw E)[liftSlice0 f |
          MeasurableSpace.comap (slabBlockStep L) inferInstance ⊔
            MeasurableSpace.comap Prod.snd inferInstance] S) ^ 2 ∂(twoSliceLaw E) ≤
      C_pin * E_dir)
    (h_anc : ∫ S, ((twoSliceLaw E)[liftSlice0 f |
          MeasurableSpace.comap (slabBlockStep L) inferInstance ⊔
            MeasurableSpace.comap Prod.snd inferInstance] S -
        (twoSliceLaw E)[liftSlice0 f |
          MeasurableSpace.comap (slabBlockStep L) inferInstance] S) ^ 2 ∂(twoSliceLaw E) ≤
      C_anc * E_dir + ε_anc * centeredVar (twoSliceLaw E) (liftSlice0 f)) :
    ∫ S, (liftSlice0 f S -
        (twoSliceLaw E)[liftSlice0 f |
          MeasurableSpace.comap (slabBlockStep L) inferInstance] S) ^ 2 ∂(twoSliceLaw E) ≤
      (C_pin + C_anc) * E_dir + ε_anc * centeredVar (twoSliceLaw E) (liftSlice0 f) := by
  have hanc_le : MeasurableSpace.comap (slabBlockStep L) inferInstance ⊔
      MeasurableSpace.comap Prod.snd inferInstance ≤ (inferInstance : MeasurableSpace _) :=
    sup_le (measurable_slabBlockStep L).comap_le measurable_snd.comap_le
  exact single_scale_coercivity_from_pinned_and_anchor_cov (twoSliceLaw E)
    le_sup_left hanc_le (memLp_liftSlice0 E f) h_pin h_anc

end TwoAnchorDecomposition

end

end MathIR.YM.SU2LowEnergyMultiscaleCoercivity
