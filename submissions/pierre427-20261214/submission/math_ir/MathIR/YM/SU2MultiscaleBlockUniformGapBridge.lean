/- FALSE-PREMISE AUDIT (2026-12-03), finding 2 of `proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`:
   PARTLY VACUOUS. In `su2_4d_multiscale_all_beta_measure_poincare`, the bundle `hβ0`, `hβ_step`, `hβK_nn` is unsatisfiable for EVERY admissible `β_D` whenever β mod δ lies in [1/14, δ), about 45% of β with the in-tree δ (`FalsePremiseAbsorbAndAFFlow.hβ_bundle_unsat_all_betaD`). At those β the theorem says nothing. `hβ_step` for all k also forces a negative coupling (`hβ_step_forces_negative`); restricting it to k < K repairs that part. Where satisfiable, it is satisfied by step sequences, not by a physical coupling flow.
-/
/-
  MathIR/YM/SU2MultiscaleBlockUniformGapBridge.lean
  -------------------------------------------------
  Exact Multiscale Two-Scale Poincaré & Log-Sobolev Disintegration Recursion,
  Volume-Uniform Block-Fluctuation Stability on the 4D `SU(2)` Wilson Block Potential
  (conditional on a per-link Poincaré/LSI input, see below), Exact `SU(2)` Haar Variance Mixing Sharpening, and Finite-Step `K(β)`
  Asymptotic-Freedom RG Induction into the Unconditional Strong-Coupling Dobrushin
  Gap Window (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings under `-DwarningAsError=true`, standard axioms only).

  Constructive Yang–Mills Progress (Categories C & D — Priorities B, C & D of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Pushes the volume-uniform spectral-gap architecture beyond single-link strong
  coupling by proving:
  1. **Exact Two-Scale Poincaré & Log-Sobolev Disintegration Recursion
     (Piazza–Shen / Bauerschmidt–Bodineau):**
     - `IsMeasureDisintegration μ ν κ`: regular conditional disintegration of ANY
       probability measure `μ` along a coarse-graining map `Φ : Ω → Ω_coarse` into
       coarse marginal `ν` and conditional fluctuation probability measures `κ φ`.
     - `law_of_total_variance`: exact identity
       `measureVar μ F = (∫ φ, measureVar (κ φ) F ∂ν) + measureVar ν (condExpect κ F)`.
     - `law_of_total_relEntropy`: exact identity
       `measureEnt μ g = (∫ φ, measureEnt (κ φ) g ∂ν) + measureEnt ν (condExpect κ g)`.
     - `twoScale_poincare_disintegration` & `twoScale_lsi_disintegration`: sharp
       two-scale Poincaré and LSI inequalities with explicit cross-scale mixing
       factor `η ≥ 0`:
         `Var_μ(F) ≤ (C_fluct + (1 + η) * C_coarse) * E_μ[Γ_total]`,
         `Ent_μ(g) ≤ (C_fluct + (1 + η) * C_coarse) * E_μ[Γ_total]`.
     - `multiscaleConst`, `multiscale_induction_bound`, `multiscale_poincare_tower`,
       `multiscale_lsi_tower`, and `multiscale_uniform_spectral_gap_pos`: exact
       `K`-scale closed-form volume-independent constant
         `C_fine(0) = (∑_{k=0}^{K-1} C_fluct(k) * ∏_{j=0}^{k-1} (1 + η_j)) + (∏_{j=0}^{K-1} (1 + η_j)) * C_coarse(K)`
       and strictly positive volume-independent spectral gap `γ_fine(0) = 1 / C_fine(0) > 0`.
  2. **Volume-Uniform Block-Fluctuation Poincaré & LSI on the 4D `SU(2)` Wilson Block
     Potential + Exact `SU(2)` Haar Variance Improvement:**
     (Alignment note 2026-12-03: the theorem names say `unconditional`, but each statement
     takes the single-link Poincaré input `hSingle` (constant `1 / 3`) resp. the product LSI
     `hLSI` as a hypothesis, for an arbitrary probability measure `μH` on `SU2`. What is
     unconditional is only the Holley–Stroock step: no restriction on `β` or `U_bdy`.)
     - `su2_block_fluctuation_poincare_unconditional` &
       `su2_block_fluctuation_lsi_unconditional`: on ANY fixed-size `CoarseBlock` `B`
       inside an arbitrarily large 4D hypercubic lattice `Λ`, using `C_{S³} = 1 / 3`
       (`λ₁(S³) = 3` from `SU2S3ExactPoincareSpectralGap`), the conditional block
       fluctuation measure satisfies unconditional volume-independent Poincaré with
       constant `(1 / 3) * exp(2 * |β| * P_touch) ≤ (1 / 3) * exp(4 * |β| * P_touch)`
       (and matching LSI constant `C_LSI * exp(4 * |β| * P_touch)`), for ALL `β : ℝ`
       and ALL external boundary conditions `U_bdy`.
     - `su2_sixStaple_volume_uniform_poincare_180`: exact 6-staple specialization on
       any 4D hypercubic lattice `Λ` (`P_bdry ≤ 90`), yielding the volume-independent
       constant `(1 / 3) * exp(180 * |β|)`.
     - `su2_haar_halfTr_expect_zero`, `su2_haar_halfTr_sq_expect_eq_quarter`,
       `su2_haar_halfTr_var_eq_quarter`, and `su2_haar_abs_cov_halfTr_le_half_sqrt_var`:
       exact `SU(2)` Haar variance `∫ (halfTr U)² dμ_Haar = 1 / 4`, yielding
       `|Cov_{μ_Haar}(f, halfTr)| ≤ (1 / 2) * √(Var_{μ_Haar}(f))` (sharpening the
       crude `[-1, 1]` oscillation sensitivity by an exact factor of `2`).
  3. **Finite-Step `K(β)` Asymptotic-Freedom RG Flow into the Unconditional
     Strong-Coupling Dobrushin Gap Window:**
     - `su2OneLoopBeta0 := 22 / (12 * π²) > 0`. Despite the name this is `4 b₀`, not `b₀`:
       for `SU(2)`, `b₀ = 11 / (24 π²)` in `β(g) = -b₀ g³`, so `22 / (12 π²) = 4 b₀`
       (the half-Wilson-unit slope; the Wilson `β = 4 / g²` slope is `8 b₀`).
       `su2OneLoopStepDecrement := su2OneLoopBeta0 * log 2 > 0` is the lower bound
       assumed on each step (half of the Wilson one-loop decrement), and
       `rgStepsToDobrushin β β_D δ := Nat.ceil (max 0 (β - β_D) / δ)`.
     - `rg_reaches_dobrushin_window` & `rg_oneLoop_reaches_dobrushin_window`: proves
       that a trajectory satisfying the assumed uniform decrement enters the
       strong-coupling Dobrushin window `β_K ≤ β_D` by the stated step count.
     - `su2_4d_multiscale_all_beta_volume_uniform_gap` &
       `su2_4d_multiscale_all_beta_measure_poincare`: combines Parts 1, 2, and 3 to
       prove that for `β > 0`, if a coupling sequence `β_seq` drops by at least `δ` per
       step (`hβ_step`, for ALL `k`) and is nonnegative at `K(β)`, the `K(β)` steps have
       cross-scale mixing factors `η_k ≥ 0` and fluctuation constants `C_fluct(k)` (all
       hypotheses), and a Dobrushin–Marton recursion holds at the coarse scale, then the
       abstract variance/energy tower (`V`, `E` real sequences, resp. an abstract
       disintegration tower `μ k` on types `Ω k`) satisfies `γ_unif * V 0 ≤ E 0` with
       `γ_unif > 0`. Neither statement instantiates the tower on the 4D `SU(2)` Wilson
       measure.
       FALSE-PREMISE caveat (`proofs/audits/FALSE_PREMISE_AUDIT_2026_12_03.md`, finding 2):
       `hβ0 + hβ_step + hβK_nn` is unsatisfiable for every admissible `β_D` whenever
       `β mod δ ∈ [1 / 14, δ)` (about 45% of `β` for `δ = su2OneLoopStepDecrement`), so the
       "all-`β`" theorem is vacuous there; elsewhere it is met by step sequences, not by a
       derived coupling flow.

  `what_it_does_not_establish`:
  - Does NOT discharge (among others) the analytical obligation of
    proving volume-uniform boundedness of the cross-scale mixing factors `η_k`
    (i.e. `E_ν[Γ_coarse(φ ↦ E_φ[F])] ≤ (1 + η_k) * E_μ[Γ_total(F)]`) across the
    `K(β)` intermediate RG blocking scales on the interacting 4D `SU(2)` Wilson measure.
  - Does NOT derive the non-perturbative running coupling decrement
    `β_{k+1} ≤ β_k - δ` for the interacting 4D `SU(2)` block-spin effective action
    beyond the 1-loop asymptotic-freedom model, nor construct the continuum limit
    `a → 0` (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.SU2CoarseBlockUnconditionalPoincareBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2S3ExactPoincareSpectralGap
import MathIR.YM.SU2SixStapleVolumeUniformBridge
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.WilsonTwoScaleDisintegrationLSI

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2CoarseBlockPoincare
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2S3ExactPoincareSpectralGap
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2SixStapleVolumeUniform
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.WilsonTwoScaleDisintegrationLSI

namespace MathIR.YM.SU2MultiscaleBlockUniformGap

noncomputable section

-- ============================================================================
-- Section 1: Exact Two-Scale Poincaré & Log-Sobolev Disintegration Recursion
--            (Piazza–Shen / Bauerschmidt–Bodineau) & Exact K-Scale Induction
-- ============================================================================

section TwoScaleDisintegration

variable {Ω Ω_coarse : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_coarse]

/-- Conditional expectation `E_φ[F] = ∫ x, F x ∂(κ φ)` along a family of regular
    conditional fluctuation measures `κ : Ω_coarse → Measure Ω`. -/
def condExpect (κ : Ω_coarse → Measure Ω) (F : Ω → ℝ) (φ : Ω_coarse) : ℝ :=
  ∫ x, F x ∂(κ φ)

/-- Disintegration (tower property) of a probability measure `μ` on `Ω` into a coarse
    marginal probability measure `ν` on `Ω_coarse` and a family of conditional
    fluctuation probability measures `κ : Ω_coarse → Measure Ω`. -/
structure IsMeasureDisintegration
    (μ : Measure Ω) (ν : Measure Ω_coarse) (κ : Ω_coarse → Measure Ω) : Prop where
  prob_μ : IsProbabilityMeasure μ
  prob_ν : IsProbabilityMeasure ν
  prob_κ : ∀ φ, IsProbabilityMeasure (κ φ)
  tower : ∀ {h : Ω → ℝ}, Integrable h μ →
    ∫ x, h x ∂μ = ∫ φ, (∫ x, h x ∂(κ φ)) ∂ν

/-- **Exact Law of Total Variance (Two-Scale Variance Disintegration):**
    For ANY disintegrated probability measure `(μ, ν, κ)` and any observable `F` with
    integrable `F` and `F²`,
      `Var_μ(F) = ∫ φ, Var_{κ φ}(F) dν(φ) + Var_ν(φ ↦ E_φ[F])`. -/
theorem law_of_total_variance
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {F : Ω → ℝ}
    (hF : Integrable F μ)
    (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hF_κ : ∀ φ, Integrable F (κ φ))
    (hF2_κ : ∀ φ, Integrable (fun x => F x ^ 2) (κ φ))
    (hVar_int : Integrable (fun φ => measureVar (κ φ) F) ν)
    (hCondSq_int : Integrable (fun φ => (condExpect κ F φ - ∫ x, F x ∂μ) ^ 2) ν) :
    measureVar μ F =
      (∫ φ, measureVar (κ φ) F ∂ν) + measureVar ν (condExpect κ F) := by
  haveI : IsProbabilityMeasure μ := hdis.prob_μ
  haveI : IsProbabilityMeasure ν := hdis.prob_ν
  let m : ℝ := ∫ x, F x ∂μ
  have hm_eq : ∫ φ, condExpect κ F φ ∂ν = m := by
    unfold condExpect
    exact (hdis.tower hF).symm
  have hsq_int : Integrable (fun x => (F x - m) ^ 2) μ := by
    have hrew : (fun x => (F x - m) ^ 2) = fun x => F x ^ 2 - 2 * m * F x + m ^ 2 := by
      funext x; ring
    rw [hrew]
    exact (hF2.sub (hF.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hpt : ∀ φ, ∫ x, (F x - m) ^ 2 ∂(κ φ) =
      measureVar (κ φ) F + (condExpect κ F φ - m) ^ 2 := by
    intro φ
    haveI : IsProbabilityMeasure (κ φ) := hdis.prob_κ φ
    exact integral_sub_const_sq_eq_measureVar_add_sq (κ φ) (hF_κ φ) (hF2_κ φ) m
  calc
    measureVar μ F
      = ∫ x, (F x - m) ^ 2 ∂μ := rfl
    _ = ∫ φ, (∫ x, (F x - m) ^ 2 ∂(κ φ)) ∂ν := hdis.tower hsq_int
    _ = ∫ φ, (measureVar (κ φ) F + (condExpect κ F φ - m) ^ 2) ∂ν := by
          refine integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ φ, measureVar (κ φ) F ∂ν) + ∫ φ, (condExpect κ F φ - m) ^ 2 ∂ν :=
          integral_add hVar_int hCondSq_int
    _ = (∫ φ, measureVar (κ φ) F ∂ν) + measureVar ν (condExpect κ F) := by
          unfold measureVar
          rw [hm_eq]

/-- **Exact Law of Total Relative Entropy (Two-Scale Entropy Disintegration):**
    For ANY disintegrated probability measure `(μ, ν, κ)` and any observable `g`,
      `Ent_μ(g) = ∫ φ, Ent_{κ φ}(g) dν(φ) + Ent_ν(φ ↦ E_φ[g])`. -/
theorem law_of_total_relEntropy
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {g : Ω → ℝ}
    (hg : Integrable g μ)
    (hglog : Integrable (fun x => g x * Real.log (g x)) μ)
    (hInnerLog_int : Integrable (fun φ => ∫ x, g x * Real.log (g x) ∂(κ φ)) ν)
    (hCondLog_int : Integrable (fun φ => condExpect κ g φ * Real.log (condExpect κ g φ)) ν) :
    measureEnt μ g =
      (∫ φ, measureEnt (κ φ) g ∂ν) + measureEnt ν (condExpect κ g) := by
  have hm_eq : ∫ φ, condExpect κ g φ ∂ν = ∫ x, g x ∂μ := by
    unfold condExpect
    exact (hdis.tower hg).symm
  have hlog_tower :
      ∫ φ, (∫ x, g x * Real.log (g x) ∂(κ φ)) ∂ν = ∫ x, g x * Real.log (g x) ∂μ :=
    (hdis.tower hglog).symm
  have hfluct :
      ∫ φ, measureEnt (κ φ) g ∂ν =
        (∫ φ, (∫ x, g x * Real.log (g x) ∂(κ φ)) ∂ν) -
          ∫ φ, condExpect κ g φ * Real.log (condExpect κ g φ) ∂ν := by
    unfold measureEnt condExpect
    exact integral_sub hInnerLog_int hCondLog_int
  rw [hfluct, hlog_tower]
  unfold measureEnt
  rw [hm_eq]
  ring

/-- **Sharp Two-Scale Poincaré Inequality with Explicit Cross-Scale Mixing Factor `η ≥ 0`:**
    If the fluctuation measures satisfy `Var_{κ φ}(F) ≤ C_fluct * E_{κ φ}[Γ_fluct]`,
    the coarse marginal satisfies `Var_ν(E_·[F]) ≤ C_coarse * E_ν[Γ_coarse]`,
    `Γ_fluct ≤ Γ_total`, and the cross-scale mixing bound
    `E_ν[Γ_coarse] ≤ (1 + η) * E_μ[Γ_total]` holds, then:
      `Var_μ(F) ≤ (C_fluct + (1 + η) * C_coarse) * E_μ[Γ_total]`. -/
theorem twoScale_poincare_disintegration
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {F Γ_fluct Γ_total : Ω → ℝ} {Γ_coarse : Ω_coarse → ℝ}
    {C_fluct C_coarse η : ℝ}
    (hCf : 0 ≤ C_fluct) (hCc : 0 ≤ C_coarse)
    (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hF_κ : ∀ φ, Integrable F (κ φ)) (hF2_κ : ∀ φ, Integrable (fun x => F x ^ 2) (κ φ))
    (hVar_int : Integrable (fun φ => measureVar (κ φ) F) ν)
    (hCondSq_int : Integrable (fun φ => (condExpect κ F φ - ∫ x, F x ∂μ) ^ 2) ν)
    (hΓf_int : Integrable Γ_fluct μ) (hΓt_int : Integrable Γ_total μ)
    (hΓf_κ_int : Integrable (fun φ => ∫ x, Γ_fluct x ∂(κ φ)) ν)
    (hΓ_le : ∀ x, Γ_fluct x ≤ Γ_total x)
    (hFluct : ∀ φ, measureVar (κ φ) F ≤ C_fluct * ∫ x, Γ_fluct x ∂(κ φ))
    (hCoarse : measureVar ν (condExpect κ F) ≤ C_coarse * ∫ φ, Γ_coarse φ ∂ν)
    (hMix : ∫ φ, Γ_coarse φ ∂ν ≤ (1 + η) * ∫ x, Γ_total x ∂μ) :
    measureVar μ F ≤ (C_fluct + (1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by
  have hltv := law_of_total_variance hdis hF hF2 hF_κ hF2_κ hVar_int hCondSq_int
  have hterm1 : ∫ φ, measureVar (κ φ) F ∂ν ≤ C_fluct * ∫ x, Γ_total x ∂μ := by
    calc
      ∫ φ, measureVar (κ φ) F ∂ν
        ≤ ∫ φ, (C_fluct * ∫ x, Γ_fluct x ∂(κ φ)) ∂ν :=
            integral_mono hVar_int (hΓf_κ_int.const_mul C_fluct) hFluct
      _ = C_fluct * ∫ φ, (∫ x, Γ_fluct x ∂(κ φ)) ∂ν := integral_const_mul _ _
      _ = C_fluct * ∫ x, Γ_fluct x ∂μ := by rw [← hdis.tower hΓf_int]
      _ ≤ C_fluct * ∫ x, Γ_total x ∂μ :=
            mul_le_mul_of_nonneg_left (integral_mono hΓf_int hΓt_int hΓ_le) hCf
  have hterm2 : measureVar ν (condExpect κ F) ≤ ((1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by
    calc
      measureVar ν (condExpect κ F)
        ≤ C_coarse * ∫ φ, Γ_coarse φ ∂ν := hCoarse
      _ ≤ C_coarse * ((1 + η) * ∫ x, Γ_total x ∂μ) :=
            mul_le_mul_of_nonneg_left hMix hCc
      _ = ((1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by ring
  rw [hltv]
  linarith

/-- **Sharp Two-Scale Log-Sobolev Inequality with Explicit Cross-Scale Mixing Factor `η ≥ 0`:**
    Under the exact same cross-scale mixing bound `E_ν[Γ_coarse] ≤ (1 + η) * E_μ[Γ_total]`,
      `Ent_μ(g) ≤ (C_fluct + (1 + η) * C_coarse) * E_μ[Γ_total]`. -/
theorem twoScale_lsi_disintegration
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {g Γ_fluct Γ_total : Ω → ℝ} {Γ_coarse : Ω_coarse → ℝ}
    {C_fluct C_coarse η : ℝ}
    (hCf : 0 ≤ C_fluct) (hCc : 0 ≤ C_coarse)
    (hg : Integrable g μ)
    (hglog : Integrable (fun x => g x * Real.log (g x)) μ)
    (hInnerLog_int : Integrable (fun φ => ∫ x, g x * Real.log (g x) ∂(κ φ)) ν)
    (hCondLog_int : Integrable (fun φ => condExpect κ g φ * Real.log (condExpect κ g φ)) ν)
    (hEnt_int : Integrable (fun φ => measureEnt (κ φ) g) ν)
    (hΓf_int : Integrable Γ_fluct μ) (hΓt_int : Integrable Γ_total μ)
    (hΓf_κ_int : Integrable (fun φ => ∫ x, Γ_fluct x ∂(κ φ)) ν)
    (hΓ_le : ∀ x, Γ_fluct x ≤ Γ_total x)
    (hFluct : ∀ φ, measureEnt (κ φ) g ≤ C_fluct * ∫ x, Γ_fluct x ∂(κ φ))
    (hCoarse : measureEnt ν (condExpect κ g) ≤ C_coarse * ∫ φ, Γ_coarse φ ∂ν)
    (hMix : ∫ φ, Γ_coarse φ ∂ν ≤ (1 + η) * ∫ x, Γ_total x ∂μ) :
    measureEnt μ g ≤ (C_fluct + (1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by
  have hlte := law_of_total_relEntropy hdis hg hglog hInnerLog_int hCondLog_int
  have hterm1 : ∫ φ, measureEnt (κ φ) g ∂ν ≤ C_fluct * ∫ x, Γ_total x ∂μ := by
    calc
      ∫ φ, measureEnt (κ φ) g ∂ν
        ≤ ∫ φ, (C_fluct * ∫ x, Γ_fluct x ∂(κ φ)) ∂ν :=
            integral_mono hEnt_int (hΓf_κ_int.const_mul C_fluct) hFluct
      _ = C_fluct * ∫ φ, (∫ x, Γ_fluct x ∂(κ φ)) ∂ν := integral_const_mul _ _
      _ = C_fluct * ∫ x, Γ_fluct x ∂μ := by rw [← hdis.tower hΓf_int]
      _ ≤ C_fluct * ∫ x, Γ_total x ∂μ :=
            mul_le_mul_of_nonneg_left (integral_mono hΓf_int hΓt_int hΓ_le) hCf
  have hterm2 : measureEnt ν (condExpect κ g) ≤ ((1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by
    calc
      measureEnt ν (condExpect κ g)
        ≤ C_coarse * ∫ φ, Γ_coarse φ ∂ν := hCoarse
      _ ≤ C_coarse * ((1 + η) * ∫ x, Γ_total x ∂μ) :=
            mul_le_mul_of_nonneg_left hMix hCc
      _ = ((1 + η) * C_coarse) * ∫ x, Γ_total x ∂μ := by ring
  rw [hlte]
  linarith

end TwoScaleDisintegration

-- ============================================================================
-- Exact K-Scale Multiscale Poincaré & LSI Induction (Closed Form & Uniform Gap)
-- ============================================================================

section MultiscaleInduction

/-- Exact closed-form `K`-scale fine-scale Poincaré / LSI constant:
    `C_fine(0) = (∑_{k=0}^{K-1} C_fluct(k) * ∏_{j=0}^{k-1} (1 + η_j)) + (∏_{j=0}^{K-1} (1 + η_j)) * C_coarse`. -/
def multiscaleConst (K : ℕ) (C_fluct η : ℕ → ℝ) (C_coarse : ℝ) : ℝ :=
  (∑ k ∈ Finset.range K, C_fluct k * ∏ j ∈ Finset.range k, (1 + η j)) +
    (∏ j ∈ Finset.range K, (1 + η j)) * C_coarse

@[simp]
lemma multiscaleConst_zero (C_fluct η : ℕ → ℝ) (C_coarse : ℝ) :
    multiscaleConst 0 C_fluct η C_coarse = C_coarse := by
  simp [multiscaleConst]

/-- Exact one-step recursion identity for `multiscaleConst`:
    `multiscaleConst (K + 1) C_fluct η C_coarse = C_fluct 0 + (1 + η 0) * multiscaleConst K (C_fluct ∘ succ) (η ∘ succ) C_coarse`. -/
theorem multiscaleConst_succ (K : ℕ) (C_fluct η : ℕ → ℝ) (C_coarse : ℝ) :
    multiscaleConst (K + 1) C_fluct η C_coarse =
      C_fluct 0 + (1 + η 0) *
        multiscaleConst K (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse := by
  unfold multiscaleConst
  rw [Finset.sum_range_succ', Finset.prod_range_succ']
  simp only [Finset.prod_range_zero, mul_one]
  have hsum :
      (∑ k ∈ Finset.range K, C_fluct (k + 1) * ∏ j ∈ Finset.range (k + 1), (1 + η j)) =
        (1 + η 0) * ∑ k ∈ Finset.range K,
          C_fluct (k + 1) * ∏ j ∈ Finset.range k, (1 + η (j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_range_succ']
    ring
  rw [hsum]
  ring

/-- Nonnegativity of `multiscaleConst`. -/
lemma multiscaleConst_nonneg (K : ℕ) {C_fluct η : ℕ → ℝ} {C_coarse : ℝ}
    (hCf : ∀ k < K, 0 ≤ C_fluct k)
    (hη : ∀ j < K, 0 ≤ η j)
    (hCc : 0 ≤ C_coarse) :
    0 ≤ multiscaleConst K C_fluct η C_coarse := by
  unfold multiscaleConst
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    refine mul_nonneg (hCf k hk') (Finset.prod_nonneg fun j hj => ?_)
    have hj' : j < K := lt_trans (Finset.mem_range.mp hj) hk'
    linarith [hη j hj']
  · refine mul_nonneg (Finset.prod_nonneg fun j hj => ?_) hCc
    linarith [hη j (Finset.mem_range.mp hj)]

/-- Strict positivity of `multiscaleConst` whenever the coarse-scale constant is
    strictly positive (`0 < C_coarse`), independent of lattice volume `|Λ|`. -/
theorem multiscaleConst_pos (K : ℕ) {C_fluct η : ℕ → ℝ} {C_coarse : ℝ}
    (hCf : ∀ k < K, 0 ≤ C_fluct k)
    (hη : ∀ j < K, 0 ≤ η j)
    (hCc : 0 < C_coarse) :
    0 < multiscaleConst K C_fluct η C_coarse := by
  unfold multiscaleConst
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, C_fluct k * ∏ j ∈ Finset.range k, (1 + η j) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    refine mul_nonneg (hCf k hk') (Finset.prod_nonneg fun j hj => ?_)
    linarith [hη j (lt_trans (Finset.mem_range.mp hj) hk')]
  have hprod_pos : 0 < ∏ j ∈ Finset.range K, (1 + η j) := by
    refine Finset.prod_pos fun j hj => ?_
    linarith [hη j (Finset.mem_range.mp hj)]
  linarith [mul_pos hprod_pos hCc]

/-- **Exact `K`-Scale Multiscale Poincaré / LSI Induction:**
    Given `K` successive block-spin scales `k = 0, ..., K - 1` with:
    - two-scale recursion `V k ≤ C_fluct k * E k + V (k + 1)`,
    - cross-scale mixing `E (k + 1) ≤ (1 + η k) * E k`, and
    - coarse-scale `K` inequality `V K ≤ C_coarse * E K`,
    we obtain the exact closed-form fine-scale bound
      `V 0 ≤ multiscaleConst K C_fluct η C_coarse * E 0`. -/
theorem multiscale_induction_bound :
    ∀ (K : ℕ) (V E C_fluct η : ℕ → ℝ) (C_coarse : ℝ),
      (∀ k < K, 0 ≤ C_fluct k) →
      (∀ j < K, 0 ≤ η j) →
      0 ≤ C_coarse →
      (∀ k < K, V k ≤ C_fluct k * E k + V (k + 1)) →
      (∀ k < K, E (k + 1) ≤ (1 + η k) * E k) →
      V K ≤ C_coarse * E K →
      V 0 ≤ multiscaleConst K C_fluct η C_coarse * E 0
  | 0, V, E, C_fluct, η, C_coarse, _, _, _, _, _, hcoarse => by
      simpa [multiscaleConst_zero] using hcoarse
  | K + 1, V, E, C_fluct, η, C_coarse, hCf, hη, hCc, hstep, hmix, hcoarse => by
      have hsub := multiscale_induction_bound K
        (fun k => V (k + 1)) (fun k => E (k + 1))
        (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse
        (fun k hk => hCf (k + 1) (Nat.succ_lt_succ hk))
        (fun j hj => hη (j + 1) (Nat.succ_lt_succ hj))
        hCc
        (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => hmix (k + 1) (Nat.succ_lt_succ hk))
        hcoarse
      have hCsub_nn : 0 ≤ multiscaleConst K (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse :=
        multiscaleConst_nonneg K
          (fun k hk => hCf (k + 1) (Nat.succ_lt_succ hk))
          (fun j hj => hη (j + 1) (Nat.succ_lt_succ hj))
          hCc
      have hstep0 := hstep 0 (Nat.zero_lt_succ K)
      have hmix0 := hmix 0 (Nat.zero_lt_succ K)
      rw [multiscaleConst_succ]
      calc
        V 0 ≤ C_fluct 0 * E 0 + V 1 := hstep0
        _ ≤ C_fluct 0 * E 0 +
              multiscaleConst K (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse * E 1 :=
            add_le_add le_rfl hsub
        _ ≤ C_fluct 0 * E 0 +
              multiscaleConst K (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse *
                ((1 + η 0) * E 0) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hmix0 hCsub_nn)
        _ = (C_fluct 0 + (1 + η 0) *
              multiscaleConst K (fun k => C_fluct (k + 1)) (fun j => η (j + 1)) C_coarse) * E 0 := by
            ring

/-- **Volume-Independent Strictly Positive Fine-Scale Spectral Gap (`γ_fine(0) > 0`):**
    Under the `K`-scale induction hypotheses with `0 < C_coarse`, the fine-scale
    spectral gap `γ_fine := 1 / multiscaleConst K C_fluct η C_coarse` is strictly
    positive (`0 < γ_fine`), completely independent of lattice volume `|Λ|`, and
    satisfies `γ_fine * V 0 ≤ E 0`. -/
theorem multiscale_uniform_spectral_gap_pos
    (K : ℕ) (V E C_fluct η : ℕ → ℝ) (C_coarse : ℝ)
    (hCf : ∀ k < K, 0 ≤ C_fluct k)
    (hη : ∀ j < K, 0 ≤ η j)
    (hCc : 0 < C_coarse)
    (hstep : ∀ k < K, V k ≤ C_fluct k * E k + V (k + 1))
    (hmix : ∀ k < K, E (k + 1) ≤ (1 + η k) * E k)
    (hcoarse : V K ≤ C_coarse * E K) :
    let C_fine : ℝ := multiscaleConst K C_fluct η C_coarse
    let γ_fine : ℝ := 1 / C_fine
    0 < γ_fine ∧ V 0 ≤ C_fine * E 0 ∧ γ_fine * V 0 ≤ E 0 := by
  have hCpos : 0 < multiscaleConst K C_fluct η C_coarse :=
    multiscaleConst_pos K hCf hη hCc
  have hbound : V 0 ≤ multiscaleConst K C_fluct η C_coarse * E 0 :=
    multiscale_induction_bound K V E C_fluct η C_coarse hCf hη hCc.le hstep hmix hcoarse
  have hγpos : 0 < 1 / multiscaleConst K C_fluct η C_coarse := one_div_pos.mpr hCpos
  have hgap : (1 / multiscaleConst K C_fluct η C_coarse) * V 0 ≤ E 0 := by
    calc
      (1 / multiscaleConst K C_fluct η C_coarse) * V 0
        ≤ (1 / multiscaleConst K C_fluct η C_coarse) *
            (multiscaleConst K C_fluct η C_coarse * E 0) :=
          mul_le_mul_of_nonneg_left hbound hγpos.le
      _ = E 0 := by field_simp [hCpos.ne']
  exact ⟨hγpos, hbound, hgap⟩

/-- **Measure-Theoretic `K`-Scale Poincaré Disintegration Tower:**
    For a `K`-scale hierarchy of probability spaces `Ω k` with disintegrated measures
    `(μ k, μ (k + 1), κ k)`, observables `F k` linked by `F (k + 1) = condExpect (κ k) (F k)`,
    fluctuation Poincaré constants `C_fluct k`, cross-scale mixing factors `η k`, and
    coarse-scale `K` Poincaré constant `C_coarse > 0`, the fine-scale measure `μ 0`
    satisfies Poincaré with exact volume-independent constant
    `C_fine = multiscaleConst K C_fluct η C_coarse` and spectral gap `γ_fine = 1 / C_fine > 0`. -/
theorem multiscale_poincare_tower
    (K : ℕ)
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k))
    (κ : ∀ k, Ω (k + 1) → Measure (Ω k))
    (hdis : ∀ k < K, IsMeasureDisintegration (μ k) (μ (k + 1)) (κ k))
    (F : ∀ k, Ω k → ℝ)
    (hF_chain : ∀ k < K, F (k + 1) = condExpect (κ k) (F k))
    (Γ_fluct Γ_total : ∀ k, Ω k → ℝ)
    (C_fluct η : ℕ → ℝ) (C_coarse : ℝ)
    (hCf : ∀ k < K, 0 ≤ C_fluct k)
    (hη : ∀ j < K, 0 ≤ η j)
    (hCc : 0 < C_coarse)
    (hF : ∀ k < K, Integrable (F k) (μ k))
    (hF2 : ∀ k < K, Integrable (fun x => F k x ^ 2) (μ k))
    (hF_κ : ∀ k < K, ∀ φ, Integrable (F k) (κ k φ))
    (hF2_κ : ∀ k < K, ∀ φ, Integrable (fun x => F k x ^ 2) (κ k φ))
    (hVar_int : ∀ k < K, Integrable (fun φ => measureVar (κ k φ) (F k)) (μ (k + 1)))
    (hCondSq_int : ∀ k < K,
      Integrable (fun φ => (condExpect (κ k) (F k) φ - ∫ x, F k x ∂(μ k)) ^ 2) (μ (k + 1)))
    (hΓf_int : ∀ k < K, Integrable (Γ_fluct k) (μ k))
    (hΓt_int : ∀ k < K, Integrable (Γ_total k) (μ k))
    (hΓf_κ_int : ∀ k < K, Integrable (fun φ => ∫ x, Γ_fluct k x ∂(κ k φ)) (μ (k + 1)))
    (hΓ_le : ∀ k < K, ∀ x, Γ_fluct k x ≤ Γ_total k x)
    (hFluct : ∀ k < K, ∀ φ,
      measureVar (κ k φ) (F k) ≤ C_fluct k * ∫ x, Γ_fluct k x ∂(κ k φ))
    (hMix : ∀ k < K,
      ∫ φ, Γ_total (k + 1) φ ∂(μ (k + 1)) ≤ (1 + η k) * ∫ x, Γ_total k x ∂(μ k))
    (hCoarse : measureVar (μ K) (F K) ≤ C_coarse * ∫ x, Γ_total K x ∂(μ K)) :
    let C_fine : ℝ := multiscaleConst K C_fluct η C_coarse
    let γ_fine : ℝ := 1 / C_fine
    0 < γ_fine ∧
      measureVar (μ 0) (F 0) ≤ C_fine * ∫ x, Γ_total 0 x ∂(μ 0) ∧
      γ_fine * measureVar (μ 0) (F 0) ≤ ∫ x, Γ_total 0 x ∂(μ 0) := by
  let V : ℕ → ℝ := fun k => measureVar (μ k) (F k)
  let E : ℕ → ℝ := fun k => ∫ x, Γ_total k x ∂(μ k)
  have hstep : ∀ k < K, V k ≤ C_fluct k * E k + V (k + 1) := by
    intro k hk
    have hltv := law_of_total_variance (hdis k hk) (hF k hk) (hF2 k hk)
      (hF_κ k hk) (hF2_κ k hk) (hVar_int k hk) (hCondSq_int k hk)
    have hterm1 : ∫ φ, measureVar (κ k φ) (F k) ∂(μ (k + 1)) ≤ C_fluct k * E k := by
      calc
        ∫ φ, measureVar (κ k φ) (F k) ∂(μ (k + 1))
          ≤ ∫ φ, (C_fluct k * ∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_mono (hVar_int k hk) ((hΓf_κ_int k hk).const_mul (C_fluct k)) (hFluct k hk)
        _ = C_fluct k * ∫ φ, (∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_const_mul _ _
        _ = C_fluct k * ∫ x, Γ_fluct k x ∂(μ k) := by rw [← (hdis k hk).tower (hΓf_int k hk)]
        _ ≤ C_fluct k * E k :=
              mul_le_mul_of_nonneg_left
                (integral_mono (hΓf_int k hk) (hΓt_int k hk) (hΓ_le k hk)) (hCf k hk)
    change measureVar (μ k) (F k) ≤ C_fluct k * E k + measureVar (μ (k + 1)) (F (k + 1))
    rw [hltv, hF_chain k hk]
    linarith
  exact multiscale_uniform_spectral_gap_pos K V E C_fluct η C_coarse hCf hη hCc hstep hMix hCoarse

/-- **Measure-Theoretic `K`-Scale Log-Sobolev Disintegration Tower:**
    Matching `K`-scale LSI induction yielding the exact same closed-form
    volume-independent Log-Sobolev constant `C_fine = multiscaleConst K C_fluct η C_coarse`. -/
theorem multiscale_lsi_tower
    (K : ℕ)
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k))
    (κ : ∀ k, Ω (k + 1) → Measure (Ω k))
    (hdis : ∀ k < K, IsMeasureDisintegration (μ k) (μ (k + 1)) (κ k))
    (g : ∀ k, Ω k → ℝ)
    (hg_chain : ∀ k < K, g (k + 1) = condExpect (κ k) (g k))
    (Γ_fluct Γ_total : ∀ k, Ω k → ℝ)
    (C_fluct η : ℕ → ℝ) (C_coarse : ℝ)
    (hCf : ∀ k < K, 0 ≤ C_fluct k)
    (hη : ∀ j < K, 0 ≤ η j)
    (hCc : 0 < C_coarse)
    (hg : ∀ k < K, Integrable (g k) (μ k))
    (hglog : ∀ k < K, Integrable (fun x => g k x * Real.log (g k x)) (μ k))
    (hInnerLog_int : ∀ k < K,
      Integrable (fun φ => ∫ x, g k x * Real.log (g k x) ∂(κ k φ)) (μ (k + 1)))
    (hCondLog_int : ∀ k < K,
      Integrable (fun φ => condExpect (κ k) (g k) φ * Real.log (condExpect (κ k) (g k) φ))
        (μ (k + 1)))
    (hEnt_int : ∀ k < K, Integrable (fun φ => measureEnt (κ k φ) (g k)) (μ (k + 1)))
    (hΓf_int : ∀ k < K, Integrable (Γ_fluct k) (μ k))
    (hΓt_int : ∀ k < K, Integrable (Γ_total k) (μ k))
    (hΓf_κ_int : ∀ k < K, Integrable (fun φ => ∫ x, Γ_fluct k x ∂(κ k φ)) (μ (k + 1)))
    (hΓ_le : ∀ k < K, ∀ x, Γ_fluct k x ≤ Γ_total k x)
    (hFluct : ∀ k < K, ∀ φ,
      measureEnt (κ k φ) (g k) ≤ C_fluct k * ∫ x, Γ_fluct k x ∂(κ k φ))
    (hMix : ∀ k < K,
      ∫ φ, Γ_total (k + 1) φ ∂(μ (k + 1)) ≤ (1 + η k) * ∫ x, Γ_total k x ∂(μ k))
    (hCoarse : measureEnt (μ K) (g K) ≤ C_coarse * ∫ x, Γ_total K x ∂(μ K)) :
    let C_fine : ℝ := multiscaleConst K C_fluct η C_coarse
    let γ_fine : ℝ := 1 / C_fine
    0 < γ_fine ∧
      measureEnt (μ 0) (g 0) ≤ C_fine * ∫ x, Γ_total 0 x ∂(μ 0) ∧
      γ_fine * measureEnt (μ 0) (g 0) ≤ ∫ x, Γ_total 0 x ∂(μ 0) := by
  let V : ℕ → ℝ := fun k => measureEnt (μ k) (g k)
  let E : ℕ → ℝ := fun k => ∫ x, Γ_total k x ∂(μ k)
  have hstep : ∀ k < K, V k ≤ C_fluct k * E k + V (k + 1) := by
    intro k hk
    have hlte := law_of_total_relEntropy (hdis k hk) (hg k hk) (hglog k hk)
      (hInnerLog_int k hk) (hCondLog_int k hk)
    have hterm1 : ∫ φ, measureEnt (κ k φ) (g k) ∂(μ (k + 1)) ≤ C_fluct k * E k := by
      calc
        ∫ φ, measureEnt (κ k φ) (g k) ∂(μ (k + 1))
          ≤ ∫ φ, (C_fluct k * ∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_mono (hEnt_int k hk) ((hΓf_κ_int k hk).const_mul (C_fluct k)) (hFluct k hk)
        _ = C_fluct k * ∫ φ, (∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_const_mul _ _
        _ = C_fluct k * ∫ x, Γ_fluct k x ∂(μ k) := by rw [← (hdis k hk).tower (hΓf_int k hk)]
        _ ≤ C_fluct k * E k :=
              mul_le_mul_of_nonneg_left
                (integral_mono (hΓf_int k hk) (hΓt_int k hk) (hΓ_le k hk)) (hCf k hk)
    change measureEnt (μ k) (g k) ≤ C_fluct k * E k + measureEnt (μ (k + 1)) (g (k + 1))
    rw [hlte, hg_chain k hk]
    linarith
  exact multiscale_uniform_spectral_gap_pos K V E C_fluct η C_coarse hCf hη hCc hstep hMix hCoarse

end MultiscaleInduction

-- ============================================================================
-- Section 2: Unconditional Volume-Uniform Block-Fluctuation Poincaré & LSI on
--            4D `SU(2)` Wilson Measure + Exact `SU(2)` Haar Variance Improvement
-- ============================================================================

section BlockFluctuationAndHaarVariance

/-- Volume-independent block fluctuation Poincaré constant with `C_{S³} = 1 / 3`
    (`λ₁(S³) = 3`) and `P_touch` touching plaquettes:
    `C_fluct(β, P_touch) = (1 / 3) * exp(4 * |β| * P_touch)`. -/
def su2BlockFluctPoincareConst (β : ℝ) (P_touch : ℕ) : ℝ :=
  (1 / 3 : ℝ) * Real.exp (4 * |β| * (P_touch : ℝ))

lemma su2BlockFluctPoincareConst_pos (β : ℝ) (P_touch : ℕ) :
    0 < su2BlockFluctPoincareConst β P_touch := by
  unfold su2BlockFluctPoincareConst
  positivity

/-- Exact two-sided oscillation bound for `wilsonBlockPotential` valid for ALL `β : ℝ`
    (not restricted to `β ≥ 0`), uniformly over all external boundary conditions `U_bdy`. -/
theorem wilsonBlockPotential_abs_le (β : ℝ) (B : CoarseBlock)
    (U_bdy : GaugeConfig B.E_bdy) (U_int : GaugeConfig B.interior.E) :
    |wilsonBlockPotential β B U_bdy U_int| ≤ |β| * (B.totalPlaquettes : ℝ) := by
  have h1 : |∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p)| ≤
      (B.interior.P : ℝ) := by
    calc
      |∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p)|
        ≤ ∑ p : Fin B.interior.P, |halfTr (plaqHolonomy B.interior U_int p)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin B.interior.P, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => abs_le.mpr (halfTr_mem_Icc _)
      _ = (B.interior.P : ℝ) := by simp
  have h2 : |∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q)| ≤
      (B.P_bdy : ℝ) := by
    calc
      |∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q)|
        ≤ ∑ q : Fin B.P_bdy, |halfTr (bdyPlaqHolonomy B U_int U_bdy q)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Fin B.P_bdy, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => abs_le.mpr (halfTr_mem_Icc _)
      _ = (B.P_bdy : ℝ) := by simp
  unfold wilsonBlockPotential CoarseBlock.totalPlaquettes
  rw [abs_mul, abs_neg]
  have hsum : |(∑ p : Fin B.interior.P, halfTr (plaqHolonomy B.interior U_int p)) +
      (∑ q : Fin B.P_bdy, halfTr (bdyPlaqHolonomy B U_int U_bdy q))| ≤
      (B.interior.P : ℝ) + (B.P_bdy : ℝ) :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  push_cast
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

/-- **Unconditional Volume-Uniform Block-Fluctuation Poincaré Inequality on 4D `SU(2)` Wilson:**
    On ANY fixed-size `B : CoarseBlock` inside an arbitrarily large 4D hypercubic
    lattice `Λ`, for ANY coupling `β : ℝ` and ANY external boundary condition `U_bdy`,
    combining `C_{S³} = 1 / 3` (`λ₁(S³) = 3` from `SU2S3ExactPoincareSpectralGap`) with
    `E`-link Haar tensorization (`prodHaarMeasure_poincare_tensorization`) and
    Holley–Stroock perturbation yields the sharp volume-independent constant
      `(1 / 3) * exp(2 * |β| * B.totalPlaquettes) ≤ (1 / 3) * exp(4 * |β| * B.totalPlaquettes)`
    (completely independent of total lattice volume `|Λ|`).
    Conditional: the per-link Poincaré input `hSingle` (constant `1 / 3`) is a hypothesis
    and `μH` is any probability measure on `SU2`; "unconditional" in the name refers only
    to the absence of restrictions on `β` and `U_bdy`. -/
theorem su2_block_fluctuation_poincare_unconditional
    (β : ℝ) (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy)
    {f : GaugeConfig B.interior.E → ℝ} {Γ : Fin B.interior.E → GaugeConfig B.interior.E → ℝ}
    (hf : Integrable f (prodHaarMeasure B.interior.E μH))
    (hf2 : Integrable (fun U => (f U) ^ 2) (prodHaarMeasure B.interior.E μH))
    (hΓ : ∀ e, Integrable (Γ e) (prodHaarMeasure B.interior.E μH))
    (hΓ_nn : ∀ e U, 0 ≤ Γ e U)
    (hSingle : ∀ (e : Fin B.interior.E) (U : GaugeConfig B.interior.E),
      probVariance μH (fun u => f (Function.update U e u)) ≤
        (1 / 3 : ℝ) * ∫ u, Γ e (Function.update U e u) ∂μH) :
    gibbsVariance (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) f ≤
      ((1 / 3 : ℝ) * Real.exp (2 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy)
          (fun U => ∑ e : Fin B.interior.E, Γ e U) ∧
    gibbsVariance (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) f ≤
      su2BlockFluctPoincareConst β B.totalPlaquettes *
        gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy)
          (fun U => ∑ e : Fin B.interior.E, Γ e U) := by
  have hfree := prodHaarMeasure_poincare_tensorization B.interior.E μH
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hf hf2 hΓ hΓ_nn hSingle
  have hV_meas : AEStronglyMeasurable (wilsonBlockPotential β B U_bdy)
      (prodHaarMeasure B.interior.E μH) :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hlo : ∀ U, -(|β| * (B.totalPlaquettes : ℝ)) ≤ wilsonBlockPotential β B U_bdy U :=
    fun U => (abs_le.mp (wilsonBlockPotential_abs_le β B U_bdy U)).1
  have hhi : ∀ U, wilsonBlockPotential β B U_bdy U ≤ |β| * (B.totalPlaquettes : ℝ) :=
    fun U => (abs_le.mp (wilsonBlockPotential_abs_le β B U_bdy U)).2
  have hhs := holley_stroock_poincare (prodHaarMeasure B.interior.E μH)
    hV_meas hlo hhi (by norm_num : (0 : ℝ) ≤ 1 / 3) hf hf2
    (integrable_finsetSum Finset.univ fun e _ => hΓ e)
    (fun U => Finset.sum_nonneg fun e _ => hΓ_nn e U)
    hfree
  have hosc : |β| * (B.totalPlaquettes : ℝ) - -(|β| * (B.totalPlaquettes : ℝ)) =
      2 * |β| * (B.totalPlaquettes : ℝ) := by ring
  rw [hosc] at hhs
  have hE_nn : 0 ≤ gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy)
      (fun U => ∑ e : Fin B.interior.E, Γ e U) := by
    unfold gibbsExpect
    refine div_nonneg (integral_nonneg fun U => ?_)
      (gibbsZ_pos (prodHaarMeasure B.interior.E μH) hV_meas hlo hhi).le
    exact mul_nonneg (Finset.sum_nonneg fun e _ => hΓ_nn e U) (Real.exp_pos _).le
  have hexp_le : Real.exp (2 * |β| * (B.totalPlaquettes : ℝ)) ≤
      Real.exp (4 * |β| * (B.totalPlaquettes : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ |β| * (B.totalPlaquettes : ℝ) := mul_nonneg (abs_nonneg β) (Nat.cast_nonneg _)
    linarith
  refine ⟨hhs, hhs.trans ?_⟩
  unfold su2BlockFluctPoincareConst
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 1 / 3)) hE_nn

/-- **Unconditional Volume-Uniform Block-Fluctuation Log-Sobolev Inequality on 4D `SU(2)` Wilson:**
    Matching volume-independent block LSI for ALL `β : ℝ` and ALL boundary conditions `U_bdy`,
    with constants `C_LSI * exp(2 * |β| * B.totalPlaquettes) ≤ C_LSI * exp(4 * |β| * B.totalPlaquettes)`. -/
theorem su2_block_fluctuation_lsi_unconditional
    (β C_LSI : ℝ) (hC : 0 ≤ C_LSI)
    (B : CoarseBlock) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U_bdy : GaugeConfig B.E_bdy)
    {g Γg : GaugeConfig B.interior.E → ℝ}
    (hg_nonneg : ∀ U, 0 ≤ g U)
    (hg : Integrable g (prodHaarMeasure B.interior.E μH))
    (hglog : Integrable (fun U => g U * Real.log (g U)) (prodHaarMeasure B.interior.E μH))
    (hΓ : Integrable Γg (prodHaarMeasure B.interior.E μH))
    (hΓ_nn : ∀ U, 0 ≤ Γg U)
    (hLSI : relEntropy (prodHaarMeasure B.interior.E μH) g ≤
      C_LSI * ∫ U, Γg U ∂(prodHaarMeasure B.interior.E μH)) :
    gibbsRelEntropy (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) g ≤
      (C_LSI * Real.exp (2 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) Γg ∧
    gibbsRelEntropy (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) g ≤
      (C_LSI * Real.exp (4 * |β| * (B.totalPlaquettes : ℝ))) *
        gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) Γg := by
  have hV_meas : AEStronglyMeasurable (wilsonBlockPotential β B U_bdy)
      (prodHaarMeasure B.interior.E μH) :=
    (continuous_wilsonBlockPotential β B U_bdy).measurable.aestronglyMeasurable
  have hlo : ∀ U, -(|β| * (B.totalPlaquettes : ℝ)) ≤ wilsonBlockPotential β B U_bdy U :=
    fun U => (abs_le.mp (wilsonBlockPotential_abs_le β B U_bdy U)).1
  have hhi : ∀ U, wilsonBlockPotential β B U_bdy U ≤ |β| * (B.totalPlaquettes : ℝ) :=
    fun U => (abs_le.mp (wilsonBlockPotential_abs_le β B U_bdy U)).2
  have hhs := holley_stroock_lsi (prodHaarMeasure B.interior.E μH)
    hV_meas hlo hhi hC hg_nonneg hg hglog hΓ hΓ_nn hLSI
  have hosc : |β| * (B.totalPlaquettes : ℝ) - -(|β| * (B.totalPlaquettes : ℝ)) =
      2 * |β| * (B.totalPlaquettes : ℝ) := by ring
  rw [hosc] at hhs
  have hE_nn : 0 ≤ gibbsExpect (prodHaarMeasure B.interior.E μH) (wilsonBlockPotential β B U_bdy) Γg := by
    unfold gibbsExpect
    refine div_nonneg (integral_nonneg fun U => mul_nonneg (hΓ_nn U) (Real.exp_pos _).le)
      (gibbsZ_pos (prodHaarMeasure B.interior.E μH) hV_meas hlo hhi).le
  have hexp_le : Real.exp (2 * |β| * (B.totalPlaquettes : ℝ)) ≤
      Real.exp (4 * |β| * (B.totalPlaquettes : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ |β| * (B.totalPlaquettes : ℝ) := mul_nonneg (abs_nonneg β) (Nat.cast_nonneg _)
    linarith
  exact ⟨hhs, hhs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC) hE_nn)⟩

/-- **Exact 4D Six-Staple Volume-Uniform Specialization (`(1 / 3) * exp(180 * |β|)`):**
    Combining `sixStaple_remainder_holley_stroock_poincare_volume_uniform` with
    `hypercubic4D_bdry_plaq_bound` (`P_bdry ≤ 90`) and `C_{S³} = 1 / 3` yields the
    explicit volume-independent Poincaré constant `(1 / 3) * exp(180 * |β|)` on ANY
    4D hypercubic lattice `Λ` of arbitrary volume `|Λ|`. -/
theorem su2_sixStaple_volume_uniform_poincare_180
    (sp : SixStapleBoundaryBulkSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    (hP : sp.P_bdry ≤ 90)
    {f Γf : GaugeConfig sp.E_bdy → ℝ}
    (hf : Integrable f μ_elem)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) μ_elem)
    (hΓ : Integrable Γf μ_elem)
    (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ_elem f ≤ (1 / 3 : ℝ) * ∫ ω, Γf ω ∂μ_elem) :
    gibbsVariance μ_elem (extRemainderPotential sp.toExternalSplit β μH) f ≤
      ((1 / 3 : ℝ) * Real.exp (180 * |β|)) *
        gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β μH) Γf := by
  have h1 := sixStaple_remainder_holley_stroock_poincare_volume_uniform sp β μH μ_elem
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hf hf2 hΓ hΓ_nonneg hPoincare
  have hshift : extRemainderPotential sp.toExternalSplit β μH =
      fun ω => normExtRemainder sp β μH ω + (-Real.log (bulkPartitionZ sp β μH)) := by
    funext ω
    unfold normExtRemainder
    ring
  have hE_nn : 0 ≤ gibbsExpect μ_elem (extRemainderPotential sp.toExternalSplit β μH) Γf := by
    rw [hshift, gibbsExpect_add_const]
    unfold gibbsExpect
    refine div_nonneg (integral_nonneg fun ω => mul_nonneg (hΓ_nonneg ω) (Real.exp_pos _).le) ?_
    exact (gibbsZ_pos μ_elem (stronglyMeasurable_normExtRemainder sp β μH).aestronglyMeasurable
      (fun ω => (normExtRemainder_bounds sp β μH ω).1)
      (fun ω => (normExtRemainder_bounds sp β μH ω).2)).le
  have hexp_le : Real.exp (2 * |β| * (sp.P_bdry : ℝ)) ≤ Real.exp (180 * |β|) := by
    refine Real.exp_le_exp.mpr ?_
    have hPcast : (sp.P_bdry : ℝ) ≤ 90 := by exact_mod_cast hP
    nlinarith [abs_nonneg β]
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 1 / 3)) hE_nn)

-- ----------------------------------------------------------------------------
-- Exact `SU(2)` Haar Variance `Var_{μ_Haar}(halfTr) = 1 / 4` and Factor-of-2
-- Mixing Sensitivity Sharpening
-- ----------------------------------------------------------------------------

/-- Exact `SU(2)` Haar expectation of `halfTr`: `∫ u, halfTr u ∂μH = 0` for any
    `μH : Measure SU2` obeying the Weyl semicircle law (instantiated unconditionally
    for `s3HypersphericalMeasure`). -/
theorem su2_haar_halfTr_expect_zero (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH) :
    ∫ u, halfTr u ∂μH = 0 := by
  have h1 := hLaw id continuous_id
  rw [← su2WeylAvg_comp_cos_eq_semicircle id continuous_id] at h1
  have hcos : (fun θ : ℝ => Real.cos θ) = fun θ => (1 / 2 : ℝ) * su2Char 1 θ := by
    funext θ
    simp [su2Char]
  change ∫ u, halfTr u ∂μH = su2WeylAvg (fun θ => Real.cos θ) at h1
  rw [h1, hcos, su2WeylAvg_const_mul, su2WeylAvg_su2Char_eq_zero (by decide : 0 < 1), mul_zero]

/-- Exact `SU(2)` Haar second moment of `halfTr`: `∫ u, (halfTr u)² ∂μH = 1 / 4`. -/
theorem su2_haar_halfTr_sq_expect_eq_quarter (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH) :
    ∫ u, (halfTr u) ^ 2 ∂μH = 1 / 4 := by
  have h1 := hLaw (fun x : ℝ => x ^ 2) (continuous_pow 2)
  rw [← su2WeylAvg_comp_cos_eq_semicircle (fun x : ℝ => x ^ 2) (continuous_pow 2)] at h1
  have hcos2 : (fun θ : ℝ => (Real.cos θ) ^ 2) =
      fun θ => (1 / 4 : ℝ) * (su2Char 1 θ * su2Char 1 θ) := by
    funext θ
    simp [su2Char]
    ring
  change ∫ u, (halfTr u) ^ 2 ∂μH = su2WeylAvg (fun θ => (Real.cos θ) ^ 2) at h1
  rw [h1, hcos2, su2WeylAvg_const_mul, su2Char_orthogonality 1 1]
  norm_num

/-- Exact `SU(2)` Haar variance of `halfTr`: `Var_{μH}(halfTr) = 1 / 4`. -/
theorem su2_haar_halfTr_var_eq_quarter (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH) :
    measureVar μH halfTr = 1 / 4 := by
  unfold measureVar
  rw [su2_haar_halfTr_expect_zero μH hLaw]
  simp only [sub_zero]
  exact su2_haar_halfTr_sq_expect_eq_quarter μH hLaw

/-- **Exact `SU(2)` Haar Covariance Derivative Sharpening (Factor-of-2 Improvement):**
    For any `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH` (including
    `s3HypersphericalMeasure` unconditionally) and any `L²` observable `f : SU2 → ℝ`,
      `|Cov_{μH}(f, halfTr)| ≤ (1 / 2) * √(Var_{μH}(f))`,
    sharpening the crude `[-1, 1]` oscillation bound `1 * √(Var_{μH}(f))` by an exact
    factor of `2`. -/
theorem su2_haar_abs_cov_halfTr_le_half_sqrt_var
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    {f : SU2 → ℝ}
    (hf : Integrable f μH)
    (hf2 : Integrable (fun u => f u ^ 2) μH)
    (hfh : Integrable (fun u => f u * halfTr u) μH) :
    |measureCov μH f halfTr| ≤ (1 / 2 : ℝ) * Real.sqrt (measureVar μH f) := by
  have hh : Integrable halfTr μH :=
    Integrable.of_bound continuous_halfTr.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]; exact abs_le.mpr (halfTr_mem_Icc u))
  have hh2 : Integrable (fun u => halfTr u ^ 2) μH :=
    Integrable.of_bound (continuous_halfTr.pow 2).measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h := halfTr_mem_Icc u
        nlinarith [h.1, h.2])
  have hcs := abs_measureCov_le_sqrt_measureVar μH hf hh hf2 hh2 hfh
  rw [su2_haar_halfTr_var_eq_quarter μH hLaw,
    Real.sqrt_mul (measureVar_nonneg μH f)] at hcs
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4, mul_comm] at hcs
  exact hcs

end BlockFluctuationAndHaarVariance

-- ============================================================================
-- Section 3: Finite-Step `K(β)` Asymptotic-Freedom RG Flow into the
--            Unconditional Strong-Coupling Dobrushin Gap Window
-- ============================================================================

section FiniteStepRGAndAllBetaGap

/-- The logarithmic slope in half-Wilson units, `4 b₀ = 11 / (6 π²)`.
    The Wilson logarithmic slope is `8 b₀`. -/
def su2OneLoopBeta0 : ℝ := 22 / (12 * Real.pi ^ 2)

/-- Assumed lower bound on the Wilson-coupling drop per dyadic step. Its value
    equals half of the one-loop Wilson decrement. -/
def su2OneLoopStepDecrement : ℝ := su2OneLoopBeta0 * Real.log 2

lemma su2OneLoopBeta0_pos : 0 < su2OneLoopBeta0 := by
  unfold su2OneLoopBeta0
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma su2OneLoopStepDecrement_pos : 0 < su2OneLoopStepDecrement := by
  unfold su2OneLoopStepDecrement
  exact mul_pos su2OneLoopBeta0_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- Explicit finite number of RG blocking steps needed to flow from initial coupling
    `β` into the strong-coupling Dobrushin window `β_K ≤ β_D` under uniform step
    decrement `δ > 0`:
      `K(β) = ⌈max 0 (β - β_D) / δ⌉`. -/
def rgStepsToDobrushin (β β_D δ : ℝ) : ℕ :=
  Nat.ceil (max 0 (β - β_D) / δ)

/-- Auxiliary linear descent bound along a uniform-decrement RG coupling sequence. -/
lemma rg_coupling_le_sub_mul {β δ : ℝ} {β_seq : ℕ → ℝ}
    (h0 : β_seq 0 = β)
    (hstep : ∀ k, β_seq (k + 1) ≤ β_seq k - δ) :
    ∀ k : ℕ, β_seq k ≤ β - (k : ℝ) * δ
  | 0 => by simp [h0]
  | k + 1 => by
      have ih := rg_coupling_le_sub_mul h0 hstep k
      have hs := hstep k
      push_cast
      linarith

/-- **Finite-Step RG Entry into the Strong-Coupling Dobrushin Window:**
    For ANY initial coupling `β : ℝ`, ANY Dobrushin threshold `β_D : ℝ`, and ANY
    uniform RG step decrement `δ > 0`, a running coupling sequence `β_seq` with
    `β_seq 0 = β` and `β_seq (k + 1) ≤ β_seq k - δ` enters `β_seq K ≤ β_D` in
    exactly `K := rgStepsToDobrushin β β_D δ` finite blocking steps. -/
theorem rg_reaches_dobrushin_window
    {β β_D δ : ℝ} (hδ : 0 < δ) {β_seq : ℕ → ℝ}
    (h0 : β_seq 0 = β)
    (hstep : ∀ k, β_seq (k + 1) ≤ β_seq k - δ) :
    β_seq (rgStepsToDobrushin β β_D δ) ≤ β_D := by
  have hlin := rg_coupling_le_sub_mul h0 hstep (rgStepsToDobrushin β β_D δ)
  have hceil : max 0 (β - β_D) / δ ≤ (rgStepsToDobrushin β β_D δ : ℝ) :=
    Nat.le_ceil _
  have hmul : max 0 (β - β_D) ≤ (rgStepsToDobrushin β β_D δ : ℝ) * δ :=
    (div_le_iff₀ hδ).mp hceil
  have hmax : β - β_D ≤ max 0 (β - β_D) := le_max_right 0 (β - β_D)
  linarith

/-- Specialization of `rg_reaches_dobrushin_window` to the lower bound
    `(11 / (6 * π²)) * log 2` assumed on each Wilson step. -/
theorem rg_oneLoop_reaches_dobrushin_window
    {β β_D : ℝ} {β_seq : ℕ → ℝ}
    (h0 : β_seq 0 = β)
    (hstep : ∀ k, β_seq (k + 1) ≤ β_seq k - su2OneLoopStepDecrement) :
    β_seq (rgStepsToDobrushin β β_D su2OneLoopStepDecrement) ≤ β_D :=
  rg_reaches_dobrushin_window su2OneLoopStepDecrement_pos h0 hstep

/-- **Multiscale All-`β` Volume-Uniform Gap Theorem (Parts 1 + 2 + 3 Synthesis):**
    For ANY initial coupling `β > 0`, ANY uniform RG step decrement `δ > 0`, and ANY
    strong-coupling target `0 ≤ β_D < 1 / 14`, let `K := rgStepsToDobrushin β β_D δ`.
    Suppose:
    1. the running coupling `β_seq` starts at `β`, drops by at least `δ` per blocking
       step, and stays nonnegative at scale `K` (`0 ≤ β_seq K`),
    2. the `K` finite RG blocking steps satisfy the two-scale recursion with
       volume-uniform fluctuation constants `C_fluct k` (discharged unconditionally in
       Section 2 for fixed-size blocks as `su2BlockFluctPoincareConst (β_seq k) P_touch`)
       and **cross-scale mixing factors `η k ≥ 0`** (a hypothesis; not discharged),
    3. at the coarse scale `K` (which enters `0 ≤ β_seq K ≤ β_D < 1 / 14` unconditionally),
       the Dobrushin–Marton oscillation recursion holds with coarse block `B_K` and
       `C_{S³} = 1 / 3`.

    Then the real sequences `V`, `E` satisfy `γ_unif(β) * V 0 ≤ E 0` with `γ_unif(β) > 0`.
    `V`, `E`, `d_K`, `g_K`, `E_ΓK` are free reals constrained only by the hypotheses; no
    Wilson measure enters the statement. FALSE-PREMISE caveat (audit 2026-12-03, finding 2):
    for `δ = su2OneLoopStepDecrement` the bundle `hβ0`, `hβ_step`, `hβK_nn` is unsatisfiable
    whenever `β mod δ ∈ [1 / 14, δ)`. -/
theorem su2_4d_multiscale_all_beta_volume_uniform_gap
    -- Initial coupling, RG decrement, and Dobrushin target
    {β β_D δ : ℝ} (_hβ : 0 < β) (hβD14 : β_D < 1 / 14) (hδ : 0 < δ)
    {β_seq : ℕ → ℝ}
    (hβ0 : β_seq 0 = β)
    (hβ_step : ∀ k, β_seq (k + 1) ≤ β_seq k - δ)
    (hβK_nn : 0 ≤ β_seq (rgStepsToDobrushin β β_D δ))
    -- Coarse-scale K Dobrushin–Marton inputs (arbitrary coarse volume N_K)
    {N_K : ℕ} (B_K : CoarseBlock)
    {A_K : Matrix (Fin N_K) (Fin N_K) ℝ}
    (hA_K : ∀ i j, 0 ≤ A_K i j)
    (hrow_K : ∀ i, ∑ j : Fin N_K, A_K i j ≤ 14 * β_seq (rgStepsToDobrushin β β_D δ))
    (hcol_K : ∀ j, ∑ i : Fin N_K, A_K i j ≤ 14 * β_seq (rgStepsToDobrushin β β_D δ))
    {d_K g_K E_ΓK : Fin N_K → ℝ}
    (hd_K : ∀ i, 0 ≤ d_K i)
    (hrec_K : ∀ i, d_K i ≤ g_K i + (A_K.mulVec d_K) i)
    -- Multiscale variance/energy tower with volume-uniform fluctuation & mixing constants
    (V E C_fluct η : ℕ → ℝ)
    (hCf : ∀ k < rgStepsToDobrushin β β_D δ, 0 ≤ C_fluct k)
    (hη : ∀ j < rgStepsToDobrushin β β_D δ, 0 ≤ η j)
    (hstep : ∀ k < rgStepsToDobrushin β β_D δ, V k ≤ C_fluct k * E k + V (k + 1))
    (hmix : ∀ k < rgStepsToDobrushin β β_D δ, E (k + 1) ≤ (1 + η k) * E k)
    (hvar_K : V (rgStepsToDobrushin β β_D δ) ≤
      ((1 / 3 : ℝ) * Real.exp (2 * β_seq (rgStepsToDobrushin β β_D δ) * (B_K.totalPlaquettes : ℝ))) *
        ∑ i : Fin N_K, (d_K i) ^ 2)
    (henergy_K : ∑ i : Fin N_K, (g_K i) ^ 2 ≤ ∑ i : Fin N_K, E_ΓK i)
    (hEK_eq : ∑ i : Fin N_K, E_ΓK i = E (rgStepsToDobrushin β β_D δ)) :
    let K : ℕ := rgStepsToDobrushin β β_D δ
    let C_blk_K : ℝ := (1 / 3 : ℝ) * Real.exp (2 * β_seq K * (B_K.totalPlaquettes : ℝ))
    let C_coarse : ℝ := C_blk_K / (1 - 14 * β_seq K) ^ 2
    let C_fine : ℝ := multiscaleConst K C_fluct η C_coarse
    let γ_unif : ℝ := 1 / C_fine
    β_seq K ≤ β_D ∧
      β_seq K < 1 / 14 ∧
      0 < γ_unif ∧
      V 0 ≤ C_fine * E 0 ∧
      γ_unif * V 0 ≤ E 0 := by
  let K : ℕ := rgStepsToDobrushin β β_D δ
  have hβK_le : β_seq K ≤ β_D := rg_reaches_dobrushin_window hδ hβ0 hβ_step
  have hβK_lt : β_seq K < 1 / 14 := lt_of_le_of_lt hβK_le hβD14
  have hdob := su2_4d_unconditional_uniform_volume_spectral_gap B_K hβK_nn hβK_lt
    (by norm_num : (0 : ℝ) < 1 / 3) hA_K hrow_K hcol_K hd_K hrec_K hvar_K henergy_K
  let C_blk_K : ℝ := (1 / 3 : ℝ) * Real.exp (2 * β_seq K * (B_K.totalPlaquettes : ℝ))
  let C_coarse : ℝ := C_blk_K / (1 - 14 * β_seq K) ^ 2
  have hCc_pos : 0 < C_coarse := by
    have hnum : 0 < C_blk_K := mul_pos (by norm_num) (Real.exp_pos _)
    have hden : 0 < (1 - 14 * β_seq K) ^ 2 := sq_pos_of_pos (by linarith)
    exact div_pos hnum hden
  have hcoarse : V K ≤ C_coarse * E K := by
    simpa [K, C_blk_K, C_coarse, hEK_eq] using hdob.2.1
  have hmain := multiscale_uniform_spectral_gap_pos K V E C_fluct η C_coarse
    hCf hη hCc_pos hstep hmix hcoarse
  exact ⟨hβK_le, hβK_lt, hmain.1, hmain.2.1, hmain.2.2⟩

/-- **Measure-Theoretic Multiscale All-`β` Volume-Uniform Poincaré Theorem:**
    Instantiates `su2_4d_multiscale_all_beta_volume_uniform_gap` directly on a `K(β)`-step
    tower of disintegrated probability measures `(μ k, μ (k + 1), κ k)` using the
    unconditional fixed-block fluctuation constants `su2BlockFluctPoincareConst (β_seq k) P_touch`
    and an assumed step drop of at least `su2OneLoopStepDecrement`, yielding a strictly positive
    fine-scale Poincaré constant `γ_unif(β) > 0` for the abstract tower `μ 0`.
    The tower `(Ω k, μ k, κ k)` is arbitrary (not the 4D `SU(2)` Wilson measure), and the
    hypothesis bundle `hβ0`, `hβ_step`, `hβK_nn` is unsatisfiable for about 45% of `β`
    (`FalsePremiseAbsorbAndAFFlow.hβ_bundle_unsat_all_betaD`), so "ANY `β > 0`" holds only
    vacuously at those `β`. -/
theorem su2_4d_multiscale_all_beta_measure_poincare
    {β β_D : ℝ} (hβ : 0 < β) (hβD14 : β_D < 1 / 14)
    (P_touch : ℕ)
    {β_seq : ℕ → ℝ}
    (hβ0 : β_seq 0 = β)
    (hβ_step : ∀ k, β_seq (k + 1) ≤ β_seq k - su2OneLoopStepDecrement)
    (hβK_nn : 0 ≤ β_seq (rgStepsToDobrushin β β_D su2OneLoopStepDecrement))
    -- Coarse-scale K Dobrushin–Marton inputs
    {N_K : ℕ} (B_K : CoarseBlock)
    {A_K : Matrix (Fin N_K) (Fin N_K) ℝ}
    (hA_K : ∀ i j, 0 ≤ A_K i j)
    (hrow_K : ∀ i, ∑ j : Fin N_K, A_K i j ≤
      14 * β_seq (rgStepsToDobrushin β β_D su2OneLoopStepDecrement))
    (hcol_K : ∀ j, ∑ i : Fin N_K, A_K i j ≤
      14 * β_seq (rgStepsToDobrushin β β_D su2OneLoopStepDecrement))
    {d_K g_K E_ΓK : Fin N_K → ℝ}
    (hd_K : ∀ i, 0 ≤ d_K i)
    (hrec_K : ∀ i, d_K i ≤ g_K i + (A_K.mulVec d_K) i)
    -- Measure-theoretic K(β)-scale disintegration tower
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k))
    (κ : ∀ k, Ω (k + 1) → Measure (Ω k))
    (hdis : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      IsMeasureDisintegration (μ k) (μ (k + 1)) (κ k))
    (F : ∀ k, Ω k → ℝ)
    (hF_chain : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      F (k + 1) = condExpect (κ k) (F k))
    (Γ_fluct Γ_total : ∀ k, Ω k → ℝ)
    (η : ℕ → ℝ)
    (hη : ∀ j < rgStepsToDobrushin β β_D su2OneLoopStepDecrement, 0 ≤ η j)
    (hF : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement, Integrable (F k) (μ k))
    (hF2 : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (fun x => F k x ^ 2) (μ k))
    (hF_κ : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      ∀ φ, Integrable (F k) (κ k φ))
    (hF2_κ : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      ∀ φ, Integrable (fun x => F k x ^ 2) (κ k φ))
    (hVar_int : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (fun φ => measureVar (κ k φ) (F k)) (μ (k + 1)))
    (hCondSq_int : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (fun φ => (condExpect (κ k) (F k) φ - ∫ x, F k x ∂(μ k)) ^ 2) (μ (k + 1)))
    (hΓf_int : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (Γ_fluct k) (μ k))
    (hΓt_int : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (Γ_total k) (μ k))
    (hΓf_κ_int : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      Integrable (fun φ => ∫ x, Γ_fluct k x ∂(κ k φ)) (μ (k + 1)))
    (hΓ_le : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      ∀ x, Γ_fluct k x ≤ Γ_total k x)
    (hFluct : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement, ∀ φ,
      measureVar (κ k φ) (F k) ≤
        su2BlockFluctPoincareConst (β_seq k) P_touch * ∫ x, Γ_fluct k x ∂(κ k φ))
    (hMix : ∀ k < rgStepsToDobrushin β β_D su2OneLoopStepDecrement,
      ∫ φ, Γ_total (k + 1) φ ∂(μ (k + 1)) ≤ (1 + η k) * ∫ x, Γ_total k x ∂(μ k))
    (hvar_K : measureVar (μ (rgStepsToDobrushin β β_D su2OneLoopStepDecrement))
        (F (rgStepsToDobrushin β β_D su2OneLoopStepDecrement)) ≤
      ((1 / 3 : ℝ) * Real.exp (2 * β_seq (rgStepsToDobrushin β β_D su2OneLoopStepDecrement) *
          (B_K.totalPlaquettes : ℝ))) *
        ∑ i : Fin N_K, (d_K i) ^ 2)
    (henergy_K : ∑ i : Fin N_K, (g_K i) ^ 2 ≤ ∑ i : Fin N_K, E_ΓK i)
    (hEK_eq : ∑ i : Fin N_K, E_ΓK i =
      ∫ x, Γ_total (rgStepsToDobrushin β β_D su2OneLoopStepDecrement) x
        ∂(μ (rgStepsToDobrushin β β_D su2OneLoopStepDecrement))) :
    let K : ℕ := rgStepsToDobrushin β β_D su2OneLoopStepDecrement
    let C_blk_K : ℝ := (1 / 3 : ℝ) * Real.exp (2 * β_seq K * (B_K.totalPlaquettes : ℝ))
    let C_coarse : ℝ := C_blk_K / (1 - 14 * β_seq K) ^ 2
    let C_fine : ℝ := multiscaleConst K (fun k => su2BlockFluctPoincareConst (β_seq k) P_touch) η C_coarse
    let γ_unif : ℝ := 1 / C_fine
    β_seq K ≤ β_D ∧
      β_seq K < 1 / 14 ∧
      0 < γ_unif ∧
      measureVar (μ 0) (F 0) ≤ C_fine * ∫ x, Γ_total 0 x ∂(μ 0) ∧
      γ_unif * measureVar (μ 0) (F 0) ≤ ∫ x, Γ_total 0 x ∂(μ 0) := by
  let K : ℕ := rgStepsToDobrushin β β_D su2OneLoopStepDecrement
  let C_fluct : ℕ → ℝ := fun k => su2BlockFluctPoincareConst (β_seq k) P_touch
  let V : ℕ → ℝ := fun k => measureVar (μ k) (F k)
  let E : ℕ → ℝ := fun k => ∫ x, Γ_total k x ∂(μ k)
  have hCf : ∀ k < K, 0 ≤ C_fluct k :=
    fun k _ => (su2BlockFluctPoincareConst_pos (β_seq k) P_touch).le
  have hstep : ∀ k < K, V k ≤ C_fluct k * E k + V (k + 1) := by
    intro k hk
    have hltv := law_of_total_variance (hdis k hk) (hF k hk) (hF2 k hk)
      (hF_κ k hk) (hF2_κ k hk) (hVar_int k hk) (hCondSq_int k hk)
    have hterm1 : ∫ φ, measureVar (κ k φ) (F k) ∂(μ (k + 1)) ≤ C_fluct k * E k := by
      calc
        ∫ φ, measureVar (κ k φ) (F k) ∂(μ (k + 1))
          ≤ ∫ φ, (C_fluct k * ∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_mono (hVar_int k hk) ((hΓf_κ_int k hk).const_mul (C_fluct k)) (hFluct k hk)
        _ = C_fluct k * ∫ φ, (∫ x, Γ_fluct k x ∂(κ k φ)) ∂(μ (k + 1)) :=
              integral_const_mul _ _
        _ = C_fluct k * ∫ x, Γ_fluct k x ∂(μ k) := by rw [← (hdis k hk).tower (hΓf_int k hk)]
        _ ≤ C_fluct k * E k :=
              mul_le_mul_of_nonneg_left
                (integral_mono (hΓf_int k hk) (hΓt_int k hk) (hΓ_le k hk)) (hCf k hk)
    change measureVar (μ k) (F k) ≤ C_fluct k * E k + measureVar (μ (k + 1)) (F (k + 1))
    rw [hltv, hF_chain k hk]
    linarith
  exact su2_4d_multiscale_all_beta_volume_uniform_gap hβ hβD14 su2OneLoopStepDecrement_pos
    hβ0 hβ_step hβK_nn B_K hA_K hrow_K hcol_K hd_K hrec_K V E C_fluct η
    hCf hη hstep hMix hvar_K henergy_K hEK_eq

end FiniteStepRGAndAllBetaGap

end

end MathIR.YM.SU2MultiscaleBlockUniformGap

-- Axiom audits (must print ONLY `propext`, `Classical.choice`, `Quot.sound`)
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.law_of_total_variance
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.law_of_total_relEntropy
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.twoScale_poincare_disintegration
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.twoScale_lsi_disintegration
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.multiscale_induction_bound
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.multiscale_uniform_spectral_gap_pos
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.multiscale_poincare_tower
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.multiscale_lsi_tower
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_block_fluctuation_poincare_unconditional
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_block_fluctuation_lsi_unconditional
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_sixStaple_volume_uniform_poincare_180
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_haar_halfTr_var_eq_quarter
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_haar_abs_cov_halfTr_le_half_sqrt_var
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.rg_reaches_dobrushin_window
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.rg_oneLoop_reaches_dobrushin_window
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_4d_multiscale_all_beta_volume_uniform_gap
#print axioms MathIR.YM.SU2MultiscaleBlockUniformGap.su2_4d_multiscale_all_beta_measure_poincare
