/-
  MathIR/YM/SU2ExitAssistedPoincareAndSlabHGRBridge.lean
  ------------------------------------------------------
  P0 Exit-Assisted Good-to-Bad Poincaré & 2^j-Thick 4D Slab HGR Relativistic Coercivity Bridge
  (2026-12-02, Lean 4.32.0):
  1. Exact 4-Line Exit-Assisted Good-to-Bad Poincaré Inequality on Actual `groundStateMeasure E`
     and `doobMarkovOp E` (Zero `κ_bad⁻¹`, Zero `N_j` Volume Factor) + Unconditional Instantiation
     with `SU2UnitaryTraceChessboardEscapeBridge.killedDoobP_l2NormSq_le_chessboard`.
  2. Zero-`ψ₀` `2^j`-Thick 4D Slab HGR Relativistic Coercivity (`V_j ≤ ((3/2)/(1 - ρ_slab²)) * doobDissip E (2^j) f`)
     plus Direct Operator-Level 2-Slice HGR Relativistic Coercivity on `(Cfg, π)`.
  3. End-to-End Wiring into `SU2MultiscaleEigenDyadicCompressionBridge.wilson_multiscale_dyadic_to_coarse_gap_closure`,
     delivering an Explicit `J`-Independent Physical Spectral Gap from Uniform Slab HGR + Terminal
     Coarse Gap (Zero `J` Log Loss, Zero `ψ₀`, Zero `κ_bad⁻¹`).

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (exit-assisted good-to-bad Poincaré inequality with unconditional
    unitary-trace chessboard killed-gap discharge, 2^j-thick slab HGR relativistic coercivity,
    and end-to-end J-independent multiscale spectral-gap closure).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the good-region Poincaré constant `κ_good` on the actual 4D SU(2) Wilson law
    or tensorize the exit-assisted bound across `N_j` coupled coarse blocks at scales `j ≥ 1`.
  - Does NOT prove the uniform nonlinear 4D SU(2) slab HGR bound `ρ_slab j ≤ ρ_max < 1` or the
    slab conditional-variance comparison across running scales `β_j`.
  - Does NOT prove the non-Abelian terminal coarse spectral gap `C_term = O(1)` on `V_terminal`
    (which is where 4D SU(2) separates from gapless 4D U(1)).
  - Does NOT construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.VacuumThreeSliceLawWitness
import MathIR.YM.SU2PinnedSliceHGRRelayBridge
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2DoobEvenPowerCoercivity

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2PinnedSliceHGRRelay
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2DoobMultiStepLyapunovKilled

namespace MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR

noncomputable section

-- ============================================================================
-- Section 1: Exit-Assisted Good-to-Bad Poincaré Theorem (Zero `κ_bad⁻¹`, Zero `N_j`)
--            & Unconditional Unitary-Trace Chessboard Instantiation
-- ============================================================================

section ExitAssistedPoincare

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)

/-- Helper: `doobDissip E 1 h = l2NormSq π h - l2Inner π h (P h)`. -/
lemma doobDissip_one_eq_norm_sub_inner (E : PrincipalEigenpair (spatialTorus3D L) β)
    (h : BoundedMeasurableObs Cfg) :
    doobDissip E 1 h =
      l2NormSq (groundStateMeasure E) h -
        l2Inner (groundStateMeasure E) h (doobMarkovOp E h) := by
  let π := groundStateMeasure E
  unfold doobDissip l2Inner l2NormSq
  have hpt : (fun U => h U * (h - doobMarkovOp E h) U) =
      fun U => (h U) ^ 2 - (h * doobMarkovOp E h) U := by
    ext U; change h U * (h U - doobMarkovOp E h U) = (h U) ^ 2 - h U * doobMarkovOp E h U; ring
  rw [Function.iterate_one, hpt,
    integral_sub ((memLp_boundedObs (μ := π) h).integrable_sq)
      ((h * doobMarkovOp E h).integrable π)]
  rfl

/-- Constant-shift invariance of `doobDissip E 1`:
    `doobDissip E 1 (f - c • 1) = doobDissip E 1 f`. -/
theorem doobDissip_one_sub_const (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (c : ℝ) :
    doobDissip E 1 (f - c • (1 : BoundedMeasurableObs Cfg)) = doobDissip E 1 f := by
  let π := groundStateMeasure E
  have hPc : doobMarkovOp E (c • (1 : BoundedMeasurableObs Cfg)) = c • (1 : BoundedMeasurableObs Cfg) := by
    rw [map_smul, doobMarkovOp_one]
  have hdiff : (f - c • (1 : BoundedMeasurableObs Cfg)) -
        doobMarkovOp E (f - c • (1 : BoundedMeasurableObs Cfg)) =
      f - doobMarkovOp E f := by
    rw [map_sub, hPc]
    ext U
    change (f U - c * 1) - (doobMarkovOp E f U - c * 1) = f U - doobMarkovOp E f U
    ring
  unfold doobDissip l2Inner
  rw [Function.iterate_one, hdiff]
  have hsplit : (fun U => (f - c • (1 : BoundedMeasurableObs Cfg)) U * (f - doobMarkovOp E f) U) =
      fun U => (f * (f - doobMarkovOp E f)) U - c * (f - doobMarkovOp E f) U := by
    ext U
    change (f U - c * 1) * (f U - doobMarkovOp E f U) =
      f U * (f U - doobMarkovOp E f U) - c * (f U - doobMarkovOp E f U)
    ring
  rw [hsplit, integral_sub ((f * (f - doobMarkovOp E f)).integrable π)
    (((f - doobMarkovOp E f).integrable π).const_mul c), integral_const_mul]
  have hzero : ∫ U, (f - doobMarkovOp E f) U ∂π = 0 := by
    have hsub : (fun U => (f - doobMarkovOp E f) U) = fun U => f U - doobMarkovOp E f U := rfl
    rw [hsub, integral_sub (f.integrable π) ((doobMarkovOp E f).integrable π),
      integral_doobMarkovOp E f, sub_self]
  rw [hzero, mul_zero, sub_zero]
  rfl

/-- Exact single-step kernel representation of `doobDissip E 1 h`:
    `doobDissip E 1 h = (1 / 2) * ∫ U, (∫ V, (h U - h V)² ∂(doobKernelK E U)) ∂π`. -/
theorem doobDissip_one_eq_half_double_integral (E : PrincipalEigenpair (spatialTorus3D L) β)
    (h : BoundedMeasurableObs Cfg) :
    doobDissip E 1 h =
      (1 / 2 : ℝ) *
        ∫ U, (∫ V, (h U - h V) ^ 2 ∂(doobKernelK E U)) ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  have hinner : ∀ U : Cfg,
      ∫ V, (h U - h V) ^ 2 ∂(doobKernelK E U) =
        (h U) ^ 2 - 2 * h U * doobMarkovOp E h U + doobMarkovOp E (h * h) U := by
    intro U
    have hexp : (fun V => (h U - h V) ^ 2) =
        fun V => ((h U) ^ 2 - (2 * h U) * h V) + (h * h) V := by
      ext V; change (h U - h V) ^ 2 = ((h U) ^ 2 - 2 * h U * h V) + h V * h V; ring
    have h1 : Integrable (fun _ : Cfg => (h U) ^ 2) (doobKernelK E U) := integrable_const _
    have h2 : Integrable (fun V => (2 * h U) * h V) (doobKernelK E U) :=
      (h.integrable _).const_mul (2 * h U)
    have h3 : Integrable (fun V => (h * h) V) (doobKernelK E U) := (h * h).integrable _
    have hconst : ∫ _V, (h U) ^ 2 ∂(doobKernelK E U) = (h U) ^ 2 := by
      have h1_int := integral_doobKernelK E (1 : BoundedMeasurableObs Cfg) U
      rw [doobMarkovOp_one] at h1_int
      have h1_val : ∫ _V, (1 : ℝ) ∂(doobKernelK E U) = 1 := h1_int
      have hsc : (fun _ : Cfg => (h U) ^ 2) = fun _ => (h U) ^ 2 * (1 : ℝ) := by ext; ring
      rw [hsc, integral_const_mul, h1_val, mul_one]
    have h12 : Integrable (fun V => (h U) ^ 2 - (2 * h U) * h V) (doobKernelK E U) := h1.sub h2
    rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
      hconst, integral_doobKernelK E h U, integral_doobKernelK E (h * h) U]
  simp_rw [hinner]
  have hint1 : Integrable (fun U => (h U) ^ 2) π := (memLp_boundedObs (μ := π) h).integrable_sq
  have hint2 : Integrable (fun U => 2 * h U * doobMarkovOp E h U) π := by
    have heq : (fun U => 2 * h U * doobMarkovOp E h U) =
        fun U => 2 * (h * doobMarkovOp E h) U := by
      ext U; change _ = 2 * (h U * doobMarkovOp E h U); ring
    rw [heq]; exact ((h * doobMarkovOp E h).integrable π).const_mul 2
  have hint3 : Integrable (fun U => doobMarkovOp E (h * h) U) π :=
    (doobMarkovOp E (h * h)).integrable π
  have hint12 : Integrable (fun U => (h U) ^ 2 - 2 * h U * doobMarkovOp E h U) π := hint1.sub hint2
  rw [integral_add hint12 hint3, integral_sub hint1 hint2]
  have h2eq : ∫ U, 2 * h U * doobMarkovOp E h U ∂π =
      2 * l2Inner π h (doobMarkovOp E h) := by
    have heq : (fun U => 2 * h U * doobMarkovOp E h U) =
        fun U => 2 * (h * doobMarkovOp E h) U := by
      ext U; change _ = 2 * (h U * doobMarkovOp E h U); ring
    rw [heq, integral_const_mul]; rfl
  have h3eq : ∫ U, doobMarkovOp E (h * h) U ∂π = l2NormSq π h := by
    rw [integral_doobMarkovOp E (h * h)]
    unfold l2NormSq
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change h U * h U = (h U) ^ 2; ring
  have h1eq : ∫ U, (h U) ^ 2 ∂π = l2NormSq π h := rfl
  rw [h1eq, h2eq, h3eq, doobDissip_one_eq_norm_sub_inner]
  ring

/-- **Key Exit-Assisted Dirichlet Domination on `B`:**
    For any measurable `B ⊆ Cfg` and any `g : BoundedMeasurableObs Cfg`, setting `g_B = 1_B * g`:
    `doobDissip E 1 g_B ≤ 2 * doobDissip E 1 g + 2 * ∫ U in Bᶜ, (P 1_B)(U) * (g U)² ∂π`.
    Uses the pointwise inequality `(g_B U - g_B V)² ≤ 2(g U - g V)² + 2·1_B(U)·1_{Bᶜ}(V)·g(V)² + 2·1_{Bᶜ}(U)·1_B(V)·g(U)²`
    and exact self-adjointness of `doobMarkovOp E`. -/
theorem doobDissip_one_indObs_mul_le (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set Cfg) (hB : MeasurableSet B) (g : BoundedMeasurableObs Cfg) :
    doobDissip E 1 (indObs B hB * g) ≤
      2 * doobDissip E 1 g +
        2 * ∫ U in Bᶜ, doobMarkovOp E (indObs B hB) U * (g U) ^ 2 ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  let iB := indObs B hB
  let iG := indObs Bᶜ hB.compl
  let gB := iB * g
  -- Pointwise pair inequality for all U, V
  have hpt : ∀ U V : Cfg,
      (gB U - gB V) ^ 2 ≤
        2 * (g U - g V) ^ 2 +
          2 * (iB U * (iG * (g * g)) V) +
          2 * ((iG * (g * g)) U * iB V) := by
    intro U V
    change (iB U * g U - iB V * g V) ^ 2 ≤
      2 * (g U - g V) ^ 2 +
        2 * (iB U * (iG V * (g V * g V))) +
        2 * ((iG U * (g U * g U)) * iB V)
    by_cases hU : U ∈ B <;> by_cases hV : V ∈ B
    · have hU' : U ∉ Bᶜ := fun h => h hU
      have hV' : V ∉ Bᶜ := fun h => h hV
      simp only [iB, iG, indObs_apply, Set.indicator_of_mem hU, Set.indicator_of_mem hV,
        Set.indicator_of_notMem hU', Set.indicator_of_notMem hV']
      nlinarith [sq_nonneg (g U - g V)]
    · have hU' : U ∉ Bᶜ := fun h => h hU
      have hV' : V ∈ Bᶜ := hV
      simp only [iB, iG, indObs_apply, Set.indicator_of_mem hU, Set.indicator_of_notMem hV,
        Set.indicator_of_notMem hU', Set.indicator_of_mem hV']
      nlinarith [sq_nonneg (g U - 2 * g V)]
    · have hU' : U ∈ Bᶜ := hU
      have hV' : V ∉ Bᶜ := fun h => h hV
      simp only [iB, iG, indObs_apply, Set.indicator_of_notMem hU, Set.indicator_of_mem hV,
        Set.indicator_of_mem hU', Set.indicator_of_notMem hV']
      nlinarith [sq_nonneg (2 * g U - g V)]
    · have hU' : U ∈ Bᶜ := hU
      have hV' : V ∈ Bᶜ := hV
      simp only [iB, iG, indObs_apply, Set.indicator_of_notMem hU, Set.indicator_of_notMem hV,
        Set.indicator_of_mem hU', Set.indicator_of_mem hV']
      nlinarith [sq_nonneg (g U - g V)]
  -- Integrate in V wrt `doobKernelK E U`
  have hint_V_sq : ∀ (h : BoundedMeasurableObs Cfg) (U : Cfg),
      Integrable (fun V => (h U - h V) ^ 2) (doobKernelK E U) := by
    intro h U
    have hexp : (fun V => (h U - h V) ^ 2) =
        fun V => ((h U) ^ 2 - (2 * h U) * h V) + (h * h) V := by
      ext V; change _ = _ + h V * h V; ring
    rw [hexp]
    exact ((integrable_const _).sub ((h.integrable _).const_mul _)).add ((h * h).integrable _)
  have hstep_U : ∀ U : Cfg,
      ∫ V, (gB U - gB V) ^ 2 ∂(doobKernelK E U) ≤
        2 * (∫ V, (g U - g V) ^ 2 ∂(doobKernelK E U)) +
          2 * (iB U * doobMarkovOp E (iG * (g * g)) U) +
          2 * ((iG * (g * g)) U * doobMarkovOp E iB U) := by
    intro U
    have hL := hint_V_sq gB U
    have hR1 : Integrable (fun V => 2 * (g U - g V) ^ 2) (doobKernelK E U) :=
      (hint_V_sq g U).const_mul 2
    have hR2 : Integrable (fun V => 2 * (iB U * (iG * (g * g)) V)) (doobKernelK E U) :=
      (((iG * (g * g)).integrable _).const_mul (iB U)).const_mul 2
    have hR3 : Integrable (fun V => 2 * ((iG * (g * g)) U * iB V)) (doobKernelK E U) :=
      ((iB.integrable _).const_mul ((iG * (g * g)) U)).const_mul 2
    have hR12 : Integrable (fun V => 2 * (g U - g V) ^ 2 + 2 * (iB U * (iG * (g * g)) V))
        (doobKernelK E U) := hR1.add hR2
    have hR123 : Integrable (fun V => (2 * (g U - g V) ^ 2 + 2 * (iB U * (iG * (g * g)) V)) +
        2 * ((iG * (g * g)) U * iB V)) (doobKernelK E U) := hR12.add hR3
    have hmono := integral_mono hL hR123 (hpt U)
    rw [integral_add hR12 hR3, integral_add hR1 hR2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_doobKernelK E (iG * (g * g)) U, integral_doobKernelK E iB U] at hmono
    exact hmono
  -- Integrability in U wrt `π`
  have hint_U_sq : ∀ (h : BoundedMeasurableObs Cfg),
      Integrable (fun U => ∫ V, (h U - h V) ^ 2 ∂(doobKernelK E U)) π := by
    intro h
    have heq : (fun U => ∫ V, (h U - h V) ^ 2 ∂(doobKernelK E U)) =
        fun U => ((h * h) U - 2 * (h * doobMarkovOp E h) U) + doobMarkovOp E (h * h) U := by
      ext U
      have hexp : (fun V => (h U - h V) ^ 2) =
          fun V => ((h U) ^ 2 - (2 * h U) * h V) + (h * h) V := by
        ext V; change _ = _ + h V * h V; ring
      have h1 : Integrable (fun _ : Cfg => (h U) ^ 2) (doobKernelK E U) := integrable_const _
      have h2 : Integrable (fun V => (2 * h U) * h V) (doobKernelK E U) :=
        (h.integrable _).const_mul (2 * h U)
      have h3 : Integrable (fun V => (h * h) V) (doobKernelK E U) := (h * h).integrable _
      have h12 : Integrable (fun V => (h U) ^ 2 - (2 * h U) * h V) (doobKernelK E U) := h1.sub h2
      have hconst : ∫ _V, (h U) ^ 2 ∂(doobKernelK E U) = (h U) ^ 2 := by
        have h1_int := integral_doobKernelK E (1 : BoundedMeasurableObs Cfg) U
        rw [doobMarkovOp_one] at h1_int
        have h1_val : ∫ _V, (1 : ℝ) ∂(doobKernelK E U) = 1 := h1_int
        have hsc : (fun _ : Cfg => (h U) ^ 2) = fun _ => (h U) ^ 2 * (1 : ℝ) := by ext; ring
        rw [hsc, integral_const_mul, h1_val, mul_one]
      rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        hconst, integral_doobKernelK E h U, integral_doobKernelK E (h * h) U]
      change _ = (h U * h U - 2 * (h U * doobMarkovOp E h U)) + _
      ring
    rw [heq]
    exact (((h * h).integrable π).sub (((h * doobMarkovOp E h).integrable π).const_mul 2)).add
      ((doobMarkovOp E (h * h)).integrable π)
  have hU1 : Integrable (fun U => 2 * ∫ V, (g U - g V) ^ 2 ∂(doobKernelK E U)) π :=
    (hint_U_sq g).const_mul 2
  have hU2 : Integrable (fun U => 2 * (iB U * doobMarkovOp E (iG * (g * g)) U)) π :=
    ((iB * doobMarkovOp E (iG * (g * g))).integrable π).const_mul 2
  have hU3 : Integrable (fun U => 2 * ((iG * (g * g)) U * doobMarkovOp E iB U)) π :=
    (((iG * (g * g)) * doobMarkovOp E iB).integrable π).const_mul 2
  have hU12 : Integrable (fun U => 2 * (∫ V, (g U - g V) ^ 2 ∂(doobKernelK E U)) +
      2 * (iB U * doobMarkovOp E (iG * (g * g)) U)) π := hU1.add hU2
  have hU123 : Integrable (fun U => (2 * (∫ V, (g U - g V) ^ 2 ∂(doobKernelK E U)) +
      2 * (iB U * doobMarkovOp E (iG * (g * g)) U)) +
      2 * ((iG * (g * g)) U * doobMarkovOp E iB U)) π := hU12.add hU3
  have hint_all := integral_mono (hint_U_sq gB) hU123 hstep_U
  rw [integral_add hU12 hU3, integral_add hU1 hU2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_all
  -- Identify both boundary integrals with `∫ U in Bᶜ, (P iB U) * (g U)² ∂π` via self-adjointness!
  have hbd2 : ∫ U, iB U * doobMarkovOp E (iG * (g * g)) U ∂π =
      ∫ U in Bᶜ, doobMarkovOp E iB U * (g U) ^ 2 ∂π := by
    have hsa : l2Inner π iB (doobMarkovOp E (iG * (g * g))) =
        l2Inner π (doobMarkovOp E iB) (iG * (g * g)) :=
      doobMarkovOp_selfAdjoint E iB (iG * (g * g))
    change l2Inner π iB (doobMarkovOp E (iG * (g * g))) = _
    rw [hsa]
    unfold l2Inner
    rw [← integral_indicator hB.compl]
    congr 1; ext U
    change doobMarkovOp E iB U * (iG U * (g U * g U)) =
      Bᶜ.indicator (fun U => doobMarkovOp E iB U * (g U) ^ 2) U
    by_cases hU : U ∈ Bᶜ
    · simp only [iG, indObs_apply, Set.indicator_of_mem hU]; ring
    · simp only [iG, indObs_apply, Set.indicator_of_notMem hU]; ring
  have hbd3 : ∫ U, (iG * (g * g)) U * doobMarkovOp E iB U ∂π =
      ∫ U in Bᶜ, doobMarkovOp E iB U * (g U) ^ 2 ∂π := by
    rw [← integral_indicator hB.compl]
    congr 1; ext U
    change (iG U * (g U * g U)) * doobMarkovOp E iB U =
      Bᶜ.indicator (fun U => doobMarkovOp E iB U * (g U) ^ 2) U
    by_cases hU : U ∈ Bᶜ
    · simp only [iG, indObs_apply, Set.indicator_of_mem hU]; ring
    · simp only [iG, indObs_apply, Set.indicator_of_notMem hU]; ring
  rw [hbd2, hbd3] at hint_all
  rw [doobDissip_one_eq_half_double_integral E gB, doobDissip_one_eq_half_double_integral E g]
  linarith

/-- **Killed-Operator `L²` Contraction Implies Killed Spectral Gap on `B`:**
    If `l2NormSq π (killedDoobP E B hB (indObs B hB * g)) ≤ ρ_kill² * l2NormSq π (indObs B hB * g)`
    (`0 ≤ ρ_kill`), then `(1 - ρ_kill) * l2NormSq π (indObs B hB * g) ≤ doobDissip E 1 (indObs B hB * g)`. -/
theorem killed_gap_of_killedDoobP_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set Cfg) (hB : MeasurableSet B) (g : BoundedMeasurableObs Cfg)
    {ρ_kill : ℝ} (hρ0 : 0 ≤ ρ_kill)
    (hkill : l2NormSq (groundStateMeasure E) (killedDoobP E B hB (indObs B hB * g)) ≤
      ρ_kill ^ 2 * l2NormSq (groundStateMeasure E) (indObs B hB * g)) :
    (1 - ρ_kill) * l2NormSq (groundStateMeasure E) (indObs B hB * g) ≤
      doobDissip E 1 (indObs B hB * g) := by
  let π := groundStateMeasure E
  let gB := indObs B hB * g
  have hinner_eq : l2Inner π gB (doobMarkovOp E gB) =
      l2Inner π gB (killedDoobP E B hB gB) := by
    unfold l2Inner
    congr 1; ext U
    change (indObs B hB U * g U) * doobMarkovOp E gB U =
      (indObs B hB U * g U) * (indObs B hB U * doobMarkovOp E (indObs B hB * gB) U)
    have hidem : indObs B hB * gB = gB := by
      ext V; change indObs B hB V * (indObs B hB V * g V) = indObs B hB V * g V
      by_cases hV : V ∈ B <;> simp [indObs_apply, hV]
    rw [hidem]
    by_cases hU : U ∈ B <;> simp [indObs_apply, hU]
  have hcs := l2Inner_sq_le_l2NormSq_mul π gB (killedDoobP E B hB gB)
  have hnn : 0 ≤ l2NormSq π gB := l2NormSq_nonneg π gB
  have hsq : (l2Inner π gB (killedDoobP E B hB gB)) ^ 2 ≤ (ρ_kill * l2NormSq π gB) ^ 2 := by
    calc (l2Inner π gB (killedDoobP E B hB gB)) ^ 2
        ≤ l2NormSq π gB * l2NormSq π (killedDoobP E B hB gB) := hcs
      _ ≤ l2NormSq π gB * (ρ_kill ^ 2 * l2NormSq π gB) :=
            mul_le_mul_of_nonneg_left hkill hnn
      _ = (ρ_kill * l2NormSq π gB) ^ 2 := by ring
  have hinner_le : l2Inner π gB (killedDoobP E B hB gB) ≤ ρ_kill * l2NormSq π gB := by
    have hrhs_nn : 0 ≤ ρ_kill * l2NormSq π gB := mul_nonneg hρ0 hnn
    nlinarith [sq_nonneg (l2Inner π gB (killedDoobP E B hB gB) - ρ_kill * l2NormSq π gB)]
  rw [doobDissip_one_eq_norm_sub_inner, hinner_eq]
  linarith

/-- Helper: `centeredVar π f ≤ ∫ U, (f U - c)² ∂π` for ANY constant `c : ℝ`. -/
lemma centeredVar_le_integral_sub_const_sq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) (c : ℝ) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      ∫ U, (f U - c) ^ 2 ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  let μ := ∫ V, f V ∂π
  have hf_lp : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have h1 : Integrable (fun U => (f U - μ) ^ 2) π := (hf_lp.sub (memLp_const μ)).integrable_sq
  have h2 : Integrable (fun U => 2 * (μ - c) * (f U - μ)) π :=
    ((f.integrable π).sub (integrable_const μ)).const_mul (2 * (μ - c))
  have h3 : Integrable (fun _ : Cfg => (μ - c) ^ 2) π := integrable_const _
  have hexp : (fun U => (f U - c) ^ 2) =
      fun U => ((f U - μ) ^ 2 + 2 * (μ - c) * (f U - μ)) + (μ - c) ^ 2 := by
    ext U; ring
  have hmean0 : ∫ U, (f U - μ) ∂π = 0 := by
    rw [integral_sub (f.integrable π) (integrable_const μ), integral_const, probReal_univ, one_smul]
    exact sub_self μ
  have h12 : Integrable (fun U => (f U - μ) ^ 2 + 2 * (μ - c) * (f U - μ)) π := h1.add h2
  unfold centeredVar
  change ∫ U, (f U - μ) ^ 2 ∂π ≤ ∫ U, (f U - c) ^ 2 ∂π
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    hmean0, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg (μ - c)]

/-- **HEADLINE THEOREM 1A — Exit-Assisted Good-to-Bad Poincaré Inequality (Zero `κ_bad⁻¹`, Zero `N_j`):**
    On actual `groundStateMeasure E` and `doobMarkovOp E`, for ANY measurable partition `B`, `G = Bᶜ`,
    ANY constant `c_G : ℝ` (e.g. the good-region conditional mean `E[f | G]`), and ANY `f`:
    1. **Good-region Poincaré:** `∫ U in G, (f U - c_G)² ∂π ≤ κ_good_inv * doobDissip E 1 f`,
    2. **Transient killed gap on `B`:** `l2NormSq π (killedDoobP E B hB (1_B * (f - c_G))) ≤ ρ_kill² * l2NormSq π (1_B * (f - c_G))`
       with `0 ≤ ρ_kill < 1`,
    3. **Entry bound from `G` to `B`:** `∫ U in G, (P 1_B)(U) * (f U - c_G)² ∂π ≤ p_enter * ∫ U in G, (f U - c_G)² ∂π`
       (which holds automatically for `p_enter := 1` or any `∀ U ∈ G, P 1_B U ≤ p_enter`),
    yields:
    ```
    centeredVar (groundStateMeasure E) f ≤
      (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_kill)) + 2 / (1 - ρ_kill)) * doobDissip E 1 f
    ```
    **Completely immune to any double well or `exp(+C_dw β)` Poincaré breakdown inside `B`!** -/
theorem exitAssisted_goodToBad_poincare (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B : Set Cfg) (hB : MeasurableSet B)
    (f : BoundedMeasurableObs Cfg) (c_G : ℝ)
    {κ_good_inv ρ_kill p_enter : ℝ}
    (hρ0 : 0 ≤ ρ_kill) (hρ1 : ρ_kill < 1) (hp0 : 0 ≤ p_enter)
    (hgood : ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂(groundStateMeasure E) ≤
      κ_good_inv * doobDissip E 1 f)
    (hkill : l2NormSq (groundStateMeasure E)
        (killedDoobP E B hB (indObs B hB * (f - c_G • (1 : BoundedMeasurableObs Cfg)))) ≤
      ρ_kill ^ 2 *
        l2NormSq (groundStateMeasure E)
          (indObs B hB * (f - c_G • (1 : BoundedMeasurableObs Cfg))))
    (henter : ∫ U in Bᶜ, doobMarkovOp E (indObs B hB) U * (f U - c_G) ^ 2 ∂(groundStateMeasure E) ≤
      p_enter * ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂(groundStateMeasure E)) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_kill)) + 2 / (1 - ρ_kill)) *
        doobDissip E 1 f := by
  let π := groundStateMeasure E
  let g : BoundedMeasurableObs Cfg := f - c_G • (1 : BoundedMeasurableObs Cfg)
  have hg_apply : ∀ U, g U = f U - c_G := fun U => by
    change f U - c_G * 1 = f U - c_G; ring
  have h1mρ_pos : 0 < 1 - ρ_kill := by linarith
  have hgap := killed_gap_of_killedDoobP_l2NormSq E B hB g hρ0 hkill
  have hdom := doobDissip_one_indObs_mul_le E B hB g
  have hdiss_g : doobDissip E 1 g = doobDissip E 1 f := doobDissip_one_sub_const E f c_G
  rw [hdiss_g] at hdom
  have henter_g : ∫ U in Bᶜ, doobMarkovOp E (indObs B hB) U * (g U) ^ 2 ∂π ≤
      p_enter * ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂π := by
    have heq : ∫ U in Bᶜ, doobMarkovOp E (indObs B hB) U * (g U) ^ 2 ∂π =
        ∫ U in Bᶜ, doobMarkovOp E (indObs B hB) U * (f U - c_G) ^ 2 ∂π := by
      congr 1; ext U; rw [hg_apply U]
    rw [heq]; exact henter
  have hB_mass_eq : l2NormSq π (indObs B hB * g) = ∫ U in B, (f U - c_G) ^ 2 ∂π := by
    unfold l2NormSq
    rw [← integral_indicator hB]
    congr 1; ext U
    change (indObs B hB U * g U) ^ 2 = B.indicator (fun U => (f U - c_G) ^ 2) U
    rw [hg_apply U]
    by_cases hU : U ∈ B
    · simp [indObs_apply, hU]
    · simp [indObs_apply, hU]
  have hB_le : (1 - ρ_kill) * ∫ U in B, (f U - c_G) ^ 2 ∂π ≤
      2 * doobDissip E 1 f + 2 * p_enter * (κ_good_inv * doobDissip E 1 f) := by
    have hmul : 2 * (p_enter * ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂π) ≤
        2 * (p_enter * (κ_good_inv * doobDissip E 1 f)) := by
      have := mul_le_mul_of_nonneg_left hgood hp0
      linarith
    rw [hB_mass_eq] at hgap
    linarith
  have hB_div : ∫ U in B, (f U - c_G) ^ 2 ∂π ≤
      (2 / (1 - ρ_kill) + κ_good_inv * (2 * p_enter / (1 - ρ_kill))) * doobDissip E 1 f := by
    have hrhs : (2 / (1 - ρ_kill) + κ_good_inv * (2 * p_enter / (1 - ρ_kill))) * doobDissip E 1 f =
        (2 * doobDissip E 1 f + 2 * p_enter * (κ_good_inv * doobDissip E 1 f)) / (1 - ρ_kill) := by
      field_simp [h1mρ_pos.ne']
    rw [hrhs, le_div_iff₀ h1mρ_pos]
    linarith
  have hsplit : ∫ U, (f U - c_G) ^ 2 ∂π =
      (∫ U in B, (f U - c_G) ^ 2 ∂π) + ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂π := by
    have hint : Integrable (fun U => (f U - c_G) ^ 2) π :=
      ((memLp_boundedObs (μ := π) f).sub (memLp_const c_G)).integrable_sq
    exact (integral_add_compl hB hint).symm
  have hvar := centeredVar_le_integral_sub_const_sq E f c_G
  calc centeredVar π (fun U => f U)
      ≤ ∫ U, (f U - c_G) ^ 2 ∂π := hvar
    _ = (∫ U in B, (f U - c_G) ^ 2 ∂π) + ∫ U in Bᶜ, (f U - c_G) ^ 2 ∂π := hsplit
    _ ≤ (2 / (1 - ρ_kill) + κ_good_inv * (2 * p_enter / (1 - ρ_kill))) * doobDissip E 1 f +
          κ_good_inv * doobDissip E 1 f := add_le_add hB_div hgood
    _ = (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_kill)) + 2 / (1 - ρ_kill)) * doobDissip E 1 f := by
          ring

/-- **HEADLINE THEOREM 1B — Unconditional Chessboard Instantiation of Exit-Assisted Poincaré:**
    Directly plugs `SU2UnitaryTraceChessboardEscape.killedDoobP_l2NormSq_le_chessboard` on
    `B = badSliceSet Q ε₁` into `exitAssisted_goodToBad_poincare`, unconditionally discharging the
    killed-gap hypothesis on the actual 4D `SU(2)` Wilson measure (`L = 4m`, `β ≥ 1/30`, `ε₁ > 0`,
    nonempty `Q`, `ρ₁ := chessboardRho1 Q.card β ε₁ < 1`), with zero `ψ₀`, zero `r₀`, and zero `κ_bad⁻¹`! -/
theorem exitAssisted_goodToBad_poincare_chessboard {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (hrho_lt1 : chessboardRho1 Q.card β ε₁ < 1)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) (c_G : ℝ)
    {κ_good_inv p_enter : ℝ} (hp0 : 0 ≤ p_enter)
    (hgood : ∫ U in (badSliceSet Q ε₁)ᶜ, (f U - c_G) ^ 2 ∂(groundStateMeasure E) ≤
      κ_good_inv * doobDissip E 1 f)
    (henter : ∫ U in (badSliceSet Q ε₁)ᶜ,
        doobMarkovOp E (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)) U *
          (f U - c_G) ^ 2 ∂(groundStateMeasure E) ≤
      p_enter * ∫ U in (badSliceSet Q ε₁)ᶜ, (f U - c_G) ^ 2 ∂(groundStateMeasure E)) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      (κ_good_inv * (1 + 2 * p_enter / (1 - chessboardRho1 Q.card β ε₁)) +
        2 / (1 - chessboardRho1 Q.card β ε₁)) * doobDissip E 1 f := by
  have hβpos : 0 < β := by linarith
  have hρ0 : 0 ≤ chessboardRho1 Q.card β ε₁ := by
    unfold chessboardRho1
    have hCpos : 0 < C_chess := C_chess_pos
    positivity
  have hkill := killedDoobP_l2NormSq_le_chessboard hβ hε₁ E Q hQ
    (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) *
      (f - c_G • (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m)))))))
  exact exitAssisted_goodToBad_poincare E (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)
    f c_G hρ0 hrho_lt1 hp0 hgood hkill henter

end ExitAssistedPoincare

-- ============================================================================
-- Section 2: Zero-`ψ₀` `2^j`-Thick 4D Slab HGR Relativistic Coercivity
-- ============================================================================

section SlabHGRCoercivity

/-- **Abstract Measurable `L²` HGR-to-Conditional-Variance Coercivity:**
    On ANY probability space `(Ω, m₀, μ)` with sub-σ-algebras `m_fib, m_bdy ≤ m₀` and
    `HGRLe μ m_fib m_bdy ρ` (`0 ≤ ρ < 1`), every `m_fib`-strongly-measurable `h ∈ L²(μ)` satisfies:
    `l2Var μ h ≤ (1 / (1 - ρ²)) * ∫ ω, (h ω - μ[h | m_bdy] ω)² ∂μ`. -/
theorem hgrLe_implies_l2Var_le_condVar {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_fib m_bdy : MeasurableSpace Ω} (hm_fib : m_fib ≤ m₀) (hm_bdy : m_bdy ≤ m₀)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hHGR : HGRLe μ m_fib m_bdy ρ)
    {h : Ω → ℝ} (hh : MemLp h 2 μ) (hh_fib : StronglyMeasurable[m_fib] h) :
    l2Var μ h ≤ (1 / (1 - ρ ^ 2)) * ∫ ω, (h ω - μ[h | m_bdy] ω) ^ 2 ∂μ := by
  have hce_var : l2Var μ (μ[h | m_bdy]) ≤ ρ ^ 2 * l2Var μ h :=
    (hgrLe_iff_condExp_var_le μ hm_fib hm_bdy hρ0).mp hHGR h hh hh_fib
  have hpyth := twoStep_condExp_pythagoras (μ := μ) hm_bdy le_rfl hh (l2Mean μ h)
  have htop_ae : μ[h | m₀] =ᵐ[μ] h :=
    condExp_of_aestronglyMeasurable' le_rfl hh.aestronglyMeasurable (hh.integrable one_le_two)
  have hmean_ce : l2Mean μ (μ[h | m_bdy]) = l2Mean μ h := integral_condExp hm_bdy
  have hL : ∫ ω, (μ[h | m₀] ω - l2Mean μ h) ^ 2 ∂μ = l2Var μ h := by
    unfold l2Var
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with ω hω
    rw [hω]
  have hR1 : ∫ ω, (μ[h | m₀] ω - μ[h | m_bdy] ω) ^ 2 ∂μ =
      ∫ ω, (h ω - μ[h | m_bdy] ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with ω hω
    rw [hω]
  have hR2 : ∫ ω, (μ[h | m_bdy] ω - l2Mean μ h) ^ 2 ∂μ = l2Var μ (μ[h | m_bdy]) := by
    unfold l2Var; rw [hmean_ce]
  rw [hL, hR1, hR2] at hpyth
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hmain : (1 - ρ ^ 2) * l2Var μ h ≤ ∫ ω, (h ω - μ[h | m_bdy] ω) ^ 2 ∂μ := by linarith
  rw [one_div_mul_eq_div, le_div_iff₀ h1mρ2]
  linarith

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **HEADLINE THEOREM 2A — Zero-`ψ₀` `2^j`-Thick 4D Slab HGR Relativistic Coercivity:**
    On any `2^j`-thick 3-slice slab probability space `(Ω, μ_slab)` with middle-slice projection
    `Y0_slab : Ω → Cfg` pushing `μ_slab` to `π = groundStateMeasure E`, fibre σ-algebra `m_fib`,
    and boundary σ-algebra `m_bdy` (representing `(U_{-2^j}, U_{+2^j})`):
    if the scale-`j` fibre fluctuation `Δ_j f := π[f | m_j] - π[f | m_{j+1}]` pulled back along
    `Y0_slab` is `m_fib`-strongly-measurable, satisfies `HGRLe μ_slab m_fib m_bdy ρ_slab`
    (`0 ≤ ρ_slab < 1`), and its slab conditional variance obeys the `3/2` transfer bound
    `∫ ω, (Δ_j f (Y0_slab ω) - μ_slab[Δ_j f ∘ Y0_slab | m_bdy] ω)² ∂μ_slab ≤ (3 / 2) * doobDissip E (2 ^ j) f`,
    then:
    ```
    ∫ U, (π[f | m_j] U - π[f | m_{j+1}] U)² ∂π ≤ ((3 / 2) / (1 - ρ_slab²)) * doobDissip E (2 ^ j) f
    ```
    **Zero `ψ₀` estimates, zero `2^{2j}` diffusive blowup!** -/
theorem slab_hgr_relativistic_coercivity
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ_slab : Measure Ω) [IsProbabilityMeasure μ_slab]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (j : ℕ)
    (Y0_slab : Ω → SpatialConfig (spatialTorus3D L))
    (hY0_meas : Measurable Y0_slab)
    (hY0_map : Measure.map Y0_slab μ_slab = groundStateMeasure E)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {m_j m_j1 : MeasurableSpace (SpatialConfig (spatialTorus3D L))}
    (hm_anti : m_j1 ≤ m_j)
    (hm_j : m_j ≤ MeasurableSpace.pi)
    {m_fib m_bdy : MeasurableSpace Ω} (hm_fib : m_fib ≤ mΩ) (hm_bdy : m_bdy ≤ mΩ)
    {ρ_slab : ℝ} (hρ0 : 0 ≤ ρ_slab) (hρ1 : ρ_slab < 1)
    (hHGR : HGRLe μ_slab m_fib m_bdy ρ_slab)
    (hfib_meas : StronglyMeasurable[m_fib]
      (fun ω => (groundStateMeasure E)[fun V => f V | m_j] (Y0_slab ω) -
        (groundStateMeasure E)[fun V => f V | m_j1] (Y0_slab ω)))
    (hslab_var : ∫ ω,
        (((groundStateMeasure E)[fun V => f V | m_j] (Y0_slab ω) -
            (groundStateMeasure E)[fun V => f V | m_j1] (Y0_slab ω)) -
          μ_slab[fun ω' => (groundStateMeasure E)[fun V => f V | m_j] (Y0_slab ω') -
            (groundStateMeasure E)[fun V => f V | m_j1] (Y0_slab ω') | m_bdy] ω) ^ 2 ∂μ_slab ≤
      (3 / 2 : ℝ) * doobDissip E (2 ^ j) f) :
    ∫ U, ((groundStateMeasure E)[fun V => f V | m_j] U -
        (groundStateMeasure E)[fun V => f V | m_j1] U) ^ 2 ∂(groundStateMeasure E) ≤
      ((3 / 2 : ℝ) / (1 - ρ_slab ^ 2)) * doobDissip E (2 ^ j) f := by
  letI : MeasurableSpace (SpatialConfig (spatialTorus3D L)) := MeasurableSpace.pi
  letI : MeasurableSpace Ω := mΩ
  let π := groundStateMeasure E
  let Δ : SpatialConfig (spatialTorus3D L) → ℝ :=
    fun U => π[fun V => f V | m_j] U - π[fun V => f V | m_j1] U
  have hf_lp : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
  have hΔ_lp : MemLp Δ 2 π := (hf_lp.condExp one_le_two).sub (hf_lp.condExp one_le_two)
  have hΔ_meas : Measurable Δ :=
    ((stronglyMeasurable_condExp.mono hm_j).sub
      (stronglyMeasurable_condExp.mono (hm_anti.trans hm_j))).measurable
  -- Mean of `Δ` under `π` is 0
  have hΔ_mean : ∫ U, Δ U ∂π = 0 := by
    have h1 : Integrable (π[fun V => f V | m_j]) π := (hf_lp.condExp one_le_two).integrable one_le_two
    have h2 : Integrable (π[fun V => f V | m_j1]) π := (hf_lp.condExp one_le_two).integrable one_le_two
    change ∫ U, (π[fun V => f V | m_j] U - π[fun V => f V | m_j1] U) ∂π = 0
    rw [integral_sub h1 h2, integral_condExp hm_j, integral_condExp (hm_anti.trans hm_j), sub_self]
  -- Pullback `h := Δ ∘ Y0_slab` has `MemLp h 2 μ_slab`, `l2Mean μ_slab h = 0`, and `l2Var μ_slab h = ∫ Δ² dπ`
  have hmp : MeasurePreserving Y0_slab μ_slab π := ⟨hY0_meas, hY0_map⟩
  have hh_lp : MemLp (Δ ∘ Y0_slab) 2 μ_slab := hΔ_lp.comp_measurePreserving hmp
  have hh_mean : l2Mean μ_slab (Δ ∘ Y0_slab) = 0 := by
    unfold l2Mean
    change ∫ ω, Δ (Y0_slab ω) ∂μ_slab = 0
    rw [← integral_map hY0_meas.aemeasurable hΔ_meas.aestronglyMeasurable, hY0_map]
    exact hΔ_mean
  have hh_var : l2Var μ_slab (Δ ∘ Y0_slab) = ∫ U, (Δ U) ^ 2 ∂π := by
    unfold l2Var
    rw [hh_mean]
    simp_rw [sub_zero]
    change ∫ ω, (Δ (Y0_slab ω)) ^ 2 ∂μ_slab = ∫ U, (Δ U) ^ 2 ∂π
    rw [← integral_map hY0_meas.aemeasurable (hΔ_meas.pow_const 2).aestronglyMeasurable, hY0_map]
  have hcoerc := hgrLe_implies_l2Var_le_condVar μ_slab hm_fib hm_bdy hρ0 hρ1 hHGR hh_lp hfib_meas
  rw [hh_var] at hcoerc
  have h1mρ2 : 0 < 1 - ρ_slab ^ 2 := by nlinarith
  calc ∫ U, (Δ U) ^ 2 ∂π
      ≤ (1 / (1 - ρ_slab ^ 2)) *
          ∫ ω, (Δ (Y0_slab ω) - μ_slab[Δ ∘ Y0_slab | m_bdy] ω) ^ 2 ∂μ_slab := hcoerc
    _ ≤ (1 / (1 - ρ_slab ^ 2)) * ((3 / 2 : ℝ) * doobDissip E (2 ^ j) f) :=
          mul_le_mul_of_nonneg_left hslab_var (one_div_nonneg.mpr h1mρ2.le)
    _ = ((3 / 2 : ℝ) / (1 - ρ_slab ^ 2)) * doobDissip E (2 ^ j) f := by ring

/-- **HEADLINE THEOREM 2B — Direct Operator-Level 2-Slice HGR Relativistic Coercivity on `(Cfg, π)`:**
    Directly on `groundStateMeasure E` and `doobMarkovOp E` (zero external slab space!):
    if `l2NormSq π ((P^[2 ^ j]) h) ≤ ρ² * l2NormSq π h` (`0 ≤ ρ < 1`), then:
    1. `l2NormSq π h ≤ (1 / (1 - ρ)) * doobDissip E (2 ^ j) h` (via Cauchy–Schwarz, zero `P ≥ 0` needed),
    2. `l2NormSq π h ≤ (1 / (1 - ρ²)) * doobDissip E (2 ^ (j + 1)) h` (exact 2-slice identity). -/
theorem doobMarkovOp_hgr_relativistic_coercivity (E : PrincipalEigenpair (spatialTorus3D L) β)
    (j : ℕ) (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontr : l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[2 ^ j] h) ≤
      ρ ^ 2 * l2NormSq (groundStateMeasure E) h) :
    l2NormSq (groundStateMeasure E) h ≤ (1 / (1 - ρ)) * doobDissip E (2 ^ j) h ∧
      l2NormSq (groundStateMeasure E) h ≤ (1 / (1 - ρ ^ 2)) * doobDissip E (2 ^ (j + 1)) h := by
  let π := groundStateMeasure E
  have hnn : 0 ≤ l2NormSq π h := l2NormSq_nonneg π h
  -- Part 1: `(1 - ρ) * l2NormSq π h ≤ doobDissip E (2 ^ j) h`
  have hpart1 : l2NormSq π h ≤ (1 / (1 - ρ)) * doobDissip E (2 ^ j) h := by
    have hcs := l2Inner_sq_le_l2NormSq_mul π h ((doobMarkovOp E)^[2 ^ j] h)
    have hsq : (l2Inner π h ((doobMarkovOp E)^[2 ^ j] h)) ^ 2 ≤ (ρ * l2NormSq π h) ^ 2 := by
      calc (l2Inner π h ((doobMarkovOp E)^[2 ^ j] h)) ^ 2
          ≤ l2NormSq π h * l2NormSq π ((doobMarkovOp E)^[2 ^ j] h) := hcs
        _ ≤ l2NormSq π h * (ρ ^ 2 * l2NormSq π h) := mul_le_mul_of_nonneg_left hcontr hnn
        _ = (ρ * l2NormSq π h) ^ 2 := by ring
    have hinner_le : l2Inner π h ((doobMarkovOp E)^[2 ^ j] h) ≤ ρ * l2NormSq π h := by
      have hrhs_nn : 0 ≤ ρ * l2NormSq π h := mul_nonneg hρ0 hnn
      nlinarith [sq_nonneg (l2Inner π h ((doobMarkovOp E)^[2 ^ j] h) - ρ * l2NormSq π h)]
    have hdiss_eq : doobDissip E (2 ^ j) h =
        l2NormSq π h - l2Inner π h ((doobMarkovOp E)^[2 ^ j] h) := by
      unfold doobDissip l2Inner l2NormSq
      have hpt : (fun U => h U * (h - (doobMarkovOp E)^[2 ^ j] h) U) =
          fun U => (h U) ^ 2 - (h * (doobMarkovOp E)^[2 ^ j] h) U := by
        ext U; change h U * (h U - _) = (h U) ^ 2 - h U * _; ring
      rw [hpt, integral_sub ((memLp_boundedObs (μ := π) h).integrable_sq)
        ((h * (doobMarkovOp E)^[2 ^ j] h).integrable π)]
      rfl
    have h1mρ : 0 < 1 - ρ := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ h1mρ, hdiss_eq]
    linarith
  refine ⟨hpart1, ?_⟩
  rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [pow_succ, mul_comm]]
  exact SU2DoobEvenPowerCoercivity.l2NormSq_le_mul_doobDissip_even_of_iterate
    E (2 ^ j) h (pow_lt_one₀ hρ0 hρ1 (by decide)) hcontr

end SlabHGRCoercivity

-- ============================================================================
-- Section 3: End-to-End Wiring into `SU2MultiscaleEigenDyadicCompressionBridge`
-- ============================================================================

section EndToEndMultiscaleSlabHGR

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **HEADLINE THEOREM 3A — End-to-End `J`-Independent Physical Spectral Gap from Uniform
    `2^j`-Thick Slab HGR + Reversed-Index AF Bad Errors + Terminal Coarse Gap:**
    Plugs `slab_hgr_relativistic_coercivity` (with uniform `ρ_slab j ≤ ρ_max < 1`, setting
    `C₀ := (3 / 2) / (1 - ρ_max²)`) directly into `wilson_multiscale_dyadic_to_coarse_gap_closure`,
    yielding an explicit **`J`-independent** physical spectral gap with zero `J` log loss,
    zero `ψ₀`, zero `κ_bad⁻¹`, zero `Π_J P = P Π_J` commutation, and zero `c_cmp`! -/
theorem wilson_multiscale_slab_hgr_to_physical_gap
    (E : PrincipalEigenpair (spatialTorus3D L) β) {J m_step : ℕ}
    (hk : 2 ^ J ≤ 2 * m_step)
    (m : Fin (J + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin J, m j.succ ≤ m j.castSucc)
    (G : Fin J → Set (SpatialConfig (spatialTorus3D L)))
    (hG : ∀ j, MeasurableSet (G j))
    (f h_J : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hh_J : (fun U => h_J U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last J)])
    {Ω : Fin J → Type*} {mΩ : ∀ j, MeasurableSpace (Ω j)}
    (μ_slab : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ_slab j)]
    (Y0_slab : ∀ j, Ω j → SpatialConfig (spatialTorus3D L))
    (hY0_meas : ∀ j, Measurable (Y0_slab j))
    (hY0_map : ∀ j, Measure.map (Y0_slab j) (μ_slab j) = groundStateMeasure E)
    {m_fib m_bdy : ∀ j, MeasurableSpace (Ω j)}
    (hm_fib : ∀ j, m_fib j ≤ mΩ j) (hm_bdy : ∀ j, m_bdy j ≤ mΩ j)
    {ρ_slab : Fin J → ℝ} {ρ_max η₀ q_AF C_term ε_term : ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ_slab j) (hρ_le : ∀ j, ρ_slab j ≤ ρ_max)
    (hρ_max0 : 0 ≤ ρ_max) (hρ_max : ρ_max < 1)
    (hHGR : ∀ j, HGRLe (μ_slab j) (m_fib j) (m_bdy j) (ρ_slab j))
    (hfib_meas : ∀ j : Fin J, StronglyMeasurable[m_fib j]
      (fun ω => (groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω) -
        (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω)))
    (hslab_var : ∀ j : Fin J, ∫ ω,
        (((groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω) -
            (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω)) -
          (μ_slab j)[fun ω' => (groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω') -
            (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω') | m_bdy j] ω) ^ 2
        ∂(μ_slab j) ≤
      (3 / 2 : ℝ) * doobDissip E (2 ^ (j : ℕ)) f)
    (hη₀ : 0 ≤ η₀) (hq0 : 0 ≤ q_AF) (hq1 : q_AF < 1) (hC_term : 0 ≤ C_term)
    (hBad : ∀ j : Fin J,
      ∫ U in (G j)ᶜ, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        η₀ * q_AF ^ (J - 1 - (j : ℕ)) *
          centeredVar (groundStateMeasure E) (fun U => f U))
    (hTerm :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last J)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_term * doobDissip E (2 * m_step) h_J +
          ε_term * centeredVar (groundStateMeasure E) (fun U => f U)) :
    let C₀ := (3 / 2 : ℝ) / (1 - ρ_max ^ 2)
    min (1 / 2 : ℝ)
        ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
          (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
      centeredVar (groundStateMeasure E) (fun U => f U) ≤
        doobDissip E (2 * m_step) f := by
  intro C₀
  have h1mρmax2 : 0 < 1 - ρ_max ^ 2 := by nlinarith
  have hC₀_pos : 0 < C₀ := div_pos (by norm_num) h1mρmax2
  have hC_tot_pos : 0 < 2 * C₀ + 2 * C_term * (1 + 2 * C₀) := by nlinarith
  have hHard : ∀ j : Fin J,
      ∫ U in G j, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C₀ * doobDissip E (2 ^ (j : ℕ)) f := by
    intro j
    have hρj1 : ρ_slab j < 1 := lt_of_le_of_lt (hρ_le j) hρ_max
    have hfull := slab_hgr_relativistic_coercivity (μ_slab j) E (j : ℕ) (Y0_slab j)
      (hY0_meas j) (hY0_map j) f (hm_anti j) (hm_le j.castSucc) (hm_fib j) (hm_bdy j)
      (hρ0 j) hρj1 (hHGR j) (hfib_meas j) (hslab_var j)
    have hset_le : ∫ U in G j, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        ∫ U, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) := by
      let π := groundStateMeasure E
      have hf_lp : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
      have hint : Integrable (fun U => (π[fun V => f V | m j.castSucc] U -
          π[fun V => f V | m j.succ] U) ^ 2) π :=
        ((hf_lp.condExp one_le_two).sub (hf_lp.condExp one_le_two)).integrable_sq
      exact setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
    have hcoeff : (3 / 2 : ℝ) / (1 - (ρ_slab j) ^ 2) ≤ C₀ := by
      dsimp only [C₀]
      have hsq : (ρ_slab j) ^ 2 ≤ ρ_max ^ 2 := by nlinarith [hρ0 j, hρ_le j]
      exact div_le_div_of_nonneg_left (by norm_num) h1mρmax2 (by linarith)
    have hdiss_nn : 0 ≤ doobDissip E (2 ^ (j : ℕ)) f := doobDissip_nonneg E (2 ^ (j : ℕ)) f
    exact (hset_le.trans hfull).trans (mul_le_mul_of_nonneg_right hcoeff hdiss_nn)
  exact wilson_multiscale_dyadic_to_coarse_gap_closure E hk m hm0 hm_le hm_anti G hG
    f h_J r hr0 hr1 hf hh_J hC₀_pos.le hη₀ hq0 hq1 hC_term hC_tot_pos hHard hBad hTerm

/-- **HEADLINE THEOREM 3B — Pure-Good Global Slab-HGR Corollary (`G j = Set.univ`, `η₀ = 0`, `ε_term = 0`):**
    When the uniform `2^j`-thick slab HGR bound holds globally on every scale `j < J` and the
    terminal coarse gap holds with `ε_term = 0`, yields the clean `J`-independent spectral gap
    `min (1 / 2) (1 / (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) * centeredVar π f ≤ doobDissip E (2 * m_step) f`. -/
theorem wilson_multiscale_global_slab_hgr_to_physical_gap
    (E : PrincipalEigenpair (spatialTorus3D L) β) {J m_step : ℕ}
    (hk : 2 ^ J ≤ 2 * m_step)
    (m : Fin (J + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin J, m j.succ ≤ m j.castSucc)
    (f h_J : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    (hh_J : (fun U => h_J U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last J)])
    {Ω : Fin J → Type*} {mΩ : ∀ j, MeasurableSpace (Ω j)}
    (μ_slab : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ_slab j)]
    (Y0_slab : ∀ j, Ω j → SpatialConfig (spatialTorus3D L))
    (hY0_meas : ∀ j, Measurable (Y0_slab j))
    (hY0_map : ∀ j, Measure.map (Y0_slab j) (μ_slab j) = groundStateMeasure E)
    {m_fib m_bdy : ∀ j, MeasurableSpace (Ω j)}
    (hm_fib : ∀ j, m_fib j ≤ mΩ j) (hm_bdy : ∀ j, m_bdy j ≤ mΩ j)
    {ρ_slab : Fin J → ℝ} {ρ_max C_term : ℝ}
    (hρ0 : ∀ j, 0 ≤ ρ_slab j) (hρ_le : ∀ j, ρ_slab j ≤ ρ_max)
    (hρ_max0 : 0 ≤ ρ_max) (hρ_max : ρ_max < 1)
    (hHGR : ∀ j, HGRLe (μ_slab j) (m_fib j) (m_bdy j) (ρ_slab j))
    (hfib_meas : ∀ j : Fin J, StronglyMeasurable[m_fib j]
      (fun ω => (groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω) -
        (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω)))
    (hslab_var : ∀ j : Fin J, ∫ ω,
        (((groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω) -
            (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω)) -
          (μ_slab j)[fun ω' => (groundStateMeasure E)[fun V => f V | m j.castSucc] (Y0_slab j ω') -
            (groundStateMeasure E)[fun V => f V | m j.succ] (Y0_slab j ω') | m_bdy j] ω) ^ 2
        ∂(μ_slab j) ≤
      (3 / 2 : ℝ) * doobDissip E (2 ^ (j : ℕ)) f)
    (hC_term : 0 ≤ C_term)
    (hTerm :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last J)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_term * doobDissip E (2 * m_step) h_J) :
    let C₀ := (3 / 2 : ℝ) / (1 - ρ_max ^ 2)
    min (1 / 2 : ℝ) (1 / (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
      centeredVar (groundStateMeasure E) (fun U => f U) ≤
        doobDissip E (2 * m_step) f := by
  have h := wilson_multiscale_slab_hgr_to_physical_gap E hk m hm0 hm_le hm_anti
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) f h_J r hr0 hr1 hf hh_J
    μ_slab Y0_slab hY0_meas hY0_map hm_fib hm_bdy hρ0 hρ_le hρ_max0 hρ_max
    hHGR hfib_meas hslab_var (η₀ := 0) (q_AF := 0) (ε_term := 0)
    (le_refl 0) (le_refl 0) (by norm_num) hC_term
    (fun j => by simp)
    (by simpa using hTerm)
  simpa using h

end EndToEndMultiscaleSlabHGR

end

end MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR

-- Axiom verification on all headline theorems
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.doobDissip_one_sub_const
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.doobDissip_one_eq_half_double_integral
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.doobDissip_one_indObs_mul_le
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.killed_gap_of_killedDoobP_l2NormSq
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.exitAssisted_goodToBad_poincare
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.exitAssisted_goodToBad_poincare_chessboard
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.hgrLe_implies_l2Var_le_condVar
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.slab_hgr_relativistic_coercivity
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.doobMarkovOp_hgr_relativistic_coercivity
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.wilson_multiscale_slab_hgr_to_physical_gap
#print axioms MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR.wilson_multiscale_global_slab_hgr_to_physical_gap
