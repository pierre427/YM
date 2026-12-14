/-
  MathIR/YM/SU2BlockedChessboardDyadicLinkBridge.lean
  ---------------------------------------------------
  Scale `j = 1` Blocked Chessboard Dyadic Link Bridge (`seq 3995` item 1 / `seq 3999`,
  2026-12-02, Lean 4.32.0):

  1. **Section 1 — Coarse-Measurable Dyadic Localization (General Scale `j` & `j = 1`):**
     - `dyadic_increment_setIntegral_le_of_coarse_meas`: for any sub-σ-algebras
       `m_coarse ≤ m_fine ≤ m₀`, any `B` measurable w.r.t. `m_coarse`, and any `MemLp f 2 μ`:
       `∫ ω in B, (μ[f | m_fine] ω - μ[f | m_coarse] ω) ^ 2 ∂μ ≤ ∫ ω in B, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ`.
     - Direct instantiation `dyadic_increment_j1_setIntegral_le` on `slabPathMeasure E 1`
       for `slabSigma 1 L 1`-measurable bad events `B₁`.
  2. **Section 2 — Zero-`ψ₀`, Zero-Eigenfunction Two-Slice Path-to-Slice Link:**
     - `slabBlockStep_swap`: exact temporal swap symmetry
       `slabBlockStep L (U₁, U₀) = slabBlockStep L (U₀, U₁)`.
     - `integral_slabPathMeasure_one_eq`: explicit two-slice Haar/kernel integral formula for
       `slabPathMeasure E 1`.
     - `twoSlice_bad_setIntegral_le_opK_add_doobDissip`: for ANY bounded measurable slice-0
       observable `f` (`g = f - E_π[f]`, `φ = g · E.ψ0`) and any swap-symmetric measurable
       two-slice event `B₁ ⊆ Cfg × Cfg`:
       `∫ U in B₁_path, (f (U 0) - E_π[f]) ^ 2 ∂(slabPathMeasure E 1) ≤ (1 / E.r0) * ⟨φ, opK K_{B₁} φ⟩_Haar + doobDissip E 1 f`.
     - `twoSlice_opK_trace_limit_le`: reusing `opK_inner_pow_le_trace`, `periodicCycle_eq_iterK_trace`,
       `tempGaugeZ_le_r0_pow`, and `le_of_pow_two_mul_le_const_mul` from
       `SU2UnitaryTraceChessboardEscapeBridge.lean`, proves that any uniform `4n`-slice even-slab
       bound `tempGaugeExpect (∏ j : ZMod (2n), 1_{B₁}(U_{2j}, U_{2j+1})) ≤ ρ_step ^ (2n)` implies
       `∫ U in B₁_path, (f (U 0) - E_π[f]) ^ 2 ∂(slabPathMeasure E 1) ≤ √ρ_step * centeredVar π f + doobDissip E 1 f`
       (ZERO `ψ₀` lower/upper bounds, ZERO `r₀`, ZERO eigenfunction hypothesis!).
  3. **Section 3 — `S³` Polar-Projection Convexity, Deterministic Bare-Defect Containment,
     and 12-Class Temporal-Bond 4D Site-Plane Chessboard:**
     - `su2MatPolarProj_ball_convex`: exact `S³` ball convexity for `su2MatPolarProj`.
     - Deterministic bare-defect containment (`c_action = 1 / 1936`) on the literal `j = 1`
       support of `plaqHolonomy (slabBlockStep L (U₀, U₁)) q₁`, using exact `ℝ⁴` chordal
       distance `√(s3DistSq · ·)` (zero `arccos`, zero `π²` loss):
       `D_coarse(q₁) > ε₁` forces either a bare spatial plaquette on `U₀` in `supportPlaqs L q₁`
       (at most 28 plaquettes) or a bare temporal bond `(U₀ e)⁻¹ * U₁ e` in `supportEdges L q₁`
       (at most 56 edges) to have defect `> ε₁ / 1936`.
     - 12-class 4D site-plane chessboard for bare temporal bonds
       (`tempGaugeExpect_tempBond_class_subset_le`), reusing `torus_chessboard_aniso4d_indicator_rpow`,
       `tempGaugeExpect_spatial_rp_cs`, `tempGaugeExpect_time_rp_cs`, and `tempGaugeZ_ge_ball`.
     - 18-class (`6` even-slice spatial + `12` temporal-bond) pigeonhole union bound
       (`tempGaugeExpect_even_blocked_bad_le`) on the `2n` disjoint even slabs `(U_{2j}, U_{2j+1})`.
  4. **Section 4 — Headline `j = 1` Blocked Chessboard Dyadic Bound & Budget Audit:**
     - `blocked_dyadic_increment_bad_le_chessboard`:
       `∫ U in B₁_path, (liftSlice0 1 f U - μ₂[liftSlice0 1 f | slabSigma 1 L_c 1] U) ^ 2 ∂μ₂ ≤ blockedChessboardRho Q₁.card β ε₁ * centeredVar π f + doobDissip E 1 f`
       for ALL bounded measurable `f`, volume-uniform in `L = 4m` for fixed `|Q₁|`.
     - `blockedChessboardRho_budget_lt_one`: explicit budget check `(1 + 2 * C_term) * η₁ < 1`
       for fixed `|Q₁|`, `ε₁ > 0`, `C_term ≥ 0` and sufficiently large `β`.

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (scale j = 1 blocked chessboard dyadic bad-set localization
    and zero-ψ₀ trace-limit bound on the 4D SU(2) Wilson transfer operator).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT remove the `|Q₁|` union-bound factor when `Q₁ = Finset.univ` (`|Q₁| = 3 (L/2)³`),
    which grows as `L^{3/2}` in global-union form; volume-uniformity holds for fixed `|Q₁|`
    (e.g., localized observables or finite sub-regions) or requires cluster/Peierls localization.
  - Does NOT treat `j ≥ 2` or derive the running effective action `S_eff^(j)(β_j)` / asymptotic
    freedom coupling flow `β_j ≈ β - (11 / (3π²)) j ln 2`.
  - Does NOT establish nonlinear blocked reflection positivity without reduction to bare defects.
  - Does NOT prove the terminal coarse spectral gap `C_term = O(1)` on `V_terminal`, nor does it
    construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.VacuumThreeSliceLawWitness
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge
import MathIR.YM.SU2ExitAssistedPoincareAndSlabHGRBridge
import MathIR.YM.SU2SlabConfined4DBlockingBridge
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR
open MathIR.YM.SU2SlabConfined4DBlocking
open MathIR.YM.TorusChessboardEstimate
open MathIR.YM.SU2UnitaryTraceChessboardEscape

namespace MathIR.YM.SU2BlockedChessboardDyadicLink

noncomputable section

-- ============================================================================
-- Section 1: Coarse-Measurable Dyadic Localization (General Scale `j` & `j = 1`)
-- ============================================================================

section CoarseMeasurableDyadicLocalization

/-- Set-integral orthogonality of conditional expectation for any `m ≤ m₀`,
    any `m`-measurable set `B`, and any `g ∈ L²(μ)`:
    `∫ ω in B, g ω * μ[g | m] ω ∂μ = ∫ ω in B, (μ[g | m] ω) ^ 2 ∂μ`. -/
lemma setIntegral_mul_condExp_eq_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m] B)
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ∫ ω in B, g ω * (μ[g | m] ω) ∂μ = ∫ ω in B, (μ[g | m] ω) ^ 2 ∂μ := by
  have hcond_lp : MemLp (μ[g | m]) 2 μ := hg.condExp one_le_two
  have hint_prod : Integrable (fun ω => g ω * μ[g | m] ω) μ := hg.integrable_mul hcond_lp
  have hint_sq : Integrable (fun ω => μ[g | m] ω * μ[g | m] ω) μ := hcond_lp.integrable_mul hcond_lp
  have hce_mul : μ[fun ω => g ω * μ[g | m] ω | m] =ᵐ[μ] fun ω => μ[g | m] ω * μ[g | m] ω :=
    condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hint_prod
      (hg.integrable one_le_two)
  have h1 : ∫ ω in B, μ[fun ω => g ω * μ[g | m] ω | m] ω ∂μ =
      ∫ ω in B, g ω * μ[g | m] ω ∂μ := setIntegral_condExp hm hint_prod hB
  have h2 : ∫ ω in B, μ[fun ω => g ω * μ[g | m] ω | m] ω ∂μ =
      ∫ ω in B, μ[g | m] ω * μ[g | m] ω ∂μ :=
    setIntegral_congr_ae (hm B hB) (hce_mul.mono fun _ h _ => h)
  rw [← h1, h2]
  simp_rw [sq]

/-- Set-integral conditional contraction on an `m`-measurable set `B`:
    `∫ ω in B, (μ[g | m] ω) ^ 2 ∂μ ≤ ∫ ω in B, (g ω) ^ 2 ∂μ`. -/
lemma setIntegral_condExp_sq_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m] B)
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ∫ ω in B, (μ[g | m] ω) ^ 2 ∂μ ≤ ∫ ω in B, (g ω) ^ 2 ∂μ := by
  have hcond_lp : MemLp (μ[g | m]) 2 μ := hg.condExp one_le_two
  have hint_g2 : Integrable (fun ω => (g ω) ^ 2) μ := hg.integrable_sq
  have hint_c2 : Integrable (fun ω => (μ[g | m] ω) ^ 2) μ := hcond_lp.integrable_sq
  have hint_gc : Integrable (fun ω => g ω * μ[g | m] ω) μ := hg.integrable_mul hcond_lp
  have hnn : 0 ≤ ∫ ω in B, (g ω - μ[g | m] ω) ^ 2 ∂μ :=
    setIntegral_nonneg (hm B hB) fun _ _ => sq_nonneg _
  have hexp : ∫ ω in B, (g ω - μ[g | m] ω) ^ 2 ∂μ =
      (∫ ω in B, (g ω) ^ 2 ∂μ) - 2 * (∫ ω in B, g ω * μ[g | m] ω ∂μ) +
        (∫ ω in B, (μ[g | m] ω) ^ 2 ∂μ) := by
    have hrew : (fun ω => (g ω - μ[g | m] ω) ^ 2) =
        fun ω => ((g ω) ^ 2 - 2 * (g ω * μ[g | m] ω)) + (μ[g | m] ω) ^ 2 := by
      funext ω; ring
    have hsub_int : Integrable (fun ω => (g ω) ^ 2 - 2 * (g ω * μ[g | m] ω)) (μ.restrict B) :=
      hint_g2.integrableOn.sub (hint_gc.integrableOn.const_mul 2)
    rw [hrew, integral_add hsub_int hint_c2.integrableOn,
      integral_sub hint_g2.integrableOn (hint_gc.integrableOn.const_mul 2),
      integral_const_mul]
  rw [hexp, setIntegral_mul_condExp_eq_sq μ hm hB hg] at hnn
  linarith

/-- **Coarse-Measurable Dyadic Localization (General Scale `j`):**
    For any `m_coarse ≤ m_fine ≤ m₀`, any `B` measurable w.r.t. `m_coarse`, and any `f ∈ L²(μ)`:
    `∫ ω in B, (μ[f | m_fine] ω - μ[f | m_coarse] ω) ^ 2 ∂μ ≤ ∫ ω in B, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ`. -/
theorem dyadic_increment_setIntegral_le_of_coarse_meas {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m_coarse m_fine : MeasurableSpace Ω}
    (hmc : m_coarse ≤ m_fine) (hmf : m_fine ≤ m₀)
    {B : Set Ω} (hB : MeasurableSet[m_coarse] B)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω in B, (μ[f | m_fine] ω - μ[f | m_coarse] ω) ^ 2 ∂μ ≤
      ∫ ω in B, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ := by
  have hm0 : m_coarse ≤ m₀ := hmc.trans hmf
  let c : ℝ := ∫ ω', f ω' ∂μ
  let g : Ω → ℝ := fun ω => f ω - c
  have hg : MemLp g 2 μ := hf.sub (memLp_const c)
  have hf_int : Integrable f μ := hf.integrable one_le_two
  -- Shifting by constant `c` preserves the increment `μ[f | m_fine] - μ[f | m_coarse]` a.e.
  have hshift_fine : μ[g | m_fine] =ᵐ[μ] fun ω => μ[f | m_fine] ω - c := by
    have hsub := condExp_sub hf_int (integrable_const c) m_fine
    have hconst : μ[fun _ => c | m_fine] = fun _ => c := condExp_const hmf c
    exact hsub.trans (Eventually.of_forall fun ω => by simp [hconst])
  have hshift_coarse : μ[g | m_coarse] =ᵐ[μ] fun ω => μ[f | m_coarse] ω - c := by
    have hsub := condExp_sub hf_int (integrable_const c) m_coarse
    have hconst : μ[fun _ => c | m_coarse] = fun _ => c := condExp_const hm0 c
    exact hsub.trans (Eventually.of_forall fun ω => by simp [hconst])
  have hinc_ae : (fun ω => (μ[f | m_fine] ω - μ[f | m_coarse] ω) ^ 2) =ᵐ[μ]
      fun ω => (μ[g | m_fine] ω - μ[g | m_coarse] ω) ^ 2 := by
    filter_upwards [hshift_fine, hshift_coarse] with ω h1 h2
    rw [h1, h2]; ring
  rw [setIntegral_congr_ae (hm0 B hB) (hinc_ae.mono fun _ h _ => h)]
  -- Tower property: `μ[μ[g | m_fine] | m_coarse] =ᵐ μ[g | m_coarse]`
  have htower : μ[μ[g | m_fine] | m_coarse] =ᵐ[μ] μ[g | m_coarse] :=
    condExp_condExp_of_le hmc hmf
  have hfine_lp : MemLp (μ[g | m_fine]) 2 μ := hg.condExp one_le_two
  have hcoarse_lp : MemLp (μ[g | m_coarse]) 2 μ := hg.condExp one_le_two
  have hint_f2 : Integrable (fun ω => (μ[g | m_fine] ω) ^ 2) μ := hfine_lp.integrable_sq
  have hint_c2 : Integrable (fun ω => (μ[g | m_coarse] ω) ^ 2) μ := hcoarse_lp.integrable_sq
  have hint_fc : Integrable (fun ω => μ[g | m_fine] ω * μ[g | m_coarse] ω) μ :=
    hfine_lp.integrable_mul hcoarse_lp
  have hcross : ∫ ω in B, μ[g | m_fine] ω * μ[g | m_coarse] ω ∂μ =
      ∫ ω in B, (μ[g | m_coarse] ω) ^ 2 ∂μ := by
    have h1 := setIntegral_mul_condExp_eq_sq μ hm0 hB hfine_lp
    have hL : ∫ ω in B, μ[g | m_fine] ω * μ[μ[g | m_fine] | m_coarse] ω ∂μ =
        ∫ ω in B, μ[g | m_fine] ω * μ[g | m_coarse] ω ∂μ :=
      setIntegral_congr_ae (hm0 B hB) (htower.mono fun ω h _ => by rw [h])
    have hR : ∫ ω in B, (μ[μ[g | m_fine] | m_coarse] ω) ^ 2 ∂μ =
        ∫ ω in B, (μ[g | m_coarse] ω) ^ 2 ∂μ :=
      setIntegral_congr_ae (hm0 B hB) (htower.mono fun ω h _ => by rw [h])
    rw [← hL, h1, hR]
  have hexp : ∫ ω in B, (μ[g | m_fine] ω - μ[g | m_coarse] ω) ^ 2 ∂μ =
      (∫ ω in B, (μ[g | m_fine] ω) ^ 2 ∂μ) - (∫ ω in B, (μ[g | m_coarse] ω) ^ 2 ∂μ) := by
    have hrew : (fun ω => (μ[g | m_fine] ω - μ[g | m_coarse] ω) ^ 2) =
        fun ω => ((μ[g | m_fine] ω) ^ 2 - 2 * (μ[g | m_fine] ω * μ[g | m_coarse] ω)) +
          (μ[g | m_coarse] ω) ^ 2 := by
      funext ω; ring
    have hsub_int : Integrable (fun ω => (μ[g | m_fine] ω) ^ 2 - 2 * (μ[g | m_fine] ω * μ[g | m_coarse] ω)) (μ.restrict B) :=
      hint_f2.integrableOn.sub (hint_fc.integrableOn.const_mul 2)
    rw [hrew, integral_add hsub_int hint_c2.integrableOn,
      integral_sub hint_f2.integrableOn (hint_fc.integrableOn.const_mul 2),
      integral_const_mul, hcross]
    ring
  have hcoarse_nn : 0 ≤ ∫ ω in B, (μ[g | m_coarse] ω) ^ 2 ∂μ :=
    setIntegral_nonneg (hm0 B hB) fun _ _ => sq_nonneg _
  have hfine_le : ∫ ω in B, (μ[g | m_fine] ω) ^ 2 ∂μ ≤ ∫ ω in B, (g ω) ^ 2 ∂μ :=
    setIntegral_condExp_sq_le μ hmf (hmc B hB) hg
  linarith

/-- Direct `j = 1` instantiation on `slabPathMeasure E 1` for any `slabSigma 1 L_c 1`-measurable
    event `B` and any bounded measurable single-slice observable `f`. -/
theorem dyadic_increment_j1_setIntegral_le {L_c : ℕ} [NeZero L_c] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * L_c)) β)
    {B : Set (Fin 2 → SpatialConfig (spatialTorus3D (2 * L_c)))}
    (hB : MeasurableSet[slabSigma 1 L_c 1] B)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * L_c)))) :
    ∫ U in B, (liftSlice0 1 f U -
        (slabPathMeasure E 1)[fun V => liftSlice0 1 f V | slabSigma 1 L_c 1] U) ^ 2
        ∂(slabPathMeasure E 1) ≤
      ∫ U in B, (f (U 0) - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(slabPathMeasure E 1) := by
  let μ₂ := slabPathMeasure E 1
  have hmc : slabSigma 1 L_c 1 ≤ (inferInstance : MeasurableSpace (Fin 2 → SpatialConfig (spatialTorus3D (2 * L_c)))) :=
    slabSigma_le 1 L_c 1
  have hF_lp : MemLp (fun U => liftSlice0 1 f U) 2 μ₂ := by
    rcases f.bounded' with ⟨M, hM⟩
    exact MemLp.of_bound (liftSlice0 1 f).measurable'.aestronglyMeasurable M
      (Eventually.of_forall fun U => by
        change ‖f (U 0)‖ ≤ M
        rw [Real.norm_eq_abs]; exact hM (U 0))
  have htop : μ₂[fun V => liftSlice0 1 f V | inferInstance] = fun V => liftSlice0 1 f V :=
    condExp_of_stronglyMeasurable le_rfl (liftSlice0 1 f).measurable'.stronglyMeasurable
      (hF_lp.integrable one_le_two)
  have hmean : ∫ V, liftSlice0 1 f V ∂μ₂ = ∫ V, f V ∂(groundStateMeasure E) := by
    rw [← slabPathMeasure_map_zero E 1,
      integral_map (measurable_pi_apply 0).aemeasurable f.measurable'.aestronglyMeasurable]
    rfl
  have hmain := dyadic_increment_setIntegral_le_of_coarse_meas μ₂ hmc le_rfl hB hF_lp
  rw [htop, hmean] at hmain
  exact hmain

end CoarseMeasurableDyadicLocalization

-- ============================================================================
-- Section 2: Zero-`ψ₀`, Zero-Eigenfunction Two-Slice Path-to-Slice Link
-- ============================================================================

section TwoSlicePathToSliceLink

/-- **Exact Temporal Swap Symmetry of `slabBlockStep L`:**
    `slabBlockStep L (U₁, U₀) = slabBlockStep L (U₀, U₁)`. -/
theorem slabBlockStep_swap (L : ℕ) [NeZero L]
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L))) :
    slabBlockStep L (U₁, U₀) = slabBlockStep L (U₀, U₁) := by
  funext e
  unfold slabBlockStep slabRawSum
  congr 1
  let eFlip : (Bool × Bool × Bool) ≃ (Bool × Bool × Bool) :=
    { toFun := fun δ => (δ.1, δ.2.1, !δ.2.2)
      invFun := fun δ => (δ.1, δ.2.1, !δ.2.2)
      left_inv := fun ⟨a, b, c⟩ => by cases c <;> rfl
      right_inv := fun ⟨a, b, c⟩ => by cases c <;> rfl }
  refine Fintype.sum_equiv eFlip _ _ fun ⟨a, b, c⟩ => ?_
  cases c <;> rfl

/-- Explicit Haar/kernel formula for integrating a bounded measurable two-slice function
    `H (U 0) (U 1)` against `slabPathMeasure E 1`. -/
theorem integral_slabPathMeasure_one_eq {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (H : SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L) → ℝ)
    (hH_meas : Measurable (Function.uncurry H))
    (hH_bd : ∃ M, ∀ U₀ U₁, |H U₀ U₁| ≤ M) :
    ∫ U, H (U 0) (U 1) ∂(slabPathMeasure E 1) =
      (1 / E.r0) * ∫ U₀, (∫ U₁, H U₀ U₁ * E.ψ0 U₀ *
          wilsonTransferKernel (spatialTorus3D L) β U₀ U₁ * E.ψ0 U₁
          ∂(sliceHaar (spatialTorus3D L)))
        ∂(sliceHaar (spatialTorus3D L)) := by
  let S := spatialTorus3D L
  let μ := sliceHaar S
  rcases hH_bd with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM (fun _ => 1) (fun _ => 1))
  let ker : Kernel (Fin 1 → SpatialConfig S) (SpatialConfig S) :=
    (doobKernelK E).comap (fun p => p (Fin.last 0)) (measurable_pi_apply (Fin.last 0))
  have hmeas_path : Measurable (fun U : Fin 2 → SpatialConfig S => H (U 0) (U 1)) := by
    change Measurable (Function.uncurry H ∘ fun U : Fin 2 → SpatialConfig S => (U 0, U 1))
    exact hH_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hsnoc_eq : ∀ q : (Fin 1 → SpatialConfig S) × SpatialConfig S,
      H (Fin.snoc (α := fun _ => SpatialConfig S) q.1 q.2 0)
        (Fin.snoc (α := fun _ => SpatialConfig S) q.1 q.2 1) = H (q.1 0) q.2 := fun q => by
    have h0 : Fin.snoc (α := fun _ => SpatialConfig S) q.1 q.2 (0 : Fin 2) = q.1 0 := by
      change Fin.snoc (α := fun _ => SpatialConfig S) q.1 q.2 (0 : Fin 1).castSucc = q.1 0
      simp
    have h1 : Fin.snoc (α := fun _ => SpatialConfig S) q.1 q.2 (1 : Fin 2) = q.2 := by
      have hlast : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hlast]; exact Fin.snoc_last (α := fun _ => SpatialConfig S) q.2 q.1
    rw [h0, h1]
  have hmeas_q : Measurable (fun q : (Fin 1 → SpatialConfig S) × SpatialConfig S => H (q.1 0) q.2) := by
    change Measurable (Function.uncurry H ∘ fun q : (Fin 1 → SpatialConfig S) × SpatialConfig S => (q.1 0, q.2))
    exact hH_meas.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
  have hint_prod : Integrable (fun q : (Fin 1 → SpatialConfig S) × SpatialConfig S =>
      H (q.1 0) q.2) (slabPathMeasure E 0 ⊗ₘ ker) :=
    Integrable.of_bound hmeas_q.aestronglyMeasurable
      M (Eventually.of_forall fun q => by simpa [Real.norm_eq_abs] using hM (q.1 0) q.2)
  have hstep1 : ∫ U, H (U 0) (U 1) ∂(slabPathMeasure E 1) =
      ∫ p, (∫ U₁, H (p 0) U₁ ∂(doobKernelK E (p 0))) ∂(slabPathMeasure E 0) := by
    unfold slabPathMeasure
    rw [integral_map (measurable_fin_snoc 0).aemeasurable hmeas_path.aestronglyMeasurable]
    simp_rw [hsnoc_eq]
    rw [Measure.integral_compProd hint_prod]
    rfl
  have hinner_eval : ∀ U₀ : SpatialConfig S,
      ∫ U₁, H U₀ U₁ ∂(doobKernelK E U₀) =
        (1 / (E.r0 * E.ψ0 U₀)) *
          ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ * H U₀ U₁ ∂μ := fun U₀ => by
    let hSlice : BoundedMeasurableObs (SpatialConfig S) :=
      { toFun := fun U₁ => H U₀ U₁
        measurable' := hH_meas.comp (measurable_const.prodMk measurable_id)
        bounded' := ⟨M, fun U₁ => hM U₀ U₁⟩ }
    have h := integral_doobKernelK E hSlice U₀
    change ∫ U₁, H U₀ U₁ ∂(doobKernelK E U₀) =
      (E.r0⁻¹ * (E.ψ0 U₀)⁻¹) * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * (E.ψ0 U₁ * H U₀ U₁) ∂μ at h
    rw [h, one_div, mul_inv]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun U₁ => by ring)
  have hinner_meas : Measurable (fun U₀ : SpatialConfig S => ∫ U₁, H U₀ U₁ ∂(doobKernelK E U₀)) := by
    have hrew : (fun U₀ : SpatialConfig S => ∫ U₁, H U₀ U₁ ∂(doobKernelK E U₀)) =
        fun U₀ => (1 / (E.r0 * E.ψ0 U₀)) *
          ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ * H U₀ U₁ ∂μ := funext hinner_eval
    rw [hrew]
    refine (measurable_const.div (measurable_const.mul E.ψ0.measurable)).mul ?_
    exact (((measurable_wilsonTransferKernel S β).mul (E.ψ0.measurable.comp measurable_snd)).mul hH_meas).stronglyMeasurable.integral_prod_right.measurable
  have hstep2 : ∫ p, (∫ U₁, H (p 0) U₁ ∂(doobKernelK E (p 0))) ∂(slabPathMeasure E 0) =
      ∫ U₀, (∫ U₁, H U₀ U₁ ∂(doobKernelK E U₀)) ∂(groundStateMeasure E) := by
    unfold slabPathMeasure
    have hconst : Measurable (fun (U : SpatialConfig S) (_ : Fin 1) => U) :=
      measurable_pi_lambda _ fun _ => measurable_id
    have hmap := integral_map (μ := groundStateMeasure E) hconst.aemeasurable
      (hinner_meas.comp (measurable_pi_apply (0 : Fin 1))).aestronglyMeasurable
    exact hmap
  rw [hstep1, hstep2]
  simp_rw [hinner_eval]
  unfold groundStateMeasure
  have hdens_m : Measurable (fun U => ENNReal.ofReal (E.ψ0 U ^ 2)) :=
    ENNReal.measurable_ofReal.comp (E.ψ0.measurable.pow_const 2)
  rw [integral_withDensity_eq_integral_toReal_smul hdens_m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
  have hψne : E.ψ0 U₀ ≠ 0 := (E.ψ0_pos U₀).ne'
  have hr0ne : E.r0 ≠ 0 := E.r0_pos.ne'
  field_simp [hψne, hr0ne]
  ring

/-- **Two-Slice `doobDissip` Identity:**
    For any bounded measurable `f`, `∫ (f(U₀) - f(U₁))² dμ₂ = 2 * doobDissip E 1 f`. -/
lemma integral_twoSlice_sq_diff_eq_two_doobDissip {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ∫ U, (f (U 0) - f (U 1)) ^ 2 ∂(slabPathMeasure E 1) =
      2 * doobDissip E 1 f := by
  let S := spatialTorus3D L
  let μ := sliceHaar S
  rcases f.bounded' with ⟨Mf, hMf⟩
  have hMf_nn : 0 ≤ Mf := le_trans (abs_nonneg _) (hMf (fun _ => 1))
  have hH_meas : Measurable (Function.uncurry (fun U₀ U₁ : SpatialConfig S => (f U₀ - f U₁) ^ 2)) :=
    ((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2
  have hH_bd : ∃ M, ∀ U₀ U₁, |(f U₀ - f U₁) ^ 2| ≤ M := ⟨(2 * Mf) ^ 2, fun U₀ U₁ => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hab : |f U₀ - f U₁| ≤ 2 * Mf := by
      calc |f U₀ - f U₁| ≤ |f U₀| + |f U₁| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add (hMf U₀) (hMf U₁)
        _ = 2 * Mf := by ring
    have hsq : |f U₀ - f U₁| ^ 2 ≤ (2 * Mf) ^ 2 := by nlinarith [abs_nonneg (f U₀ - f U₁)]
    rwa [sq_abs] at hsq⟩
  rw [integral_slabPathMeasure_one_eq E _ hH_meas hH_bd]
  -- Expand `(f U₀ - f U₁)^2 = f U₀^2 - 2 f U₀ f U₁ + f U₁^2`
  rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ_nn, hMψ⟩
  let MK := kernelCMax S |β|
  have hMK_nn : 0 ≤ MK := (kernelCMax_pos S |β|).le
  have hint_term : ∀ (G : SpatialConfig S → SpatialConfig S → ℝ),
      Measurable (Function.uncurry G) → (∃ M, ∀ U₀ U₁, |G U₀ U₁| ≤ M) →
      Integrable (fun p : SpatialConfig S × SpatialConfig S =>
        G p.1 p.2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) (μ.prod μ) := by
    intro G hGm ⟨MG, hMG⟩
    exact Integrable.of_bound
      (((hGm.mul (E.ψ0.measurable.comp measurable_fst)).mul
        (measurable_wilsonTransferKernel S β)).mul
        (E.ψ0.measurable.comp measurable_snd)).aestronglyMeasurable
      (MG * Mψ * MK * Mψ) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (wilsonTransferKernel_pos S β p.1 p.2)]
        have h1 : |G p.1 p.2| * |E.ψ0 p.1| ≤ MG * Mψ :=
          mul_le_mul (hMG p.1 p.2) (hMψ p.1) (abs_nonneg _) (le_trans (abs_nonneg _) (hMG (fun _ => 1) (fun _ => 1)))
        have h2 : |G p.1 p.2| * |E.ψ0 p.1| * wilsonTransferKernel S β p.1 p.2 ≤ MG * Mψ * MK :=
          mul_le_mul h1 (wilsonTransferKernel_bounds_abs S β p.1 p.2).2 (wilsonTransferKernel_pos S β p.1 p.2).le
            (mul_nonneg (le_trans (abs_nonneg _) (hMG (fun _ => 1) (fun _ => 1))) hMψ_nn)
        exact mul_le_mul h2 (hMψ p.2) (abs_nonneg _) (mul_nonneg (mul_nonneg (le_trans (abs_nonneg _) (hMG (fun _ => 1) (fun _ => 1))) hMψ_nn) hMK_nn))
  have hint_f0 : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      f p.1 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) (μ.prod μ) :=
    hint_term (fun U₀ _ => f U₀ ^ 2) ((f.measurable'.comp measurable_fst).pow_const 2)
      ⟨Mf ^ 2, fun U₀ _ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |f U₀| ^ 2 ≤ Mf ^ 2 := by
          have hb : |f U₀| ≤ Mf := hMf U₀
          nlinarith [abs_nonneg (f U₀)]
        rwa [sq_abs] at h1⟩
  have hint_f1 : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      f p.2 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) (μ.prod μ) :=
    hint_term (fun _ U₁ => f U₁ ^ 2) ((f.measurable'.comp measurable_snd).pow_const 2)
      ⟨Mf ^ 2, fun _ U₁ => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |f U₁| ^ 2 ≤ Mf ^ 2 := by
          have hb : |f U₁| ≤ Mf := hMf U₁
          nlinarith [abs_nonneg (f U₁)]
        rwa [sq_abs] at h1⟩
  have hint_f01 : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
      (f p.1 * f p.2) * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) (μ.prod μ) :=
    hint_term (fun U₀ U₁ => f U₀ * f U₁)
      ((f.measurable'.comp measurable_fst).mul (f.measurable'.comp measurable_snd))
      ⟨Mf ^ 2, fun U₀ U₁ => by
        rw [abs_mul]
        calc |f U₀| * |f U₁| ≤ Mf * Mf := mul_le_mul (hMf U₀) (hMf U₁) (abs_nonneg _) hMf_nn
          _ = Mf ^ 2 := (sq Mf).symm⟩
  have hsplit : ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ =
      (∫ U₀, (∫ U₁, f U₀ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ) -
      2 * (∫ U₀, (∫ U₁, (f U₀ * f U₁) * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ) +
      (∫ U₀, (∫ U₁, f U₁ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ) := by
    rw [← integral_prod _ hint_f0, ← integral_prod _ hint_f01, ← integral_prod _ hint_f1,
      ← integral_prod _ (hint_term _ hH_meas hH_bd)]
    have hrew : (fun p : SpatialConfig S × SpatialConfig S =>
        (f p.1 - f p.2) ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) =
      fun p => (f p.1 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2 -
        2 * ((f p.1 * f p.2) * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2)) +
        f p.2 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2 := by
      funext p; ring
    have hsub_int : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
        f p.1 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2 -
        2 * ((f p.1 * f p.2) * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2)) (μ.prod μ) :=
      hint_f0.sub (hint_f01.const_mul 2)
    rw [hrew, integral_add hsub_int hint_f1,
      integral_sub hint_f0 (hint_f01.const_mul 2), integral_const_mul]
  -- Evaluate each of the 3 terms using `E.eigen` and symmetry of `wilsonTransferKernel`
  have hterm0 : (1 / E.r0) * ∫ U₀, (∫ U₁, f U₀ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ =
      l2NormSq (groundStateMeasure E) f := by
    have hinner : ∀ U₀, ∫ U₁, f U₀ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ =
        f U₀ ^ 2 * E.ψ0 U₀ * (E.r0 * E.ψ0 U₀) := fun U₀ => by
      have hrew : (fun U₁ => f U₀ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁) =
          fun U₁ => (f U₀ ^ 2 * E.ψ0 U₀) * (wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁) := by
        funext U₁; ring
      rw [hrew, integral_const_mul]
      have heig : ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ = E.r0 * E.ψ0 U₀ := by
        change transferOp S β E.ψ0 U₀ = (E.r0 • E.ψ0) U₀; rw [E.eigen]
      rw [heig]
    simp_rw [hinner]
    unfold l2NormSq groundStateMeasure
    have hdens_m : Measurable (fun U => ENNReal.ofReal (E.ψ0 U ^ 2)) :=
      ENNReal.measurable_ofReal.comp (E.ψ0.measurable.pow_const 2)
    rw [integral_withDensity_eq_integral_toReal_smul hdens_m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have hr0ne : E.r0 ≠ 0 := E.r0_pos.ne'
    field_simp [hr0ne]
  have hterm1 : ∫ U₀, (∫ U₁, f U₁ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ =
      ∫ U₀, (∫ U₁, f U₀ ^ 2 * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ := by
    rw [integral_integral_swap hint_f1]
    refine integral_congr_ae (Eventually.of_forall fun U₁ =>
      integral_congr_ae (Eventually.of_forall fun U₀ => ?_))
    dsimp only
    rw [wilsonTransferKernel_symm S β U₀ U₁]; ring
  have hterm01 : (1 / E.r0) * ∫ U₀, (∫ U₁, (f U₀ * f U₁) * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ) ∂μ =
      l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
    unfold l2Inner groundStateMeasure
    have hdens_m : Measurable (fun U => ENNReal.ofReal (E.ψ0 U ^ 2)) :=
      ENNReal.measurable_ofReal.comp (E.ψ0.measurable.pow_const 2)
    rw [integral_withDensity_eq_integral_toReal_smul hdens_m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    change (1 / E.r0) * ∫ U₁, (f U₀ * f U₁) * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ =
      E.ψ0 U₀ ^ 2 * (f U₀ * ((E.r0⁻¹ * (E.ψ0 U₀)⁻¹) * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * (E.ψ0 U₁ * f U₁) ∂μ))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    have hψne : E.ψ0 U₀ ≠ 0 := (E.ψ0_pos U₀).ne'
    have hr0ne : E.r0 ≠ 0 := E.r0_pos.ne'
    field_simp [hψne, hr0ne]
  have hdissip : doobDissip E 1 f =
      l2NormSq (groundStateMeasure E) f - l2Inner (groundStateMeasure E) f (doobMarkovOp E f) := by
    unfold doobDissip
    rw [Function.iterate_one]
    unfold l2Inner l2NormSq
    have h1 : Integrable (fun U => f U * f U) (groundStateMeasure E) :=
      (f * f).integrable (groundStateMeasure E)
    have h2 : Integrable (fun U => f U * doobMarkovOp E f U) (groundStateMeasure E) :=
      (f * doobMarkovOp E f).integrable (groundStateMeasure E)
    have hrew : (fun U => f U * (f - doobMarkovOp E f) U) =
        fun U => f U * f U - f U * doobMarkovOp E f U := by
      funext U; change f U * (f U - doobMarkovOp E f U) = _; ring
    rw [hrew, integral_sub h1 h2]
    simp_rw [sq]
  rw [hsplit, hterm1, hdissip]
  linarith [hterm0, hterm01]

/-- Symmetric nonnegative kernel restricted to a swap-symmetric measurable two-slice event `B₁`:
    `κ(U₀, U₁) = 1_{B₁}(U₀, U₁) * wilsonTransferKernel S β U₀ U₁`. -/
def restrictedWilsonSymmKernel {L : ℕ} [NeZero L] (β : ℝ)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁) : SymmNonnegKernel L where
  κ U₀ U₁ := B₁.indicator (fun _ => (1 : ℝ)) (U₀, U₁) * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁
  meas := (measurable_const.indicator hB₁_meas).mul (measurable_wilsonTransferKernel (spatialTorus3D L) β)
  nonneg U₀ U₁ := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (wilsonTransferKernel_pos (spatialTorus3D L) β U₀ U₁).le
  symm U₀ U₁ := by
    rw [wilsonTransferKernel_symm (spatialTorus3D L) β U₀ U₁]
    congr 1
    by_cases h : (U₀, U₁) ∈ B₁
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hB₁_swap U₀ U₁).mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hB₁_swap U₀ U₁).mp h)]
  M := kernelCMax (spatialTorus3D L) |β|
  M_nonneg := (kernelCMax_pos (spatialTorus3D L) |β|).le
  le_M U₀ U₁ := by
    have h1 : B₁.indicator (fun _ => (1 : ℝ)) (U₀, U₁) ≤ 1 := by
      by_cases h : (U₀, U₁) ∈ B₁
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact zero_le_one
    calc B₁.indicator (fun _ => (1 : ℝ)) (U₀, U₁) * wilsonTransferKernel (spatialTorus3D L) β U₀ U₁
        ≤ 1 * kernelCMax (spatialTorus3D L) |β| :=
          mul_le_mul h1 (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U₀ U₁).2
            (wilsonTransferKernel_pos (spatialTorus3D L) β U₀ U₁).le zero_le_one
      _ = kernelCMax (spatialTorus3D L) |β| := one_mul _

/-- Centered observable `f - E_π[f]` as a `BoundedMeasurableObs`. -/
def centeredObs {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := f U - ∫ V, f V ∂(groundStateMeasure E)
  measurable' := f.measurable'.sub measurable_const
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    refine ⟨M + |∫ V, f V ∂(groundStateMeasure E)|, fun U => ?_⟩
    exact (abs_sub _ _).trans (add_le_add_left (hM U) _)

/-- **Two-Slice Path-to-Slice Bound for Swap-Symmetric `B₁`:**
    For ANY bounded measurable `f` and swap-symmetric measurable `B₁ ⊆ Cfg × Cfg`,
    setting `g = centeredObs E f` and `φ = g * E.ψ0`:
    `∫ U in {U | (U 0, U 1) ∈ B₁}, (f (U 0) - E_π[f]) ^ 2 ∂(slabPathMeasure E 1) ≤ (1 / E.r0) * ⟨φ, opK K_{B₁} φ⟩_Haar + doobDissip E 1 f`. -/
theorem twoSlice_bad_setIntegral_le_opK_add_doobDissip {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let g := centeredObs E f
    let φ := g * E.ψ0
    let K_B := restrictedWilsonSymmKernel β B₁ hB₁_meas hB₁_swap
    let B₁_path : Set (Fin 2 → SpatialConfig (spatialTorus3D L)) := {U | (U 0, U 1) ∈ B₁}
    ∫ U in B₁_path, (g (U 0)) ^ 2 ∂(slabPathMeasure E 1) ≤
      (1 / E.r0) * l2Inner (sliceHaar (spatialTorus3D L)) φ (opK K_B φ) + doobDissip E 1 f := by
  intro g φ K_B B₁_path
  let S := spatialTorus3D L
  let μ := sliceHaar S
  let μ₂ := slabPathMeasure E 1
  have hBpath_meas : MeasurableSet B₁_path :=
    hB₁_meas.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  let indB : SpatialConfig S → SpatialConfig S → ℝ := fun U₀ U₁ =>
    B₁.indicator (fun _ => (1 : ℝ)) (U₀, U₁)
  have hindB_meas : Measurable (Function.uncurry indB) := measurable_const.indicator hB₁_meas
  have hindB_nn : ∀ U₀ U₁, 0 ≤ indB U₀ U₁ := fun U₀ U₁ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hindB_le1 : ∀ U₀ U₁, indB U₀ U₁ ≤ 1 := fun U₀ U₁ => by
    by_cases h : (U₀, U₁) ∈ B₁
    · simp [indB, h]
    · simp [indB, h]
  rcases g.bounded' with ⟨Mg, hMg_raw⟩
  have hMg : ∀ U, |g U| ≤ Mg := hMg_raw
  have hMg_nn : 0 ≤ Mg := le_trans (abs_nonneg _) (hMg (fun _ => 1))
  -- Rewrite `∫_{B₁_path} g(U 0)^2 dμ₂` as full integral with `indB`
  have hLHS : ∫ U in B₁_path, (g (U 0)) ^ 2 ∂μ₂ =
      ∫ U, indB (U 0) (U 1) * (g (U 0)) ^ 2 ∂μ₂ := by
    rw [← integral_indicator hBpath_meas]
    congr 1; funext U
    by_cases h : (U 0, U 1) ∈ B₁
    · have h' : U ∈ B₁_path := h
      simp [indB, h, h']
    · have h' : U ∉ B₁_path := h
      simp [indB, h, h']
  -- By swap symmetry of `B₁` and symmetry of `wilsonTransferKernel`,
  -- `∫ indB(U₀, U₁) g(U₁)² dμ₂ = ∫ indB(U₀, U₁) g(U₀)² dμ₂`
  have hswap_eq : ∫ U, indB (U 0) (U 1) * (g (U 1)) ^ 2 ∂μ₂ =
      ∫ U, indB (U 0) (U 1) * (g (U 0)) ^ 2 ∂μ₂ := by
    have hm0 : Measurable (Function.uncurry fun U₀ U₁ : SpatialConfig S => indB U₀ U₁ * g U₀ ^ 2) :=
      hindB_meas.mul ((g.measurable'.comp measurable_fst).pow_const 2)
    have hm1 : Measurable (Function.uncurry fun U₀ U₁ : SpatialConfig S => indB U₀ U₁ * g U₁ ^ 2) :=
      hindB_meas.mul ((g.measurable'.comp measurable_snd).pow_const 2)
    have hbd0 : ∃ M, ∀ U₀ U₁, |indB U₀ U₁ * g U₀ ^ 2| ≤ M := ⟨Mg ^ 2, fun U₀ U₁ => by
      rw [abs_of_nonneg (mul_nonneg (hindB_nn U₀ U₁) (sq_nonneg _))]
      have hg2 : g U₀ ^ 2 ≤ Mg ^ 2 := by
        have h1 : |g U₀| ^ 2 ≤ Mg ^ 2 := by nlinarith [hMg U₀, abs_nonneg (g U₀)]
        rwa [sq_abs] at h1
      calc indB U₀ U₁ * g U₀ ^ 2 ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 U₀ U₁) hg2 (sq_nonneg _) zero_le_one
        _ = Mg ^ 2 := one_mul _⟩
    have hbd1 : ∃ M, ∀ U₀ U₁, |indB U₀ U₁ * g U₁ ^ 2| ≤ M := ⟨Mg ^ 2, fun U₀ U₁ => by
      rw [abs_of_nonneg (mul_nonneg (hindB_nn U₀ U₁) (sq_nonneg _))]
      have hg2 : g U₁ ^ 2 ≤ Mg ^ 2 := by
        have h1 : |g U₁| ^ 2 ≤ Mg ^ 2 := by nlinarith [hMg U₁, abs_nonneg (g U₁)]
        rwa [sq_abs] at h1
      calc indB U₀ U₁ * g U₁ ^ 2 ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 U₀ U₁) hg2 (sq_nonneg _) zero_le_one
        _ = Mg ^ 2 := one_mul _⟩
    rw [integral_slabPathMeasure_one_eq E _ hm1 hbd1, integral_slabPathMeasure_one_eq E _ hm0 hbd0]
    congr 1
    rcases E.ψ0.nonneg_bound with ⟨Mψ, hMψ_nn, hMψ⟩
    let MK := kernelCMax S |β|
    have hint1 : Integrable (fun p : SpatialConfig S × SpatialConfig S =>
        indB p.1 p.2 * g p.2 ^ 2 * E.ψ0 p.1 * wilsonTransferKernel S β p.1 p.2 * E.ψ0 p.2) (μ.prod μ) :=
      Integrable.of_bound
        (((hm1.mul (E.ψ0.measurable.comp measurable_fst)).mul
          (measurable_wilsonTransferKernel S β)).mul
          (E.ψ0.measurable.comp measurable_snd)).aestronglyMeasurable
        (Mg ^ 2 * Mψ * MK * Mψ) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_pos (wilsonTransferKernel_pos S β p.1 p.2)]
          have hg2 : g p.2 ^ 2 ≤ Mg ^ 2 := by
            have h1 : |g p.2| ^ 2 ≤ Mg ^ 2 := by nlinarith [hMg p.2, abs_nonneg (g p.2)]
            rwa [sq_abs] at h1
          have h0 : |indB p.1 p.2 * g p.2 ^ 2| ≤ Mg ^ 2 := by
            rw [abs_of_nonneg (mul_nonneg (hindB_nn p.1 p.2) (sq_nonneg _))]
            calc indB p.1 p.2 * g p.2 ^ 2 ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 p.1 p.2) hg2 (sq_nonneg _) zero_le_one
              _ = Mg ^ 2 := one_mul _
          have h1 := mul_le_mul h0 (hMψ p.1) (abs_nonneg _) (sq_nonneg Mg)
          have h2 := mul_le_mul h1 (wilsonTransferKernel_bounds_abs S β p.1 p.2).2
            (wilsonTransferKernel_pos S β p.1 p.2).le (mul_nonneg (sq_nonneg Mg) hMψ_nn)
          exact mul_le_mul h2 (hMψ p.2) (abs_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg Mg) hMψ_nn) (kernelCMax_pos S |β|).le))
    rw [integral_integral_swap hint1]
    refine integral_congr_ae (Eventually.of_forall fun U₁ =>
      integral_congr_ae (Eventually.of_forall fun U₀ => ?_))
    dsimp only
    have hB_eq : indB U₀ U₁ = indB U₁ U₀ := by
      by_cases h : (U₀, U₁) ∈ B₁
      · simp [indB, h, (hB₁_swap U₀ U₁).mpr h]
      · simp [indB, h, mt (hB₁_swap U₀ U₁).mp h]
    rw [hB_eq, wilsonTransferKernel_symm S β U₀ U₁]; ring
  -- Cross term equals `(1 / E.r0) * ⟨φ, opK K_B φ⟩_Haar`
  have hcross_eq : ∫ U, indB (U 0) (U 1) * (g (U 0) * g (U 1)) ∂μ₂ =
      (1 / E.r0) * l2Inner μ φ (opK K_B φ) := by
    have hm : Measurable (Function.uncurry fun U₀ U₁ : SpatialConfig S => indB U₀ U₁ * (g U₀ * g U₁)) :=
      hindB_meas.mul ((g.measurable'.comp measurable_fst).mul (g.measurable'.comp measurable_snd))
    have hbd : ∃ M, ∀ U₀ U₁, |indB U₀ U₁ * (g U₀ * g U₁)| ≤ M := ⟨Mg ^ 2, fun U₀ U₁ => by
      rw [abs_mul, abs_of_nonneg (hindB_nn U₀ U₁), abs_mul]
      have h1 : |g U₀| * |g U₁| ≤ Mg ^ 2 := by
        calc |g U₀| * |g U₁| ≤ Mg * Mg := mul_le_mul (hMg U₀) (hMg U₁) (abs_nonneg _) hMg_nn
          _ = Mg ^ 2 := (sq Mg).symm
      calc indB U₀ U₁ * (|g U₀| * |g U₁|) ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 U₀ U₁) h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = Mg ^ 2 := one_mul _⟩
    rw [integral_slabPathMeasure_one_eq E _ hm hbd]
    congr 1
    unfold l2Inner opK
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    change ∫ U₁, indB U₀ U₁ * (g U₀ * g U₁) * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ =
      (g U₀ * E.ψ0 U₀) * ∫ U₁, K_B.κ U₀ U₁ * (g U₁ * E.ψ0 U₁) ∂μ
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    change indB U₀ U₁ * (g U₀ * g U₁) * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ =
      (g U₀ * E.ψ0 U₀) * (indB U₀ U₁ * wilsonTransferKernel S β U₀ U₁ * (g U₁ * E.ψ0 U₁))
    ring
  -- Pointwise algebraic identity: `indB * (g₀² + g₁²) = 2 * indB * (g₀ g₁) + indB * (g₀ - g₁)² ≤ 2 * indB * (g₀ g₁) + (g₀ - g₁)²`
  have hindB_path_meas : Measurable (fun U : Fin 2 → SpatialConfig S => indB (U 0) (U 1)) := by
    change Measurable (Function.uncurry indB ∘ fun U : Fin 2 → SpatialConfig S => (U 0, U 1))
    exact hindB_meas.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hint_g0 : Integrable (fun U : Fin 2 → SpatialConfig S => indB (U 0) (U 1) * (g (U 0)) ^ 2) μ₂ :=
    Integrable.of_bound
      (hindB_path_meas.mul ((g.measurable'.comp (measurable_pi_apply 0)).pow_const 2)).aestronglyMeasurable
      (Mg ^ 2) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hindB_nn _ _) (sq_nonneg _))]
        have hg2 : g (U 0) ^ 2 ≤ Mg ^ 2 := by
          have h1 : |g (U 0)| ^ 2 ≤ Mg ^ 2 := by nlinarith [hMg (U 0), abs_nonneg (g (U 0))]
          rwa [sq_abs] at h1
        calc indB (U 0) (U 1) * g (U 0) ^ 2 ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 _ _) hg2 (sq_nonneg _) zero_le_one
          _ = Mg ^ 2 := one_mul _)
  have hint_g1 : Integrable (fun U : Fin 2 → SpatialConfig S => indB (U 0) (U 1) * (g (U 1)) ^ 2) μ₂ :=
    Integrable.of_bound
      (hindB_path_meas.mul ((g.measurable'.comp (measurable_pi_apply 1)).pow_const 2)).aestronglyMeasurable
      (Mg ^ 2) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hindB_nn _ _) (sq_nonneg _))]
        have hg2 : g (U 1) ^ 2 ≤ Mg ^ 2 := by
          have h1 : |g (U 1)| ^ 2 ≤ Mg ^ 2 := by nlinarith [hMg (U 1), abs_nonneg (g (U 1))]
          rwa [sq_abs] at h1
        calc indB (U 0) (U 1) * g (U 1) ^ 2 ≤ 1 * Mg ^ 2 := mul_le_mul (hindB_le1 _ _) hg2 (sq_nonneg _) zero_le_one
          _ = Mg ^ 2 := one_mul _)
  have hint_cross : Integrable (fun U : Fin 2 → SpatialConfig S => indB (U 0) (U 1) * (g (U 0) * g (U 1))) μ₂ :=
    Integrable.of_bound
      (hindB_path_meas.mul ((g.measurable'.comp (measurable_pi_apply 0)).mul (g.measurable'.comp (measurable_pi_apply 1)))).aestronglyMeasurable
      (Mg ^ 2) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hindB_nn _ _), abs_mul]
        have h1 : |g (U 0)| * |g (U 1)| ≤ Mg ^ 2 := by
          calc |g (U 0)| * |g (U 1)| ≤ Mg * Mg := mul_le_mul (hMg (U 0)) (hMg (U 1)) (abs_nonneg _) hMg_nn
            _ = Mg ^ 2 := (sq Mg).symm
        calc indB (U 0) (U 1) * (|g (U 0)| * |g (U 1)|) ≤ 1 * Mg ^ 2 :=
              mul_le_mul (hindB_le1 _ _) h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
          _ = Mg ^ 2 := one_mul _)
  have hint_diff : Integrable (fun U : Fin 2 → SpatialConfig S => (g (U 0) - g (U 1)) ^ 2) μ₂ :=
    Integrable.of_bound
      (((g.measurable'.comp (measurable_pi_apply 0)).sub (g.measurable'.comp (measurable_pi_apply 1))).pow_const 2).aestronglyMeasurable
      ((2 * Mg) ^ 2) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hab : |g (U 0) - g (U 1)| ≤ 2 * Mg :=
          (abs_sub _ _).trans (by linarith [hMg (U 0), hMg (U 1)])
        have hsq : |g (U 0) - g (U 1)| ^ 2 ≤ (2 * Mg) ^ 2 := by nlinarith [abs_nonneg (g (U 0) - g (U 1))]
        rwa [sq_abs] at hsq)
  have hmain : ∫ U, (indB (U 0) (U 1) * (g (U 0)) ^ 2 + indB (U 0) (U 1) * (g (U 1)) ^ 2) ∂μ₂ ≤
      ∫ U, (2 * (indB (U 0) (U 1) * (g (U 0) * g (U 1))) + (g (U 0) - g (U 1)) ^ 2) ∂μ₂ :=
    integral_mono (hint_g0.add hint_g1) ((hint_cross.const_mul 2).add hint_diff) fun U => by
      have h1 : indB (U 0) (U 1) * (g (U 0)) ^ 2 + indB (U 0) (U 1) * (g (U 1)) ^ 2 =
          2 * (indB (U 0) (U 1) * (g (U 0) * g (U 1))) + indB (U 0) (U 1) * (g (U 0) - g (U 1)) ^ 2 := by ring
      rw [h1]
      have h2 : indB (U 0) (U 1) * (g (U 0) - g (U 1)) ^ 2 ≤ 1 * (g (U 0) - g (U 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right (hindB_le1 _ _) (sq_nonneg _)
      linarith
  rw [integral_add hint_g0 hint_g1, integral_add (hint_cross.const_mul 2) hint_diff,
    integral_const_mul, hswap_eq, hcross_eq] at hmain
  have hdiff_eq : ∫ U, (g (U 0) - g (U 1)) ^ 2 ∂μ₂ = 2 * doobDissip E 1 f := by
    have hpt : (fun U : Fin 2 → SpatialConfig S => (g (U 0) - g (U 1)) ^ 2) =
        fun U => (f (U 0) - f (U 1)) ^ 2 := by
      funext U
      change ((f (U 0) - ∫ V, f V ∂(groundStateMeasure E)) - (f (U 1) - ∫ V, f V ∂(groundStateMeasure E))) ^ 2 = _
      ring
    rw [hpt]
    exact integral_twoSlice_sq_diff_eq_two_doobDissip E f
  rw [hdiff_eq] at hmain
  rw [hLHS]
  linarith

private theorem twoSlice_restricted_trace_le {L : ℕ} [NeZero L] {β : ℝ}
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))] :
    let K_B := restrictedWilsonSymmKernel β B₁ hB₁_meas hB₁_swap
    (∫ U, iterK K_B (2 * (2 * n)) U U ∂(sliceHaar (spatialTorus3D L))) ≤
      tempGaugeZ L β n * tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) := by
  intro K_B
  let S := spatialTorus3D L
  let μ := sliceHaar S
  rw [← periodicCycle_eq_iterK_trace (N := 2 * (2 * n)) K_B]
  have hpull : (∫ h : ZMod (2 * (2 * n)) → SpatialConfig S,
        ∏ t : ZMod (2 * (2 * n)), K_B.κ (h t) (h (t + 1))
        ∂(Measure.pi fun _ : ZMod (2 * (2 * n)) => μ)) =
      ∫ U : TempCfg L n,
        (∏ t : ZMod (2 * (2 * n)),
          B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) *
        tempGaugeWeight L β n U ∂(tempHaar L n) := by
    rw [← (measurePreserving_tempCfgToSlicesEquiv L n).integral_comp'
      (fun h => ∏ t : ZMod (2 * (2 * n)), K_B.κ (h t) (h (t + 1)))]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change (∏ t : ZMod (2 * (2 * n)),
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1)) *
          wilsonTransferKernel S β (tempSlice U t) (tempSlice U (t + 1))) = _
    rw [Finset.prod_mul_distrib]
    rfl
  rw [hpull]
  unfold tempGaugeExpect
  rw [mul_div_cancel₀ _ (tempGaugeZ_pos (L := L) (n := n) β).ne']
  have hmeas_ind : ∀ t : ZMod (2 * (2 * n)),
      Measurable (fun U : TempCfg L n =>
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) := fun t =>
    (measurable_const.indicator hB₁_meas).comp
      ((measurable_tempSlice t).prodMk (measurable_tempSlice (t + 1)))
  have hmeas_all : Measurable (fun U : TempCfg L n =>
      (∏ t : ZMod (2 * (2 * n)),
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) *
      tempGaugeWeight L β n U) :=
    (Finset.measurable_prod _ fun (t : ZMod (2 * (2 * n))) _ => hmeas_ind t).mul
      (measurable_tempGaugeWeight β)
  have hmeas_even : Measurable (fun U : TempCfg L n =>
      (∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) *
      tempGaugeWeight L β n U) :=
    (Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ => hmeas_ind (parityEmbed n 0 j)).mul
      (measurable_tempGaugeWeight β)
  have hint_all : Integrable (fun U : TempCfg L n =>
      (∏ t : ZMod (2 * (2 * n)),
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) *
      tempGaugeWeight L β n U) (tempHaar L n) :=
    Integrable.of_bound hmeas_all.aestronglyMeasurable
      (kernelCMax S |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ t : ZMod (2 * (2 * n)),
            B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (fun t _ => by
              by_cases h : (tempSlice U t, tempSlice U (t + 1)) ∈ B₁ <;> simp [h])
        calc _ ≤ 1 * kernelCMax S |β| ^ (2 * (2 * n)) :=
              mul_le_mul hp1 (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
          _ = _ := one_mul _)
  have hint_even : Integrable (fun U : TempCfg L n =>
      (∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) *
      tempGaugeWeight L β n U) (tempHaar L n) :=
    Integrable.of_bound hmeas_even.aestronglyMeasurable
      (kernelCMax S |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ j : ZMod (2 * n),
            B₁.indicator (fun _ => (1 : ℝ))
              (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (fun j _ => by
              by_cases h : (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) ∈ B₁ <;> simp [h])
        calc _ ≤ 1 * kernelCMax S |β| ^ (2 * (2 * n)) :=
              mul_le_mul hp1 (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
          _ = _ := one_mul _)
  refine integral_mono hint_all hint_even fun U =>
    mul_le_mul_of_nonneg_right ?_ (tempGaugeWeight_pos β U).le
  let S_even : Finset (ZMod (2 * (2 * n))) := Finset.univ.image (parityEmbed n 0)
  have hsub : (∏ t : ZMod (2 * (2 * n)),
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) ≤
      ∏ t ∈ S_even,
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1)) := by
    rw [← Finset.prod_mul_prod_compl S_even]
    have hcomp_le1 : ∏ t ∈ S_evenᶜ,
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1)) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (fun t _ => by
          by_cases h : (tempSlice U t, tempSlice U (t + 1)) ∈ B₁ <;> simp [h])
    calc _ ≤ (∏ t ∈ S_even, B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1))) * 1 :=
          mul_le_mul_of_nonneg_left hcomp_le1
            (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = _ := mul_one _
  calc _ ≤ ∏ t ∈ S_even,
        B₁.indicator (fun _ => (1 : ℝ)) (tempSlice U t, tempSlice U (t + 1)) := hsub
    _ = ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) :=
      Finset.prod_image fun a _ b _ hab => parityEmbed_injective n 0 hab

/-- The same even-slab dissemination controls the squared operator norm
of the marked kernel, with the ground-state normalization explicit. -/
theorem twoSlice_trace_normSq_le_of_tail {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ : 0 ≤ ρ_step)
    (B : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB : MeasurableSet B)
    (hSwap : ∀ x y, (y, x) ∈ B ↔ (x, y) ∈ B)
    (N : ℕ)
    (hPeriod : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))], N ≤ n →
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n))
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let K := restrictedWilsonSymmKernel β B hB hSwap
    l2NormSq (sliceHaar (spatialTorus3D L)) (opK K φ) ≤
      E.r0 ^ 2 * ρ_step * l2NormSq (sliceHaar (spatialTorus3D L)) φ := by
  intro K
  let μ := sliceHaar (spatialTorus3D L)
  let C := kernelCMax (spatialTorus3D L) |β| / (E.r0 * E.m_ψ)
  have hC : 0 < C := div_pos (kernelCMax_pos _ _) (mul_pos E.r0_pos E.m_ψ_pos)
  refine le_of_pow_two_mul_le_const_mul_of_tail (l2NormSq_nonneg μ _)
    (mul_nonneg (mul_nonneg (sq_nonneg _) hρ) (l2NormSq_nonneg μ _)) hC
    (max N 1) fun n hn => ?_
  have hn₁ : 1 ≤ n := (le_max_right N 1).trans hn
  haveI : NeZero (2 * n) := ⟨by omega⟩
  haveI : NeZero (2 * (2 * n)) := ⟨by omega⟩
  have htrace := twoSlice_restricted_trace_le (β := β) B hB hSwap n
  have hZ := tempGaugeZ_le_r0_pow (n := n) E
  have hP := hPeriod n ((le_max_left N 1).trans hn)
  have hP₀ : 0 ≤ tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
      B.indicator (fun _ => (1 : ℝ))
        (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) := by
    unfold tempGaugeExpect
    exact div_nonneg (integral_nonneg fun U => mul_nonneg
      (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos (L := L) (n := n) β).le
  calc
    _ ≤ (∫ U, iterK K (2 * (2 * n)) U U ∂μ) * l2NormSq μ φ ^ (2 * n) :=
      opK_l2NormSq_pow_le_trace K (by omega) φ
    _ ≤ (tempGaugeZ L β n * _) * l2NormSq μ φ ^ (2 * n) :=
      mul_le_mul_of_nonneg_right htrace (pow_nonneg (l2NormSq_nonneg μ φ) _)
    _ ≤ ((C * E.r0 ^ (2 * (2 * n))) * ρ_step ^ (2 * n)) * l2NormSq μ φ ^ (2 * n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hZ hP hP₀ (mul_nonneg hC.le (pow_nonneg E.r0_pos.le _)))
        (pow_nonneg (l2NormSq_nonneg μ φ) _)
    _ = _ := by rw [mul_pow, mul_pow, pow_mul]; ring

/-- The disseminated even-slab bound controls the restricted transfer quadratic form. -/
theorem twoSlice_trace_quadratic_le_of_tail {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ_nn : 0 ≤ ρ_step)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (N : ℕ)
    (hprob : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))], N ≤ n →
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n))
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (1 / E.r0) * l2Inner (sliceHaar (spatialTorus3D L)) φ
        (opK (restrictedWilsonSymmKernel β B₁ hB₁_meas hB₁_swap) φ) ≤
      Real.sqrt ρ_step * l2NormSq (sliceHaar (spatialTorus3D L)) φ := by
  let S := spatialTorus3D L
  let μ := sliceHaar S
  let K_B := restrictedWilsonSymmKernel β B₁ hB₁_meas hB₁_swap
  let X : ℝ := (1 / E.r0) * l2Inner μ φ (opK K_B φ)
  let Y : ℝ := Real.sqrt ρ_step * l2NormSq μ φ
  have hY_nn : 0 ≤ Y := mul_nonneg (Real.sqrt_nonneg _) (l2NormSq_nonneg μ φ)
  have hX_le_Y : X ≤ Y := by
    by_cases hX_nn : 0 ≤ X
    · let C : ℝ := kernelCMax S |β| / (E.r0 * E.m_ψ)
      have hC_pos : 0 < C := div_pos (kernelCMax_pos S |β|) (mul_pos E.r0_pos E.m_ψ_pos)
      have hX2_le_Y2 : X ^ 2 ≤ Y ^ 2 := by
        refine le_of_pow_two_mul_le_const_mul_of_tail (sq_nonneg X) (sq_nonneg Y) hC_pos (max N 1) fun n hn => ?_
        have hn₁ : 1 ≤ n := (le_max_right N 1).trans hn
        haveI : NeZero (2 * n) := ⟨by omega⟩
        haveI : NeZero (2 * (2 * n)) := ⟨by omega⟩
        -- Step 1: `opK_inner_pow_le_trace` with `k = 2 * n` (`2 * k = 4 * n`)
        have htr := opK_inner_pow_le_trace K_B (k := 2 * n) (by omega) φ
        -- Step 2: Express `Tr(K_B^{4n})` as `tempGaugeExpect` of all-slice product,
        -- then drop odd factors `t = 2j + 1` to leave the `2n` even slabs `t = parityEmbed n 0 j`.
        have htrace_le := twoSlice_restricted_trace_le (β := β) B₁ hB₁_meas hB₁_swap n
        -- Step 3: Combine `htr`, `htrace_le`, `tempGaugeZ_le_r0_pow`, and `hprob`
        have hZ := tempGaugeZ_le_r0_pow (n := n) E
        have hpr := hprob n ((le_max_left N 1).trans hn)
        have htr_bound : ∫ U, iterK K_B (2 * (2 * n)) U U ∂μ ≤
            C * E.r0 ^ (2 * (2 * n)) * ρ_step ^ (2 * n) := by
          calc ∫ U, iterK K_B (2 * (2 * n)) U U ∂μ
              ≤ tempGaugeZ L β n * tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
                  B₁.indicator (fun _ => (1 : ℝ))
                    (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) := htrace_le
            _ ≤ (C * E.r0 ^ (2 * (2 * n))) * ρ_step ^ (2 * n) :=
                mul_le_mul hZ hpr
                  (div_nonneg (integral_nonneg fun U => mul_nonneg
                    (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
                    (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos (L := L) (n := n) β).le)
                  (mul_nonneg hC_pos.le (pow_nonneg E.r0_pos.le _))
            _ = C * E.r0 ^ (2 * (2 * n)) * ρ_step ^ (2 * n) := by ring
        have hX4 : (X ^ 2) ^ (2 * n) = (1 / E.r0) ^ (2 * (2 * n)) * (l2Inner μ φ (opK K_B φ)) ^ (2 * (2 * n)) := by
          dsimp only [X]; rw [← pow_mul, mul_pow]
        have hY4 : (Y ^ 2) ^ (2 * n) = ρ_step ^ (2 * n) * (l2NormSq μ φ) ^ (2 * (2 * n)) := by
          dsimp only [Y]; rw [mul_pow, Real.sq_sqrt hρ_nn, mul_pow, ← pow_mul]
        rw [hX4, hY4]
        calc (1 / E.r0) ^ (2 * (2 * n)) * (l2Inner μ φ (opK K_B φ)) ^ (2 * (2 * n))
            ≤ (1 / E.r0) ^ (2 * (2 * n)) *
                ((∫ U, iterK K_B (2 * (2 * n)) U U ∂μ) * (l2NormSq μ φ) ^ (2 * (2 * n))) :=
              mul_le_mul_of_nonneg_left htr (pow_nonneg (div_nonneg zero_le_one E.r0_pos.le) _)
          _ ≤ (1 / E.r0) ^ (2 * (2 * n)) *
                ((C * E.r0 ^ (2 * (2 * n)) * ρ_step ^ (2 * n)) * (l2NormSq μ φ) ^ (2 * (2 * n))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right htr_bound (pow_nonneg (l2NormSq_nonneg μ φ) _))
                (pow_nonneg (div_nonneg zero_le_one E.r0_pos.le) _)
          _ = C * (ρ_step ^ (2 * n) * (l2NormSq μ φ) ^ (2 * (2 * n))) := by
              have hr0ne : E.r0 ^ (2 * (2 * n)) ≠ 0 := (pow_pos E.r0_pos _).ne'
              rw [one_div, inv_pow]
              field_simp [hr0ne]
      nlinarith
    · exact (le_of_lt (not_le.mp hX_nn)).trans hY_nn
  exact hX_le_Y

/-- The disseminated even-slab bound controls the restricted transfer quadratic form. -/
theorem twoSlice_trace_quadratic_le {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ_nn : 0 ≤ ρ_step)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (hprob : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))],
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n))
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (1 / E.r0) * l2Inner (sliceHaar (spatialTorus3D L)) φ
        (opK (restrictedWilsonSymmKernel β B₁ hB₁_meas hB₁_swap) φ) ≤
      Real.sqrt ρ_step * l2NormSq (sliceHaar (spatialTorus3D L)) φ :=
  twoSlice_trace_quadratic_le_of_tail E hρ_nn B₁ hB₁_meas hB₁_swap 0
    (fun n _ _ _ => hprob n) φ

/-- A symmetric restricted transfer bound on a tail of periods controls
the corresponding centered squared mass on the native stationary pair. -/
theorem twoSlice_opK_trace_limit_le_of_tail {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ_nn : 0 ≤ ρ_step)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (N : ℕ)
    (hprob : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))], N ≤ n →
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let B₁_path : Set (Fin 2 → SpatialConfig (spatialTorus3D L)) := {U | (U 0, U 1) ∈ B₁}
    ∫ U in B₁_path, (f (U 0) - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(slabPathMeasure E 1) ≤
      Real.sqrt ρ_step * centeredVar (groundStateMeasure E) (fun U => f U) + doobDissip E 1 f := by
  intro B₁_path
  let S := spatialTorus3D L
  let μ := sliceHaar S
  let g := centeredObs E f
  let φ := g * E.ψ0
  have hbase := twoSlice_bad_setIntegral_le_opK_add_doobDissip E B₁ hB₁_meas hB₁_swap f
  -- Suffices to show `(1 / E.r0) * ⟨φ, opK K_B φ⟩_Haar ≤ √ρ_step * centeredVar π f`
  have hnorm_φ : l2NormSq μ φ = centeredVar (groundStateMeasure E) (fun U => f U) := by
    unfold l2NormSq centeredVar
    have hdens_m : Measurable (fun U => ENNReal.ofReal (E.ψ0 U ^ 2)) :=
      ENNReal.measurable_ofReal.comp (E.ψ0.measurable.pow_const 2)
    conv_rhs => rw [groundStateMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul hdens_m
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    change ((f U - ∫ V, f V ∂(groundStateMeasure E)) * E.ψ0 U) ^ 2 =
      E.ψ0 U ^ 2 * (f U - ∫ V, f V ∂(groundStateMeasure E)) ^ 2
    ring
  have hquadratic := twoSlice_trace_quadratic_le_of_tail E hρ_nn B₁ hB₁_meas hB₁_swap N hprob φ
  rw [hnorm_φ] at hquadratic
  exact hbase.trans (add_le_add_left hquadratic _)

/-- The all-period version of the restricted stationary transfer estimate. -/
theorem twoSlice_opK_trace_limit_le {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ_nn : 0 ≤ ρ_step)
    (B₁ : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB₁_meas : MeasurableSet B₁)
    (hB₁_swap : ∀ U₀ U₁, (U₁, U₀) ∈ B₁ ↔ (U₀, U₁) ∈ B₁)
    (hprob : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))],
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B₁.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    let B₁_path : Set (Fin 2 → SpatialConfig (spatialTorus3D L)) := {U | (U 0, U 1) ∈ B₁}
    ∫ U in B₁_path, (f (U 0) - ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(slabPathMeasure E 1) ≤
      Real.sqrt ρ_step * centeredVar (groundStateMeasure E) (fun U => f U) + doobDissip E 1 f :=
  twoSlice_opK_trace_limit_le_of_tail E hρ_nn B₁ hB₁_meas hB₁_swap 0
    (fun n _ _ _ => hprob n) f

/-- A disseminated periodic event bounds the probability of the corresponding event
on the actual stationary Wilson slab. Apply the trace quadratic estimate to
the ground state itself, whose slice Haar norm is one. -/
theorem twoSlice_event_probability_le_of_tail {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ : 0 ≤ ρ_step)
    (B : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB : MeasurableSet B)
    (hSwap : ∀ U₀ U₁, (U₁, U₀) ∈ B ↔ (U₀, U₁) ∈ B)
    (N : ℕ)
    (hPeriod : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))], N ≤ n →
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n)) :
    (slabPathMeasure E 1).real {U | (U 0, U 1) ∈ B} ≤ Real.sqrt ρ_step := by
  let S := spatialTorus3D L
  let bad : Set (Fin 2 → SpatialConfig S) := {U | (U 0, U 1) ∈ B}
  let mark (U₀ U₁ : SpatialConfig S) := B.indicator (fun _ => (1 : ℝ)) (U₀, U₁)
  have hMeas : MeasurableSet bad :=
    hB.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hMark : Measurable (Function.uncurry mark) := measurable_const.indicator hB
  have hBound : ∃ M, ∀ U₀ U₁, |mark U₀ U₁| ≤ M :=
    ⟨1, fun U₀ U₁ => by by_cases h : (U₀, U₁) ∈ B <;> simp [mark, h]⟩
  change (slabPathMeasure E 1).real bad ≤ Real.sqrt ρ_step
  have hRead : (slabPathMeasure E 1).real bad =
      ∫ U, mark (U 0) (U 1) ∂(slabPathMeasure E 1) := by
    calc
      _ = ∫ _ in bad, (1 : ℝ) ∂(slabPathMeasure E 1) := by
        simp
      _ = _ := by
        rw [← integral_indicator hMeas]
        rfl
  rw [hRead, integral_slabPathMeasure_one_eq E mark hMark hBound]
  have hQuadratic := twoSlice_trace_quadratic_le_of_tail E hρ B hB hSwap N hPeriod E.ψ0
  rw [E.norm_sq_eq_one, mul_one] at hQuadratic
  refine le_trans ?_ hQuadratic
  apply le_of_eq
  congr 1
  unfold l2Inner
  refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
  change (∫ U₁, mark U₀ U₁ * E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
      ∂(sliceHaar S)) =
    E.ψ0 U₀ * ∫ U₁, mark U₀ U₁ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂(sliceHaar S)
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun U₁ => by ring)

/-- A disseminated periodic event bounds the probability of the corresponding event
on the actual stationary Wilson slab. Apply the trace quadratic estimate to
the ground state itself, whose slice Haar norm is one. -/
theorem twoSlice_event_probability_le {L : ℕ} [NeZero L] {β ρ_step : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (hρ : 0 ≤ ρ_step)
    (B : Set (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)))
    (hB : MeasurableSet B)
    (hSwap : ∀ U₀ U₁, (U₁, U₀) ∈ B ↔ (U₀, U₁) ∈ B)
    (hPeriod : ∀ (n : ℕ) [NeZero (2 * n)] [NeZero (2 * (2 * n))],
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
        B.indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ρ_step ^ (2 * n)) :
    (slabPathMeasure E 1).real {U | (U 0, U 1) ∈ B} ≤ Real.sqrt ρ_step :=
  twoSlice_event_probability_le_of_tail E hρ B hB hSwap 0 (fun n _ _ _ => hPeriod n)

end TwoSlicePathToSliceLink

-- ============================================================================
-- Section 3.1: `S³` Polar-Projection Convexity & Deterministic Bare-Defect Containment
-- ============================================================================

section PolarProjConvexityAndBareContainment

/-- Triangle inequality for `√(sqNorm4 ·)` on `Fin 4 → ℝ`. -/
lemma sqrt_sqNorm4_add_le (a b : Fin 4 → ℝ) :
    Real.sqrt (sqNorm4 (fun i => a i + b i)) ≤ Real.sqrt (sqNorm4 a) + Real.sqrt (sqNorm4 b) := by
  have ha_nn : 0 ≤ sqNorm4 a := SU2SlabConfined4DBlocking.sqNorm4_nonneg a
  have hb_nn : 0 ≤ sqNorm4 b := SU2SlabConfined4DBlocking.sqNorm4_nonneg b
  have hsq : sqNorm4 (fun i => a i + b i) ≤ (Real.sqrt (sqNorm4 a) + Real.sqrt (sqNorm4 b)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    have hsplit : sqNorm4 (fun i => a i + b i) =
        sqNorm4 a + 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) + sqNorm4 b := by
      unfold sqNorm4; ring
    have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤ sqNorm4 a * sqNorm4 b := by
      unfold sqNorm4
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
        sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
    have hdot : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
        Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b) := by
      rw [← Real.sqrt_mul ha_nn]
      exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Finite-sum triangle inequality for `√(sqNorm4 ·)` on `Fin 4 → ℝ`. -/
lemma sqrt_sqNorm4_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) :
    Real.sqrt (sqNorm4 (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, Real.sqrt (sqNorm4 (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : sqNorm4 (0 : Fin 4 → ℝ) = 0 := by unfold sqNorm4; simp
      rw [h0, Real.sqrt_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hadd : (f a + ∑ i ∈ t, f i) = fun k => f a k + (∑ i ∈ t, f i) k := rfl
      rw [hadd]
      exact (sqrt_sqNorm4_add_le (f a) (∑ i ∈ t, f i)).trans (add_le_add_right ih _)

/-- **Exact `S³` Ball Convexity of `su2MatPolarProj`:**
    If `s` is nonempty, `c > 0`, and `∀ i ∈ s, c ≤ halfReTr (v⁻¹ * u i)`,
    then `c ≤ halfReTr (v⁻¹ * su2MatPolarProj (∑ i ∈ s, (u i).val))`. -/
theorem su2MatPolarProj_ball_convex {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → SU2Mat) (v : SU2Mat) {c : ℝ} (hc : 0 < c)
    (hball : ∀ i ∈ s, c ≤ halfReTr (v⁻¹ * u i)) :
    c ≤ halfReTr (v⁻¹ * su2MatPolarProj (∑ i ∈ s, (u i).val)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := ∑ i ∈ s, (u i).val
  let A' : Matrix (Fin 2) (Fin 2) ℂ := ∑ i ∈ s, (v⁻¹ * u i).val
  have hA_CK : IsCayleyKlein A := isCayleyKlein_sum s _ fun i _ => isCayleyKlein_su2 (u i)
  have hA'_CK : IsCayleyKlein A' := isCayleyKlein_sum s _ fun i _ => isCayleyKlein_su2 (v⁻¹ * u i)
  have hA'_eq : A' = v⁻¹.val * A * (1 : SU2Mat).val := by
    have h1 : (1 : SU2Mat).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [h1, Matrix.mul_one]
    dsimp only [A, A']
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ => rfl
  let q : Fin 4 → ℝ := matToQuat A'
  have hq_eq : q = ∑ i ∈ s, (su2ToS3 (v⁻¹ * u i)).1 := by
    dsimp only [q, A']
    rw [matToQuat_sum]
    refine Finset.sum_congr rfl fun i _ => matToQuat_su2 (v⁻¹ * u i)
  have hq0_ge : (s.card : ℝ) * c ≤ q 0 := by
    rw [hq_eq, Finset.sum_apply]
    calc (s.card : ℝ) * c = ∑ _i ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, halfReTr (v⁻¹ * u i) := Finset.sum_le_sum hball
      _ = ∑ i ∈ s, (su2ToS3 (v⁻¹ * u i)).1 0 :=
          Finset.sum_congr rfl fun i _ => halfReTr_eq_coord0 (v⁻¹ * u i)
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hq0_pos : 0 < q 0 := lt_of_lt_of_le (mul_pos hcard_pos hc) hq0_ge
  have hnorm_pos : 0 < sqNorm4 q := by
    have h0le : (q 0) ^ 2 ≤ sqNorm4 q := by
      unfold sqNorm4; linarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    exact lt_of_lt_of_le (sq_pos_of_pos hq0_pos) h0le
  have hA_norm_eq : sqNorm4 (matToQuat A) = sqNorm4 q := by
    have hdet : Matrix.det A' = Matrix.det A := by
      rw [hA'_eq, Matrix.det_mul, Matrix.det_mul, (v⁻¹).det_eq_one, (1 : SU2Mat).det_eq_one,
        one_mul, mul_one]
    rw [det_of_isCayleyKlein hA'_CK, det_of_isCayleyKlein hA_CK] at hdet
    exact (Complex.ofReal_injective hdet).symm
  have hA_reg : sqNorm4 (matToQuat A) ≠ 0 := by rw [hA_norm_eq]; exact hnorm_pos.ne'
  have heq_proj : v⁻¹ * su2MatPolarProj A = su2MatPolarProj A' := by
    have h := su2MatPolarProj_equivariant v⁻¹ 1 hA_CK hA_reg
    rw [← hA'_eq, mul_one] at h
    exact h.symm
  rw [heq_proj]
  -- Evaluate `halfReTr (su2MatPolarProj A') = q 0 / √(sqNorm4 q)`
  have htr_proj : halfReTr (su2MatPolarProj A') = q 0 / Real.sqrt (sqNorm4 q) := by
    rw [halfReTr_eq_coord0]
    unfold su2MatPolarProj su2PolarProj
    change (su2ToS3Homeomorph (su2ToS3Homeomorph.symm (normalizeS3 q))).1 0 = _
    rw [su2ToS3Homeomorph.apply_symm_apply]
    unfold normalizeS3
    rw [dif_neg hnorm_pos.ne']
  rw [htr_proj]
  -- Bound `√(sqNorm4 q) ≤ s.card` by triangle inequality
  have hsqrt_le : Real.sqrt (sqNorm4 q) ≤ (s.card : ℝ) := by
    rw [hq_eq]
    calc Real.sqrt (sqNorm4 (∑ i ∈ s, (su2ToS3 (v⁻¹ * u i)).1))
        ≤ ∑ i ∈ s, Real.sqrt (sqNorm4 (su2ToS3 (v⁻¹ * u i)).1) := sqrt_sqNorm4_sum_le s _
      _ = ∑ _i ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
          have h1 : sqNorm4 (su2ToS3 (v⁻¹ * u i)).1 = 1 := (su2ToS3 (v⁻¹ * u i)).2
          rw [h1, Real.sqrt_one]
      _ = (s.card : ℝ) := by simp
  have hsqrt_pos : 0 < Real.sqrt (sqNorm4 q) := Real.sqrt_pos.mpr hnorm_pos
  rw [le_div_iff₀ hsqrt_pos]
  calc c * Real.sqrt (sqNorm4 q) ≤ c * (s.card : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hc.le
    _ = (s.card : ℝ) * c := mul_comm _ _
    _ ≤ q 0 := hq0_ge

/-- Chordal-distance form of `su2MatPolarProj_ball_convex`:
    if `r < √2` and `∀ i ∈ s, √(s3DistSq (u i) v) ≤ r`, then
    `√(s3DistSq (su2MatPolarProj (∑ i ∈ s, (u i).val)) v) ≤ r`. -/
theorem sqrt_s3DistSq_su2MatPolarProj_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → SU2Mat) (v : SU2Mat) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < Real.sqrt 2)
    (hball : ∀ i ∈ s, Real.sqrt (s3DistSq (u i) v) ≤ r) :
    Real.sqrt (s3DistSq (su2MatPolarProj (∑ i ∈ s, (u i).val)) v) ≤ r := by
  have hdist_eq : ∀ g : SU2Mat, s3DistSq g v = 2 * (1 - halfReTr (v⁻¹ * g)) := fun g => by
    rw [← s3DistSq_mul_left v⁻¹ g v, inv_mul_cancel, s3DistSq_one_eq]
  have hc_pos : 0 < 1 - r ^ 2 / 2 := by
    have hsq : r ^ 2 < 2 := by
      have h1 : r ^ 2 < (Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith
  have htr : ∀ i ∈ s, 1 - r ^ 2 / 2 ≤ halfReTr (v⁻¹ * u i) := fun i hi => by
    have h1 := hball i hi
    have hsq : s3DistSq (u i) v ≤ r ^ 2 := (Real.sqrt_le_iff.mp h1).2
    rw [hdist_eq (u i)] at hsq
    linarith
  have hconv := su2MatPolarProj_ball_convex s hs u v hc_pos htr
  refine Real.sqrt_le_iff.mpr ⟨hr0, ?_⟩
  rw [hdist_eq]
  linarith

lemma s3DistSq_self (U : SU2Mat) : s3DistSq U U = 0 := by
  unfold s3DistSq sqNorm4; simp

/-- Chordal distance `√(s3DistSq U V)` is symmetric and preserved by inversion. -/
lemma s3DistSq_symm (U V : SU2Mat) : s3DistSq U V = s3DistSq V U := by
  unfold s3DistSq sqNorm4; ring

lemma s3DistSq_inv (U V : SU2Mat) : s3DistSq U⁻¹ V⁻¹ = s3DistSq U V := by
  rw [← s3DistSq_mul_left U U⁻¹ V⁻¹, mul_inv_cancel, ← s3DistSq_mul_right 1 (U * V⁻¹) V,
    one_mul, mul_assoc, inv_mul_cancel, mul_one, s3DistSq_symm]

/-- Product perturbation bound in chordal distance:
    `√(s3DistSq (a₁ * b₁) (a₂ * b₂)) ≤ √(s3DistSq a₁ a₂) + √(s3DistSq b₁ b₂)`. -/
lemma sqrt_s3DistSq_mul_le (a₁ b₁ a₂ b₂ : SU2Mat) :
    Real.sqrt (s3DistSq (a₁ * b₁) (a₂ * b₂)) ≤
      Real.sqrt (s3DistSq a₁ a₂) + Real.sqrt (s3DistSq b₁ b₂) := by
  calc Real.sqrt (s3DistSq (a₁ * b₁) (a₂ * b₂))
      ≤ Real.sqrt (s3DistSq (a₁ * b₁) (a₁ * b₂)) + Real.sqrt (s3DistSq (a₁ * b₂) (a₂ * b₂)) :=
        sqrt_s3DistSq_triangle _ _ _
    _ = Real.sqrt (s3DistSq b₁ b₂) + Real.sqrt (s3DistSq a₁ a₂) := by
        rw [s3DistSq_mul_left, s3DistSq_mul_right]
    _ = Real.sqrt (s3DistSq a₁ a₂) + Real.sqrt (s3DistSq b₁ b₂) := add_comm _ _

/-- Elementary single-plaquette staple replacement in chordal distance:
    for any site `p` and axis `d : Fin 3`,
    - along `transAxis1 d`: `s3DistSq (U(p, d₁) * U(p+d₁, d) * U(p+d, d₁)⁻¹) (U(p, d)) = 2 * (1 - halfReTr (plaqHolonomy U (p, d)))`,
    - along `transAxis2 d`: `s3DistSq (U(p, d₂) * U(p+d₂, d) * U(p+d, d₂)⁻¹) (U(p, d)) = 2 * (1 - halfReTr (plaqHolonomy U (p, d₂)))`. -/
lemma s3DistSq_staple_trans1 {L : ℕ} [NeZero L]
    (U : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3) :
    s3DistSq (U (p, transAxis1 d) * U (shiftSite p (transAxis1 d) 1, d) *
        (U (shiftSite p d 1, transAxis1 d))⁻¹) (U (p, d)) =
      2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U (p, d))) := by
  let a := U (p, d)
  let b := U (shiftSite p d 1, transAxis1 d)
  let c := U (shiftSite p (transAxis1 d) 1, d)
  let e := U (p, transAxis1 d)
  have hplaq : plaqHolonomy (spatialTorus3D L) U (p, d) = a * b * c⁻¹ * e⁻¹ := by
    fin_cases d <;> rfl
  rw [hplaq, ← s3DistSq_one_eq, ← s3DistSq_mul_right (e * c * b⁻¹) a a⁻¹, mul_inv_cancel]
  have hinv : (e * c * b⁻¹ * a⁻¹)⁻¹ = a * b * c⁻¹ * e⁻¹ := by group
  rw [← s3DistSq_inv, hinv, inv_one]

lemma s3DistSq_staple_trans2 {L : ℕ} [NeZero L]
    (U : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3) :
    s3DistSq (U (p, transAxis2 d) * U (shiftSite p (transAxis2 d) 1, d) *
        (U (shiftSite p d 1, transAxis2 d))⁻¹) (U (p, d)) =
      2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U (p, transAxis2 d))) := by
  let a := U (p, transAxis2 d)
  let b := U (shiftSite p (transAxis2 d) 1, d)
  let c := U (shiftSite p d 1, transAxis2 d)
  let e := U (p, d)
  have hplaq : plaqHolonomy (spatialTorus3D L) U (p, transAxis2 d) = a * b * c⁻¹ * e⁻¹ := by
    fin_cases d <;> rfl
  rw [hplaq, ← s3DistSq_one_eq, ← s3DistSq_mul_right (a * b * c⁻¹) e e⁻¹, mul_inv_cancel]

/-- Base 2-link straight path on slice `U₀` for coarse edge `(P, d)`. -/
def baseStraight2Link (L : ℕ) [NeZero L]
    (U₀ : SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) : SU2Mat :=
  let p₀ := scaleSite 2 L P
  U₀ (p₀, d) * U₀ (shiftSite p₀ d 1, d)

/-- Exact finite set of bare spatial plaquettes on `U₀` supporting the coarse edge `(P, d)`
    (at most 6 plaquettes: 4 in the `(d, d₂)` plane and 2 in the `(d, d₁)` plane). -/
def edgeSupportPlaqs (L : ℕ) [NeZero L]
    (P : Fin L × Fin L × Fin L) (d : Fin 3) : Finset ((spatialTorus3D (2 * L)).Plaq) :=
  let p₀ := scaleSite 2 L P
  let d₁ := transAxis1 d
  let d₂ := transAxis2 d
  ([(p₀, d₂), (shiftSite p₀ d 1, d₂),
    (shiftSite p₀ d₁ 1, d₂), (shiftSite (shiftSite p₀ d₁ 1) d 1, d₂),
    (p₀, d), (shiftSite p₀ d 1, d)] : List ((spatialTorus3D (2 * L)).Plaq)).toFinset

lemma edgeSupportPlaqs_card_le (L : ℕ) [NeZero L]
    (P : Fin L × Fin L × Fin L) (d : Fin 3) :
    (edgeSupportPlaqs L P d).card ≤ 6 :=
  (List.toFinset_card_le _).trans (by norm_num)

/-- Exact finite set of bare edges used by `slabPath L (U₀, U₁) P d δ` (for `δ_t = true`)
    (at most 14 edges per coarse edge). -/
def edgeSupportTempEdges (L : ℕ) [NeZero L]
    (P : Fin L × Fin L × Fin L) (d : Fin 3) : Finset ((spatialTorus3D (2 * L)).Edge) :=
  let p₀ := scaleSite 2 L P
  let p₁ := shiftSite p₀ d 2
  let d₁ := transAxis1 d
  let d₂ := transAxis2 d
  ([(p₀, d₁), (p₀, d₂), (shiftSite p₀ d₁ 1, d₂),
    (p₁, d₁), (p₁, d₂), (shiftSite p₁ d₁ 1, d₂),
    (p₀, d), (shiftSite p₀ d 1, d),
    (shiftSite p₀ d₁ 1, d), (shiftSite (shiftSite p₀ d₁ 1) d 1, d),
    (shiftSite p₀ d₂ 1, d), (shiftSite (shiftSite p₀ d₂ 1) d 1, d),
    (shiftSite (shiftSite p₀ d₁ 1) d₂ 1, d), (shiftSite (shiftSite (shiftSite p₀ d₁ 1) d₂ 1) d 1, d)] :
    List ((spatialTorus3D (2 * L)).Edge)).toFinset

lemma edgeSupportTempEdges_card_le (L : ℕ) [NeZero L]
    (P : Fin L × Fin L × Fin L) (d : Fin 3) :
    (edgeSupportTempEdges L P d).card ≤ 14 :=
  (List.toFinset_card_le _).trans (by norm_num)

/-- The 4 interior `1 × 1` bare spatial plaquettes subdividing the coarse plaquette `q₁ = (P, o)`. -/
def interiorSubdivPlaqs (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) : Finset ((spatialTorus3D (2 * L)).Plaq) :=
  let p₀ := scaleSite 2 L q₁.1
  let d := q₁.2
  let d₁ := transAxis1 d
  ([(p₀, d), (shiftSite p₀ d 1, d),
    (shiftSite p₀ d₁ 1, d), (shiftSite (shiftSite p₀ d₁ 1) d 1, d)] :
    List ((spatialTorus3D (2 * L)).Plaq)).toFinset

lemma interiorSubdivPlaqs_card_le (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) :
    (interiorSubdivPlaqs L q₁).card ≤ 4 :=
  (List.toFinset_card_le _).trans (by norm_num)

/-- Complete bare spatial plaquette support on `U₀` for coarse plaquette `q₁` (at most 28 plaquettes). -/
def coarsePlaqSupportPlaqs (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) : Finset ((spatialTorus3D (2 * L)).Plaq) :=
  let S := spatialTorus3D L
  edgeSupportPlaqs L (S.p0 q₁).1 (S.p0 q₁).2 ∪
  edgeSupportPlaqs L (S.p1 q₁).1 (S.p1 q₁).2 ∪
  edgeSupportPlaqs L (S.p2 q₁).1 (S.p2 q₁).2 ∪
  edgeSupportPlaqs L (S.p3 q₁).1 (S.p3 q₁).2 ∪
  interiorSubdivPlaqs L q₁

lemma coarsePlaqSupportPlaqs_card_le (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) :
    (coarsePlaqSupportPlaqs L q₁).card ≤ 28 := by
  unfold coarsePlaqSupportPlaqs
  dsimp only
  have h1 := edgeSupportPlaqs_card_le L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2
  have h2 := edgeSupportPlaqs_card_le L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2
  have h3 := edgeSupportPlaqs_card_le L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2
  have h4 := edgeSupportPlaqs_card_le L ((spatialTorus3D L).p3 q₁).1 ((spatialTorus3D L).p3 q₁).2
  have h5 := interiorSubdivPlaqs_card_le L q₁
  have hu1 := Finset.card_union_le
    (edgeSupportPlaqs L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p3 q₁).1 ((spatialTorus3D L).p3 q₁).2)
    (interiorSubdivPlaqs L q₁)
  have hu2 := Finset.card_union_le
    (edgeSupportPlaqs L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2)
    (edgeSupportPlaqs L ((spatialTorus3D L).p3 q₁).1 ((spatialTorus3D L).p3 q₁).2)
  have hu3 := Finset.card_union_le
    (edgeSupportPlaqs L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2 ∪
     edgeSupportPlaqs L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2)
    (edgeSupportPlaqs L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2)
  have hu4 := Finset.card_union_le
    (edgeSupportPlaqs L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2)
    (edgeSupportPlaqs L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2)
  omega

/-- Complete bare temporal-bond edge support for coarse plaquette `q₁` (at most 56 edges). -/
def coarsePlaqSupportEdges (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) : Finset ((spatialTorus3D (2 * L)).Edge) :=
  let S := spatialTorus3D L
  edgeSupportTempEdges L (S.p0 q₁).1 (S.p0 q₁).2 ∪
  edgeSupportTempEdges L (S.p1 q₁).1 (S.p1 q₁).2 ∪
  edgeSupportTempEdges L (S.p2 q₁).1 (S.p2 q₁).2 ∪
  edgeSupportTempEdges L (S.p3 q₁).1 (S.p3 q₁).2

lemma coarsePlaqSupportEdges_card_le (L : ℕ) [NeZero L]
    (q₁ : (spatialTorus3D L).Plaq) :
    (coarsePlaqSupportEdges L q₁).card ≤ 56 := by
  unfold coarsePlaqSupportEdges
  dsimp only
  have h1 := edgeSupportTempEdges_card_le L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2
  have h2 := edgeSupportTempEdges_card_le L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2
  have h3 := edgeSupportTempEdges_card_le L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2
  have h4 := edgeSupportTempEdges_card_le L ((spatialTorus3D L).p3 q₁).1 ((spatialTorus3D L).p3 q₁).2
  have hu2 := Finset.card_union_le
    (edgeSupportTempEdges L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2 ∪
     edgeSupportTempEdges L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2 ∪
     edgeSupportTempEdges L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2)
    (edgeSupportTempEdges L ((spatialTorus3D L).p3 q₁).1 ((spatialTorus3D L).p3 q₁).2)
  have hu3 := Finset.card_union_le
    (edgeSupportTempEdges L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2 ∪
     edgeSupportTempEdges L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2)
    (edgeSupportTempEdges L ((spatialTorus3D L).p2 q₁).1 ((spatialTorus3D L).p2 q₁).2)
  have hu4 := Finset.card_union_le
    (edgeSupportTempEdges L ((spatialTorus3D L).p0 q₁).1 ((spatialTorus3D L).p0 q₁).2)
    (edgeSupportTempEdges L ((spatialTorus3D L).p1 q₁).1 ((spatialTorus3D L).p1 q₁).2)
  omega

/-- Single-link `stepOpt` perturbation when replacing `U₁` by `U₀`. -/
lemma sqrt_s3DistSq_stepOpt_le {L : ℕ} [NeZero L]
    (U₀ U₁ : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3) (b : Bool)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hb : b = true → Real.sqrt (s3DistSq (U₁ (p, d)) (U₀ (p, d))) ≤ r₀) :
    Real.sqrt (s3DistSq (stepOpt U₁ p d b) (stepOpt U₀ p d b)) ≤ r₀ := by
  cases b
  · simp [stepOpt, s3DistSq, sqNorm4, hr₀]
  · exact hb rfl

lemma shiftSite_add_one_one {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L) (d : Fin 3) :
    shiftSite (shiftSite p d 1) d 1 = shiftSite p d 2 := by
  have h12 : Fin.ofNat L 1 + Fin.ofNat L 1 = Fin.ofNat L 2 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod, Nat.add_mod_mod]
  fin_cases d <;> simp only [shiftSite, add_assoc, h12]

lemma scaleSite_shiftSite_one {L : ℕ} [NeZero L] (P : Fin L × Fin L × Fin L) (a : Fin 3) :
    scaleSite 2 L (shiftSite P a 1) = shiftSite (scaleSite 2 L P) a 2 := by
  have hmul : ∀ x : Fin L,
      scaleCoord 2 L (x + Fin.ofNat L 1) = scaleCoord 2 L x + Fin.ofNat (2 * L) 2 := by
    intro x
    unfold scaleCoord
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]
    rw [← Nat.mul_mod_mul_left 2 (x.val + 1) L]
    have h2 : 2 * (x.val + 1) = 2 * x.val + 2 := by ring
    rw [h2]
  fin_cases a <;> simp only [scaleSite, shiftSite, hmul]

/-- Collapsing a 2-link staple along `transAxis2 d` on slice `U₀` costs at most `2 * r₀`. -/
lemma sqrt_s3DistSq_collapse_trans2 {L : ℕ} [NeZero L]
    (U₀ : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (h1 : 2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ (p, transAxis2 d))) ≤ r₀ ^ 2)
    (h2 : 2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ (shiftSite p d 1, transAxis2 d))) ≤ r₀ ^ 2) :
    let d₂ := transAxis2 d
    let p_off := shiftSite p d₂ 1
    let p_end := shiftSite p d 2
    Real.sqrt (s3DistSq
      (U₀ (p, d₂) * (U₀ (p_off, d) * U₀ (shiftSite p_off d 1, d)) * (U₀ (p_end, d₂))⁻¹)
      (U₀ (p, d) * U₀ (shiftSite p d 1, d))) ≤ 2 * r₀ := by
  intro d₂ p_off p_end
  let p_mid := shiftSite p d 1
  have hmid_off : shiftSite p_off d 1 = shiftSite p_mid d₂ 1 := shiftSite_comm p d₂ d 1 1
  have hend_eq : p_end = shiftSite p_mid d 1 := (shiftSite_add_one_one p d).symm
  have hfac : U₀ (p, d₂) * (U₀ (p_off, d) * U₀ (shiftSite p_off d 1, d)) * (U₀ (p_end, d₂))⁻¹ =
      (U₀ (p, d₂) * U₀ (p_off, d) * (U₀ (p_mid, d₂))⁻¹) *
      (U₀ (p_mid, d₂) * U₀ (shiftSite p_mid d₂ 1, d) * (U₀ (shiftSite p_mid d 1, d₂))⁻¹) := by
    rw [hmid_off, hend_eq]; group
  rw [hfac]
  calc Real.sqrt (s3DistSq _ _)
      ≤ Real.sqrt (s3DistSq (U₀ (p, d₂) * U₀ (p_off, d) * (U₀ (p_mid, d₂))⁻¹) (U₀ (p, d))) +
        Real.sqrt (s3DistSq (U₀ (p_mid, d₂) * U₀ (shiftSite p_mid d₂ 1, d) * (U₀ (shiftSite p_mid d 1, d₂))⁻¹)
          (U₀ (p_mid, d))) := sqrt_s3DistSq_mul_le _ _ _ _
    _ ≤ r₀ + r₀ := add_le_add
        (Real.sqrt_le_iff.mpr ⟨hr₀, by rw [s3DistSq_staple_trans2 U₀ p d]; exact h1⟩)
        (Real.sqrt_le_iff.mpr ⟨hr₀, by rw [s3DistSq_staple_trans2 U₀ p_mid d]; exact h2⟩)
    _ = 2 * r₀ := by ring

/-- Collapsing a 2-link staple along `transAxis1 d` on slice `U₀` costs at most `2 * r₀`. -/
lemma sqrt_s3DistSq_collapse_trans1 {L : ℕ} [NeZero L]
    (U₀ : SpatialConfig (spatialTorus3D L)) (p : Fin L × Fin L × Fin L) (d : Fin 3)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (h1 : 2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ (p, d))) ≤ r₀ ^ 2)
    (h2 : 2 * (1 - halfReTr (plaqHolonomy (spatialTorus3D L) U₀ (shiftSite p d 1, d))) ≤ r₀ ^ 2) :
    let d₁ := transAxis1 d
    let p_off := shiftSite p d₁ 1
    let p_end := shiftSite p d 2
    Real.sqrt (s3DistSq
      (U₀ (p, d₁) * (U₀ (p_off, d) * U₀ (shiftSite p_off d 1, d)) * (U₀ (p_end, d₁))⁻¹)
      (U₀ (p, d) * U₀ (shiftSite p d 1, d))) ≤ 2 * r₀ := by
  intro d₁ p_off p_end
  let p_mid := shiftSite p d 1
  have hmid_off : shiftSite p_off d 1 = shiftSite p_mid d₁ 1 := shiftSite_comm p d₁ d 1 1
  have hend_eq : p_end = shiftSite p_mid d 1 := (shiftSite_add_one_one p d).symm
  have hfac : U₀ (p, d₁) * (U₀ (p_off, d) * U₀ (shiftSite p_off d 1, d)) * (U₀ (p_end, d₁))⁻¹ =
      (U₀ (p, d₁) * U₀ (p_off, d) * (U₀ (p_mid, d₁))⁻¹) *
      (U₀ (p_mid, d₁) * U₀ (shiftSite p_mid d₁ 1, d) * (U₀ (shiftSite p_mid d 1, d₁))⁻¹) := by
    rw [hmid_off, hend_eq]; group
  rw [hfac]
  calc Real.sqrt (s3DistSq _ _)
      ≤ Real.sqrt (s3DistSq (U₀ (p, d₁) * U₀ (p_off, d) * (U₀ (p_mid, d₁))⁻¹) (U₀ (p, d))) +
        Real.sqrt (s3DistSq (U₀ (p_mid, d₁) * U₀ (shiftSite p_mid d₁ 1, d) * (U₀ (shiftSite p_mid d 1, d₁))⁻¹)
          (U₀ (p_mid, d))) := sqrt_s3DistSq_mul_le _ _ _ _
    _ ≤ r₀ + r₀ := add_le_add
        (Real.sqrt_le_iff.mpr ⟨hr₀, by rw [s3DistSq_staple_trans1 U₀ p d]; exact h1⟩)
        (Real.sqrt_le_iff.mpr ⟨hr₀, by rw [s3DistSq_staple_trans1 U₀ p_mid d]; exact h2⟩)
    _ = 2 * r₀ := by ring

/-- Every `slabPath L (U₀, U₁) P d δ` is within chordal distance `10 * √(2 * δ_b)` of
    `baseStraight2Link L U₀ P d` whenever all bare spatial plaquettes in `edgeSupportPlaqs L P d`
    and all bare temporal bonds in `edgeSupportTempEdges L P d` have defect `≤ δ_b`. -/
lemma sqrt_s3DistSq_slabPath_base_le {L : ℕ} [NeZero L]
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) (δ : Bool × Bool × Bool)
    {δ_b : ℝ} (hδ_b : 0 ≤ δ_b)
    (hsp : ∀ p ∈ edgeSupportPlaqs L P d,
      1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * L)) U₀ p) ≤ δ_b)
    (htb : ∀ e ∈ edgeSupportTempEdges L P d,
      1 - halfReTr ((U₀ e)⁻¹ * U₁ e) ≤ δ_b) :
    Real.sqrt (s3DistSq (slabPath L (U₀, U₁) P d δ) (baseStraight2Link L U₀ P d)) ≤
      10 * Real.sqrt (2 * δ_b) := by
  let r₀ : ℝ := Real.sqrt (2 * δ_b)
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = 2 * δ_b := Real.sq_sqrt (by linarith)
  have htb_d : ∀ e ∈ edgeSupportTempEdges L P d,
      Real.sqrt (s3DistSq (U₁ e) (U₀ e)) ≤ r₀ := fun e he => by
    refine Real.sqrt_le_iff.mpr ⟨hr₀_nn, ?_⟩
    rw [← s3DistSq_mul_left (U₀ e)⁻¹ (U₁ e) (U₀ e), inv_mul_cancel, s3DistSq_one_eq, hr₀_sq]
    linarith [htb e he]
  -- Step 1: swap `U₁ → U₀` (cost ≤ `6 * r₀`)
  have hstep1 : Real.sqrt (s3DistSq (slabPath L (U₀, U₁) P d δ)
      (slabPath L (U₀, U₀) P d (δ.1, δ.2.1, false))) ≤ 6 * r₀ := by
    rcases δ with ⟨b₁, b₂, bt⟩
    cases bt
    · have heq : slabPath L (U₀, U₁) P d (b₁, b₂, false) = slabPath L (U₀, U₀) P d (b₁, b₂, false) := rfl
      rw [heq, s3DistSq_self, Real.sqrt_zero]; linarith
    · unfold slabPath
      dsimp only [ite_true, ite_false]
      have hlegS : Real.sqrt (s3DistSq
          (stepOpt U₁ (scaleSite 2 L P) (transAxis1 d) b₁ *
            stepOpt U₁ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)
          (stepOpt U₀ (scaleSite 2 L P) (transAxis1 d) b₁ *
            stepOpt U₀ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)) ≤
          2 * r₀ := by
        calc _ ≤ Real.sqrt (s3DistSq (stepOpt U₁ (scaleSite 2 L P) (transAxis1 d) b₁)
                    (stepOpt U₀ (scaleSite 2 L P) (transAxis1 d) b₁)) +
                  Real.sqrt (s3DistSq (stepOpt U₁ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)
                    (stepOpt U₀ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)) :=
                sqrt_s3DistSq_mul_le _ _ _ _
          _ ≤ r₀ + r₀ := add_le_add
                (sqrt_s3DistSq_stepOpt_le U₀ U₁ _ _ b₁ hr₀_nn fun _ =>
                  htb_d _ (by dsimp only [edgeSupportTempEdges]; simp))
                (sqrt_s3DistSq_stepOpt_le U₀ U₁ _ _ b₂ hr₀_nn fun _ =>
                  htb_d _ (by cases b₁ <;> dsimp only [edgeSupportTempEdges, boolToNat] <;> simp [shiftSite_zero]))
          _ = 2 * r₀ := by ring
      have hseg2 : Real.sqrt (s3DistSq
          (U₁ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
            U₁ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))
          (U₀ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
            U₀ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))) ≤
          2 * r₀ := by
        calc _ ≤ Real.sqrt (s3DistSq
                    (U₁ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d))
                    (U₀ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d))) +
                  Real.sqrt (s3DistSq
                    (U₁ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))
                    (U₀ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))) :=
                sqrt_s3DistSq_mul_le _ _ _ _
          _ ≤ r₀ + r₀ := add_le_add
                (htb_d _ (by cases b₁ <;> cases b₂ <;> dsimp only [edgeSupportTempEdges, boolToNat] <;> simp [shiftSite_zero]))
                (htb_d _ (by cases b₁ <;> cases b₂ <;> dsimp only [edgeSupportTempEdges, boolToNat] <;> simp [shiftSite_zero]))
          _ = 2 * r₀ := by ring
      have hlegE : Real.sqrt (s3DistSq
          (stepOpt U₁ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁ *
            stepOpt U₁ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)⁻¹
          (stepOpt U₀ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁ *
            stepOpt U₀ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)⁻¹) ≤
          2 * r₀ := by
        rw [s3DistSq_inv]
        calc _ ≤ Real.sqrt (s3DistSq (stepOpt U₁ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁)
                    (stepOpt U₀ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁)) +
                  Real.sqrt (s3DistSq (stepOpt U₁ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)
                    (stepOpt U₀ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)) :=
                sqrt_s3DistSq_mul_le _ _ _ _
          _ ≤ r₀ + r₀ := add_le_add
                (sqrt_s3DistSq_stepOpt_le U₀ U₁ _ _ b₁ hr₀_nn fun _ =>
                  htb_d _ (by dsimp only [edgeSupportTempEdges]; simp))
                (sqrt_s3DistSq_stepOpt_le U₀ U₁ _ _ b₂ hr₀_nn fun _ =>
                  htb_d _ (by cases b₁ <;> dsimp only [edgeSupportTempEdges, boolToNat] <;> simp [shiftSite_zero]))
          _ = 2 * r₀ := by ring
      have h12 := sqrt_s3DistSq_mul_le
        (stepOpt U₁ (scaleSite 2 L P) (transAxis1 d) b₁ *
          stepOpt U₁ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)
        (U₁ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
          U₁ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))
        (stepOpt U₀ (scaleSite 2 L P) (transAxis1 d) b₁ *
          stepOpt U₀ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)
        (U₀ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
          U₀ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d))
      have h123 := sqrt_s3DistSq_mul_le
        ((stepOpt U₁ (scaleSite 2 L P) (transAxis1 d) b₁ *
          stepOpt U₁ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂) *
         (U₁ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
          U₁ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d)))
        (stepOpt U₁ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁ *
          stepOpt U₁ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)⁻¹
        ((stepOpt U₀ (scaleSite 2 L P) (transAxis1 d) b₁ *
          stepOpt U₀ (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂) *
         (U₀ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂), d) *
          U₀ (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) (boolToNat b₂)) d 1, d)))
        (stepOpt U₀ (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) b₁ *
          stepOpt U₀ (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat b₁)) (transAxis2 d) b₂)⁻¹
      exact h123.trans (by linarith)
  -- Step 2: collapse `δ.2.1` along `transAxis2 d` on `U₀` (cost ≤ `2 * r₀`)
  have hstep2 : Real.sqrt (s3DistSq
      (slabPath L (U₀, U₀) P d (δ.1, δ.2.1, false))
      (slabPath L (U₀, U₀) P d (δ.1, false, false))) ≤ 2 * r₀ := by
    rcases δ with ⟨b₁, b₂, bt⟩
    cases b₂
    · rw [s3DistSq_self, Real.sqrt_zero]; linarith
    · unfold slabPath
      dsimp only [ite_false, boolToNat, stepOpt, ite_true, mul_one, shiftSite_zero]
      let p₀ := scaleSite 2 L P
      let p₀_1 := shiftSite p₀ (transAxis1 d) (if b₁ then 1 else 0)
      have hcomm : shiftSite (shiftSite p₀ d 2) (transAxis1 d) (if b₁ then 1 else 0) =
          shiftSite p₀_1 d 2 := (shiftSite_comm p₀ (transAxis1 d) d _ 2).symm
      have hrewL :
          (stepOpt U₀ p₀ (transAxis1 d) b₁ * U₀ (p₀_1, transAxis2 d)) *
            (U₀ (shiftSite p₀_1 (transAxis2 d) 1, d) * U₀ (shiftSite (shiftSite p₀_1 (transAxis2 d) 1) d 1, d)) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁ * U₀ (shiftSite (shiftSite p₀ d 2) (transAxis1 d) (if b₁ then 1 else 0), transAxis2 d))⁻¹ =
          stepOpt U₀ p₀ (transAxis1 d) b₁ *
            (U₀ (p₀_1, transAxis2 d) *
              (U₀ (shiftSite p₀_1 (transAxis2 d) 1, d) * U₀ (shiftSite (shiftSite p₀_1 (transAxis2 d) 1) d 1, d)) *
              (U₀ (shiftSite p₀_1 d 2, transAxis2 d))⁻¹) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁)⁻¹ := by
        rw [hcomm]; group
      have hrewR :
          (stepOpt U₀ p₀ (transAxis1 d) b₁ * 1) *
            (U₀ (shiftSite p₀_1 (transAxis2 d) 0, d) * U₀ (shiftSite (shiftSite p₀_1 (transAxis2 d) 0) d 1, d)) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁ * 1)⁻¹ =
          stepOpt U₀ p₀ (transAxis1 d) b₁ *
            (U₀ (p₀_1, d) * U₀ (shiftSite p₀_1 d 1, d)) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁)⁻¹ := by
        simp only [mul_one, shiftSite_zero]
      change Real.sqrt (s3DistSq
        ((stepOpt U₀ p₀ (transAxis1 d) b₁ * U₀ (p₀_1, transAxis2 d)) *
            (U₀ (shiftSite p₀_1 (transAxis2 d) 1, d) * U₀ (shiftSite (shiftSite p₀_1 (transAxis2 d) 1) d 1, d)) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁ * U₀ (shiftSite (shiftSite p₀ d 2) (transAxis1 d) (if b₁ then 1 else 0), transAxis2 d))⁻¹)
        ((stepOpt U₀ p₀ (transAxis1 d) b₁ * 1) *
            (U₀ (shiftSite p₀_1 (transAxis2 d) 0, d) * U₀ (shiftSite (shiftSite p₀_1 (transAxis2 d) 0) d 1, d)) *
            (stepOpt U₀ (shiftSite p₀ d 2) (transAxis1 d) b₁ * 1)⁻¹)) ≤ 2 * r₀
      rw [hrewL, hrewR, s3DistSq_mul_right, s3DistSq_mul_left]
      refine sqrt_s3DistSq_collapse_trans2 U₀ p₀_1 d hr₀_nn ?_ ?_
      · rw [hr₀_sq]; linarith [hsp (p₀_1, transAxis2 d) (by
          cases b₁ <;> dsimp only [edgeSupportPlaqs, p₀_1, p₀] <;> simp [shiftSite_zero])]
      · rw [hr₀_sq]; linarith [hsp (shiftSite p₀_1 d 1, transAxis2 d) (by
          cases b₁ <;> dsimp only [edgeSupportPlaqs, p₀_1, p₀] <;> simp [shiftSite_zero])]
  -- Step 3: collapse `δ.1` along `transAxis1 d` on `U₀` (cost ≤ `2 * r₀`)
  have hstep3 : Real.sqrt (s3DistSq
      (slabPath L (U₀, U₀) P d (δ.1, false, false))
      (baseStraight2Link L U₀ P d)) ≤ 2 * r₀ := by
    rcases δ with ⟨b₁, b₂, bt⟩
    cases b₁
    · have heq : slabPath L (U₀, U₀) P d (false, false, false) = baseStraight2Link L U₀ P d := by
        unfold slabPath baseStraight2Link
        simp only [Bool.false_eq_true, ↓reduceIte, boolToNat, stepOpt, mul_one, one_mul, inv_one, shiftSite_zero]
      rw [heq, s3DistSq_self, Real.sqrt_zero]; linarith
    · have heq : slabPath L (U₀, U₀) P d (true, false, false) =
          U₀ (scaleSite 2 L P, transAxis1 d) *
            (U₀ (shiftSite (scaleSite 2 L P) (transAxis1 d) 1, d) *
              U₀ (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) 1) d 1, d)) *
            (U₀ (shiftSite (scaleSite 2 L P) d 2, transAxis1 d))⁻¹ := by
        unfold slabPath
        simp only [Bool.false_eq_true, ↓reduceIte, boolToNat, stepOpt, mul_one, shiftSite_zero]
      rw [heq]
      unfold baseStraight2Link
      refine sqrt_s3DistSq_collapse_trans1 U₀ (scaleSite 2 L P) d hr₀_nn ?_ ?_
      · rw [hr₀_sq]; linarith [hsp (scaleSite 2 L P, d) (by dsimp only [edgeSupportPlaqs]; simp)]
      · rw [hr₀_sq]; linarith [hsp (shiftSite (scaleSite 2 L P) d 1, d) (by dsimp only [edgeSupportPlaqs]; simp)]
  calc Real.sqrt (s3DistSq (slabPath L (U₀, U₁) P d δ) (baseStraight2Link L U₀ P d))
      ≤ Real.sqrt (s3DistSq (slabPath L (U₀, U₁) P d δ) (slabPath L (U₀, U₀) P d (δ.1, δ.2.1, false))) +
        Real.sqrt (s3DistSq (slabPath L (U₀, U₀) P d (δ.1, δ.2.1, false)) (baseStraight2Link L U₀ P d)) :=
        sqrt_s3DistSq_triangle _ _ _
    _ ≤ 6 * r₀ + (Real.sqrt (s3DistSq (slabPath L (U₀, U₀) P d (δ.1, δ.2.1, false))
            (slabPath L (U₀, U₀) P d (δ.1, false, false))) +
          Real.sqrt (s3DistSq (slabPath L (U₀, U₀) P d (δ.1, false, false))
            (baseStraight2Link L U₀ P d))) :=
        add_le_add hstep1 (sqrt_s3DistSq_triangle _ _ _)
    _ ≤ 6 * r₀ + (2 * r₀ + 2 * r₀) := add_le_add_right (add_le_add hstep2 hstep3) _
    _ = 10 * r₀ := by ring

/-- `2 × 2` straight-link plaquette holonomy on `U₀` has chordal distance `≤ 4 * r₀` from `1`
    when all 4 interior `1 × 1` plaquettes in `interiorSubdivPlaqs L q₁` have defect `≤ δ_b`. -/
lemma sqrt_s3DistSq_straight2x2Plaq_le {L : ℕ} [NeZero L]
    (U₀ : SpatialConfig (spatialTorus3D (2 * L))) (q₁ : (spatialTorus3D L).Plaq)
    {δ_b : ℝ} (hδ_b : 0 ≤ δ_b)
    (hint : ∀ p ∈ interiorSubdivPlaqs L q₁,
      1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * L)) U₀ p) ≤ δ_b) :
    let S := spatialTorus3D L
    let H₂ := baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2 *
              baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2 *
              (baseStraight2Link L U₀ (S.p2 q₁).1 (S.p2 q₁).2)⁻¹ *
              (baseStraight2Link L U₀ (S.p3 q₁).1 (S.p3 q₁).2)⁻¹
    Real.sqrt (s3DistSq H₂ 1) ≤ 4 * Real.sqrt (2 * δ_b) := by
  intro S H₂
  let r₀ : ℝ := Real.sqrt (2 * δ_b)
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = 2 * δ_b := Real.sq_sqrt (by linarith)
  rcases q₁ with ⟨P, o⟩
  let p₀ := scaleSite 2 L P
  let d₁ := transAxis1 o
  have hp0 : S.p0 (P, o) = (P, o) := by fin_cases o <;> rfl
  have hp1 : S.p1 (P, o) = (shiftSite P o 1, d₁) := by fin_cases o <;> rfl
  have hp2 : S.p2 (P, o) = (shiftSite P d₁ 1, o) := by fin_cases o <;> rfl
  have hp3 : S.p3 (P, o) = (P, d₁) := by fin_cases o <;> rfl
  have h0 : baseStraight2Link L U₀ (S.p0 (P, o)).1 (S.p0 (P, o)).2 =
      U₀ (p₀, o) * U₀ (shiftSite p₀ o 1, o) := by rw [hp0]; rfl
  have h1 : baseStraight2Link L U₀ (S.p1 (P, o)).1 (S.p1 (P, o)).2 =
      U₀ (shiftSite p₀ o 2, d₁) * U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁) := by
    rw [hp1]; unfold baseStraight2Link; rw [scaleSite_shiftSite_one]
  have h2 : baseStraight2Link L U₀ (S.p2 (P, o)).1 (S.p2 (P, o)).2 =
      U₀ (shiftSite p₀ d₁ 2, o) * U₀ (shiftSite (shiftSite p₀ d₁ 2) o 1, o) := by
    rw [hp2]; unfold baseStraight2Link; rw [scaleSite_shiftSite_one]
  have h3 : baseStraight2Link L U₀ (S.p3 (P, o)).1 (S.p3 (P, o)).2 =
      U₀ (p₀, d₁) * U₀ (shiftSite p₀ d₁ 1, d₁) := by rw [hp3]; rfl
  -- Collapse row 2 (`p₀ + d₁ → p₀ + 2 d₁`) then row 1 (`p₀ → p₀ + d₁`) using `sqrt_s3DistSq_collapse_trans1`
  have hrow2 : Real.sqrt (s3DistSq
      (U₀ (shiftSite p₀ d₁ 1, d₁) *
        (U₀ (shiftSite p₀ d₁ 2, o) * U₀ (shiftSite (shiftSite p₀ d₁ 2) o 1, o)) *
        (U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁))⁻¹)
      (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o))) ≤ 2 * r₀ := by
    have hsh2 : shiftSite (shiftSite p₀ d₁ 1) d₁ 1 = shiftSite p₀ d₁ 2 :=
      shiftSite_add_one_one p₀ d₁
    have hcomm : shiftSite (shiftSite p₀ o 2) d₁ 1 = shiftSite (shiftSite p₀ d₁ 1) o 2 :=
      (shiftSite_comm p₀ d₁ o 1 2).symm
    rw [← hsh2, hcomm]
    refine sqrt_s3DistSq_collapse_trans1 U₀ (shiftSite p₀ d₁ 1) o hr₀_nn ?_ ?_
    · rw [hr₀_sq]; linarith [hint (shiftSite p₀ d₁ 1, o) (by dsimp only [interiorSubdivPlaqs, p₀, d₁]; simp)]
    · rw [hr₀_sq]; linarith [hint (shiftSite (shiftSite p₀ d₁ 1) o 1, o) (by dsimp only [interiorSubdivPlaqs, p₀, d₁]; simp)]
  have hrow1 : Real.sqrt (s3DistSq
      (U₀ (p₀, d₁) *
        (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o)) *
        (U₀ (shiftSite p₀ o 2, d₁))⁻¹)
      (U₀ (p₀, o) * U₀ (shiftSite p₀ o 1, o))) ≤ 2 * r₀ := by
    refine sqrt_s3DistSq_collapse_trans1 U₀ p₀ o hr₀_nn ?_ ?_
    · rw [hr₀_sq]; linarith [hint (p₀, o) (by dsimp only [interiorSubdivPlaqs, p₀]; simp)]
    · rw [hr₀_sq]; linarith [hint (shiftSite p₀ o 1, o) (by dsimp only [interiorSubdivPlaqs, p₀]; simp)]
  -- Rewrite `s3DistSq H₂ 1` as `s3DistSq (b₃ * b₂ * b₁⁻¹) b₀`
  let b₀ := U₀ (p₀, o) * U₀ (shiftSite p₀ o 1, o)
  let b₁ := U₀ (shiftSite p₀ o 2, d₁) * U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁)
  let b₂ := U₀ (shiftSite p₀ d₁ 2, o) * U₀ (shiftSite (shiftSite p₀ d₁ 2) o 1, o)
  let b₃ := U₀ (p₀, d₁) * U₀ (shiftSite p₀ d₁ 1, d₁)
  have hH2_eq : s3DistSq H₂ 1 = s3DistSq (b₃ * b₂ * b₁⁻¹) b₀ := by
    have hH2_val : H₂ = b₀ * b₁ * b₂⁻¹ * b₃⁻¹ := by dsimp only [H₂]; rw [h0, h1, h2, h3]
    rw [hH2_val, ← s3DistSq_inv, inv_one]
    have hinv : (b₀ * b₁ * b₂⁻¹ * b₃⁻¹)⁻¹ = b₃ * b₂ * b₁⁻¹ * b₀⁻¹ := by group
    rw [hinv, ← s3DistSq_mul_right (b₃ * b₂ * b₁⁻¹ * b₀⁻¹) 1 b₀, one_mul, mul_assoc, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [hH2_eq]
  have hmid_eq : b₃ * b₂ * b₁⁻¹ =
      U₀ (p₀, d₁) *
        (U₀ (shiftSite p₀ d₁ 1, d₁) * b₂ * (U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁))⁻¹) *
        (U₀ (shiftSite p₀ o 2, d₁))⁻¹ := by
    dsimp only [b₃, b₁]; group
  rw [hmid_eq]
  calc Real.sqrt (s3DistSq _ b₀)
      ≤ Real.sqrt (s3DistSq
          (U₀ (p₀, d₁) *
            (U₀ (shiftSite p₀ d₁ 1, d₁) * b₂ * (U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁))⁻¹) *
            (U₀ (shiftSite p₀ o 2, d₁))⁻¹)
          (U₀ (p₀, d₁) *
            (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o)) *
            (U₀ (shiftSite p₀ o 2, d₁))⁻¹)) +
        Real.sqrt (s3DistSq
          (U₀ (p₀, d₁) *
            (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o)) *
            (U₀ (shiftSite p₀ o 2, d₁))⁻¹)
          b₀) := sqrt_s3DistSq_triangle _ _ _
    _ = Real.sqrt (s3DistSq
          (U₀ (shiftSite p₀ d₁ 1, d₁) * b₂ * (U₀ (shiftSite (shiftSite p₀ o 2) d₁ 1, d₁))⁻¹)
          (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o))) +
        Real.sqrt (s3DistSq
          (U₀ (p₀, d₁) *
            (U₀ (shiftSite p₀ d₁ 1, o) * U₀ (shiftSite (shiftSite p₀ d₁ 1) o 1, o)) *
            (U₀ (shiftSite p₀ o 2, d₁))⁻¹)
          b₀) := by rw [s3DistSq_mul_right, s3DistSq_mul_left]
    _ ≤ 2 * r₀ + 2 * r₀ := add_le_add hrow2 hrow1
    _ = 4 * r₀ := by ring

/-- **Deterministic Bare-Defect Containment (`c_action = 1 / 1936`, zero `arccos`):**
    If `1 - halfReTr (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U₀, U₁)) q₁) > ε₁`
    (with `ε₁ > 0`), then EITHER:
    - some bare spatial plaquette `p ∈ coarsePlaqSupportPlaqs L q₁` on `U₀` has defect `> ε₁ / 1936`, OR
    - some bare temporal bond `e ∈ coarsePlaqSupportEdges L q₁` has defect `> ε₁ / 1936`. -/
theorem coarse_defect_forces_bare_defect {L : ℕ} [NeZero L]
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L)))
    (q₁ : (spatialTorus3D L).Plaq) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hbad : ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U₀, U₁)) q₁)) :
    (∃ p ∈ coarsePlaqSupportPlaqs L q₁,
      ε₁ / 1936 < 1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * L)) U₀ p)) ∨
    (∃ e ∈ coarsePlaqSupportEdges L q₁,
      ε₁ / 1936 < 1 - halfReTr ((U₀ e)⁻¹ * U₁ e)) := by
  -- Note `1 - halfReTr ≤ 2`, so `hbad` automatically implies `ε₁ < 2`!
  have hε₁_lt2 : ε₁ < 2 := by
    have hmem := (halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U₀, U₁)) q₁)).1
    linarith
  by_contra hno
  push Not at hno
  rcases hno with ⟨hsp_all, htb_all⟩
  let δ_b : ℝ := ε₁ / 1936
  have hδ_b_nn : 0 ≤ δ_b := by positivity
  let r₀ : ℝ := Real.sqrt (2 * δ_b)
  have hr₀_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr₀_sq : r₀ ^ 2 = 2 * δ_b := Real.sq_sqrt (by linarith)
  have h10r_lt : 10 * r₀ < Real.sqrt 2 := by
    have hsq : (10 * r₀) ^ 2 < 2 := by
      have h1 : (10 * r₀) ^ 2 = 100 * (2 * δ_b) := by rw [mul_pow, hr₀_sq]; ring
      rw [h1]; dsimp only [δ_b]; linarith
    have h2 : (10 * r₀) ^ 2 < (Real.sqrt 2) ^ 2 := by rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sqrt_nonneg 2]
  -- Each of the 4 coarse edges is within `10 * r₀` of `baseStraight2Link L U₀ e`
  have hedge : ∀ (e : (spatialTorus3D L).Edge),
      edgeSupportPlaqs L e.1 e.2 ⊆ coarsePlaqSupportPlaqs L q₁ →
      edgeSupportTempEdges L e.1 e.2 ⊆ coarsePlaqSupportEdges L q₁ →
      Real.sqrt (s3DistSq (slabBlockStep L (U₀, U₁) e) (baseStraight2Link L U₀ e.1 e.2)) ≤ 10 * r₀ := by
    intro e hsubP hsubE
    unfold slabBlockStep slabRawSum
    refine sqrt_s3DistSq_su2MatPolarProj_le Finset.univ Finset.univ_nonempty
      (fun δ => slabPath L (U₀, U₁) e.1 e.2 δ) (baseStraight2Link L U₀ e.1 e.2)
      (by positivity) h10r_lt fun δ _ =>
      sqrt_s3DistSq_slabPath_base_le U₀ U₁ e.1 e.2 δ hδ_b_nn
        (fun p hp => hsp_all p (hsubP hp)) (fun e' he' => htb_all e' (hsubE he'))
  let S := spatialTorus3D L
  have he0 := hedge (S.p0 q₁) (by intro p hp; simp [coarsePlaqSupportPlaqs, S, hp])
    (by intro e he; simp [coarsePlaqSupportEdges, S, he])
  have he1 := hedge (S.p1 q₁) (by intro p hp; simp [coarsePlaqSupportPlaqs, S, hp])
    (by intro e he; simp [coarsePlaqSupportEdges, S, he])
  have he2 := hedge (S.p2 q₁) (by intro p hp; simp [coarsePlaqSupportPlaqs, S, hp])
    (by intro e he; simp [coarsePlaqSupportEdges, S, he])
  have he3 := hedge (S.p3 q₁) (by intro p hp; simp [coarsePlaqSupportPlaqs, S, hp])
    (by intro e he; simp [coarsePlaqSupportEdges, S, he])
  let H_blk := plaqHolonomy S (slabBlockStep L (U₀, U₁)) q₁
  let H₂ := baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2 *
            baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2 *
            (baseStraight2Link L U₀ (S.p2 q₁).1 (S.p2 q₁).2)⁻¹ *
            (baseStraight2Link L U₀ (S.p3 q₁).1 (S.p3 q₁).2)⁻¹
  have hdiff40 : Real.sqrt (s3DistSq H_blk H₂) ≤ 40 * r₀ := by
    have h01 := sqrt_s3DistSq_mul_le
      (slabBlockStep L (U₀, U₁) (S.p0 q₁)) (slabBlockStep L (U₀, U₁) (S.p1 q₁))
      (baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2) (baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2)
    have h012 := sqrt_s3DistSq_mul_le
      (slabBlockStep L (U₀, U₁) (S.p0 q₁) * slabBlockStep L (U₀, U₁) (S.p1 q₁))
      (slabBlockStep L (U₀, U₁) (S.p2 q₁))⁻¹
      (baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2 * baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2)
      (baseStraight2Link L U₀ (S.p2 q₁).1 (S.p2 q₁).2)⁻¹
    have h0123 := sqrt_s3DistSq_mul_le
      (slabBlockStep L (U₀, U₁) (S.p0 q₁) * slabBlockStep L (U₀, U₁) (S.p1 q₁) *
        (slabBlockStep L (U₀, U₁) (S.p2 q₁))⁻¹)
      (slabBlockStep L (U₀, U₁) (S.p3 q₁))⁻¹
      (baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2 * baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2 *
        (baseStraight2Link L U₀ (S.p2 q₁).1 (S.p2 q₁).2)⁻¹)
      (baseStraight2Link L U₀ (S.p3 q₁).1 (S.p3 q₁).2)⁻¹
    rw [s3DistSq_inv] at h012 h0123
    change Real.sqrt (s3DistSq
      (slabBlockStep L (U₀, U₁) (S.p0 q₁) * slabBlockStep L (U₀, U₁) (S.p1 q₁) *
        (slabBlockStep L (U₀, U₁) (S.p2 q₁))⁻¹ * (slabBlockStep L (U₀, U₁) (S.p3 q₁))⁻¹)
      (baseStraight2Link L U₀ (S.p0 q₁).1 (S.p0 q₁).2 * baseStraight2Link L U₀ (S.p1 q₁).1 (S.p1 q₁).2 *
        (baseStraight2Link L U₀ (S.p2 q₁).1 (S.p2 q₁).2)⁻¹ * (baseStraight2Link L U₀ (S.p3 q₁).1 (S.p3 q₁).2)⁻¹)) ≤ 40 * r₀
    linarith
  have hH2_le4 : Real.sqrt (s3DistSq H₂ 1) ≤ 4 * r₀ :=
    sqrt_s3DistSq_straight2x2Plaq_le U₀ q₁ hδ_b_nn fun p hp =>
      hsp_all p (by simp [coarsePlaqSupportPlaqs, hp])
  have htot : Real.sqrt (s3DistSq H_blk 1) ≤ 44 * r₀ := by
    calc Real.sqrt (s3DistSq H_blk 1)
        ≤ Real.sqrt (s3DistSq H_blk H₂) + Real.sqrt (s3DistSq H₂ 1) := sqrt_s3DistSq_triangle _ _ _
      _ ≤ 40 * r₀ + 4 * r₀ := add_le_add hdiff40 hH2_le4
      _ = 44 * r₀ := by ring
  have hsq : s3DistSq H_blk 1 ≤ (44 * r₀) ^ 2 := (Real.sqrt_le_iff.mp htot).2
  rw [s3DistSq_one_eq, mul_pow, hr₀_sq] at hsq
  have hle : 1 - halfReTr H_blk ≤ ε₁ := by
    dsimp only [δ_b] at hsq; linarith
  exact not_lt_of_ge hle hbad

/-- A literal polar plaquette costs at most a fixed multiple of the sum of the elementary
    Wilson defects in its actual fine support. This bound also holds at the singular polar branch. -/
theorem coarse_defect_le_sum_bare_defects {L : ℕ} [NeZero L]
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L)))
    (q₁ : (spatialTorus3D L).Plaq) :
    1 - halfReTr (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U₀, U₁)) q₁) ≤
      1936 * ((∑ p ∈ coarsePlaqSupportPlaqs L q₁,
        (1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * L)) U₀ p))) +
        ∑ e ∈ coarsePlaqSupportEdges L q₁, (1 - halfReTr ((U₀ e)⁻¹ * U₁ e))) := by
  let spatial p := 1 - halfReTr (plaqHolonomy (spatialTorus3D (2 * L)) U₀ p)
  let temporal e := 1 - halfReTr ((U₀ e)⁻¹ * U₁ e)
  let s := ∑ p ∈ coarsePlaqSupportPlaqs L q₁, spatial p
  let t := ∑ e ∈ coarsePlaqSupportEdges L q₁, temporal e
  let d := 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U₀, U₁)) q₁)
  change d ≤ 1936 * (s + t)
  have hs_nonneg p : 0 ≤ spatial p := sub_nonneg.mpr (halfReTr_mem_Icc _).2
  have ht_nonneg e : 0 ≤ temporal e := sub_nonneg.mpr (halfReTr_mem_Icc _).2
  have hs : 0 ≤ s := Finset.sum_nonneg fun p _ => hs_nonneg p
  have ht : 0 ≤ t := Finset.sum_nonneg fun e _ => ht_nonneg e
  by_contra! h
  let ε := (d + 1936 * (s + t)) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hεd : ε < d := by dsimp only [ε]; linarith
  have hst : s + t < ε / 1936 := by dsimp only [ε]; linarith
  rcases coarse_defect_forces_bare_defect U₀ U₁ q₁ hε hεd with ⟨p, hp, hbad⟩ | ⟨e, he, hbad⟩
  · have hle : spatial p ≤ s := Finset.single_le_sum (fun i _ => hs_nonneg i) hp
    change ε / 1936 < spatial p at hbad
    linarith
  · have hle : temporal e ≤ t := Finset.single_le_sum (fun i _ => ht_nonneg i) he
    change ε / 1936 < temporal e at hbad
    linarith

end PolarProjConvexityAndBareContainment

-- ============================================================================
-- Section 3.2: 12-Class Temporal-Bond 4D Chessboard & 18-Class Even-Slab Union
-- ============================================================================

section TemporalBondChessboardAndUnion

/-- Indicator of a bad bare temporal bond `(t, e)` with defect `1 - halfReTr (U(t, e)⁻¹ * U(t+1, e)) > ε`. -/
def indBadTempBond {L n : ℕ} [NeZero L]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D L).Edge) (ε : ℝ) (U : TempCfg L n) : ℝ :=
  if ε < 1 - halfReTr ((U (t, e))⁻¹ * U (t + 1, e)) then 1 else 0

lemma indBadTempBond_nonneg {L n : ℕ} [NeZero L]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D L).Edge) (ε : ℝ) (U : TempCfg L n) :
    0 ≤ indBadTempBond t e ε U := by
  unfold indBadTempBond; split_ifs <;> norm_num

lemma indBadTempBond_le_one {L n : ℕ} [NeZero L]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D L).Edge) (ε : ℝ) (U : TempCfg L n) :
    indBadTempBond t e ε U ≤ 1 := by
  unfold indBadTempBond; split_ifs <;> norm_num

lemma measurable_indBadTempBond {L n : ℕ} [NeZero L]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D L).Edge) (ε : ℝ) :
    Measurable (indBadTempBond (L := L) (n := n) t e ε) := by
  have hm1 : Measurable (fun U : TempCfg L n => (U (t, e))⁻¹) :=
    continuous_inv.measurable.comp (measurable_pi_apply (t, e))
  have hm2 : Measurable (fun U : TempCfg L n => U (t + 1, e)) :=
    measurable_pi_apply (t + 1, e)
  have hm : Measurable (fun U : TempCfg L n =>
      1 - halfReTr ((U (t, e))⁻¹ * U (t + 1, e))) :=
    measurable_const.sub (measurable_halfReTr.comp (hm1.mul hm2))
  have hS : MeasurableSet {U : TempCfg L n | ε < 1 - halfReTr ((U (t, e))⁻¹ * U (t + 1, e))} :=
    measurableSet_lt measurable_const hm
  exact Measurable.ite hS measurable_const measurable_const

/-- The 12 temporal-bond chessboard classes `(d : Fin 3, p₁ : Fin 2, p₂ : Fin 2)` on
    `L = 2 * (2 * m)`, `T = 2 * (2 * n)`.
    Coordinates: `idx.1 : ZMod (2 * (2 * m))` along `d`,
    `parityEmbed m p₁ idx.2.1` along `transAxis1 d`,
    `parityEmbed m p₂ idx.2.2.1` along `transAxis2 d`,
    `idx.2.2.2 : ZMod (2 * (2 * n))` along time. -/
def classTempBond (m n : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) (idx : Idx4 (2 * m) m m (2 * n)) :
    ZMod (2 * (2 * n)) × (spatialTorus3D (2 * (2 * m))).Edge :=
  let a0 : ZMod (2 * (2 * m)) := idx.1
  let a1 : ZMod (2 * (2 * m)) := parityEmbed m p₁ idx.2.1
  let a2 : ZMod (2 * (2 * m)) := parityEmbed m p₂ idx.2.2.1
  let t : ZMod (2 * (2 * n)) := idx.2.2.2
  let site : (spatialTorus3D (2 * (2 * m))).Site :=
    match d with
    | ⟨0, _⟩ => (zmodToFin a0, zmodToFin a1, zmodToFin a2)
    | ⟨1, _⟩ => (zmodToFin a2, zmodToFin a0, zmodToFin a1)
    | ⟨2, _⟩ => (zmodToFin a1, zmodToFin a2, zmodToFin a0)
  (t, (site, d))

lemma classTempBond_injective (m n : ℕ)
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) :
    Function.Injective (classTempBond m n d p₁ p₂) := by
  rintro ⟨a0, a1, a2, t⟩ ⟨b0, b1, b2, s⟩ h
  have h1 : t = s := congrArg Prod.fst h
  have hsite : (classTempBond m n d p₁ p₂ (a0, a1, a2, t)).2.1 =
      (classTempBond m n d p₁ p₂ (b0, b1, b2, s)).2.1 := congrArg (fun x => x.2.1) h
  have hz : ∀ x y : ZMod (2 * (2 * m)), zmodToFin x = zmodToFin y → x = y := fun x y hxy => by
    have := congrArg finToZMod hxy; rwa [finToZMod_zmodToFin, finToZMod_zmodToFin] at this
  fin_cases d
  · simp only [classTempBond, Prod.mk.injEq] at hsite
    have ha0 := hz _ _ hsite.1
    have ha1 := parityEmbed_injective m p₁ (hz _ _ hsite.2.1)
    have ha2 := parityEmbed_injective m p₂ (hz _ _ hsite.2.2)
    subst ha0; subst ha1; subst ha2; subst h1; rfl
  · simp only [classTempBond, Prod.mk.injEq] at hsite
    have ha2 := parityEmbed_injective m p₂ (hz _ _ hsite.1)
    have ha0 := hz _ _ hsite.2.1
    have ha1 := parityEmbed_injective m p₁ (hz _ _ hsite.2.2)
    subst ha0; subst ha1; subst ha2; subst h1; rfl
  · simp only [classTempBond, Prod.mk.injEq] at hsite
    have ha1 := parityEmbed_injective m p₁ (hz _ _ hsite.1)
    have ha2 := parityEmbed_injective m p₂ (hz _ _ hsite.2.1)
    have ha0 := hz _ _ hsite.2.2
    subst ha0; subst ha1; subst ha2; subst h1; rfl

private theorem classBadTempBond_sum_action_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) (ε : ℝ) (U : TempCfg (2 * (2 * m)) n)
    (hall : ∀ idx : Idx4 (2 * m) m m (2 * n),
      ε < 1 - halfReTr ((U ((classTempBond m n d p₁ p₂ idx).1, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
        U ((classTempBond m n d p₁ p₂ idx).1 + 1, (classTempBond m n d p₁ p₂ idx).2))) :
    let L := 2 * (2 * m)
    let N : ℕ := L ^ 3 * (4 * n)
    let V : ℕ := L ^ 3 * n
    (∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
      (∑ t : ZMod (2 * (2 * n)),
        interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))) ≤
      6 * (N : ℝ) - ε * (V : ℝ) := by
  intro L N V
  let S : Finset (ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge) :=
    Finset.univ.image (classTempBond m n d p₁ p₂)
  have hS_card : S.card = V := by
    rw [Finset.card_image_of_injective _ (classTempBond_injective m n d p₁ p₂), Finset.card_univ]
    simp only [Fintype.card_prod, ZMod.card]
    dsimp only [V, L]; ring
  have hsp_ub : ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) ≤
      3 * (N : ℝ) := by
    unfold spatialWilsonAction
    calc ∑ t : ZMod (2 * (2 * n)), ∑ p : (spatialTorus3D L).Plaq,
          halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)
        ≤ ∑ _t : ZMod (2 * (2 * n)), ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (halfReTr_mem_Icc _).2
      _ = (Fintype.card (ZMod (2 * (2 * n))) : ℝ) * (Fintype.card (spatialTorus3D L).Plaq : ℝ) := by
          simp [Finset.sum_const]
      _ = 3 * (N : ℝ) := by
          rw [ZMod.card, spatialTorus3D_plaq_card]; dsimp only [N]; push_cast; ring
  have hkin_ub : ∑ t : ZMod (2 * (2 * n)),
      interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) ≤
      3 * (N : ℝ) - ε * (V : ℝ) := by
    unfold interSliceKinetic
    rw [← Fintype.sum_prod_type']
    have htr_eq : ∀ te : ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge,
        halfReTr (tempSlice U te.1 te.2 * (tempSlice U (te.1 + 1) te.2)⁻¹) =
        halfReTr ((U (te.1, te.2))⁻¹ * U (te.1 + 1, te.2)) := fun te => by
      change halfReTr (U (te.1, te.2) * (U (te.1 + 1, te.2))⁻¹) = _
      rw [SU2UnitaryTraceChessboardEscape.halfReTr_mul_comm, ← SU2UnitaryTraceChessboardEscape.halfReTr_inv]
      have hinv : ((U (te.1 + 1, te.2))⁻¹ * U (te.1, te.2))⁻¹ =
          (U (te.1, te.2))⁻¹ * U (te.1 + 1, te.2) := by group
      rw [hinv]
    simp_rw [htr_eq]
    have hpart := Finset.sum_add_sum_compl S
      (fun te : ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge =>
        halfReTr ((U (te.1, te.2))⁻¹ * U (te.1 + 1, te.2)))
    have h1 : ∑ te ∈ S, halfReTr ((U (te.1, te.2))⁻¹ * U (te.1 + 1, te.2)) ≤
        (V : ℝ) * (1 - ε) := by
      calc _ ≤ ∑ _te ∈ S, (1 - ε) := Finset.sum_le_sum fun te hte => by
            rcases Finset.mem_image.mp hte with ⟨idx, _, rfl⟩
            linarith [hall idx]
        _ = (V : ℝ) * (1 - ε) := by rw [Finset.sum_const, nsmul_eq_mul, hS_card]
    have h2 : ∑ te ∈ Sᶜ, halfReTr ((U (te.1, te.2))⁻¹ * U (te.1 + 1, te.2)) ≤
        ((Sᶜ).card : ℝ) := by
      calc _ ≤ ∑ _te ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun _ _ => (halfReTr_mem_Icc _).2
        _ = ((Sᶜ).card : ℝ) := by simp
    have hcard_tot : (S.card : ℝ) + ((Sᶜ).card : ℝ) = 3 * (N : ℝ) := by
      have hc : S.card + (Sᶜ).card = Fintype.card (ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge) :=
        Finset.card_add_card_compl S
      have hf : Fintype.card (ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge) = 3 * N := by
        rw [Fintype.card_prod, ZMod.card, spatialTorus3D_edge_card]; dsimp only [N]; ring
      have hc' : ((S.card + (Sᶜ).card : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := by rw [hc, hf]
      push_cast at hc'; exact hc'
    rw [hS_card] at hcard_tot
    linarith
  linarith only [hsp_ub, hkin_ub]

/-- **Disseminated Temporal-Bond Class Bound:**
    For `β ≥ 1 / 30` and `ε > 0`, if ALL `L³ * n` temporal bonds in class `(d, p₁, p₂)`
    are bad (`defect > ε`), the temporal-gauge expectation is bounded by
    `(C_chess ^ 12 * β ^ 18 * exp(-β * ε)) ^ ((2 * (2 * m)) ^ 3 * n)`. -/
theorem tempGaugeExpect_disseminated_tempBond_class_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) {β ε : ℝ} (hβ : 1 / 30 ≤ β) (_hε : 0 < ε) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) ≤
      (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) ^ ((2 * (2 * m)) ^ 3 * n) := by
  let L := 2 * (2 * m)
  let N := L ^ 3 * (4 * n)
  let V := L ^ 3 * n
  have hβpos : 0 < β := by linarith
  have hN_eq : N = 4 * V := by dsimp only [N, V]; ring
  let δ := 1 / Real.sqrt (30 * β)
  have h30β : 1 ≤ 30 * β := by linarith
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (30 * β) := Real.sqrt_le_sqrt h30β
  have h30δ2 : 30 * β * δ ^ 2 = 1 := by
    dsimp only [δ]; rw [one_div, inv_pow, Real.sq_sqrt (by linarith)]; field_simp [hβpos.ne']
  have hnum_pt : ∀ U : TempCfg L n,
      (∏ idx : Idx4 (2 * m) m m (2 * n),
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) *
      tempGaugeWeight L β n U ≤
        Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) := by
    intro U
    by_cases hall : ∀ idx : Idx4 (2 * m) m m (2 * n),
        ε < 1 - halfReTr ((U ((classTempBond m n d p₁ p₂ idx).1, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
          U ((classTempBond m n d p₁ p₂ idx).1 + 1, (classTempBond m n d p₁ p₂ idx).2))
    · have hprod1 : (∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) = 1 :=
        Finset.prod_eq_one fun idx _ => by unfold indBadTempBond; exact if_pos (hall idx)
      rw [hprod1, one_mul, tempGaugeWeight_eq_exp_sum]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβpos.le)
      exact classBadTempBond_sum_action_le d p₁ p₂ ε U hall
    · push Not at hall
      rcases hall with ⟨idx0, hidx0⟩
      have hprod0 : (∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx0) (by unfold indBadTempBond; exact if_neg (not_lt.mpr hidx0))
      rw [hprod0, zero_mul]
      exact (Real.exp_pos _).le
  have hnum_int : ∫ U : TempCfg L n,
      (∏ idx : Idx4 (2 * m) m m (2 * n),
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) *
      tempGaugeWeight L β n U ∂(tempHaar L n) ≤
      Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) := by
    have hmeas : Measurable (fun U : TempCfg L n =>
        (∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) *
        tempGaugeWeight L β n U) :=
      (Finset.measurable_prod _ fun (idx : Idx4 (2 * m) m m (2 * n)) _ =>
        measurable_indBadTempBond _ _ _).mul (measurable_tempGaugeWeight β)
    have hint : Integrable (fun U : TempCfg L n =>
        (∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) *
        tempGaugeWeight L β n U) (tempHaar L n) :=
      Integrable.of_bound hmeas.aestronglyMeasurable
        (Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ)))) (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Finset.prod_nonneg fun _ _ => indBadTempBond_nonneg _ _ _ _) (tempGaugeWeight_pos β U).le)]
          exact hnum_pt U)
    calc _ ≤ ∫ _U : TempCfg L n, Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) ∂(tempHaar L n) :=
          integral_mono hint (integrable_const _) hnum_pt
      _ = Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) := by
          rw [integral_const, probReal_univ, one_smul]
  have hden_ge := tempGaugeZ_ge_ball (L := L) (n := n) hβpos.le hδ0 hδ1
  have hden_pos : 0 < ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N := by positivity
  unfold tempGaugeExpect
  have hdiv : (∫ U : TempCfg L n,
          (∏ idx : Idx4 (2 * m) m m (2 * n),
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) *
          tempGaugeWeight L β n U ∂(tempHaar L n)) / tempGaugeZ L β n ≤
      Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) /
        ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N := by
    calc _ ≤ Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) / tempGaugeZ L β n :=
          div_le_div_of_nonneg_right hnum_int (tempGaugeZ_pos β).le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
  refine hdiv.trans_eq ?_
  have hnum_pow : Real.exp (β * (6 * (N : ℝ) - ε * (V : ℝ))) =
      (Real.exp (24 * β - β * ε)) ^ V := by
    rw [← Real.exp_nat_mul, hN_eq]; push_cast; congr 1; ring
  have hden_pow : ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N =
      (((δ ^ 3 / 16) ^ 3 * Real.exp (6 * β - 1)) ^ 4) ^ V := by
    have h6 : β * (6 - 30 * δ ^ 2) = 6 * β - 1 := by linear_combination -h30δ2
    rw [hN_eq, pow_mul, h6]
  rw [hnum_pow, hden_pow, ← div_pow]
  congr 1
  have hδ_pow : δ ^ (3 * (3 * 4)) = (30 * β) ^ (-(18 : ℝ)) := by
    dsimp only [δ]
    rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 30 * β), ← Real.rpow_neg (by positivity)]
    congr 1; norm_num
  have hC12 : C_chess ^ 12 = (16 : ℝ) ^ 12 * Real.exp 4 * (30 : ℝ) ^ (18 : ℝ) := by
    unfold C_chess
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((30 : ℝ) ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 30)]
    norm_num
  rw [hC12, mul_pow, ← pow_mul, div_pow, ← pow_mul, ← Real.exp_nat_mul, hδ_pow]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 30) hβpos.le]
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 30), Real.rpow_neg hβpos.le]
  have h30_ne : (30 : ℝ) ^ (18 : ℝ) ≠ 0 := by positivity
  have hβ_ne : β ^ (18 : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp ((4 : ℕ) * (6 * β - 1)) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_iff (mul_ne_zero (div_ne_zero (mul_ne_zero (inv_ne_zero h30_ne) (inv_ne_zero hβ_ne)) (by norm_num)) hexp_ne)]
  have hexp_mul : Real.exp (-β * ε) * Real.exp 4 * Real.exp ((4 : ℕ) * (6 * β - 1)) =
      Real.exp (24 * β - β * ε) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have h30_cancel : (30 : ℝ) ^ (18 : ℝ) * ((30 : ℝ) ^ (18 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ h30_ne
  have hβ_cancel : β ^ (18 : ℝ) * (β ^ (18 : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hβ_ne
  calc Real.exp (24 * β - β * ε)
      = Real.exp (-β * ε) * Real.exp 4 * Real.exp ((4 : ℕ) * (6 * β - 1)) := hexp_mul.symm
    _ = ((16 : ℝ) ^ 12 * Real.exp 4 * (30 : ℝ) ^ (18 : ℝ) * β ^ (18 : ℝ) * Real.exp (-β * ε)) *
          (((30 : ℝ) ^ (18 : ℝ))⁻¹ * (β ^ (18 : ℝ))⁻¹ / (16 : ℝ) ^ (3 * 4) * Real.exp ((4 : ℕ) * (6 * β - 1))) := by
        have h16_12 : (16 : ℝ) ^ (3 * 4) = (16 : ℝ) ^ 12 := by norm_num
        rw [h16_12]
        have h16_ne : (16 : ℝ) ^ 12 ≠ 0 := by norm_num
        field_simp [h30_ne, hβ_ne, h16_ne]

/-- Temporal-bond reflection positivity with the disseminated estimate left explicit. -/
theorem tempGaugeExpect_tempBond_class_subset_le_disseminated_rpow {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) (β ε : ℝ)
    (Ω : Finset (Idx4 (2 * m) m m (2 * n))) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) ≤
      (tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx : Idx4 (2 * m) m m (2 * n),
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U)) ^
        ((Ω.card : ℝ) / (((2 * (2 * m)) ^ 3 * n : ℕ) : ℝ)) := by
  let L := 2 * (2 * m)
  let E : (Idx4 (2 * m) m m (2 * n) → Bool) → ℝ := fun mask =>
    tempGaugeExpect L β n fun U =>
      ∏ idx : Idx4 (2 * m) m m (2 * n),
        if mask idx then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1
  have hE_nn : ∀ mask, 0 ≤ E mask := fun mask => by
    unfold E tempGaugeExpect
    refine div_nonneg (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun idx _ => ?_)
      (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le
    split_ifs
    · exact indBadTempBond_nonneg _ _ _ _
    · norm_num
  have hE_false : E (fun _ => false) ≤ 1 := by
    unfold E tempGaugeExpect
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    exact (div_self (tempGaugeZ_pos (L := L) (n := n) β).ne').le
  -- Helper: spatial reflection CS for temporal bonds along axis `μ`
  have hCS_spatial : ∀ (μ : Fin 3) (k : ZMod L)
      (P_pos : Idx4 (2 * m) m m (2 * n) → Prop) [DecidablePred P_pos]
      (rIdx : Idx4 (2 * m) m m (2 * n) → Idx4 (2 * m) m m (2 * n))
      (hside : ∀ idx, P_pos idx →
        spatialEdgeSide (2 * m) μ k (classTempBond m n d p₁ p₂ idx).2 ≠ 2)
      (hrefl : ∀ idx,
        spatialEdgeReflFun (2 * m) μ k (classTempBond m n d p₁ p₂ idx).2 =
          (classTempBond m n d p₁ p₂ (rIdx idx)).2 ∧
        (classTempBond m n d p₁ p₂ idx).1 = (classTempBond m n d p₁ p₂ (rIdx idx)).1)
      (hinv : Function.Involutive rIdx)
      (hswap : ∀ idx, P_pos (rIdx idx) ↔ ¬ P_pos idx)
      (mask : Idx4 (2 * m) m m (2 * n) → Bool),
      E mask ^ 2 ≤
        E (fun idx => if P_pos idx then mask idx else mask (rIdx idx)) *
        E (fun idx => if P_pos idx then mask (rIdx idx) else mask idx) := by
    intro μ k P_pos _ rIdx hside hrefl hinv hswap mask
    let F : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask idx then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1
    let G : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask (rIdx idx) then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1
    have hF_meas : Measurable F := Finset.measurable_prod _ fun idx _ => by
      by_cases hm : mask idx = true
      · simp only [hm]; exact measurable_indBadTempBond _ _ _
      · simp only [hm]; exact measurable_const
    have hG_meas : Measurable G := Finset.measurable_prod _ fun idx _ => by
      by_cases hm : mask (rIdx idx) = true
      · simp only [hm]; exact measurable_indBadTempBond _ _ _
      · simp only [hm]; exact measurable_const
    have hF_bd : ∃ M0, ∀ U, |F U| ≤ M0 := ⟨1, fun U => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun idx _ => by
        split_ifs
        · exact indBadTempBond_nonneg _ _ _ _
        · norm_num)]
      exact Finset.prod_le_one (fun idx _ => by split_ifs; exact indBadTempBond_nonneg _ _ _ _; norm_num)
        (fun idx _ => by split_ifs; exact indBadTempBond_le_one _ _ _ _; exact le_rfl)⟩
    have hG_bd : ∃ M0, ∀ U, |G U| ≤ M0 := ⟨1, fun U => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun idx _ => by
        split_ifs
        · exact indBadTempBond_nonneg _ _ _ _
        · norm_num)]
      exact Finset.prod_le_one (fun idx _ => by split_ifs; exact indBadTempBond_nonneg _ _ _ _; norm_num)
        (fun idx _ => by split_ifs; exact indBadTempBond_le_one _ _ _ _; exact le_rfl)⟩
    have hloc_ind : ∀ idx, P_pos idx → ∀ U V : TempCfg L n,
        (∀ t e, spatialEdgeSide (2 * m) μ k e ≠ 2 → U (t, e) = V (t, e)) →
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U =
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε V := by
      intro idx hP U V hUV
      unfold indBadTempBond
      rw [hUV _ _ (hside idx hP), hUV _ _ (hside idx hP)]
    have hF_loc : ∀ U V, (∀ t e, spatialEdgeSide (2 * m) μ k e ≠ 2 → U (t, e) = V (t, e)) → F U = F V := by
      intro U V hUV
      refine Finset.prod_congr rfl fun idx hidx => ?_
      split_ifs
      · exact hloc_ind idx (Finset.mem_filter.mp hidx).2 U V hUV
      · rfl
    have hG_loc : ∀ U V, (∀ t e, spatialEdgeSide (2 * m) μ k e ≠ 2 → U (t, e) = V (t, e)) → G U = G V := by
      intro U V hUV
      refine Finset.prod_congr rfl fun idx hidx => ?_
      split_ifs
      · exact hloc_ind idx (Finset.mem_filter.mp hidx).2 U V hUV
      · rfl
    have hcs := tempGaugeExpect_spatial_rp_cs (M := 2 * m) (n := n) β μ k F G
      hF_meas hG_meas hF_bd hG_bd hF_loc hG_loc
    dsimp only at hcs
    let reflS : TempCfg L n → TempCfg L n := fun U te =>
      if te.2.2 = μ then (U (te.1, spatialEdgeReflFun (2 * m) μ k te.2))⁻¹
      else U (te.1, spatialEdgeReflFun (2 * m) μ k te.2)
    have hind_refl : ∀ idx (U : TempCfg L n),
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflS U) =
        indBadTempBond (classTempBond m n d p₁ p₂ (rIdx idx)).1 (classTempBond m n d p₁ p₂ (rIdx idx)).2 ε U := by
      intro idx U
      unfold indBadTempBond
      rcases hrefl idx with ⟨he_r, ht_r⟩
      have htr : halfReTr ((reflS U ((classTempBond m n d p₁ p₂ idx).1, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
            reflS U ((classTempBond m n d p₁ p₂ idx).1 + 1, (classTempBond m n d p₁ p₂ idx).2)) =
          halfReTr ((U ((classTempBond m n d p₁ p₂ (rIdx idx)).1, (classTempBond m n d p₁ p₂ (rIdx idx)).2))⁻¹ *
            U ((classTempBond m n d p₁ p₂ (rIdx idx)).1 + 1, (classTempBond m n d p₁ p₂ (rIdx idx)).2)) := by
        dsimp only [reflS]
        by_cases hμ : (classTempBond m n d p₁ p₂ idx).2.2 = μ
        · simp only [hμ, ↓reduceIte, inv_inv, he_r, ht_r]
          rw [SU2UnitaryTraceChessboardEscape.halfReTr_mul_comm, ← SU2UnitaryTraceChessboardEscape.halfReTr_inv]
          have hinv2 : ((U ((classTempBond m n d p₁ p₂ (rIdx idx)).1 + 1, (classTempBond m n d p₁ p₂ (rIdx idx)).2))⁻¹ *
              U ((classTempBond m n d p₁ p₂ (rIdx idx)).1, (classTempBond m n d p₁ p₂ (rIdx idx)).2))⁻¹ =
            (U ((classTempBond m n d p₁ p₂ (rIdx idx)).1, (classTempBond m n d p₁ p₂ (rIdx idx)).2))⁻¹ *
              U ((classTempBond m n d p₁ p₂ (rIdx idx)).1 + 1, (classTempBond m n d p₁ p₂ (rIdx idx)).2) := by group
          rw [hinv2]
        · simp only [hμ, ↓reduceIte, he_r, ht_r]
      rw [htr]
    have hsplit_prod : ∀ (m1 m2 : Idx4 (2 * m) m m (2 * n) → Bool) (U : TempCfg L n),
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m1 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1) *
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m2 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflS U) else 1) =
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
          else 1 := by
      intro m1 m2 U
      have h2 : (∏ idx ∈ Finset.univ.filter P_pos,
            if m2 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflS U) else 1) =
          ∏ idx ∈ Finset.univ.filter (fun x => ¬ P_pos x),
            if m2 (rIdx idx) then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
        refine Finset.prod_nbij rIdx ?_ ?_ ?_ ?_
        · intro idx hidx
          rw [Finset.mem_filter] at hidx ⊢
          exact ⟨Finset.mem_univ _, fun hP => ((hswap idx).mp hP) hidx.2⟩
        · intro a _ b _ hab; exact hinv.injective hab
        · intro idx hidx
          rw [Finset.mem_coe, Finset.mem_filter] at hidx
          exact ⟨rIdx idx, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hswap idx).mpr hidx.2⟩), hinv idx⟩
        · intro idx _
          rw [hinv idx, hind_refl idx U]
      rw [h2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ P_pos
        (f := fun idx => if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1)]
      congr 1
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
    have hFG : (fun U => F U * G (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if mask idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; rw [hsplit_prod mask (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by simp [hinv idx]
    have hFF : (fun U => F U * F (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then mask idx else mask (rIdx idx)) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; exact hsplit_prod mask mask U
    have hGG : (fun U => G U * G (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then mask (rIdx idx) else mask idx) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; rw [hsplit_prod (fun idx => mask (rIdx idx)) (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by simp [hinv idx]
    change tempGaugeExpect L β n (fun U => F U * G (reflS U)) ^ 2 ≤
      tempGaugeExpect L β n (fun U => F U * F (reflS U)) *
      tempGaugeExpect L β n (fun U => G U * G (reflS U)) at hcs
    rw [hFG, hFF, hGG] at hcs
    exact hcs
  -- Verify the 4 axis CS hypotheses for `torus_chessboard_aniso4d_indicator_rpow`
  have hCS0 : ∀ k mask, E mask ^ 2 ≤ E (reflLeft0 k mask) * E (reflRight0 k mask) := fun k mask => by
    have h := hCS_spatial d k (fun idx => idx.1 ∈ halfPos (2 * m) k)
      (fun idx => (torusReflect (2 * m) k idx.1, idx.2.1, idx.2.2.1, idx.2.2.2))
      (fun idx hpos => by
        have hsc : siteCoord d (classTempBond m n d p₁ p₂ idx).2.1 = idx.1 := by
          fin_cases d <;> simp [classTempBond, siteCoord, finToZMod_zmodToFin]
        have hd : (classTempBond m n d p₁ p₂ idx).2.2 = d := rfl
        unfold spatialEdgeSide; rw [if_pos hd, hsc]; unfold cellSide; rw [if_pos hpos]; decide)
      (fun idx => by
        constructor
        · unfold spatialEdgeReflFun
          have hd : (classTempBond m n d p₁ p₂ idx).2.2 = d := rfl
          rw [if_pos hd]
          fin_cases d <;> simp [classTempBond, siteCoord, updateSiteCoord, finToZMod_zmodToFin]
        · rfl)
      (fun ⟨a0, a1, a2, t⟩ => Prod.ext (torusReflect_involutive (2 * m) k a0) rfl)
      (fun idx => by
        change torusReflect (2 * m) k idx.1 ∈ halfPos (2 * m) k ↔ idx.1 ∉ halfPos (2 * m) k
        rw [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      mask
    rw [mul_comm] at h
    convert h using 2
    · congr 1; funext ⟨a0, a1, a2, t⟩
      by_cases hm : a0 ∈ halfPos (2 * m) k <;> simp [reflLeft0, reflectLeft, mem_halfNeg_iff_not_mem_halfPos, hm]
    · congr 1
  have hCS1 : ∀ k mask, E mask ^ 2 ≤ E (reflLeft1 k mask) * E (reflRight1 k mask) := fun k mask => by
    have hne : d ≠ transAxis1 d := by fin_cases d <;> decide
    have h := hCS_spatial (transAxis1 d) (parityKSite m p₁ k) (fun idx => idx.2.1 ∈ halfPos m k)
      (fun idx => (idx.1, torusReflect m k idx.2.1, idx.2.2.1, idx.2.2.2))
      (fun idx hpos => by
        have hsc : siteCoord (transAxis1 d) (classTempBond m n d p₁ p₂ idx).2.1 = parityEmbed m p₁ idx.2.1 := by
          fin_cases d <;> simp [classTempBond, transAxis1, siteCoord, finToZMod_zmodToFin]
        have hd : (classTempBond m n d p₁ p₂ idx).2.2 ≠ transAxis1 d := hne
        unfold spatialEdgeSide; rw [if_neg hd, hsc]
        rw [siteSide_parityEmbed m p₁ k idx.2.1, if_pos hpos]; decide)
      (fun idx => by
        constructor
        · unfold spatialEdgeReflFun
          have hd : (classTempBond m n d p₁ p₂ idx).2.2 ≠ transAxis1 d := hne
          rw [if_neg hd]
          fin_cases d <;> simp [classTempBond, transAxis1, siteCoord, updateSiteCoord,
            finToZMod_zmodToFin, siteRefl_parityEmbed]
        · rfl)
      (fun ⟨a0, a1, a2, t⟩ => Prod.ext rfl (Prod.ext (torusReflect_involutive m k a1) rfl))
      (fun idx => by
        change torusReflect m k idx.2.1 ∈ halfPos m k ↔ idx.2.1 ∉ halfPos m k
        rw [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      mask
    rw [mul_comm] at h
    convert h using 2
    · congr 1; funext ⟨a0, a1, a2, t⟩
      by_cases hm : a1 ∈ halfPos m k <;> simp [reflLeft1, reflectLeft, mem_halfNeg_iff_not_mem_halfPos, hm]
    · congr 1
  have hCS2 : ∀ k mask, E mask ^ 2 ≤ E (reflLeft2 k mask) * E (reflRight2 k mask) := fun k mask => by
    have hne : d ≠ transAxis2 d := by fin_cases d <;> decide
    have h := hCS_spatial (transAxis2 d) (parityKSite m p₂ k) (fun idx => idx.2.2.1 ∈ halfPos m k)
      (fun idx => (idx.1, idx.2.1, torusReflect m k idx.2.2.1, idx.2.2.2))
      (fun idx hpos => by
        have hsc : siteCoord (transAxis2 d) (classTempBond m n d p₁ p₂ idx).2.1 = parityEmbed m p₂ idx.2.2.1 := by
          fin_cases d <;> simp [classTempBond, transAxis2, siteCoord, finToZMod_zmodToFin]
        have hd : (classTempBond m n d p₁ p₂ idx).2.2 ≠ transAxis2 d := hne
        unfold spatialEdgeSide; rw [if_neg hd, hsc]
        rw [siteSide_parityEmbed m p₂ k idx.2.2.1, if_pos hpos]; decide)
      (fun idx => by
        constructor
        · unfold spatialEdgeReflFun
          have hd : (classTempBond m n d p₁ p₂ idx).2.2 ≠ transAxis2 d := hne
          rw [if_neg hd]
          fin_cases d <;> simp [classTempBond, transAxis2, siteCoord, updateSiteCoord,
            finToZMod_zmodToFin, siteRefl_parityEmbed]
        · rfl)
      (fun ⟨a0, a1, a2, t⟩ => Prod.ext rfl (Prod.ext rfl (Prod.ext (torusReflect_involutive m k a2) rfl)))
      (fun idx => by
        change torusReflect m k idx.2.2.1 ∈ halfPos m k ↔ idx.2.2.1 ∉ halfPos m k
        rw [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      mask
    rw [mul_comm] at h
    convert h using 2
    · congr 1; funext ⟨a0, a1, a2, t⟩
      by_cases hm : a2 ∈ halfPos m k <;> simp [reflLeft2, reflectLeft, mem_halfNeg_iff_not_mem_halfPos, hm]
    · congr 1
  have hCS3 : ∀ k mask, E mask ^ 2 ≤ E (reflLeft3 k mask) * E (reflRight3 k mask) := fun k mask => by
    let P_pos : Idx4 (2 * m) m m (2 * n) → Prop := fun idx => idx.2.2.2 ∈ halfPos (2 * n) k
    let rIdx : Idx4 (2 * m) m m (2 * n) → Idx4 (2 * m) m m (2 * n) :=
      fun idx => (idx.1, idx.2.1, idx.2.2.1, torusReflect (2 * n) k idx.2.2.2)
    have hinv : Function.Involutive rIdx := fun ⟨a0, a1, a2, t⟩ =>
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (torusReflect_involutive (2 * n) k t)))
    have hswap : ∀ idx, P_pos (rIdx idx) ↔ ¬ P_pos idx := fun idx => by
      change torusReflect (2 * n) k idx.2.2.2 ∈ halfPos (2 * n) k ↔ idx.2.2.2 ∉ halfPos (2 * n) k
      rw [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos]
    let F : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask idx then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1
    let G : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask (rIdx idx) then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1
    have hF_meas : Measurable F := Finset.measurable_prod _ fun idx _ => by
      by_cases hm : mask idx = true
      · simp only [hm]; exact measurable_indBadTempBond _ _ _
      · simp only [hm]; exact measurable_const
    have hG_meas : Measurable G := Finset.measurable_prod _ fun idx _ => by
      by_cases hm : mask (rIdx idx) = true
      · simp only [hm]; exact measurable_indBadTempBond _ _ _
      · simp only [hm]; exact measurable_const
    have hF_bd : ∃ M0, ∀ U, |F U| ≤ M0 := ⟨1, fun U => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun idx _ => by
        split_ifs
        · exact indBadTempBond_nonneg _ _ _ _
        · norm_num)]
      exact Finset.prod_le_one (fun idx _ => by split_ifs; exact indBadTempBond_nonneg _ _ _ _; norm_num)
        (fun idx _ => by split_ifs; exact indBadTempBond_le_one _ _ _ _; exact le_rfl)⟩
    have hG_bd : ∃ M0, ∀ U, |G U| ≤ M0 := ⟨1, fun U => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun idx _ => by
        split_ifs
        · exact indBadTempBond_nonneg _ _ _ _
        · norm_num)]
      exact Finset.prod_le_one (fun idx _ => by split_ifs; exact indBadTempBond_nonneg _ _ _ _; norm_num)
        (fun idx _ => by split_ifs; exact indBadTempBond_le_one _ _ _ _; exact le_rfl)⟩
    have hloc_ind : ∀ idx, P_pos idx → ∀ U V : TempCfg L n,
        (∀ t e, siteSide (2 * n) k t ≠ 2 → U (t, e) = V (t, e)) →
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U =
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε V := by
      intro idx hP U V hUV
      unfold indBadTempBond
      rcases siteSide_ne_two_of_mem_halfPos (2 * n) k idx.2.2.2 hP with ⟨ht0, ht1⟩
      change (if ε < 1 - halfReTr ((U (idx.2.2.2, _))⁻¹ * U (idx.2.2.2 + 1, _)) then 1 else 0) =
        (if ε < 1 - halfReTr ((V (idx.2.2.2, _))⁻¹ * V (idx.2.2.2 + 1, _)) then 1 else 0)
      rw [hUV idx.2.2.2 _ ht0, hUV (idx.2.2.2 + 1) _ ht1]
    have hF_loc : ∀ U V, (∀ t e, siteSide (2 * n) k t ≠ 2 → U (t, e) = V (t, e)) → F U = F V := by
      intro U V hUV
      refine Finset.prod_congr rfl fun idx hidx => ?_
      split_ifs
      · exact hloc_ind idx (Finset.mem_filter.mp hidx).2 U V hUV
      · rfl
    have hG_loc : ∀ U V, (∀ t e, siteSide (2 * n) k t ≠ 2 → U (t, e) = V (t, e)) → G U = G V := by
      intro U V hUV
      refine Finset.prod_congr rfl fun idx hidx => ?_
      split_ifs
      · exact hloc_ind idx (Finset.mem_filter.mp hidx).2 U V hUV
      · rfl
    have hcs := tempGaugeExpect_time_rp_cs (L := L) (n := n) β k F G
      hF_meas hG_meas hF_bd hG_bd hF_loc hG_loc
    dsimp only at hcs
    let reflT : TempCfg L n → TempCfg L n := fun U te => U (siteRefl (2 * n) k te.1, te.2)
    have hind_refl : ∀ idx (U : TempCfg L n),
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflT U) =
        indBadTempBond (classTempBond m n d p₁ p₂ (rIdx idx)).1 (classTempBond m n d p₁ p₂ (rIdx idx)).2 ε U := by
      intro idx U
      unfold indBadTempBond
      have he_eq : (classTempBond m n d p₁ p₂ (rIdx idx)).2 = (classTempBond m n d p₁ p₂ idx).2 := rfl
      have ht_r : siteRefl (2 * n) k idx.2.2.2 = torusReflect (2 * n) k idx.2.2.2 + 1 := by
        unfold siteRefl torusReflect; ring
      have ht1_r : siteRefl (2 * n) k (idx.2.2.2 + 1) = torusReflect (2 * n) k idx.2.2.2 := by
        unfold siteRefl torusReflect; ring
      have htr : halfReTr ((reflT U (idx.2.2.2, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
            reflT U (idx.2.2.2 + 1, (classTempBond m n d p₁ p₂ idx).2)) =
          halfReTr ((U (torusReflect (2 * n) k idx.2.2.2, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
            U (torusReflect (2 * n) k idx.2.2.2 + 1, (classTempBond m n d p₁ p₂ idx).2)) := by
        dsimp only [reflT]
        rw [ht_r, ht1_r, ← SU2UnitaryTraceChessboardEscape.halfReTr_inv]
        have hinv2 : ((U (torusReflect (2 * n) k idx.2.2.2 + 1, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
            U (torusReflect (2 * n) k idx.2.2.2, (classTempBond m n d p₁ p₂ idx).2))⁻¹ =
          (U (torusReflect (2 * n) k idx.2.2.2, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
            U (torusReflect (2 * n) k idx.2.2.2 + 1, (classTempBond m n d p₁ p₂ idx).2) := by group
        rw [hinv2]
      change (if ε < 1 - halfReTr ((reflT U (idx.2.2.2, _))⁻¹ * reflT U (idx.2.2.2 + 1, _)) then 1 else 0) = _
      rw [htr, ← he_eq]; rfl
    have hsplit_prod : ∀ (m1 m2 : Idx4 (2 * m) m m (2 * n) → Bool) (U : TempCfg L n),
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m1 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1) *
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m2 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflT U) else 1) =
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
          else 1 := by
      intro m1 m2 U
      have h2 : (∏ idx ∈ Finset.univ.filter P_pos,
            if m2 idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε (reflT U) else 1) =
          ∏ idx ∈ Finset.univ.filter (fun x => ¬ P_pos x),
            if m2 (rIdx idx) then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
        refine Finset.prod_nbij rIdx ?_ ?_ ?_ ?_
        · intro idx hidx
          rw [Finset.mem_filter] at hidx ⊢
          exact ⟨Finset.mem_univ _, fun hP => ((hswap idx).mp hP) hidx.2⟩
        · intro a _ b _ hab; exact hinv.injective hab
        · intro idx hidx
          rw [Finset.mem_coe, Finset.mem_filter] at hidx
          exact ⟨rIdx idx, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hswap idx).mpr hidx.2⟩), hinv idx⟩
        · intro idx _
          rw [hinv idx, hind_refl idx U]
      rw [h2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ P_pos
        (f := fun idx => if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1)]
      congr 1
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
    have hFG : (fun U => F U * G (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if mask idx then indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; rw [hsplit_prod mask (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by simp [hinv idx]
    have hFF : (fun U => F U * F (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then mask idx else mask (rIdx idx)) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; exact hsplit_prod mask mask U
    have hGG : (fun U => G U * G (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) m m (2 * n),
          if (if P_pos idx then mask (rIdx idx) else mask idx) then
            indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U else 1 := by
      funext U; rw [hsplit_prod (fun idx => mask (rIdx idx)) (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by simp [hinv idx]
    change tempGaugeExpect L β n (fun U => F U * G (reflT U)) ^ 2 ≤
      tempGaugeExpect L β n (fun U => F U * F (reflT U)) *
      tempGaugeExpect L β n (fun U => G U * G (reflT U)) at hcs
    rw [hFG, hFF, hGG] at hcs
    change E mask ^ 2 ≤
      E (fun idx => if P_pos idx then mask idx else mask (rIdx idx)) *
      E (fun idx => if P_pos idx then mask (rIdx idx) else mask idx) at hcs
    rw [mul_comm] at hcs
    convert hcs using 2
    · congr 1; funext ⟨a0, a1, a2, t⟩
      by_cases hm : t ∈ halfPos (2 * n) k <;> simp [reflLeft3, reflectLeft, mem_halfNeg_iff_not_mem_halfPos, P_pos, rIdx, hm]
    · congr 1
  have hchess := torus_chessboard_aniso4d_indicator_rpow E hE_nn hCS0 hCS1 hCS2 hCS3 Ω true false hE_false
  have hE_eq : E (fun idx => if idx ∈ Ω then true else false) =
      tempGaugeExpect L β n (fun U => ∏ idx ∈ Ω,
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) := by
    unfold E tempGaugeExpect
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx => idx ∈ Ω)]
    have h1 : (∏ idx ∈ Finset.univ.filter (fun idx => idx ∈ Ω),
        if (if idx ∈ Ω then true else false) = true then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1) =
        ∏ idx ∈ Ω, indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U := by
      have hf : Finset.univ.filter (fun idx => idx ∈ Ω) = Ω := by ext x; simp
      rw [hf]
      refine Finset.prod_congr rfl fun idx hidx => by simp [hidx]
    have h2 : (∏ idx ∈ Finset.univ.filter (fun idx => idx ∉ Ω),
        if (if idx ∈ Ω then true else false) = true then
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
        else 1) = 1 :=
      Finset.prod_eq_one fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
    rw [h1, h2, mul_one]
  have hcard_eq : ((2 * (2 * m) * (2 * m) * (2 * m) * (2 * (2 * n)) : ℕ) : ℝ) =
      (((2 * (2 * m)) ^ 3 * n : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hE_eq, hcard_eq] at hchess
  simpa [E] using hchess

/-- **Anisotropic 4D Chessboard Bound for Any Subset `Ω` of Temporal-Bond Class `(d, p₁, p₂)`:**
    `tempGaugeExpect (∏ idx ∈ Ω, indBadTempBond (classTempBond idx) ε) ≤ (C_chess^12 * β^18 * exp(-β * ε)) ^ Ω.card`. -/
theorem tempGaugeExpect_tempBond_class_subset_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) {β ε : ℝ} (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (Ω : Finset (Idx4 (2 * m) m m (2 * n))) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) ≤
      (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) ^ Ω.card := by
  have hV : 0 < (((2 * (2 * m)) ^ 3 * n : ℕ) : ℝ) := by
    have h1 : 0 < 2 * (2 * m) := NeZero.pos _
    have h2 : 0 < 2 * (2 * n) := NeZero.pos _
    exact Nat.cast_pos.mpr (Nat.mul_pos (pow_pos h1 3) (by omega))
  have hB : 0 ≤ C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε) := by
    have := C_chess_pos
    positivity
  refine (tempGaugeExpect_tempBond_class_subset_le_disseminated_rpow d p₁ p₂ β ε Ω).trans
    ((Real.rpow_le_rpow ?_ (tempGaugeExpect_disseminated_tempBond_class_le d p₁ p₂ hβ hε)
      (div_nonneg (Nat.cast_nonneg _) hV.le)).trans_eq ?_)
  · unfold tempGaugeExpect
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg
        (Finset.prod_nonneg fun _ _ => indBadTempBond_nonneg _ _ _ _)
        (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le
  · rw [← Real.rpow_natCast _ ((2 * (2 * m)) ^ 3 * n), ← Real.rpow_mul hB,
      mul_div_cancel₀ _ hV.ne', Real.rpow_natCast]

/-- The fully disseminated defect event pays a coupling shift in the
unnormalized temporal-gauge trace. The comparison is with the identity-seam
partition at the shifted coupling. -/
theorem tempGaugeExpect_disseminated_tempBond_class_le_couplingShift {m n : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] [NeZero (2*n)] [NeZero (2*(2*n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) (β ε s : ℝ) (hs : 0 ≤ s) :
    let L := 2*(2*m)
    let N : ℕ := L^3*(4*n)
    let V : ℕ := L^3*n
    tempGaugeExpect L β n
      (fun U => ∏ idx : Idx4 (2*m) m m (2*n),
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) ≤
      Real.exp (s * (6*(N:ℝ) - ε*(V:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n := by
  intro L N V
  let F (U : TempCfg L n) := ∏ idx : Idx4 (2*m) m m (2*n),
    indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U
  let C := Real.exp (s * (6*(N:ℝ) - ε*(V:ℝ)))
  have hw (b : ℝ) : Integrable (tempGaugeWeight L b n) (tempHaar L n) := by
    refine Integrable.of_bound (measurable_tempGaugeWeight b).aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |b| ^ (2*(2*n))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos b U)]
    exact tempGaugeWeight_le b U
  have hF (U : TempCfg L n) : 0 ≤ F U ∧ F U ≤ 1 :=
    ⟨Finset.prod_nonneg fun _ _ => indBadTempBond_nonneg _ _ _ _,
      Finset.prod_le_one (fun _ _ => indBadTempBond_nonneg _ _ _ _)
        (fun _ _ => indBadTempBond_le_one _ _ _ _)⟩
  have hm : Measurable F := Finset.measurable_prod _ fun _ _ => measurable_indBadTempBond _ _ _
  have hi : Integrable (fun U => F U * tempGaugeWeight L β n U) (tempHaar L n) := by
    refine (hw β).mono' (hm.mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF U).1 (tempGaugeWeight_pos β U).le)]
    exact mul_le_of_le_one_left (tempGaugeWeight_pos β U).le (hF U).2
  have hnum (U : TempCfg L n) : F U * tempGaugeWeight L β n U ≤
      C * tempGaugeWeight L (β-s) n U := by
    by_cases hall : ∀ idx : Idx4 (2*m) m m (2*n),
      ε < 1 - halfReTr ((U ((classTempBond m n d p₁ p₂ idx).1, (classTempBond m n d p₁ p₂ idx).2))⁻¹ *
        U ((classTempBond m n d p₁ p₂ idx).1 + 1, (classTempBond m n d p₁ p₂ idx).2))
    · have h1 : F U = 1 := Finset.prod_eq_one fun idx _ => by
        unfold indBadTempBond
        exact if_pos (hall idx)
      rw [h1, one_mul, tempGaugeWeight_eq_exp_sum, tempGaugeWeight_eq_exp_sum]
      dsimp only [C]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (classBadTempBond_sum_action_le d p₁ p₂ ε U hall) hs
      nlinarith only [h]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h0 : F U = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by unfold indBadTempBond; exact if_neg (not_lt.mpr hi))
      rw [h0, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (tempGaugeWeight_pos _ _).le
  unfold tempGaugeExpect
  refine div_le_div_of_nonneg_right ?_ (tempGaugeZ_pos β).le
  have h := integral_mono hi ((hw (β-s)).const_mul C) hnum
  rw [integral_const_mul] at h
  exact h

/-- A plain normalized partition ratio supplies the anisotropic class
tail. The exponential factor pays the coupling shift once per selected
temporal bond. -/
theorem tempGaugeExpect_tempBond_class_subset_le_couplingShift {m n : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] [NeZero (2*n)] [NeZero (2*(2*n))]
    (d : Fin 3) (p₁ p₂ : Fin 2) (β ε s : ℝ) (hs : 0 ≤ s)
    (Ω : Finset (Idx4 (2*m) m m (2*n))) :
    let L := 2*(2*m)
    let N : ℕ := L^3*(4*n)
    let V : ℕ := L^3*n
    tempGaugeExpect L β n
      (fun U => ∏ idx ∈ Ω,
        indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε U) ≤
      (Real.exp (s * (6*(N:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) ^
        ((Ω.card:ℝ) / (V:ℝ)) * Real.exp (-s * ε * Ω.card) := by
  intro L N V
  have hV : 0 < (V:ℝ) := by
    have hm : 0 < 2 * (2*m) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn : 0 < n := by have := Nat.pos_of_ne_zero (NeZero.ne (2*n)); omega
    dsimp [V, L]
    positivity
  have hch := tempGaugeExpect_tempBond_class_subset_le_disseminated_rpow d p₁ p₂ β ε Ω
  have hdis := tempGaugeExpect_disseminated_tempBond_class_le_couplingShift (m := m) (n := n) d p₁ p₂ β ε s hs
  refine hch.trans ((Real.rpow_le_rpow ?_ hdis (div_nonneg (Nat.cast_nonneg _) hV.le)).trans_eq ?_)
  · unfold tempGaugeExpect
    exact div_nonneg
      (integral_nonneg fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => indBadTempBond_nonneg _ _ _ _)
        (tempGaugeWeight_pos β _).le) (tempGaugeZ_pos β).le
  · change (Real.exp (s * (6*(N:ℝ) - ε*(V:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) ^
      ((Ω.card:ℝ) / (V:ℝ)) = _
    rw [show s * (6*(N:ℝ) - ε*(V:ℝ)) = s * (6*(N:ℝ)) + (-s * ε * V) by ring, Real.exp_add]
    rw [show Real.exp (s * (6*(N:ℝ))) * Real.exp (-s * ε * V) * tempGaugeZ L (β-s) n / tempGaugeZ L β n =
      (Real.exp (s * (6*(N:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) *
        Real.exp (-s * ε * V) by ring]
    have hpos : 0 ≤ Real.exp (s * (6*(N:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (tempGaugeZ_pos _).le) (tempGaugeZ_pos _).le
    rw [Real.mul_rpow hpos (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    field_simp [hV.ne']

#print axioms tempGaugeExpect_tempBond_class_subset_le_couplingShift

/-- Class tag for a temporal bond `(t, (site, d))` into `Fin 3 × Fin 2 × Fin 2`. -/
def tempBondToClass {m : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    (e : (spatialTorus3D (2 * (2 * m))).Edge) : Fin 3 × Fin 2 × Fin 2 :=
  (e.2,
   zmodParity (siteCoord (transAxis1 e.2) e.1),
   zmodParity (siteCoord (transAxis2 e.2) e.1))

/-- Index of a temporal bond `(t, (site, d))` inside its class `Idx4 (2 * m) m m (2 * n)`. -/
def tempBondToIdx {m n : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D (2 * (2 * m))).Edge) : Idx4 (2 * m) m m (2 * n) :=
  (siteCoord e.2 e.1,
   zmodHalf (siteCoord (transAxis1 e.2) e.1),
   zmodHalf (siteCoord (transAxis2 e.2) e.1),
   t)

lemma classTempBond_tempBondToClass_tempBondToIdx {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (t : ZMod (2 * (2 * n))) (e : (spatialTorus3D (2 * (2 * m))).Edge) :
    classTempBond m n (tempBondToClass e).1 (tempBondToClass e).2.1 (tempBondToClass e).2.2
      (tempBondToIdx t e) = (t, e) := by
  rcases e with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;>
    simp only [classTempBond, tempBondToClass, tempBondToIdx, transAxis1, transAxis2, siteCoord,
      parityEmbed_zmodParity_zmodHalf, zmodToFin_finToZMod]

/-- Bad blocked two-slice event on `spatialTorus3D (2 * L_c)` for coarse plaquette set `Q₁` and threshold `ε₁`:
    `∃ q₁ ∈ Q₁, 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (slabBlockStep L_c (U₀, U₁)) q₁) > ε₁`. -/
def badBlockedSlabSet {L_c : ℕ} [NeZero L_c]
    (Q₁ : Finset ((spatialTorus3D L_c).Plaq)) (ε₁ : ℝ) :
    Set (SpatialConfig (spatialTorus3D (2 * L_c)) × SpatialConfig (spatialTorus3D (2 * L_c))) :=
  {S | ∃ q₁ ∈ Q₁, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (slabBlockStep L_c S) q₁)}

lemma measurableSet_badBlockedSlabSet {L_c : ℕ} [NeZero L_c]
    (Q₁ : Finset ((spatialTorus3D L_c).Plaq)) (ε₁ : ℝ) :
    MeasurableSet (badBlockedSlabSet Q₁ ε₁) := by
  have hrew : badBlockedSlabSet Q₁ ε₁ =
      ⋃ q₁ ∈ Q₁, {S | ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (slabBlockStep L_c S) q₁)} := by
    ext S; simp [badBlockedSlabSet]
  rw [hrew]
  refine Finset.measurableSet_biUnion Q₁ fun q₁ _ => ?_
  have hm : Measurable (fun S : SpatialConfig (spatialTorus3D (2 * L_c)) × SpatialConfig (spatialTorus3D (2 * L_c)) =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (slabBlockStep L_c S) q₁)) := by
    refine measurable_const.sub (measurable_halfReTr.comp ?_)
    have hblk := measurable_slabBlockStep L_c
    exact ((((measurable_pi_apply ((spatialTorus3D L_c).p0 q₁)).comp hblk).mul
      ((measurable_pi_apply ((spatialTorus3D L_c).p1 q₁)).comp hblk)).mul
      (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L_c).p2 q₁)).comp hblk))).mul
      (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L_c).p3 q₁)).comp hblk))
  exact measurableSet_lt measurable_const hm

lemma badBlockedSlabSet_swap {L_c : ℕ} [NeZero L_c]
    (Q₁ : Finset ((spatialTorus3D L_c).Plaq)) (ε₁ : ℝ)
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L_c))) :
    (U₁, U₀) ∈ badBlockedSlabSet Q₁ ε₁ ↔ (U₀, U₁) ∈ badBlockedSlabSet Q₁ ε₁ := by
  simp only [badBlockedSlabSet, Set.mem_setOf_eq, slabBlockStep_swap]

/-- The lifted two-slice bad event `{U : Fin 2 → Cfg | (U 0, U 1) ∈ badBlockedSlabSet Q₁ ε₁}`
    is measurable w.r.t. the coarse σ-algebra `slabSigma 1 L_c 1`! -/
lemma measurableSet_badBlockedSlabPath_slabSigma {L_c : ℕ} [NeZero L_c]
    (Q₁ : Finset ((spatialTorus3D L_c).Plaq)) (ε₁ : ℝ) :
    MeasurableSet[slabSigma 1 L_c 1]
      {U : Fin 2 → SpatialConfig (spatialTorus3D (2 * L_c)) | (U 0, U 1) ∈ badBlockedSlabSet Q₁ ε₁} := by
  let B_coarse : Set (Fin 1 → SpatialConfig (spatialTorus3D L_c)) :=
    {V | ∃ q₁ ∈ Q₁, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (V 0) q₁)}
  have hB_coarse : MeasurableSet B_coarse := by
    have hrew : B_coarse =
        ⋃ q₁ ∈ Q₁, {V : Fin 1 → SpatialConfig (spatialTorus3D L_c) |
          ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (V 0) q₁)} := by
      ext V; simp [B_coarse]
    rw [hrew]
    refine Finset.measurableSet_biUnion Q₁ fun q₁ _ => ?_
    have hm : Measurable (fun V : Fin 1 → SpatialConfig (spatialTorus3D L_c) =>
        1 - halfReTr (plaqHolonomy (spatialTorus3D L_c) (V 0) q₁)) := by
      refine measurable_const.sub (measurable_halfReTr.comp ?_)
      have h0 : Measurable (fun V : Fin 1 → SpatialConfig (spatialTorus3D L_c) => V 0) :=
        measurable_pi_apply 0
      exact ((((measurable_pi_apply ((spatialTorus3D L_c).p0 q₁)).comp h0).mul
        ((measurable_pi_apply ((spatialTorus3D L_c).p1 q₁)).comp h0)).mul
        (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L_c).p2 q₁)).comp h0))).mul
        (continuous_inv.measurable.comp ((measurable_pi_apply ((spatialTorus3D L_c).p3 q₁)).comp h0))
    exact measurableSet_lt measurable_const hm
  refine ⟨B_coarse, hB_coarse, ?_⟩
  ext U
  change (∃ q₁ ∈ Q₁, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L_c)
      (slabBlockStep L_c (U 0, U 1)) q₁)) ↔ _
  rfl

/-- Per-step base factor for the 18-class even-slab blocked chessboard bound. -/
def blockedChessboardStepRho (q1Card : ℕ) (β ε₁ : ℝ) : ℝ :=
  84 * (q1Card : ℝ) * (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε₁ / 1936))) ^ ((1 : ℝ) / 18)

/-- Square-root decay factor `η₁ = √(blockedChessboardStepRho |Q₁| β ε₁)` appearing in the
    zero-`ψ₀` scale-`j = 1` blocked dyadic bound. -/
def blockedChessboardRho (q1Card : ℕ) (β ε₁ : ℝ) : ℝ :=
  Real.sqrt (blockedChessboardStepRho q1Card β ε₁)

lemma blockedChessboardStepRho_nonneg (q1Card : ℕ) {β : ℝ} (hβ : 0 ≤ β) (ε₁ : ℝ) :
    0 ≤ blockedChessboardStepRho q1Card β ε₁ := by
  unfold blockedChessboardStepRho
  have := C_chess_pos; positivity

/-- The polar-block event is paid by the spatial and temporal class bounds on its fine support. -/
theorem tempGaugeExpect_even_blocked_bad_le_of_class_bounds {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q₁ : Finset ((spatialTorus3D (2 * m)).Plaq)) {β ε₁ ρ : ℝ}
    (hε₁ : 0 < ε₁) (hρ_nn : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1)
    (hSpatial : ∀ (o : Fin 3) (p₁ p₂ : Fin 2)
        (Ω : Finset (Idx4 (2 * m) (2 * m) m n)),
      tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadPlaq (classPlaq m n o p₁ p₂ idx).1 (classPlaq m n o p₁ p₂ idx).2 (ε₁ / 1936) U) ≤
        ρ ^ Ω.card)
    (hTemporal : ∀ (d : Fin 3) (p₁ p₂ : Fin 2)
        (Ω : Finset (Idx4 (2 * m) m m (2 * n))),
      tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 (ε₁ / 1936) U) ≤
        ρ ^ Ω.card) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ j : ZMod (2 * n),
          (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
            (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      (84 * (Q₁.card : ℝ) * ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
  let L_c := 2 * m
  let L := 2 * (2 * m)
  let ε_b : ℝ := ε₁ / 1936
  -- Union of bare support plaquettes and bare support edges across `Q₁`
  let Q_plaq : Finset ((spatialTorus3D L).Plaq) := Q₁.biUnion (coarsePlaqSupportPlaqs L_c)
  let Q_edge : Finset ((spatialTorus3D L).Edge) := Q₁.biUnion (coarsePlaqSupportEdges L_c)
  have hQp_card : Q_plaq.card ≤ 28 * Q₁.card := by
    calc Q_plaq.card ≤ ∑ q₁ ∈ Q₁, (coarsePlaqSupportPlaqs L_c q₁).card := Finset.card_biUnion_le
      _ ≤ ∑ _q₁ ∈ Q₁, 28 := Finset.sum_le_sum fun q₁ _ => coarsePlaqSupportPlaqs_card_le L_c q₁
      _ = 28 * Q₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQe_card : Q_edge.card ≤ 56 * Q₁.card := by
    calc Q_edge.card ≤ ∑ q₁ ∈ Q₁, (coarsePlaqSupportEdges L_c q₁).card := Finset.card_biUnion_le
      _ ≤ ∑ _q₁ ∈ Q₁, 56 := Finset.sum_le_sum fun q₁ _ => coarsePlaqSupportEdges_card_le L_c q₁
      _ = 56 * Q₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Combined finite index set `I := Fin Q_plaq.card ⊕ Fin Q_edge.card` (avoids subtype `Fintype` friction)
  let I := Fin Q_plaq.card ⊕ Fin Q_edge.card
  let pOf : Fin Q_plaq.card → (spatialTorus3D L).Plaq := fun i => (Q_plaq.equivFin.symm i).1
  let eOf : Fin Q_edge.card → (spatialTorus3D L).Edge := fun i => (Q_edge.equivFin.symm i).1
  let factor : ZMod (2 * n) → I → TempCfg L n → ℝ := fun j a U =>
    match a with
    | Sum.inl i => indBadPlaq (parityEmbed n 0 j) (pOf i) ε_b U
    | Sum.inr i => indBadTempBond (parityEmbed n 0 j) (eOf i) ε_b U
  have hfac_nn : ∀ j a U, 0 ≤ factor j a U := fun j a U => by
    cases a with
    | inl i => exact indBadPlaq_nonneg _ _ _ _
    | inr i => exact indBadTempBond_nonneg _ _ _ _
  have hfac_le1 : ∀ j a U, factor j a U ≤ 1 := fun j a U => by
    cases a with
    | inl i => exact indBadPlaq_le_one _ _ _ _
    | inr i => exact indBadTempBond_le_one _ _ _ _
  have hfac_meas : ∀ j a, Measurable (factor j a) := fun j a => by
    cases a with
    | inl i => exact measurable_indBadPlaq _ _ _
    | inr i => exact measurable_indBadTempBond _ _ _
  -- Pointwise domination on each even slab `j : ZMod (2 * n)` via `coarse_defect_forces_bare_defect`
  have hdom_slice : ∀ (j : ZMod (2 * n)) (U : TempCfg L n),
      (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
        (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) ≤
      ∑ a : I, factor j a U := by
    intro j U
    by_cases hmem : (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) ∈ badBlockedSlabSet Q₁ ε₁
    · rw [Set.indicator_of_mem hmem]
      rcases hmem with ⟨q₁, hq₁, hbad⟩
      rcases coarse_defect_forces_bare_defect (tempSlice U (parityEmbed n 0 j))
          (tempSlice U (parityEmbed n 0 j + 1)) q₁ hε₁ hbad with ⟨p, hp, hbp⟩ | ⟨e, he, hbe⟩
      · have hpQ : p ∈ Q_plaq := Finset.mem_biUnion.mpr ⟨q₁, hq₁, hp⟩
        let i : Fin Q_plaq.card := Q_plaq.equivFin ⟨p, hpQ⟩
        have hpi : pOf i = p := by dsimp only [pOf, i]; simp
        have h1 : factor j (Sum.inl i) U = 1 := by
          dsimp only [factor]; rw [hpi]; unfold indBadPlaq; exact if_pos hbp
        calc (1 : ℝ) = factor j (Sum.inl i) U := h1.symm
          _ ≤ ∑ a : I, factor j a U :=
              Finset.single_le_sum (fun a _ => hfac_nn j a U) (Finset.mem_univ (Sum.inl i))
      · have heQ : e ∈ Q_edge := Finset.mem_biUnion.mpr ⟨q₁, hq₁, he⟩
        let i : Fin Q_edge.card := Q_edge.equivFin ⟨e, heQ⟩
        have hei : eOf i = e := by dsimp only [eOf, i]; simp
        have h1 : factor j (Sum.inr i) U = 1 := by
          dsimp only [factor]; rw [hei]; unfold indBadTempBond; exact if_pos hbe
        calc (1 : ℝ) = factor j (Sum.inr i) U := h1.symm
          _ ≤ ∑ a : I, factor j a U :=
              Finset.single_le_sum (fun a _ => hfac_nn j a U) (Finset.mem_univ (Sum.inr i))
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun a _ => hfac_nn j a U
  -- Expand product over `j : ZMod (2 * n)` via `Fintype.prod_sum`
  have hprod_le : ∀ U : TempCfg L n,
      (∏ j : ZMod (2 * n),
        (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      ∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U := fun U => by
    calc _ ≤ ∏ j : ZMod (2 * n), ∑ a : I, factor j a U :=
          Finset.prod_le_prod (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (fun j _ => hdom_slice j U)
      _ = ∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U :=
          Fintype.prod_sum (fun j a => factor j a U)
  -- Bound each fixed assignment `α : ZMod (2 * n) → I` by `ρ ^ ((2 * n : ℝ) / 18)` via 18-class pigeonhole
  let Cls := (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2 × Fin 2)
  have hCls_card : Fintype.card Cls = 18 := by decide
  have hα_le : ∀ α : ZMod (2 * n) → I,
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), factor j (α j) U) ≤
        (ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
    intro α
    let clsOf : ZMod (2 * n) → Cls := fun j =>
      match α j with
      | Sum.inl i =>
          let c := plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf i)
          Sum.inl (c.1, c.2.1)
      | Sum.inr i => Sum.inr (tempBondToClass (m := m) (eOf i))
    have hpigeon : ∃ c : Cls, 2 * n ≤ 18 * (Finset.univ.filter (fun j => clsOf j = c)).card := by
      have hsum : ∑ c : Cls, (Finset.univ.filter (fun j => clsOf j = c)).card = 2 * n := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := clsOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
      by_contra hno
      push Not at hno
      have hlt : ∑ c : Cls, 18 * (Finset.univ.filter (fun j => clsOf j = c)).card <
          ∑ _c : Cls, (2 * n) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, hCls_card, smul_eq_mul] at hlt
      omega
    rcases hpigeon with ⟨c, hc_card⟩
    let S_c : Finset (ZMod (2 * n)) := Finset.univ.filter (fun j => clsOf j = c)
    have hcard_ge : ((2 * n : ℕ) : ℝ) / 18 ≤ (S_c.card : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 18)]
      have hcast : ((2 * n : ℕ) : ℝ) ≤ ((18 * S_c.card : ℕ) : ℝ) := Nat.cast_le.mpr hc_card
      have hcast' : ((18 * S_c.card : ℕ) : ℝ) = (S_c.card : ℝ) * 18 := by push_cast; ring
      linarith
    have hSc_pos : 0 < S_c.card := by
      have h2n_pos : 0 < 2 * n := NeZero.pos _
      dsimp only [S_c] at hc_card ⊢; omega
    have hzpar_zero : ∀ j : ZMod (2 * n), zmodParity (k := n) (parityEmbed n 0 j) = 0 := fun j => by
      unfold zmodParity parityEmbed
      apply Fin.ext
      simp only [Fin.val_zero]
      have hval : ((2 : ZMod (2 * (2 * n))) * ((j.val : ℕ) : ZMod (2 * (2 * n))) + ((0 : ℕ) : ZMod (2 * (2 * n)))).val =
          2 * j.val := by
        have hlt : 2 * j.val < 2 * (2 * n) := by have := j.val_lt; omega
        have heq : (2 : ZMod (2 * (2 * n))) * ((j.val : ℕ) : ZMod (2 * (2 * n))) + ((0 : ℕ) : ZMod (2 * (2 * n))) =
            ((2 * j.val : ℕ) : ZMod (2 * (2 * n))) := by push_cast; ring
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      change (((2 : ZMod (2 * (2 * n))) * ((j.val : ℕ) : ZMod (2 * (2 * n))) + ((0 : ℕ) : ZMod (2 * (2 * n)))).val) % 2 = 0
      rw [hval, Nat.mul_mod_right]
    have hzhalf_zero : ∀ j : ZMod (2 * n), zmodHalf (k := n) (parityEmbed n 0 j) = j := fun j => by
      have h := parityEmbed_zmodParity_zmodHalf (k := n) (parityEmbed n 0 j)
      rw [hzpar_zero j] at h
      exact parityEmbed_injective n 0 h
    -- Split into spatial plaquette class (`Sum.inl`) vs temporal bond class (`Sum.inr`)
    cases c with
    | inl cp =>
        rcases cp with ⟨o, p_perp⟩
        let fIdx : ZMod (2 * n) → Idx4 (2 * m) (2 * m) m n := fun j =>
          match α j with
          | Sum.inl i => plaqToIdx (m := m) (n := n) (parityEmbed n 0 j) (pOf i)
          | Sum.inr _ => (0, 0, 0, 0)
        let Ω : Finset (Idx4 (2 * m) (2 * m) m n) := S_c.image fIdx
        have hΩ_inj : Set.InjOn fIdx S_c := by
          intro j₁ hj₁ j₂ hj₂ hfeq
          have hc1 : clsOf j₁ = Sum.inl (o, p_perp) := (Finset.mem_filter.mp hj₁).2
          have hc2 : clsOf j₂ = Sum.inl (o, p_perp) := (Finset.mem_filter.mp hj₂).2
          cases hα1 : α j₁ with
          | inr _ => simp [clsOf, hα1] at hc1
          | inl i₁ =>
              cases hα2 : α j₂ with
              | inr _ => simp [clsOf, hα2] at hc2
              | inl i₂ =>
                  have ht : (fIdx j₁).2.2.2 = (fIdx j₂).2.2.2 := congrArg (fun x => x.2.2.2) hfeq
                  dsimp only [fIdx] at ht
                  rw [hα1, hα2] at ht
                  dsimp only [plaqToIdx] at ht
                  rw [hzhalf_zero j₁, hzhalf_zero j₂] at ht
                  split_ifs at ht <;> exact ht
        have hΩ_card : Ω.card = S_c.card := Finset.card_image_of_injOn hΩ_inj
        have hpt_le : ∀ U : TempCfg L n,
            (∏ j : ZMod (2 * n), factor j (α j) U) ≤
            ∏ idx ∈ Ω, indBadPlaq (classPlaq m n o p_perp 0 idx).1 (classPlaq m n o p_perp 0 idx).2 ε_b U := fun U => by
          rw [← Finset.prod_mul_prod_compl S_c]
          have hc1 : ∏ j ∈ S_cᶜ, factor j (α j) U ≤ 1 :=
            Finset.prod_le_one (fun j _ => hfac_nn j (α j) U) (fun j _ => hfac_le1 j (α j) U)
          calc (∏ j ∈ S_c, factor j (α j) U) * (∏ j ∈ S_cᶜ, factor j (α j) U)
              ≤ (∏ j ∈ S_c, factor j (α j) U) * 1 :=
                mul_le_mul_of_nonneg_left hc1 (Finset.prod_nonneg fun j _ => hfac_nn j (α j) U)
            _ = ∏ j ∈ S_c, factor j (α j) U := mul_one _
            _ = ∏ idx ∈ Ω, indBadPlaq (classPlaq m n o p_perp 0 idx).1 (classPlaq m n o p_perp 0 idx).2 ε_b U := by
                rw [Finset.prod_image hΩ_inj]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hcj : clsOf j = Sum.inl (o, p_perp) := (Finset.mem_filter.mp hj).2
                cases hαj : α j with
                | inr _ => simp [clsOf, hαj] at hcj
                | inl i =>
                    dsimp only [clsOf] at hcj; rw [hαj] at hcj
                    have hco : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf i)).1 = o :=
                      congrArg (fun x => match x with | Sum.inl p => p.1 | Sum.inr _ => o) hcj
                    have hcp : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf i)).2.1 = p_perp :=
                      congrArg (fun x => match x with | Sum.inl p => p.2 | Sum.inr _ => p_perp) hcj
                    have hct : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf i)).2.2 = 0 :=
                      hzpar_zero j
                    have hcls := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) (parityEmbed n 0 j) (pOf i)
                    dsimp only at hcls
                    rw [hco, hcp, hct] at hcls
                    dsimp only [factor, fIdx]; rw [hαj, hcls]
        have hintL : Integrable (fun U : TempCfg L n =>
            (∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) (tempHaar L n) :=
          Integrable.of_bound
            ((Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ => hfac_meas j (α j)).mul
              (measurable_tempGaugeWeight β)).aestronglyMeasurable
            (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Finset.prod_nonneg fun j _ => hfac_nn j (α j) U),
                abs_of_pos (tempGaugeWeight_pos β U)]
              calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
                    mul_le_mul (Finset.prod_le_one (fun j _ => hfac_nn j (α j) U) (fun j _ => hfac_le1 j (α j) U))
                      (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
                _ = _ := one_mul _)
        have hintR : Integrable (fun U : TempCfg L n =>
            (∏ idx ∈ Ω, indBadPlaq (classPlaq m n o p_perp 0 idx).1 (classPlaq m n o p_perp 0 idx).2 ε_b U) *
            tempGaugeWeight L β n U) (tempHaar L n) :=
          Integrable.of_bound
            ((Finset.measurable_prod _ fun idx _ => measurable_indBadPlaq _ _ _).mul
              (measurable_tempGaugeWeight β)).aestronglyMeasurable
            (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _),
                abs_of_pos (tempGaugeWeight_pos β U)]
              calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
                    mul_le_mul (Finset.prod_le_one (fun _ _ => indBadPlaq_nonneg _ _ _ _) (fun _ _ => indBadPlaq_le_one _ _ _ _))
                      (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
                _ = _ := one_mul _)
        calc tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), factor j (α j) U)
            ≤ tempGaugeExpect L β n (fun U => ∏ idx ∈ Ω,
                indBadPlaq (classPlaq m n o p_perp 0 idx).1 (classPlaq m n o p_perp 0 idx).2 ε_b U) :=
              div_le_div_of_nonneg_right
                (integral_mono hintL hintR fun U => mul_le_mul_of_nonneg_right (hpt_le U) (tempGaugeWeight_pos β U).le)
                (tempGaugeZ_pos β).le
          _ ≤ ρ ^ Ω.card := hSpatial o p_perp 0 Ω
          _ = ρ ^ (S_c.card : ℝ) := by rw [hΩ_card, Real.rpow_natCast]
          _ ≤ ρ ^ (((2 * n : ℕ) : ℝ) / 18) := by
              by_cases h0 : ρ = 0
              · rw [h0, Real.zero_rpow (Nat.cast_ne_zero.mpr hSc_pos.ne'), Real.zero_rpow (by
                  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) / 18 := by
                    have : 0 < 2 * n := NeZero.pos _; positivity
                  linarith)]
              · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ_nn (Ne.symm h0)) hρ_le1 hcard_ge
          _ = (ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
              rw [← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ_nn]; congr 1; ring
    | inr ct =>
        rcases ct with ⟨d, p₁, p₂⟩
        let fIdx : ZMod (2 * n) → Idx4 (2 * m) m m (2 * n) := fun j =>
          match α j with
          | Sum.inl _ => (0, 0, 0, 0)
          | Sum.inr i => tempBondToIdx (m := m) (n := n) (parityEmbed n 0 j) (eOf i)
        let Ω : Finset (Idx4 (2 * m) m m (2 * n)) := S_c.image fIdx
        have hΩ_inj : Set.InjOn fIdx S_c := by
          intro j₁ hj₁ j₂ hj₂ hfeq
          have hc1 : clsOf j₁ = Sum.inr (d, p₁, p₂) := (Finset.mem_filter.mp hj₁).2
          have hc2 : clsOf j₂ = Sum.inr (d, p₁, p₂) := (Finset.mem_filter.mp hj₂).2
          cases hα1 : α j₁ with
          | inl _ => simp [clsOf, hα1] at hc1
          | inr i₁ =>
              cases hα2 : α j₂ with
              | inl _ => simp [clsOf, hα2] at hc2
              | inr i₂ =>
                  have ht : (fIdx j₁).2.2.2 = (fIdx j₂).2.2.2 := congrArg (fun x => x.2.2.2) hfeq
                  dsimp only [fIdx] at ht; rw [hα1, hα2] at ht
                  exact parityEmbed_injective n 0 ht
        have hΩ_card : Ω.card = S_c.card := Finset.card_image_of_injOn hΩ_inj
        have hpt_le : ∀ U : TempCfg L n,
            (∏ j : ZMod (2 * n), factor j (α j) U) ≤
            ∏ idx ∈ Ω, indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε_b U := fun U => by
          rw [← Finset.prod_mul_prod_compl S_c]
          have hc1 : ∏ j ∈ S_cᶜ, factor j (α j) U ≤ 1 :=
            Finset.prod_le_one (fun j _ => hfac_nn j (α j) U) (fun j _ => hfac_le1 j (α j) U)
          calc (∏ j ∈ S_c, factor j (α j) U) * (∏ j ∈ S_cᶜ, factor j (α j) U)
              ≤ (∏ j ∈ S_c, factor j (α j) U) * 1 :=
                mul_le_mul_of_nonneg_left hc1 (Finset.prod_nonneg fun j _ => hfac_nn j (α j) U)
            _ = ∏ j ∈ S_c, factor j (α j) U := mul_one _
            _ = ∏ idx ∈ Ω, indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε_b U := by
                rw [Finset.prod_image hΩ_inj]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hcj : clsOf j = Sum.inr (d, p₁, p₂) := (Finset.mem_filter.mp hj).2
                cases hαj : α j with
                | inl _ => simp [clsOf, hαj] at hcj
                | inr i =>
                    dsimp only [clsOf] at hcj; rw [hαj] at hcj
                    have htc : tempBondToClass (m := m) (eOf i) = (d, p₁, p₂) :=
                      Sum.inr.inj hcj
                    have hcls := classTempBond_tempBondToClass_tempBondToIdx (m := m) (n := n)
                      (parityEmbed n 0 j) (eOf i)
                    rw [htc] at hcls
                    dsimp only [factor, fIdx]; rw [hαj, hcls]
        have hintL : Integrable (fun U : TempCfg L n =>
            (∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) (tempHaar L n) :=
          Integrable.of_bound
            ((Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ => hfac_meas j (α j)).mul
              (measurable_tempGaugeWeight β)).aestronglyMeasurable
            (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Finset.prod_nonneg fun j _ => hfac_nn j (α j) U),
                abs_of_pos (tempGaugeWeight_pos β U)]
              calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
                    mul_le_mul (Finset.prod_le_one (fun j _ => hfac_nn j (α j) U) (fun j _ => hfac_le1 j (α j) U))
                      (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
                _ = _ := one_mul _)
        have hintR : Integrable (fun U : TempCfg L n =>
            (∏ idx ∈ Ω, indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε_b U) *
            tempGaugeWeight L β n U) (tempHaar L n) :=
          Integrable.of_bound
            ((Finset.measurable_prod _ fun idx _ => measurable_indBadTempBond _ _ _).mul
              (measurable_tempGaugeWeight β)).aestronglyMeasurable
            (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (Finset.prod_nonneg fun _ _ => indBadTempBond_nonneg _ _ _ _),
                abs_of_pos (tempGaugeWeight_pos β U)]
              calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
                    mul_le_mul (Finset.prod_le_one (fun _ _ => indBadTempBond_nonneg _ _ _ _) (fun _ _ => indBadTempBond_le_one _ _ _ _))
                      (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
                _ = _ := one_mul _)
        calc tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), factor j (α j) U)
            ≤ tempGaugeExpect L β n (fun U => ∏ idx ∈ Ω,
                indBadTempBond (classTempBond m n d p₁ p₂ idx).1 (classTempBond m n d p₁ p₂ idx).2 ε_b U) :=
              div_le_div_of_nonneg_right
                (integral_mono hintL hintR fun U => mul_le_mul_of_nonneg_right (hpt_le U) (tempGaugeWeight_pos β U).le)
                (tempGaugeZ_pos β).le
          _ ≤ ρ ^ Ω.card := hTemporal d p₁ p₂ Ω
          _ = ρ ^ (S_c.card : ℝ) := by rw [hΩ_card, Real.rpow_natCast]
          _ ≤ ρ ^ (((2 * n : ℕ) : ℝ) / 18) := by
              by_cases h0 : ρ = 0
              · rw [h0, Real.zero_rpow (Nat.cast_ne_zero.mpr hSc_pos.ne'), Real.zero_rpow (by
                  have hpos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) / 18 := by
                    have : 0 < 2 * n := NeZero.pos _; positivity
                  linarith)]
              · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ_nn (Ne.symm h0)) hρ_le1 hcard_ge
          _ = (ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
              rw [← Real.rpow_natCast (ρ ^ _), ← Real.rpow_mul hρ_nn]; congr 1; ring
  -- Sum over all `α : ZMod (2 * n) → I`
  have hint_lhs : Integrable (fun U : TempCfg L n =>
      (∏ j : ZMod (2 * n),
        (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) *
      tempGaugeWeight L β n U) (tempHaar L n) := by
    have hmeas : Measurable (fun U : TempCfg L n =>
        (∏ j : ZMod (2 * n),
          (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
            (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) *
        tempGaugeWeight L β n U) :=
      (Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ =>
        (measurable_const.indicator (measurableSet_badBlockedSlabSet Q₁ ε₁)).comp
          ((measurable_tempSlice (parityEmbed n 0 j)).prodMk (measurable_tempSlice (parityEmbed n 0 j + 1)))).mul
        (measurable_tempGaugeWeight β)
    exact Integrable.of_bound hmeas.aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ j : ZMod (2 * n),
            (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
              (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
            (fun j _ => by
              by_cases h : (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) ∈ badBlockedSlabSet Q₁ ε₁ <;>
                simp [h])
        calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
              mul_le_mul hp1 (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
          _ = _ := one_mul _)
  have hint_term : ∀ α : ZMod (2 * n) → I, Integrable (fun U : TempCfg L n =>
      (∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) (tempHaar L n) := fun α =>
    Integrable.of_bound
      ((Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ => hfac_meas j (α j)).mul
        (measurable_tempGaugeWeight β)).aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun j _ => hfac_nn j (α j) U),
          abs_of_pos (tempGaugeWeight_pos β U)]
        calc _ ≤ 1 * kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) :=
              mul_le_mul (Finset.prod_le_one (fun j _ => hfac_nn j (α j) U) (fun j _ => hfac_le1 j (α j) U))
                (tempGaugeWeight_le β U) (tempGaugeWeight_pos β U).le zero_le_one
          _ = _ := one_mul _)
  have hint_sum : Integrable (fun U : TempCfg L n =>
      (∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) (tempHaar L n) := by
    have hrew : (fun U : TempCfg L n =>
        (∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) =
        fun U => ∑ α : ZMod (2 * n) → I, (∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U := by
      funext U; rw [Finset.sum_mul]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun α _ => hint_term α
  have hI_card : (Fintype.card I : ℝ) ≤ 84 * (Q₁.card : ℝ) := by
    have hnat : Fintype.card I ≤ 84 * Q₁.card := by
      simp only [I, Fintype.card_sum, Fintype.card_fin]
      omega
    have hcast : (Fintype.card I : ℝ) ≤ ((84 * Q₁.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa using hcast
  calc tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n),
          (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
            (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)))
      ≤ tempGaugeExpect L β n (fun U => ∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U) :=
        div_le_div_of_nonneg_right
          (integral_mono hint_lhs hint_sum fun U => mul_le_mul_of_nonneg_right (hprod_le U) (tempGaugeWeight_pos β U).le)
          (tempGaugeZ_pos β).le
    _ = ∑ α : ZMod (2 * n) → I, tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), factor j (α j) U) := by
        unfold tempGaugeExpect
        have hrew : (fun U : TempCfg L n =>
            (∑ α : ZMod (2 * n) → I, ∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U) =
            fun U => ∑ α : ZMod (2 * n) → I, (∏ j : ZMod (2 * n), factor j (α j) U) * tempGaugeWeight L β n U := by
          funext U; rw [Finset.sum_mul]
        rw [hrew, integral_finsetSum Finset.univ (fun α _ => hint_term α), Finset.sum_div]
    _ ≤ ∑ _α : ZMod (2 * n) → I, (ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) :=
        Finset.sum_le_sum fun α _ => hα_le α
    _ = (Fintype.card I : ℝ) ^ (2 * n) * (ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow]
    _ = ((Fintype.card I : ℝ) * ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := (mul_pow _ _ _).symm
    _ ≤ (84 * (Q₁.card : ℝ) * ρ ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
        refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hρ_nn _)) ?_ (2 * n)
        exact mul_le_mul_of_nonneg_right hI_card (Real.rpow_nonneg hρ_nn _)

/-- **18-Class Even-Slab Blocked Chessboard Bound (`tempGaugeExpect_even_blocked_bad_le`):**
    On `L = 2 * (2 * m)` (`L_c = 2 * m`, so `4 ∣ L`), for `β ≥ 1 / 30`, `ε₁ > 0`, and
    `C_chess ^ 12 * β ^ 18 * exp(-β * (ε₁ / 1936)) ≤ 1`:
    `tempGaugeExpect (∏ j : ZMod (2 * n), 1_{badBlockedSlabSet Q₁ ε₁}(U_{2j}, U_{2j+1})) ≤ (blockedChessboardStepRho Q₁.card β ε₁) ^ (2 * n)`. -/
theorem tempGaugeExpect_even_blocked_bad_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q₁ : Finset ((spatialTorus3D (2 * m)).Plaq)) {β ε₁ : ℝ}
    (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (hrho_le1 : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε₁ / 1936)) ≤ 1) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ j : ZMod (2 * n),
          (badBlockedSlabSet Q₁ ε₁).indicator (fun _ => (1 : ℝ))
            (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      blockedChessboardStepRho Q₁.card β ε₁ ^ (2 * n) := by
  have hρ : 0 ≤ C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε₁ / 1936)) := by
    have hβ₀ : 0 ≤ β := by linarith
    have := C_chess_pos
    positivity
  have hε : 0 < ε₁ / 1936 := by positivity
  exact tempGaugeExpect_even_blocked_bad_le_of_class_bounds Q₁ hε₁ hρ hrho_le1
    (fun o p₁ p₂ Ω => tempGaugeExpect_class_subset_le o p₁ p₂ hβ hε Ω)
    (fun d p₁ p₂ Ω => tempGaugeExpect_tempBond_class_subset_le d p₁ p₂ hβ hε Ω)

/-- The common class envelope may be supplied by the normalized
shifted partition on the same finite Wilson cylinder. -/
theorem tempGaugeExpect_even_blocked_bad_le_couplingShift {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q : Finset ((spatialTorus3D (2 * m)).Plaq)) {β ε s C : ℝ}
    (hε : 0 < ε) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hbudget : C * Real.exp (-s * (ε / 1936)) ≤ 1)
    (hRatio :
      (Real.exp (s * (6 * ((((2 * (2 * m))^3 * (4*n)) : ℕ) : ℝ))) *
        tempGaugeZ (2 * (2 * m)) (β - s) n / tempGaugeZ (2 * (2 * m)) β n) ^
        (1 / ((((2 * (2 * m))^3 * n) : ℕ) : ℝ)) ≤ C) :
    tempGaugeExpect (2 * (2 * m)) β n
      (fun U => ∏ j : ZMod (2 * n),
        (badBlockedSlabSet Q ε).indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      (84 * (Q.card : ℝ) * (C * Real.exp (-s * (ε / 1936))) ^ ((1 : ℝ) / 18)) ^ (2 * n) := by
  let L := 2 * (2 * m)
  let R := Real.exp (s * (6 * ((L^3 * (4*n) : ℕ) : ℝ))) *
    tempGaugeZ L (β-s) n / tempGaugeZ L β n
  let V := ((L^3*n : ℕ) : ℝ)
  have hR : 0 ≤ R :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (tempGaugeZ_pos _).le) (tempGaugeZ_pos _).le
  have hNorm (k : ℕ) :
      R ^ ((k : ℝ) / V) * Real.exp (-s * (ε / 1936) * k) ≤
        (C * Real.exp (-s * (ε / 1936))) ^ k := by
    rw [show (k : ℝ) / V = (1 / V) * k by ring, Real.rpow_mul hR, Real.rpow_natCast,
      show -s * (ε / 1936) * (k : ℝ) = (k : ℝ) * (-s * (ε / 1936)) by ring,
      Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hR _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hRatio (Real.exp_pos _).le) k
  exact tempGaugeExpect_even_blocked_bad_le_of_class_bounds Q hε
    (mul_nonneg hC (Real.exp_pos _).le) hbudget
    (fun o p₁ p₂ Ω => (tempGaugeExpect_class_subset_le_couplingShift o p₁ p₂ β
      (ε / 1936) s hs Ω).trans (hNorm Ω.card))
    (fun d p₁ p₂ Ω => (tempGaugeExpect_tempBond_class_subset_le_couplingShift d p₁ p₂ β
      (ε / 1936) s hs Ω).trans (hNorm Ω.card))

#print axioms tempGaugeExpect_even_blocked_bad_le_couplingShift

end TemporalBondChessboardAndUnion

-- ============================================================================
-- Section 4: Headline `j = 1` Blocked Chessboard Dyadic Bound & Budget Audit
-- ============================================================================

section HeadlineBlockedDyadicBound

/-- **Headline Theorem (`blocked_dyadic_increment_bad_le_chessboard`):**
    On the `4m`-site 3D spatial torus (`L = 2 * (2 * m)`, coarse lattice `L_c = 2 * m`, `4 ∣ L`),
    for ANY `β ≥ 1 / 30`, `ε₁ > 0`, coarse plaquette set `Q₁` with
    `C_chess ^ 12 * β ^ 18 * exp(-β * (ε₁ / 1936)) ≤ 1`, and ANY bounded measurable single-slice
    observable `f` (NO eigenfunction hypothesis, NO `ψ₀` lower/upper bounds, NO `r₀`):
    ```
    ∫ U in B₁_path, (liftSlice0 1 f U - μ₂[liftSlice0 1 f | slabSigma 1 (2 * m) 1] U) ^ 2 ∂μ₂
      ≤ blockedChessboardRho Q₁.card β ε₁ * centeredVar (groundStateMeasure E) f + doobDissip E 1 f
    ```
    where `B₁_path = {U | (U 0, U 1) ∈ badBlockedSlabSet Q₁ ε₁}` and `μ₂ = slabPathMeasure E 1`. -/
theorem blocked_dyadic_increment_bad_le_chessboard {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] {β ε₁ : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q₁ : Finset ((spatialTorus3D (2 * m)).Plaq))
    (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (hrho_le1 : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε₁ / 1936)) ≤ 1)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) :
    let B₁_path : Set (Fin 2 → SpatialConfig (spatialTorus3D (2 * (2 * m)))) :=
      {U | (U 0, U 1) ∈ badBlockedSlabSet Q₁ ε₁}
    ∫ U in B₁_path, (liftSlice0 1 f U -
        (slabPathMeasure E 1)[fun V => liftSlice0 1 f V | slabSigma 1 (2 * m) 1] U) ^ 2
        ∂(slabPathMeasure E 1) ≤
      blockedChessboardRho Q₁.card β ε₁ * centeredVar (groundStateMeasure E) (fun U => f U) +
        doobDissip E 1 f := by
  intro B₁_path
  have hβ_nn : 0 ≤ β := by linarith
  have hstep1 := dyadic_increment_j1_setIntegral_le E
    (measurableSet_badBlockedSlabPath_slabSigma Q₁ ε₁) f
  have hstep2 := twoSlice_opK_trace_limit_le E
    (blockedChessboardStepRho_nonneg Q₁.card hβ_nn ε₁)
    (badBlockedSlabSet Q₁ ε₁)
    (measurableSet_badBlockedSlabSet Q₁ ε₁)
    (badBlockedSlabSet_swap Q₁ ε₁)
    (fun n _ _ => tempGaugeExpect_even_blocked_bad_le (m := m) (n := n) Q₁ hβ hε₁ hrho_le1)
    f
  exact hstep1.trans hstep2

/-- The bad event of the literal factor-two polar map has a probability bound
under the stationary path law, obtained from the bare plaquette chessboard
estimate and the same Haar transfer normalization. -/
theorem blocked_bad_probability_le_chessboard {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] {β ε : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * m)).Plaq))
    (hβ : 1 / 30 ≤ β) (hε : 0 < ε)
    (hBudget : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε / 1936)) ≤ 1) :
    (slabPathMeasure E 1).real {U | (U 0, U 1) ∈ badBlockedSlabSet Q ε} ≤
      blockedChessboardRho Q.card β ε := by
  exact twoSlice_event_probability_le E (blockedChessboardStepRho_nonneg Q.card (by linarith) ε)
    (badBlockedSlabSet Q ε) (measurableSet_badBlockedSlabSet Q ε)
    (badBlockedSlabSet_swap Q ε)
    (fun n _ _ => tempGaugeExpect_even_blocked_bad_le (m := m) (n := n) Q hβ hε hBudget)

/-- A threshold of order log(β)/β still makes the blocked chessboard budget
polynomially small, with arbitrary prescribed exponent. -/
theorem blockedChessboard_log_threshold (q : ℕ) {β p : ℝ}
    (hβ : 1 < β) (hC : C_chess ≤ β) (hp : 0 ≤ p) :
    let ε := 1936 * (30 + 36 * p) * Real.log β / β
    0 < ε ∧ C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε / 1936)) ≤ 1 ∧
      blockedChessboardRho q β ε ≤ Real.sqrt (84 * (q : ℝ)) * β ^ (-p) := by
  intro ε
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hε : 0 < ε := by
    dsimp [ε]
    positivity [Real.log_pos hβ]
  have hExp : -β * (ε / 1936) = Real.log β * (-(30 + 36 * p)) := by
    dsimp [ε]
    field_simp
  let a := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε / 1936))
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ β ^ (-(36 * p)) := by
    dsimp [a]
    rw [hExp, ← Real.rpow_def_of_pos hβ₀]
    calc
      _ ≤ β ^ (12 : ℕ) * β ^ (18 : ℝ) * β ^ (-(30 + 36 * p)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ C_chess_pos.le hC 12)
            (Real.rpow_nonneg hβ₀.le _)) (Real.rpow_nonneg hβ₀.le _)
      _ = β ^ (-(36 * p)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hβ₀, ← Real.rpow_add hβ₀]
        congr 1
        push_cast
        ring
  have ha₁ : a ≤ 1 := ha.trans (Real.rpow_le_one_of_one_le_of_nonpos hβ.le (by linarith))
  have hRoot : a ^ ((1 : ℝ) / 18) ≤ β ^ (-2 * p) := by
    calc
      _ ≤ (β ^ (-(36 * p))) ^ ((1 : ℝ) / 18) :=
        Real.rpow_le_rpow ha₀ ha (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hβ₀.le]; congr 1; ring
  refine ⟨hε, ha₁, ?_⟩
  change Real.sqrt (84 * (q : ℝ) * a ^ ((1 : ℝ) / 18)) ≤ _
  calc
    _ ≤ Real.sqrt (84 * (q : ℝ) * β ^ (-2 * p)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hRoot (by positivity))
    _ = _ := by
      have hSqrt : Real.sqrt (β ^ (-2 * p)) = β ^ (-p) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβ₀.le]
        congr 1
        ring
      rw [Real.sqrt_mul (by positivity : 0 ≤ 84 * (q : ℝ)), hSqrt]

/-- On any fixed collection of tagged coarse plaquettes, the stationary Wilson
probability of exceeding a shrinking defect threshold is polynomially small
in the inverse coupling, with constants independent of the ambient torus. -/
theorem blocked_bad_probability_log_threshold {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] {β p : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * m)).Plaq))
    (hβ : 1 < β) (hC : C_chess ≤ β) (hp : 0 ≤ p) :
    let ε := 1936 * (30 + 36 * p) * Real.log β / β
    (slabPathMeasure E 1).real {U | (U 0, U 1) ∈ badBlockedSlabSet Q ε} ≤
      Real.sqrt (84 * (Q.card : ℝ)) * β ^ (-p) := by
  intro ε
  obtain ⟨hε, hBudget, hRho⟩ := blockedChessboard_log_threshold Q.card hβ hC hp
  exact (blocked_bad_probability_le_chessboard E Q (by linarith) hε hBudget).trans hRho

/-- The shrinking threshold can also be used in the actual weighted dyadic
estimate. The dissipation term survives, so the probability bound is never
used to infer small mass for an arbitrary test density. -/
theorem blocked_dyadic_increment_bad_le_log_threshold {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] {β p : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * m)).Plaq))
    (hβ : 1 < β) (hC : C_chess ≤ β) (hp : 0 ≤ p)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) :
    let ε := 1936 * (30 + 36 * p) * Real.log β / β
    let B : Set (Fin 2 → SpatialConfig (spatialTorus3D (2 * (2 * m)))) :=
      {U | (U 0, U 1) ∈ badBlockedSlabSet Q ε}
    ∫ U in B, (liftSlice0 1 f U -
        (slabPathMeasure E 1)[fun V => liftSlice0 1 f V | slabSigma 1 (2 * m) 1] U) ^ 2
        ∂(slabPathMeasure E 1) ≤
      (Real.sqrt (84 * (Q.card : ℝ)) * β ^ (-p)) *
        centeredVar (groundStateMeasure E) (fun U => f U) + doobDissip E 1 f := by
  intro ε B
  obtain ⟨hε, hBudget, hRho⟩ := blockedChessboard_log_threshold Q.card hβ hC hp
  have hVar : 0 ≤ centeredVar (groundStateMeasure E) (fun U => f U) :=
    integral_nonneg fun _ => sq_nonneg _
  exact (blocked_dyadic_increment_bad_le_chessboard E Q (by linarith) hε hBudget f).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hRho hVar) _)

/-- **Explicit Budget Audit Lemma (`blockedChessboardRho_budget_lt_one`):**
    For any fixed `q1Card : ℕ`, `ε₁ > 0`, and `C_term ≥ 0`, there exists an explicit threshold
    `β₀` (depending ONLY on `q1Card, ε₁, C_term` — completely independent of lattice size `L`!)
    such that for all `β ≥ β₀`:
    `C_chess ^ 12 * β ^ 18 * exp(-β * (ε₁ / 1936)) ≤ 1` AND
    `(1 + 2 * C_term) * blockedChessboardRho q1Card β ε₁ < 1`. -/
theorem blockedChessboardRho_budget_lt_one (q1Card : ℕ) {ε₁ C_term : ℝ}
    (hε₁ : 0 < ε₁) (hC_term : 0 ≤ C_term) :
    ∃ β₀ : ℝ, 1 / 30 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * (ε₁ / 1936)) ≤ 1 ∧
      (1 + 2 * C_term) * blockedChessboardRho q1Card β ε₁ < 1 := by
  -- Use elementary bound `exp(x) ≥ x^19 / 19!` (`Real.pow_div_factorial_le_exp`) for `x = β * (ε₁ / 1936) > 0`:
  -- `β^18 * exp(-x) ≤ 19! / (β * (ε₁ / 1936)^19) → 0` as `β → ∞`!
  let c₀ : ℝ := ε₁ / 1936
  have hc₀ : 0 < c₀ := by positivity
  let M_fac : ℝ := C_chess ^ 12 * ((Nat.factorial 19 : ℝ) / c₀ ^ 19)
  have hM_pos : 0 < M_fac := by have := C_chess_pos; positivity
  let K : ℝ := (1 + 2 * C_term) ^ 2 * (84 * (q1Card : ℝ) + 1)
  have hK_pos : 0 < K := by positivity
  let β₀ : ℝ := max (1 / 30) (max M_fac (M_fac * (2 * K) ^ 18))
  refine ⟨β₀, le_max_left _ _, fun β hβ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 30) ((le_max_left _ _).trans hβ)
  have hβ_M : M_fac ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ_K : M_fac * (2 * K) ^ 18 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  -- Key elementary inequality: `C_chess^12 * β^18 * exp(-β * c₀) ≤ M_fac / β`
  have hexp_ge : (β * c₀) ^ 19 / (Nat.factorial 19 : ℝ) ≤ Real.exp (β * c₀) :=
    Real.pow_div_factorial_le_exp (β * c₀) (mul_nonneg hβ_pos.le hc₀.le) 19
  have hbase_le : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀) ≤ M_fac / β := by
    have h18 : β ^ (18 : ℝ) = β ^ (18 : ℕ) := Real.rpow_natCast β 18
    rw [h18, neg_mul, Real.exp_neg]
    have hexp_inv : (Real.exp (β * c₀))⁻¹ ≤ (Nat.factorial 19 : ℝ) / (β * c₀) ^ 19 := by
      rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos (mul_pos hβ_pos hc₀) 19), one_mul]
      have hfac_pos : (0 : ℝ) < (Nat.factorial 19 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 19)
      have hmul := (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith [hmul]
    calc C_chess ^ 12 * β ^ 18 * (Real.exp (β * c₀))⁻¹
        ≤ C_chess ^ 12 * β ^ 18 * ((Nat.factorial 19 : ℝ) / (β * c₀) ^ 19) :=
          mul_le_mul_of_nonneg_left hexp_inv (by have := C_chess_pos; positivity)
      _ = M_fac / β := by
          dsimp only [M_fac]
          rw [mul_pow]
          have hβne : β ≠ 0 := hβ_pos.ne'
          have hcne : c₀ ≠ 0 := hc₀.ne'
          field_simp [hβne, hcne]
  have hrho_le1 : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀) ≤ 1 :=
    hbase_le.trans ((div_le_one hβ_pos).mpr hβ_M)
  refine ⟨hrho_le1, ?_⟩
  -- Show `(1 + 2 * C_term) ^ 2 * blockedChessboardStepRho q1Card β ε₁ < 1`
  have hrpow_le : (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀)) ^ ((1 : ℝ) / 18) ≤
      (2 * K)⁻¹ := by
    have h1 : M_fac / β ≤ ((2 * K)⁻¹) ^ (18 : ℕ) := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ hβ_pos (pow_pos (by positivity : (0 : ℝ) < 2 * K) 18), one_mul]
      exact hβ_K
    have h2 : C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀) ≤ ((2 * K)⁻¹) ^ (18 : ℕ) :=
      hbase_le.trans h1
    have hnn : 0 ≤ C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀) := by
      have := C_chess_pos; positivity
    calc (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀)) ^ ((1 : ℝ) / 18)
        ≤ (((2 * K)⁻¹) ^ (18 : ℕ)) ^ ((1 : ℝ) / 18) :=
          Real.rpow_le_rpow hnn h2 (by norm_num)
      _ = (2 * K)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hstep_lt : (1 + 2 * C_term) ^ 2 * blockedChessboardStepRho q1Card β ε₁ < 1 := by
    unfold blockedChessboardStepRho
    have hq_lt : (1 + 2 * C_term) ^ 2 * (84 * (q1Card : ℝ)) < K := by
      dsimp only [K]
      have hpos1 : 0 < (1 + 2 * C_term) ^ 2 := by positivity
      nlinarith
    calc (1 + 2 * C_term) ^ 2 * (84 * (q1Card : ℝ) *
            (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀)) ^ ((1 : ℝ) / 18))
        = ((1 + 2 * C_term) ^ 2 * (84 * (q1Card : ℝ))) *
            (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * c₀)) ^ ((1 : ℝ) / 18) := by ring
      _ ≤ K * (2 * K)⁻¹ := by
          have hnn1 : 0 ≤ (1 + 2 * C_term) ^ 2 * (84 * (q1Card : ℝ)) := by positivity
          exact mul_le_mul hq_lt.le hrpow_le (Real.rpow_nonneg (by have := C_chess_pos; positivity) _) hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']
      _ < 1 := by norm_num
  unfold blockedChessboardRho
  have hnn_lhs : 0 ≤ (1 + 2 * C_term) * Real.sqrt (blockedChessboardStepRho q1Card β ε₁) := by
    have := blockedChessboardStepRho_nonneg q1Card hβ_pos.le ε₁; positivity
  have hsq_lt : ((1 + 2 * C_term) * Real.sqrt (blockedChessboardStepRho q1Card β ε₁)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (blockedChessboardStepRho_nonneg q1Card hβ_pos.le ε₁), one_pow]
    exact hstep_lt
  nlinarith

end HeadlineBlockedDyadicBound

end

end MathIR.YM.SU2BlockedChessboardDyadicLink

-- Kernel axiom verification on every headline theorem
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.dyadic_increment_setIntegral_le_of_coarse_meas
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.slabBlockStep_swap
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.twoSlice_opK_trace_limit_le
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.su2MatPolarProj_ball_convex
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.coarse_defect_forces_bare_defect
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.coarse_defect_le_sum_bare_defects
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.tempGaugeExpect_tempBond_class_subset_le
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.tempGaugeExpect_even_blocked_bad_le
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.blocked_dyadic_increment_bad_le_chessboard
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.blockedChessboardRho_budget_lt_one

#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.blocked_bad_probability_log_threshold
#print axioms MathIR.YM.SU2BlockedChessboardDyadicLink.blocked_dyadic_increment_bad_le_log_threshold
