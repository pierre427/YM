/-
  MathIR/YM/SU2LocalAdditiveBlockAbsorptionBridge.lean
  ----------------------------------------------------
  P0 Local Additive Per-Cell Exit-Assisted Block Absorption Bridge (2026-12-02, Lean 4.32.0):
  Gives conditional volume-uniform assembly via block-by-block conditional-variance
  telescoping and a supplied per-cell exit-assisted comparison
  (Zero `L^{3/2}`, Zero `κ_bad⁻¹`, Explicit `L`-Independent Chessboard Threshold `β₀(q_cell, ε₁)`),
  Exact 3D Torus Bounded-Overlap Collar Counting (`(2 * R + 1) ^ 3`), and Direct Multiscale Wiring
  into `SU2MultiscaleEigenDyadicCompressionBridge.wilson_multiscale_dyadic_to_coarse_gap_closure`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `native_decide`, zero `implemented_by`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Exact Block-by-Block Conditional-Variance Telescoping (Zero `N`-Factor):**
     - `increasing_condExp_pythagoras`: for any finite measure `μ`, any increasing filtration
       `m : Fin (N + 1) → MeasurableSpace Ω` (`m c.castSucc ≤ m c.succ ≤ mΩ`), and `MemLp f 2 μ`:
       `∫ (μ[f | m (Fin.last N)] - μ[f | m 0])² dμ = ∑ c : Fin N, ∫ (μ[f | m c.succ] - μ[f | m c.castSucc])² dμ`.
     - `wilson_increasing_condExp_pythagoras`: direct instantiation on `groundStateMeasure E`.
  2. **Section 2 — Per-Cell Good/Bad Local Exit-Assisted Absorption & Chessboard Discharge:**
     - `local_additive_block_absorption`: if each cell increment satisfies
       `V_c(f) ≤ (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_c c`
       and `∑ c, E_c c ≤ M_ov * E_global`, then
       `∫ (μ[f | m (Fin.last N)] - μ[f | m 0])² dμ ≤ M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_global`
       — strictly independent of `N` and `L` (zero `L^{3/2}` volume blowup, zero `κ_bad⁻¹`).
     - `chessboardThresholdBeta q_cell ε₁`: explicit `L`-independent threshold
       `max (1 / 30) ((576 * q_cell * C_chess / ε₁²)²)` proved to guarantee
       `chessboardRho1 q_cell β ε₁ ≤ 1 / 2` (`chessboardRho1_le_half_of_ge_threshold`).
     - **`local_additive_block_absorption_chessboard`**: proves the tagged bare-slice
       killed-operator contraction `l2NormSq π (killedDoobP E (badSliceSet (Q c) ε₁) _ h) ≤ (chessboardRho1 q_cell β ε₁)² * l2NormSq π h`
       on `spatialTorus3D (2 * (2 * m_lat))` via `killedDoobP_l2NormSq_le_chessboard` for any
       fixed `q_cell` (`0 < (Q c).card ≤ q_cell`) and `β ≥ chessboardThresholdBeta q_cell ε₁`.
       The increment estimate with constant `M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4)`
       still uses the per-cell comparison and energy-overlap hypotheses.
  3. **Section 3 — Exact Bounded-Overlap Geometry on 3D Coarse Torus & Multiscale Wiring:**
     - `bounded_overlap_edge_sum_le`: exact double-counting bound
       `∑ c, ∑ e ∈ collar c, E_edge e ≤ M_ov * ∑ e, E_edge e` whenever each edge lies in at most
       `M_ov` collars.
     - `torus3D_box_overlap_card_le`: on the 3D coarse torus `Fin L_c × Fin L_c × Fin L_c`,
       every site belongs to at most `(2 * R + 1) ^ 3` periodic radius-`R` boxes (independent of `L_c`).
     - **`local_additive_multiscale_closure`**: wires the volume-uniform per-scale local additive
       block absorption into `wilson_multiscale_dyadic_to_coarse_gap_closure`. This conditional
       inequality for bounded transfer eigenfunctions uses the stated per-cell, overlap and
       terminal estimates.

  classification: derived_lemma (block-by-block conditional-variance telescoping, local additive
    per-cell exit-assisted absorption with unconditional chessboard killed-gap discharge,
    3D torus bounded-overlap collar counting, and multiscale spectral-gap wiring).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the good-cell local Poincaré constant `κ_good` on the nonlinear 4D `SU(2)`
    Wilson measure or the per-cell local Dirichlet energy comparison `E_c` vs. global
    `doobDissip E (2 ^ j) f` across coupled blocks.
  - Does NOT derive the running effective action `S_eff^(j)(β_j)` / asymptotic freedom coupling
    flow for `j ≥ 2` or tensorize exit-assisted absorption on coupled coarse measures `μ^(j)`.
  - Does NOT prove the non-Abelian terminal coarse spectral gap `C_term = O(1)` on `V_terminal`
    (which is where 4D `SU(2)` separates from gapless 4D `U(1)`).
  - Does NOT construct the continuum 4D `SU(2)` Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge
import MathIR.YM.SU2UnitaryTraceChessboardEscapeBridge
import MathIR.YM.SU2ExitAssistedPoincareAndSlabHGRBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2DoobMultiStepLyapunovKilled
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR

namespace MathIR.YM.SU2LocalAdditiveBlockAbsorption

noncomputable section

-- ============================================================================
-- Section 1: Exact Block-by-Block Conditional-Variance Telescoping (Zero `N`-Factor)
-- ============================================================================

section BlockTelescoping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Three-level orthogonal Pythagoras for an increasing triple `m₀ ≤ m₁ ≤ m₂ ≤ mΩ`:
    `∫ (μ[f | m₂] - μ[f | m₀])² dμ = ∫ (μ[f | m₂] - μ[f | m₁])² dμ + ∫ (μ[f | m₁] - μ[f | m₀])² dμ`. -/
lemma threeLevel_condExp_pythagoras {μ : Measure Ω} [IsFiniteMeasure μ]
    {m₀ m₁ m₂ : MeasurableSpace Ω} (h01 : m₀ ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (μ[f | m₂] ω - μ[f | m₀] ω) ^ 2 ∂μ =
      (∫ ω, (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 ∂μ) +
        ∫ ω, (μ[f | m₁] ω - μ[f | m₀] ω) ^ 2 ∂μ := by
  have hP0 : MemLp (μ[f | m₀]) 2 μ := hf.condExp one_le_two
  have hP1 : MemLp (μ[f | m₁]) 2 μ := hf.condExp one_le_two
  have hP2 : MemLp (μ[f | m₂]) 2 μ := hf.condExp one_le_two
  have h21 : MemLp (fun ω => μ[f | m₂] ω - μ[f | m₁] ω) 2 μ := hP2.sub hP1
  have h10 : MemLp (fun ω => μ[f | m₁] ω - μ[f | m₀] ω) 2 μ := hP1.sub hP0
  have h10_sm : StronglyMeasurable[m₁] (fun ω => μ[f | m₁] ω - μ[f | m₀] ω) :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono h01)
  have hortho : ∫ ω, (μ[f | m₂] ω - μ[f | m₁] ω) * (μ[f | m₁] ω - μ[f | m₀] ω) ∂μ = 0 :=
    integral_condExp_diff_mul_eq_zero h12 h2 hf h10 h10_sm
  have hsq21 : Integrable (fun ω => (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2) μ := h21.integrable_sq
  have hsq10 : Integrable (fun ω => (μ[f | m₁] ω - μ[f | m₀] ω) ^ 2) μ := h10.integrable_sq
  have hcross : Integrable (fun ω => 2 * ((μ[f | m₂] ω - μ[f | m₁] ω) * (μ[f | m₁] ω - μ[f | m₀] ω))) μ :=
    (h21.integrable_mul h10).const_mul 2
  have hsum_int : Integrable (fun ω => (μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 + (μ[f | m₁] ω - μ[f | m₀] ω) ^ 2) μ :=
    hsq21.add hsq10
  have hexp : (fun ω => (μ[f | m₂] ω - μ[f | m₀] ω) ^ 2) =
      fun ω => ((μ[f | m₂] ω - μ[f | m₁] ω) ^ 2 + (μ[f | m₁] ω - μ[f | m₀] ω) ^ 2) +
        2 * ((μ[f | m₂] ω - μ[f | m₁] ω) * (μ[f | m₁] ω - μ[f | m₀] ω)) := by
    ext ω; ring
  rw [hexp, integral_add hsum_int hcross, integral_add hsq21 hsq10,
    integral_const_mul, hortho, mul_zero, add_zero]

/-- **HEADLINE THEOREM 1 — Exact Block-by-Block Conditional-Variance Telescoping (Zero `N`-Factor):**
    For any finite measure `μ`, any increasing filtration `m : Fin (N + 1) → MeasurableSpace Ω`
    (`m c.castSucc ≤ m c.succ` and `∀ i, m i ≤ mΩ`), and any `f ∈ L²(μ)`:
    ```
    ∫ (μ[f | m (Fin.last N)] - μ[f | m 0])² dμ =
      ∑ c : Fin N, ∫ (μ[f | m c.succ] - μ[f | m c.castSucc])² dμ
    ``` -/
theorem increasing_condExp_pythagoras {μ : Measure Ω} [IsFiniteMeasure μ] :
    ∀ {N : ℕ} (m : Fin (N + 1) → MeasurableSpace Ω)
      (_hm_le : ∀ i, m i ≤ mΩ)
      (_hm_mono : ∀ c : Fin N, m c.castSucc ≤ m c.succ)
      {f : Ω → ℝ} (_hf : MemLp f 2 μ),
      ∫ ω, (μ[f | m (Fin.last N)] ω - μ[f | m 0] ω) ^ 2 ∂μ =
        ∑ c : Fin N, ∫ ω, (μ[f | m c.succ] ω - μ[f | m c.castSucc] ω) ^ 2 ∂μ
  | 0, m, _, _, _, _ => by
      simp
  | N + 1, m, hm_le, hm_mono, f, hf => by
      let m' : Fin (N + 1) → MeasurableSpace Ω := fun i => m i.castSucc
      have hm'_le : ∀ i, m' i ≤ mΩ := fun i => hm_le i.castSucc
      have hm'_mono : ∀ c : Fin N, m' c.castSucc ≤ m' c.succ := fun c => hm_mono c.castSucc
      have hih := increasing_condExp_pythagoras (μ := μ) m' hm'_le hm'_mono hf
      -- Monotonicity from `m 0` to `m (Fin.last N).castSucc`
      have h0_to_N : m 0 ≤ m (Fin.last N).castSucc := by
        have hstep : ∀ k : ℕ, (hk : k ≤ N) → m 0 ≤ m ⟨k, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; exact le_rfl
          | succ k ih =>
              intro hk
              exact (ih (by omega)).trans (hm_mono ⟨k, by omega⟩)
        exact hstep N (le_refl N)
      have hlast_step : m (Fin.last N).castSucc ≤ m (Fin.last (N + 1)) :=
        hm_mono (Fin.last N)
      have h3 := threeLevel_condExp_pythagoras (μ := μ) h0_to_N hlast_step (hm_le (Fin.last (N + 1))) hf
      have h0_eq : m' 0 = m 0 := rfl
      have hN_eq : m' (Fin.last N) = m (Fin.last N).castSucc := rfl
      rw [h3, ← hN_eq, ← h0_eq, hih, Fin.sum_univ_castSucc]
      simp only [m', Fin.succ_castSucc, Fin.succ_last]
      rw [add_comm]

/-- Direct instantiation of block-by-block conditional-variance telescoping on the actual
    stationary 4D `SU(2)` Wilson vacuum law `groundStateMeasure E`. -/
theorem wilson_increasing_condExp_pythagoras {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) {N : ℕ}
    (m : Fin (N + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_mono : ∀ c : Fin N, m c.castSucc ≤ m c.succ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last N)] U -
        (groundStateMeasure E)[fun V => f V | m 0] U) ^ 2 ∂(groundStateMeasure E) =
      ∑ c : Fin N,
        ∫ U, ((groundStateMeasure E)[fun V => f V | m c.succ] U -
          (groundStateMeasure E)[fun V => f V | m c.castSucc] U) ^ 2 ∂(groundStateMeasure E) :=
  increasing_condExp_pythagoras (μ := groundStateMeasure E) m hm_le hm_mono
    (memLp_boundedObs (μ := groundStateMeasure E) f)

end BlockTelescoping

-- ============================================================================
-- Section 2: Per-Cell Local Exit-Assisted Absorption & Unconditional Chessboard
-- ============================================================================

section LocalAdditiveAbsorption

/-- **HEADLINE THEOREM 2A — Local Additive Block Absorption (Zero `N`, Zero `L^{3/2}`, Zero `κ_bad⁻¹`):**
    If an increasing cell-by-cell filtration `m : Fin (N + 1) → MeasurableSpace Ω` satisfies
    the uniform per-cell exit-assisted bound
    `∫ (μ[f | m c.succ] - μ[f | m c.castSucc])² dμ ≤ C_cell * E_c c`
    with `C_cell = κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)`
    and bounded overlap `∑ c : Fin N, E_c c ≤ M_ov * E_global`, then:
    ```
    ∫ (μ[f | m (Fin.last N)] - μ[f | m 0])² dμ ≤
      M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_global
    ```
    **Strictly independent of the number of cells `N` and spatial volume `L³`!** -/
theorem local_additive_block_absorption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] {N : ℕ}
    (m : Fin (N + 1) → MeasurableSpace Ω)
    (hm_le : ∀ i, m i ≤ mΩ)
    (hm_mono : ∀ c : Fin N, m c.castSucc ≤ m c.succ)
    {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (E_c : Fin N → ℝ) {M_ov E_global κ_good_inv ρ_cell p_enter : ℝ}
    (hκ0 : 0 ≤ κ_good_inv) (hρ1 : ρ_cell < 1) (hp0 : 0 ≤ p_enter)
    (hcell : ∀ c : Fin N,
      ∫ ω, (μ[f | m c.succ] ω - μ[f | m c.castSucc] ω) ^ 2 ∂μ ≤
        (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_c c)
    (hov : ∑ c : Fin N, E_c c ≤ M_ov * E_global) :
    ∫ ω, (μ[f | m (Fin.last N)] ω - μ[f | m 0] ω) ^ 2 ∂μ ≤
      M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_global := by
  have h1mρ : 0 < 1 - ρ_cell := by linarith
  have hC_nn : 0 ≤ κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell) := by
    positivity
  rw [increasing_condExp_pythagoras (μ := μ) m hm_le hm_mono hf]
  calc ∑ c : Fin N, ∫ ω, (μ[f | m c.succ] ω - μ[f | m c.castSucc] ω) ^ 2 ∂μ
      ≤ ∑ c : Fin N, (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_c c :=
          Finset.sum_le_sum fun c _ => hcell c
    _ = (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * ∑ c : Fin N, E_c c :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * (M_ov * E_global) :=
          mul_le_mul_of_nonneg_left hov hC_nn
    _ = M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - ρ_cell)) + 2 / (1 - ρ_cell)) * E_global := by
          ring

/-- Monotonicity of `chessboardRho1` in the plaquette count `q`. -/
lemma chessboardRho1_mono_card {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {β ε₁ : ℝ} (hβ : 0 < β) :
    chessboardRho1 q₁ β ε₁ ≤ chessboardRho1 q₂ β ε₁ := by
  unfold chessboardRho1
  have hcast : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
  have hCpos : 0 < C_chess := C_chess_pos
  have hrest : 0 ≤ C_chess * β ^ (3 / 2 : ℝ) * Real.exp (-β * ε₁ / 12) := by positivity
  nlinarith

/-- Explicit `L`-independent coupling threshold `β₀(q_cell, ε₁)` guaranteeing
    `chessboardRho1 q_cell β ε₁ ≤ 1 / 2` for every `β ≥ β₀(q_cell, ε₁)`:
    `chessboardThresholdBeta q_cell ε₁ := max (1 / 30) ((576 * q_cell * C_chess / ε₁²)²)`. -/
def chessboardThresholdBeta (q_cell : ℕ) (ε₁ : ℝ) : ℝ :=
  max (1 / 30 : ℝ) ((576 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) ^ 2)

lemma chessboardThresholdBeta_ge (q_cell : ℕ) (ε₁ : ℝ) :
    (1 / 30 : ℝ) ≤ chessboardThresholdBeta q_cell ε₁ :=
  le_max_left _ _

/-- Elementary quadratic exponential lower bound: for `x ≥ 0`, `x² / 2 ≤ Real.exp x`. -/
private lemma half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-- **Explicit `L`-Independent Chessboard Half-Contraction Bound:**
    For any fixed single-cell plaquette count `q_cell : ℕ`, `ε₁ > 0`, and
    `β ≥ chessboardThresholdBeta q_cell ε₁`:
    `chessboardRho1 q_cell β ε₁ ≤ 1 / 2` (hence `1 - chessboardRho1 q_cell β ε₁ ≥ 1 / 2`). -/
theorem chessboardRho1_le_half_of_ge_threshold (q_cell : ℕ) {ε₁ β : ℝ}
    (hε₁ : 0 < ε₁) (hβ : chessboardThresholdBeta q_cell ε₁ ≤ β) :
    chessboardRho1 q_cell β ε₁ ≤ 1 / 2 := by
  have hβ_ge_30 : (1 / 30 : ℝ) ≤ β := (chessboardThresholdBeta_ge q_cell ε₁).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hβ_sq_ge : (576 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) ^ 2 ≤ β :=
    (le_max_right _ _).trans hβ
  have hCpos : 0 < C_chess := C_chess_pos
  have hsqrt_ge : 576 * (q_cell : ℝ) * C_chess / ε₁ ^ 2 ≤ Real.sqrt β := by
    have hnn : 0 ≤ 576 * (q_cell : ℝ) * C_chess / ε₁ ^ 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hβ_sq_ge
  have hx_nn : 0 ≤ β * ε₁ / 12 := by positivity
  have hexp_ge : (β * ε₁ / 12) ^ 2 / 2 ≤ Real.exp (β * ε₁ / 12) := half_sq_le_exp hx_nn
  have hexp_pos : 0 < Real.exp (β * ε₁ / 12) := Real.exp_pos _
  have hinv_le : Real.exp (-β * ε₁ / 12) ≤ 288 / (β ^ 2 * ε₁ ^ 2) := by
    have hneg : Real.exp (-β * ε₁ / 12) = (Real.exp (β * ε₁ / 12))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    have hden_pos : 0 < (β * ε₁ / 12) ^ 2 / 2 := by positivity
    have hle1 : (Real.exp (β * ε₁ / 12))⁻¹ ≤ ((β * ε₁ / 12) ^ 2 / 2)⁻¹ :=
      (inv_le_inv₀ hexp_pos hden_pos).mpr hexp_ge
    have hrew : ((β * ε₁ / 12) ^ 2 / 2)⁻¹ = 288 / (β ^ 2 * ε₁ ^ 2) := by
      field_simp [hβ_pos.ne', hε₁.ne']
      ring
    linarith
  have hpow_eq : β ^ (3 / 2 : ℝ) / β ^ 2 = 1 / Real.sqrt β := by
    have h32 : β ^ (3 / 2 : ℝ) = β * Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      have hadd : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [hadd, Real.rpow_add hβ_pos, Real.rpow_one]
    have hsq : β ^ 2 = β * (Real.sqrt β * Real.sqrt β) := by
      rw [Real.mul_self_sqrt hβ_pos.le]; ring
    rw [h32, hsq]
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    field_simp [hβ_pos.ne', hsqrt_pos.ne']
  unfold chessboardRho1
  have hqC_nn : 0 ≤ (q_cell : ℝ) * C_chess * β ^ (3 / 2 : ℝ) := by positivity
  have hstep1 : (q_cell : ℝ) * C_chess * β ^ (3 / 2 : ℝ) * Real.exp (-β * ε₁ / 12) ≤
      (q_cell : ℝ) * C_chess * β ^ (3 / 2 : ℝ) * (288 / (β ^ 2 * ε₁ ^ 2)) :=
    mul_le_mul_of_nonneg_left hinv_le hqC_nn
  have hstep2 : (q_cell : ℝ) * C_chess * β ^ (3 / 2 : ℝ) * (288 / (β ^ 2 * ε₁ ^ 2)) =
      (288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) / Real.sqrt β := by
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
    calc (q_cell : ℝ) * C_chess * β ^ (3 / 2 : ℝ) * (288 / (β ^ 2 * ε₁ ^ 2))
        = (288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) * (β ^ (3 / 2 : ℝ) / β ^ 2) := by
            field_simp [hβ_pos.ne', hε₁.ne']
      _ = (288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) * (1 / Real.sqrt β) := by rw [hpow_eq]
      _ = (288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) / Real.sqrt β := by ring
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hstep3 : (288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) / Real.sqrt β ≤ 1 / 2 := by
    rw [div_le_iff₀ hsqrt_pos]
    have : 288 * (q_cell : ℝ) * C_chess / ε₁ ^ 2 =
        (1 / 2 : ℝ) * (576 * (q_cell : ℝ) * C_chess / ε₁ ^ 2) := by ring
    linarith
  linarith

/-- **HEADLINE THEOREM 2B — Unconditional Chessboard Instantiation of Local Additive Block
    Absorption on Actual 4D `SU(2)` Wilson (`L = 4m`, Zero `L^{3/2}`, Zero `κ_bad⁻¹`):**
    For any `L = 4 * m_lat`, fixed single-cell plaquette budget `q_cell`, `ε₁ > 0`, and
    `β ≥ chessboardThresholdBeta q_cell ε₁` (strictly independent of `L` and `N`):
    1. **Unconditionally discharges** every cell `c`'s killed-operator contraction
       `l2NormSq π (killedDoobP E (badSliceSet (Q c) ε₁) _ h) ≤ (1 / 2)² * l2NormSq π h`
       via `SU2UnitaryTraceChessboardEscape.killedDoobP_l2NormSq_le_chessboard`.
    2. Given per-cell exit-assisted bounds at `ρ_cell = chessboardRho1 q_cell β ε₁` and bounded
       overlap `∑ c, E_c c ≤ M_ov * E_global`, concludes the `L`-independent, `N`-independent bound:
       ```
       ∫ (π[f | m (Fin.last N)] - π[f | m 0])² dπ ≤
         M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4) * E_global
       ``` -/
theorem local_additive_block_absorption_chessboard {m_lat N : ℕ}
    [NeZero (2 * m_lat)] [NeZero (2 * (2 * m_lat))]
    {q_cell : ℕ} {ε₁ β : ℝ} (hε₁ : 0 < ε₁)
    (hβ : chessboardThresholdBeta q_cell ε₁ ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m_lat))) β)
    (Q : Fin N → Finset ((spatialTorus3D (2 * (2 * m_lat))).Plaq))
    (hQ_pos : ∀ c, 0 < (Q c).card) (hQ_le : ∀ c, (Q c).card ≤ q_cell)
    (m : Fin (N + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D (2 * (2 * m_lat)))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (2 * (2 * m_lat))))))
    (hm_mono : ∀ c : Fin N, m c.castSucc ≤ m c.succ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m_lat)))))
    (E_c : Fin N → ℝ) {M_ov E_global κ_good_inv p_enter : ℝ}
    (hκ0 : 0 ≤ κ_good_inv) (hp0 : 0 ≤ p_enter) (hM0 : 0 ≤ M_ov) (hEg0 : 0 ≤ E_global)
    (hcell : ∀ c : Fin N,
      ∫ U, ((groundStateMeasure E)[fun V => f V | m c.succ] U -
          (groundStateMeasure E)[fun V => f V | m c.castSucc] U) ^ 2 ∂(groundStateMeasure E) ≤
        (κ_good_inv * (1 + 2 * p_enter / (1 - chessboardRho1 q_cell β ε₁)) +
          2 / (1 - chessboardRho1 q_cell β ε₁)) * E_c c)
    (hov : ∑ c : Fin N, E_c c ≤ M_ov * E_global) :
    (∀ (c : Fin N) (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m_lat))))),
      l2NormSq (groundStateMeasure E)
          (killedDoobP E (badSliceSet (Q c) ε₁) (measurableSet_badSliceSet (Q c) ε₁) h) ≤
        (1 / 2 : ℝ) ^ 2 * l2NormSq (groundStateMeasure E) h) ∧
    ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last N)] U -
        (groundStateMeasure E)[fun V => f V | m 0] U) ^ 2 ∂(groundStateMeasure E) ≤
      M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4) * E_global := by
  have hβ_ge_30 : (1 / 30 : ℝ) ≤ β := (chessboardThresholdBeta_ge q_cell ε₁).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hρ_half : chessboardRho1 q_cell β ε₁ ≤ 1 / 2 :=
    chessboardRho1_le_half_of_ge_threshold q_cell hε₁ hβ
  have hρ_lt1 : chessboardRho1 q_cell β ε₁ < 1 := by linarith
  have hρ_nn : 0 ≤ chessboardRho1 q_cell β ε₁ := by
    unfold chessboardRho1
    have hCpos : 0 < C_chess := C_chess_pos
    positivity
  -- Part 1: Unconditional per-cell chessboard killed-operator contraction `≤ (1/2)²`
  have hkill_all : ∀ (c : Fin N)
      (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m_lat))))),
      l2NormSq (groundStateMeasure E)
          (killedDoobP E (badSliceSet (Q c) ε₁) (measurableSet_badSliceSet (Q c) ε₁) h) ≤
        (1 / 2 : ℝ) ^ 2 * l2NormSq (groundStateMeasure E) h := by
    intro c h
    have hcb := killedDoobP_l2NormSq_le_chessboard hβ_ge_30 hε₁ E (Q c) (hQ_pos c) h
    have hmono := chessboardRho1_mono_card (ε₁ := ε₁) (hQ_le c) hβ_pos
    have hρc_nn : 0 ≤ chessboardRho1 (Q c).card β ε₁ := by
      unfold chessboardRho1
      have hCpos : 0 < C_chess := C_chess_pos
      positivity
    have hsq : (chessboardRho1 (Q c).card β ε₁) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith
    exact hcb.trans (mul_le_mul_of_nonneg_right hsq (l2NormSq_nonneg _ _))
  -- Part 2: Volume-uniform local additive block absorption with `1 - ρ_cell ≥ 1/2`
  have habs := local_additive_block_absorption (groundStateMeasure E) m hm_le hm_mono
    (memLp_boundedObs (μ := groundStateMeasure E) f) E_c hκ0 hρ_lt1 hp0 hcell hov
  have h1mρ_ge : (1 / 2 : ℝ) ≤ 1 - chessboardRho1 q_cell β ε₁ := by linarith
  have h1mρ_pos : 0 < 1 - chessboardRho1 q_cell β ε₁ := by linarith
  have hdiv2 : 2 / (1 - chessboardRho1 q_cell β ε₁) ≤ 4 := by
    rw [div_le_iff₀ h1mρ_pos]; linarith
  have hdiv2p : 2 * p_enter / (1 - chessboardRho1 q_cell β ε₁) ≤ 4 * p_enter := by
    rw [div_le_iff₀ h1mρ_pos]; nlinarith
  have hC_le : κ_good_inv * (1 + 2 * p_enter / (1 - chessboardRho1 q_cell β ε₁)) +
        2 / (1 - chessboardRho1 q_cell β ε₁) ≤
      κ_good_inv * (1 + 4 * p_enter) + 4 := by
    nlinarith
  have hME_nn : 0 ≤ M_ov * E_global := mul_nonneg hM0 hEg0
  have hfinal : M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - chessboardRho1 q_cell β ε₁)) +
        2 / (1 - chessboardRho1 q_cell β ε₁)) * E_global ≤
      M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4) * E_global := by
    have hmul := mul_le_mul_of_nonneg_left hC_le hME_nn
    linarith
  exact ⟨hkill_all, habs.trans hfinal⟩

end LocalAdditiveAbsorption

-- ============================================================================
-- Section 3: Exact Bounded-Overlap Geometry on 3D Coarse Torus & Multiscale Wiring
-- ============================================================================

section BoundedOverlapAndMultiscaleWiring

/-- **Exact Finite-Overlap Double-Counting Lemma (Strictly Volume-Uniform):**
    For any finite cell set `C`, finite edge set `E_idx`, nonnegative per-edge energies
    `E_edge : E_idx → ℝ`, and per-cell collars `collar : C → Finset E_idx`:
    if every edge `e` belongs to at most `M_ov` cell collars, then
    `∑ c : C, ∑ e ∈ collar c, E_edge e ≤ M_ov * ∑ e : E_idx, E_edge e`. -/
theorem bounded_overlap_edge_sum_le {C E_idx : Type*} [Fintype C] [Fintype E_idx] [DecidableEq E_idx]
    (collar : C → Finset E_idx) (E_edge : E_idx → ℝ) (hE0 : ∀ e, 0 ≤ E_edge e)
    (M_ov : ℕ) (hov : ∀ e : E_idx, (Finset.univ.filter (fun c : C => e ∈ collar c)).card ≤ M_ov) :
    ∑ c : C, ∑ e ∈ collar c, E_edge e ≤ (M_ov : ℝ) * ∑ e : E_idx, E_edge e := by
  have hswap : ∑ c : C, ∑ e ∈ collar c, E_edge e =
      ∑ e : E_idx, ((Finset.univ.filter (fun c : C => e ∈ collar c)).card : ℝ) * E_edge e := by
    have h1 : ∀ c : C, ∑ e ∈ collar c, E_edge e =
        ∑ e : E_idx, if e ∈ collar c then E_edge e else 0 := fun c => by
      rw [← Finset.sum_filter]
      congr 1; ext e; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hcast : ((Finset.univ.filter (fun c : C => e ∈ collar c)).card : ℝ) ≤ (M_ov : ℝ) := by
    exact_mod_cast hov e
  exact mul_le_mul_of_nonneg_right hcast (hE0 e)

/-- 1D periodic radius-`R` offset set on `Fin L_c` (`[NeZero L_c]`):
    `{c + offset | offset ∈ {0, ..., 2*R}}` (representing the `(2*R+1)`-point centered window
    shifted by `R` on the periodic torus `Fin L_c`). -/
def box1D {L_c : ℕ} [NeZero L_c] (R : ℕ) (c : Fin L_c) : Finset (Fin L_c) :=
  (Finset.range (2 * R + 1)).image (fun k => c + Fin.ofNat L_c k)

/-- 3D periodic radius-`R` box collar on the coarse 3D torus `Fin L_c × Fin L_c × Fin L_c`. -/
def boxCollar3D {L_c : ℕ} [NeZero L_c] (R : ℕ) (c : Fin L_c × Fin L_c × Fin L_c) :
    Finset (Fin L_c × Fin L_c × Fin L_c) :=
  box1D R c.1 ×ˢ (box1D R c.2.1 ×ˢ box1D R c.2.2)

lemma card_filter_mem_box1D_le {L_c : ℕ} [NeZero L_c] (R : ℕ) (x : Fin L_c) :
    (Finset.univ.filter (fun c : Fin L_c => x ∈ box1D R c)).card ≤ 2 * R + 1 := by
  have hsub : Finset.univ.filter (fun c : Fin L_c => x ∈ box1D R c) ⊆
      (Finset.range (2 * R + 1)).image (fun k => x - Fin.ofNat L_c k) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rcases Finset.mem_image.mp hc.2 with ⟨k, hk, hxk⟩
    refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
    rw [← hxk, add_sub_cancel_right]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- **Exact 3D Coarse-Torus Bounded-Overlap Counting (`≤ (2 * R + 1) ^ 3`, Independent of `L_c`):**
    Every site `x` on the 3D coarse torus `Fin L_c × Fin L_c × Fin L_c` belongs to at most
    `(2 * R + 1) ^ 3` periodic radius-`R` box collars `boxCollar3D R c`. -/
theorem torus3D_box_overlap_card_le {L_c : ℕ} [NeZero L_c] (R : ℕ)
    (x : Fin L_c × Fin L_c × Fin L_c) :
    (Finset.univ.filter (fun c : Fin L_c × Fin L_c × Fin L_c => x ∈ boxCollar3D R c)).card ≤
      (2 * R + 1) ^ 3 := by
  let S1 := Finset.univ.filter (fun c1 : Fin L_c => x.1 ∈ box1D R c1)
  let S2 := Finset.univ.filter (fun c2 : Fin L_c => x.2.1 ∈ box1D R c2)
  let S3 := Finset.univ.filter (fun c3 : Fin L_c => x.2.2 ∈ box1D R c3)
  have heq : Finset.univ.filter (fun c : Fin L_c × Fin L_c × Fin L_c => x ∈ boxCollar3D R c) =
      S1 ×ˢ (S2 ×ˢ S3) := by
    ext ⟨c1, c2, c3⟩
    simp [S1, S2, S3, boxCollar3D]
  rw [heq, Finset.card_product, Finset.card_product]
  have h1 := card_filter_mem_box1D_le R x.1
  have h2 := card_filter_mem_box1D_le R x.2.1
  have h3 := card_filter_mem_box1D_le R x.2.2
  calc S1.card * (S2.card * S3.card)
      ≤ (2 * R + 1) * ((2 * R + 1) * (2 * R + 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    _ = (2 * R + 1) ^ 3 := by ring

/-- Conditional multiscale dissipation inequality for a bounded transfer eigenfunction.
    Wires per-scale local additive block absorption (with uniform overlap `M_ov`, good-cell
    coercivity `κ_good_inv`, entry rate `p_enter`, and killed contraction `ρ_cell ≤ 1 / 2` across
    all `J` dyadic scales — hence `C₀ := M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4)` with ZERO
    `L^{3/2}` factor and ZERO `κ_bad⁻¹`) directly into
    `SU2MultiscaleEigenDyadicCompression.wilson_multiscale_dyadic_to_coarse_gap_closure`,
    with the stated cell, overlap and terminal hypotheses. The coefficient is positive if
    `ε_term < 1` and is uniform when the input constants are uniform. -/
theorem local_additive_multiscale_closure {L : ℕ} [NeZero L] {β : ℝ}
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
    (N_cells : Fin J → ℕ)
    (m_cell : ∀ j : Fin J, Fin (N_cells j + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm_cell_le : ∀ j i, m_cell j i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_cell_mono : ∀ j (c : Fin (N_cells j)), m_cell j c.castSucc ≤ m_cell j c.succ)
    (hm_cell_zero : ∀ j : Fin J, m_cell j 0 = m j.succ)
    (hm_cell_last : ∀ j : Fin J, m_cell j (Fin.last (N_cells j)) = m j.castSucc)
    (E_c : ∀ j : Fin J, Fin (N_cells j) → ℝ)
    {M_ov κ_good_inv p_enter C_term ε_term : ℝ}
    (hM_pos : 0 < M_ov) (hκ0 : 0 ≤ κ_good_inv) (hp0 : 0 ≤ p_enter) (hC_term : 0 ≤ C_term)
    (hcell : ∀ j : Fin J, ∀ c : Fin (N_cells j),
      ∫ U, ((groundStateMeasure E)[fun V => f V | m_cell j c.succ] U -
          (groundStateMeasure E)[fun V => f V | m_cell j c.castSucc] U) ^ 2 ∂(groundStateMeasure E) ≤
        (κ_good_inv * (1 + 4 * p_enter) + 4) * E_c j c)
    (hov : ∀ j : Fin J, ∑ c : Fin (N_cells j), E_c j c ≤ M_ov * doobDissip E (2 ^ (j : ℕ)) f)
    (hTerm :
      ∫ U, ((groundStateMeasure E)[fun V => f V | m (Fin.last J)] U -
          ∫ V, f V ∂(groundStateMeasure E)) ^ 2 ∂(groundStateMeasure E) ≤
        C_term * doobDissip E (2 * m_step) h_J +
          ε_term * centeredVar (groundStateMeasure E) (fun U => f U)) :
    let C₀ := M_ov * (κ_good_inv * (1 + 4 * p_enter) + 4)
    min (1 / 2 : ℝ) ((1 - ε_term) / (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
      centeredVar (groundStateMeasure E) (fun U => f U) ≤
        doobDissip E (2 * m_step) f := by
  intro C₀
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have hinner : 0 < κ_good_inv * (1 + 4 * p_enter) + 4 := by nlinarith
    exact mul_pos hM_pos hinner
  have hC_tot_pos : 0 < 2 * C₀ + 2 * C_term * (1 + 2 * C₀) := by nlinarith
  have hHard : ∀ j : Fin J,
      ∫ U in Set.univ, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C₀ * doobDissip E (2 ^ (j : ℕ)) f := by
    intro j
    rw [Measure.restrict_univ]
    have hcell' : ∀ c : Fin (N_cells j),
        ∫ U, ((groundStateMeasure E)[fun V => f V | m_cell j c.succ] U -
            (groundStateMeasure E)[fun V => f V | m_cell j c.castSucc] U) ^ 2
          ∂(groundStateMeasure E) ≤
          (κ_good_inv * (1 + 2 * p_enter / (1 - (1 / 2 : ℝ))) + 2 / (1 - (1 / 2 : ℝ))) * E_c j c := by
      intro c
      have hrew : κ_good_inv * (1 + 2 * p_enter / (1 - (1 / 2 : ℝ))) + 2 / (1 - (1 / 2 : ℝ)) =
          κ_good_inv * (1 + 4 * p_enter) + 4 := by ring
      rw [hrew]; exact hcell j c
    have habs := local_additive_block_absorption (groundStateMeasure E) (m_cell j)
      (hm_cell_le j) (hm_cell_mono j) (memLp_boundedObs (μ := groundStateMeasure E) f)
      (E_c j) (ρ_cell := (1 / 2 : ℝ)) hκ0 (by norm_num) hp0 hcell' (hov j)
    rw [hm_cell_last j, hm_cell_zero j] at habs
    have hrew : M_ov * (κ_good_inv * (1 + 2 * p_enter / (1 - (1 / 2 : ℝ))) +
        2 / (1 - (1 / 2 : ℝ))) * doobDissip E (2 ^ (j : ℕ)) f =
        C₀ * doobDissip E (2 ^ (j : ℕ)) f := by
      dsimp only [C₀]; ring
    linarith
  have hres := wilson_multiscale_dyadic_to_coarse_gap_closure E hk m hm0 hm_le hm_anti
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) f h_J r hr0 hr1 hf hh_J
    (C₀ := C₀) (η₀ := 0) (q_AF := 0) (C_term := C_term) (ε_term := ε_term)
    hC₀_pos.le (le_refl 0) (le_refl 0) (by norm_num) hC_term hC_tot_pos hHard
    (fun j => by simp) hTerm
  simpa using hres

end BoundedOverlapAndMultiscaleWiring

end

end MathIR.YM.SU2LocalAdditiveBlockAbsorption

-- Axiom verification on all headline theorems
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.increasing_condExp_pythagoras
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.wilson_increasing_condExp_pythagoras
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.local_additive_block_absorption
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.chessboardRho1_le_half_of_ge_threshold
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.local_additive_block_absorption_chessboard
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.bounded_overlap_edge_sum_le
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.torus3D_box_overlap_card_le
#print axioms MathIR.YM.SU2LocalAdditiveBlockAbsorption.local_additive_multiscale_closure
