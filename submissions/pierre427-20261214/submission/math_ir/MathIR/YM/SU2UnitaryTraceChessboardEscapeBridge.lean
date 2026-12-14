/-
  MathIR/YM/SU2UnitaryTraceChessboardEscapeBridge.lean
  -----------------------------------------------------
  Volume-Uniform `killedLambdaK = Ω(1)` and Direct Eigenfunction Bad-Slice `L²` Mass Bound
  via Unitary-Trace Equivalence (`L²(π) ↔ L²(sliceHaar)`) and Pure Integer Site-Plane
  4D Periodic-Torus Chessboard Estimate (Zero `ψ₀`, Zero `r₀`, Zero Peter–Weyl, Zero IMS,
  Zero Lyapunov Weight `W`, Zero Spectral Theorem)

  Status: kernel-checked exploratory_research module
  (`2026-12-02`; `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Mathematical content:
  1. **Anisotropic 4D Torus Chessboard (`torus_chessboard_aniso4d_indicator_rpow`):**
     4 sequential applications of `TorusChessboardEstimate.torus_chessboard_1d` on
     `ZMod (2 * M₀) × ZMod (2 * M₁) × ZMod (2 * M₂) × ZMod (2 * M₃)` (handles `(L, L, L/2, 2n)`
     as `n → ∞` at fixed `L` with `4 ∣ L`).
  2. **Temporal-Gauge `4n`-Slice Wilson Measure, 4-Axis Site-Plane Reflection Positivity &
     `δ`-Ball Partition-Function Lower Bound:**
     - Exact `SU2Mat` ball volume `δ³ / 16 ≤ (su2Haar (su2MatBall δ)).toReal` (from
       `map_halfReTr_su2Haar` + `weyl_small_ball_vol_lower_bound`) and 2-link / 4-link
       defect bounds (`2 δ²` and `8 δ²`).
     - Generic 3-way Fubini site-plane reflection positivity (`measure_pi_threeWay_rp_cs`)
       instantiated on all 3 spatial axes (`x, y, z`) and the temporal axis (`t`) of
       `tempGaugeWeight L β n`, with zero crossing terms and zero Peter–Weyl.
     - Explicit `4n`-slice and `2n`-even-slice bad-collar probability bounds via 12-class
       and 6-class pigeonhole.
  3. **Unitary-Trace Spectral-Theorem-Free Bounds:**
     - Using `L²(π) ↔ L²(sliceHaar)` unitary equivalence (`φ = g · E.ψ0`), `log_convex_pow_le`,
       and `tempGaugeZ L β n ≤ (MK * Mψ / m_ψ)² * E.r0 ^ (4 * n - 2)`, eliminates both
       `E.ψ0` and `E.r0` in the `n → ∞` limit.
  4. **Headline Theorem 1 (`killedLambdaK_ge_one_sub_liftedEigenval_chessboard`):**
     Supersedes the 1-step `exp(-12 |β| |A|)` fiber baseline with
     `1 - liftedEigenval ρ₁ ≤ killedLambdaK E (wilsonPlaqSetGoodExterior L Q ε₁)ᶜ`,
     where `ρ₁ = |Q| * C_chess * β^(3/2) * exp(-β * ε₁ / 12)` (`≥ 1/8 = Ω(1)` whenever `ρ₁ ≤ 1/2`).
  5. **Headline Theorem 2 (`eigenObs_badSlice_l2Mass_le_chessboard`):**
     Direct 2-line Cauchy–Schwarz + `1_B K_β² 1_B` bound (exponent doubles from `1/12` to `1/6`!):
     `∫_{B_slice} f² dπ ≤ (|Q| * C_chess² * β³ * exp(-β * ε₁ / 6) / r²) * ‖f‖₂²`,
     with direct `avgBadExteriorCondVar` corollary (zero IMS, zero `W`, zero `c_cmp`).

  what_it_does_not_establish:
  - The displayed bad-mass upper bound has exponential rate ε₁ / 6 and
    a collar-size factor. At the stated bare scaling it gives no
    cutoff-uniform relative bound at order a(β). This comparison concerns
    the estimate, while the actual weighted bad mass could be smaller.
  - Does NOT prove the continuum 4D `SU(2)` Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.TorusChessboardEstimate
import MathIR.YM.WilsonChessboardLargeFieldSuppression
import MathIR.YM.SU2DoobMultiStepLyapunovKilledBridge
import MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.BridgeOneColorFactorization
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2ThreeSliceBadExteriorVariance
open MathIR.YM.SU2WilsonBadExteriorEscape
open MathIR.YM.SU2GlobalGoodSuperpolyKilledObstruction
open MathIR.YM.SU2ThreeSlicePathShiftKilledBridge
open MathIR.YM.SU2KilledSurvivalToVariational
open MathIR.YM.SU2DoobMultiStepLyapunovKilled
open MathIR.YM.SU2ThreeSliceSoftCutoffIMSBridge
open MathIR.YM.TorusChessboardEstimate

namespace MathIR.YM.SU2UnitaryTraceChessboardEscape

noncomputable section

-- ============================================================================
-- Section 1: Anisotropic 4D Periodic Torus Chessboard Estimate
-- ============================================================================

section Anisotropic4DChessboard

/-- Anisotropic 4D torus index space `ZMod (2*M₀) × ZMod (2*M₁) × ZMod (2*M₂) × ZMod (2*M₃)`. -/
abbrev Idx4 (M₀ M₁ M₂ M₃ : ℕ) :=
  ZMod (2 * M₀) × ZMod (2 * M₁) × ZMod (2 * M₂) × ZMod (2 * M₃)

/-- Reflection-left along axis 0 of `Idx4`. -/
def reflLeft0 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₀))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectLeft M₀ k (fun i => y (i, p.2.1, p.2.2.1, p.2.2.2)) p.1

/-- Reflection-right along axis 0 of `Idx4`. -/
def reflRight0 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₀))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectRight M₀ k (fun i => y (i, p.2.1, p.2.2.1, p.2.2.2)) p.1

/-- Reflection-left along axis 1 of `Idx4`. -/
def reflLeft1 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₁))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectLeft M₁ k (fun i => y (p.1, i, p.2.2.1, p.2.2.2)) p.2.1

/-- Reflection-right along axis 1 of `Idx4`. -/
def reflRight1 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₁))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectRight M₁ k (fun i => y (p.1, i, p.2.2.1, p.2.2.2)) p.2.1

/-- Reflection-left along axis 2 of `Idx4`. -/
def reflLeft2 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₂))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectLeft M₂ k (fun i => y (p.1, p.2.1, i, p.2.2.2)) p.2.2.1

/-- Reflection-right along axis 2 of `Idx4`. -/
def reflRight2 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₂))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectRight M₂ k (fun i => y (p.1, p.2.1, i, p.2.2.2)) p.2.2.1

/-- Reflection-left along axis 3 of `Idx4`. -/
def reflLeft3 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₃))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectLeft M₃ k (fun i => y (p.1, p.2.1, p.2.2.1, i)) p.2.2.2

/-- Reflection-right along axis 3 of `Idx4`. -/
def reflRight3 {M₀ M₁ M₂ M₃ : ℕ} {α : Type*} (k : ZMod (2 * M₃))
    (y : Idx4 M₀ M₁ M₂ M₃ → α) : Idx4 M₀ M₁ M₂ M₃ → α :=
  fun p => reflectRight M₃ k (fun i => y (p.1, p.2.1, p.2.2.1, i)) p.2.2.2

/-- **Anisotropic 4D Periodic Torus Chessboard Estimate:**
    4 sequential applications of `TorusChessboardEstimate.torus_chessboard_1d`. -/
theorem torus_chessboard_aniso4d {M₀ M₁ M₂ M₃ : ℕ}
    [NeZero (2 * M₀)] [NeZero (2 * M₁)] [NeZero (2 * M₂)] [NeZero (2 * M₃)]
    {α : Type*} (E : (Idx4 M₀ M₁ M₂ M₃ → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS0 : ∀ k y, E y ^ 2 ≤ E (reflLeft0 k y) * E (reflRight0 k y))
    (hCS1 : ∀ k y, E y ^ 2 ≤ E (reflLeft1 k y) * E (reflRight1 k y))
    (hCS2 : ∀ k y, E y ^ 2 ≤ E (reflLeft2 k y) * E (reflRight2 k y))
    (hCS3 : ∀ k y, E y ^ 2 ≤ E (reflLeft3 k y) * E (reflRight3 k y))
    (x : Idx4 M₀ M₁ M₂ M₃ → α) :
    E x ^ ((2 * M₀) * (2 * M₁) * (2 * M₂) * (2 * M₃)) ≤
      ∏ p : Idx4 M₀ M₁ M₂ M₃, E (fun _ => x p) := by
  -- Step 0: Disseminate axis 0
  let E0 : (ZMod (2 * M₀) → (ZMod (2 * M₁) × ZMod (2 * M₂) × ZMod (2 * M₃) → α)) → ℝ :=
    fun f => E (fun p => f p.1 p.2)
  have h0 : E x ^ (2 * M₀) ≤
      ∏ i₀ : ZMod (2 * M₀), E (fun p => x (i₀, p.2.1, p.2.2.1, p.2.2.2)) := by
    refine torus_chessboard_1d (N := M₀) E0 (fun y => hnonneg _) (fun k y => ?_) (fun i₀ r => x (i₀, r))
    have h := hCS0 k (fun p => y p.1 p.2)
    have hL : reflLeft0 k (fun p => y p.1 p.2) = fun p => reflectLeft M₀ k y p.1 p.2 := by
      funext p; unfold reflLeft0 reflectLeft; split_ifs <;> rfl
    have hR : reflRight0 k (fun p => y p.1 p.2) = fun p => reflectRight M₀ k y p.1 p.2 := by
      funext p; unfold reflRight0 reflectRight; split_ifs <;> rfl
    rw [hL, hR] at h; exact h
  -- Step 1: Disseminate axis 1 on each factor
  have h1 : ∀ i₀ : ZMod (2 * M₀),
      E (fun p => x (i₀, p.2.1, p.2.2.1, p.2.2.2)) ^ (2 * M₁) ≤
        ∏ i₁ : ZMod (2 * M₁), E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2)) := by
    intro i₀
    let E1 : (ZMod (2 * M₁) → (ZMod (2 * M₂) × ZMod (2 * M₃) → α)) → ℝ :=
      fun f => E (fun p => f p.2.1 p.2.2)
    refine torus_chessboard_1d (N := M₁) E1 (fun y => hnonneg _) (fun k y => ?_)
      (fun i₁ r => x (i₀, i₁, r))
    have h := hCS1 k (fun p => y p.2.1 p.2.2)
    have hL : reflLeft1 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.1 p.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectLeft M₁ k y p.2.1 p.2.2 := by
      funext p; unfold reflLeft1 reflectLeft; split_ifs <;> rfl
    have hR : reflRight1 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.1 p.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectRight M₁ k y p.2.1 p.2.2 := by
      funext p; unfold reflRight1 reflectRight; split_ifs <;> rfl
    rw [hL, hR] at h; exact h
  -- Step 2: Disseminate axis 2 on each factor
  have h2 : ∀ (i₀ : ZMod (2 * M₀)) (i₁ : ZMod (2 * M₁)),
      E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2)) ^ (2 * M₂) ≤
        ∏ i₂ : ZMod (2 * M₂), E (fun p => x (i₀, i₁, i₂, p.2.2.2)) := by
    intro i₀ i₁
    let E2 : (ZMod (2 * M₂) → (ZMod (2 * M₃) → α)) → ℝ :=
      fun f => E (fun p => f p.2.2.1 p.2.2.2)
    refine torus_chessboard_1d (N := M₂) E2 (fun y => hnonneg _) (fun k y => ?_)
      (fun i₂ i₃ => x (i₀, i₁, i₂, i₃))
    have h := hCS2 k (fun p => y p.2.2.1 p.2.2.2)
    have hL : reflLeft2 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.2.1 p.2.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectLeft M₂ k y p.2.2.1 p.2.2.2 := by
      funext p; unfold reflLeft2 reflectLeft; split_ifs <;> rfl
    have hR : reflRight2 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.2.1 p.2.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectRight M₂ k y p.2.2.1 p.2.2.2 := by
      funext p; unfold reflRight2 reflectRight; split_ifs <;> rfl
    rw [hL, hR] at h; exact h
  -- Step 3: Disseminate axis 3 on each factor
  have h3 : ∀ (i₀ : ZMod (2 * M₀)) (i₁ : ZMod (2 * M₁)) (i₂ : ZMod (2 * M₂)),
      E (fun p => x (i₀, i₁, i₂, p.2.2.2)) ^ (2 * M₃) ≤
        ∏ i₃ : ZMod (2 * M₃), E (fun _ => x (i₀, i₁, i₂, i₃)) := by
    intro i₀ i₁ i₂
    let E3 : (ZMod (2 * M₃) → α) → ℝ := fun f => E (fun p => f p.2.2.2)
    refine torus_chessboard_1d (N := M₃) E3 (fun y => hnonneg _) (fun k y => ?_)
      (fun i₃ => x (i₀, i₁, i₂, i₃))
    have h := hCS3 k (fun p => y p.2.2.2)
    have hL : reflLeft3 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectLeft M₃ k y p.2.2.2 := by
      funext p; unfold reflLeft3 reflectLeft; split_ifs <;> rfl
    have hR : reflRight3 k (fun p : Idx4 M₀ M₁ M₂ M₃ => y p.2.2.2) =
        fun p : Idx4 M₀ M₁ M₂ M₃ => reflectRight M₃ k y p.2.2.2 := by
      funext p; unfold reflRight3 reflectRight; split_ifs <;> rfl
    rw [hL, hR] at h; exact h
  -- Combine the 4 steps
  have h01 : E x ^ ((2 * M₀) * (2 * M₁)) ≤
      ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2)) := by
    rw [pow_mul]
    calc (E x ^ (2 * M₀)) ^ (2 * M₁)
        ≤ (∏ i₀ : ZMod (2 * M₀), E (fun p => x (i₀, p.2.1, p.2.2.1, p.2.2.2))) ^ (2 * M₁) :=
          pow_le_pow_left₀ (pow_nonneg (hnonneg _) _) h0 _
      _ = ∏ i₀ : ZMod (2 * M₀), E (fun p => x (i₀, p.2.1, p.2.2.1, p.2.2.2)) ^ (2 * M₁) :=
          (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2)) :=
          Finset.prod_le_prod (fun i₀ _ => pow_nonneg (hnonneg _) _) (fun i₀ _ => h1 i₀)
  have h012 : E x ^ ((2 * M₀) * (2 * M₁) * (2 * M₂)) ≤
      ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂),
        E (fun p => x (i₀, i₁, i₂, p.2.2.2)) := by
    rw [pow_mul]
    calc (E x ^ ((2 * M₀) * (2 * M₁))) ^ (2 * M₂)
        ≤ (∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁),
            E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2))) ^ (2 * M₂) :=
          pow_le_pow_left₀ (pow_nonneg (hnonneg _) _) h01 _
      _ = ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁),
            E (fun p => x (i₀, i₁, p.2.2.1, p.2.2.2)) ^ (2 * M₂) := by
          simp_rw [← Finset.prod_pow]
      _ ≤ ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂),
            E (fun p => x (i₀, i₁, i₂, p.2.2.2)) :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hnonneg _) _)
            fun i₀ _ => Finset.prod_le_prod (fun _ _ => pow_nonneg (hnonneg _) _)
              fun i₁ _ => h2 i₀ i₁
  have h0123 : E x ^ ((2 * M₀) * (2 * M₁) * (2 * M₂) * (2 * M₃)) ≤
      ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂), ∏ i₃ : ZMod (2 * M₃),
        E (fun _ => x (i₀, i₁, i₂, i₃)) := by
    rw [pow_mul]
    calc (E x ^ ((2 * M₀) * (2 * M₁) * (2 * M₂))) ^ (2 * M₃)
        ≤ (∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂),
            E (fun p => x (i₀, i₁, i₂, p.2.2.2))) ^ (2 * M₃) :=
          pow_le_pow_left₀ (pow_nonneg (hnonneg _) _) h012 _
      _ = ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂),
            E (fun p => x (i₀, i₁, i₂, p.2.2.2)) ^ (2 * M₃) := by
          simp_rw [← Finset.prod_pow]
      _ ≤ ∏ i₀ : ZMod (2 * M₀), ∏ i₁ : ZMod (2 * M₁), ∏ i₂ : ZMod (2 * M₂), ∏ i₃ : ZMod (2 * M₃),
            E (fun _ => x (i₀, i₁, i₂, i₃)) :=
          Finset.prod_le_prod
            (fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hnonneg _) _)
            fun i₀ _ => Finset.prod_le_prod
              (fun _ _ => Finset.prod_nonneg fun _ _ => pow_nonneg (hnonneg _) _)
              fun i₁ _ => Finset.prod_le_prod (fun _ _ => pow_nonneg (hnonneg _) _)
                fun i₂ _ => h3 i₀ i₁ i₂
  refine h0123.trans_eq ?_
  simp only [Fintype.prod_prod_type]

/-- **Anisotropic 4D Indicator Chessboard (`rpow` Form):**
    If `E (fun _ => b) ≤ 1`, then
    `E (fun p => if p ∈ Ω then a else b) ≤ E (fun _ => a) ^ (|Ω| / ((2*M₀)*(2*M₁)*(2*M₂)*(2*M₃)))`. -/
theorem torus_chessboard_aniso4d_indicator_rpow {M₀ M₁ M₂ M₃ : ℕ}
    [NeZero (2 * M₀)] [NeZero (2 * M₁)] [NeZero (2 * M₂)] [NeZero (2 * M₃)]
    {α : Type*} (E : (Idx4 M₀ M₁ M₂ M₃ → α) → ℝ)
    (hnonneg : ∀ y, 0 ≤ E y)
    (hCS0 : ∀ k y, E y ^ 2 ≤ E (reflLeft0 k y) * E (reflRight0 k y))
    (hCS1 : ∀ k y, E y ^ 2 ≤ E (reflLeft1 k y) * E (reflRight1 k y))
    (hCS2 : ∀ k y, E y ^ 2 ≤ E (reflLeft2 k y) * E (reflRight2 k y))
    (hCS3 : ∀ k y, E y ^ 2 ≤ E (reflLeft3 k y) * E (reflRight3 k y))
    (Ω : Finset (Idx4 M₀ M₁ M₂ M₃)) (a b : α) (hb : E (fun _ => b) ≤ 1) :
    E (fun p => if p ∈ Ω then a else b) ≤
      E (fun _ => a) ^ ((Ω.card : ℝ) / (((2 * M₀) * (2 * M₁) * (2 * M₂) * (2 * M₃) : ℕ) : ℝ)) := by
  set V : ℕ := (2 * M₀) * (2 * M₁) * (2 * M₂) * (2 * M₃)
  have hV_pos : 0 < V := by
    have h0 : 0 < 2 * M₀ := Nat.pos_of_ne_zero (NeZero.ne _)
    have h1 : 0 < 2 * M₁ := Nat.pos_of_ne_zero (NeZero.ne _)
    have h2 : 0 < 2 * M₂ := Nat.pos_of_ne_zero (NeZero.ne _)
    have h3 : 0 < 2 * M₃ := Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hmain := torus_chessboard_aniso4d E hnonneg hCS0 hCS1 hCS2 hCS3
    (fun p => if p ∈ Ω then a else b)
  have hprod : (∏ p : Idx4 M₀ M₁ M₂ M₃, E (fun _ => if p ∈ Ω then a else b)) ≤
      E (fun _ => a) ^ Ω.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => p ∈ Ω)]
    have h1 : ∏ p ∈ Finset.univ.filter (fun p => p ∈ Ω), E (fun _ => if p ∈ Ω then a else b) =
        E (fun _ => a) ^ Ω.card := by
      have hf : Finset.univ.filter (fun p => p ∈ Ω) = Ω := by ext p; simp
      rw [hf]
      calc ∏ p ∈ Ω, E (fun _ => if p ∈ Ω then a else b)
          = ∏ _p ∈ Ω, E (fun _ => a) := Finset.prod_congr rfl fun p hp => by simp [hp]
        _ = E (fun _ => a) ^ Ω.card := by simp
    have h2 : ∏ p ∈ Finset.univ.filter (fun p => p ∉ Ω), E (fun _ => if p ∈ Ω then a else b) ≤ 1 := by
      calc ∏ p ∈ Finset.univ.filter (fun p => p ∉ Ω), E (fun _ => if p ∈ Ω then a else b)
          = ∏ _p ∈ Finset.univ.filter (fun p => p ∉ Ω), E (fun _ => b) :=
            Finset.prod_congr rfl fun p hp => by
              have hnp : p ∉ Ω := (Finset.mem_filter.mp hp).2
              simp [hnp]
        _ ≤ ∏ _p ∈ Finset.univ.filter (fun p => p ∉ Ω), (1 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => hnonneg _) (fun _ _ => hb)
        _ = 1 := by simp
    rw [h1]
    exact mul_le_of_le_one_right (pow_nonneg (hnonneg _) _) h2
  have hpow : E (fun p => if p ∈ Ω then a else b) ^ V ≤ E (fun _ => a) ^ Ω.card :=
    hmain.trans hprod
  have hEa_nn : 0 ≤ E (fun _ => a) := hnonneg _
  have hE_nn : 0 ≤ E (fun p => if p ∈ Ω then a else b) := hnonneg _
  have hV_r : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hrpow_eq : (E (fun _ => a) ^ ((Ω.card : ℝ) / (V : ℝ))) ^ V = E (fun _ => a) ^ Ω.card := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hEa_nn, div_mul_cancel₀ _ hV_r.ne', Real.rpow_natCast]
  by_contra hlt
  push Not at hlt
  have hstrict : (E (fun _ => a) ^ ((Ω.card : ℝ) / (V : ℝ))) ^ V <
      E (fun p => if p ∈ Ω then a else b) ^ V :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hEa_nn _) hV_pos.ne'
  rw [hrpow_eq] at hstrict
  linarith

end Anisotropic4DChessboard

-- ============================================================================
-- Section 2: SU2Mat Ball Volume, 3-Way Fubini RP & Temporal-Gauge 4n-Slice Measure
-- ============================================================================

section SU2BallAndInvHaar

/-- `halfReTr` is invariant under inversion: `halfReTr U⁻¹ = halfReTr U`. -/
lemma halfReTr_inv (U : SU2Mat) : halfReTr U⁻¹ = halfReTr U :=
  MathIR.YM.WilsonWeakCouplingChessboardDischarge.halfReTr_inv U

/-- `halfReTr` is symmetric on products: `halfReTr (U * V) = halfReTr (V * U)`. -/
lemma halfReTr_mul_comm (U V : SU2Mat) : halfReTr (U * V) = halfReTr (V * U) :=
  MathIR.YM.CanonicalSU2Wilson.halfReTr_mul_comm U V

/-- `halfReTr (U⁻¹ * (V⁻¹)⁻¹) = halfReTr (U * V⁻¹)`:
    spatial link inversion preserves the inter-slice kinetic term identically! -/
lemma halfReTr_inv_mul_inv_inv (U V : SU2Mat) :
    halfReTr (U⁻¹ * (V⁻¹)⁻¹) = halfReTr (U * V⁻¹) := by
  rw [inv_inv, halfReTr_mul_comm, ← halfReTr_inv (V * U⁻¹), mul_inv_rev, inv_inv]

/-- Inversion preserves `su2Haar` (unique left-invariant probability measure on `SU2Mat`). -/
theorem measurePreserving_inv_su2Haar : MeasurePreserving Inv.inv su2Haar su2Haar :=
  MathIR.YM.R2ZeroModeH2TransverseBandBridge.measurePreserving_inv_su2Haar

/-- Small-field ball in `SU2Mat`: `su2MatBall δ := {u | 1 - halfReTr u ≤ δ² / 2}`. -/
def su2MatBall (δ : ℝ) : Set SU2Mat :=
  {u : SU2Mat | 1 - halfReTr u ≤ δ ^ 2 / 2}

lemma measurableSet_su2MatBall (δ : ℝ) : MeasurableSet (su2MatBall δ) :=
  (isClosed_le (continuous_const.sub continuous_halfReTr) continuous_const).measurableSet

/-- **Exact `SU2Mat` Small-Ball Haar Volume Lower Bound (`c₀ = 1 / 16`):**
    For every `0 < δ ≤ 1`, `δ ^ 3 / 16 ≤ (su2Haar (su2MatBall δ)).toReal`. -/
theorem su2Haar_su2MatBall_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ 3 / 16 ≤ (su2Haar (su2MatBall δ)).toReal := by
  have hpre : su2MatBall δ = halfReTr ⁻¹' Set.Ici (1 - δ ^ 2 / 2) := by
    ext u; simp [su2MatBall, Set.mem_Ici]; constructor <;> intro h <;> linarith
  have hmap : su2Haar (su2MatBall δ) = weylSemicircleMeasure (Set.Ici (1 - δ ^ 2 / 2)) := by
    rw [hpre, ← Measure.map_apply measurable_halfReTr measurableSet_Ici, map_halfReTr_su2Haar]
  have hweyl := MathIR.YM.WilsonChessboardLargeFieldSuppression.weyl_small_ball_vol_lower_bound hδ0 hδ1
  -- Relate `weylSemicircleMeasure (Set.Ici (1 - δ² / 2))` to the interval integral
  have hle1 : 1 - δ ^ 2 / 2 ≤ 1 := by nlinarith
  have hge_neg1 : -1 ≤ 1 - δ ^ 2 / 2 := by nlinarith
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hint : IntegrableOn (fun x : ℝ => (2 / Real.pi) * Real.sqrt (1 - x ^ 2))
      (Set.Ioc (1 - δ ^ 2 / 2) 1) volume :=
    (continuous_const.mul hcont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeas_eq : ENNReal.ofReal ((2 / Real.pi) *
      ∫ x in (1 - δ ^ 2 / 2)..(1 : ℝ), Real.sqrt (1 - x ^ 2)) ≤
      weylSemicircleMeasure (Set.Ici (1 - δ ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le hle1, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => mul_nonneg (by positivity) (Real.sqrt_nonneg _))]
    unfold weylSemicircleMeasure
    rw [withDensity_apply _ measurableSet_Ici]
    exact lintegral_mono_set (fun x hx => hx.1.le)
  have hfin : weylSemicircleMeasure (Set.Ici (1 - δ ^ 2 / 2)) ≠ ⊤ := by
    rw [← hmap]; exact measure_ne_top _ _
  rw [hmap]
  calc δ ^ 3 / 16
      ≤ (2 / Real.pi) * ∫ x in (1 - δ ^ 2 / 2)..(1 : ℝ), Real.sqrt (1 - x ^ 2) := hweyl
    _ = (ENNReal.ofReal ((2 / Real.pi) *
          ∫ x in (1 - δ ^ 2 / 2)..(1 : ℝ), Real.sqrt (1 - x ^ 2))).toReal :=
        (ENNReal.toReal_ofReal (mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg hle1 fun _ _ => Real.sqrt_nonneg _))).symm
    _ ≤ (weylSemicircleMeasure (Set.Ici (1 - δ ^ 2 / 2))).toReal :=
        ENNReal.toReal_mono hfin hmeas_eq

/-- Squared Euclidean distance on `S³ ⊂ ℝ⁴` between `su2ToS3 U` and `su2ToS3 V`. -/
def s3DistSq (U V : SU2Mat) : ℝ :=
  sqNorm4 (fun i => (su2ToS3 U).1 i - (su2ToS3 V).1 i)

lemma s3DistSq_nonneg (U V : SU2Mat) : 0 ≤ s3DistSq U V := by
  unfold s3DistSq sqNorm4
  positivity

lemma s3DistSq_one_eq (U : SU2Mat) : s3DistSq U 1 = 2 * (1 - halfReTr U) := by
  have hU : (su2ToS3 U).1 0 ^ 2 + (su2ToS3 U).1 1 ^ 2 +
      (su2ToS3 U).1 2 ^ 2 + (su2ToS3 U).1 3 ^ 2 = 1 := (su2ToS3 U).2
  have h0 : (su2ToS3 U).1 0 = halfReTr U := (halfReTr_eq_coord0 U).symm
  have h1 : (su2ToS3 (1 : SU2Mat)).1 = ![1, 0, 0, 0] := by
    funext i
    have hval : (1 : SU2Mat).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    fin_cases i <;> simp [su2ToS3, hval]
  unfold s3DistSq sqNorm4
  dsimp only
  rw [h1, h0]
  rw [h0] at hU
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hU

lemma s3DistSq_mul_left (g U V : SU2Mat) : s3DistSq (g * U) (g * V) = s3DistSq U V := by
  unfold s3DistSq
  have hsub : (fun i => (su2ToS3 (g * U)).1 i - (su2ToS3 (g * V)).1 i) =
      (quatLeftMat g).mulVec (fun i => (su2ToS3 U).1 i - (su2ToS3 V).1 i) := by
    rw [su2ToS3_mul_left, su2ToS3_mul_left]
    exact (Matrix.mulVec_sub (quatLeftMat g) (su2ToS3 U).1 (su2ToS3 V).1).symm
  rw [hsub, quatLeftMat_sqNorm4]

lemma s3DistSq_mul_right (U V g : SU2Mat) : s3DistSq (U * g) (V * g) = s3DistSq U V := by
  unfold s3DistSq
  have hsub : (fun i => (su2ToS3 (U * g)).1 i - (su2ToS3 (V * g)).1 i) =
      (quatRightMat g).mulVec (fun i => (su2ToS3 U).1 i - (su2ToS3 V).1 i) := by
    rw [su2ToS3_mul_right, su2ToS3_mul_right]
    exact (Matrix.mulVec_sub (quatRightMat g) (su2ToS3 U).1 (su2ToS3 V).1).symm
  rw [hsub, quatRightMat_sqNorm4]

/-- Elementary `ℝ⁴` Cauchy–Schwarz triangle inequality: `√(s3DistSq U W) ≤ √(s3DistSq U V) + √(s3DistSq V W)`. -/
lemma sqrt_s3DistSq_triangle (U V W : SU2Mat) :
    Real.sqrt (s3DistSq U W) ≤ Real.sqrt (s3DistSq U V) + Real.sqrt (s3DistSq V W) := by
  have hnn1 := s3DistSq_nonneg U V
  have hnn2 := s3DistSq_nonneg V W
  have hsq : s3DistSq U W ≤ (Real.sqrt (s3DistSq U V) + Real.sqrt (s3DistSq V W)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    set a := fun i : Fin 4 => (su2ToS3 U).1 i - (su2ToS3 V).1 i
    set b := fun i : Fin 4 => (su2ToS3 V).1 i - (su2ToS3 W).1 i
    have hsplit : s3DistSq U W = sqNorm4 a + 2 * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) +
        sqNorm4 b := by
      unfold s3DistSq sqNorm4; dsimp only [a, b]; ring
    have hcs : (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 ≤ sqNorm4 a * sqNorm4 b := by
      unfold sqNorm4
      nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
        sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
        sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]
    have ha_nn : 0 ≤ sqNorm4 a := hnn1
    have hdot : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 ≤
        Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b) := by
      rw [← Real.sqrt_mul ha_nn]
      exact (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
    change s3DistSq U W ≤ sqNorm4 a + 2 * Real.sqrt (sqNorm4 a) * Real.sqrt (sqNorm4 b) + sqNorm4 b
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- 2-link kinetic defect bound on `su2MatBall δ`: `1 - halfReTr (u * v⁻¹) ≤ 2 * δ²`. -/
lemma one_sub_halfReTr_mul_inv_le {δ : ℝ} (hδ : 0 ≤ δ) {u v : SU2Mat}
    (hu : u ∈ su2MatBall δ) (hv : v ∈ su2MatBall δ) :
    1 - halfReTr (u * v⁻¹) ≤ 2 * δ ^ 2 := by
  have hu_le : 1 - halfReTr u ≤ δ ^ 2 / 2 := hu
  have hv_le : 1 - halfReTr v ≤ δ ^ 2 / 2 := hv
  have hu' : Real.sqrt (s3DistSq u 1) ≤ δ := by
    rw [s3DistSq_one_eq]; exact Real.sqrt_le_iff.mpr ⟨hδ, by linarith⟩
  have hv' : Real.sqrt (s3DistSq 1 v) ≤ δ := by
    have hsym : s3DistSq 1 v = s3DistSq v 1 := by unfold s3DistSq sqNorm4; ring
    rw [hsym, s3DistSq_one_eq]; exact Real.sqrt_le_iff.mpr ⟨hδ, by linarith⟩
  have htri : Real.sqrt (s3DistSq (u * v⁻¹) 1) ≤ 2 * δ := by
    have h1 : s3DistSq (u * v⁻¹) 1 = s3DistSq u v := by
      simpa using (s3DistSq_mul_right (u * v⁻¹) 1 v).symm
    rw [h1]
    exact (sqrt_s3DistSq_triangle u 1 v).trans (by linarith)
  have hsq : s3DistSq (u * v⁻¹) 1 ≤ (2 * δ) ^ 2 := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (s3DistSq (u * v⁻¹) 1)]) htri
    rwa [Real.sq_sqrt (s3DistSq_nonneg _ _)] at this
  rw [s3DistSq_one_eq] at hsq
  linarith

/-- 4-link plaquette defect bound on `su2MatBall δ`: `1 - halfReTr (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) ≤ 8 * δ²`. -/
lemma one_sub_halfReTr_plaq4_le {δ : ℝ} (hδ : 0 ≤ δ) {u₀ u₁ u₂ u₃ : SU2Mat}
    (h0 : u₀ ∈ su2MatBall δ) (h1 : u₁ ∈ su2MatBall δ)
    (h2 : u₂ ∈ su2MatBall δ) (h3 : u₃ ∈ su2MatBall δ) :
    1 - halfReTr (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) ≤ 8 * δ ^ 2 := by
  have hb : ∀ u ∈ su2MatBall δ, Real.sqrt (s3DistSq u 1) ≤ δ := fun u hu => by
    have hu_le : 1 - halfReTr u ≤ δ ^ 2 / 2 := hu
    rw [s3DistSq_one_eq]; exact Real.sqrt_le_iff.mpr ⟨hδ, by linarith⟩
  have hsym : ∀ u v, s3DistSq u v = s3DistSq v u := fun u v => by unfold s3DistSq sqNorm4; ring
  have hstep1 : Real.sqrt (s3DistSq (u₀ * u₁) 1) ≤ 2 * δ := by
    have h := sqrt_s3DistSq_triangle (u₀ * u₁) u₀ 1
    have hL : s3DistSq (u₀ * u₁) u₀ = s3DistSq u₁ 1 := by
      simpa using s3DistSq_mul_left u₀ u₁ 1
    rw [hL] at h
    linarith [hb u₀ h0, hb u₁ h1]
  have hstep2 : Real.sqrt (s3DistSq (u₃ * u₂) 1) ≤ 2 * δ := by
    have h := sqrt_s3DistSq_triangle (u₃ * u₂) u₃ 1
    have hL : s3DistSq (u₃ * u₂) u₃ = s3DistSq u₂ 1 := by
      simpa using s3DistSq_mul_left u₃ u₂ 1
    rw [hL] at h
    linarith [hb u₃ h3, hb u₂ h2]
  have htri : Real.sqrt (s3DistSq (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) 1) ≤ 4 * δ := by
    have hR : s3DistSq (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) 1 = s3DistSq (u₀ * u₁) (u₃ * u₂) := by
      have heq : (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) * (u₃ * u₂) = u₀ * u₁ := by group
      have := (s3DistSq_mul_right (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) 1 (u₃ * u₂)).symm
      simpa [heq] using this
    rw [hR]
    have h := sqrt_s3DistSq_triangle (u₀ * u₁) 1 (u₃ * u₂)
    rw [hsym 1 (u₃ * u₂)] at h
    linarith
  have hsq : s3DistSq (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) 1 ≤ (4 * δ) ^ 2 := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg (s3DistSq (u₀ * u₁ * u₂⁻¹ * u₃⁻¹) 1)]) htri
    rwa [Real.sq_sqrt (s3DistSq_nonneg _ _)] at this
  rw [s3DistSq_one_eq] at hsq
  linarith

end SU2BallAndInvHaar

section GenericThreeWayFubiniRP

/-- Pure quadratic discriminant helper: if `0 ≤ C` and `∀ t, 0 ≤ A - 2*t*B + t²*C`, then `B² ≤ A*C`. -/
private lemma sq_le_mul_of_quad {A B C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) : B ^ 2 ≤ A * C := by
  by_cases hC0 : C = 0
  · subst hC0
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad ((A + 1) / (2 * B))
      have h2 : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hne]
      nlinarith
    subst hB0; simp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1 := hquad (B / C)
    have h2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [h2] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by
      have := mul_nonneg h1 hCpos.le
      rwa [div_mul_cancel₀ _ hCpos.ne'] at this
    linarith

/-- **Generic 3-Way Fubini Site-Plane Reflection Positivity Cauchy–Schwarz:**
    For any finite index set `ι` partitioned into `0` (boundary), `1` (positive half), `2` (negative half)
    by `side : ι → Fin 3`, with an involution `σ : ι ≃ ι` fixing `0` and swapping `1 ↔ 2`, and
    link-inversion mask `invMask : ι → Bool` symmetric under `σ` and `false` on `0`,
    defining `reflCfg U i := if invMask i then (U (σ i))⁻¹ else U (σ i)`:
    any positive weight `W U = W_bdy U * W_pos U * W_pos (reflCfg U)` satisfies reflection Cauchy–Schwarz
    `(∫ F * (G ∘ reflCfg) * W)² ≤ (∫ F * (F ∘ reflCfg) * W) * (∫ G * (G ∘ reflCfg) * W)`
    for all bounded measurable `F, G` depending only on `side ≠ 2`. -/
theorem measure_pi_threeWay_rp_cs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (side : ι → Fin 3) (σ : ι ≃ ι) (invMask : ι → Bool)
    (hσ_inv : Function.Involutive σ)
    (hσ_bdy : ∀ i, side i = 0 → σ i = i)
    (hσ_swap : ∀ i, side i = 1 ↔ side (σ i) = 2)
    (hinv_σ : ∀ i, invMask (σ i) = invMask i)
    (hinv_bdy : ∀ i, side i = 0 → invMask i = false)
    (W_bdy W_pos F G : (ι → SU2Mat) → ℝ)
    (hWb_meas : Measurable W_bdy) (hWp_meas : Measurable W_pos)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hWb_bd : ∃ M, ∀ U, |W_bdy U| ≤ M) (hWp_bd : ∃ M, ∀ U, |W_pos U| ≤ M)
    (hF_bd : ∃ M, ∀ U, |F U| ≤ M) (hG_bd : ∃ M, ∀ U, |G U| ≤ M)
    (hWb_nn : ∀ U, 0 ≤ W_bdy U)
    (hWb_loc : ∀ U V, (∀ i, side i = 0 → U i = V i) → W_bdy U = W_bdy V)
    (hWp_loc : ∀ U V, (∀ i, side i ≠ 2 → U i = V i) → W_pos U = W_pos V)
    (hF_loc : ∀ U V, (∀ i, side i ≠ 2 → U i = V i) → F U = F V)
    (hG_loc : ∀ U V, (∀ i, side i ≠ 2 → U i = V i) → G U = G V) :
    let reflCfg : (ι → SU2Mat) → (ι → SU2Mat) :=
      fun U i => if invMask i then (U (σ i))⁻¹ else U (σ i)
    let μ : Measure (ι → SU2Mat) := Measure.pi (fun _ : ι => su2Haar)
    let W : (ι → SU2Mat) → ℝ := fun U => W_bdy U * W_pos U * W_pos (reflCfg U)
    (∫ U, F U * G (reflCfg U) * W U ∂μ) ^ 2 ≤
      (∫ U, F U * F (reflCfg U) * W U ∂μ) * (∫ U, G U * G (reflCfg U) * W U ∂μ) := by
  intro reflCfg μ W
  have hσ_swap' : ∀ i, side i = 2 ↔ side (σ i) = 1 := fun i => by
    have h := hσ_swap (σ i); rw [hσ_inv i] at h; exact h.symm
  let Bdy := {i : ι // side i = 0}
  let Pos := {i : ι // side i = 1}
  let μB : Measure (Bdy → SU2Mat) := Measure.pi (fun _ : Bdy => su2Haar)
  let μP : Measure (Pos → SU2Mat) := Measure.pi (fun _ : Pos => su2Haar)
  haveI : IsProbabilityMeasure μB := by unfold μB; infer_instance
  haveI : IsProbabilityMeasure μP := by unfold μP; infer_instance
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  -- Reassemble `(b, p, q) ∈ (Bdy → SU2Mat) × (Pos → SU2Mat) × (Pos → SU2Mat)` into `ι → SU2Mat`
  let reas : (Bdy → SU2Mat) × (Pos → SU2Mat) × (Pos → SU2Mat) → (ι → SU2Mat) :=
    fun ⟨b, p, q⟩ i =>
      if h0 : side i = 0 then b ⟨i, h0⟩
      else if h1 : side i = 1 then p ⟨i, h1⟩
      else
        have h2 : side i = 2 := by have := (side i).isLt; omega
        if invMask i then (q ⟨σ i, (hσ_swap' i).mp h2⟩)⁻¹ else q ⟨σ i, (hσ_swap' i).mp h2⟩
  have hreas_meas : Measurable reas := by
    refine measurable_pi_lambda _ fun i => ?_
    dsimp only [reas]
    split_ifs with h0 h1 hinv
    · exact (measurable_pi_apply (⟨i, h0⟩ : Bdy)).comp measurable_fst
    · exact (measurable_pi_apply (⟨i, h1⟩ : Pos)).comp (measurable_fst.comp measurable_snd)
    · exact continuous_inv.measurable.comp
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  -- `reas` is measure-preserving from `μB × (μP × μP)` to `μ`
  have hreas_mp : MeasurePreserving reas (μB.prod (μP.prod μP)) μ := by
    refine ⟨hreas_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hreas_meas (MeasurableSet.univ_pi hs)]
    let sB : Bdy → Set SU2Mat := fun i => s i.1
    let sP : Pos → Set SU2Mat := fun i => s i.1
    let sQ : Pos → Set SU2Mat := fun i =>
      if invMask i.1 then Inv.inv ⁻¹' s (σ i.1) else s (σ i.1)
    have hpre : reas ⁻¹' Set.univ.pi s =
        (Set.univ.pi sB) ×ˢ ((Set.univ.pi sP) ×ˢ (Set.univ.pi sQ)) := by
      ext ⟨b, p, q⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, reas, sB, sP, sQ]
      constructor
      · intro h
        refine ⟨fun ⟨i, h0⟩ => by simpa [h0] using h i,
          fun ⟨i, h1⟩ => by
            have h0 : side i ≠ 0 := by omega
            simpa [h0, h1] using h i,
          fun ⟨i, h1⟩ => ?_⟩
        have h2 : side (σ i) = 2 := (hσ_swap i).mp h1
        have h0' : side (σ i) ≠ 0 := by omega
        have h1' : side (σ i) ≠ 1 := by omega
        have hi := h (σ i)
        simp only [h0', h1', ↓reduceDIte, hσ_inv i, hinv_σ i] at hi
        by_cases hinv : invMask i
        · simp only [hinv, ↓reduceIte, Set.mem_preimage] at hi ⊢; exact hi
        · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact hi
      · rintro ⟨hb, hp, hq⟩ i
        split_ifs with h0 h1 hinv
        · exact hb ⟨i, h0⟩
        · exact hp ⟨i, h1⟩
        · have h2 : side i = 2 := by have := (side i).isLt; omega
          have hqi := hq ⟨σ i, (hσ_swap' i).mp h2⟩
          simp only [hinv_σ i, hinv, ↓reduceIte, Set.mem_preimage, hσ_inv i] at hqi
          exact hqi
        · have h2 : side i = 2 := by have := (side i).isLt; omega
          have hqi := hq ⟨σ i, (hσ_swap' i).mp h2⟩
          simp only [hinv_σ i, hinv, Bool.false_eq_true, ↓reduceIte, hσ_inv i] at hqi
          exact hqi
    rw [hpre, Measure.prod_prod, Measure.prod_prod]
    dsimp only [μB, μP]
    rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    -- Match product over `ι` with product over `Bdy`, `Pos`, and `Neg ≃ Pos`
    have hsQ_eq : ∀ j : Pos, su2Haar (sQ j) = su2Haar (s (σ j.1)) := fun j => by
      dsimp only [sQ]
      by_cases hinv : invMask j.1
      · simp only [hinv, ↓reduceIte]
        rw [← Measure.map_apply continuous_inv.measurable (hs (σ j.1)),
          measurePreserving_inv_su2Haar.map_eq]
      · simp [hinv]
    simp_rw [hsQ_eq]
    have hsplit : ∏ i : ι, su2Haar (s i) =
        (∏ i : Bdy, su2Haar (s i.1)) * ((∏ i : Pos, su2Haar (s i.1)) *
          ∏ i : Pos, su2Haar (s (σ i.1))) := by
      have hpart : (Finset.univ : Finset ι) =
          (Finset.univ.filter fun i => side i = 0) ∪
          ((Finset.univ.filter fun i => side i = 1) ∪
           (Finset.univ.filter fun i => side i = 2)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have := (side i).isLt; omega
      have hd1 : Disjoint (Finset.univ.filter fun i => side i = 0)
          ((Finset.univ.filter fun i => side i = 1) ∪ (Finset.univ.filter fun i => side i = 2)) := by
        rw [Finset.disjoint_left]; intro i h0 h12
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h12
        omega
      have hd2 : Disjoint (Finset.univ.filter fun i => side i = 1)
          (Finset.univ.filter fun i => side i = 2) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart]
      rw [Finset.prod_union hd1, Finset.prod_union hd2]
      congr 1
      · exact Finset.prod_subtype (p := fun i => side i = 0)
          (Finset.univ.filter fun i => side i = 0) (by simp) (fun i => su2Haar (s i))
      · congr 1
        · exact Finset.prod_subtype (p := fun i => side i = 1)
            (Finset.univ.filter fun i => side i = 1) (by simp) (fun i => su2Haar (s i))
        · rw [Finset.prod_subtype (p := fun i => side i = 2)
            (Finset.univ.filter fun i => side i = 2) (by simp) (fun i => su2Haar (s i))]
          let e : Pos ≃ {i : ι // side i = 2} :=
            ⟨fun j => ⟨σ j.1, (hσ_swap j.1).mp j.2⟩,
             fun j => ⟨σ j.1, (hσ_swap' j.1).mp j.2⟩,
             fun j => Subtype.ext (hσ_inv j.1),
             fun j => Subtype.ext (hσ_inv j.1)⟩
          exact (Equiv.prod_comp e (fun j : {i : ι // side i = 2} => su2Haar (s j.1))).symm
    exact hsplit.symm
  -- `reflCfg (reas (b, p, q)) = reas (b, q, p)`!
  have hrefl_reas : ∀ b p q, reflCfg (reas (b, p, q)) = reas (b, q, p) := by
    intro b p q
    funext i
    dsimp only [reflCfg, reas]
    by_cases h0 : side i = 0
    · have hinv0 : invMask i = false := hinv_bdy i h0
      simp only [hinv0, Bool.false_eq_true, ↓reduceIte, hσ_bdy i h0, h0, ↓reduceDIte]
    · by_cases h1 : side i = 1
      · have h2s : side (σ i) = 2 := (hσ_swap i).mp h1
        have h0s : side (σ i) ≠ 0 := by omega
        have h1s : side (σ i) ≠ 1 := by omega
        simp only [h1, h0s, h1s, ↓reduceDIte, hinv_σ i, hσ_inv i]
        by_cases hinv : invMask i
        · simp [hinv]
        · simp [hinv]
      · have h2 : side i = 2 := by have := (side i).isLt; omega
        have h1s : side (σ i) = 1 := (hσ_swap' i).mp h2
        simp [h0, h1, h1s]
  -- Evaluate the factored integral `I(H₁, H₂) := ∫ H₁ * (H₂ ∘ reflCfg) * W ∂μ`
  -- as `∫ b, W_bdy(b, 1, 1) * (∫ p, H₁(b, p, 1) * W_pos(b, p, 1)) * (∫ q, H₂(b, q, 1) * W_pos(b, q, 1))`
  let oneP : Pos → SU2Mat := fun _ => 1
  have hfactor : ∀ (H₁ H₂ : (ι → SU2Mat) → ℝ),
      Measurable H₁ → Measurable H₂ →
      (∃ M, ∀ U, |H₁ U| ≤ M) → (∃ M, ∀ U, |H₂ U| ≤ M) →
      (∀ U V, (∀ i, side i ≠ 2 → U i = V i) → H₁ U = H₁ V) →
      (∀ U V, (∀ i, side i ≠ 2 → U i = V i) → H₂ U = H₂ V) →
      ∫ U, H₁ U * H₂ (reflCfg U) * W U ∂μ =
        ∫ b, W_bdy (reas (b, oneP, oneP)) *
          ((∫ p, H₁ (reas (b, p, oneP)) * W_pos (reas (b, p, oneP)) ∂μP) *
           (∫ q, H₂ (reas (b, q, oneP)) * W_pos (reas (b, q, oneP)) ∂μP)) ∂μB := by
    intro H₁ H₂ hH1m hH2m ⟨M1, hM1⟩ ⟨M2, hM2⟩ hH1l hH2l
    obtain ⟨Mb, hMb⟩ := hWb_bd
    obtain ⟨Mp, hMp⟩ := hWp_bd
    have hrefl_m : Measurable reflCfg := by
      refine measurable_pi_lambda _ fun i => ?_
      dsimp only [reflCfg]
      by_cases hinv : invMask i
      · simp only [hinv, ↓reduceIte]; exact continuous_inv.measurable.comp (measurable_pi_apply (σ i))
      · simp only [hinv, Bool.false_eq_true, ↓reduceIte]; exact measurable_pi_apply (σ i)
    have hM10 : 0 ≤ M1 := (abs_nonneg _).trans (hM1 (fun _ => 1))
    have hM20 : 0 ≤ M2 := (abs_nonneg _).trans (hM2 (fun _ => 1))
    have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb (fun _ => 1))
    have hMp0 : 0 ≤ Mp := (abs_nonneg _).trans (hMp (fun _ => 1))
    have hint_all : Integrable (fun x : (Bdy → SU2Mat) × (Pos → SU2Mat) × (Pos → SU2Mat) =>
        H₁ (reas x) * H₂ (reflCfg (reas x)) * W (reas x)) (μB.prod (μP.prod μP)) := by
      refine Integrable.of_bound
        (((hH1m.comp hreas_meas).mul (hH2m.comp (hrefl_m.comp hreas_meas))).mul
          (((hWb_meas.comp hreas_meas).mul (hWp_meas.comp hreas_meas)).mul
            (hWp_meas.comp (hrefl_m.comp hreas_meas)))).aestronglyMeasurable
        (M1 * M2 * (Mb * Mp * Mp)) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (hM1 _) (hM2 _) (abs_nonneg _) hM10)
        (mul_le_mul (mul_le_mul (hMb _) (hMp _) (abs_nonneg _) hMb0) (hMp _) (abs_nonneg _)
          (mul_nonneg hMb0 hMp0)) (by positivity) (mul_nonneg hM10 hM20)
    have hmeas_int : Measurable (fun U => H₁ U * H₂ (reflCfg U) * W U) :=
      (hH1m.mul (hH2m.comp hrefl_m)).mul ((hWb_meas.mul hWp_meas).mul (hWp_meas.comp hrefl_m))
    conv_lhs => rw [← hreas_mp.map_eq]
    rw [integral_map hreas_meas.aemeasurable hmeas_int.aestronglyMeasurable, integral_prod _ hint_all]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    have hagree_bdy : ∀ p q, W_bdy (reas (b, p, q)) = W_bdy (reas (b, oneP, oneP)) := fun p q =>
      hWb_loc _ _ fun i h0 => by simp [reas, h0]
    have hagree_pos : ∀ (H : (ι → SU2Mat) → ℝ),
        (∀ U V, (∀ i, side i ≠ 2 → U i = V i) → H U = H V) →
        ∀ p q, H (reas (b, p, q)) = H (reas (b, p, oneP)) := fun H hHl p q =>
      hHl _ _ fun i hne => by
        dsimp only [reas]
        by_cases h0 : side i = 0
        · simp [h0]
        · have h1 : side i = 1 := by have := (side i).isLt; omega
          simp [h1]
    have hpt : (fun pq : (Pos → SU2Mat) × (Pos → SU2Mat) =>
          H₁ (reas (b, pq)) * H₂ (reflCfg (reas (b, pq))) * W (reas (b, pq))) =
        fun pq => W_bdy (reas (b, oneP, oneP)) *
          ((H₁ (reas (b, pq.1, oneP)) * W_pos (reas (b, pq.1, oneP))) *
           (H₂ (reas (b, pq.2, oneP)) * W_pos (reas (b, pq.2, oneP)))) := by
      funext ⟨p, q⟩
      dsimp only [W]
      rw [hrefl_reas b p q, hagree_bdy p q, hagree_pos H₁ hH1l p q, hagree_pos W_pos hWp_loc p q,
        hagree_pos H₂ hH2l q p, hagree_pos W_pos hWp_loc q p]
      ring
    dsimp only
    rw [hpt, integral_const_mul]
    congr 1
    exact integral_prod_mul (f := fun p => H₁ (reas (b, p, oneP)) * W_pos (reas (b, p, oneP)))
      (g := fun q => H₂ (reas (b, q, oneP)) * W_pos (reas (b, q, oneP)))
  -- Apply `hfactor` to `(F, G)`, `(F, F)`, `(G, G)` and finish by `sq_le_mul_of_quad` on `μB`
  rw [hfactor F G hF_meas hG_meas hF_bd hG_bd hF_loc hG_loc,
      hfactor F F hF_meas hF_meas hF_bd hF_bd hF_loc hF_loc,
      hfactor G G hG_meas hG_meas hG_bd hG_bd hG_loc hG_loc]
  set A : (Bdy → SU2Mat) → ℝ := fun b => ∫ p, F (reas (b, p, oneP)) * W_pos (reas (b, p, oneP)) ∂μP
  set B : (Bdy → SU2Mat) → ℝ := fun b => ∫ q, G (reas (b, q, oneP)) * W_pos (reas (b, q, oneP)) ∂μP
  set w : (Bdy → SU2Mat) → ℝ := fun b => W_bdy (reas (b, oneP, oneP))
  have hw_nn : ∀ b, 0 ≤ w b := fun b => hWb_nn _
  obtain ⟨Mb, hMb⟩ := hWb_bd
  obtain ⟨Mp, hMp⟩ := hWp_bd
  obtain ⟨MF, hMF⟩ := hF_bd
  obtain ⟨MG, hMG⟩ := hG_bd
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb (fun _ => 1))
  have hMp0 : 0 ≤ Mp := (abs_nonneg _).trans (hMp (fun _ => 1))
  have hMF0 : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  have hMG0 : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
  have hA_meas : Measurable A := by
    have hm : Measurable (fun bp : (Bdy → SU2Mat) × (Pos → SU2Mat) =>
        F (reas (bp.1, bp.2, oneP)) * W_pos (reas (bp.1, bp.2, oneP))) :=
      (hF_meas.comp (hreas_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).mul
        (hWp_meas.comp (hreas_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hB_meas : Measurable B := by
    have hm : Measurable (fun bq : (Bdy → SU2Mat) × (Pos → SU2Mat) =>
        G (reas (bq.1, bq.2, oneP)) * W_pos (reas (bq.1, bq.2, oneP))) :=
      (hG_meas.comp (hreas_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).mul
        (hWp_meas.comp (hreas_meas.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hA_bd : ∀ b, |A b| ≤ MF * Mp := fun b => by
    calc |A b| ≤ ∫ p, |F (reas (b, p, oneP)) * W_pos (reas (b, p, oneP))| ∂μP :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _p, MF * Mp ∂μP := by
          refine integral_mono ?_ (integrable_const _) fun p => ?_
          · refine Integrable.of_bound
              ((hF_meas.comp (hreas_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).mul
                (hWp_meas.comp (hreas_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))))).abs.aestronglyMeasurable
              (MF * Mp) (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_mul (hMF _) (hMp _) (abs_nonneg _) hMF0)
          · rw [abs_mul]; exact mul_le_mul (hMF _) (hMp _) (abs_nonneg _) hMF0
      _ = MF * Mp := by rw [integral_const, probReal_univ, one_smul]
  have hB_bd : ∀ b, |B b| ≤ MG * Mp := fun b => by
    calc |B b| ≤ ∫ q, |G (reas (b, q, oneP)) * W_pos (reas (b, q, oneP))| ∂μP :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _q, MG * Mp ∂μP := by
          refine integral_mono ?_ (integrable_const _) fun q => ?_
          · refine Integrable.of_bound
              ((hG_meas.comp (hreas_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).mul
                (hWp_meas.comp (hreas_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))))).abs.aestronglyMeasurable
              (MG * Mp) (Eventually.of_forall fun q => by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_mul (hMG _) (hMp _) (abs_nonneg _) hMG0)
          · rw [abs_mul]; exact mul_le_mul (hMG _) (hMp _) (abs_nonneg _) hMG0
      _ = MG * Mp := by rw [integral_const, probReal_univ, one_smul]
  have hw_meas : Measurable w :=
    hWb_meas.comp (hreas_meas.comp (measurable_id.prodMk (measurable_const :
      Measurable fun _ : Bdy → SU2Mat => (oneP, oneP))))
  have hintAA : Integrable (fun b => w b * (A b * A b)) μB :=
    Integrable.of_bound (hw_meas.mul (hA_meas.mul hA_meas)).aestronglyMeasurable
      (Mb * ((MF * Mp) * (MF * Mp))) (Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hMb _) (mul_le_mul (hA_bd b) (hA_bd b) (abs_nonneg _) (mul_nonneg hMF0 hMp0))
          (by positivity) hMb0)
  have hintAB : Integrable (fun b => w b * (A b * B b)) μB :=
    Integrable.of_bound (hw_meas.mul (hA_meas.mul hB_meas)).aestronglyMeasurable
      (Mb * ((MF * Mp) * (MG * Mp))) (Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hMb _) (mul_le_mul (hA_bd b) (hB_bd b) (abs_nonneg _) (mul_nonneg hMF0 hMp0))
          (by positivity) hMb0)
  have hintBB : Integrable (fun b => w b * (B b * B b)) μB :=
    Integrable.of_bound (hw_meas.mul (hB_meas.mul hB_meas)).aestronglyMeasurable
      (Mb * ((MG * Mp) * (MG * Mp))) (Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hMb _) (mul_le_mul (hB_bd b) (hB_bd b) (abs_nonneg _) (mul_nonneg hMG0 hMp0))
          (by positivity) hMb0)
  refine sq_le_mul_of_quad (integral_nonneg fun b => mul_nonneg (hw_nn b) (mul_self_nonneg (B b))) ?_
  intro t
  have hnn : 0 ≤ ∫ b, w b * (A b - t * B b) ^ 2 ∂μB :=
    integral_nonneg fun b => mul_nonneg (hw_nn b) (sq_nonneg _)
  have hexp : ∫ b, w b * (A b - t * B b) ^ 2 ∂μB =
      (∫ b, w b * (A b * A b) ∂μB) - 2 * t * (∫ b, w b * (A b * B b) ∂μB) +
        t ^ 2 * (∫ b, w b * (B b * B b) ∂μB) := by
    have hpt : (fun b => w b * (A b - t * B b) ^ 2) =
        fun b => (w b * (A b * A b) - 2 * t * (w b * (A b * B b))) +
          t ^ 2 * (w b * (B b * B b)) := by
      funext b; ring
    have h1 : Integrable (fun b => 2 * t * (w b * (A b * B b))) μB := hintAB.const_mul (2 * t)
    have h2 : Integrable (fun b => w b * (A b * A b) - 2 * t * (w b * (A b * B b))) μB :=
      hintAA.sub h1
    have h3 : Integrable (fun b => t ^ 2 * (w b * (B b * B b))) μB := hintBB.const_mul (t ^ 2)
    rw [hpt, integral_add h2 h3, integral_sub hintAA h1, integral_const_mul, integral_const_mul]
  rw [hexp] at hnn
  change 0 ≤ (∫ b, w b * (A b * A b) ∂μB) - 2 * t * (∫ b, w b * (A b * B b) ∂μB) +
      t ^ 2 * (∫ b, w b * (B b * B b) ∂μB)
  exact hnn

end GenericThreeWayFubiniRP

section TemporalGaugeMeasureAndBall

/-- Uncurried edge index for the `2*(2*n)`-slice temporal-gauge 4D torus `T³_L × S¹_{4n}`. -/
abbrev TempEdge (L n : ℕ) [NeZero L] := ZMod (2 * (2 * n)) × (spatialTorus3D L).Edge

/-- Configuration space `TempCfg L n := TempEdge L n → SU2Mat`. -/
abbrev TempCfg (L n : ℕ) [NeZero L] := TempEdge L n → SU2Mat

/-- Product Haar probability measure on `TempCfg L n`. -/
def tempHaar (L n : ℕ) [NeZero L] [NeZero (2 * (2 * n))] : Measure (TempCfg L n) :=
  Measure.pi (fun _ : TempEdge L n => su2Haar)

instance isProbabilityMeasure_tempHaar (L n : ℕ) [NeZero L] [NeZero (2 * (2 * n))] :
    IsProbabilityMeasure (tempHaar L n) := by
  unfold tempHaar; infer_instance

/-- Extract the spatial configuration at time slice `t : ZMod (2 * (2 * n))`. -/
def tempSlice {L n : ℕ} [NeZero L] (U : TempCfg L n) (t : ZMod (2 * (2 * n))) :
    SpatialConfig (spatialTorus3D L) :=
  fun e => U (t, e)

lemma measurable_tempSlice {L n : ℕ} [NeZero L] (t : ZMod (2 * (2 * n))) :
    Measurable (fun U : TempCfg L n => tempSlice U t) :=
  measurable_pi_lambda _ fun e => measurable_pi_apply (t, e)

/-- `4n`-slice periodic temporal-gauge Wilson weight `∏ t, K_β(U_t, U_{t+1})`. -/
def tempGaugeWeight (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) [NeZero (2 * (2 * n))]
    (U : TempCfg L n) : ℝ :=
  ∏ t : ZMod (2 * (2 * n)),
    wilsonTransferKernel (spatialTorus3D L) β (tempSlice U t) (tempSlice U (t + 1))

lemma tempGaugeWeight_pos {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] (β : ℝ) (U : TempCfg L n) :
    0 < tempGaugeWeight L β n U :=
  Finset.prod_pos fun _ _ => wilsonTransferKernel_pos _ _ _ _

lemma measurable_tempGaugeWeight {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] (β : ℝ) :
    Measurable (tempGaugeWeight L β n) :=
  Finset.measurable_prod _ fun t _ =>
    measurable_wilsonTransferKernel_comp (spatialTorus3D L) β
      (measurable_tempSlice t) (measurable_tempSlice (t + 1))

lemma tempGaugeWeight_le {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] (β : ℝ) (U : TempCfg L n) :
    tempGaugeWeight L β n U ≤ kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) := by
  unfold tempGaugeWeight
  calc ∏ t : ZMod (2 * (2 * n)),
        wilsonTransferKernel (spatialTorus3D L) β (tempSlice U t) (tempSlice U (t + 1))
      ≤ ∏ _t : ZMod (2 * (2 * n)), kernelCMax (spatialTorus3D L) |β| :=
        Finset.prod_le_prod (fun t _ => (wilsonTransferKernel_pos _ _ _ _).le)
          (fun t _ => (wilsonTransferKernel_bounds_abs _ _ _ _).2)
    _ = kernelCMax (spatialTorus3D L) |β| ^ Fintype.card (ZMod (2 * (2 * n))) := by simp
    _ = kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)) := by rw [ZMod.card]

/-- Exact action-sum representation of `tempGaugeWeight`:
    `∏ t, K_β(U_t, U_{t+1}) = exp(β * (∑ t, S_sp(U_t) + ∑ t, K_kin(U_t, U_{t+1})))`. -/
theorem tempGaugeWeight_eq_exp_sum {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))]
    (β : ℝ) (U : TempCfg L n) :
    tempGaugeWeight L β n U =
      Real.exp (β * ((∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
        ∑ t : ZMod (2 * (2 * n)), interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)))) := by
  unfold tempGaugeWeight wilsonTransferKernel
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum]
  congr 1
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U (t + 1)) =
      ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * (2 * n))))
      (fun t => spatialWilsonAction (spatialTorus3D L) (tempSlice U t))
  rw [hshift]
  ring

/-- `4n`-slice temporal-gauge partition function `Z_{L, 4n}(β) = ∫ tempGaugeWeight ∂tempHaar`. -/
def tempGaugeZ (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) [NeZero (2 * (2 * n))] : ℝ :=
  ∫ U, tempGaugeWeight L β n U ∂(tempHaar L n)

lemma tempGaugeZ_pos {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] (β : ℝ) :
    0 < tempGaugeZ L β n := by
  have hlb : kernelCMin (spatialTorus3D L) |β| ^ (2 * (2 * n)) ≤ tempGaugeZ L β n := by
    unfold tempGaugeZ
    have hconst : kernelCMin (spatialTorus3D L) |β| ^ (2 * (2 * n)) =
        ∫ _U, kernelCMin (spatialTorus3D L) |β| ^ (2 * (2 * n)) ∂(tempHaar L n) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono (integrable_const _) ?_ fun U => ?_
    · exact Integrable.of_bound (measurable_tempGaugeWeight β).aestronglyMeasurable
        (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
        (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos β U)]
          exact tempGaugeWeight_le β U)
    · unfold tempGaugeWeight
      calc kernelCMin (spatialTorus3D L) |β| ^ (2 * (2 * n))
          = ∏ _t : ZMod (2 * (2 * n)), kernelCMin (spatialTorus3D L) |β| := by simp [ZMod.card]
        _ ≤ ∏ t : ZMod (2 * (2 * n)),
              wilsonTransferKernel (spatialTorus3D L) β (tempSlice U t) (tempSlice U (t + 1)) :=
            Finset.prod_le_prod (fun _ _ => (kernelCMin_pos _ _).le)
              (fun t _ => (wilsonTransferKernel_bounds_abs _ _ _ _).1)
  exact lt_of_lt_of_le (pow_pos (kernelCMin_pos _ _) _) hlb

/-- Normalized expectation under the `4n`-slice temporal-gauge Wilson measure. -/
def tempGaugeExpect (L : ℕ) [NeZero L] (β : ℝ) (n : ℕ) [NeZero (2 * (2 * n))]
    (F : TempCfg L n → ℝ) : ℝ :=
  (∫ U, F U * tempGaugeWeight L β n U ∂(tempHaar L n)) / tempGaugeZ L β n

/-- Cardinality of `(spatialTorus3D L).Edge`: `3 * L ^ 3`. -/
lemma spatialTorus3D_edge_card (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 := by
  change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Cardinality of `(spatialTorus3D L).Plaq`: `3 * L ^ 3`. -/
lemma spatialTorus3D_plaq_card (L : ℕ) [NeZero L] :
    Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 := by
  change Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Small-Ball Partition-Function Lower Bound (`tempGaugeZ_ge_ball`):**
    For `0 < δ ≤ 1` and `0 ≤ β`:
    `((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ (L ^ 3 * (4 * n)) ≤ tempGaugeZ L β n`. -/
theorem tempGaugeZ_ge_ball {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ (L ^ 3 * (4 * n)) ≤
      tempGaugeZ L β n := by
  let B : Set (TempCfg L n) := Set.univ.pi (fun _ : TempEdge L n => su2MatBall δ)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_su2MatBall δ
  set c_wt := Real.exp (β * (6 - 30 * δ ^ 2) * ((L ^ 3 * (4 * n) : ℕ) : ℝ))
  have hpt : ∀ U : TempCfg L n,
      B.indicator (fun _ => c_wt) U ≤ tempGaugeWeight L β n U := by
    intro U
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU, tempGaugeWeight_eq_exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hU_edge : ∀ te : TempEdge L n, U te ∈ su2MatBall δ := fun te => hU te (Set.mem_univ te)
      have hsp : ∀ t : ZMod (2 * (2 * n)),
          ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2) ≤
            spatialWilsonAction (spatialTorus3D L) (tempSlice U t) := fun t => by
        unfold spatialWilsonAction
        have hcard : ((Finset.univ : Finset (spatialTorus3D L).Plaq).card : ℝ) =
            ((3 * L ^ 3 : ℕ) : ℝ) := by
          rw [Finset.card_univ, spatialTorus3D_plaq_card]
        calc ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2)
            = ∑ _p : (spatialTorus3D L).Plaq, (1 - 8 * δ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ p : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p) :=
              Finset.sum_le_sum fun p _ => by
                have h4 := one_sub_halfReTr_plaq4_le hδ0.le
                  (hU_edge (t, (spatialTorus3D L).p0 p))
                  (hU_edge (t, (spatialTorus3D L).p1 p))
                  (hU_edge (t, (spatialTorus3D L).p2 p))
                  (hU_edge (t, (spatialTorus3D L).p3 p))
                unfold plaqHolonomy tempSlice; linarith
      have hkin : ∀ t : ZMod (2 * (2 * n)),
          ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2) ≤
            interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) := fun t => by
        unfold interSliceKinetic
        have hcard : ((Finset.univ : Finset (spatialTorus3D L).Edge).card : ℝ) =
            ((3 * L ^ 3 : ℕ) : ℝ) := by
          rw [Finset.card_univ, spatialTorus3D_edge_card]
        calc ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2)
            = ∑ _e : (spatialTorus3D L).Edge, (1 - 2 * δ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ e : (spatialTorus3D L).Edge, halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹) :=
              Finset.sum_le_sum fun e _ => by
                have h2 := one_sub_halfReTr_mul_inv_le hδ0.le
                  (hU_edge (t, e)) (hU_edge (t + 1, e))
                unfold tempSlice; linarith
      have hcard_t : ((Finset.univ : Finset (ZMod (2 * (2 * n)))).card : ℝ) = ((4 * n : ℕ) : ℝ) := by
        rw [Finset.card_univ, ZMod.card]; push_cast; ring
      have hsum_sp : ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2)) ≤
          ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) := by
        calc ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2))
            = ∑ _t : ZMod (2 * (2 * n)), ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_t]
          _ ≤ ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) :=
              Finset.sum_le_sum fun t _ => hsp t
      have hsum_kin : ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2)) ≤
          ∑ t : ZMod (2 * (2 * n)),
            interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) := by
        calc ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2))
            = ∑ _t : ZMod (2 * (2 * n)), ((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_t]
          _ ≤ ∑ t : ZMod (2 * (2 * n)),
                interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) :=
              Finset.sum_le_sum fun t _ => hkin t
      have halg : (6 - 30 * δ ^ 2) * ((L ^ 3 * (4 * n) : ℕ) : ℝ) =
          ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 8 * δ ^ 2)) +
          ((4 * n : ℕ) : ℝ) * (((3 * L ^ 3 : ℕ) : ℝ) * (1 - 2 * δ ^ 2)) := by
        push_cast; ring
      rw [mul_assoc, halg]
      exact mul_le_mul_of_nonneg_left (add_le_add hsum_sp hsum_kin) hβ
    · rw [Set.indicator_of_notMem hU]
      exact (tempGaugeWeight_pos β U).le
  have hint_W : Integrable (tempGaugeWeight L β n) (tempHaar L n) :=
    Integrable.of_bound (measurable_tempGaugeWeight β).aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos β U)]
        exact tempGaugeWeight_le β U)
  have hmono : (tempHaar L n).real B * c_wt ≤ tempGaugeZ L β n := by
    have hL : (tempHaar L n).real B * c_wt =
        ∫ U, B.indicator (fun _ => c_wt) U ∂(tempHaar L n) := by
      rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul]
    rw [hL]
    exact integral_mono ((integrable_const c_wt).indicator hB_meas) hint_W hpt
  have hvol : ((δ ^ 3 / 16) ^ 3) ^ (L ^ 3 * (4 * n)) ≤ (tempHaar L n).real B := by
    have hpi : tempHaar L n B = ∏ _te : TempEdge L n, su2Haar (su2MatBall δ) := by
      unfold tempHaar B; rw [Measure.pi_pi]
    have hcard : Fintype.card (TempEdge L n) = 3 * (L ^ 3 * (4 * n)) := by
      unfold TempEdge
      rw [Fintype.card_prod, ZMod.card, spatialTorus3D_edge_card]
      ring
    have hreal : (tempHaar L n).real B = ((su2Haar (su2MatBall δ)).toReal) ^ (3 * (L ^ 3 * (4 * n))) := by
      rw [Measure.real, hpi, Finset.prod_const, Finset.card_univ, hcard, ENNReal.toReal_pow]
    rw [hreal, pow_mul ((su2Haar (su2MatBall δ)).toReal) 3 (L ^ 3 * (4 * n))]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (su2Haar_su2MatBall_ge hδ0 hδ1) 3) (L ^ 3 * (4 * n))
  have hexp_eq : Real.exp (β * (6 - 30 * δ ^ 2)) ^ (L ^ 3 * (4 * n)) = c_wt := by
    dsimp only [c_wt]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  calc ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ (L ^ 3 * (4 * n))
      = ((δ ^ 3 / 16) ^ 3) ^ (L ^ 3 * (4 * n)) * c_wt := by rw [mul_pow, hexp_eq]
    _ ≤ (tempHaar L n).real B * c_wt := mul_le_mul_of_nonneg_right hvol (Real.exp_pos _).le
    _ ≤ tempGaugeZ L β n := hmono

end TemporalGaugeMeasureAndBall

section OneDimSiteReflection

/-- Site reflection on `ZMod (2 * M)` fixing `{k, k + M}`: `x ↦ 2 * k - x`. -/
def siteRefl (M : ℕ) (k x : ZMod (2 * M)) : ZMod (2 * M) :=
  2 * k - x

lemma siteRefl_involutive (M : ℕ) (k : ZMod (2 * M)) : Function.Involutive (siteRefl M k) := by
  intro x; unfold siteRefl; ring

lemma siteRefl_add_one (M : ℕ) (k x : ZMod (2 * M)) :
    siteRefl M k (x + 1) = torusReflect M k x := by
  unfold siteRefl torusReflect; ring

lemma torusReflect_add_one (M : ℕ) (k x : ZMod (2 * M)) :
    torusReflect M k x + 1 = siteRefl M k x := by
  unfold siteRefl torusReflect; ring

lemma siteRefl_self (M : ℕ) (k : ZMod (2 * M)) : siteRefl M k k = k := by
  unfold siteRefl; ring

lemma siteRefl_add_half (M : ℕ) (k : ZMod (2 * M)) :
    siteRefl M k (k + (M : ZMod (2 * M))) = k + (M : ZMod (2 * M)) := by
  unfold siteRefl
  have h2M : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
  have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
    have h : ((2 * M : ℕ) : ZMod (2 * M)) = (M : ZMod (2 * M)) + (M : ZMod (2 * M)) := by
      push_cast; ring
    rw [← h, h2M]
  linear_combination -hM2

/-- 3-way site classification on `ZMod (2 * M)` relative to boundary `{k, k + M}`:
    `0` = boundary (`k` or `k + M`), `1` = strictly inside `halfPos M k`, `2` = strictly inside `halfNeg M k`. -/
def siteSide (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M)) : Fin 3 :=
  if x = k ∨ x = k + (M : ZMod (2 * M)) then 0
  else if x ∈ halfPos M k then 1
  else 2

/-- 2-way cell classification on `ZMod (2 * M)` (`1` = `halfPos`, `2` = `halfNeg`). -/
def cellSide (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M)) : Fin 3 :=
  if x ∈ halfPos M k then 1 else 2

lemma siteRefl_eq_self_of_siteSide_zero (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M))
    (h0 : siteSide M k x = 0) : siteRefl M k x = x := by
  unfold siteSide at h0
  split_ifs at h0 with hb hp
  · rcases hb with rfl | rfl
    · exact siteRefl_self M x
    · exact siteRefl_add_half M k
  · exact absurd h0 (by decide)
  · exact absurd h0 (by decide)

lemma mem_halfPos_iff_val_sub_lt (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M)) :
    x ∈ halfPos M k ↔ (x - k).val < M := by
  simp only [halfPos, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hsub : k + (i : ZMod (2 * M)) - k = (i : ZMod (2 * M)) := by ring
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < 2 * M)]
    exact hi
  · intro hlt
    refine ⟨(x - k).val, hlt, ?_⟩
    rw [ZMod.natCast_zmod_val]; ring

lemma siteRefl_mem_halfPos_iff (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M))
    (hnb : ¬ (x = k ∨ x = k + (M : ZMod (2 * M)))) :
    siteRefl M k x ∈ halfPos M k ↔ x ∉ halfPos M k := by
  rw [mem_halfPos_iff_val_sub_lt, mem_halfPos_iff_val_sub_lt]
  have hMpos : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : siteRefl M k x - k = -(x - k) := by unfold siteRefl; ring
  rw [h1]
  have hne0 : x - k ≠ 0 := fun h => hnb (Or.inl (sub_eq_zero.mp h))
  have hval_pos : 0 < (x - k).val := Nat.pos_of_ne_zero fun h0 =>
    hne0 (by rw [← ZMod.natCast_zmod_val (x - k), h0]; simp)
  have hval_neM : (x - k).val ≠ M := fun hM => by
    apply hnb; right
    have : x - k = (M : ZMod (2 * M)) := by
      rw [← ZMod.natCast_zmod_val (x - k), hM]
    linear_combination this
  have hneg : (-(x - k)).val = 2 * M - (x - k).val := by
    rw [ZMod.neg_val']
    have hlt : (x - k).val < 2 * M := (x - k).val_lt
    exact Nat.mod_eq_of_lt (by omega)
  rw [hneg]
  have hlt : (x - k).val < 2 * M := (x - k).val_lt
  omega

lemma siteSide_eq_one_iff_siteRefl_eq_two (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M)) :
    siteSide M k x = 1 ↔ siteSide M k (siteRefl M k x) = 2 := by
  unfold siteSide
  have hb_iff : (siteRefl M k x = k ∨ siteRefl M k x = k + (M : ZMod (2 * M))) ↔
      (x = k ∨ x = k + (M : ZMod (2 * M))) := by
    constructor <;> rintro (h | h)
    · left; have := congrArg (siteRefl M k) h; rwa [siteRefl_involutive, siteRefl_self] at this
    · right; have := congrArg (siteRefl M k) h; rwa [siteRefl_involutive, siteRefl_add_half] at this
    · left; rw [h, siteRefl_self]
    · right; rw [h, siteRefl_add_half]
  by_cases hb : x = k ∨ x = k + (M : ZMod (2 * M))
  · have hb' := hb_iff.mpr hb
    simp [hb, hb']
  · have hb' : ¬ (siteRefl M k x = k ∨ siteRefl M k x = k + (M : ZMod (2 * M))) := mt hb_iff.mp hb
    have hhp := siteRefl_mem_halfPos_iff M k x hb
    by_cases hp : x ∈ halfPos M k
    · have hp' : siteRefl M k x ∉ halfPos M k := fun h => (hhp.mp h) hp
      simp [hb, hb', hp, hp']
    · have hp' : siteRefl M k x ∈ halfPos M k := hhp.mpr hp
      simp [hb, hb', hp, hp']

lemma siteSide_ne_two_of_mem_halfPos (M : ℕ) [NeZero (2 * M)] (k x : ZMod (2 * M))
    (hx : x ∈ halfPos M k) :
    siteSide M k x ≠ 2 ∧ siteSide M k (x + 1) ≠ 2 := by
  constructor
  · unfold siteSide; split_ifs with hb <;> simp_all
  · rw [mem_halfPos_iff_val_sub_lt] at hx
    unfold siteSide
    by_cases hb : x + 1 = k ∨ x + 1 = k + (M : ZMod (2 * M))
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      have hhp : x + 1 ∈ halfPos M k := by
        rw [mem_halfPos_iff_val_sub_lt]
        have hMpos : 0 < 2 * M := Nat.pos_of_ne_zero (NeZero.ne _)
        have h1 : x + 1 - k = (x - k) + 1 := by ring
        rw [h1]
        have hneM : (x - k).val + 1 ≠ M := fun hM => by
          apply hb; right
          have : (x - k) + 1 = (M : ZMod (2 * M)) := by
            rw [← ZMod.natCast_zmod_val (x - k)]
            have hcast : (((x - k).val : ℕ) : ZMod (2 * M)) + 1 =
                (((x - k).val + 1 : ℕ) : ZMod (2 * M)) := by push_cast; ring
            rw [hcast, hM]
          linear_combination this
        have hval : ((x - k) + 1).val = (x - k).val + 1 := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
          have h1lt : 1 < 2 * M ∨ 2 * M = 1 := by omega
          rcases h1lt with hgt | h1eq
          · rw [Nat.mod_eq_of_lt hgt, Nat.mod_eq_of_lt (by omega)]
          · omega
        rw [hval]; omega
      simp [hhp]

/-- Parity embedding `ZMod (2 * m) → ZMod (2 * (2 * m))`: `j ↦ 2 * j + p` (`p : Fin 2`). -/
def parityEmbed (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] (p : Fin 2)
    (j : ZMod (2 * m)) : ZMod (2 * (2 * m)) :=
  2 * (j.val : ZMod (2 * (2 * m))) + (p.val : ZMod (2 * (2 * m)))

/-- Shift choice `kSite m p k' := 2 * k' + p - 1` on `ZMod (2 * (2 * m))` whose site reflection
    matches `torusReflect m k'` on `parityEmbed m p`. -/
def parityKSite (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] (p : Fin 2)
    (k' : ZMod (2 * m)) : ZMod (2 * (2 * m)) :=
  2 * (k'.val : ZMod (2 * (2 * m))) + (p.val : ZMod (2 * (2 * m))) - 1

private lemma two_mul_natCast_mod_eq (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] (n : ℕ) :
    (2 : ZMod (2 * (2 * m))) * ((n % (2 * m) : ℕ) : ZMod (2 * (2 * m))) =
      (2 : ZMod (2 * (2 * m))) * (n : ZMod (2 * (2 * m))) := by
  have hdiv : 2 * m * (n / (2 * m)) + n % (2 * m) = n := Nat.div_add_mod n (2 * m)
  have h4m : ((2 * (2 * m) : ℕ) : ZMod (2 * (2 * m))) = 0 := ZMod.natCast_self (2 * (2 * m))
  have hcast : (n : ZMod (2 * (2 * m))) =
      ((2 * m : ℕ) : ZMod (2 * (2 * m))) * ((n / (2 * m) : ℕ) : ZMod (2 * (2 * m))) +
        ((n % (2 * m) : ℕ) : ZMod (2 * (2 * m))) := by
    conv_lhs => rw [← hdiv]
    push_cast; ring
  calc (2 : ZMod (2 * (2 * m))) * ((n % (2 * m) : ℕ) : ZMod (2 * (2 * m)))
      = (2 : ZMod (2 * (2 * m))) * (n : ZMod (2 * (2 * m))) -
          ((2 * (2 * m) : ℕ) : ZMod (2 * (2 * m))) * ((n / (2 * m) : ℕ) : ZMod (2 * (2 * m))) := by
        rw [hcast]; push_cast; ring
    _ = (2 : ZMod (2 * (2 * m))) * (n : ZMod (2 * (2 * m))) := by rw [h4m, zero_mul, sub_zero]

lemma siteRefl_parityEmbed (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    (p : Fin 2) (k' j : ZMod (2 * m)) :
    siteRefl (2 * m) (parityKSite m p k') (parityEmbed m p j) =
      parityEmbed m p (torusReflect m k' j) := by
  unfold siteRefl parityKSite parityEmbed torusReflect
  have h2m : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hjlt : j.val < 2 * m := j.val_lt
  have hval_tr : (2 * k' - 1 - j : ZMod (2 * m)).val =
      (2 * k'.val + (2 * m - 1) + (2 * m - j.val)) % (2 * m) := by
    have heq : (2 * k' - 1 - j : ZMod (2 * m)) =
        ((2 * k'.val + (2 * m - 1) + (2 * m - j.val) : ℕ) : ZMod (2 * m)) := by
      have h1 : ((2 * m - 1 : ℕ) : ZMod (2 * m)) = -1 := by
        have h : ((2 * m - 1 : ℕ) : ZMod (2 * m)) + 1 = 0 := by
          have ha : (2 * m - 1) + 1 = 2 * m := by omega
          have hc : (((2 * m - 1) + 1 : ℕ) : ZMod (2 * m)) = 0 := by
            rw [ha]; exact ZMod.natCast_self (2 * m)
          push_cast at hc; exact hc
        linear_combination h
      have h2 : ((2 * m - j.val : ℕ) : ZMod (2 * m)) = -j := by
        have h : ((2 * m - j.val : ℕ) : ZMod (2 * m)) + j = 0 := by
          have ha : (2 * m - j.val) + j.val = 2 * m := by omega
          have hc : (((2 * m - j.val) + j.val : ℕ) : ZMod (2 * m)) = 0 := by
            rw [ha]; exact ZMod.natCast_self (2 * m)
          push_cast at hc
          rwa [ZMod.natCast_zmod_val] at hc
        linear_combination h
      push_cast
      rw [h1, h2, ZMod.natCast_zmod_val]
      ring
    rw [heq, ZMod.val_natCast]
  rw [hval_tr, two_mul_natCast_mod_eq]
  have h4m : ((2 * (2 * m) : ℕ) : ZMod (2 * (2 * m))) = 0 := ZMod.natCast_self (2 * (2 * m))
  have hcast1 : ((2 * m - 1 : ℕ) : ZMod (2 * (2 * m))) = (2 * m : ZMod (2 * (2 * m))) - 1 := by
    have ha : (2 * m - 1) + 1 = 2 * m := by omega
    have h : (((2 * m - 1) + 1 : ℕ) : ZMod (2 * (2 * m))) = ((2 * m : ℕ) : ZMod (2 * (2 * m))) :=
      congrArg Nat.cast ha
    push_cast at h; linear_combination h
  have hcast2 : ((2 * m - j.val : ℕ) : ZMod (2 * (2 * m))) =
      (2 * m : ZMod (2 * (2 * m))) - (j.val : ZMod (2 * (2 * m))) := by
    have ha : (2 * m - j.val) + j.val = 2 * m := by omega
    have h : (((2 * m - j.val) + j.val : ℕ) : ZMod (2 * (2 * m))) =
        ((2 * m : ℕ) : ZMod (2 * (2 * m))) := congrArg Nat.cast ha
    push_cast at h; linear_combination h
  push_cast at h4m ⊢
  rw [hcast1, hcast2]
  linear_combination -2 * h4m

lemma siteSide_parityEmbed (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    (p : Fin 2) (k' j : ZMod (2 * m)) :
    siteSide (2 * m) (parityKSite m p k') (parityEmbed m p j) =
      if j ∈ halfPos m k' then 1 else 2 := by
  have h2m : 0 < 2 * m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hklt : k'.val < 2 * m := k'.val_lt
  have hdiff : parityEmbed m p j - parityKSite m p k' =
      2 * ((j - k').val : ZMod (2 * (2 * m))) + 1 := by
    unfold parityEmbed parityKSite
    have hval_sub : (j - k' : ZMod (2 * m)).val = (j.val + (2 * m - k'.val)) % (2 * m) := by
      have heq : (j - k' : ZMod (2 * m)) = ((j.val + (2 * m - k'.val) : ℕ) : ZMod (2 * m)) := by
        have h2 : ((2 * m - k'.val : ℕ) : ZMod (2 * m)) = -k' := by
          have h : ((2 * m - k'.val : ℕ) : ZMod (2 * m)) + k' = 0 := by
            have ha : (2 * m - k'.val) + k'.val = 2 * m := by omega
            have hc : (((2 * m - k'.val) + k'.val : ℕ) : ZMod (2 * m)) = 0 := by
              rw [ha]; exact ZMod.natCast_self (2 * m)
            push_cast at hc
            rwa [ZMod.natCast_zmod_val] at hc
          linear_combination h
        push_cast; rw [h2, ZMod.natCast_zmod_val]; ring
      rw [heq, ZMod.val_natCast]
    rw [hval_sub, two_mul_natCast_mod_eq]
    have h4m : ((2 * (2 * m) : ℕ) : ZMod (2 * (2 * m))) = 0 := ZMod.natCast_self (2 * (2 * m))
    have hcast : ((2 * m - k'.val : ℕ) : ZMod (2 * (2 * m))) =
        (2 * m : ZMod (2 * (2 * m))) - (k'.val : ZMod (2 * (2 * m))) := by
      have ha : (2 * m - k'.val) + k'.val = 2 * m := by omega
      have h : (((2 * m - k'.val) + k'.val : ℕ) : ZMod (2 * (2 * m))) =
          ((2 * m : ℕ) : ZMod (2 * (2 * m))) := congrArg Nat.cast ha
      push_cast at h; linear_combination h
    push_cast at h4m ⊢
    rw [hcast]
    linear_combination -h4m
  have hd_val : (parityEmbed m p j - parityKSite m p k').val = 2 * (j - k').val + 1 := by
    rw [hdiff]
    have hlt : 2 * (j - k').val + 1 < 2 * (2 * m) := by have := (j - k').val_lt; omega
    have hcast : (2 * ((j - k').val : ZMod (2 * (2 * m))) + 1) =
        ((2 * (j - k').val + 1 : ℕ) : ZMod (2 * (2 * m))) := by push_cast; ring
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold siteSide
  have hnb : ¬ (parityEmbed m p j = parityKSite m p k' ∨
      parityEmbed m p j = parityKSite m p k' + ((2 * m : ℕ) : ZMod (2 * (2 * m)))) := by
    rintro (h | h)
    · have h0 : (parityEmbed m p j - parityKSite m p k').val = 0 := by rw [h, sub_self]; simp
      omega
    · have h2 : (parityEmbed m p j - parityKSite m p k').val = 2 * m := by
        rw [h, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have hhp : parityEmbed m p j ∈ halfPos (2 * m) (parityKSite m p k') ↔ j ∈ halfPos m k' := by
    rw [mem_halfPos_iff_val_sub_lt, mem_halfPos_iff_val_sub_lt, hd_val]
    omega
  simp only [hnb, ↓reduceIte, hhp]

end OneDimSiteReflection

section FourAxisRPAndChessboardBounds

/-- Canonical `Fin L → ZMod L` preserving `+ 1`. -/
def finToZMod {L : ℕ} [NeZero L] (x : Fin L) : ZMod L := (x.val : ZMod L)

/-- Canonical `ZMod L → Fin L` inverse to `finToZMod`. -/
def zmodToFin {L : ℕ} [NeZero L] (x : ZMod L) : Fin L := ⟨x.val, x.val_lt⟩

lemma zmodToFin_finToZMod {L : ℕ} [NeZero L] (x : Fin L) : zmodToFin (finToZMod x) = x := by
  apply Fin.ext
  simp [zmodToFin, finToZMod, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]

lemma finToZMod_zmodToFin {L : ℕ} [NeZero L] (x : ZMod L) : finToZMod (zmodToFin x) = x := by
  simp [finToZMod, zmodToFin]

lemma finToZMod_add_one {L : ℕ} [NeZero L] (x : Fin L) :
    finToZMod (x + 1) = finToZMod x + 1 := by
  unfold finToZMod
  have hv : (x + 1).val = (x.val + 1) % L := by
    change (x.val + (1 : Fin L).val) % L = (x.val + 1) % L
    have h1 : (1 : Fin L).val = 1 % L := Fin.val_one' L
    rw [h1, Nat.add_mod_mod]
  rw [hv, ZMod.natCast_mod]
  push_cast; rfl

lemma zmodToFin_add_one {L : ℕ} [NeZero L] (x : ZMod L) :
    zmodToFin (x + 1) = zmodToFin x + 1 := by
  have := finToZMod_add_one (zmodToFin x)
  rw [finToZMod_zmodToFin] at this
  have h2 := congrArg zmodToFin this
  rw [zmodToFin_finToZMod] at h2
  exact h2.symm

/-- Extract coordinate `μ : Fin 3` of a 3D torus site as `ZMod L`. -/
def siteCoord {L : ℕ} [NeZero L] (μ : Fin 3) (s : (spatialTorus3D L).Site) : ZMod L :=
  match μ with
  | ⟨0, _⟩ => finToZMod s.1
  | ⟨1, _⟩ => finToZMod s.2.1
  | ⟨2, _⟩ => finToZMod s.2.2

/-- Update coordinate `μ : Fin 3` of a 3D torus site from `ZMod L`. -/
def updateSiteCoord {L : ℕ} [NeZero L] (μ : Fin 3) (s : (spatialTorus3D L).Site)
    (c : ZMod L) : (spatialTorus3D L).Site :=
  match μ with
  | ⟨0, _⟩ => (zmodToFin c, s.2.1, s.2.2)
  | ⟨1, _⟩ => (s.1, zmodToFin c, s.2.2)
  | ⟨2, _⟩ => (s.1, s.2.1, zmodToFin c)

lemma siteCoord_updateSiteCoord {L : ℕ} [NeZero L] (μ : Fin 3)
    (s : (spatialTorus3D L).Site) (c : ZMod L) :
    siteCoord μ (updateSiteCoord μ s c) = c := by
  fin_cases μ <;> simp [siteCoord, updateSiteCoord, finToZMod_zmodToFin]

lemma updateSiteCoord_updateSiteCoord {L : ℕ} [NeZero L] (μ : Fin 3)
    (s : (spatialTorus3D L).Site) (c₁ c₂ : ZMod L) :
    updateSiteCoord μ (updateSiteCoord μ s c₁) c₂ = updateSiteCoord μ s c₂ := by
  fin_cases μ <;> simp [updateSiteCoord]

lemma updateSiteCoord_siteCoord {L : ℕ} [NeZero L] (μ : Fin 3)
    (s : (spatialTorus3D L).Site) :
    updateSiteCoord μ s (siteCoord μ s) = s := by
  rcases s with ⟨x, y, z⟩
  fin_cases μ <;> simp [siteCoord, updateSiteCoord, zmodToFin_finToZMod]

/-- Spatial edge side classification along axis `μ : Fin 3` at shift `k : ZMod (2 * M)`. -/
def spatialEdgeSide (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (e : (spatialTorus3D (2 * M)).Edge) : Fin 3 :=
  if e.2 = μ then cellSide M k (siteCoord μ e.1) else siteSide M k (siteCoord μ e.1)

/-- Spatial edge reflection along axis `μ : Fin 3` at shift `k : ZMod (2 * M)`. -/
def spatialEdgeReflFun (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (e : (spatialTorus3D (2 * M)).Edge) : (spatialTorus3D (2 * M)).Edge :=
  if e.2 = μ then (updateSiteCoord μ e.1 (torusReflect M k (siteCoord μ e.1)), e.2)
  else (updateSiteCoord μ e.1 (siteRefl M k (siteCoord μ e.1)), e.2)

lemma spatialEdgeReflFun_involutive (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M)) :
    Function.Involutive (spatialEdgeReflFun M μ k) := by
  intro ⟨s, d⟩
  unfold spatialEdgeReflFun
  by_cases hd : d = μ
  · simp only [hd, ↓reduceIte, siteCoord_updateSiteCoord, updateSiteCoord_updateSiteCoord]
    rw [torusReflect_involutive M k, updateSiteCoord_siteCoord]
  · simp only [hd, ↓reduceIte, siteCoord_updateSiteCoord, updateSiteCoord_updateSiteCoord]
    rw [siteRefl_involutive M k, updateSiteCoord_siteCoord]

def spatialEdgeReflEquiv (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M)) :
    (spatialTorus3D (2 * M)).Edge ≃ (spatialTorus3D (2 * M)).Edge :=
  (spatialEdgeReflFun_involutive M μ k).toPerm

/-- Whether spatial plaquette orientation `o : Fin 3` (`0=xy, 1=yz, 2=zx`) contains axis `μ : Fin 3`. -/
def plaqInPlane (μ o : Fin 3) : Bool :=
  decide (o = μ) || decide ((o.val + 1) % 3 = μ.val)

/-- Spatial plaquette side classification along axis `μ : Fin 3` at shift `k : ZMod (2 * M)`. -/
def spatialPlaqSide (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (p : (spatialTorus3D (2 * M)).Plaq) : Fin 3 :=
  if plaqInPlane μ p.2 then cellSide M k (siteCoord μ p.1) else siteSide M k (siteCoord μ p.1)

/-- Spatial plaquette reflection along axis `μ : Fin 3` at shift `k : ZMod (2 * M)`. -/
def spatialPlaqRefl (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (p : (spatialTorus3D (2 * M)).Plaq) : (spatialTorus3D (2 * M)).Plaq :=
  if plaqInPlane μ p.2 then (updateSiteCoord μ p.1 (torusReflect M k (siteCoord μ p.1)), p.2)
  else (updateSiteCoord μ p.1 (siteRefl M k (siteCoord μ p.1)), p.2)

lemma spatialPlaqRefl_involutive (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M)) :
    Function.Involutive (spatialPlaqRefl M μ k) := by
  intro ⟨s, o⟩
  unfold spatialPlaqRefl
  by_cases hp : plaqInPlane μ o = true
  · simp only [hp, ↓reduceIte, siteCoord_updateSiteCoord, updateSiteCoord_updateSiteCoord]
    rw [torusReflect_involutive M k, updateSiteCoord_siteCoord]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, siteCoord_updateSiteCoord, updateSiteCoord_updateSiteCoord]
    rw [siteRefl_involutive M k, updateSiteCoord_siteCoord]

lemma spatialPlaqSide_eq_one_iff_refl_eq_two (M : ℕ) [NeZero (2 * M)] (μ : Fin 3)
    (k : ZMod (2 * M)) (p : (spatialTorus3D (2 * M)).Plaq) :
    spatialPlaqSide M μ k p = 1 ↔ spatialPlaqSide M μ k (spatialPlaqRefl M μ k p) = 2 := by
  rcases p with ⟨s, o⟩
  unfold spatialPlaqSide spatialPlaqRefl
  by_cases hp : plaqInPlane μ o
  · simp only [hp, ↓reduceIte, siteCoord_updateSiteCoord]
    unfold cellSide
    have htr := torusReflect_mem_halfPos_iff M k (siteCoord μ s)
    have hneg := mem_halfNeg_iff_not_mem_halfPos M k (siteCoord μ s)
    by_cases hm : siteCoord μ s ∈ halfPos M k
    · have hm' : torusReflect M k (siteCoord μ s) ∉ halfPos M k := by
        rw [htr, hneg]; exact not_not.mpr hm
      simp [hm, hm']
    · have hm' : torusReflect M k (siteCoord μ s) ∈ halfPos M k := by
        rw [htr, hneg]; exact hm
      simp [hm, hm']
  · simp only [hp, Bool.false_eq_true, ↓reduceIte, siteCoord_updateSiteCoord]
    exact siteSide_eq_one_iff_siteRefl_eq_two M k (siteCoord μ s)

/-- Single-slice spatial reflection operator `Θ_μ` on `SpatialConfig (spatialTorus3D (2 * M))`. -/
def spatialReflSlice (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (U : SpatialConfig (spatialTorus3D (2 * M))) : SpatialConfig (spatialTorus3D (2 * M)) :=
  fun e => if e.2 = μ then (U (spatialEdgeReflFun M μ k e))⁻¹ else U (spatialEdgeReflFun M μ k e)

/-- Exact plaquette-trace covariance under spatial site-reflection `spatialReflSlice`:
    `halfReTr (plaqHolonomy (spatialReflSlice μ k U) p) = halfReTr (plaqHolonomy U (spatialPlaqRefl μ k p))`. -/
theorem halfReTr_plaqHolonomy_spatialRefl (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (U : SpatialConfig (spatialTorus3D (2 * M))) (p : (spatialTorus3D (2 * M)).Plaq) :
    halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (spatialReflSlice M μ k U) p) =
      halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) U (spatialPlaqRefl M μ k p)) := by
  have hcyc1 : ∀ a b c d : SU2Mat,
      halfReTr (a⁻¹ * b * c * d⁻¹) = halfReTr (a * d * c⁻¹ * b⁻¹) := fun a b c d => by
    rw [← halfReTr_inv (a⁻¹ * b * c * d⁻¹)]
    have hinv : (a⁻¹ * b * c * d⁻¹)⁻¹ = d * c⁻¹ * b⁻¹ * a := by group
    rw [hinv, halfReTr_mul_comm (d * c⁻¹ * b⁻¹) a]
    have hassoc : a * (d * c⁻¹ * b⁻¹) = a * d * c⁻¹ * b⁻¹ := by group
    rw [hassoc]
  have hcyc2 : ∀ a b c d : SU2Mat,
      halfReTr (a * b⁻¹ * c⁻¹ * d) = halfReTr (c * b * a⁻¹ * d⁻¹) := fun a b c d => by
    rw [← halfReTr_inv (a * b⁻¹ * c⁻¹ * d)]
    have hinv : (a * b⁻¹ * c⁻¹ * d)⁻¹ = d⁻¹ * c * b * a⁻¹ := by group
    rw [hinv]
    have hassoc1 : d⁻¹ * c * b * a⁻¹ = d⁻¹ * (c * b * a⁻¹) := by group
    rw [hassoc1, halfReTr_mul_comm]
  rcases p with ⟨⟨x, y, z⟩, o⟩
  have hsr_add : ∀ w : Fin (2 * M),
      zmodToFin (siteRefl M k (finToZMod (w + 1))) = zmodToFin (torusReflect M k (finToZMod w)) := fun w => by
    rw [finToZMod_add_one, siteRefl_add_one]
  have htr_add : ∀ w : Fin (2 * M),
      zmodToFin (torusReflect M k (finToZMod w)) + 1 = zmodToFin (siteRefl M k (finToZMod w)) := fun w => by
    rw [← zmodToFin_add_one, torusReflect_add_one]
  fin_cases μ <;> fin_cases o
  · -- μ = 0 (x), o = 0 (xy)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc1 _ _ _ _
  · -- μ = 0 (x), o = 1 (yz, perpendicular)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D]
  · -- μ = 0 (x), o = 2 (zx)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc2 _ _ _ _
  · -- μ = 1 (y), o = 0 (xy)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc2 _ _ _ _
  · -- μ = 1 (y), o = 1 (yz)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc1 _ _ _ _
  · -- μ = 1 (y), o = 2 (zx, perpendicular)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D]
  · -- μ = 2 (z), o = 0 (xy, perpendicular)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D]
  · -- μ = 2 (z), o = 1 (yz)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc2 _ _ _ _
  · -- μ = 2 (z), o = 2 (zx)
    unfold plaqHolonomy spatialReflSlice spatialPlaqRefl spatialEdgeReflFun plaqInPlane
      siteCoord updateSiteCoord
    simp [spatialTorus3D, hsr_add, htr_add]
    exact hcyc1 _ _ _ _

/-- Locality of spatial plaquettes: if `spatialPlaqSide M μ k p = 0`, all 4 edges have `spatialEdgeSide = 0`;
    if `spatialPlaqSide M μ k p ≠ 2`, all 4 edges have `spatialEdgeSide ≠ 2`. -/
lemma spatialPlaq_edges_side (M : ℕ) [NeZero (2 * M)] (μ : Fin 3) (k : ZMod (2 * M))
    (p : (spatialTorus3D (2 * M)).Plaq) :
    (spatialPlaqSide M μ k p = 0 →
      ∀ j : Fin 4, spatialEdgeSide M μ k (plaqEdge (spatialTorus3D (2 * M)) p j) = 0) ∧
    (spatialPlaqSide M μ k p ≠ 2 →
      ∀ j : Fin 4, spatialEdgeSide M μ k (plaqEdge (spatialTorus3D (2 * M)) p j) ≠ 2) := by
  rcases p with ⟨⟨x, y, z⟩, o⟩
  have hcell_ne0 : ∀ c : ZMod (2 * M), cellSide M k c ≠ 0 := fun c => by
    unfold cellSide; split_ifs <;> decide
  have hcell_ne2 : ∀ c : ZMod (2 * M), cellSide M k c ≠ 2 → c ∈ halfPos M k := fun c h => by
    unfold cellSide at h; split_ifs at h with hm
    · exact hm
    · exact absurd rfl h
  have hss := siteSide_ne_two_of_mem_halfPos M k
  constructor
  · intro h0 j
    fin_cases μ <;> fin_cases o <;> fin_cases j <;>
      (simp [spatialPlaqSide, plaqInPlane, spatialEdgeSide, plaqEdge, spatialTorus3D, siteCoord,
        hcell_ne0] at h0 ⊢; try exact h0)
  · intro hne2 j
    fin_cases μ <;> fin_cases o <;> fin_cases j <;>
      simp [spatialPlaqSide, plaqInPlane, spatialEdgeSide, plaqEdge, spatialTorus3D, siteCoord,
        finToZMod_add_one] at hne2 ⊢
    all_goals first
      | exact hne2
      | exact (hss _ (hcell_ne2 _ hne2)).1
      | exact (hss _ (hcell_ne2 _ hne2)).2

/-- **Temporal Site-Plane Reflection Positivity on `TempCfg L n` (`tempGaugeExpect_time_rp_cs`):** -/
theorem tempGaugeExpect_time_rp_cs {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))]
    (β : ℝ) (k : ZMod (2 * (2 * n)))
    (F G : TempCfg L n → ℝ)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ M, ∀ U, |F U| ≤ M) (hG_bd : ∃ M, ∀ U, |G U| ≤ M)
    (hF_loc : ∀ U V, (∀ t e, siteSide (2 * n) k t ≠ 2 → U (t, e) = V (t, e)) → F U = F V)
    (hG_loc : ∀ U V, (∀ t e, siteSide (2 * n) k t ≠ 2 → U (t, e) = V (t, e)) → G U = G V) :
    let reflT : TempCfg L n → TempCfg L n := fun U te => U (siteRefl (2 * n) k te.1, te.2)
    tempGaugeExpect L β n (fun U => F U * G (reflT U)) ^ 2 ≤
      tempGaugeExpect L β n (fun U => F U * F (reflT U)) *
        tempGaugeExpect L β n (fun U => G U * G (reflT U)) := by
  intro reflT
  let side : TempEdge L n → Fin 3 := fun te => siteSide (2 * n) k te.1
  let σ : TempEdge L n ≃ TempEdge L n :=
    { toFun := fun te => (siteRefl (2 * n) k te.1, te.2)
      invFun := fun te => (siteRefl (2 * n) k te.1, te.2)
      left_inv := fun ⟨t, e⟩ => Prod.ext (siteRefl_involutive (2 * n) k t) rfl
      right_inv := fun ⟨t, e⟩ => Prod.ext (siteRefl_involutive (2 * n) k t) rfl }
  let invMask : TempEdge L n → Bool := fun _ => false
  let W_bdy : TempCfg L n → ℝ := fun U =>
    Real.exp (β * ∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 0),
      spatialWilsonAction (spatialTorus3D L) (tempSlice U t))
  let W_pos : TempCfg L n → ℝ := fun U =>
    Real.exp (β * ((∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 1),
      spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
      ∑ t ∈ halfPos (2 * n) k,
        interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))))
  have hWb_meas : Measurable W_bdy :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun p _ => measurable_halfReTr.comp
        ((((measurable_pi_apply (t, (spatialTorus3D L).p0 p)).mul
          (measurable_pi_apply (t, (spatialTorus3D L).p1 p))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p2 p)))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p3 p))))))
  have hWp_meas : Measurable W_pos :=
    Real.continuous_exp.measurable.comp (measurable_const.mul ((Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun p _ => measurable_halfReTr.comp
        ((((measurable_pi_apply (t, (spatialTorus3D L).p0 p)).mul
          (measurable_pi_apply (t, (spatialTorus3D L).p1 p))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p2 p)))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p3 p))))).add
      (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun e _ =>
        measurable_halfReTr.comp ((measurable_pi_apply (t, e)).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t + 1, e)))))))
  have hWb_bd : ∃ M, ∀ U, |W_bdy U| ≤ M := by
    refine ⟨Real.exp (|β| * (2 * (2 * n) * (3 * L ^ 3))), fun U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc |∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 0),
            spatialWilsonAction (spatialTorus3D L) (tempSlice U t)|
        ≤ ∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 0),
            |spatialWilsonAction (spatialTorus3D L) (tempSlice U t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 0), (3 * (L : ℝ) ^ 3) :=
          Finset.sum_le_sum fun t _ => by
            unfold spatialWilsonAction
            calc |∑ p : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)|
                ≤ ∑ p : (spatialTorus3D L).Plaq, |halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
                  have h := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)
                  exact abs_le.mpr ⟨h.1, h.2⟩
              _ = 3 * (L : ℝ) ^ 3 := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, spatialTorus3D_plaq_card]
                  push_cast; ring
      _ ≤ (2 * (2 * (n : ℝ))) * (3 * (L : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (Finset.univ.filter (fun t : ZMod (2 * (2 * n)) => siteSide (2 * n) k t = 0)).card ≤
              2 * (2 * n) := by
            simpa [ZMod.card] using Finset.card_filter_le (Finset.univ : Finset (ZMod (2 * (2 * n)))) _
          exact_mod_cast hle
      _ = 2 * (2 * n) * (3 * L ^ 3) := by ring
  have hWp_bd : ∃ M, ∀ U, |W_pos U| ≤ M := by
    refine ⟨Real.exp (|β| * (2 * (2 * (2 * n)) * (3 * L ^ 3))), fun U => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have hsp_bd : ∀ t, |spatialWilsonAction (spatialTorus3D L) (tempSlice U t)| ≤ 3 * (L : ℝ) ^ 3 := fun t => by
      unfold spatialWilsonAction
      calc |∑ p : (spatialTorus3D L).Plaq, halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)|
          ≤ ∑ p : (spatialTorus3D L).Plaq, |halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : (spatialTorus3D L).Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
            have h := halfReTr_mem_Icc (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)
            exact abs_le.mpr ⟨h.1, h.2⟩
        _ = 3 * (L : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, spatialTorus3D_plaq_card]
            push_cast; ring
    have hkin_bd : ∀ t, |interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))| ≤
        3 * (L : ℝ) ^ 3 := fun t => by
      unfold interSliceKinetic
      calc |∑ e : (spatialTorus3D L).Edge, halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)|
          ≤ ∑ e : (spatialTorus3D L).Edge, |halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : (spatialTorus3D L).Edge, (1 : ℝ) := Finset.sum_le_sum fun e _ => by
            have h := halfReTr_mem_Icc (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)
            exact abs_le.mpr ⟨h.1, h.2⟩
        _ = 3 * (L : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, spatialTorus3D_edge_card]
            push_cast; ring
    have h1 : |∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 1),
          spatialWilsonAction (spatialTorus3D L) (tempSlice U t)| ≤
        2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) := by
      calc _ ≤ ∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 1), (3 * (L : ℝ) ^ 3) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hsp_bd t)
        _ ≤ 2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.filter (fun t : ZMod (2 * (2 * n)) => siteSide (2 * n) k t = 1)).card ≤
                2 * (2 * n) := by
              simpa [ZMod.card] using Finset.card_filter_le (Finset.univ : Finset (ZMod (2 * (2 * n)))) _
            exact_mod_cast hle
    have h2 : |∑ t ∈ halfPos (2 * n) k,
          interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))| ≤
        2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) := by
      calc _ ≤ ∑ t ∈ halfPos (2 * n) k, (3 * (L : ℝ) ^ 3) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hkin_bd t)
        _ ≤ 2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (halfPos (2 * n) k).card ≤ 2 * (2 * n) := by
              simpa [ZMod.card] using Finset.card_le_univ (halfPos (2 * n) k)
            exact_mod_cast hle
    calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) + 2 * (2 * (n : ℝ)) * (3 * (L : ℝ) ^ 3) := add_le_add h1 h2
      _ = 2 * (2 * (2 * n)) * (3 * L ^ 3) := by ring
  -- Weight factorization `tempGaugeWeight L β n U = W_bdy U * W_pos U * W_pos (reflT U)`
  have hW_eq : ∀ U : TempCfg L n, tempGaugeWeight L β n U = W_bdy U * W_pos U * W_pos (reflT U) := by
    intro U
    rw [tempGaugeWeight_eq_exp_sum]
    dsimp only [W_bdy, W_pos]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    -- Split spatial sum into sides 0, 1, 2
    have hsp_split : ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) =
        (∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 0),
          spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
        (∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 1),
          spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
        (∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 2),
          spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) := by
      have hpart : (Finset.univ : Finset (ZMod (2 * (2 * n)))) =
          (Finset.univ.filter fun t => siteSide (2 * n) k t = 0) ∪
          ((Finset.univ.filter fun t => siteSide (2 * n) k t = 1) ∪
           (Finset.univ.filter fun t => siteSide (2 * n) k t = 2)) := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have := (siteSide (2 * n) k t).isLt; omega
      have hd1 : Disjoint (Finset.univ.filter fun t => siteSide (2 * n) k t = 0)
          ((Finset.univ.filter fun t => siteSide (2 * n) k t = 1) ∪
           (Finset.univ.filter fun t => siteSide (2 * n) k t = 2)) := by
        rw [Finset.disjoint_left]; intro t h0 h12
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h12; omega
      have hd2 : Disjoint (Finset.univ.filter fun t => siteSide (2 * n) k t = 1)
          (Finset.univ.filter fun t => siteSide (2 * n) k t = 2) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, add_assoc]
    have hsp_refl : ∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 1),
          spatialWilsonAction (spatialTorus3D L) (tempSlice (reflT U) t) =
        ∑ t ∈ Finset.univ.filter (fun t => siteSide (2 * n) k t = 2),
          spatialWilsonAction (spatialTorus3D L) (tempSlice U t) := by
      refine Finset.sum_bij (fun t _ => siteRefl (2 * n) k t)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact (siteSide_eq_one_iff_siteRefl_eq_two (2 * n) k t).mp ht)
        (fun t₁ _ t₂ _ h => (siteRefl_involutive (2 * n) k).injective h)
        (fun t ht => ⟨siteRefl (2 * n) k t, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          have h := (siteSide_eq_one_iff_siteRefl_eq_two (2 * n) k (siteRefl (2 * n) k t)).mpr
            (by rwa [siteRefl_involutive])
          exact h, siteRefl_involutive (2 * n) k t⟩)
        (fun t _ => rfl)
    -- Split kinetic sum into `halfPos` and `halfNeg`
    have hkin_split : ∑ t : ZMod (2 * (2 * n)),
          interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) =
        (∑ t ∈ halfPos (2 * n) k,
          interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))) +
        (∑ t ∈ halfNeg (2 * n) k,
          interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1))) := by
      have hunion : (Finset.univ : Finset (ZMod (2 * (2 * n)))) =
          halfPos (2 * n) k ∪ halfNeg (2 * n) k := by
        ext t; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
        by_cases h : t ∈ halfPos (2 * n) k
        · exact Or.inl h
        · exact Or.inr ((mem_halfNeg_iff_not_mem_halfPos (2 * n) k t).mpr h)
      conv_lhs => rw [hunion]
      exact Finset.sum_union (halfPos_disjoint_halfNeg (2 * n) k)
    have hkin_refl : ∑ t ∈ halfPos (2 * n) k,
          interSliceKinetic (spatialTorus3D L) (tempSlice (reflT U) t) (tempSlice (reflT U) (t + 1)) =
        ∑ t ∈ halfNeg (2 * n) k,
          interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) := by
      refine Finset.sum_bij (fun t _ => torusReflect (2 * n) k t)
        (fun t ht => (torusReflect_mem_halfNeg_iff (2 * n) k t).mpr ht)
        (fun t₁ _ t₂ _ h => (torusReflect_involutive (2 * n) k).injective h)
        (fun t ht => ⟨torusReflect (2 * n) k t, (torusReflect_mem_halfPos_iff (2 * n) k t).mpr ht,
          torusReflect_involutive (2 * n) k t⟩)
        (fun t _ => by
          unfold interSliceKinetic tempSlice reflT
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [siteRefl_add_one, ← torusReflect_add_one (2 * n) k t,
            ← halfReTr_inv (U (torusReflect (2 * n) k t + 1, e) * (U (torusReflect (2 * n) k t, e))⁻¹),
            mul_inv_rev, inv_inv])
    rw [hsp_split, hkin_split, hsp_refl, hkin_refl]
    ring
  have hCS := measure_pi_threeWay_rp_cs side σ invMask
    (fun ⟨t, e⟩ => Prod.ext (siteRefl_involutive (2 * n) k t) rfl)
    (fun ⟨t, e⟩ h0 => Prod.ext (siteRefl_eq_self_of_siteSide_zero (2 * n) k t h0) rfl)
    (fun ⟨t, e⟩ => siteSide_eq_one_iff_siteRefl_eq_two (2 * n) k t)
    (fun _ => rfl) (fun _ _ => rfl)
    W_bdy W_pos F G hWb_meas hWp_meas hF_meas hG_meas hWb_bd hWp_bd hF_bd hG_bd
    (fun _ => (Real.exp_pos _).le)
    (fun U V h => by
      dsimp only [W_bdy]
      refine congrArg Real.exp (congrArg (β * ·) (Finset.sum_congr rfl fun t ht => ?_))
      have h0 : siteSide (2 * n) k t = 0 := (Finset.mem_filter.mp ht).2
      have hslice : tempSlice U t = tempSlice V t := funext fun e => h (t, e) h0
      rw [hslice])
    (fun U V h => by
      dsimp only [W_pos]
      refine congrArg Real.exp (congrArg (β * ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t ht => ?_) (Finset.sum_congr rfl fun t ht => ?_)))
      · have h1 : siteSide (2 * n) k t = 1 := (Finset.mem_filter.mp ht).2
        have hslice : tempSlice U t = tempSlice V t := funext fun e => h (t, e) (by dsimp only [side]; omega)
        rw [hslice]
      · have hne := siteSide_ne_two_of_mem_halfPos (2 * n) k t ht
        have hs1 : tempSlice U t = tempSlice V t := funext fun e => h (t, e) hne.1
        have hs2 : tempSlice U (t + 1) = tempSlice V (t + 1) := funext fun e => h (t + 1, e) hne.2
        rw [hs1, hs2])
    (fun U V h => hF_loc U V fun t e hne => h (t, e) hne)
    (fun U V h => hG_loc U V fun t e hne => h (t, e) hne)
  unfold tempGaugeExpect
  rw [div_pow, div_mul_div_comm, sq (tempGaugeZ L β n)]
  refine div_le_div_of_nonneg_right ?_ (mul_self_nonneg _)
  have hrefl_eq : ∀ U : TempCfg L n, (fun i : TempEdge L n => if invMask i = true then (U (σ i))⁻¹ else U (σ i)) =
      reflT U := fun U => by funext ⟨t, e⟩; rfl
  simp only [hrefl_eq, ← hW_eq] at hCS
  exact hCS

/-- **Spatial Site-Plane Reflection Positivity on `TempCfg (2 * M) n` (`tempGaugeExpect_spatial_rp_cs`):** -/
theorem tempGaugeExpect_spatial_rp_cs {M n : ℕ} [NeZero (2 * M)] [NeZero (2 * (2 * n))]
    (β : ℝ) (μ : Fin 3) (k : ZMod (2 * M))
    (F G : TempCfg (2 * M) n → ℝ)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ M0, ∀ U, |F U| ≤ M0) (hG_bd : ∃ M0, ∀ U, |G U| ≤ M0)
    (hF_loc : ∀ U V, (∀ t e, spatialEdgeSide M μ k e ≠ 2 → U (t, e) = V (t, e)) → F U = F V)
    (hG_loc : ∀ U V, (∀ t e, spatialEdgeSide M μ k e ≠ 2 → U (t, e) = V (t, e)) → G U = G V) :
    let reflS : TempCfg (2 * M) n → TempCfg (2 * M) n :=
      fun U te => if te.2.2 = μ then (U (te.1, spatialEdgeReflFun M μ k te.2))⁻¹
        else U (te.1, spatialEdgeReflFun M μ k te.2)
    tempGaugeExpect (2 * M) β n (fun U => F U * G (reflS U)) ^ 2 ≤
      tempGaugeExpect (2 * M) β n (fun U => F U * F (reflS U)) *
        tempGaugeExpect (2 * M) β n (fun U => G U * G (reflS U)) := by
  intro reflS
  let side : TempEdge (2 * M) n → Fin 3 := fun te => spatialEdgeSide M μ k te.2
  let σ : TempEdge (2 * M) n ≃ TempEdge (2 * M) n :=
    { toFun := fun te => (te.1, spatialEdgeReflFun M μ k te.2)
      invFun := fun te => (te.1, spatialEdgeReflFun M μ k te.2)
      left_inv := fun ⟨t, e⟩ => Prod.ext rfl (spatialEdgeReflFun_involutive M μ k e)
      right_inv := fun ⟨t, e⟩ => Prod.ext rfl (spatialEdgeReflFun_involutive M μ k e) }
  let invMask : TempEdge (2 * M) n → Bool := fun te => decide (te.2.2 = μ)
  have hσ_bdy : ∀ te : TempEdge (2 * M) n, side te = 0 → σ te = te := by
    rintro ⟨t, s, d⟩ h0
    dsimp only [side, spatialEdgeSide] at h0
    by_cases hd : d = μ
    · simp only [hd, ↓reduceIte, cellSide] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
    · simp only [hd, ↓reduceIte] at h0
      dsimp only [σ, Equiv.coe_fn_mk, spatialEdgeReflFun]
      simp only [hd, ↓reduceIte, siteRefl_eq_self_of_siteSide_zero M k _ h0, updateSiteCoord_siteCoord]
  have hσ_swap : ∀ te : TempEdge (2 * M) n, side te = 1 ↔ side (σ te) = 2 := by
    rintro ⟨t, s, d⟩
    dsimp only [side, spatialEdgeSide, σ, Equiv.coe_fn_mk, spatialEdgeReflFun]
    by_cases hd : d = μ
    · simp only [hd, ↓reduceIte, siteCoord_updateSiteCoord]
      unfold cellSide
      have htr := torusReflect_mem_halfPos_iff M k (siteCoord μ s)
      have hneg := mem_halfNeg_iff_not_mem_halfPos M k (siteCoord μ s)
      by_cases hm : siteCoord μ s ∈ halfPos M k
      · have hm' : torusReflect M k (siteCoord μ s) ∉ halfPos M k := by
          rw [htr, hneg]; exact not_not.mpr hm
        simp [hm, hm']
      · have hm' : torusReflect M k (siteCoord μ s) ∈ halfPos M k := by
          rw [htr, hneg]; exact hm
        simp [hm, hm']
    · simp only [hd, ↓reduceIte, siteCoord_updateSiteCoord]
      exact siteSide_eq_one_iff_siteRefl_eq_two M k (siteCoord μ s)
  have hinv_σ : ∀ te : TempEdge (2 * M) n, invMask (σ te) = invMask te := by
    rintro ⟨t, s, d⟩
    dsimp only [invMask, σ, Equiv.coe_fn_mk, spatialEdgeReflFun]
    by_cases hd : d = μ <;> simp [hd]
  have hinv_bdy : ∀ te : TempEdge (2 * M) n, side te = 0 → invMask te = false := by
    rintro ⟨t, s, d⟩ h0
    dsimp only [side, spatialEdgeSide] at h0
    dsimp only [invMask]
    by_cases hd : d = μ
    · simp only [hd, ↓reduceIte, cellSide] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
    · simp [hd]
  let W_bdy : TempCfg (2 * M) n → ℝ := fun U =>
    Real.exp (β * ((∑ t : ZMod (2 * (2 * n)),
        ∑ p ∈ Finset.univ.filter (fun p => spatialPlaqSide M μ k p = 0),
          halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)) +
      ∑ t : ZMod (2 * (2 * n)),
        ∑ e ∈ Finset.univ.filter (fun e => spatialEdgeSide M μ k e = 0),
          halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)))
  let W_pos : TempCfg (2 * M) n → ℝ := fun U =>
    Real.exp (β * ((∑ t : ZMod (2 * (2 * n)),
        ∑ p ∈ Finset.univ.filter (fun p => spatialPlaqSide M μ k p = 1),
          halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)) +
      ∑ t : ZMod (2 * (2 * n)),
        ∑ e ∈ Finset.univ.filter (fun e => spatialEdgeSide M μ k e = 1),
          halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)))
  have hWb_meas : Measurable W_bdy :=
    Real.continuous_exp.measurable.comp (measurable_const.mul ((Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun p _ => measurable_halfReTr.comp
        ((((measurable_pi_apply (t, (spatialTorus3D (2 * M)).p0 p)).mul
          (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p1 p))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p2 p)))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p3 p))))).add
      (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun e _ =>
        measurable_halfReTr.comp ((measurable_pi_apply (t, e)).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t + 1, e)))))))
  have hWp_meas : Measurable W_pos :=
    Real.continuous_exp.measurable.comp (measurable_const.mul ((Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun p _ => measurable_halfReTr.comp
        ((((measurable_pi_apply (t, (spatialTorus3D (2 * M)).p0 p)).mul
          (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p1 p))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p2 p)))).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D (2 * M)).p3 p))))).add
      (Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun e _ =>
        measurable_halfReTr.comp ((measurable_pi_apply (t, e)).mul
          (continuous_inv.measurable.comp (measurable_pi_apply (t + 1, e)))))))
  have hbd_gen : ∀ (Pset : Finset (spatialTorus3D (2 * M)).Plaq)
      (Eset : Finset (spatialTorus3D (2 * M)).Edge) (U : TempCfg (2 * M) n),
      |Real.exp (β * ((∑ t : ZMod (2 * (2 * n)),
          ∑ p ∈ Pset, halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)) +
        ∑ t : ZMod (2 * (2 * n)),
          ∑ e ∈ Eset, halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)))| ≤
        Real.exp (|β| * ((2 * (2 * n) : ℝ) * (Pset.card + Eset.card))) := fun Pset Eset U => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    have h1 : |∑ t : ZMod (2 * (2 * n)),
        ∑ p ∈ Pset, halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)| ≤
        (2 * (2 * n) : ℝ) * Pset.card := by
      calc _ ≤ ∑ t : ZMod (2 * (2 * n)), ∑ p ∈ Pset,
            |halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _t : ZMod (2 * (2 * n)), ∑ _p ∈ Pset, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun p _ =>
              abs_le.mpr (halfReTr_mem_Icc _)
        _ = (2 * (2 * n) : ℝ) * Pset.card := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
            push_cast; ring
    have h2 : |∑ t : ZMod (2 * (2 * n)),
        ∑ e ∈ Eset, halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)| ≤
        (2 * (2 * n) : ℝ) * Eset.card := by
      calc _ ≤ ∑ t : ZMod (2 * (2 * n)), ∑ e ∈ Eset,
            |halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _t : ZMod (2 * (2 * n)), ∑ _e ∈ Eset, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun e _ =>
              abs_le.mpr (halfReTr_mem_Icc _)
        _ = (2 * (2 * n) : ℝ) * Eset.card := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
            push_cast; ring
    linarith [abs_add_le
      (∑ t : ZMod (2 * (2 * n)), ∑ p ∈ Pset, halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p))
      (∑ t : ZMod (2 * (2 * n)), ∑ e ∈ Eset, halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹))]
  have hWb_bd : ∃ M0, ∀ U, |W_bdy U| ≤ M0 := ⟨_, hbd_gen _ _⟩
  have hWp_bd : ∃ M0, ∀ U, |W_pos U| ≤ M0 := ⟨_, hbd_gen _ _⟩
  -- Weight factorization `tempGaugeWeight (2 * M) β n U = W_bdy U * W_pos U * W_pos (reflS U)`
  have hW_eq : ∀ U : TempCfg (2 * M) n, tempGaugeWeight (2 * M) β n U = W_bdy U * W_pos U * W_pos (reflS U) := by
    intro U
    rw [tempGaugeWeight_eq_exp_sum]
    dsimp only [W_bdy, W_pos]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hslice_refl : ∀ t, tempSlice (reflS U) t = spatialReflSlice M μ k (tempSlice U t) := fun t => rfl
    have hsp_t : ∀ t : ZMod (2 * (2 * n)),
        spatialWilsonAction (spatialTorus3D (2 * M)) (tempSlice U t) =
          (∑ p ∈ Finset.univ.filter (fun p => spatialPlaqSide M μ k p = 0),
            halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)) +
          (∑ p ∈ Finset.univ.filter (fun p => spatialPlaqSide M μ k p = 1),
            halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice U t) p)) +
          (∑ p ∈ Finset.univ.filter (fun p => spatialPlaqSide M μ k p = 1),
            halfReTr (plaqHolonomy (spatialTorus3D (2 * M)) (tempSlice (reflS U) t) p)) := fun t => by
      unfold spatialWilsonAction
      have hpart : (Finset.univ : Finset (spatialTorus3D (2 * M)).Plaq) =
          (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 0) ∪
          ((Finset.univ.filter fun p => spatialPlaqSide M μ k p = 1) ∪
           (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 2)) := by
        ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have := (spatialPlaqSide M μ k p).isLt; omega
      have hd1 : Disjoint (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 0)
          ((Finset.univ.filter fun p => spatialPlaqSide M μ k p = 1) ∪
           (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 2)) := by
        rw [Finset.disjoint_left]; intro p h0 h12
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h12; omega
      have hd2 : Disjoint (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 1)
          (Finset.univ.filter fun p => spatialPlaqSide M μ k p = 2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      refine congrArg₂ (· + ·) rfl ?_
      symm
      refine Finset.sum_bij (fun p _ => spatialPlaqRefl M μ k p)
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (spatialPlaqSide_eq_one_iff_refl_eq_two M μ k p).mp hp)
        (fun p₁ _ p₂ _ h => (spatialPlaqRefl_involutive M μ k).injective h)
        (fun p hp => ⟨spatialPlaqRefl M μ k p, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (spatialPlaqSide_eq_one_iff_refl_eq_two M μ k (spatialPlaqRefl M μ k p)).mpr
            (by rwa [spatialPlaqRefl_involutive]),
          spatialPlaqRefl_involutive M μ k p⟩)
        (fun p _ => by
          rw [hslice_refl t]
          exact halfReTr_plaqHolonomy_spatialRefl M μ k (tempSlice U t) p)
    have hkin_t : ∀ t : ZMod (2 * (2 * n)),
        interSliceKinetic (spatialTorus3D (2 * M)) (tempSlice U t) (tempSlice U (t + 1)) =
          (∑ e ∈ Finset.univ.filter (fun e => spatialEdgeSide M μ k e = 0),
            halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)) +
          (∑ e ∈ Finset.univ.filter (fun e => spatialEdgeSide M μ k e = 1),
            halfReTr (tempSlice U t e * (tempSlice U (t + 1) e)⁻¹)) +
          (∑ e ∈ Finset.univ.filter (fun e => spatialEdgeSide M μ k e = 1),
            halfReTr (tempSlice (reflS U) t e * (tempSlice (reflS U) (t + 1) e)⁻¹)) := fun t => by
      unfold interSliceKinetic
      have hpart : (Finset.univ : Finset (spatialTorus3D (2 * M)).Edge) =
          (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 0) ∪
          ((Finset.univ.filter fun e => spatialEdgeSide M μ k e = 1) ∪
           (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 2)) := by
        ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have := (spatialEdgeSide M μ k e).isLt; omega
      have hd1 : Disjoint (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 0)
          ((Finset.univ.filter fun e => spatialEdgeSide M μ k e = 1) ∪
           (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 2)) := by
        rw [Finset.disjoint_left]; intro e h0 h12
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h12; omega
      have hd2 : Disjoint (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 1)
          (Finset.univ.filter fun e => spatialEdgeSide M μ k e = 2) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      refine congrArg₂ (· + ·) rfl ?_
      symm
      refine Finset.sum_bij (fun e _ => spatialEdgeReflFun M μ k e)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact (hσ_swap (t, e)).mp he)
        (fun e₁ _ e₂ _ h => (spatialEdgeReflFun_involutive M μ k).injective h)
        (fun e he => ⟨spatialEdgeReflFun M μ k e, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have h := (hσ_swap (t, spatialEdgeReflFun M μ k e)).mpr
            (by
              change spatialEdgeSide M μ k (spatialEdgeReflFun M μ k (spatialEdgeReflFun M μ k e)) = 2
              rw [spatialEdgeReflFun_involutive M μ k]; exact he)
          exact h, spatialEdgeReflFun_involutive M μ k e⟩)
        (fun e _ => by
          dsimp only [tempSlice, reflS]
          by_cases hd : e.2 = μ
          · simp only [hd, ↓reduceIte]
            exact halfReTr_inv_mul_inv_inv _ _
          · simp only [hd, ↓reduceIte])
    simp_rw [hsp_t, hkin_t, Finset.sum_add_distrib]
    ring
  have hCS := measure_pi_threeWay_rp_cs side σ invMask
    (fun ⟨t, e⟩ => Prod.ext rfl (spatialEdgeReflFun_involutive M μ k e))
    hσ_bdy hσ_swap hinv_σ hinv_bdy
    W_bdy W_pos F G hWb_meas hWp_meas hF_meas hG_meas hWb_bd hWp_bd hF_bd hG_bd
    (fun _ => (Real.exp_pos _).le)
    (fun U V h => by
      dsimp only [W_bdy]
      refine congrArg Real.exp (congrArg (β * ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_)
        (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e he => ?_)))
      · have h0 : spatialPlaqSide M μ k p = 0 := (Finset.mem_filter.mp hp).2
        have hedges := (spatialPlaq_edges_side M μ k p).1 h0
        unfold plaqHolonomy tempSlice
        rw [h (t, _) (hedges ⟨0, by omega⟩), h (t, _) (hedges ⟨1, by omega⟩),
            h (t, _) (hedges ⟨2, by omega⟩), h (t, _) (hedges ⟨3, by omega⟩)]
      · have h0 : spatialEdgeSide M μ k e = 0 := (Finset.mem_filter.mp he).2
        unfold tempSlice
        rw [h (t, e) h0, h (t + 1, e) h0])
    (fun U V h => by
      dsimp only [W_pos]
      refine congrArg Real.exp (congrArg (β * ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_)
        (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e he => ?_)))
      · have h1 : spatialPlaqSide M μ k p = 1 := (Finset.mem_filter.mp hp).2
        have hedges := (spatialPlaq_edges_side M μ k p).2 (by omega)
        unfold plaqHolonomy tempSlice
        rw [h (t, _) (hedges ⟨0, by omega⟩), h (t, _) (hedges ⟨1, by omega⟩),
            h (t, _) (hedges ⟨2, by omega⟩), h (t, _) (hedges ⟨3, by omega⟩)]
      · have h1 : spatialEdgeSide M μ k e = 1 := (Finset.mem_filter.mp he).2
        have hne : side (t, e) ≠ 2 := by dsimp only [side]; omega
        have hne' : side (t + 1, e) ≠ 2 := by dsimp only [side]; omega
        unfold tempSlice
        rw [h (t, e) hne, h (t + 1, e) hne'])
    (fun U V h => hF_loc U V fun t e hne => h (t, e) hne)
    (fun U V h => hG_loc U V fun t e hne => h (t, e) hne)
  unfold tempGaugeExpect
  rw [div_pow, div_mul_div_comm, sq (tempGaugeZ (2 * M) β n)]
  refine div_le_div_of_nonneg_right ?_ (mul_self_nonneg _)
  have hrefl_eq : ∀ U : TempCfg (2 * M) n, (fun i : TempEdge (2 * M) n =>
      if invMask i = true then (U (σ i))⁻¹ else U (σ i)) = reflS U := fun U => by
    funext ⟨t, e⟩; dsimp only [invMask, σ, Equiv.coe_fn_mk, reflS]
    by_cases hd : e.2 = μ <;> simp [hd]
  simp only [hrefl_eq, ← hW_eq] at hCS
  exact hCS

end FourAxisRPAndChessboardBounds

section ChessboardProbabilityBounds

/-- Explicit universal chessboard constant `C_chess = 16 * exp(1/3) * 30^(3/2) ≈ 3669.2`. -/
def C_chess : ℝ := 16 * Real.exp (1 / 3 : ℝ) * (30 : ℝ) ^ ((3 : ℝ) / 2)

lemma C_chess_pos : 0 < C_chess := by
  unfold C_chess; positivity

/-- Indicator of a single spatial plaquette `(t, p)` having defect `> ε₁` on `TempCfg L n`. -/
def indBadPlaq {L n : ℕ} [NeZero L] (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D L).Plaq)
    (ε₁ : ℝ) (U : TempCfg L n) : ℝ :=
  if ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p) then 1 else 0

lemma indBadPlaq_nonneg {L n : ℕ} [NeZero L] (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D L).Plaq)
    (ε₁ : ℝ) (U : TempCfg L n) : 0 ≤ indBadPlaq t p ε₁ U := by
  unfold indBadPlaq; split_ifs <;> norm_num

lemma indBadPlaq_le_one {L n : ℕ} [NeZero L] (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D L).Plaq)
    (ε₁ : ℝ) (U : TempCfg L n) : indBadPlaq t p ε₁ U ≤ 1 := by
  unfold indBadPlaq; split_ifs <;> norm_num

lemma measurable_indBadPlaq {L n : ℕ} [NeZero L] (t : ZMod (2 * (2 * n)))
    (p : (spatialTorus3D L).Plaq) (ε₁ : ℝ) : Measurable (indBadPlaq t p ε₁) := by
  have hhol : Measurable (fun U : TempCfg L n =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U t) p)) := by
    refine measurable_const.sub (measurable_halfReTr.comp ?_)
    unfold plaqHolonomy tempSlice
    exact (((measurable_pi_apply (t, (spatialTorus3D L).p0 p)).mul
      (measurable_pi_apply (t, (spatialTorus3D L).p1 p))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p2 p)))).mul
      (continuous_inv.measurable.comp (measurable_pi_apply (t, (spatialTorus3D L).p3 p)))
  exact measurable_const.ite (measurableSet_lt measurable_const hhol) measurable_const

/-- Map an anisotropic 4D chessboard index `Idx4 (2*m) (2*m) m n` into the `(o, p_perp, p_t)` class
    of spacetime plaquettes on `T³_{4m} × S¹_{4n}`. -/
def classPlaq (m n : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)]
    [NeZero (2 * (2 * n))] (o : Fin 3) (p_perp p_t : Fin 2)
    (idx : Idx4 (2 * m) (2 * m) m n) :
    ZMod (2 * (2 * n)) × (spatialTorus3D (2 * (2 * m))).Plaq :=
  let t := parityEmbed n p_t idx.2.2.2
  let c_perp := parityEmbed m p_perp idx.2.2.1
  match o with
  | ⟨0, _⟩ => (t, ((zmodToFin idx.1, zmodToFin idx.2.1, zmodToFin c_perp), ⟨0, by omega⟩))
  | ⟨1, _⟩ => (t, ((zmodToFin c_perp, zmodToFin idx.1, zmodToFin idx.2.1), ⟨1, by omega⟩))
  | ⟨2, _⟩ => (t, ((zmodToFin idx.2.1, zmodToFin c_perp, zmodToFin idx.1), ⟨2, by omega⟩))

lemma parityEmbed_injective (m : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] (p : Fin 2) :
    Function.Injective (parityEmbed m p) := by
  intro a b h
  have hval : (parityEmbed m p a).val = (parityEmbed m p b).val := congrArg ZMod.val h
  have h2a : 2 * a.val + p.val < 2 * (2 * m) := by have := a.val_lt; have := p.isLt; omega
  have h2b : 2 * b.val + p.val < 2 * (2 * m) := by have := b.val_lt; have := p.isLt; omega
  have ha_eq : (parityEmbed m p a).val = 2 * a.val + p.val := by
    unfold parityEmbed
    have hc : 2 * (a.val : ZMod (2 * (2 * m))) + (p.val : ZMod (2 * (2 * m))) =
        ((2 * a.val + p.val : ℕ) : ZMod (2 * (2 * m))) := by push_cast; ring
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2a]
  have hb_eq : (parityEmbed m p b).val = 2 * b.val + p.val := by
    unfold parityEmbed
    have hc : 2 * (b.val : ZMod (2 * (2 * m))) + (p.val : ZMod (2 * (2 * m))) =
        ((2 * b.val + p.val : ℕ) : ZMod (2 * (2 * m))) := by push_cast; ring
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2b]
  rw [ha_eq, hb_eq] at hval
  have hveq : a.val = b.val := by omega
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hveq]

lemma classPlaq_injective (m n : ℕ) [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)]
    [NeZero (2 * (2 * n))] (o : Fin 3) (p_perp p_t : Fin 2) :
    Function.Injective (classPlaq m n o p_perp p_t) := by
  rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h
  have hz_inj : Function.Injective (zmodToFin (L := 2 * (2 * m))) :=
    Function.LeftInverse.injective finToZMod_zmodToFin
  fin_cases o
  · dsimp only [classPlaq] at h
    have ht : parityEmbed n p_t a3 = parityEmbed n p_t b3 := congrArg Prod.fst h
    have hs := congrArg (Prod.fst ∘ Prod.snd) h
    have h0 : zmodToFin a0 = zmodToFin b0 := congrArg Prod.fst hs
    have h1 : zmodToFin a1 = zmodToFin b1 := congrArg (Prod.fst ∘ Prod.snd) hs
    have h2 : zmodToFin (parityEmbed m p_perp a2) = zmodToFin (parityEmbed m p_perp b2) :=
      congrArg (Prod.snd ∘ Prod.snd) hs
    exact Prod.ext (hz_inj h0) (Prod.ext (hz_inj h1)
      (Prod.ext (parityEmbed_injective m p_perp (hz_inj h2)) (parityEmbed_injective n p_t ht)))
  · dsimp only [classPlaq] at h
    have ht : parityEmbed n p_t a3 = parityEmbed n p_t b3 := congrArg Prod.fst h
    have hs := congrArg (Prod.fst ∘ Prod.snd) h
    have h2 : zmodToFin (parityEmbed m p_perp a2) = zmodToFin (parityEmbed m p_perp b2) :=
      congrArg Prod.fst hs
    have h0 : zmodToFin a0 = zmodToFin b0 := congrArg (Prod.fst ∘ Prod.snd) hs
    have h1 : zmodToFin a1 = zmodToFin b1 := congrArg (Prod.snd ∘ Prod.snd) hs
    exact Prod.ext (hz_inj h0) (Prod.ext (hz_inj h1)
      (Prod.ext (parityEmbed_injective m p_perp (hz_inj h2)) (parityEmbed_injective n p_t ht)))
  · dsimp only [classPlaq] at h
    have ht : parityEmbed n p_t a3 = parityEmbed n p_t b3 := congrArg Prod.fst h
    have hs := congrArg (Prod.fst ∘ Prod.snd) h
    have h1 : zmodToFin a1 = zmodToFin b1 := congrArg Prod.fst hs
    have h2 : zmodToFin (parityEmbed m p_perp a2) = zmodToFin (parityEmbed m p_perp b2) :=
      congrArg (Prod.fst ∘ Prod.snd) hs
    have h0 : zmodToFin a0 = zmodToFin b0 := congrArg (Prod.snd ∘ Prod.snd) hs
    exact Prod.ext (hz_inj h0) (Prod.ext (hz_inj h1)
      (Prod.ext (parityEmbed_injective m p_perp (hz_inj h2)) (parityEmbed_injective n p_t ht)))

/-- The simultaneous bad class reduces the total action by its marked defect. -/
private theorem classBadPlaq_sum_action_le {m n : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] [NeZero (2*n)] [NeZero (2*(2*n))]
    (o : Fin 3) (p_perp p_t : Fin 2) (ε₁ : ℝ) (U : TempCfg (2*(2*m)) n)
    (hall : ∀ idx : Idx4 (2*m) (2*m) m n,
      ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D (2*(2*m)))
        (tempSlice U (classPlaq m n o p_perp p_t idx).1)
        (classPlaq m n o p_perp p_t idx).2)) :
    let L := 2*(2*m)
    let N : ℕ := L^3*(4*n)
    let V : ℕ := L^3*n
    (∑ t : ZMod (2*(2*n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t)) +
      (∑ t : ZMod (2*(2*n)), interSliceKinetic (spatialTorus3D L) (tempSlice U t)
        (tempSlice U (t+1))) ≤ 6*(N:ℝ) - ε₁*(V:ℝ) := by
  intro L N V
  let S : Finset (ZMod (2 * (2 * n)) × (spatialTorus3D L).Plaq) :=
    Finset.univ.image (classPlaq m n o p_perp p_t)
  have hS_card : S.card = V := by
    rw [Finset.card_image_of_injective _ (classPlaq_injective m n o p_perp p_t), Finset.card_univ]
    simp only [Fintype.card_prod, ZMod.card]
    dsimp only [V, L]; ring
  -- Bound spatial action: `∑_{t,p} halfReTr(U_{t,p}) ≤ 3 * N - ε₁ * V`
  have hsp_ub : ∑ t : ZMod (2 * (2 * n)), spatialWilsonAction (spatialTorus3D L) (tempSlice U t) ≤
      3 * (N : ℝ) - ε₁ * (V : ℝ) := by
    unfold spatialWilsonAction
    rw [← Fintype.sum_prod_type']
    have hpart := Finset.sum_add_sum_compl S
      (fun tp : ZMod (2 * (2 * n)) × (spatialTorus3D L).Plaq =>
        halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U tp.1) tp.2))
    have h1 : ∑ tp ∈ S, halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U tp.1) tp.2) ≤
        (V : ℝ) * (1 - ε₁) := by
      calc _ ≤ ∑ _tp ∈ S, (1 - ε₁) := Finset.sum_le_sum fun tp htp => by
            rcases Finset.mem_image.mp htp with ⟨idx, _, rfl⟩
            linarith [hall idx]
        _ = (V : ℝ) * (1 - ε₁) := by rw [Finset.sum_const, nsmul_eq_mul, hS_card]
    have h2 : ∑ tp ∈ Sᶜ, halfReTr (plaqHolonomy (spatialTorus3D L) (tempSlice U tp.1) tp.2) ≤
        ((Sᶜ).card : ℝ) := by
      calc _ ≤ ∑ _tp ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun tp _ => (halfReTr_mem_Icc _).2
        _ = ((Sᶜ).card : ℝ) := by simp
    have hcard_tot : (S.card : ℝ) + ((Sᶜ).card : ℝ) = 3 * (N : ℝ) := by
      have hc : S.card + (Sᶜ).card = Fintype.card (ZMod (2 * (2 * n)) × (spatialTorus3D L).Plaq) :=
        Finset.card_add_card_compl S
      have hf : Fintype.card (ZMod (2 * (2 * n)) × (spatialTorus3D L).Plaq) = 3 * N := by
        rw [Fintype.card_prod, ZMod.card, spatialTorus3D_plaq_card]; dsimp only [N]; ring
      have hc' : ((S.card + (Sᶜ).card : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := by rw [hc, hf]
      push_cast at hc'; exact hc'
    rw [hS_card] at hcard_tot
    linarith
  -- Bound kinetic action: `∑_{t,e} halfReTr ≤ 3 * N`
  have hkin_ub : ∑ t : ZMod (2 * (2 * n)),
      interSliceKinetic (spatialTorus3D L) (tempSlice U t) (tempSlice U (t + 1)) ≤ 3 * (N : ℝ) := by
    unfold interSliceKinetic
    calc _ ≤ ∑ _t : ZMod (2 * (2 * n)), ∑ _e : (spatialTorus3D L).Edge, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun e _ => (halfReTr_mem_Icc _).2
      _ = 3 * (N : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card,
            spatialTorus3D_edge_card]
          dsimp only [N]; push_cast; ring
  linarith

/-- **Disseminated Class Probability Bound on `T³_{4m} × S¹_{4n}` (`N / 4 = (4m)³ * n` plaquettes):**
    For `β ≥ 1 / 30` and `ε₁ > 0`:
    `tempGaugeExpect (∏ idx : Idx4 (2*m) (2*m) m n, indBadPlaq (classPlaq idx) ε₁) ≤ (C_chess^12 * β^18 * exp(-β * ε₁)) ^ ((2*(2*m))^3 * n)`. -/
theorem tempGaugeExpect_disseminated_class_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (o : Fin 3) (p_perp p_t : Fin 2) {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (_hε₁ : 0 < ε₁) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx : Idx4 (2 * m) (2 * m) m n,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) ≤
      (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε₁)) ^ ((2 * (2 * m)) ^ 3 * n) := by
  set L := 2 * (2 * m)
  set N := L ^ 3 * (4 * n)
  set V := L ^ 3 * n
  have hβpos : 0 < β := by linarith
  have hN_eq : N = 4 * V := by dsimp only [N, V]; ring
  set δ := 1 / Real.sqrt (30 * β)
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
      (∏ idx : Idx4 (2 * m) (2 * m) m n,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) *
      tempGaugeWeight L β n U ≤
        Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) := by
    intro U
    by_cases hall : ∀ idx : Idx4 (2 * m) (2 * m) m n,
        ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L)
          (tempSlice U (classPlaq m n o p_perp p_t idx).1) (classPlaq m n o p_perp p_t idx).2)
    · have hprod1 : (∏ idx : Idx4 (2 * m) (2 * m) m n,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) = 1 :=
        Finset.prod_eq_one fun idx _ => by unfold indBadPlaq; exact if_pos (hall idx)
      rw [hprod1, one_mul, tempGaugeWeight_eq_exp_sum]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβpos.le)
      exact classBadPlaq_sum_action_le o p_perp p_t ε₁ U hall
    · push Not at hall
      rcases hall with ⟨idx0, hidx0⟩
      have hprod0 : (∏ idx : Idx4 (2 * m) (2 * m) m n,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ idx0) (by
          unfold indBadPlaq; exact if_neg (not_lt.mpr hidx0))
      rw [hprod0, zero_mul]
      exact (Real.exp_pos _).le
  have hnum_le : ∫ U, (∏ idx : Idx4 (2 * m) (2 * m) m n,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) *
      tempGaugeWeight L β n U ∂(tempHaar L n) ≤ Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) := by
    have hconst : Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) =
        ∫ _U, Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) ∂(tempHaar L n) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hconst]
    refine integral_mono ?_ (integrable_const _) hnum_pt
    refine Integrable.of_bound
      ((Finset.measurable_prod _ fun idx _ => measurable_indBadPlaq _ _ _).mul
        (measurable_tempGaugeWeight β)).aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ idx : Idx4 (2 * m) (2 * m) m n,
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => indBadPlaq_nonneg _ _ _ _) (fun _ _ => indBadPlaq_le_one _ _ _ _)
        calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
          _ = tempGaugeWeight L β n U := one_mul _
          _ ≤ _ := tempGaugeWeight_le β U)
  have hden_ge := tempGaugeZ_ge_ball (L := L) (n := n) hβpos.le hδ0 hδ1
  have hden_pos : 0 < ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N := by positivity
  unfold tempGaugeExpect
  have hdiv : (∫ U, (∏ idx : Idx4 (2 * m) (2 * m) m n,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) *
      tempGaugeWeight L β n U ∂(tempHaar L n)) / tempGaugeZ L β n ≤
      Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) /
        ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N := by
    calc _ ≤ Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) / tempGaugeZ L β n :=
          div_le_div_of_nonneg_right hnum_le (tempGaugeZ_pos β).le
      _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
  refine hdiv.trans_eq ?_
  -- Exact algebraic simplification: `exp(β(6*4V - ε₁*V)) / ((δ³/16)^3 * exp(6β - 1))^(4V) = (C_chess^12 * β^18 * exp(-β*ε₁))^V`
  have hnum_pow : Real.exp (β * (6 * (N : ℝ) - ε₁ * (V : ℝ))) =
      (Real.exp (24 * β - β * ε₁)) ^ V := by
    rw [← Real.exp_nat_mul, hN_eq]; push_cast; congr 1; ring
  have hden_pow : ((δ ^ 3 / 16) ^ 3 * Real.exp (β * (6 - 30 * δ ^ 2))) ^ N =
      (((δ ^ 3 / 16) ^ 3 * Real.exp (6 * β - 1)) ^ 4) ^ V := by
    have h6 : β * (6 - 30 * δ ^ 2) = 6 * β - 1 := by linear_combination -h30δ2
    rw [hN_eq, pow_mul, h6]
  rw [hnum_pow, hden_pow, ← div_pow]
  congr 1
  -- Prove `exp(24 β - β ε₁) / ((δ³/16)^3 * exp(6 β - 1))^4 = C_chess^12 * β^18 * exp(-β ε₁)`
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
  rw [div_eq_iff (by positivity)]
  calc Real.exp (24 * β - β * ε₁)
      = Real.exp (4 + (-β * ε₁) + (4 : ℕ) * (6 * β - 1)) := by congr 1; push_cast; ring
    _ = Real.exp 4 * Real.exp (-β * ε₁) * Real.exp ((4 : ℕ) * (6 * β - 1)) := by
        rw [Real.exp_add, Real.exp_add]
    _ = (16 : ℝ) ^ 12 * Real.exp 4 * (30 : ℝ) ^ (18 : ℝ) * β ^ (18 : ℝ) * Real.exp (-β * ε₁) *
          (((30 : ℝ) ^ (18 : ℝ))⁻¹ * (β ^ (18 : ℝ))⁻¹ / (16 : ℝ) ^ 12 *
            Real.exp ((4 : ℕ) * (6 * β - 1))) := by
        field_simp [h30_ne, hβ_ne]

/-- The anisotropic reflection comparison with the exact disseminated
spatial-plaquette event. Its evaluation can use a different partition
estimate without redoing the reflection argument. -/
theorem tempGaugeExpect_class_subset_le_disseminated_rpow {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (o : Fin 3) (p_perp p_t : Fin 2) (β ε₁ : ℝ)
    (Ω : Finset (Idx4 (2 * m) (2 * m) m n)) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) ≤
      (tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx : Idx4 (2 * m) (2 * m) m n,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U)) ^
        ((Ω.card : ℝ) / ((((2 * (2 * m)) ^ 3 * n : ℕ) : ℝ))) := by
  set L := 2 * (2 * m)
  let E : (Idx4 (2 * m) (2 * m) m n → Bool) → ℝ := fun mask =>
    tempGaugeExpect L β n fun U =>
      ∏ idx : Idx4 (2 * m) (2 * m) m n,
        if mask idx then
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
        else 1
  have hE_nn : ∀ mask, 0 ≤ E mask := fun mask => by
    unfold E tempGaugeExpect
    refine div_nonneg (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun idx _ => ?_)
      (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le
    split_ifs
    · exact indBadPlaq_nonneg _ _ _ _
    · norm_num
  have hE_false : E (fun _ => false) ≤ 1 := by
    unfold E tempGaugeExpect
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, one_mul]
    exact (div_self (tempGaugeZ_pos (L := L) (n := n) β).ne').le
  -- Helper: reflection Cauchy–Schwarz along spatial axis `μ` (in-plane or perpendicular)
  have hCS_spatial : ∀ (μ : Fin 3) (k : ZMod L)
      (P_pos : Idx4 (2 * m) (2 * m) m n → Prop) [DecidablePred P_pos]
      (rIdx : Idx4 (2 * m) (2 * m) m n → Idx4 (2 * m) (2 * m) m n)
      (hside : ∀ idx, P_pos idx →
        spatialPlaqSide (2 * m) μ k (classPlaq m n o p_perp p_t idx).2 ≠ 2)
      (hside_neg : ∀ idx, ¬ P_pos idx →
        spatialPlaqSide (2 * m) μ k (classPlaq m n o p_perp p_t idx).2 = 2)
      (hrefl : ∀ idx,
        spatialPlaqRefl (2 * m) μ k (classPlaq m n o p_perp p_t idx).2 =
          (classPlaq m n o p_perp p_t (rIdx idx)).2 ∧
        (classPlaq m n o p_perp p_t idx).1 = (classPlaq m n o p_perp p_t (rIdx idx)).1)
      (hinv : Function.Involutive rIdx)
      (hswap : ∀ idx, P_pos (rIdx idx) ↔ ¬ P_pos idx)
      (mask : Idx4 (2 * m) (2 * m) m n → Bool),
      E mask ^ 2 ≤
        E (fun idx => if P_pos idx then mask idx else mask (rIdx idx)) *
        E (fun idx => if P_pos idx then mask (rIdx idx) else mask idx) := by
    intro μ k P_pos _ rIdx hside hside_neg hrefl hinv hswap mask
    let F : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask idx then
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
        else 1
    let G : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if mask (rIdx idx) then
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
        else 1
    let reflS : TempCfg L n → TempCfg L n :=
      fun U te => if te.2.2 = μ then (U (te.1, spatialEdgeReflFun (2 * m) μ k te.2))⁻¹
        else U (te.1, spatialEdgeReflFun (2 * m) μ k te.2)
    have hprod_meas : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool),
        Measurable (fun U : TempCfg L n =>
          ∏ idx ∈ Finset.univ.filter P_pos,
            if m0 idx then
              indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
            else 1) := fun m0 =>
      Finset.measurable_prod _ fun idx _ => by
        by_cases hm : m0 idx
        · simp only [hm, ↓reduceIte]; exact measurable_indBadPlaq _ _ _
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact measurable_const
    have hprod_bd : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool),
        ∃ M0, ∀ U : TempCfg L n, |∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
          else 1| ≤ M0 := fun m0 => ⟨1, fun U => by
      have hnn : ∀ idx ∈ Finset.univ.filter P_pos,
          0 ≤ (if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) :=
        fun idx _ => by split_ifs; exact indBadPlaq_nonneg _ _ _ _; norm_num
      have hle : ∀ idx ∈ Finset.univ.filter P_pos,
          (if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) ≤ 1 :=
        fun idx _ => by split_ifs; exact indBadPlaq_le_one _ _ _ _; norm_num
      rw [abs_of_nonneg (Finset.prod_nonneg hnn)]
      exact Finset.prod_le_one hnn hle⟩
    have hprod_loc : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool) (U V : TempCfg L n),
        (∀ t e, spatialEdgeSide (2 * m) μ k e ≠ 2 → U (t, e) = V (t, e)) →
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
          else 1) =
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ V
          else 1) := fun m0 U V h => by
      refine Finset.prod_congr rfl fun idx hidx => ?_
      have hp : P_pos idx := (Finset.mem_filter.mp hidx).2
      have hedges := (spatialPlaq_edges_side (2 * m) μ k _).2 (hside idx hp)
      have h0 : spatialEdgeSide (2 * m) μ k ((spatialTorus3D L).p0 (classPlaq m n o p_perp p_t idx).2) ≠ 2 :=
        hedges ⟨0, by omega⟩
      have h1 : spatialEdgeSide (2 * m) μ k ((spatialTorus3D L).p1 (classPlaq m n o p_perp p_t idx).2) ≠ 2 :=
        hedges ⟨1, by omega⟩
      have h2 : spatialEdgeSide (2 * m) μ k ((spatialTorus3D L).p2 (classPlaq m n o p_perp p_t idx).2) ≠ 2 :=
        hedges ⟨2, by omega⟩
      have h3 : spatialEdgeSide (2 * m) μ k ((spatialTorus3D L).p3 (classPlaq m n o p_perp p_t idx).2) ≠ 2 :=
        hedges ⟨3, by omega⟩
      split_ifs
      · unfold indBadPlaq plaqHolonomy tempSlice
        rw [h _ _ h0, h _ _ h1, h _ _ h2, h _ _ h3]
      · rfl
    have hind_refl : ∀ idx U,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ (reflS U) =
          indBadPlaq (classPlaq m n o p_perp p_t (rIdx idx)).1
            (classPlaq m n o p_perp p_t (rIdx idx)).2 ε₁ U := fun idx U => by
      unfold indBadPlaq
      have hsr : tempSlice (reflS U) (classPlaq m n o p_perp p_t idx).1 =
          spatialReflSlice (2 * m) μ k (tempSlice U (classPlaq m n o p_perp p_t idx).1) := rfl
      rw [hsr, halfReTr_plaqHolonomy_spatialRefl, (hrefl idx).1, (hrefl idx).2]
    have hsplit_mask : ∀ (m1 m2 : Idx4 (2 * m) (2 * m) m n → Bool) (U : TempCfg L n),
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m1 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) *
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m2 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ (reflS U) else 1) =
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
          else 1 := fun m1 m2 U => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P_pos]
      congr 1
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
      · refine Finset.prod_bij (fun idx _ => rIdx idx)
          (fun idx hidx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            exact fun h => ((hswap idx).mp h) hidx)
          (fun i1 _ i2 _ h => hinv.injective h)
          (fun idx hidx => ⟨rIdx idx, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            exact (hswap idx).mpr hidx, hinv idx⟩)
          (fun idx hidx => by
            have hp : P_pos idx := (Finset.mem_filter.mp hidx).2
            have hnp : ¬ P_pos (rIdx idx) := fun h => ((hswap idx).mp h) hp
            simp only [hnp, ↓reduceIte, hinv idx]
            split_ifs
            · exact hind_refl idx U
            · rfl)
    have hCS := tempGaugeExpect_spatial_rp_cs β μ k F G
      (hprod_meas mask) (hprod_meas (fun idx => mask (rIdx idx)))
      (hprod_bd mask) (hprod_bd (fun idx => mask (rIdx idx)))
      (hprod_loc mask) (hprod_loc (fun idx => mask (rIdx idx)))
    have hFG : (fun U => F U * G (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if mask idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; dsimp only [F, G]; rw [hsplit_mask mask (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by by_cases hp : P_pos idx <;> simp [hp, hinv idx]
    have hFF : (fun U => F U * F (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if (if P_pos idx then mask idx else mask (rIdx idx)) then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; exact hsplit_mask mask mask U
    have hGG : (fun U => G U * G (reflS U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if (if P_pos idx then mask (rIdx idx) else mask idx) then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; dsimp only [G]; rw [hsplit_mask (fun idx => mask (rIdx idx)) (fun idx => mask (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by by_cases hp : P_pos idx <;> simp [hp, hinv idx]
    dsimp only [E]
    rw [← hFG, ← hFF, ← hGG]
    exact hCS
  -- Instantiate the 4 reflection Cauchy–Schwarz inequalities for `Idx4 (2*m) (2*m) m n`
  have hCS0 : ∀ k y, E y ^ 2 ≤ E (reflLeft0 k y) * E (reflRight0 k y) := fun k y => by
    let μ : Fin 3 := o
    have h := hCS_spatial μ k (fun idx => idx.1 ∈ halfPos (2 * m) k)
      (fun idx => (torusReflect (2 * m) k idx.1, idx.2.1, idx.2.2.1, idx.2.2.2))
      (fun idx h => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqSide, plaqInPlane, cellSide, siteCoord,
          finToZMod_zmodToFin, h])
      (fun idx h => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqSide, plaqInPlane, cellSide, siteCoord,
          finToZMod_zmodToFin, h])
      (fun idx => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqRefl, plaqInPlane, siteCoord, updateSiteCoord,
          finToZMod_zmodToFin])
      (fun idx => Prod.ext (torusReflect_involutive (2 * m) k idx.1) rfl)
      (fun idx => by simp [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      y
    have hR : reflRight0 k y = fun idx => if idx.1 ∈ halfPos (2 * m) k then y idx
        else y (torusReflect (2 * m) k idx.1, idx.2.1, idx.2.2.1, idx.2.2.2) := by
      funext idx; rfl
    have hL : reflLeft0 k y = fun idx => if idx.1 ∈ halfPos (2 * m) k then
        y (torusReflect (2 * m) k idx.1, idx.2.1, idx.2.2.1, idx.2.2.2) else y idx := by
      funext idx; unfold reflLeft0 reflectLeft
      by_cases hp : idx.1 ∈ halfPos (2 * m) k <;> simp [hp, mem_halfNeg_iff_not_mem_halfPos]
    rw [hL, hR, mul_comm]; exact h
  have hCS1 : ∀ k y, E y ^ 2 ≤ E (reflLeft1 k y) * E (reflRight1 k y) := fun k y => by
    let μ : Fin 3 := ⟨(o.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have h := hCS_spatial μ k (fun idx => idx.2.1 ∈ halfPos (2 * m) k)
      (fun idx => (idx.1, torusReflect (2 * m) k idx.2.1, idx.2.2.1, idx.2.2.2))
      (fun idx h => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqSide, plaqInPlane, cellSide, siteCoord,
          finToZMod_zmodToFin, h])
      (fun idx h => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqSide, plaqInPlane, cellSide, siteCoord,
          finToZMod_zmodToFin, h])
      (fun idx => by
        fin_cases o <;> simp [μ, classPlaq, spatialPlaqRefl, plaqInPlane, siteCoord, updateSiteCoord,
          finToZMod_zmodToFin])
      (fun idx => Prod.ext rfl (Prod.ext (torusReflect_involutive (2 * m) k idx.2.1) rfl))
      (fun idx => by simp [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      y
    have hR : reflRight1 k y = fun idx => if idx.2.1 ∈ halfPos (2 * m) k then y idx
        else y (idx.1, torusReflect (2 * m) k idx.2.1, idx.2.2.1, idx.2.2.2) := by
      funext idx; rfl
    have hL : reflLeft1 k y = fun idx => if idx.2.1 ∈ halfPos (2 * m) k then
        y (idx.1, torusReflect (2 * m) k idx.2.1, idx.2.2.1, idx.2.2.2) else y idx := by
      funext idx; unfold reflLeft1 reflectLeft
      by_cases hp : idx.2.1 ∈ halfPos (2 * m) k <;> simp [hp, mem_halfNeg_iff_not_mem_halfPos]
    rw [hL, hR, mul_comm]; exact h
  have hCS2 : ∀ k y, E y ^ 2 ≤ E (reflLeft2 k y) * E (reflRight2 k y) := fun k y => by
    let μ : Fin 3 := ⟨(o.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    let ks : ZMod L := parityKSite m p_perp k
    have h := hCS_spatial μ ks (fun idx => idx.2.2.1 ∈ halfPos m k)
      (fun idx => (idx.1, idx.2.1, torusReflect m k idx.2.2.1, idx.2.2.2))
      (fun idx h => by
        fin_cases o <;>
          simp [μ, ks, classPlaq, spatialPlaqSide, plaqInPlane, siteCoord,
            finToZMod_zmodToFin, siteSide_parityEmbed, h])
      (fun idx h => by
        fin_cases o <;>
          simp [μ, ks, classPlaq, spatialPlaqSide, plaqInPlane, siteCoord,
            finToZMod_zmodToFin, siteSide_parityEmbed, h])
      (fun idx => by
        fin_cases o <;>
          simp [μ, ks, classPlaq, spatialPlaqRefl, plaqInPlane, siteCoord, updateSiteCoord,
            finToZMod_zmodToFin, siteRefl_parityEmbed])
      (fun idx => Prod.ext rfl (Prod.ext rfl (Prod.ext (torusReflect_involutive m k idx.2.2.1) rfl)))
      (fun idx => by simp [torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos])
      y
    have hR : reflRight2 k y = fun idx => if idx.2.2.1 ∈ halfPos m k then y idx
        else y (idx.1, idx.2.1, torusReflect m k idx.2.2.1, idx.2.2.2) := by
      funext idx; rfl
    have hL : reflLeft2 k y = fun idx => if idx.2.2.1 ∈ halfPos m k then
        y (idx.1, idx.2.1, torusReflect m k idx.2.2.1, idx.2.2.2) else y idx := by
      funext idx; unfold reflLeft2 reflectLeft
      by_cases hp : idx.2.2.1 ∈ halfPos m k <;> simp [hp, mem_halfNeg_iff_not_mem_halfPos]
    rw [hL, hR, mul_comm]; exact h
  have hCS3 : ∀ k y, E y ^ 2 ≤ E (reflLeft3 k y) * E (reflRight3 k y) := fun k y => by
    let ks : ZMod (2 * (2 * n)) := parityKSite n p_t k
    let P_pos : Idx4 (2 * m) (2 * m) m n → Prop := fun idx => idx.2.2.2 ∈ halfPos n k
    let rIdx : Idx4 (2 * m) (2 * m) m n → Idx4 (2 * m) (2 * m) m n :=
      fun idx => (idx.1, idx.2.1, idx.2.2.1, torusReflect n k idx.2.2.2)
    let F : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if y idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1
    let G : TempCfg L n → ℝ := fun U =>
      ∏ idx ∈ Finset.univ.filter P_pos,
        if y (rIdx idx) then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1
    let reflT : TempCfg L n → TempCfg L n := fun U te => U (siteRefl (2 * n) ks te.1, te.2)
    have ht_eq : ∀ idx, (classPlaq m n o p_perp p_t idx).1 = parityEmbed n p_t idx.2.2.2 := fun idx => by
      fin_cases o <;> rfl
    have hp_eq : ∀ idx, (classPlaq m n o p_perp p_t (rIdx idx)).2 = (classPlaq m n o p_perp p_t idx).2 := fun idx => by
      fin_cases o <;> rfl
    have hind_reflT : ∀ idx U,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ (reflT U) =
          indBadPlaq (classPlaq m n o p_perp p_t (rIdx idx)).1 (classPlaq m n o p_perp p_t (rIdx idx)).2 ε₁ U := fun idx U => by
      unfold indBadPlaq
      have hts : tempSlice (reflT U) (classPlaq m n o p_perp p_t idx).1 =
          tempSlice U (classPlaq m n o p_perp p_t (rIdx idx)).1 := by
        funext e; dsimp only [tempSlice, reflT]
        rw [ht_eq idx, ht_eq (rIdx idx)]; dsimp only [rIdx, ks]; rw [siteRefl_parityEmbed]
      rw [hts, hp_eq idx]
    have hprod_meas : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool),
        Measurable (fun U : TempCfg L n => ∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) := fun m0 =>
      Finset.measurable_prod _ fun idx _ => by
        by_cases hm : m0 idx
        · simp only [hm, ↓reduceIte]; exact measurable_indBadPlaq _ _ _
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact measurable_const
    have hprod_bd : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool),
        ∃ M0, ∀ U : TempCfg L n, |∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1| ≤ M0 := fun m0 =>
      ⟨1, fun U => by
        have hnn : ∀ idx ∈ Finset.univ.filter P_pos,
            0 ≤ (if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) :=
          fun idx _ => by split_ifs; exact indBadPlaq_nonneg _ _ _ _; norm_num
        have hle : ∀ idx ∈ Finset.univ.filter P_pos,
            (if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) ≤ 1 :=
          fun idx _ => by split_ifs; exact indBadPlaq_le_one _ _ _ _; norm_num
        rw [abs_of_nonneg (Finset.prod_nonneg hnn)]
        exact Finset.prod_le_one hnn hle⟩
    have hprod_loc : ∀ (m0 : Idx4 (2 * m) (2 * m) m n → Bool) (U V : TempCfg L n),
        (∀ t e, siteSide (2 * n) ks t ≠ 2 → U (t, e) = V (t, e)) →
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) =
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m0 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ V else 1) := fun m0 U V h => by
      refine Finset.prod_congr rfl fun idx hidx => ?_
      have hp : idx.2.2.2 ∈ halfPos n k := (Finset.mem_filter.mp hidx).2
      have hne2 : siteSide (2 * n) ks (classPlaq m n o p_perp p_t idx).1 ≠ 2 := by
        rw [ht_eq idx]; dsimp only [ks]; rw [siteSide_parityEmbed]; simp [hp]
      have hslice : tempSlice U (classPlaq m n o p_perp p_t idx).1 =
          tempSlice V (classPlaq m n o p_perp p_t idx).1 := funext fun e => h _ e hne2
      split_ifs
      · unfold indBadPlaq; rw [hslice]
      · rfl
    have hinv : Function.Involutive rIdx := fun idx =>
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (torusReflect_involutive n k idx.2.2.2)))
    have hswap : ∀ idx, P_pos (rIdx idx) ↔ ¬ P_pos idx := fun idx => by
      simp [P_pos, rIdx, torusReflect_mem_halfPos_iff, mem_halfNeg_iff_not_mem_halfPos]
    have hsplit_mask : ∀ (m1 m2 : Idx4 (2 * m) (2 * m) m n → Bool) (U : TempCfg L n),
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m1 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) *
        (∏ idx ∈ Finset.univ.filter P_pos,
          if m2 idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ (reflT U) else 1) =
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if (if P_pos idx then m1 idx else m2 (rIdx idx)) then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U
          else 1 := fun m1 m2 U => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P_pos]
      congr 1
      · refine Finset.prod_congr rfl fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
      · refine Finset.prod_bij (fun idx _ => rIdx idx)
          (fun idx hidx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            exact fun h => ((hswap idx).mp h) hidx)
          (fun i1 _ i2 _ h => hinv.injective h)
          (fun idx hidx => ⟨rIdx idx, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
            exact (hswap idx).mpr hidx, hinv idx⟩)
          (fun idx hidx => by
            have hp : P_pos idx := (Finset.mem_filter.mp hidx).2
            have hnp : ¬ P_pos (rIdx idx) := fun h => ((hswap idx).mp h) hp
            simp only [hnp, ↓reduceIte, hinv idx]
            split_ifs
            · exact hind_reflT idx U
            · rfl)
    have hCS := tempGaugeExpect_time_rp_cs β ks F G
      (hprod_meas y) (hprod_meas (fun idx => y (rIdx idx)))
      (hprod_bd y) (hprod_bd (fun idx => y (rIdx idx)))
      (hprod_loc y) (hprod_loc (fun idx => y (rIdx idx)))
    have hFG : (fun U => F U * G (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if y idx then indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; dsimp only [F, G]; rw [hsplit_mask y (fun idx => y (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by by_cases hp : P_pos idx <;> simp [hp, hinv idx]
    have hFF : (fun U => F U * F (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if reflRight3 k y idx then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; exact hsplit_mask y y U
    have hGG : (fun U => G U * G (reflT U)) = fun U =>
        ∏ idx : Idx4 (2 * m) (2 * m) m n,
          if reflLeft3 k y idx then
            indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1 := by
      funext U; dsimp only [G]; rw [hsplit_mask (fun idx => y (rIdx idx)) (fun idx => y (rIdx idx)) U]
      refine Finset.prod_congr rfl fun idx _ => by
        unfold reflLeft3 reflectLeft
        by_cases hp : idx.2.2.2 ∈ halfPos n k <;> simp [P_pos, rIdx, hp, hinv idx, mem_halfNeg_iff_not_mem_halfPos]
    dsimp only [E]
    rw [← hFG, ← hFF, ← hGG, mul_comm]
    exact hCS
  -- Compare the selected marks with their exact fully disseminated expectation.
  have hcb := torus_chessboard_aniso4d_indicator_rpow E hE_nn hCS0 hCS1 hCS2 hCS3 Ω true false hE_false
  have hLHS : E (fun idx => if idx ∈ Ω then true else false) =
      tempGaugeExpect L β n fun U =>
        ∏ idx ∈ Ω, indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U := by
    unfold E; congr 1; funext U
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun idx => idx ∈ Ω)]
    have h1 : Finset.univ.filter (fun idx => idx ∈ Ω) = Ω := by ext idx; simp
    have h2 : ∏ idx ∈ Finset.univ.filter (fun idx => idx ∉ Ω),
        (if (if idx ∈ Ω then true else false) = true then
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U else 1) = 1 :=
      Finset.prod_eq_one fun idx hidx => by simp [(Finset.mem_filter.mp hidx).2]
    rw [h1, h2, mul_one]
    exact Finset.prod_congr rfl fun idx hidx => by simp [hidx]
  rw [hLHS] at hcb
  have hV : (2 * (2 * m)) * (2 * (2 * m)) * (2 * m) * (2 * n) = L^3*n := by
    dsimp only [L]
    ring
  rw [hV] at hcb
  simpa only [E, if_true] using hcb

/-- **Anisotropic 4D Chessboard Bound for Any Subset `Ω` of Class `(o, p_perp, p_t)`:**
    `tempGaugeExpect (∏ idx ∈ Ω, indBadPlaq (classPlaq idx) ε₁) ≤ (C_chess^12 * β^18 * exp(-β * ε₁)) ^ Ω.card`. -/
theorem tempGaugeExpect_class_subset_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (o : Fin 3) (p_perp p_t : Fin 2) {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (Ω : Finset (Idx4 (2 * m) (2 * m) m n)) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ idx ∈ Ω,
          indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε₁ U) ≤
      (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε₁)) ^ Ω.card := by
  let L := 2 * (2 * m)
  let V : ℕ := L^3*n
  let B := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε₁)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hV : 0 < (V : ℝ) := by
    have hm : 0 < 2 * (2 * m) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn : 0 < n := by have := Nat.pos_of_ne_zero (NeZero.ne (2 * n)); omega
    dsimp only [V, L]
    positivity
  have hcb := tempGaugeExpect_class_subset_le_disseminated_rpow o p_perp p_t β ε₁ Ω
  have hdis := tempGaugeExpect_disseminated_class_le (m := m) (n := n) o p_perp p_t hβ hε₁
  refine hcb.trans ((Real.rpow_le_rpow ?_ hdis (div_nonneg (Nat.cast_nonneg _) hV.le)).trans_eq ?_)
  · unfold tempGaugeExpect
    exact div_nonneg
      (integral_nonneg fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _)
        (tempGaugeWeight_pos β _).le) (tempGaugeZ_pos β).le
  · change ((B:ℝ)^V) ^ ((Ω.card : ℝ) / (V:ℝ)) = B ^ Ω.card
    rw [← Real.rpow_natCast B V, ← Real.rpow_mul hB,
      mul_div_cancel₀ _ hV.ne', Real.rpow_natCast]

/-- The fully disseminated defect event pays a coupling shift in the
unnormalized temporal-gauge trace. The comparison is with the identity-seam
partition at the shifted coupling. -/
theorem tempGaugeExpect_disseminated_class_le_couplingShift {m n : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] [NeZero (2*n)] [NeZero (2*(2*n))]
    (o : Fin 3) (p_perp p_t : Fin 2) (β ε s : ℝ) (hs : 0 ≤ s) :
    let L := 2*(2*m)
    let N : ℕ := L^3*(4*n)
    let V : ℕ := L^3*n
    tempGaugeExpect L β n
      (fun U => ∏ idx : Idx4 (2*m) (2*m) m n,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε U) ≤
      Real.exp (s * (6*(N:ℝ) - ε*(V:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n := by
  intro L N V
  let F (U : TempCfg L n) := ∏ idx : Idx4 (2*m) (2*m) m n,
    indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε U
  let C := Real.exp (s * (6*(N:ℝ) - ε*(V:ℝ)))
  have hw (b : ℝ) : Integrable (tempGaugeWeight L b n) (tempHaar L n) := by
    refine Integrable.of_bound (measurable_tempGaugeWeight b).aestronglyMeasurable
      (kernelCMax (spatialTorus3D L) |b| ^ (2*(2*n))) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos b U)]
    exact tempGaugeWeight_le b U
  have hF (U : TempCfg L n) : 0 ≤ F U ∧ F U ≤ 1 :=
    ⟨Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _,
      Finset.prod_le_one (fun _ _ => indBadPlaq_nonneg _ _ _ _)
        (fun _ _ => indBadPlaq_le_one _ _ _ _)⟩
  have hm : Measurable F := Finset.measurable_prod _ fun _ _ => measurable_indBadPlaq _ _ _
  have hi : Integrable (fun U => F U * tempGaugeWeight L β n U) (tempHaar L n) := by
    refine (hw β).mono' (hm.mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF U).1 (tempGaugeWeight_pos β U).le)]
    exact mul_le_of_le_one_left (tempGaugeWeight_pos β U).le (hF U).2
  have hnum (U : TempCfg L n) : F U * tempGaugeWeight L β n U ≤
      C * tempGaugeWeight L (β-s) n U := by
    by_cases hall : ∀ idx : Idx4 (2*m) (2*m) m n,
      ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L)
        (tempSlice U (classPlaq m n o p_perp p_t idx).1) (classPlaq m n o p_perp p_t idx).2)
    · have h1 : F U = 1 := Finset.prod_eq_one fun idx _ => by
        unfold indBadPlaq
        exact if_pos (hall idx)
      rw [h1, one_mul, tempGaugeWeight_eq_exp_sum, tempGaugeWeight_eq_exp_sum]
      dsimp only [C]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (classBadPlaq_sum_action_le o p_perp p_t ε U hall) hs
      nlinarith only [h]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have h0 : F U = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by unfold indBadPlaq; exact if_neg (not_lt.mpr hi))
      rw [h0, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (tempGaugeWeight_pos _ _).le
  unfold tempGaugeExpect
  refine div_le_div_of_nonneg_right ?_ (tempGaugeZ_pos β).le
  have h := integral_mono hi ((hw (β-s)).const_mul C) hnum
  rw [integral_const_mul] at h
  exact h

/-- A plain normalized partition ratio supplies the anisotropic class
tail. The exponential factor pays the coupling shift once per selected
plaquette. -/
theorem tempGaugeExpect_class_subset_le_couplingShift {m n : ℕ}
    [NeZero (2*m)] [NeZero (2*(2*m))] [NeZero (2*n)] [NeZero (2*(2*n))]
    (o : Fin 3) (p_perp p_t : Fin 2) (β ε s : ℝ) (hs : 0 ≤ s)
    (Ω : Finset (Idx4 (2*m) (2*m) m n)) :
    let L := 2*(2*m)
    let N : ℕ := L^3*(4*n)
    let V : ℕ := L^3*n
    tempGaugeExpect L β n
      (fun U => ∏ idx ∈ Ω,
        indBadPlaq (classPlaq m n o p_perp p_t idx).1 (classPlaq m n o p_perp p_t idx).2 ε U) ≤
      (Real.exp (s * (6*(N:ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) ^
        ((Ω.card:ℝ) / (V:ℝ)) * Real.exp (-s * ε * Ω.card) := by
  intro L N V
  have hV : 0 < (V:ℝ) := by
    have hm : 0 < 2 * (2*m) := Nat.pos_of_ne_zero (NeZero.ne _)
    have hn : 0 < n := by have := Nat.pos_of_ne_zero (NeZero.ne (2*n)); omega
    dsimp [V, L]
    positivity
  have hch := tempGaugeExpect_class_subset_le_disseminated_rpow o p_perp p_t β ε Ω
  have hdis := tempGaugeExpect_disseminated_class_le_couplingShift (m := m) (n := n) o p_perp p_t β ε s hs
  refine hch.trans ((Real.rpow_le_rpow ?_ hdis (div_nonneg (Nat.cast_nonneg _) hV.le)).trans_eq ?_)
  · unfold tempGaugeExpect
    exact div_nonneg
      (integral_nonneg fun _ => mul_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _)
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

#print axioms tempGaugeExpect_class_subset_le_couplingShift

/-- Bad-slice set `B_slice(Q, ε₁)`: at least one plaquette `p ∈ Q` has `1 - halfReTr(U_p) > ε₁`. -/
def badSliceSet {L : ℕ} [NeZero L] (Q : Finset ((spatialTorus3D L).Plaq)) (ε₁ : ℝ) :
    Set (SpatialConfig (spatialTorus3D L)) :=
  {U | ∃ p ∈ Q, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U p)}

lemma measurableSet_badSliceSet {L : ℕ} [NeZero L]
    (Q : Finset ((spatialTorus3D L).Plaq)) (ε₁ : ℝ) :
    MeasurableSet (badSliceSet Q ε₁) := by
  have heq : badSliceSet Q ε₁ =
      ⋃ p ∈ (Q : Set ((spatialTorus3D L).Plaq)),
        {U : SpatialConfig (spatialTorus3D L) |
          ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U p)} := by
    ext U; simp [badSliceSet]
  rw [heq]
  refine Finset.measurableSet_biUnion Q fun p _ => ?_
  exact measurableSet_lt measurable_const
    (measurable_const.sub (measurable_halfReTr.comp (measurable_plaqHolonomy (spatialTorus3D L) p)))

/-- Indicator of `U ∈ badSliceSet Q ε₁` on a single slice. -/
def indBadSlice {L : ℕ} [NeZero L] (Q : Finset ((spatialTorus3D L).Plaq)) (ε₁ : ℝ)
    (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  if ∃ p ∈ Q, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U p) then 1 else 0

lemma indBadSlice_eq_indObs {L : ℕ} [NeZero L]
    (Q : Finset ((spatialTorus3D L).Plaq)) (ε₁ : ℝ)
    (U : SpatialConfig (spatialTorus3D L)) :
    indBadSlice Q ε₁ U = indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) U := by
  unfold indBadSlice
  by_cases h : U ∈ badSliceSet Q ε₁
  · have h' : ∃ p ∈ Q, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U p) := h
    rw [if_pos h', indObs_apply, Set.indicator_of_mem h]
  · have h' : ¬ ∃ p ∈ Q, ε₁ < 1 - halfReTr (plaqHolonomy (spatialTorus3D L) U p) := h
    rw [if_neg h', indObs_apply, Set.indicator_of_notMem h]

/-- Parity decomposition `x = parityEmbed k p q` for any `x : ZMod (2 * (2 * k))`. -/
def zmodParity {k : ℕ} [NeZero (2 * k)] [NeZero (2 * (2 * k))] (x : ZMod (2 * (2 * k))) : Fin 2 :=
  ⟨x.val % 2, Nat.mod_lt _ (by omega)⟩

def zmodHalf {k : ℕ} [NeZero (2 * k)] [NeZero (2 * (2 * k))] (x : ZMod (2 * (2 * k))) : ZMod (2 * k) :=
  ((x.val / 2 : ℕ) : ZMod (2 * k))

lemma parityEmbed_zmodParity_zmodHalf {k : ℕ} [NeZero (2 * k)] [NeZero (2 * (2 * k))]
    (x : ZMod (2 * (2 * k))) :
    parityEmbed k (zmodParity x) (zmodHalf x) = x := by
  unfold parityEmbed zmodParity zmodHalf
  have hlt : x.val < 2 * (2 * k) := x.val_lt
  have hdiv_lt : x.val / 2 < 2 * k := by omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  have hcast : 2 * ((x.val / 2 : ℕ) : ZMod (2 * (2 * k))) + ((x.val % 2 : ℕ) : ZMod (2 * (2 * k))) =
      ((2 * (x.val / 2) + x.val % 2 : ℕ) : ZMod (2 * (2 * k))) := by push_cast; ring
  rw [hcast, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- Every `(t, p)` on `T³_{4m} × S¹_{4n}` belongs to a unique chessboard class `(o, p_perp, p_t)`
    and index `idx : Idx4 (2*m) (2*m) m n`. -/
def plaqToClass {m n : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)]
    [NeZero (2 * (2 * n))]
    (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D (2 * (2 * m))).Plaq) :
    Fin 3 × Fin 2 × Fin 2 :=
  let s := p.1
  let o := p.2
  let p_perp : Fin 2 :=
    if o = 0 then zmodParity (finToZMod s.2.2)
    else if o = 1 then zmodParity (finToZMod s.1)
    else zmodParity (finToZMod s.2.1)
  (o, p_perp, zmodParity t)

def plaqToIdx {m n : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)]
    [NeZero (2 * (2 * n))]
    (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D (2 * (2 * m))).Plaq) :
    Idx4 (2 * m) (2 * m) m n :=
  let s := p.1
  let o := p.2
  if o = 0 then (finToZMod s.1, finToZMod s.2.1, zmodHalf (finToZMod s.2.2), zmodHalf t)
  else if o = 1 then (finToZMod s.2.1, finToZMod s.2.2, zmodHalf (finToZMod s.1), zmodHalf t)
  else (finToZMod s.2.2, finToZMod s.1, zmodHalf (finToZMod s.2.1), zmodHalf t)

lemma classPlaq_plaqToClass_plaqToIdx {m n : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (t : ZMod (2 * (2 * n))) (p : (spatialTorus3D (2 * (2 * m))).Plaq) :
    let c := plaqToClass (m := m) (n := n) t p
    classPlaq m n c.1 c.2.1 c.2.2 (plaqToIdx (m := m) (n := n) t p) = (t, p) := by
  rcases p with ⟨⟨x, y, z⟩, o⟩
  fin_cases o <;>
    simp [plaqToClass, plaqToIdx, classPlaq, parityEmbed_zmodParity_zmodHalf, zmodToFin_finToZMod]

/-- **1-Step Chessboard Factor `ρ₁(Q, β, ε₁)`** (volume-uniform in `L = 4m` and `n`):
    `ρ₁ = |Q| * C_chess * β^(3/2) * exp(-β * ε₁ / 12)`. -/
def chessboardRho1 (qCard : ℕ) (β ε₁ : ℝ) : ℝ :=
  (qCard : ℝ) * C_chess * β ^ ((3 : ℝ) / 2) * Real.exp (-β * ε₁ / 12)

/-- **2-Step Even-Slice Chessboard Factor `ρ₂(Q, β, ε₁)`** (volume-uniform in `L = 4m` and `n`):
    `ρ₂ = |Q| * C_chess² * β³ * exp(-β * ε₁ / 6)`. -/
def chessboardRho2 (qCard : ℕ) (β ε₁ : ℝ) : ℝ :=
  (qCard : ℝ) * C_chess ^ 2 * β ^ (3 : ℝ) * Real.exp (-β * ε₁ / 6)

/-- **All-`4n`-Slice Bad Event Chessboard Bound:**
    For any nonempty `Q`, `β ≥ 1/30`, `ε₁ > 0`, and any `m, n ≥ 1`:
    `tempGaugeExpect (∏ t : ZMod (4n), indBadSlice Q ε₁ (tempSlice U t)) ≤ (chessboardRho1 Q.card β ε₁) ^ (4 * n)`. -/
theorem tempGaugeExpect_all_bad_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤
      (chessboardRho1 Q.card β ε₁) ^ (2 * (2 * n)) := by
  set L := 2 * (2 * m)
  set B := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε₁)
  have hβpos : 0 < β := by linarith
  have hB_nn : 0 ≤ B := by positivity
  have hB_12 : B ^ ((1 : ℝ) / 12) = C_chess * β ^ ((3 : ℝ) / 2) * Real.exp (-β * ε₁ / 12) := by
    dsimp only [B]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast C_chess 12, ← Real.rpow_mul C_chess_pos.le,
      ← Real.rpow_mul hβpos.le, ← Real.exp_mul]
    have h1 : ((12 : ℕ) : ℝ) * ((1 : ℝ) / 12) = 1 := by norm_num
    have h2 : (18 : ℝ) * ((1 : ℝ) / 12) = (3 : ℝ) / 2 := by norm_num
    have h3 : -β * ε₁ * ((1 : ℝ) / 12) = -β * ε₁ / 12 := by ring
    rw [h1, h2, h3, Real.rpow_one]
  have hrho1_eq : chessboardRho1 Q.card β ε₁ = (Q.card : ℝ) * B ^ ((1 : ℝ) / 12) := by
    unfold chessboardRho1; rw [hB_12]; ring
  let pOf : Fin Q.card → (spatialTorus3D L).Plaq := fun i => (Q.equivFin.symm i).1
  by_cases hB1 : B ≤ 1
  · -- Case 1: `B ≤ 1`. Union bound over `f : ZMod (4n) → Fin Q.card` + 12-class pigeonhole + chessboard.
    have hpt : ∀ U : TempCfg L n,
        (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤
          ∑ f : ZMod (2 * (2 * n)) → Fin Q.card,
            ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U := by
      intro U
      have h1 : ∀ t : ZMod (2 * (2 * n)),
          indBadSlice Q ε₁ (tempSlice U t) ≤ ∑ i : Fin Q.card, indBadPlaq t (pOf i) ε₁ U := by
        intro t
        unfold indBadSlice
        split_ifs with h
        · rcases h with ⟨p, hpQ, hpbad⟩
          let i0 : Fin Q.card := Q.equivFin ⟨p, hpQ⟩
          have hp0 : pOf i0 = p := by dsimp only [pOf, i0]; simp
          calc (1 : ℝ) = indBadPlaq t (pOf i0) ε₁ U := by
                rw [hp0]; unfold indBadPlaq; exact (if_pos hpbad).symm
            _ ≤ ∑ i : Fin Q.card, indBadPlaq t (pOf i) ε₁ U :=
                Finset.single_le_sum (f := fun i : Fin Q.card => indBadPlaq t (pOf i) ε₁ U)
                  (fun i _ => indBadPlaq_nonneg t (pOf i) ε₁ U) (Finset.mem_univ i0)
        · exact Finset.sum_nonneg fun i _ => indBadPlaq_nonneg t (pOf i) ε₁ U
      calc (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t))
          ≤ ∏ t : ZMod (2 * (2 * n)), ∑ i : Fin Q.card, indBadPlaq t (pOf i) ε₁ U :=
            Finset.prod_le_prod (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num) (fun t _ => h1 t)
        _ = ∑ f : ZMod (2 * (2 * n)) → Fin Q.card,
              ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U :=
            Fintype.prod_sum _
    have hint_f : ∀ f : ZMod (2 * (2 * n)) → Fin Q.card,
        Integrable (fun U : TempCfg L n =>
          (∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) * tempGaugeWeight L β n U) (tempHaar L n) :=
      fun f => Integrable.of_bound
        ((Finset.measurable_prod _ fun t _ => measurable_indBadPlaq t (pOf (f t)) ε₁).mul
          (measurable_tempGaugeWeight β)).aestronglyMeasurable
        (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
        (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun t _ => indBadPlaq_nonneg t (pOf (f t)) ε₁ U),
            abs_of_pos (tempGaugeWeight_pos β U)]
          have hp1 : (∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) ≤ 1 :=
            Finset.prod_le_one (fun t _ => indBadPlaq_nonneg t (pOf (f t)) ε₁ U)
              (fun t _ => indBadPlaq_le_one t (pOf (f t)) ε₁ U)
          calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
            _ = tempGaugeWeight L β n U := one_mul _
            _ ≤ _ := tempGaugeWeight_le β U)
    have hint_lhs : Integrable (fun U : TempCfg L n =>
        (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) * tempGaugeWeight L β n U) (tempHaar L n) := by
      refine Integrable.of_bound ?_ (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun t _ => by unfold indBadSlice; split_ifs <;> norm_num),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤ 1 :=
          Finset.prod_le_one (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
            (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
        calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
          _ = tempGaugeWeight L β n U := one_mul _
          _ ≤ _ := tempGaugeWeight_le β U)
      refine ((Finset.measurable_prod _ fun t _ => ?_).mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
      have heq : (fun U : TempCfg L n => indBadSlice Q ε₁ (tempSlice U t)) =
          (fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) (tempSlice U t)) :=
        funext fun U => indBadSlice_eq_indObs Q ε₁ (tempSlice U t)
      rw [heq]
      exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable.comp
        (measurable_pi_lambda _ fun e => measurable_pi_apply (t, e))
    have hsum_bd : tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤
        ∑ f : ZMod (2 * (2 * n)) → Fin Q.card,
          tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) := by
      unfold tempGaugeExpect
      rw [← Finset.sum_div, ← integral_finsetSum _ (fun f _ => hint_f f)]
      refine div_le_div_of_nonneg_right (integral_mono hint_lhs (integrable_finsetSum _ fun f _ => hint_f f) fun U => ?_)
        (tempGaugeZ_pos β).le
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hpt U) (tempGaugeWeight_pos β U).le
    -- For each `f`, 12-class pigeonhole gives a class `c` with `12 * |Ω_c| ≥ 4n`.
    have heach : ∀ f : ZMod (2 * (2 * n)) → Fin Q.card,
        tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) ≤
          (B ^ ((1 : ℝ) / 12)) ^ (2 * (2 * n)) := by
      intro f
      let cls : ZMod (2 * (2 * n)) → Fin 3 × Fin 2 × Fin 2 := fun t => plaqToClass (m := m) (n := n) t (pOf (f t))
      let bucket : Fin 3 × Fin 2 × Fin 2 → Finset (ZMod (2 * (2 * n))) :=
        fun c => Finset.univ.filter (fun t => cls t = c)
      have hsum_card : ∑ c : Fin 3 × Fin 2 × Fin 2, (bucket c).card = 2 * (2 * n) := by
        rw [← Finset.card_biUnion (fun c1 _ c2 _ hne => Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hun : Finset.univ.biUnion bucket = Finset.univ := by
          ext t; simp [bucket]
        rw [hun, Finset.card_univ, ZMod.card]
      have hex_c : ∃ c : Fin 3 × Fin 2 × Fin 2, 2 * (2 * n) ≤ 12 * (bucket c).card := by
        by_contra hno; push Not at hno
        have hlt : ∑ c : Fin 3 × Fin 2 × Fin 2, 12 * (bucket c).card <
            ∑ _c : Fin 3 × Fin 2 × Fin 2, 2 * (2 * n) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
        rw [← Finset.mul_sum, hsum_card, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hlt
        simp only [Fintype.card_prod, Fintype.card_fin] at hlt
        omega
      rcases hex_c with ⟨c, hc_card⟩
      let Ω : Finset (Idx4 (2 * m) (2 * m) m n) :=
        (bucket c).image (fun t => plaqToIdx (m := m) (n := n) t (pOf (f t)))
      have hinj_on : Set.InjOn (fun t => plaqToIdx (m := m) (n := n) t (pOf (f t))) (bucket c : Set _) := by
        intro t1 ht1 t2 ht2 heq
        dsimp only at heq
        have h1 := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) t1 (pOf (f t1))
        have h2 := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) t2 (pOf (f t2))
        have hc1 : plaqToClass (m := m) (n := n) t1 (pOf (f t1)) = c := (Finset.mem_filter.mp ht1).2
        have hc2 : plaqToClass (m := m) (n := n) t2 (pOf (f t2)) = c := (Finset.mem_filter.mp ht2).2
        rw [hc1] at h1; rw [hc2] at h2
        have hpair : (t1, pOf (f t1)) = (t2, pOf (f t2)) := by rw [← h1, ← h2, heq]
        exact congrArg Prod.fst hpair
      have hΩ_card : Ω.card = (bucket c).card := Finset.card_image_of_injOn hinj_on
      -- Drop factors outside `bucket c` (since every `indBadPlaq ∈ [0, 1]`)
      have hdrop : ∀ U : TempCfg L n,
          (∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) ≤
            ∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2.1 c.2.2 idx).1
              (classPlaq m n c.1 c.2.1 c.2.2 idx).2 ε₁ U := by
        intro U
        have hsub : (∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) ≤
            ∏ t ∈ bucket c, indBadPlaq t (pOf (f t)) ε₁ U := by
          rw [← Finset.prod_sdiff (Finset.subset_univ (bucket c))]
          have hrest : (∏ t ∈ Finset.univ \ bucket c, indBadPlaq t (pOf (f t)) ε₁ U) ≤ 1 :=
            Finset.prod_le_one (fun t _ => indBadPlaq_nonneg t (pOf (f t)) ε₁ U)
              (fun t _ => indBadPlaq_le_one t (pOf (f t)) ε₁ U)
          calc _ ≤ 1 * ∏ t ∈ bucket c, indBadPlaq t (pOf (f t)) ε₁ U :=
                mul_le_mul_of_nonneg_right hrest (Finset.prod_nonneg fun t _ => indBadPlaq_nonneg t (pOf (f t)) ε₁ U)
            _ = _ := one_mul _
        refine hsub.trans_eq ?_
        dsimp only [Ω]
        rw [Finset.prod_image hinj_on]
        refine Finset.prod_congr rfl fun t ht => ?_
        have hct : plaqToClass (m := m) (n := n) t (pOf (f t)) = c := (Finset.mem_filter.mp ht).2
        have hcp := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) t (pOf (f t))
        rw [hct] at hcp
        rw [hcp]
      have hcb := tempGaugeExpect_class_subset_le (m := m) (n := n) c.1 c.2.1 c.2.2 hβ hε₁ Ω
      have hmono : tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U) ≤
          tempGaugeExpect L β n (fun U =>
            ∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2.1 c.2.2 idx).1
              (classPlaq m n c.1 c.2.1 c.2.2 idx).2 ε₁ U) := by
        unfold tempGaugeExpect
        refine div_le_div_of_nonneg_right (integral_mono (hint_f f) ?_ fun U =>
          mul_le_mul_of_nonneg_right (hdrop U) (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le
        exact Integrable.of_bound
          ((Finset.measurable_prod _ fun idx _ => measurable_indBadPlaq _ _ _).mul
            (measurable_tempGaugeWeight β)).aestronglyMeasurable
          (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
          (Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _),
              abs_of_pos (tempGaugeWeight_pos β U)]
            have hp1 : (∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2.1 c.2.2 idx).1
                (classPlaq m n c.1 c.2.1 c.2.2 idx).2 ε₁ U) ≤ 1 :=
              Finset.prod_le_one (fun _ _ => indBadPlaq_nonneg _ _ _ _) (fun _ _ => indBadPlaq_le_one _ _ _ _)
            calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
              _ = tempGaugeWeight L β n U := one_mul _
              _ ≤ _ := tempGaugeWeight_le β U)
      have hexp_le : ((2 * (2 * n) : ℕ) : ℝ) / 12 ≤ (Ω.card : ℝ) := by
        rw [hΩ_card]
        have hcast : ((2 * (2 * n) : ℕ) : ℝ) ≤ 12 * ((bucket c).card : ℝ) := by exact_mod_cast hc_card
        linarith
      have hB_pos : 0 < B := mul_pos (mul_pos (pow_pos C_chess_pos 12) (Real.rpow_pos_of_pos hβpos _)) (Real.exp_pos _)
      calc tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadPlaq t (pOf (f t)) ε₁ U)
          ≤ B ^ Ω.card := hmono.trans hcb
        _ = B ^ (Ω.card : ℝ) := (Real.rpow_natCast B Ω.card).symm
        _ ≤ B ^ (((2 * (2 * n) : ℕ) : ℝ) / 12) :=
            Real.rpow_le_rpow_of_exponent_ge hB_pos hB1 hexp_le
        _ = (B ^ ((1 : ℝ) / 12)) ^ (2 * (2 * n)) := by
            rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 12)), ← Real.rpow_mul hB_nn]; congr 1; ring
    calc tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t))
        ≤ ∑ _f : ZMod (2 * (2 * n)) → Fin Q.card, (B ^ ((1 : ℝ) / 12)) ^ (2 * (2 * n)) :=
          hsum_bd.trans (Finset.sum_le_sum fun f _ => heach f)
      _ = ((Q.card : ℝ) * B ^ ((1 : ℝ) / 12)) ^ (2 * (2 * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, Nat.cast_pow, ← mul_pow]
      _ = (chessboardRho1 Q.card β ε₁) ^ (2 * (2 * n)) := by rw [hrho1_eq]
  · -- Case 2: `1 < B`, so `chessboardRho1 Q.card β ε₁ ≥ 1 ≥ tempGaugeExpect`.
    push Not at hB1
    have h1_le_rho : 1 ≤ chessboardRho1 Q.card β ε₁ := by
      rw [hrho1_eq]
      have hQ1 : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ
      have hB12 : 1 ≤ B ^ ((1 : ℝ) / 12) := Real.one_le_rpow hB1.le (by norm_num)
      nlinarith
    have hexp_le1 : tempGaugeExpect L β n
        (fun U => ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤ 1 := by
      unfold tempGaugeExpect
      rw [div_le_one (tempGaugeZ_pos β)]
      have hint_w : Integrable (tempGaugeWeight L β n) (tempHaar L n) :=
        Integrable.of_bound (measurable_tempGaugeWeight β).aestronglyMeasurable
          (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
          (Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos β U)]
            exact tempGaugeWeight_le β U)
      refine integral_mono ?_ hint_w fun U => ?_
      · refine Integrable.of_bound ?_ (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun t _ => by unfold indBadSlice; split_ifs <;> norm_num),
            abs_of_pos (tempGaugeWeight_pos β U)]
          have hp1 : (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤ 1 :=
            Finset.prod_le_one (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
              (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
          calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
            _ = tempGaugeWeight L β n U := one_mul _
            _ ≤ _ := tempGaugeWeight_le β U)
        refine ((Finset.measurable_prod _ fun t _ => ?_).mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
        have heq : (fun U : TempCfg L n => indBadSlice Q ε₁ (tempSlice U t)) =
            (fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) (tempSlice U t)) :=
          funext fun U => indBadSlice_eq_indObs Q ε₁ (tempSlice U t)
        rw [heq]
        exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable.comp
          (measurable_pi_lambda _ fun e => measurable_pi_apply (t, e))
      · have hp1 : (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) ≤ 1 :=
          Finset.prod_le_one (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
            (fun t _ => by unfold indBadSlice; split_ifs <;> norm_num)
        calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
          _ = tempGaugeWeight L β n U := one_mul _
    exact hexp_le1.trans (one_le_pow₀ h1_le_rho)

/-- **Even-`2n`-Slice Bad Event Chessboard Bound:**
    For any nonempty `Q`, `β ≥ 1/30`, `ε₁ > 0`, and any `m, n ≥ 1`:
    `tempGaugeExpect (∏ j : ZMod (2n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤ (chessboardRho2 Q.card β ε₁) ^ (2 * n)`. -/
theorem tempGaugeExpect_even_bad_le {m n : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁) :
    tempGaugeExpect (2 * (2 * m)) β n
        (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤
      (chessboardRho2 Q.card β ε₁) ^ (2 * n) := by
  set L := 2 * (2 * m)
  set B := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε₁)
  have hβpos : 0 < β := by linarith
  have hB_nn : 0 ≤ B := by positivity
  have hB_6 : B ^ ((1 : ℝ) / 6) = C_chess ^ 2 * β ^ (3 : ℝ) * Real.exp (-β * ε₁ / 6) := by
    dsimp only [B]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast C_chess 12, ← Real.rpow_mul C_chess_pos.le,
      ← Real.rpow_mul hβpos.le, ← Real.exp_mul]
    have h1 : ((12 : ℕ) : ℝ) * ((1 : ℝ) / 6) = ((2 : ℕ) : ℝ) := by norm_num
    have h2 : (18 : ℝ) * ((1 : ℝ) / 6) = 3 := by norm_num
    have h3 : -β * ε₁ * ((1 : ℝ) / 6) = -β * ε₁ / 6 := by ring
    rw [h1, h2, h3, Real.rpow_natCast]
  have hrho2_eq : chessboardRho2 Q.card β ε₁ = (Q.card : ℝ) * B ^ ((1 : ℝ) / 6) := by
    unfold chessboardRho2; rw [hB_6]; ring
  let pOf : Fin Q.card → (spatialTorus3D L).Plaq := fun i => (Q.equivFin.symm i).1
  have hzpar_even : ∀ j : ZMod (2 * n), zmodParity (parityEmbed n 0 j) = 0 := fun j => by
    ext
    unfold zmodParity parityEmbed
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    have hj : j.val < 2 * n := j.val_lt
    have h2j : 2 * j.val < 2 * (2 * n) := by omega
    have hc : 2 * (j.val : ZMod (2 * (2 * n))) = ((2 * j.val : ℕ) : ZMod (2 * (2 * n))) := by
      push_cast; ring
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2j]
    omega
  by_cases hB1 : B ≤ 1
  · have hpt : ∀ U : TempCfg L n,
        (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤
          ∑ f : ZMod (2 * n) → Fin Q.card,
            ∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U := by
      intro U
      have h1 : ∀ j : ZMod (2 * n),
          indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j)) ≤
            ∑ i : Fin Q.card, indBadPlaq (parityEmbed n 0 j) (pOf i) ε₁ U := by
        intro j; unfold indBadSlice; split_ifs with h
        · rcases h with ⟨p, hpQ, hpbad⟩
          let i0 : Fin Q.card := Q.equivFin ⟨p, hpQ⟩
          have hp0 : pOf i0 = p := by dsimp only [pOf, i0]; simp
          calc (1 : ℝ) = indBadPlaq (parityEmbed n 0 j) (pOf i0) ε₁ U := by
                rw [hp0]; unfold indBadPlaq; exact (if_pos hpbad).symm
            _ ≤ ∑ i : Fin Q.card, indBadPlaq (parityEmbed n 0 j) (pOf i) ε₁ U :=
                Finset.single_le_sum (f := fun i : Fin Q.card => indBadPlaq (parityEmbed n 0 j) (pOf i) ε₁ U)
                  (fun i _ => indBadPlaq_nonneg _ (pOf i) ε₁ U) (Finset.mem_univ i0)
        · exact Finset.sum_nonneg fun i _ => indBadPlaq_nonneg _ (pOf i) ε₁ U
      calc _ ≤ ∏ j : ZMod (2 * n), ∑ i : Fin Q.card, indBadPlaq (parityEmbed n 0 j) (pOf i) ε₁ U :=
            Finset.prod_le_prod (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num) (fun j _ => h1 j)
        _ = _ := Fintype.prod_sum _
    have hint_f : ∀ f : ZMod (2 * n) → Fin Q.card,
        Integrable (fun U : TempCfg L n =>
          (∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) * tempGaugeWeight L β n U) (tempHaar L n) :=
      fun f => Integrable.of_bound
        ((Finset.measurable_prod _ fun j _ => measurable_indBadPlaq _ (pOf (f j)) ε₁).mul
          (measurable_tempGaugeWeight β)).aestronglyMeasurable
        (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
        (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun j _ => indBadPlaq_nonneg _ (pOf (f j)) ε₁ U),
            abs_of_pos (tempGaugeWeight_pos β U)]
          have hp1 : (∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤ 1 :=
            Finset.prod_le_one (fun j _ => indBadPlaq_nonneg _ (pOf (f j)) ε₁ U)
              (fun j _ => indBadPlaq_le_one _ (pOf (f j)) ε₁ U)
          calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
            _ = tempGaugeWeight L β n U := one_mul _
            _ ≤ _ := tempGaugeWeight_le β U)
    have hint_lhs : Integrable (fun U : TempCfg L n =>
        (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) * tempGaugeWeight L β n U) (tempHaar L n) := by
      refine Integrable.of_bound ?_ (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun j _ => by unfold indBadSlice; split_ifs <;> norm_num),
          abs_of_pos (tempGaugeWeight_pos β U)]
        have hp1 : (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤ 1 :=
          Finset.prod_le_one (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
            (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
        calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
          _ = tempGaugeWeight L β n U := one_mul _
          _ ≤ _ := tempGaugeWeight_le β U)
      refine ((Finset.measurable_prod _ fun j _ => ?_).mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
      have heq : (fun U : TempCfg L n => indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) =
          (fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) (tempSlice U (parityEmbed n 0 j))) :=
        funext fun U => indBadSlice_eq_indObs Q ε₁ (tempSlice U (parityEmbed n 0 j))
      rw [heq]
      exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable.comp
        (measurable_pi_lambda _ fun e => measurable_pi_apply (parityEmbed n 0 j, e))
    have hsum_bd : tempGaugeExpect L β n
        (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤
        ∑ f : ZMod (2 * n) → Fin Q.card,
          tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) := by
      unfold tempGaugeExpect
      rw [← Finset.sum_div, ← integral_finsetSum _ (fun f _ => hint_f f)]
      refine div_le_div_of_nonneg_right (integral_mono hint_lhs (integrable_finsetSum _ fun f _ => hint_f f) fun U => ?_)
        (tempGaugeZ_pos β).le
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hpt U) (tempGaugeWeight_pos β U).le
    -- 6-class pigeonhole (`p_t = 0` fixed!)
    have heach : ∀ f : ZMod (2 * n) → Fin Q.card,
        tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤
          (B ^ ((1 : ℝ) / 6)) ^ (2 * n) := by
      intro f
      let cls6 : ZMod (2 * n) → Fin 3 × Fin 2 := fun j =>
        let c := plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))
        (c.1, c.2.1)
      let bucket : Fin 3 × Fin 2 → Finset (ZMod (2 * n)) :=
        fun c => Finset.univ.filter (fun j => cls6 j = c)
      have hsum_card : ∑ c : Fin 3 × Fin 2, (bucket c).card = 2 * n := by
        rw [← Finset.card_biUnion (fun c1 _ c2 _ hne => Finset.disjoint_left.mpr fun j h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hun : Finset.univ.biUnion bucket = Finset.univ := by ext j; simp [bucket]
        rw [hun, Finset.card_univ, ZMod.card]
      have hex_c : ∃ c : Fin 3 × Fin 2, 2 * n ≤ 6 * (bucket c).card := by
        by_contra hno; push Not at hno
        have hlt : ∑ c : Fin 3 × Fin 2, 6 * (bucket c).card < ∑ _c : Fin 3 × Fin 2, 2 * n :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hno c
        rw [← Finset.mul_sum, hsum_card, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hlt
        simp only [Fintype.card_prod, Fintype.card_fin] at hlt
        omega
      rcases hex_c with ⟨c, hc_card⟩
      let Ω : Finset (Idx4 (2 * m) (2 * m) m n) :=
        (bucket c).image (fun j => plaqToIdx (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j)))
      have hfull_cls : ∀ j ∈ bucket c,
          plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j)) = (c.1, c.2, 0) := fun j hj => by
        have h6 : cls6 j = c := (Finset.mem_filter.mp hj).2
        have h1 : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))).1 = c.1 := congrArg Prod.fst h6
        have h2 : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))).2.1 = c.2 := congrArg Prod.snd h6
        have h3 : (plaqToClass (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))).2.2 = 0 := hzpar_even j
        exact Prod.ext h1 (Prod.ext h2 h3)
      have hinj_on : Set.InjOn (fun j => plaqToIdx (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))) (bucket c : Set _) := by
        intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have h1 := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) (parityEmbed n 0 j1) (pOf (f j1))
        have h2 := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) (parityEmbed n 0 j2) (pOf (f j2))
        rw [hfull_cls j1 hj1] at h1; rw [hfull_cls j2 hj2] at h2
        have hpair : (parityEmbed n 0 j1, pOf (f j1)) = (parityEmbed n 0 j2, pOf (f j2)) := by
          rw [← h1, ← h2, heq]
        exact parityEmbed_injective n 0 (congrArg Prod.fst hpair)
      have hΩ_card : Ω.card = (bucket c).card := Finset.card_image_of_injOn hinj_on
      have hdrop : ∀ U : TempCfg L n,
          (∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤
            ∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2 0 idx).1 (classPlaq m n c.1 c.2 0 idx).2 ε₁ U := by
        intro U
        have hsub : (∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤
            ∏ j ∈ bucket c, indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U := by
          rw [← Finset.prod_sdiff (Finset.subset_univ (bucket c))]
          have hrest : (∏ j ∈ Finset.univ \ bucket c, indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤ 1 :=
            Finset.prod_le_one (fun j _ => indBadPlaq_nonneg _ (pOf (f j)) ε₁ U)
              (fun j _ => indBadPlaq_le_one _ (pOf (f j)) ε₁ U)
          calc _ ≤ 1 * ∏ j ∈ bucket c, indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U :=
                mul_le_mul_of_nonneg_right hrest (Finset.prod_nonneg fun j _ => indBadPlaq_nonneg _ (pOf (f j)) ε₁ U)
            _ = _ := one_mul _
        refine hsub.trans_eq ?_
        dsimp only [Ω]; rw [Finset.prod_image hinj_on]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hcp := classPlaq_plaqToClass_plaqToIdx (m := m) (n := n) (parityEmbed n 0 j) (pOf (f j))
        rw [hfull_cls j hj] at hcp; rw [hcp]
      have hcb := tempGaugeExpect_class_subset_le (m := m) (n := n) c.1 c.2 0 hβ hε₁ Ω
      have hmono : tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U) ≤
          tempGaugeExpect L β n (fun U =>
            ∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2 0 idx).1 (classPlaq m n c.1 c.2 0 idx).2 ε₁ U) := by
        unfold tempGaugeExpect
        refine div_le_div_of_nonneg_right (integral_mono (hint_f f) ?_ fun U =>
          mul_le_mul_of_nonneg_right (hdrop U) (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le
        exact Integrable.of_bound
          ((Finset.measurable_prod _ fun idx _ => measurable_indBadPlaq _ _ _).mul
            (measurable_tempGaugeWeight β)).aestronglyMeasurable
          (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
          (Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Finset.prod_nonneg fun _ _ => indBadPlaq_nonneg _ _ _ _),
              abs_of_pos (tempGaugeWeight_pos β U)]
            have hp1 : (∏ idx ∈ Ω, indBadPlaq (classPlaq m n c.1 c.2 0 idx).1
                (classPlaq m n c.1 c.2 0 idx).2 ε₁ U) ≤ 1 :=
              Finset.prod_le_one (fun _ _ => indBadPlaq_nonneg _ _ _ _) (fun _ _ => indBadPlaq_le_one _ _ _ _)
            calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
              _ = tempGaugeWeight L β n U := one_mul _
              _ ≤ _ := tempGaugeWeight_le β U)
      have hexp_le : ((2 * n : ℕ) : ℝ) / 6 ≤ (Ω.card : ℝ) := by
        rw [hΩ_card]
        have hcast : ((2 * n : ℕ) : ℝ) ≤ 6 * ((bucket c).card : ℝ) := by exact_mod_cast hc_card
        linarith
      have hB_pos : 0 < B := mul_pos (mul_pos (pow_pos C_chess_pos 12) (Real.rpow_pos_of_pos hβpos _)) (Real.exp_pos _)
      calc tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), indBadPlaq (parityEmbed n 0 j) (pOf (f j)) ε₁ U)
          ≤ B ^ Ω.card := hmono.trans hcb
        _ = B ^ (Ω.card : ℝ) := (Real.rpow_natCast B Ω.card).symm
        _ ≤ B ^ (((2 * n : ℕ) : ℝ) / 6) :=
            Real.rpow_le_rpow_of_exponent_ge hB_pos hB1 hexp_le
        _ = (B ^ ((1 : ℝ) / 6)) ^ (2 * n) := by
            rw [← Real.rpow_natCast (B ^ ((1 : ℝ) / 6)), ← Real.rpow_mul hB_nn]; congr 1; ring
    calc tempGaugeExpect L β n (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j)))
        ≤ ∑ _f : ZMod (2 * n) → Fin Q.card, (B ^ ((1 : ℝ) / 6)) ^ (2 * n) :=
          hsum_bd.trans (Finset.sum_le_sum fun f _ => heach f)
      _ = ((Q.card : ℝ) * B ^ ((1 : ℝ) / 6)) ^ (2 * n) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, Nat.cast_pow, ← mul_pow]
      _ = (chessboardRho2 Q.card β ε₁) ^ (2 * n) := by rw [hrho2_eq]
  · push Not at hB1
    have h1_le_rho : 1 ≤ chessboardRho2 Q.card β ε₁ := by
      rw [hrho2_eq]
      have hQ1 : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQ
      have hB6 : 1 ≤ B ^ ((1 : ℝ) / 6) := Real.one_le_rpow hB1.le (by norm_num)
      nlinarith
    have hexp_le1 : tempGaugeExpect L β n
        (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤ 1 := by
      unfold tempGaugeExpect
      rw [div_le_one (tempGaugeZ_pos β)]
      have hint_w : Integrable (tempGaugeWeight L β n) (tempHaar L n) :=
        Integrable.of_bound (measurable_tempGaugeWeight β).aestronglyMeasurable
          (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n)))
          (Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_of_pos (tempGaugeWeight_pos β U)]
            exact tempGaugeWeight_le β U)
      refine integral_mono ?_ hint_w fun U => ?_
      · refine Integrable.of_bound ?_ (kernelCMax (spatialTorus3D L) |β| ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun j _ => by unfold indBadSlice; split_ifs <;> norm_num),
            abs_of_pos (tempGaugeWeight_pos β U)]
          have hp1 : (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤ 1 :=
            Finset.prod_le_one (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
              (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
          calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
            _ = tempGaugeWeight L β n U := one_mul _
            _ ≤ _ := tempGaugeWeight_le β U)
        refine ((Finset.measurable_prod _ fun j _ => ?_).mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
        have heq : (fun U : TempCfg L n => indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) =
            (fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) (tempSlice U (parityEmbed n 0 j))) :=
          funext fun U => indBadSlice_eq_indObs Q ε₁ (tempSlice U (parityEmbed n 0 j))
        rw [heq]
        exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable.comp
          (measurable_pi_lambda _ fun e => measurable_pi_apply (parityEmbed n 0 j, e))
      · have hp1 : (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤ 1 :=
          Finset.prod_le_one (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
            (fun j _ => by unfold indBadSlice; split_ifs <;> norm_num)
        calc _ ≤ 1 * tempGaugeWeight L β n U := mul_le_mul_of_nonneg_right hp1 (tempGaugeWeight_pos β U).le
          _ = tempGaugeWeight L β n U := one_mul _
    exact hexp_le1.trans (one_le_pow₀ h1_le_rho)

end ChessboardProbabilityBounds

-- ============================================================================
-- Section 3: Unitary-Trace Spectral-Theorem-Free Operator Bounds
-- ============================================================================

section UnitaryTraceBounds

/-- Elementary log-convexity power inequality:
    if `a : ℕ → ℝ` is nonnegative and `a (j + 1) ^ 2 ≤ a j * a (j + 2)` for all `j`,
    then `a 1 ^ (k + 1) ≤ a 0 ^ k * a (k + 1)` for all `k`. -/
lemma log_convex_pow_le (a : ℕ → ℝ) (hnn : ∀ j, 0 ≤ a j)
    (hlc : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2)) :
    ∀ k : ℕ, a 1 ^ (k + 1) ≤ a 0 ^ k * a (k + 1) := by
  have hstep : ∀ k : ℕ, a 1 * a k ≤ a 0 * a (k + 1) := by
    intro k; induction k with
    | zero => rw [mul_comm]
    | succ k ih =>
        by_cases hak : a k = 0
        · have h0 : a (k + 1) ^ 2 ≤ 0 := by simpa [hak] using hlc k
          have h1 : a (k + 1) = 0 := sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
          rw [h1, mul_zero]; exact mul_nonneg (hnn 0) (hnn (k + 2))
        · have hpos : 0 < a k := lt_of_le_of_ne (hnn k) (Ne.symm hak)
          have hmul : a k * (a 1 * a (k + 1)) ≤ a k * (a 0 * a (k + 2)) := by
            calc a k * (a 1 * a (k + 1)) = (a 1 * a k) * a (k + 1) := by ring
              _ ≤ (a 0 * a (k + 1)) * a (k + 1) := mul_le_mul_of_nonneg_right ih (hnn (k + 1))
              _ = a 0 * a (k + 1) ^ 2 := by ring
              _ ≤ a 0 * (a k * a (k + 2)) := mul_le_mul_of_nonneg_left (hlc k) (hnn 0)
              _ = a k * (a 0 * a (k + 2)) := by ring
          exact le_of_mul_le_mul_left hmul hpos
  intro k; induction k with
  | zero => simp
  | succ k ih =>
      calc a 1 ^ (k + 2) = a 1 ^ (k + 1) * a 1 := by ring
        _ ≤ (a 0 ^ k * a (k + 1)) * a 1 := mul_le_mul_of_nonneg_right ih (hnn 1)
        _ = a 0 ^ k * (a 1 * a (k + 1)) := by ring
        _ ≤ a 0 ^ k * (a 0 * a (k + 2)) := mul_le_mul_of_nonneg_left (hstep (k + 1)) (pow_nonneg (hnn 0) k)
        _ = a 0 ^ (k + 1) * a (k + 2) := by ring

/-- Elementary asymptotic cancellation: if `X ^ (2 * n) ≤ C * Y ^ (2 * n)` for all `n ≥ 1`
    with `0 ≤ X`, `0 ≤ Y`, `0 < C`, then `X ≤ Y`. (Proved via Bernoulli's inequality.) -/
lemma le_of_pow_two_mul_le_const_mul {X Y C : ℝ} (_hX : 0 ≤ X) (hY : 0 ≤ Y) (_hC : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → X ^ (2 * n) ≤ C * Y ^ (2 * n)) : X ≤ Y := by
  by_contra hlt; push Not at hlt
  by_cases hY0 : Y = 0
  · have h1 := h 1 (le_refl 1)
    rw [hY0, zero_pow (by norm_num), mul_zero] at h1
    have hX0 : X = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg X))
    linarith
  · have hYpos : 0 < Y := lt_of_le_of_ne hY (Ne.symm hY0)
    set r := X / Y
    have hr1 : 1 < r := (one_lt_div hYpos).mpr hlt
    have hδ : 0 < r - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (2 * (r - 1)))
    have hn1 : 1 ≤ n + 1 := by omega
    have hpow := h (n + 1) hn1
    have hrpow : r ^ (2 * (n + 1)) ≤ C := by
      dsimp only [r]; rw [div_pow, div_le_iff₀ (pow_pos hYpos _)]
      exact hpow
    have hbern : 1 + ((2 * (n + 1) : ℕ) : ℝ) * (r - 1) ≤ r ^ (2 * (n + 1)) := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) (2 * (n + 1))
      simpa [sub_add_cancel] using hb
    have hgt : C < 1 + ((2 * (n + 1) : ℕ) : ℝ) * (r - 1) := by
      have h1 : C < (n : ℝ) * (2 * (r - 1)) := (div_lt_iff₀ (by positivity)).mp hn
      push_cast; linarith
    linarith

/-- The asymptotic cancellation only needs the inequality on a tail of
periods. Taking a subsequence of multiples puts every positive test
period in that tail. -/
lemma le_of_pow_two_mul_le_const_mul_of_tail {X Y C : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hC : 0 < C) (N : ℕ) (h : ∀ n : ℕ, N ≤ n → X ^ (2*n) ≤ C * Y ^ (2*n)) :
    X ≤ Y := by
  let k := N+1
  have hk : k ≠ 0 := by omega
  have hp : X^k ≤ Y^k := by
    refine le_of_pow_two_mul_le_const_mul (pow_nonneg hX _) (pow_nonneg hY _) hC fun n hn => ?_
    rw [← pow_mul, ← pow_mul]
    have he : k*(2*n) = 2*(k*n) := by ring
    rw [he]
    exact h (k*n) ((Nat.le_succ N).trans (Nat.le_mul_of_pos_right k (by omega)))
  exact le_of_not_gt fun hlt => (not_le_of_gt (pow_lt_pow_left₀ hlt hY hk)) hp

/-- Elementary Cauchy–Schwarz inequality for `l2Inner` / `l2NormSq` on any probability measure. -/
lemma l2Inner_sq_le_l2NormSq_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g : BoundedMeasurableObs Ω) :
    (l2Inner μ f g) ^ 2 ≤ l2NormSq μ f * l2NormSq μ g := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * l2NormSq μ f + 2 * t * l2Inner μ f g + l2NormSq μ g := fun t => by
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hf2 : Integrable (fun x => (f x) ^ 2) μ := (f.pow 2).integrable μ
    have hg2 : Integrable (fun x => (g x) ^ 2) μ := (g.pow 2).integrable μ
    have hfg : Integrable (fun x => f x * g x) μ := (f * g).integrable μ
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hf2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => 2 * t * (f x * g x)) μ := hfg.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) μ := h1.add h2
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * (f x) ^ 2 + 2 * t * (f x * g x)) + (g x) ^ 2 := by funext x; ring
    rw [hexp, integral_add h12 hg2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  by_cases hf0 : l2NormSq μ f = 0
  · by_contra hlt; push Not at hlt
    rw [hf0, zero_mul] at hlt
    have hne : l2Inner μ f g ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hlt; linarith
    have hbad := hq (-(l2NormSq μ g + 1) / (2 * l2Inner μ f g))
    rw [hf0, mul_zero, zero_add] at hbad
    have hcancel : 2 * (-(l2NormSq μ g + 1) / (2 * l2Inner μ f g)) * l2Inner μ f g = -(l2NormSq μ g + 1) := by
      field_simp [hne]
    rw [hcancel] at hbad; linarith
  · have hfpos : 0 < l2NormSq μ f := lt_of_le_of_ne (l2NormSq_nonneg μ f) (Ne.symm hf0)
    have hmin := hq (-l2Inner μ f g / l2NormSq μ f)
    have hmul := mul_nonneg hfpos.le hmin
    have hsimp : l2NormSq μ f * ((-l2Inner μ f g / l2NormSq μ f) ^ 2 * l2NormSq μ f +
        2 * (-l2Inner μ f g / l2NormSq μ f) * l2Inner μ f g + l2NormSq μ g) =
        l2NormSq μ f * l2NormSq μ g - (l2Inner μ f g) ^ 2 := by
      field_simp [hfpos.ne']; ring
    linarith

/-- Self-adjoint nonnegative bounded measurable kernel on `SpatialConfig (spatialTorus3D L)`. -/
structure SymmNonnegKernel (L : ℕ) [NeZero L] where
  κ : SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L) → ℝ
  meas : Measurable (Function.uncurry κ)
  nonneg : ∀ U V, 0 ≤ κ U V
  symm : ∀ U V, κ U V = κ V U
  M : ℝ
  M_nonneg : 0 ≤ M
  le_M : ∀ U V, κ U V ≤ M

/-- Integral operator `opK K f U := ∫ V, K.κ U V * f V ∂(sliceHaar (spatialTorus3D L))`. -/
def opK {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) →ₗ[ℝ]
      BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun f :=
    { toFun := fun U => ∫ V, K.κ U V * f V ∂(sliceHaar (spatialTorus3D L))
      measurable' := by
        have hm : Measurable (fun p : SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L) =>
            K.κ p.1 p.2 * f p.2) :=
          K.meas.mul (f.measurable.comp measurable_snd)
        exact hm.stronglyMeasurable.integral_prod_right'.measurable
      bounded' := by
        rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
        refine ⟨K.M * Mf, fun U => ?_⟩
        calc |∫ V, K.κ U V * f V ∂(sliceHaar (spatialTorus3D L))|
            ≤ ∫ V, |K.κ U V * f V| ∂(sliceHaar (spatialTorus3D L)) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _V, K.M * Mf ∂(sliceHaar (spatialTorus3D L)) := by
              refine integral_mono ?_ (integrable_const _) fun V => ?_
              · refine Integrable.of_bound
                  (((K.meas.comp (measurable_const.prodMk measurable_id)).mul f.measurable).abs).aestronglyMeasurable
                  (K.M * Mf) (Eventually.of_forall fun V => by
                    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (K.nonneg U V)]
                    exact mul_le_mul (K.le_M U V) (hMf V) (abs_nonneg _) K.M_nonneg)
              · rw [abs_mul, abs_of_nonneg (K.nonneg U V)]
                exact mul_le_mul (K.le_M U V) (hMf V) (abs_nonneg _) K.M_nonneg
          _ = K.M * Mf := by rw [integral_const, probReal_univ, one_smul] }
  map_add' f g := by
    ext U
    have hint : ∀ h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)),
        Integrable (fun V => K.κ U V * h V) (sliceHaar (spatialTorus3D L)) := fun h => by
      rcases h.nonneg_bound with ⟨Mh, _, hMh⟩
      exact Integrable.of_bound
        ((K.meas.comp (measurable_const.prodMk measurable_id)).mul h.measurable).aestronglyMeasurable
        (K.M * Mh) (Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg U V)]
          exact mul_le_mul (K.le_M U V) (hMh V) (abs_nonneg _) K.M_nonneg)
    change ∫ V, K.κ U V * (f V + g V) ∂(sliceHaar (spatialTorus3D L)) =
      (∫ V, K.κ U V * f V ∂(sliceHaar (spatialTorus3D L))) +
        (∫ V, K.κ U V * g V ∂(sliceHaar (spatialTorus3D L)))
    simp_rw [mul_add]
    exact integral_add (hint f) (hint g)
  map_smul' c f := by
    ext U
    change ∫ V, K.κ U V * (c * f V) ∂(sliceHaar (spatialTorus3D L)) =
      c * ∫ V, K.κ U V * f V ∂(sliceHaar (spatialTorus3D L))
    rw [← integral_const_mul]
    congr 1; funext V; ring

lemma opK_selfAdjoint {L : ℕ} [NeZero L] (K : SymmNonnegKernel L)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2Inner (sliceHaar (spatialTorus3D L)) f (opK K g) =
      l2Inner (sliceHaar (spatialTorus3D L)) (opK K f) g := by
  set μ := sliceHaar (spatialTorus3D L)
  rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
  rcases g.nonneg_bound with ⟨Mg, hMg0, hMg⟩
  have hint : Integrable (fun p : SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L) =>
      f p.1 * (K.κ p.1 p.2 * g p.2)) (μ.prod μ) :=
    Integrable.of_bound
      ((f.measurable.comp measurable_fst).mul (K.meas.mul (g.measurable.comp measurable_snd))).aestronglyMeasurable
      (Mf * (K.M * Mg)) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.nonneg p.1 p.2)]
        exact mul_le_mul (hMf p.1) (mul_le_mul (K.le_M p.1 p.2) (hMg p.2) (abs_nonneg _) K.M_nonneg)
          (mul_nonneg (K.nonneg p.1 p.2) (abs_nonneg _)) hMf0)
  unfold l2Inner
  calc ∫ U, f U * (∫ V, K.κ U V * g V ∂μ) ∂μ
      = ∫ U, ∫ V, f U * (K.κ U V * g V) ∂μ ∂μ := by
          congr 1; funext U; rw [integral_const_mul]
    _ = ∫ V, ∫ U, f U * (K.κ U V * g V) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ V, (∫ U, K.κ V U * f U ∂μ) * g V ∂μ := by
          congr 1; funext V; rw [← integral_mul_const]
          congr 1; funext U; rw [K.symm U V]; ring

/-- Iterated kernel `iterK K k` (`k ≥ 1`). -/
def iterK {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ℕ → SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L) → ℝ
  | 0, _, _ => 0
  | 1, U, V => K.κ U V
  | k + 2, U, V => ∫ W, K.κ U W * iterK K (k + 1) W V ∂(sliceHaar (spatialTorus3D L))

lemma iterK_props {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ∀ k : ℕ, 1 ≤ k →
      Measurable (Function.uncurry (iterK K k)) ∧
      (∀ U V, 0 ≤ iterK K k U V) ∧
      (∀ U V, iterK K k U V ≤ K.M ^ k)
  | 0, h => by omega
  | 1, _ => ⟨K.meas, K.nonneg, fun U V => by simpa [iterK] using K.le_M U V⟩
  | k + 2, _ => by
      rcases iterK_props K (k + 1) (by omega) with ⟨hm, hnn, hle⟩
      have hprod : Measurable (fun p : (SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L)) ×
          SpatialConfig (spatialTorus3D L) => K.κ p.1.1 p.2 * iterK K (k + 1) p.2 p.1.2) :=
        (K.meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      refine ⟨hprod.stronglyMeasurable.integral_prod_right'.measurable,
        fun U V => integral_nonneg fun W => mul_nonneg (K.nonneg U W) (hnn W V), fun U V => ?_⟩
      have hint : Integrable (fun W => K.κ U W * iterK K (k + 1) W V) (sliceHaar (spatialTorus3D L)) :=
        Integrable.of_bound
          (((K.meas.comp (measurable_const.prodMk measurable_id)).mul
            (hm.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
          (K.M * K.M ^ (k + 1)) (Eventually.of_forall fun W => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg U W), abs_of_nonneg (hnn W V)]
            exact mul_le_mul (K.le_M U W) (hle W V) (hnn W V) K.M_nonneg)
      calc iterK K (k + 2) U V
          ≤ ∫ _W, K.M * K.M ^ (k + 1) ∂(sliceHaar (spatialTorus3D L)) :=
            integral_mono hint (integrable_const _) fun W =>
              mul_le_mul (K.le_M U W) (hle W V) (hnn W V) K.M_nonneg
        _ = K.M ^ (k + 2) := by rw [integral_const, probReal_univ, one_smul]; ring

lemma opK_pow_eq_iterK {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ∀ k : ℕ, 1 ≤ k → ∀ (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
      (U : SpatialConfig (spatialTorus3D L)),
      (((opK K) ^ k) f) U = ∫ V, iterK K k U V * f V ∂(sliceHaar (spatialTorus3D L))
  | 0, h => by omega
  | 1, _ => fun f U => rfl
  | k + 2, _ => fun f U => by
      have ih := opK_pow_eq_iterK K (k + 1) (by omega) f
      rw [pow_succ']
      change ∫ W, K.κ U W * (((opK K) ^ (k + 1)) f W) ∂(sliceHaar (spatialTorus3D L)) = _
      simp_rw [ih]
      rcases iterK_props K (k + 1) (by omega) with ⟨hm, hnn, hle⟩
      rcases f.nonneg_bound with ⟨Mf, _, hMf⟩
      set μ := sliceHaar (spatialTorus3D L)
      have hint : Integrable (fun p : SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L) =>
          K.κ U p.1 * (iterK K (k + 1) p.1 p.2 * f p.2)) (μ.prod μ) :=
        Integrable.of_bound
          (((K.meas.comp (measurable_const.prodMk measurable_fst)).mul
            (hm.mul (f.measurable.comp measurable_snd)))).aestronglyMeasurable
          (K.M * (K.M ^ (k + 1) * Mf)) (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.nonneg U p.1),
              abs_of_nonneg (hnn p.1 p.2)]
            exact mul_le_mul (K.le_M U p.1)
              (mul_le_mul (hle p.1 p.2) (hMf p.2) (abs_nonneg _) (pow_nonneg K.M_nonneg _))
              (mul_nonneg (hnn p.1 p.2) (abs_nonneg _)) K.M_nonneg)
      calc ∫ W, K.κ U W * (∫ V, iterK K (k + 1) W V * f V ∂μ) ∂μ
          = ∫ W, ∫ V, K.κ U W * (iterK K (k + 1) W V * f V) ∂μ ∂μ := by
              congr 1; funext W; rw [integral_const_mul]
        _ = ∫ V, ∫ W, K.κ U W * (iterK K (k + 1) W V * f V) ∂μ ∂μ := integral_integral_swap hint
        _ = ∫ V, (∫ W, K.κ U W * iterK K (k + 1) W V ∂μ) * f V ∂μ := by
              congr 1; funext V; rw [← integral_mul_const]; congr 1; funext W; ring

lemma iterK_add {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j → ∀ U V,
      iterK K (k + j) U V = ∫ W, iterK K k U W * iterK K j W V ∂(sliceHaar (spatialTorus3D L))
  | 0, hk => by omega
  | 1, _ => fun j hj U V => by
      cases j with
      | zero => omega
      | succ j' =>
          have heq : 1 + (j' + 1) = j' + 2 := by omega
          rw [heq]; rfl
  | k + 2, _ => fun j hj U V => by
      have ih := iterK_add K (k + 1) (by omega) j hj
      have heq : k + 2 + j = (k + j) + 2 := by omega
      have heq2 : k + j + 1 = k + 1 + j := by omega
      rw [heq]
      change ∫ X, K.κ U X * iterK K (k + j + 1) X V ∂(sliceHaar (spatialTorus3D L)) = _
      rw [heq2]
      simp_rw [ih]
      rcases iterK_props K (k + 1) (by omega) with ⟨hm1, hnn1, hle1⟩
      rcases iterK_props K j hj with ⟨hm2, hnn2, hle2⟩
      set μ := sliceHaar (spatialTorus3D L)
      have hint : Integrable (fun p : SpatialConfig (spatialTorus3D L) × SpatialConfig (spatialTorus3D L) =>
          K.κ U p.1 * (iterK K (k + 1) p.1 p.2 * iterK K j p.2 V)) (μ.prod μ) :=
        Integrable.of_bound
          (((K.meas.comp (measurable_const.prodMk measurable_fst)).mul
            (hm1.mul (hm2.comp (measurable_snd.prodMk measurable_const))))).aestronglyMeasurable
          (K.M * (K.M ^ (k + 1) * K.M ^ j)) (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (K.nonneg U p.1),
              abs_of_nonneg (hnn1 p.1 p.2), abs_of_nonneg (hnn2 p.2 V)]
            exact mul_le_mul (K.le_M U p.1)
              (mul_le_mul (hle1 p.1 p.2) (hle2 p.2 V) (hnn2 p.2 V) (pow_nonneg K.M_nonneg _))
              (mul_nonneg (hnn1 p.1 p.2) (hnn2 p.2 V)) K.M_nonneg)
      calc ∫ X, K.κ U X * (∫ W, iterK K (k + 1) X W * iterK K j W V ∂μ) ∂μ
          = ∫ X, ∫ W, K.κ U X * (iterK K (k + 1) X W * iterK K j W V) ∂μ ∂μ := by
              congr 1; funext X; rw [integral_const_mul]
        _ = ∫ W, ∫ X, K.κ U X * (iterK K (k + 1) X W * iterK K j W V) ∂μ ∂μ := integral_integral_swap hint
        _ = ∫ W, (∫ X, K.κ U X * iterK K (k + 1) X W ∂μ) * iterK K j W V ∂μ := by
              congr 1; funext W; rw [← integral_mul_const]; congr 1; funext X; ring

lemma iterK_symm {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ∀ k : ℕ, 1 ≤ k → ∀ U V, iterK K k U V = iterK K k V U
  | 0, h => by omega
  | 1, _ => fun U V => K.symm U V
  | k + 2, _ => fun U V => by
      have ih := iterK_symm K (k + 1) (by omega)
      have hadd := iterK_add K (k + 1) (by omega) 1 (le_refl 1) V U
      have hcomm : k + 1 + 1 = k + 2 := by omega
      rw [hcomm] at hadd
      rw [hadd]
      change ∫ W, K.κ U W * iterK K (k + 1) W V ∂(sliceHaar (spatialTorus3D L)) =
        ∫ W, iterK K (k + 1) V W * K.κ W U ∂(sliceHaar (spatialTorus3D L))
      congr 1; funext W; rw [K.symm U W, ih W V, mul_comm]

/-- **Spectral-Theorem-Free Hilbert–Schmidt Trace Bound for `(opK K)^k`:**
    `‖(opK K)^k f‖₂² ≤ (∫ U, iterK K (2*k) U U) * ‖f‖₂²`. -/
theorem opK_pow_l2NormSq_le_trace {L : ℕ} [NeZero L] (K : SymmNonnegKernel L)
    {k : ℕ} (hk : 1 ≤ k) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2NormSq (sliceHaar (spatialTorus3D L)) (((opK K) ^ k) f) ≤
      (∫ U, iterK K (2 * k) U U ∂(sliceHaar (spatialTorus3D L))) *
        l2NormSq (sliceHaar (spatialTorus3D L)) f := by
  set μ := sliceHaar (spatialTorus3D L)
  rcases iterK_props K k hk with ⟨hm, hnn, hle⟩
  rcases f.nonneg_bound with ⟨Mf, hMf0, hMf⟩
  have hpt : ∀ U, ((((opK K) ^ k) f) U) ^ 2 ≤
      (∫ V, (iterK K k U V) ^ 2 ∂μ) * l2NormSq μ f := by
    intro U
    rw [opK_pow_eq_iterK K k hk f U]
    let gU : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
      { toFun := fun V => iterK K k U V
        measurable' := hm.comp (measurable_const.prodMk measurable_id)
        bounded' := ⟨K.M ^ k, fun V => by rw [abs_of_nonneg (hnn U V)]; exact hle U V⟩ }
    have hcs := l2Inner_sq_le_l2NormSq_mul μ gU f
    exact hcs
  have hint_sq : Integrable (fun U => (∫ V, (iterK K k U V) ^ 2 ∂μ) * l2NormSq μ f) μ := by
    have hm1 : Measurable (fun U => ∫ V, (iterK K k U V) ^ 2 ∂μ) :=
      (hm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound (hm1.mul measurable_const).aestronglyMeasurable
      ((K.M ^ k) ^ 2 * l2NormSq μ f) (Eventually.of_forall fun U => ?_)
    have hnn_int : 0 ≤ ∫ V, (iterK K k U V) ^ 2 ∂μ := integral_nonneg fun V => sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn_int, abs_of_nonneg (l2NormSq_nonneg μ f)]
    refine mul_le_mul_of_nonneg_right ?_ (l2NormSq_nonneg μ f)
    calc ∫ V, (iterK K k U V) ^ 2 ∂μ
        ≤ ∫ _V, (K.M ^ k) ^ 2 ∂μ :=
          integral_mono (Integrable.of_bound
            ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
            ((K.M ^ k) ^ 2) (Eventually.of_forall fun V => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hnn U V) (hle U V) 2))
            (integrable_const _) (fun V => pow_le_pow_left₀ (hnn U V) (hle U V) 2)
      _ = (K.M ^ k) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hint_lhs : Integrable (fun U => ((((opK K) ^ k) f) U) ^ 2) μ :=
    ((((opK K) ^ k) f).pow 2).integrable μ
  calc l2NormSq μ (((opK K) ^ k) f)
      ≤ ∫ U, (∫ V, (iterK K k U V) ^ 2 ∂μ) * l2NormSq μ f ∂μ :=
        integral_mono hint_lhs hint_sq hpt
    _ = (∫ U, (∫ V, (iterK K k U V) ^ 2 ∂μ) ∂μ) * l2NormSq μ f := integral_mul_const _ _
    _ = (∫ U, iterK K (2 * k) U U ∂μ) * l2NormSq μ f := by
        congr 1; congr 1; funext U
        rw [two_mul, iterK_add K k hk k hk U U]
        congr 1; funext V; rw [sq, iterK_symm K k hk V U]

/-- **Spectral-Theorem-Free Power-Trace Inequality for `‖opK K f‖₂²`:**
    `(‖opK K f‖₂²)^k ≤ Tr(K^(2k)) * (‖f‖₂²)^k` for all `k ≥ 1`. -/
theorem opK_l2NormSq_pow_le_trace {L : ℕ} [NeZero L] (K : SymmNonnegKernel L)
    {k : ℕ} (hk : 1 ≤ k) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (l2NormSq (sliceHaar (spatialTorus3D L)) (opK K f)) ^ k ≤
      (∫ U, iterK K (2 * k) U U ∂(sliceHaar (spatialTorus3D L))) *
        (l2NormSq (sliceHaar (spatialTorus3D L)) f) ^ k := by
  set μ := sliceHaar (spatialTorus3D L)
  let a : ℕ → ℝ := fun j => l2NormSq μ (((opK K) ^ j) f)
  have hnn : ∀ j, 0 ≤ a j := fun j => l2NormSq_nonneg μ _
  have hlc : ∀ j, a (j + 1) ^ 2 ≤ a j * a (j + 2) := fun j => by
    have heq : a (j + 1) = l2Inner μ (((opK K) ^ j) f) (((opK K) ^ (j + 2)) f) := by
      dsimp only [a]
      rw [← l2Inner_self_eq_l2NormSq, pow_succ', Module.End.mul_apply, ← opK_selfAdjoint K]
      congr 1; rw [pow_succ', pow_succ']; rfl
    rw [heq]
    exact l2Inner_sq_le_l2NormSq_mul μ _ _
  cases k with
  | zero => omega
  | succ k' =>
      have hpow := log_convex_pow_le a hnn hlc k'
      have htr := opK_pow_l2NormSq_le_trace K (k := k' + 1) (by omega) f
      have ha1 : a 1 = l2NormSq μ (opK K f) := by simp [a]
      have ha0 : a 0 = l2NormSq μ f := by simp [a]
      rw [ha1, ha0] at hpow
      calc (l2NormSq μ (opK K f)) ^ (k' + 1)
          ≤ (l2NormSq μ f) ^ k' * a (k' + 1) := hpow
        _ ≤ (l2NormSq μ f) ^ k' * ((∫ U, iterK K (2 * (k' + 1)) U U ∂μ) * l2NormSq μ f) :=
            mul_le_mul_of_nonneg_left htr (pow_nonneg (l2NormSq_nonneg μ f) k')
        _ = (∫ U, iterK K (2 * (k' + 1)) U U ∂μ) * (l2NormSq μ f) ^ (k' + 1) := by ring

/-- **Spectral-Theorem-Free Power-Trace Inequality for `⟨f, opK K f⟩`:**
    `(⟨f, opK K f⟩)^(2k) ≤ Tr(K^(2k)) * (‖f‖₂²)^(2k)` for all `k ≥ 1`. -/
theorem opK_inner_pow_le_trace {L : ℕ} [NeZero L] (K : SymmNonnegKernel L)
    {k : ℕ} (hk : 1 ≤ k) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (l2Inner (sliceHaar (spatialTorus3D L)) f (opK K f)) ^ (2 * k) ≤
      (∫ U, iterK K (2 * k) U U ∂(sliceHaar (spatialTorus3D L))) *
        (l2NormSq (sliceHaar (spatialTorus3D L)) f) ^ (2 * k) := by
  set μ := sliceHaar (spatialTorus3D L)
  have hcs : (l2Inner μ f (opK K f)) ^ 2 ≤ l2NormSq μ f * l2NormSq μ (opK K f) :=
    l2Inner_sq_le_l2NormSq_mul μ f (opK K f)
  calc (l2Inner μ f (opK K f)) ^ (2 * k)
      = ((l2Inner μ f (opK K f)) ^ 2) ^ k := by rw [pow_mul]
    _ ≤ (l2NormSq μ f * l2NormSq μ (opK K f)) ^ k :=
        pow_le_pow_left₀ (sq_nonneg _) hcs k
    _ = (l2NormSq μ f) ^ k * (l2NormSq μ (opK K f)) ^ k := mul_pow _ _ k
    _ ≤ (l2NormSq μ f) ^ k * ((∫ U, iterK K (2 * k) U U ∂μ) * (l2NormSq μ f) ^ k) :=
        mul_le_mul_of_nonneg_left (opK_l2NormSq_pow_le_trace K hk f) (pow_nonneg (l2NormSq_nonneg μ f) k)
    _ = (∫ U, iterK K (2 * k) U U ∂μ) * (l2NormSq μ f) ^ (2 * k) := by rw [two_mul, pow_add]; ring

/-- Measure-preserving curry equivalence between `TempCfg L n` and `ZMod (2 * (2 * n)) → SpatialConfig (spatialTorus3D L)`. -/
def tempCfgToSlicesEquiv (L n : ℕ) [NeZero L] [NeZero (2 * (2 * n))] :
    TempCfg L n ≃ᵐ (ZMod (2 * (2 * n)) → SpatialConfig (spatialTorus3D L)) where
  toFun U t e := U (t, e)
  invFun f te := f te.1 te.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_lambda _ fun t =>
    measurable_pi_lambda _ fun e => measurable_pi_apply (t, e)
  measurable_invFun := measurable_pi_lambda _ fun te =>
    (measurable_pi_apply te.2).comp (measurable_pi_apply te.1)

lemma measurePreserving_tempCfgToSlicesEquiv (L n : ℕ) [NeZero L] [NeZero (2 * (2 * n))] :
    MeasurePreserving (tempCfgToSlicesEquiv L n) (tempHaar L n)
      (Measure.pi fun _ : ZMod (2 * (2 * n)) => sliceHaar (spatialTorus3D L)) := by
  have hsymm : MeasurePreserving (tempCfgToSlicesEquiv L n).symm
      (Measure.pi fun _ : ZMod (2 * (2 * n)) => sliceHaar (spatialTorus3D L)) (tempHaar L n) := by
    refine ⟨(tempCfgToSlicesEquiv L n).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (tempCfgToSlicesEquiv L n).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (tempCfgToSlicesEquiv L n).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun t : ZMod (2 * (2 * n)) => Set.univ.pi (fun e : (spatialTorus3D L).Edge => s (t, e))) := by
      ext f; simp [tempCfgToSlicesEquiv]
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ t : ZMod (2 * (2 * n)),
        sliceHaar (spatialTorus3D L) (Set.univ.pi fun e => s (t, e)) =
          ∏ e : (spatialTorus3D L).Edge, su2Haar (s (t, e)) := fun t => by
      unfold sliceHaar; exact Measure.pi_pi _ _
    simp_rw [hinner]
    rw [← Fintype.prod_prod_type']
  exact hsymm.symm (tempCfgToSlicesEquiv L n).symm

/-- Chain integral of a `SymmNonnegKernel` equals `iterK K (k + 1) U₀ U_end`. -/
lemma pathIntegral_iterK_eq {L : ℕ} [NeZero L] (K : SymmNonnegKernel L) :
    ∀ (k : ℕ) (U₀ U_end : SpatialConfig (spatialTorus3D L)),
      (∫ W : Fin k → SpatialConfig (spatialTorus3D L),
        (∏ i : Fin k, K.κ (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W i.castSucc)
          (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W i.succ)) *
        K.κ (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W (Fin.last k)) U_end
        ∂(pathHaar (spatialTorus3D L) k)) = iterK K (k + 1) U₀ U_end
  | 0, U₀, U_end => by
      have h1 : ∀ W : Fin 0 → SpatialConfig (spatialTorus3D L),
          (∏ i : Fin 0, K.κ (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W i.castSucc)
            (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W i.succ)) *
          K.κ (Fin.cons (α := fun _ => SpatialConfig (spatialTorus3D L)) U₀ W (Fin.last 0)) U_end =
            K.κ U₀ U_end := fun W => by simp [Fin.last_zero]
      simp_rw [h1]
      rw [integral_const, probReal_univ, one_smul]; rfl
  | k + 1, U₀, U_end => by
      let S := spatialTorus3D L
      have hsplit : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
          (pathHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) := by
        unfold pathHaar
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
      let g : (Fin (k + 1) → SpatialConfig S) → ℝ := fun W =>
        (∏ i : Fin (k + 1), K.κ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W i.castSucc)
          (Fin.cons (α := fun _ => SpatialConfig S) U₀ W i.succ)) *
        K.κ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last (k + 1))) U_end
      have hg_eq : ∀ p : SpatialConfig S × (Fin k → SpatialConfig S),
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
            K.κ U₀ p.1 *
              ((∏ i : Fin k, K.κ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 i.castSucc)
                (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 i.succ)) *
              K.κ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 (Fin.last k)) U_end) := fun p => by
        dsimp only [g]
        rw [Fin.prod_univ_succ]
        have h1 : Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons p.1 p.2) (0 : Fin (k + 1)).succ = p.1 := by
          rw [Fin.cons_succ, Fin.cons_zero]
        have hlast : Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) (Fin.last (k + 1)) =
            Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2 (Fin.last k) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, h1, Fin.castSucc_succ, Fin.cons_succ, hlast]
        ring
      have hcomp_eq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm p)) =
          fun p => g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
        funext p; rw [piFinSuccAbove_zero_symm_eq_cons]
      have hmeas_g : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
        have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
            Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
          have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
              Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm := by
            funext p; exact (piFinSuccAbove_zero_symm_eq_cons p).symm
          rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
        have hconsU : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
            Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
          have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
              Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) =
              (fun q : SpatialConfig S × (Fin (k + 1) → SpatialConfig S) =>
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => SpatialConfig S) 0).symm q) ∘
                (fun p => (U₀, Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) := by
            funext p; exact (piFinSuccAbove_zero_symm_eq_cons (U₀, Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)).symm
          rw [heq]
          exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable.comp (measurable_const.prodMk hcons)
        refine (Finset.measurable_prod _ fun (i : Fin (k + 1)) _ => K.meas.comp
          (((measurable_pi_apply i.castSucc).comp hconsU).prodMk ((measurable_pi_apply i.succ).comp hconsU))).mul ?_
        exact K.meas.comp (((measurable_pi_apply (Fin.last (k + 1))).comp hconsU).prodMk measurable_const)
      have hint : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          g (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) ((sliceHaar S).prod (pathHaar S k)) :=
        Integrable.of_bound hmeas_g.aestronglyMeasurable (K.M ^ (k + 2)) (Eventually.of_forall fun p => by
          dsimp only [g]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => K.nonneg _ _),
            abs_of_nonneg (K.nonneg _ _)]
          have h1 : (∏ i : Fin (k + 1),
              K.κ (Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons p.1 p.2) i.castSucc)
                (Fin.cons (α := fun _ => SpatialConfig S) U₀ (Fin.cons p.1 p.2) i.succ)) ≤ K.M ^ (k + 1) := by
            calc _ ≤ ∏ _i : Fin (k + 1), K.M :=
                  Finset.prod_le_prod (fun _ _ => K.nonneg _ _) (fun _ _ => K.le_M _ _)
              _ = K.M ^ (k + 1) := by simp
          calc _ ≤ K.M ^ (k + 1) * K.M := mul_le_mul h1 (K.le_M _ _) (K.nonneg _ _) (pow_nonneg K.M_nonneg _)
            _ = K.M ^ (k + 2) := by ring)
      have hpush := hsplit.symm.integral_comp' g
      change ∫ W, g W ∂(pathHaar S (k + 1)) = iterK K (k + 2) U₀ U_end
      rw [← hpush, hcomp_eq, integral_prod _ hint]
      change ∫ U₁, (∫ W, g (Fin.cons (α := fun _ => SpatialConfig S) U₁ W) ∂(pathHaar S k)) ∂(sliceHaar S) =
        ∫ U₁, K.κ U₀ U₁ * iterK K (k + 1) U₁ U_end ∂(sliceHaar S)
      congr 1; funext U₁
      simp_rw [hg_eq (U₁, _)]
      rw [integral_const_mul, pathIntegral_iterK_eq K k U₁ U_end]

/-- Periodic cycle integral on `ZMod N` equals `∫ U, iterK K N U U ∂(sliceHaar S)`. -/
lemma periodicCycle_eq_iterK_trace {L N : ℕ} [NeZero L] [NeZero N] (K : SymmNonnegKernel L) :
    (∫ f : ZMod N → SpatialConfig (spatialTorus3D L),
      ∏ t : ZMod N, K.κ (f t) (f (t + 1))
      ∂(Measure.pi fun _ : ZMod N => sliceHaar (spatialTorus3D L))) =
    ∫ U, iterK K N U U ∂(sliceHaar (spatialTorus3D L)) := by
  let S := spatialTorus3D L
  -- Reindex `Fin N ≃ ZMod N`
  let eZF : Fin N ≃ ZMod N :=
    { toFun := fun i => (i.1 : ZMod N)
      invFun := fun t => ⟨t.val, ZMod.val_lt t⟩
      left_inv := fun i => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
      right_inv := fun t => ZMod.natCast_zmod_val t }
  have hmp_idx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eZF)
      (pathHaar S N) (Measure.pi fun _ : ZMod N => sliceHaar S) := by
    unfold pathHaar
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : ZMod N => sliceHaar S) eZF
  have heq_idx : (∫ f : ZMod N → SpatialConfig S, ∏ t : ZMod N, K.κ (f t) (f (t + 1))
        ∂(Measure.pi fun _ : ZMod N => sliceHaar S)) =
      ∫ g : Fin N → SpatialConfig S,
        ∏ i : Fin N, K.κ (g i) (g ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) ∂(pathHaar S N) := by
    rw [← hmp_idx.integral_comp' (fun f => ∏ t : ZMod N, K.κ (f t) (f (t + 1)))]
    congr 1; funext g
    refine (Fintype.prod_equiv eZF _ _ fun i => ?_).symm
    have h1 : (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eZF g) (eZF i) = g i := by
      simp [MeasurableEquiv.piCongrLeft]
    have hnext : eZF i + 1 = eZF ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
      change ((i.1 : ZMod N) + 1) = (((i.1 + 1) % N : ℕ) : ZMod N)
      have hcast : ((i.1 : ZMod N) + 1) = (((i.1 + 1 : ℕ) : ZMod N)) := by push_cast; ring
      rw [hcast, ZMod.natCast_mod]
    have h2 : (MeasurableEquiv.piCongrLeft (fun _ => SpatialConfig S) eZF g) (eZF i + 1) =
        g ⟨(i.1 + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
      rw [hnext]; simp [MeasurableEquiv.piCongrLeft]
    rw [h1, h2]
  rw [heq_idx]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  subst hk
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0)
      (pathHaar S (k + 1)) ((sliceHaar S).prod (pathHaar S k)) := by
    unfold pathHaar
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => sliceHaar S) 0
  let F : (Fin (k + 1) → SpatialConfig S) → ℝ := fun g =>
    ∏ i : Fin (k + 1), K.κ (g i) (g ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)
  have hwt : ∀ (U₀ : SpatialConfig S) (W : Fin k → SpatialConfig S),
      F (Fin.cons (α := fun _ => SpatialConfig S) U₀ W) =
        (∏ i : Fin k, K.κ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W i.castSucc)
          (Fin.cons (α := fun _ => SpatialConfig S) U₀ W i.succ)) *
        K.κ (Fin.cons (α := fun _ => SpatialConfig S) U₀ W (Fin.last k)) U₀ := fun U₀ W => by
    dsimp only [F]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hfin : (⟨(i.castSucc.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = i.succ := by
        ext; exact Nat.mod_eq_of_lt (by simp [Fin.val_castSucc])
      rw [hfin]
    · have hfin : (⟨((Fin.last k).1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = 0 := by
        ext; simp
      rw [hfin, Fin.cons_zero]
  have hcomp : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm p)) =
      fun p => F (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
    funext p; rw [piFinSuccAbove_zero_symm_eq_cons]
  have hint : Integrable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
      F (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) ((sliceHaar S).prod (pathHaar S k)) := by
    have hcons : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) := by
      have heq : (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
          Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => SpatialConfig S) 0).symm := by
        funext p; exact (piFinSuccAbove_zero_symm_eq_cons p).symm
      rw [heq]; exact (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hm : Measurable (fun p : SpatialConfig S × (Fin k → SpatialConfig S) =>
        F (Fin.cons (α := fun _ => SpatialConfig S) p.1 p.2)) :=
      Finset.measurable_prod _ fun (i : Fin (k + 1)) _ =>
        K.meas.comp (((measurable_pi_apply i).comp hcons).prodMk
          ((measurable_pi_apply (⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1))).comp hcons))
    exact Integrable.of_bound hm.aestronglyMeasurable (K.M ^ (k + 1)) (Eventually.of_forall fun p => by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => K.nonneg _ _)]
      calc _ ≤ ∏ _i : Fin (k + 1), K.M := Finset.prod_le_prod (fun _ _ => K.nonneg _ _) (fun _ _ => K.le_M _ _)
        _ = K.M ^ (k + 1) := by simp)
  rw [← hsplit.symm.integral_comp' F, hcomp, integral_prod _ hint]
  congr 1; funext U₀
  simp_rw [hwt U₀]
  exact pathIntegral_iterK_eq K k U₀ U₀

/-- `wilsonTransferKernel` packaged as a `SymmNonnegKernel`. -/
def wilsonSymmKernel (L : ℕ) [NeZero L] (β : ℝ) : SymmNonnegKernel L where
  κ := wilsonTransferKernel (spatialTorus3D L) β
  meas := measurable_wilsonTransferKernel (spatialTorus3D L) β
  nonneg := fun U V => (wilsonTransferKernel_pos (spatialTorus3D L) β U V).le
  symm := wilsonTransferKernel_symm (spatialTorus3D L) β
  M := kernelCMax (spatialTorus3D L) |β|
  M_nonneg := (kernelCMax_pos (spatialTorus3D L) |β|).le
  le_M := fun U V => (wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U V).2

lemma iterK_wilson_eq_iterKernel {L : ℕ} [NeZero L] (β : ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∀ U V,
      iterK (wilsonSymmKernel L β) k U V = iterKernel (spatialTorus3D L) β k U V
  | 0, h => by omega
  | 1, _ => fun _ _ => rfl
  | k + 2, _ => fun U V => by
      change ∫ W, wilsonTransferKernel (spatialTorus3D L) β U W * iterK (wilsonSymmKernel L β) (k + 1) W V
          ∂(sliceHaar (spatialTorus3D L)) =
        ∫ W, wilsonTransferKernel (spatialTorus3D L) β U W * iterKernel (spatialTorus3D L) β (k + 1) W V
          ∂(sliceHaar (spatialTorus3D L))
      congr 1; funext W; rw [iterK_wilson_eq_iterKernel β (k + 1) (by omega) W V]

/-- `tempGaugeZ L β n` equals the `4n`-step trace `∫ U, iterKernel (spatialTorus3D L) β (4n) U U`. -/
lemma tempGaugeZ_eq_iterKernel_trace {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] (β : ℝ) :
    tempGaugeZ L β n =
      ∫ U, iterKernel (spatialTorus3D L) β (2 * (2 * n)) U U ∂(sliceHaar (spatialTorus3D L)) := by
  have h1 : tempGaugeZ L β n =
      ∫ f : ZMod (2 * (2 * n)) → SpatialConfig (spatialTorus3D L),
        ∏ t : ZMod (2 * (2 * n)), (wilsonSymmKernel L β).κ (f t) (f (t + 1))
        ∂(Measure.pi fun _ : ZMod (2 * (2 * n)) => sliceHaar (spatialTorus3D L)) := by
    unfold tempGaugeZ
    rw [← (measurePreserving_tempCfgToSlicesEquiv L n).integral_comp'
      (fun f => ∏ t : ZMod (2 * (2 * n)), (wilsonSymmKernel L β).κ (f t) (f (t + 1)))]
    rfl
  rw [h1, periodicCycle_eq_iterK_trace (wilsonSymmKernel L β)]
  congr 1; funext U
  exact iterK_wilson_eq_iterKernel β (2 * (2 * n)) (Nat.pos_of_ne_zero (NeZero.ne _)) U U

/-- **Partition-Function Upper Bound via `PrincipalEigenpair`:**
    `tempGaugeZ L β n ≤ (kernelCMax (spatialTorus3D L) |β| / (E.r0 * E.m_ψ)) * E.r0 ^ (4 * n)`. -/
theorem tempGaugeZ_le_r0_pow {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β) :
    tempGaugeZ L β n ≤
      (kernelCMax (spatialTorus3D L) |β| / (E.r0 * E.m_ψ)) * E.r0 ^ (2 * (2 * n)) := by
  let S := spatialTorus3D L
  let μ := sliceHaar S
  let MK := kernelCMax S |β|
  have h4n : 2 ≤ 2 * (2 * n) := by
    have : 0 < 2 * (2 * n) := Nat.pos_of_ne_zero (NeZero.ne _)
    omega
  let m1 := 2 * (2 * n) - 1
  have hm1_pos : 1 ≤ m1 := by omega
  have hm1_add : m1 + 1 = 2 * (2 * n) := by omega
  rw [tempGaugeZ_eq_iterKernel_trace β]
  have hpt : ∀ U, iterKernel S β (2 * (2 * n)) U U ≤
      (MK / E.m_ψ) * E.r0 ^ m1 * E.ψ0 U := by
    intro U
    rw [← hm1_add, iterKernel_add S β m1 1 hm1_pos (le_refl 1) U U]
    have hpow_eig : ∀ k : ℕ, ((transferOp S β) ^ k) E.ψ0 = E.r0 ^ k • E.ψ0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, E.eigen, smul_smul, pow_succ, mul_comm]
    have htr_m1 : ∫ W, iterKernel S β m1 U W * E.ψ0 W ∂μ = E.r0 ^ m1 * E.ψ0 U := by
      rw [← transferOp_pow_eq_iterKernel S β m1 hm1_pos E.ψ0 U, hpow_eig m1]; rfl
    rcases iterKernel_bounds_and_meas S β m1 hm1_pos with ⟨hm, hbd⟩
    have hint1 : Integrable (fun W => iterKernel S β m1 U W * iterKernel S β 1 W U) μ :=
      Integrable.of_bound
        ((hm.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_wilsonTransferKernel S β).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (MK ^ m1 * MK) (Eventually.of_forall fun W => by
          have h1 : 0 < iterKernel S β m1 U W :=
            lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd U W).1
          have h2 : 0 < wilsonTransferKernel S β W U := wilsonTransferKernel_pos S β W U
          change ‖iterKernel S β m1 U W * wilsonTransferKernel S β W U‖ ≤ MK ^ m1 * MK
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1, abs_of_pos h2]
          exact mul_le_mul (hbd U W).2 (wilsonTransferKernel_bounds_abs S β W U).2 h2.le (pow_nonneg (kernelCMax_pos S |β|).le _))
    have hint2 : Integrable (fun W => (MK / E.m_ψ) * (iterKernel S β m1 U W * E.ψ0 W)) μ := by
      rcases E.ψ0.nonneg_bound with ⟨Mψ, _, hMψ⟩
      refine (Integrable.of_bound
        ((hm.comp (measurable_const.prodMk measurable_id)).mul E.ψ0.measurable).aestronglyMeasurable
        (MK ^ m1 * Mψ) (Eventually.of_forall fun W => by
          have h1 : 0 < iterKernel S β m1 U W :=
            lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd U W).1
          change ‖iterKernel S β m1 U W * E.ψ0 W‖ ≤ MK ^ m1 * Mψ
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos h1]
          exact mul_le_mul (hbd U W).2 (hMψ W) (abs_nonneg _) (pow_nonneg (kernelCMax_pos S |β|).le _))).const_mul _
    calc ∫ W, iterKernel S β m1 U W * iterKernel S β 1 W U ∂μ
        ≤ ∫ W, (MK / E.m_ψ) * (iterKernel S β m1 U W * E.ψ0 W) ∂μ := by
          refine integral_mono hint1 hint2 fun W => ?_
          have h1 : 0 ≤ iterKernel S β m1 U W :=
            (lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd U W).1).le
          have h2 : wilsonTransferKernel S β W U ≤ (MK / E.m_ψ) * E.ψ0 W := by
            have hle1 : wilsonTransferKernel S β W U ≤ MK := (wilsonTransferKernel_bounds_abs S β W U).2
            have hle2 : 1 ≤ E.ψ0 W / E.m_ψ := (one_le_div E.m_ψ_pos).mpr (E.ψ0_lower W)
            calc wilsonTransferKernel S β W U ≤ MK * 1 := by linarith
              _ ≤ MK * (E.ψ0 W / E.m_ψ) := mul_le_mul_of_nonneg_left hle2 (kernelCMax_pos S |β|).le
              _ = (MK / E.m_ψ) * E.ψ0 W := by ring
          calc iterKernel S β m1 U W * wilsonTransferKernel S β W U
              ≤ iterKernel S β m1 U W * ((MK / E.m_ψ) * E.ψ0 W) := mul_le_mul_of_nonneg_left h2 h1
            _ = (MK / E.m_ψ) * (iterKernel S β m1 U W * E.ψ0 W) := by ring
      _ = (MK / E.m_ψ) * ∫ W, iterKernel S β m1 U W * E.ψ0 W ∂μ := integral_const_mul _ _
      _ = (MK / E.m_ψ) * E.r0 ^ m1 * E.ψ0 U := by rw [htr_m1]; ring
  rcases iterKernel_bounds_and_meas S β (2 * (2 * n)) (by omega) with ⟨hm4, hbd4⟩
  have hintL : Integrable (fun U => iterKernel S β (2 * (2 * n)) U U) μ :=
    Integrable.of_bound (hm4.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      (MK ^ (2 * (2 * n))) (Eventually.of_forall fun U => by
        have hpos : 0 < iterKernel S β (2 * (2 * n)) U U :=
          lt_of_lt_of_le (pow_pos (kernelCMin_pos S |β|) _) (hbd4 U U).1
        rw [Real.norm_eq_abs, abs_of_pos hpos]; exact (hbd4 U U).2)
  have hψ_int_le1 : ∫ U, E.ψ0 U ∂μ ≤ 1 := by
    have hcs := l2Inner_sq_le_l2NormSq_mul μ E.ψ0 1
    have h1 : l2Inner μ E.ψ0 1 = ∫ U, E.ψ0 U ∂μ := by
      unfold l2Inner; congr 1; funext U; simp
    have h2 : l2NormSq μ (1 : BoundedMeasurableObs (SpatialConfig S)) = 1 := by
      unfold l2NormSq; simp [integral_const, probReal_univ]
    rw [h1, E.norm_sq_eq_one, h2, mul_one] at hcs
    have hnn : 0 ≤ ∫ U, E.ψ0 U ∂μ := integral_nonneg fun U => (E.ψ0_pos U).le
    nlinarith
  calc ∫ U, iterKernel S β (2 * (2 * n)) U U ∂μ
      ≤ ∫ U, (MK / E.m_ψ) * E.r0 ^ m1 * E.ψ0 U ∂μ :=
        integral_mono hintL ((E.ψ0.integrable μ).const_mul _) hpt
    _ = (MK / E.m_ψ) * E.r0 ^ m1 * ∫ U, E.ψ0 U ∂μ := integral_const_mul _ _
    _ ≤ (MK / E.m_ψ) * E.r0 ^ m1 * 1 :=
        mul_le_mul_of_nonneg_left hψ_int_le1
          (mul_nonneg (div_nonneg (kernelCMax_pos S |β|).le E.m_ψ_pos.le) (pow_nonneg E.r0_pos.le m1))
    _ = (MK / (E.r0 * E.m_ψ)) * E.r0 ^ (2 * (2 * n)) := by
        rw [← hm1_add, pow_succ]; field_simp [E.r0_pos.ne', E.m_ψ_pos.ne']

/-- 1-step killed transfer kernel `κ₁(U, V) = 1_B(U) * K(U, V) * 1_B(V)` as a `SymmNonnegKernel`. -/
def killedKernel1 {L : ℕ} [NeZero L] (Q : Finset ((spatialTorus3D L).Plaq)) (β ε₁ : ℝ) :
    SymmNonnegKernel L where
  κ U V := indBadSlice Q ε₁ U * wilsonTransferKernel (spatialTorus3D L) β U V * indBadSlice Q ε₁ V
  meas := by
    have hm_ind : Measurable (indBadSlice Q ε₁) := by
      have heq : indBadSlice Q ε₁ = fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) U :=
        funext fun U => indBadSlice_eq_indObs Q ε₁ U
      rw [heq]; exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable
    exact ((hm_ind.comp measurable_fst).mul (measurable_wilsonTransferKernel (spatialTorus3D L) β)).mul
      (hm_ind.comp measurable_snd)
  nonneg U V := mul_nonneg (mul_nonneg (by unfold indBadSlice; split_ifs <;> norm_num)
      (wilsonTransferKernel_pos _ β U V).le) (by unfold indBadSlice; split_ifs <;> norm_num)
  symm U V := by rw [wilsonTransferKernel_symm (spatialTorus3D L) β U V]; ring
  M := kernelCMax (spatialTorus3D L) |β|
  M_nonneg := (kernelCMax_pos (spatialTorus3D L) |β|).le
  le_M U V := by
    have h1 : indBadSlice Q ε₁ U ≤ 1 := by unfold indBadSlice; split_ifs <;> norm_num
    have h2 : indBadSlice Q ε₁ V ≤ 1 := by unfold indBadSlice; split_ifs <;> norm_num
    have hnn1 : 0 ≤ indBadSlice Q ε₁ U := by unfold indBadSlice; split_ifs <;> norm_num
    have hnn2 : 0 ≤ indBadSlice Q ε₁ V := by unfold indBadSlice; split_ifs <;> norm_num
    have hK := wilsonTransferKernel_bounds_abs (spatialTorus3D L) β U V
    have hKpos := wilsonTransferKernel_pos (spatialTorus3D L) β U V
    calc indBadSlice Q ε₁ U * wilsonTransferKernel (spatialTorus3D L) β U V * indBadSlice Q ε₁ V
        ≤ 1 * kernelCMax (spatialTorus3D L) |β| * 1 :=
          mul_le_mul (mul_le_mul h1 hK.2 hKpos.le (by norm_num)) h2 hnn2
            (mul_nonneg (by norm_num) (kernelCMax_pos _ _).le)
      _ = kernelCMax (spatialTorus3D L) |β| := by ring

/-- 2-step even-slice killed kernel `κ₂(U, V) = 1_B(U) * K²(U, V) * 1_B(V)` as a `SymmNonnegKernel`. -/
def killedKernel2 {L : ℕ} [NeZero L] (Q : Finset ((spatialTorus3D L).Plaq)) (β ε₁ : ℝ) :
    SymmNonnegKernel L where
  κ U V := indBadSlice Q ε₁ U * iterKernel (spatialTorus3D L) β 2 U V * indBadSlice Q ε₁ V
  meas := by
    have hm_ind : Measurable (indBadSlice Q ε₁) := by
      have heq : indBadSlice Q ε₁ = fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) U :=
        funext fun U => indBadSlice_eq_indObs Q ε₁ U
      rw [heq]; exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable
    exact ((hm_ind.comp measurable_fst).mul (iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega)).1).mul
      (hm_ind.comp measurable_snd)
  nonneg U V := by
    have h2 := (iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega)).2 U V
    have hpos : 0 < iterKernel (spatialTorus3D L) β 2 U V :=
      lt_of_lt_of_le (pow_pos (kernelCMin_pos _ |β|) 2) h2.1
    exact mul_nonneg (mul_nonneg (by unfold indBadSlice; split_ifs <;> norm_num) hpos.le)
      (by unfold indBadSlice; split_ifs <;> norm_num)
  symm U V := by
    have hsym : iterKernel (spatialTorus3D L) β 2 U V = iterKernel (spatialTorus3D L) β 2 V U := by
      rw [← iterK_wilson_eq_iterKernel β 2 (by omega), ← iterK_wilson_eq_iterKernel β 2 (by omega)]
      exact iterK_symm (wilsonSymmKernel L β) 2 (by omega) U V
    rw [hsym]; ring
  M := (kernelCMax (spatialTorus3D L) |β|) ^ 2
  M_nonneg := pow_nonneg (kernelCMax_pos (spatialTorus3D L) |β|).le 2
  le_M U V := by
    have h1 : indBadSlice Q ε₁ U ≤ 1 := by unfold indBadSlice; split_ifs <;> norm_num
    have h2 : indBadSlice Q ε₁ V ≤ 1 := by unfold indBadSlice; split_ifs <;> norm_num
    have hnn2 : 0 ≤ indBadSlice Q ε₁ V := by unfold indBadSlice; split_ifs <;> norm_num
    have hK := (iterKernel_bounds_and_meas (spatialTorus3D L) β 2 (by omega)).2 U V
    have hKpos : 0 < iterKernel (spatialTorus3D L) β 2 U V :=
      lt_of_lt_of_le (pow_pos (kernelCMin_pos _ |β|) 2) hK.1
    calc indBadSlice Q ε₁ U * iterKernel (spatialTorus3D L) β 2 U V * indBadSlice Q ε₁ V
        ≤ 1 * (kernelCMax (spatialTorus3D L) |β|) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul h1 hK.2 hKpos.le (by norm_num)) h2 hnn2
            (mul_nonneg (by norm_num) (pow_nonneg (kernelCMax_pos _ _).le 2))
      _ = (kernelCMax (spatialTorus3D L) |β|) ^ 2 := by ring

lemma trace_killedKernel1_eq {L n : ℕ} [NeZero L] [NeZero (2 * (2 * n))]
    (Q : Finset ((spatialTorus3D L).Plaq)) (β ε₁ : ℝ) :
    (∫ U, iterK (killedKernel1 Q β ε₁) (2 * (2 * n)) U U ∂(sliceHaar (spatialTorus3D L))) =
      tempGaugeZ L β n *
        tempGaugeExpect L β n (fun U => ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) := by
  rw [← periodicCycle_eq_iterK_trace (killedKernel1 Q β ε₁)]
  unfold tempGaugeExpect
  rw [mul_div_cancel₀ _ (tempGaugeZ_pos (L := L) (n := n) β).ne']
  rw [← (measurePreserving_tempCfgToSlicesEquiv L n).integral_comp'
    (fun f => ∏ t : ZMod (2 * (2 * n)), (killedKernel1 Q β ε₁).κ (f t) (f (t + 1)))]
  congr 1; funext U
  change (∏ t : ZMod (2 * (2 * n)),
      indBadSlice Q ε₁ (tempSlice U t) *
        wilsonTransferKernel (spatialTorus3D L) β (tempSlice U t) (tempSlice U (t + 1)) *
        indBadSlice Q ε₁ (tempSlice U (t + 1))) =
    (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t)) *
      ∏ t : ZMod (2 * (2 * n)), wilsonTransferKernel (spatialTorus3D L) β (tempSlice U t) (tempSlice U (t + 1))
  have hsq : ∀ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t) * indBadSlice Q ε₁ (tempSlice U t) =
      indBadSlice Q ε₁ (tempSlice U t) := fun t => by unfold indBadSlice; split_ifs <;> norm_num
  have hshift : (∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U (t + 1))) =
      ∏ t : ZMod (2 * (2 * n)), indBadSlice Q ε₁ (tempSlice U t) :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod (2 * (2 * n)))) _ _ fun _ => rfl
  simp_rw [Finset.prod_mul_distrib]
  rw [hshift, mul_comm (∏ t, indBadSlice Q ε₁ (tempSlice U t)) (∏ t, wilsonTransferKernel _ β _ _),
    mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hsq]

lemma trace_killedKernel2_eq {L n : ℕ} [NeZero L] [NeZero (2 * n)] [NeZero (2 * (2 * n))]
    (Q : Finset ((spatialTorus3D L).Plaq)) (β ε₁ : ℝ) :
    (∫ U, iterK (killedKernel2 Q β ε₁) (2 * n) U U ∂(sliceHaar (spatialTorus3D L))) =
      tempGaugeZ L β n *
        tempGaugeExpect L β n
          (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) := by
  let S := spatialTorus3D L
  rw [← periodicCycle_eq_iterK_trace (killedKernel2 Q β ε₁)]
  unfold tempGaugeExpect
  rw [mul_div_cancel₀ _ (tempGaugeZ_pos (L := L) (n := n) β).ne']
  -- Clean parity/half helper lemmas for `ZMod (2*(2*n))`
  have hpar0 : ∀ j : ZMod (2 * n), zmodParity (parityEmbed n 0 j) = 0 := fun j => by
    have hj : j.val < 2 * n := j.val_lt
    have h2j : 2 * j.val < 2 * (2 * n) := by omega
    have hc : 2 * (j.val : ZMod (2 * (2 * n))) + ((0 : Fin 2).val : ZMod (2 * (2 * n))) =
        ((2 * j.val : ℕ) : ZMod (2 * (2 * n))) := by
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]; push_cast; ring
    ext; change (parityEmbed n 0 j).val % 2 = 0
    unfold parityEmbed; rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2j]; omega
  have hhalf0 : ∀ j : ZMod (2 * n), zmodHalf (parityEmbed n 0 j) = j := fun j => by
    have hj : j.val < 2 * n := j.val_lt
    have h2j : 2 * j.val < 2 * (2 * n) := by omega
    have hc : 2 * (j.val : ZMod (2 * (2 * n))) + ((0 : Fin 2).val : ZMod (2 * (2 * n))) =
        ((2 * j.val : ℕ) : ZMod (2 * (2 * n))) := by
      simp only [Fin.val_zero, Nat.cast_zero, add_zero]; push_cast; ring
    unfold zmodHalf parityEmbed; rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2j]
    have : (2 * j.val) / 2 = j.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hpar1 : ∀ j : ZMod (2 * n), zmodParity (parityEmbed n 1 j) = 1 := fun j => by
    have hj : j.val < 2 * n := j.val_lt
    have h2j : 2 * j.val + 1 < 2 * (2 * n) := by omega
    have hc : 2 * (j.val : ZMod (2 * (2 * n))) + ((1 : Fin 2).val : ZMod (2 * (2 * n))) =
        ((2 * j.val + 1 : ℕ) : ZMod (2 * (2 * n))) := by
      simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
    ext; change (parityEmbed n 1 j).val % 2 = 1
    unfold parityEmbed; rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2j]; omega
  have hhalf1 : ∀ j : ZMod (2 * n), zmodHalf (parityEmbed n 1 j) = j := fun j => by
    have hj : j.val < 2 * n := j.val_lt
    have h2j : 2 * j.val + 1 < 2 * (2 * n) := by omega
    have hc : 2 * (j.val : ZMod (2 * (2 * n))) + ((1 : Fin 2).val : ZMod (2 * (2 * n))) =
        ((2 * j.val + 1 : ℕ) : ZMod (2 * (2 * n))) := by
      simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
    unfold zmodHalf parityEmbed; rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2j]
    have : (2 * j.val + 1) / 2 = j.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hback0 : ∀ t : ZMod (2 * (2 * n)), zmodParity t = 0 → parityEmbed n 0 (zmodHalf t) = t := fun t h0 => by
    rw [← h0]; exact parityEmbed_zmodParity_zmodHalf t
  have hback1 : ∀ t : ZMod (2 * (2 * n)), zmodParity t ≠ 0 → parityEmbed n 1 (zmodHalf t) = t := fun t hne => by
    have h1 : zmodParity t = 1 := by
      have hp : zmodParity t = 0 ∨ zmodParity t = 1 := by
        generalize zmodParity t = p; fin_cases p <;> simp
      exact hp.resolve_left hne
    rw [← h1]; exact parityEmbed_zmodParity_zmodHalf t
  let eEO : ZMod (2 * (2 * n)) ≃ ZMod (2 * n) ⊕ ZMod (2 * n) :=
    { toFun := fun t => if zmodParity t = 0 then Sum.inl (zmodHalf t) else Sum.inr (zmodHalf t)
      invFun := fun s => Sum.elim (parityEmbed n 0) (parityEmbed n 1) s
      left_inv := fun t => by
        dsimp only
        by_cases h0 : zmodParity t = 0
        · rw [if_pos h0]; exact hback0 t h0
        · rw [if_neg h0]; exact hback1 t h0
      right_inv := fun s => by
        rcases s with j | j
        · dsimp only [Sum.elim]; rw [if_pos (hpar0 j), hhalf0 j]
        · dsimp only [Sum.elim]; rw [if_neg (by rw [hpar1 j]; decide), hhalf1 j] }
  let eSplit : TempCfg L n ≃ᵐ
      ((ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S)) :=
    { toFun := fun U => (fun j => tempSlice U (parityEmbed n 0 j), fun j => tempSlice U (parityEmbed n 1 j))
      invFun := fun p te => if zmodParity te.1 = 0 then p.1 (zmodHalf te.1) te.2 else p.2 (zmodHalf te.1) te.2
      left_inv := fun U => by
        funext ⟨t, e⟩; dsimp only [tempSlice]
        by_cases h0 : zmodParity t = 0
        · rw [if_pos h0, hback0 t h0]
        · rw [if_neg h0, hback1 t h0]
      right_inv := fun p => by
        apply Prod.ext
        · funext j e; dsimp only [tempSlice]; rw [if_pos (hpar0 j), hhalf0 j]
        · funext j e; dsimp only [tempSlice]; rw [if_neg (by rw [hpar1 j]; decide), hhalf1 j]
      measurable_toFun :=
        (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun e => measurable_pi_apply (parityEmbed n 0 j, e)).prodMk
          (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun e => measurable_pi_apply (parityEmbed n 1 j, e))
      measurable_invFun := measurable_pi_lambda _ fun te => by
        change Measurable (fun p : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) =>
          if zmodParity te.1 = 0 then p.1 (zmodHalf te.1) te.2 else p.2 (zmodHalf te.1) te.2)
        by_cases h0 : zmodParity te.1 = 0
        · have heq : (fun p : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) =>
              if zmodParity te.1 = 0 then p.1 (zmodHalf te.1) te.2 else p.2 (zmodHalf te.1) te.2) =
              fun p => p.1 (zmodHalf te.1) te.2 := funext fun _ => if_pos h0
          rw [heq]
          exact (measurable_pi_apply te.2).comp
            ((measurable_pi_apply (X := fun _ : ZMod (2 * n) => SpatialConfig S) (zmodHalf te.1)).comp measurable_fst)
        · have heq : (fun p : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) =>
              if zmodParity te.1 = 0 then p.1 (zmodHalf te.1) te.2 else p.2 (zmodHalf te.1) te.2) =
              fun p => p.2 (zmodHalf te.1) te.2 := funext fun _ => if_neg h0
          rw [heq]
          exact (measurable_pi_apply te.2).comp
            ((measurable_pi_apply (X := fun _ : ZMod (2 * n) => SpatialConfig S) (zmodHalf te.1)).comp measurable_snd) }
  have hmp_split : MeasurePreserving eSplit (tempHaar L n)
      ((Measure.pi fun _ : ZMod (2 * n) => sliceHaar S).prod
        (Measure.pi fun _ : ZMod (2 * n) => sliceHaar S)) := by
    have hsymm : MeasurePreserving eSplit.symm
        ((Measure.pi fun _ : ZMod (2 * n) => sliceHaar S).prod
          (Measure.pi fun _ : ZMod (2 * n) => sliceHaar S)) (tempHaar L n) := by
      refine ⟨eSplit.symm.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply eSplit.symm.measurable (MeasurableSet.univ_pi hs)]
      have hpre : eSplit.symm ⁻¹' Set.univ.pi s =
          (Set.univ.pi fun j : ZMod (2 * n) => Set.univ.pi fun e : S.Edge => s (parityEmbed n 0 j, e)) ×ˢ
          (Set.univ.pi fun j : ZMod (2 * n) => Set.univ.pi fun e : S.Edge => s (parityEmbed n 1 j, e)) := by
        ext ⟨p0, p1⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          refine ⟨fun j e => ?_, fun j e => ?_⟩
          · have h0 := h (parityEmbed n 0 j, e)
            change (if zmodParity (parityEmbed n 0 j) = 0 then p0 (zmodHalf (parityEmbed n 0 j)) e
              else p1 (zmodHalf (parityEmbed n 0 j)) e) ∈ s (parityEmbed n 0 j, e) at h0
            rwa [if_pos (hpar0 j), hhalf0 j] at h0
          · have h1 := h (parityEmbed n 1 j, e)
            change (if zmodParity (parityEmbed n 1 j) = 0 then p0 (zmodHalf (parityEmbed n 1 j)) e
              else p1 (zmodHalf (parityEmbed n 1 j)) e) ∈ s (parityEmbed n 1 j, e) at h1
            rwa [if_neg (by rw [hpar1 j]; decide), hhalf1 j] at h1
        · rintro ⟨h0, h1⟩ ⟨t, e⟩
          change (if zmodParity t = 0 then p0 (zmodHalf t) e else p1 (zmodHalf t) e) ∈ s (t, e)
          by_cases hz : zmodParity t = 0
          · rw [if_pos hz]
            have hm := h0 (zmodHalf t) e
            rwa [hback0 t hz] at hm
          · rw [if_neg hz]
            have hm := h1 (zmodHalf t) e
            rwa [hback1 t hz] at hm
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      have hinner0 : ∀ j : ZMod (2 * n), sliceHaar S (Set.univ.pi fun e => s (parityEmbed n 0 j, e)) =
          ∏ e : S.Edge, su2Haar (s (parityEmbed n 0 j, e)) := fun j => Measure.pi_pi _ _
      have hinner1 : ∀ j : ZMod (2 * n), sliceHaar S (Set.univ.pi fun e => s (parityEmbed n 1 j, e)) =
          ∏ e : S.Edge, su2Haar (s (parityEmbed n 1 j, e)) := fun j => Measure.pi_pi _ _
      simp_rw [hinner0, hinner1]
      rw [Fintype.prod_prod_type]
      let gSum : ZMod (2 * n) ⊕ ZMod (2 * n) → ℝ≥0∞ :=
        Sum.elim (fun j => ∏ e : S.Edge, su2Haar (s (parityEmbed n 0 j, e)))
          (fun j => ∏ e : S.Edge, su2Haar (s (parityEmbed n 1 j, e)))
      have hsum : (∏ u, gSum u) =
          (∏ j : ZMod (2 * n), ∏ e : S.Edge, su2Haar (s (parityEmbed n 0 j, e))) *
          (∏ j : ZMod (2 * n), ∏ e : S.Edge, su2Haar (s (parityEmbed n 1 j, e))) :=
        Fintype.prod_sum_type gSum
      rw [← hsum]
      exact Fintype.prod_equiv eEO.symm gSum (fun t => ∏ e : S.Edge, su2Haar (s (t, e)))
        fun u => by rcases u with j | j <;> rfl
    exact hsymm.symm eSplit.symm
  -- Rewrite RHS integral via `hmp_split` + Fubini (`integral_prod`) + `integral_fintype_prod_eq_prod`
  have hstep1 : ∀ j : ZMod (2 * n), parityEmbed n 0 j + 1 = parityEmbed n 1 j := fun j => by
    unfold parityEmbed; simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]
  have hstep2 : ∀ j : ZMod (2 * n), parityEmbed n 1 j + 1 = parityEmbed n 0 (j + 1) := fun j => by
    unfold parityEmbed
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, add_zero]
    have hj : j.val < 2 * n := j.val_lt
    have hj1_eq : j + 1 = ((j.val + 1 : ℕ) : ZMod (2 * n)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    by_cases hlast : j.val + 1 < 2 * n
    · have hval : (j + 1).val = j.val + 1 := by
        rw [hj1_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlast]
      rw [hval]; push_cast; ring
    · have hjeq : j.val + 1 = 2 * n := by omega
      have hval : (j + 1).val = 0 := by
        rw [hj1_eq, hjeq, ZMod.natCast_self, ZMod.val_zero]
      rw [hval, Nat.cast_zero, mul_zero]
      have h4 : 2 * (j.val : ZMod (2 * (2 * n))) + 1 + 1 = ((2 * (j.val + 1) : ℕ) : ZMod (2 * (2 * n))) := by
        push_cast; ring
      rw [h4, hjeq, ZMod.natCast_self]
  have hprod_split : ∀ U : TempCfg L n,
      (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) * tempGaugeWeight L β n U =
      (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) *
      (∏ j : ZMod (2 * n),
        wilsonTransferKernel S β (tempSlice U (parityEmbed n 0 j)) (tempSlice U (parityEmbed n 1 j)) *
        wilsonTransferKernel S β (tempSlice U (parityEmbed n 1 j)) (tempSlice U (parityEmbed n 0 (j + 1)))) := by
    intro U; congr 1
    unfold tempGaugeWeight
    rw [Finset.prod_mul_distrib]
    let gW : ZMod (2 * n) ⊕ ZMod (2 * n) → ℝ :=
      Sum.elim (fun j => wilsonTransferKernel S β (tempSlice U (parityEmbed n 0 j)) (tempSlice U (parityEmbed n 1 j)))
        (fun j => wilsonTransferKernel S β (tempSlice U (parityEmbed n 1 j)) (tempSlice U (parityEmbed n 0 (j + 1))))
    have hsum : (∏ u, gW u) =
        (∏ j : ZMod (2 * n), wilsonTransferKernel S β (tempSlice U (parityEmbed n 0 j)) (tempSlice U (parityEmbed n 1 j))) *
        (∏ j : ZMod (2 * n), wilsonTransferKernel S β (tempSlice U (parityEmbed n 1 j)) (tempSlice U (parityEmbed n 0 (j + 1)))) :=
      Fintype.prod_sum_type gW
    rw [← hsum]
    exact (Fintype.prod_equiv eEO.symm gW _ fun u => by
      rcases u with j | j
      · change wilsonTransferKernel S β (tempSlice U (parityEmbed n 0 j)) (tempSlice U (parityEmbed n 1 j)) =
          wilsonTransferKernel S β (tempSlice U (parityEmbed n 0 j)) (tempSlice U (parityEmbed n 0 j + 1))
        rw [hstep1 j]
      · change wilsonTransferKernel S β (tempSlice U (parityEmbed n 1 j)) (tempSlice U (parityEmbed n 0 (j + 1))) =
          wilsonTransferKernel S β (tempSlice U (parityEmbed n 1 j)) (tempSlice U (parityEmbed n 1 j + 1))
        rw [hstep2 j]).symm
  let G : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) → ℝ := fun p =>
    (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (p.1 j)) *
    (∏ j : ZMod (2 * n),
      wilsonTransferKernel S β (p.1 j) (p.2 j) * wilsonTransferKernel S β (p.2 j) (p.1 (j + 1)))
  have hRHS_eq : (∫ U : TempCfg L n,
      (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) * tempGaugeWeight L β n U
      ∂(tempHaar L n)) =
    ∫ p, G p ∂((Measure.pi fun _ : ZMod (2 * n) => sliceHaar S).prod
      (Measure.pi fun _ : ZMod (2 * n) => sliceHaar S)) := by
    rw [← hmp_split.integral_comp' G]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    exact hprod_split U
  rw [hRHS_eq]
  have hintG : Integrable G
      ((Measure.pi fun _ : ZMod (2 * n) => sliceHaar S).prod
        (Measure.pi fun _ : ZMod (2 * n) => sliceHaar S)) := by
    have hm_ind : Measurable (indBadSlice Q ε₁) := by
      have heq : indBadSlice Q ε₁ = fun U => indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) U :=
        funext fun U => indBadSlice_eq_indObs Q ε₁ U
      rw [heq]; exact (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁)).measurable
    have hmG1 : Measurable (fun p : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) =>
        ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (p.1 j)) :=
      Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ =>
        hm_ind.comp ((measurable_pi_apply j).comp measurable_fst)
    have hmG2 : Measurable (fun p : (ZMod (2 * n) → SpatialConfig S) × (ZMod (2 * n) → SpatialConfig S) =>
        ∏ j : ZMod (2 * n), wilsonTransferKernel S β (p.1 j) (p.2 j) *
          wilsonTransferKernel S β (p.2 j) (p.1 (j + 1))) :=
      Finset.measurable_prod _ fun (j : ZMod (2 * n)) _ =>
        (measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply j).comp measurable_fst) ((measurable_pi_apply j).comp measurable_snd)).mul
        (measurable_wilsonTransferKernel_comp S β
          ((measurable_pi_apply j).comp measurable_snd) ((measurable_pi_apply (j + 1)).comp measurable_fst))
    have hmG : Measurable G := hmG1.mul hmG2
    exact Integrable.of_bound hmG.aestronglyMeasurable ((kernelCMax S |β| ^ 2) ^ (2 * n))
      (Eventually.of_forall fun p => by
        dsimp only [G]
        have h1 : (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (p.1 j)) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => by unfold indBadSlice; split_ifs <;> norm_num)
            (fun _ _ => by unfold indBadSlice; split_ifs <;> norm_num)
        have h1nn : 0 ≤ ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (p.1 j) :=
          Finset.prod_nonneg fun _ _ => by unfold indBadSlice; split_ifs <;> norm_num
        have h2nn : 0 ≤ ∏ j : ZMod (2 * n),
            wilsonTransferKernel S β (p.1 j) (p.2 j) * wilsonTransferKernel S β (p.2 j) (p.1 (j + 1)) :=
          Finset.prod_nonneg fun _ _ => mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le
            (wilsonTransferKernel_pos _ _ _ _).le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1nn, abs_of_nonneg h2nn]
        have h2le : (∏ j : ZMod (2 * n),
            wilsonTransferKernel S β (p.1 j) (p.2 j) * wilsonTransferKernel S β (p.2 j) (p.1 (j + 1))) ≤
            (kernelCMax S |β| ^ 2) ^ (2 * n) := by
          calc _ ≤ ∏ _j : ZMod (2 * n), kernelCMax S |β| ^ 2 :=
                Finset.prod_le_prod (fun _ _ => mul_nonneg (wilsonTransferKernel_pos _ _ _ _).le
                  (wilsonTransferKernel_pos _ _ _ _).le)
                  (fun j _ => by
                    rw [sq]
                    exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2
                      (wilsonTransferKernel_bounds_abs _ _ _ _).2 (wilsonTransferKernel_pos _ _ _ _).le
                      (kernelCMax_pos _ _).le)
            _ = (kernelCMax S |β| ^ 2) ^ (2 * n) := by simp
        calc _ ≤ 1 * (kernelCMax S |β| ^ 2) ^ (2 * n) := mul_le_mul h1 h2le h2nn (by norm_num)
          _ = _ := one_mul _)
  rw [integral_prod G hintG]
  refine integral_congr_ae (Eventually.of_forall fun f => ?_)
  dsimp only [G]
  have hprod_int : (∫ y : ZMod (2 * n) → SpatialConfig S,
        ∏ j : ZMod (2 * n),
          wilsonTransferKernel S β (f j) (y j) * wilsonTransferKernel S β (y j) (f (j + 1))
        ∂(Measure.pi fun _ : ZMod (2 * n) => sliceHaar S)) =
      ∏ j : ZMod (2 * n), iterKernel S β 2 (f j) (f (j + 1)) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (j : ZMod (2 * n)) (x : SpatialConfig S) =>
        wilsonTransferKernel S β (f j) x * wilsonTransferKernel S β x (f (j + 1)))]
    rfl
  rw [integral_const_mul, hprod_int]
  change (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (f j) * iterKernel S β 2 (f j) (f (j + 1)) * indBadSlice Q ε₁ (f (j + 1))) =
    (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (f j)) * ∏ j : ZMod (2 * n), iterKernel S β 2 (f j) (f (j + 1))
  have hsq : ∀ j : ZMod (2 * n), indBadSlice Q ε₁ (f j) * indBadSlice Q ε₁ (f j) =
      indBadSlice Q ε₁ (f j) := fun j => by unfold indBadSlice; split_ifs <;> norm_num
  have hshift : (∏ j : ZMod (2 * n), indBadSlice Q ε₁ (f (j + 1))) =
      ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (f j) :=
    Fintype.prod_equiv (Equiv.addRight (1 : ZMod (2 * n))) _ _ fun _ => rfl
  simp_rw [Finset.prod_mul_distrib]
  rw [hshift, mul_comm (∏ j, indBadSlice Q ε₁ (f j)) (∏ j, iterKernel S β 2 (f j) (f (j + 1))),
    mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [hsq]

/-- **Unitary-Trace 1-Step Killed Doob `L²(π)` Contraction Bound (Volume-Uniform, Zero `ψ₀`, Zero `r₀`):**
    For `L = 4m`, `β ≥ 1/30`, `ε₁ > 0`, nonempty `Q`, and any `f`:
    `l2NormSq (groundStateMeasure E) (killedDoobP E (badSliceSet Q ε₁) _ f) ≤ (chessboardRho1 Q.card β ε₁)² * l2NormSq (groundStateMeasure E) f`. -/
theorem killedDoobP_l2NormSq_le_chessboard {m : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) :
    l2NormSq (groundStateMeasure E)
        (killedDoobP E (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) f) ≤
      (chessboardRho1 Q.card β ε₁) ^ 2 * l2NormSq (groundStateMeasure E) f := by
  let L := 2 * (2 * m)
  let S := spatialTorus3D L
  let B := badSliceSet Q ε₁
  let hB := measurableSet_badSliceSet Q ε₁
  let ρ₁ := chessboardRho1 Q.card β ε₁
  -- Unitary conjugation: `E.ψ0 * killedDoobP f = E.r0⁻¹ • opK (killedKernel1 Q β ε₁) (E.ψ0 * f)`
  have hinter : E.ψ0 * killedDoobP E B hB f =
      E.r0⁻¹ • opK (killedKernel1 Q β ε₁) (E.ψ0 * f) := by
    ext U
    have hdoob := congrArg (fun g => g U) (doobUnitary_intertwines E (indObs B hB * f))
    change E.ψ0 U * (indObs B hB U * doobMarkovOp E (indObs B hB * f) U) =
      E.r0⁻¹ * ∫ V, (indBadSlice Q ε₁ U * wilsonTransferKernel S β U V * indBadSlice Q ε₁ V) *
        (E.ψ0 V * f V) ∂(sliceHaar S)
    have h1 : E.ψ0 U * (indObs B hB U * doobMarkovOp E (indObs B hB * f) U) =
        indObs B hB U * (E.ψ0 U * doobMarkovOp E (indObs B hB * f) U) := by ring
    rw [h1]
    have h2 : E.ψ0 U * doobMarkovOp E (indObs B hB * f) U =
        E.r0⁻¹ * ∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * (indObs B hB V * f V)) ∂(sliceHaar S) := by
      change (E.ψ0 * doobMarkovOp E (indObs B hB * f)) U = _
      rw [← hdoob]; rfl
    rw [h2, ← mul_assoc, mul_comm (indObs B hB U) E.r0⁻¹, mul_assoc, ← integral_const_mul]
    congr 1; congr 1; funext V
    rw [indBadSlice_eq_indObs Q ε₁ U, indBadSlice_eq_indObs Q ε₁ V]; ring
  have hnorm_lhs : l2NormSq (groundStateMeasure E) (killedDoobP E B hB f) =
      (E.r0⁻¹) ^ 2 * l2NormSq (sliceHaar S) (opK (killedKernel1 Q β ε₁) (E.ψ0 * f)) := by
    rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E, hinter, l2Inner_self_eq_l2NormSq]
    unfold l2NormSq
    have hpt : ∀ U, ((E.r0⁻¹ • opK (killedKernel1 Q β ε₁) (E.ψ0 * f)) U) ^ 2 =
        (E.r0⁻¹) ^ 2 * ((opK (killedKernel1 Q β ε₁) (E.ψ0 * f)) U) ^ 2 := fun U => by
      change (E.r0⁻¹ * _) ^ 2 = _; ring
    simp_rw [hpt]; rw [integral_const_mul]
  have hnorm_rhs : l2NormSq (groundStateMeasure E) f = l2NormSq (sliceHaar S) (E.ψ0 * f) := by
    rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E, l2Inner_self_eq_l2NormSq]
  rw [hnorm_lhs, hnorm_rhs]
  -- Prove `l2NormSq (opK K1 φ) ≤ (E.r0 * ρ₁)² * l2NormSq φ` via `le_of_pow_two_mul_le_const_mul`!
  set φ := E.ψ0 * f
  set X := l2NormSq (sliceHaar S) (opK (killedKernel1 Q β ε₁) φ)
  set Y := (E.r0 * ρ₁) ^ 2 * l2NormSq (sliceHaar S) φ
  set C := kernelCMax S |β| / (E.r0 * E.m_ψ)
  have hCpos : 0 < C := div_pos (kernelCMax_pos S |β|) (mul_pos E.r0_pos E.m_ψ_pos)
  have hXnn : 0 ≤ X := l2NormSq_nonneg _ _
  have hYnn : 0 ≤ Y := mul_nonneg (sq_nonneg _) (l2NormSq_nonneg _ _)
  have hXY : X ≤ Y := le_of_pow_two_mul_le_const_mul hXnn hYnn hCpos fun n hn => by
    haveI : NeZero (2 * n) := ⟨by omega⟩
    haveI : NeZero (2 * (2 * n)) := ⟨by omega⟩
    have htr := opK_l2NormSq_pow_le_trace (killedKernel1 Q β ε₁) (k := 2 * n) (by omega) φ
    have htr_eq := trace_killedKernel1_eq (L := L) (n := n) Q β ε₁
    have hcb := tempGaugeExpect_all_bad_le (m := m) (n := n) Q hQ hβ hε₁
    have hZ := tempGaugeZ_le_r0_pow (L := L) (n := n) E
    have htr_le : (∫ U, iterK (killedKernel1 Q β ε₁) (2 * (2 * n)) U U ∂(sliceHaar S)) ≤
        C * ((E.r0 * ρ₁) ^ 2) ^ (2 * n) := by
      rw [htr_eq]
      calc tempGaugeZ L β n * tempGaugeExpect L β n (fun U => ∏ t, indBadSlice Q ε₁ (tempSlice U t))
          ≤ (C * E.r0 ^ (2 * (2 * n))) * ρ₁ ^ (2 * (2 * n)) :=
            mul_le_mul hZ hcb (by
              unfold tempGaugeExpect
              exact div_nonneg (integral_nonneg fun U => mul_nonneg
                (Finset.prod_nonneg fun _ _ => by unfold indBadSlice; split_ifs <;> norm_num)
                (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le)
              (mul_nonneg hCpos.le (pow_nonneg E.r0_pos.le _))
        _ = C * ((E.r0 * ρ₁) ^ 2) ^ (2 * n) := by rw [mul_assoc, ← mul_pow, pow_mul]
    calc X ^ (2 * n)
        ≤ (∫ U, iterK (killedKernel1 Q β ε₁) (2 * (2 * n)) U U ∂(sliceHaar S)) *
            (l2NormSq (sliceHaar S) φ) ^ (2 * n) := htr
      _ ≤ (C * ((E.r0 * ρ₁) ^ 2) ^ (2 * n)) * (l2NormSq (sliceHaar S) φ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_right htr_le (pow_nonneg (l2NormSq_nonneg _ _) _)
      _ = C * Y ^ (2 * n) := by dsimp only [Y]; rw [mul_assoc, ← mul_pow]
  calc (E.r0⁻¹) ^ 2 * X ≤ (E.r0⁻¹) ^ 2 * Y := mul_le_mul_of_nonneg_left hXY (sq_nonneg _)
    _ = ρ₁ ^ 2 * l2NormSq (sliceHaar S) φ := by
        dsimp only [Y]; field_simp [E.r0_pos.ne']

/-- An eventual even-slice marked trace bound controls the restricted
one-step Doob norm on the same stationary Wilson slice. -/
theorem doobMarkovOp_badSlice_l2NormSq_le_of_even_tail {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))] {β ε₁ rate : ℝ} (hRate : 0 ≤ rate)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (nMin : ℕ)
    (hTail : ∀ (n : ℕ) [NeZero (2*n)] [NeZero (2*(2*n))], nMin ≤ n →
      tempGaugeExpect (2*(2*m)) β n
        (fun U => ∏ j : ZMod (2*n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j))) ≤
        rate ^ (2*n))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) :
    l2NormSq (groundStateMeasure E)
        (doobMarkovOp E (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) * f)) ≤
      rate * l2NormSq (groundStateMeasure E)
        (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) * f) := by
  let L := 2 * (2 * m)
  let S := spatialTorus3D L
  let B := badSliceSet Q ε₁
  let hB := measurableSet_badSliceSet Q ε₁
  let ρ₂ := rate
  let g := indObs B hB * f
  let φ := E.ψ0 * g
  -- Express `l2NormSq (groundStateMeasure E) (doobMarkovOp E g) = E.r0⁻² * l2Inner (sliceHaar S) φ (opK K2 φ)`
  have hinner_eq : l2NormSq (groundStateMeasure E) (doobMarkovOp E g) =
      (E.r0⁻¹) ^ 2 * l2Inner (sliceHaar S) φ (opK (killedKernel2 Q β ε₁) φ) := by
    have hg_ind : indObs B hB * φ = φ := by
      ext U; change indObs B hB U * (E.ψ0 U * (indObs B hB U * f U)) = E.ψ0 U * (indObs B hB U * f U)
      by_cases hU : U ∈ B <;> simp [indObs_apply, hU]
    have hK2_eq : opK (killedKernel2 Q β ε₁) φ = indObs B hB * (((transferOp S β) ^ 2) φ) := by
      ext U
      rw [BoundedMeasurableObs.coe_mul, transferOp_pow_eq_iterKernel S β 2 (by omega) φ U]
      change ∫ V, (indBadSlice Q ε₁ U * iterKernel S β 2 U V * indBadSlice Q ε₁ V) * φ V ∂(sliceHaar S) =
        indObs B hB U * ∫ V, iterKernel S β 2 U V * φ V ∂(sliceHaar S)
      rw [← integral_const_mul]
      congr 1; funext V
      rw [indBadSlice_eq_indObs Q ε₁ U, indBadSlice_eq_indObs Q ε₁ V]
      have hV : indObs B hB V * φ V = φ V := congrArg (fun h => h V) hg_ind
      calc (indObs B hB U * iterKernel S β 2 U V * indObs B hB V) * φ V
          = indObs B hB U * (iterKernel S β 2 U V * (indObs B hB V * φ V)) := by ring
        _ = indObs B hB U * (iterKernel S β 2 U V * φ V) := by rw [hV]
    have hinner1 : l2Inner (sliceHaar S) φ (opK (killedKernel2 Q β ε₁) φ) =
        l2NormSq (sliceHaar S) (transferOp S β φ) := by
      rw [hK2_eq]
      have h1 : l2Inner (sliceHaar S) φ (indObs B hB * (((transferOp S β) ^ 2) φ)) =
          l2Inner (sliceHaar S) φ (((transferOp S β) ^ 2) φ) := by
        unfold l2Inner; congr 1; funext U
        have hU : indObs B hB U * φ U = φ U := congrArg (fun h => h U) hg_ind
        change φ U * (indObs B hB U * _) = φ U * _
        calc φ U * (indObs B hB U * (((transferOp S β) ^ 2) φ) U)
            = (indObs B hB U * φ U) * (((transferOp S β) ^ 2) φ) U := by ring
          _ = φ U * (((transferOp S β) ^ 2) φ) U := by rw [hU]
      rw [h1, sq, Module.End.mul_apply, transferOp_selfAdjoint S β, l2Inner_self_eq_l2NormSq]
    rw [hinner1, ← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E, ← doobUnitary_intertwines E g,
      l2Inner_self_eq_l2NormSq]
    unfold transferOpNorm l2NormSq
    change ∫ U, (E.r0⁻¹ * transferOp S β φ U) ^ 2 ∂(sliceHaar S) =
      (E.r0⁻¹) ^ 2 * ∫ U, (transferOp S β φ U) ^ 2 ∂(sliceHaar S)
    rw [← integral_const_mul]; congr 1; funext U; ring
  have hnorm_g : l2NormSq (groundStateMeasure E) g = l2NormSq (sliceHaar S) φ := by
    rw [← l2Inner_self_eq_l2NormSq, ← doobUnitary_inner E, l2Inner_self_eq_l2NormSq]
  rw [hinner_eq, hnorm_g]
  -- Prove `l2Inner φ (opK K2 φ) ≤ E.r0² * ρ₂ * l2NormSq φ` via `le_of_pow_two_mul_le_const_mul`!
  set X := l2Inner (sliceHaar S) φ (opK (killedKernel2 Q β ε₁) φ)
  set Y := E.r0 ^ 2 * ρ₂ * l2NormSq (sliceHaar S) φ
  set C := kernelCMax S |β| / (E.r0 * E.m_ψ)
  have hCpos : 0 < C := div_pos (kernelCMax_pos S |β|) (mul_pos E.r0_pos E.m_ψ_pos)
  have hXnn : 0 ≤ X := by
    have hnn := l2NormSq_nonneg (groundStateMeasure E) (doobMarkovOp E g)
    rw [hinner_eq] at hnn
    exact nonneg_of_mul_nonneg_right hnn (pow_pos (inv_pos.mpr E.r0_pos) 2)
  have hYnn : 0 ≤ Y := mul_nonneg (mul_nonneg (sq_nonneg _) hRate) (l2NormSq_nonneg _ _)
  have hXY : X ≤ Y := le_of_pow_two_mul_le_const_mul_of_tail hXnn hYnn hCpos
      (max 1 nMin) fun n hn => by
    have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 nMin).trans hn)
    haveI : NeZero (2 * n) := ⟨by omega⟩
    haveI : NeZero (2 * (2 * n)) := ⟨by omega⟩
    have htr := opK_inner_pow_le_trace (killedKernel2 Q β ε₁) (k := n) hnpos φ
    have htr_eq := trace_killedKernel2_eq (L := L) (n := n) Q β ε₁
    have hcb := hTail n ((le_max_right 1 nMin).trans hn)
    have hZ := tempGaugeZ_le_r0_pow (L := L) (n := n) E
    have htr_le : (∫ U, iterK (killedKernel2 Q β ε₁) (2 * n) U U ∂(sliceHaar S)) ≤
        C * (E.r0 ^ 2 * ρ₂) ^ (2 * n) := by
      rw [htr_eq]
      calc tempGaugeZ L β n * tempGaugeExpect L β n
              (fun U => ∏ j : ZMod (2 * n), indBadSlice Q ε₁ (tempSlice U (parityEmbed n 0 j)))
          ≤ (C * E.r0 ^ (2 * (2 * n))) * ρ₂ ^ (2 * n) :=
            mul_le_mul hZ hcb (by
              unfold tempGaugeExpect
              exact div_nonneg (integral_nonneg fun U => mul_nonneg
                (Finset.prod_nonneg fun _ _ => by unfold indBadSlice; split_ifs <;> norm_num)
                (tempGaugeWeight_pos β U).le) (tempGaugeZ_pos β).le)
              (mul_nonneg hCpos.le (pow_nonneg E.r0_pos.le _))
        _ = C * (E.r0 ^ 2 * ρ₂) ^ (2 * n) := by rw [mul_assoc, pow_mul, ← mul_pow]
    calc X ^ (2 * n)
        ≤ (∫ U, iterK (killedKernel2 Q β ε₁) (2 * n) U U ∂(sliceHaar S)) *
            (l2NormSq (sliceHaar S) φ) ^ (2 * n) := htr
      _ ≤ (C * (E.r0 ^ 2 * ρ₂) ^ (2 * n)) * (l2NormSq (sliceHaar S) φ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_right htr_le (pow_nonneg (l2NormSq_nonneg _ _) _)
      _ = C * Y ^ (2 * n) := by dsimp only [Y]; rw [mul_assoc, ← mul_pow]
  calc (E.r0⁻¹) ^ 2 * X ≤ (E.r0⁻¹) ^ 2 * Y := mul_le_mul_of_nonneg_left hXY (sq_nonneg _)
    _ = ρ₂ * l2NormSq (sliceHaar S) φ := by
        dsimp only [Y]; field_simp [E.r0_pos.ne']

/-- **Unitary-Trace 2-Step Even-Slice `‖P (1_B f)‖_π²` Bound (Volume-Uniform, Zero `ψ₀`, Zero `r₀`):**
    For `L = 4m`, `β ≥ 1/30`, `ε₁ > 0`, nonempty `Q`, and any `f`:
    `l2NormSq (groundStateMeasure E) (doobMarkovOp E (indObs (badSliceSet Q ε₁) _ * f)) ≤ chessboardRho2 Q.card β ε₁ * l2NormSq (groundStateMeasure E) (indObs (badSliceSet Q ε₁) _ * f)`. -/
theorem doobMarkovOp_badSlice_l2NormSq_le_chessboard {m : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m))))) :
    l2NormSq (groundStateMeasure E)
        (doobMarkovOp E (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) * f)) ≤
      chessboardRho2 Q.card β ε₁ *
        l2NormSq (groundStateMeasure E)
          (indObs (badSliceSet Q ε₁) (measurableSet_badSliceSet Q ε₁) * f) := by
  apply doobMarkovOp_badSlice_l2NormSq_le_of_even_tail (by unfold chessboardRho2; positivity)
    E Q 0 ?_ f
  intro n _ _ _
  exact tempGaugeExpect_even_bad_le (m := m) (n := n) Q hQ hβ hε₁

end UnitaryTraceBounds

-- ============================================================================
-- Section 4: Headline Theorem 1 — Volume-Uniform `O(1)` `killedLambdaK` Bound
-- ============================================================================

section HeadlineKilledLambda

/-- **HEADLINE THEOREM 1 (Volume-Uniform Chessboard Lower Bound on `killedLambdaK`):**
    For `L = 4m`, `β ≥ 1/30`, `ε₁ > 0`, nonempty `Q`, and any `PrincipalEigenpair E`:
    if `0 < (threeSliceLaw E).real (Y0 ⁻¹' badSliceSet Q ε₁)` and `chessboardRho1 Q.card β ε₁ < 1`, then:
    `(1 - chessboardRho1 Q.card β ε₁) / 4 ≤ 1 - liftedEigenval (chessboardRho1 Q.card β ε₁) ≤ killedLambdaK E (Y0 ⁻¹' badSliceSet Q ε₁)`.

    Completely independent of the 3D volume `L³`, the ground-state density `ψ₀`, and `r₀`,
    superseding the `exp(-12 |β| |A|)` 1-step local-fiber lower bound. -/
theorem killedLambdaK_ge_one_sub_liftedEigenval_chessboard {m : ℕ}
    [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' badSliceSet Q ε₁))
    (hrho_lt1 : chessboardRho1 Q.card β ε₁ < 1) :
    (1 - chessboardRho1 Q.card β ε₁) / 4 ≤ 1 - liftedEigenval (chessboardRho1 Q.card β ε₁) ∧
    1 - liftedEigenval (chessboardRho1 Q.card β ε₁) ≤
      killedLambdaK E (Y0 ⁻¹' badSliceSet Q ε₁) := by
  let L := 2 * (2 * m)
  let S := spatialTorus3D L
  let B := badSliceSet Q ε₁
  let hB := measurableSet_badSliceSet Q ε₁
  let ρ₁ := chessboardRho1 Q.card β ε₁
  have hβpos : 0 < β := by linarith
  have hρ_pos : 0 < ρ₁ := by
    dsimp only [ρ₁]; unfold chessboardRho1
    have hQpos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr hQ
    have hCpos : 0 < C_chess := C_chess_pos
    positivity
  -- Step 1: `L²(π)` decay `l2NormSq π (P_B^k 1_B) ≤ ρ₁^(2k)`
  have hL2_pow : ∀ k : ℕ, l2NormSq (groundStateMeasure E)
      (killedDoobPPow E B hB k (indObs B hB)) ≤ (ρ₁ ^ 2) ^ k := by
    intro k; induction k with
    | zero =>
        change l2NormSq (groundStateMeasure E) (indObs B hB * indObs B hB) ≤ (ρ₁ ^ 2) ^ 0
        rw [indObs_mul_indObs, pow_zero]
        unfold l2NormSq
        calc ∫ U, (indObs B hB U) ^ 2 ∂(groundStateMeasure E)
            ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure E) :=
              integral_mono (((indObs B hB).pow 2).integrable _) (integrable_const _) fun U => by
                have h0 := indObs_nonneg B hB U
                have h1 := indObs_le_one B hB U
                nlinarith
          _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    | succ k ih =>
        calc l2NormSq (groundStateMeasure E) (killedDoobP E B hB (killedDoobPPow E B hB k (indObs B hB)))
            ≤ ρ₁ ^ 2 * l2NormSq (groundStateMeasure E) (killedDoobPPow E B hB k (indObs B hB)) :=
              killedDoobP_l2NormSq_le_chessboard hβ hε₁ E Q hQ _
          _ ≤ ρ₁ ^ 2 * (ρ₁ ^ 2) ^ k := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = (ρ₁ ^ 2) ^ (k + 1) := by ring
  -- Step 2: Pointwise `L^∞` decay `P_B^(k+1) 1_B U ≤ C_pt * ρ₁^k`
  let C_pt := kernelCMax S |β| / (E.r0 * E.m_ψ)
  have hCpt_pos : 0 < C_pt := div_pos (kernelCMax_pos S |β|) (mul_pos E.r0_pos E.m_ψ_pos)
  have hpt_pow : ∀ k : ℕ, ∀ U,
      killedDoobPPow E B hB (k + 1) (indObs B hB) U ≤ C_pt * ρ₁ ^ k := by
    intro k U
    let g := killedDoobPPow E B hB k (indObs B hB)
    have hg_nn : ∀ V, 0 ≤ g V := killedDoobPPow_nonneg E B hB k (indObs_nonneg B hB)
    have hg_ind : indObs B hB * g = g := by
      ext V; change indObs B hB V * g V = g V
      by_cases hV : V ∈ B
      · rw [indObs_apply, Set.indicator_of_mem hV, one_mul]
      · rw [indObs_apply, Set.indicator_of_notMem hV, zero_mul,
          killedDoobPPow_supp E B hB k (indObs B hB) hV]
    change indObs B hB U * doobMarkovOp E (indObs B hB * g) U ≤ C_pt * ρ₁ ^ k
    rw [hg_ind]
    have hstep : indObs B hB U * doobMarkovOp E g U ≤
        C_pt * ∫ V, E.ψ0 V * g V ∂(sliceHaar S) := by
      have hdoob : doobMarkovOp E g U =
          (E.r0⁻¹ * (E.ψ0 U)⁻¹) * ∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * g V) ∂(sliceHaar S) := rfl
      rw [hdoob]
      have hint1 : Integrable (fun V => wilsonTransferKernel S β U V * (E.ψ0 V * g V)) (sliceHaar S) := by
        rcases (E.ψ0 * g).nonneg_bound with ⟨Mg, _, hMg⟩
        exact Integrable.of_bound
          (((measurable_wilsonTransferKernel S β).comp (measurable_const.prodMk measurable_id)).mul
            (E.ψ0 * g).measurable).aestronglyMeasurable
          (kernelCMax S |β| * Mg) (Eventually.of_forall fun V => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos S β U V)]
            exact mul_le_mul (wilsonTransferKernel_bounds_abs S β U V).2 (hMg V) (abs_nonneg _)
              (kernelCMax_pos S |β|).le)
      have hint2 : Integrable (fun V => kernelCMax S |β| * (E.ψ0 V * g V)) (sliceHaar S) :=
        ((E.ψ0 * g).integrable (sliceHaar S)).const_mul _
      have hint_le : ∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * g V) ∂(sliceHaar S) ≤
          kernelCMax S |β| * ∫ V, E.ψ0 V * g V ∂(sliceHaar S) := by
        rw [← integral_const_mul]
        refine integral_mono hint1 hint2 fun V =>
          mul_le_mul_of_nonneg_right (wilsonTransferKernel_bounds_abs S β U V).2
            (mul_nonneg (E.ψ0_pos V).le (hg_nn V))
      have hinv_le : (E.ψ0 U)⁻¹ ≤ E.m_ψ⁻¹ :=
        (inv_le_inv₀ (E.ψ0_pos U) E.m_ψ_pos).mpr (E.ψ0_lower U)
      have hnonneg_int : 0 ≤ ∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * g V) ∂(sliceHaar S) :=
        integral_nonneg fun V => mul_nonneg (wilsonTransferKernel_pos S β U V).le
          (mul_nonneg (E.ψ0_pos V).le (hg_nn V))
      calc indObs B hB U * ((E.r0⁻¹ * (E.ψ0 U)⁻¹) * ∫ V, wilsonTransferKernel S β U V * (E.ψ0 V * g V) ∂(sliceHaar S))
          ≤ 1 * ((E.r0⁻¹ * E.m_ψ⁻¹) * (kernelCMax S |β| * ∫ V, E.ψ0 V * g V ∂(sliceHaar S))) := by
            refine mul_le_mul (indObs_le_one B hB U)
              (mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr E.r0_pos.le))
                hint_le hnonneg_int (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (inv_nonneg.mpr E.m_ψ_pos.le)))
              (mul_nonneg (mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (inv_nonneg.mpr (E.ψ0_pos U).le)) hnonneg_int)
              (by norm_num)
        _ = C_pt * ∫ V, E.ψ0 V * g V ∂(sliceHaar S) := by dsimp only [C_pt]; ring
    have hcs : ∫ V, E.ψ0 V * g V ∂(sliceHaar S) ≤ ρ₁ ^ k := by
      have h1 := l2Inner_sq_le_l2NormSq_mul (sliceHaar S) (E.ψ0 * g) 1
      have hinner : l2Inner (sliceHaar S) (E.ψ0 * g) 1 = ∫ V, E.ψ0 V * g V ∂(sliceHaar S) := by
        unfold l2Inner; congr 1; funext V; simp
      have hnorm1 : l2NormSq (sliceHaar S) (1 : BoundedMeasurableObs (SpatialConfig S)) = 1 := by
        unfold l2NormSq; simp [integral_const, probReal_univ]
      have hnormg : l2NormSq (sliceHaar S) (E.ψ0 * g) = l2NormSq (groundStateMeasure E) g := by
        rw [← l2Inner_self_eq_l2NormSq, doobUnitary_inner E, l2Inner_self_eq_l2NormSq]
      rw [hinner, hnorm1, mul_one, hnormg] at h1
      have hsq_le : (∫ V, E.ψ0 V * g V ∂(sliceHaar S)) ^ 2 ≤ (ρ₁ ^ k) ^ 2 := by
        calc _ ≤ (ρ₁ ^ 2) ^ k := h1.trans (hL2_pow k)
          _ = (ρ₁ ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
      have hnn1 : 0 ≤ ∫ V, E.ψ0 V * g V ∂(sliceHaar S) :=
        integral_nonneg fun V => mul_nonneg (E.ψ0_pos V).le (hg_nn V)
      have hnn2 : 0 ≤ ρ₁ ^ k := pow_nonneg hρ_pos.le k
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hcs hCpt_pos.le)
  -- Step 3: For every `r' ∈ (ρ₁, 1)`, pick `k` large enough that `C_pt * ρ₁^k ≤ r'^(k+1)`,
  -- apply `killedLambdaK_ge_of_doob_multiStep_survival`, then let `r' ↓ ρ₁`.
  have hfor_r' : ∀ r' : ℝ, ρ₁ < r' → r' < 1 → 1 - liftedEigenval r' ≤ killedLambdaK E (Y0 ⁻¹' B) := by
    intro r' hr1 hr2
    have hr'_pos : 0 < r' := lt_trans hρ_pos hr1
    set α := r' / ρ₁
    have hα1 : 1 < α := (one_lt_div hρ_pos).mpr hr1
    obtain ⟨k, hk⟩ := exists_nat_gt ((C_pt / r') / (α - 1))
    have hsurv_r' : C_pt * ρ₁ ^ k ≤ r' ^ (k + 1) := by
      have hbern : 1 + (k : ℝ) * (α - 1) ≤ α ^ k := by
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ α - 1 by linarith) k
        simpa [sub_add_cancel] using hb
      have hgt : C_pt / r' ≤ α ^ k := by
        have h1 : C_pt / r' < (k : ℝ) * (α - 1) := (div_lt_iff₀ (by linarith)).mp hk
        linarith
      have h2 : C_pt / r' ≤ r' ^ k / ρ₁ ^ k := by rwa [div_pow] at hgt
      have h3 : C_pt * ρ₁ ^ k ≤ r' ^ k * r' := by
        rw [div_le_div_iff₀ hr'_pos (pow_pos hρ_pos k)] at h2
        linarith
      simpa [pow_succ] using h3
    set q := 1 - r' ^ (k + 1)
    have hq0 : 0 < q := by
      dsimp only [q]
      have : r' ^ (k + 1) < 1 := pow_lt_one₀ hr'_pos.le hr2 (by omega)
      linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith [pow_pos hr'_pos (k + 1)]
    have hrt : (1 - q) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) = r' := by
      dsimp only [q]; rw [sub_sub_cancel, ← Real.rpow_natCast r' (k + 1),
        ← Real.rpow_mul hr'_pos.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hres := killedLambdaK_ge_of_doob_multiStep_survival E B hB hB_pos
      (t := k + 1) (by omega) hq0 hq1 (fun U => by
        have h := (hpt_pow k U).trans hsurv_r'
        dsimp only [q]; linarith)
    rw [hrt] at hres
    exact hres.2.2
  have hmain : 1 - liftedEigenval ρ₁ ≤ killedLambdaK E (Y0 ⁻¹' B) := by
    by_contra hlt; push Not at hlt
    -- By continuity of `liftedEigenval` at `ρ₁`, choose `r' ∈ (ρ₁, 1)` close to `ρ₁`.
    have hcont : Continuous liftedEigenval := by
      unfold liftedEigenval
      exact ((continuous_id.add ((continuous_id.pow 2).add continuous_const).sqrt).div_const 4)
    have hcont_sub : Continuous (fun r => 1 - liftedEigenval r) := continuous_const.sub hcont
    have hmem : {r | killedLambdaK E (Y0 ⁻¹' B) < 1 - liftedEigenval r} ∈ nhds ρ₁ :=
      (isOpen_lt continuous_const hcont_sub).mem_nhds hlt
    rw [Metric.mem_nhds_iff] at hmem
    rcases hmem with ⟨δ, hδ_pos, hball⟩
    set r' := ρ₁ + min (δ / 2) ((1 - ρ₁) / 2)
    have hr'_gt : ρ₁ < r' := by dsimp only [r']; linarith [lt_min (half_pos hδ_pos) (half_pos (show 0 < 1 - ρ₁ by linarith))]
    have hr'_lt : r' < 1 := by
      dsimp only [r']; linarith [min_le_right (δ / 2) ((1 - ρ₁) / 2)]
    have hr'_ball : r' ∈ Metric.ball ρ₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : 0 < min (δ / 2) ((1 - ρ₁) / 2) := lt_min (half_pos hδ_pos) (half_pos (by linarith))
      have h2 : min (δ / 2) ((1 - ρ₁) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp only [r']; rw [add_sub_cancel_left, abs_of_pos h1]; linarith
    have hbad : killedLambdaK E (Y0 ⁻¹' B) < 1 - liftedEigenval r' := hball hr'_ball
    have hgood := hfor_r' r' hr'_gt hr'_lt
    linarith
  exact ⟨one_sub_liftedEigenval_ge_quarter hρ_pos.le hrho_lt1.le, hmain⟩

/-- **Concrete `Ω(1)` Corollary (`killedLambdaK ≥ 1/8`):**
    Whenever `chessboardRho1 Q.card β ε₁ ≤ 1/2`, `killedLambdaK E (Y0 ⁻¹' badSliceSet Q ε₁) ≥ 1/8`. -/
theorem killedLambdaK_ge_eighth_chessboard {m : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (hB_pos : 0 < (threeSliceLaw E).real (Y0 ⁻¹' badSliceSet Q ε₁))
    (hrho_half : chessboardRho1 Q.card β ε₁ ≤ 1 / 2) :
    (1 / 8 : ℝ) ≤ killedLambdaK E (Y0 ⁻¹' badSliceSet Q ε₁) := by
  have h := killedLambdaK_ge_one_sub_liftedEigenval_chessboard hβ hε₁ E Q hQ hB_pos (by linarith)
  linarith

end HeadlineKilledLambda

-- ============================================================================
-- Section 5: Headline Theorem 2 — Direct Eigenfunction Bad-Slice `L²` Mass Bound
--            & `avgBadExteriorCondVar` Corollary (Zero IMS, Zero `W`, Zero `c_cmp`)
-- ============================================================================

section HeadlineEigenfunctionMass

/-- **HEADLINE THEOREM 2 (Direct Unitary-Trace + 4D Chessboard Eigenfunction `L²` Mass Bound):**
    For `L = 4m`, `β ≥ 1/30`, `ε₁ > 0`, nonempty `Q`, and ANY eigenfunction `P f = r • f` (`r ≠ 0`):
      `∫ U in badSliceSet Q ε₁, (f U)² ∂(groundStateMeasure E) ≤ (chessboardRho2 Q.card β ε₁ / r²) * l2NormSq (groundStateMeasure E) f`
    i.e., with `chessboardRho2 Q.card β ε₁ = |Q| * C_chess² * β³ * exp(-β * ε₁ / 6)`.

    Requires ZERO IMS localization, ZERO soft cutoff `χ`, ZERO Lyapunov function `W`,
    ZERO `c_cmp`, ZERO `1 / (1 - r²)` amplification, ZERO `ψ₀` / `r₀` estimates,
    and ZERO spectral theorem. -/
theorem eigenObs_badSlice_l2Mass_le_chessboard {m : ℕ} [NeZero (2 * m)] [NeZero (2 * (2 * m))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m))) β)
    (Q : Finset ((spatialTorus3D (2 * (2 * m))).Plaq)) (hQ : 0 < Q.card)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m)))))
    {r : ℝ} (hr : r ≠ 0) (hf : doobMarkovOp E f = r • f) :
    ∫ U in badSliceSet Q ε₁, (f U) ^ 2 ∂(groundStateMeasure E) ≤
      (chessboardRho2 Q.card β ε₁ / r ^ 2) * l2NormSq (groundStateMeasure E) f := by
  set B := badSliceSet Q ε₁
  set hB := measurableSet_badSliceSet Q ε₁
  set π := groundStateMeasure E
  set g := indObs B hB * f
  -- Identify `∫ U in B, (f U)² ∂π = l2NormSq π g`
  have hmass_eq : ∫ U in B, (f U) ^ 2 ∂π = l2NormSq π g := by
    unfold l2NormSq
    rw [← integral_indicator hB]
    congr 1; funext U
    change B.indicator (fun U => (f U) ^ 2) U = (indObs B hB U * f U) ^ 2
    by_cases hU : U ∈ B
    · rw [Set.indicator_of_mem hU, indObs_apply, Set.indicator_of_mem hU, one_mul]
    · rw [Set.indicator_of_notMem hU, indObs_apply, Set.indicator_of_notMem hU, zero_mul, zero_pow (by norm_num)]
  rw [hmass_eq]
  have hg_nn : 0 ≤ l2NormSq π g := l2NormSq_nonneg π g
  by_cases hg0 : l2NormSq π g = 0
  · rw [hg0]
    have hβpos : 0 < β := by linarith
    have hρ₂nn : 0 ≤ chessboardRho2 Q.card β ε₁ := by unfold chessboardRho2; positivity
    exact mul_nonneg (div_nonneg hρ₂nn (sq_nonneg r)) (l2NormSq_nonneg π f)
  · have hg_pos : 0 < l2NormSq π g := lt_of_le_of_ne hg_nn (Ne.symm hg0)
    -- `r * l2NormSq π g = ⟨g, r • f⟩_π = ⟨g, P f⟩_π = ⟨P g, f⟩_π`
    have hinner_eq : r * l2NormSq π g = l2Inner π (doobMarkovOp E g) f := by
      have h1 : l2Inner π g (r • f) = r * l2NormSq π g := by
        unfold l2Inner l2NormSq
        rw [← integral_const_mul]
        congr 1; funext U
        change (indObs B hB U * f U) * (r * f U) = r * (indObs B hB U * f U) ^ 2
        by_cases hU : U ∈ B
        · simp [indObs_apply, hU]; ring
        · simp [indObs_apply, hU]
      rw [← h1, ← hf, doobMarkovOp_selfAdjoint E g f]
    have hcs : (r * l2NormSq π g) ^ 2 ≤ l2NormSq π (doobMarkovOp E g) * l2NormSq π f := by
      rw [hinner_eq]; exact l2Inner_sq_le_l2NormSq_mul π (doobMarkovOp E g) f
    have hcb := doobMarkovOp_badSlice_l2NormSq_le_chessboard hβ hε₁ E Q hQ f
    have hsq_le : r ^ 2 * l2NormSq π g * l2NormSq π g ≤
        chessboardRho2 Q.card β ε₁ * l2NormSq π g * l2NormSq π f := by
      calc r ^ 2 * l2NormSq π g * l2NormSq π g = (r * l2NormSq π g) ^ 2 := by ring
        _ ≤ l2NormSq π (doobMarkovOp E g) * l2NormSq π f := hcs
        _ ≤ (chessboardRho2 Q.card β ε₁ * l2NormSq π g) * l2NormSq π f :=
            mul_le_mul_of_nonneg_right hcb (l2NormSq_nonneg π f)
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    have hcancel : r ^ 2 * l2NormSq π g ≤ chessboardRho2 Q.card β ε₁ * l2NormSq π f := by
      have h' : l2NormSq π g * (r ^ 2 * l2NormSq π g) ≤
          l2NormSq π g * (chessboardRho2 Q.card β ε₁ * l2NormSq π f) := by linarith
      exact le_of_mul_le_mul_left h' hg_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2_pos]
    linarith

/-- **Direct `avgBadExteriorCondVar` Corollary (Zero IMS, Zero `W`, Zero `c_cmp`):**
    If for each shift class `s : ShiftClass`, `Good_inner s` is `exteriorSigma`-measurable
    and `(Good_inner s)ᶜ ⊆ Y0 ⁻¹' badSliceSet (Q s) ε₁` with `0 < (Q s).card ≤ Qmax`, then
    for ANY eigenfunction `doobMarkovOp E f = r • f` (`r ≠ 0`):
      `avgBadExteriorCondVar E B_blk m_blk Good_inner f ≤ (chessboardRho2 Qmax β ε₁ / r²) * l2NormSq (groundStateMeasure E) f`. -/
theorem avgBadExteriorCondVar_le_chessboard {m_lat : ℕ} [NeZero (2 * m_lat)] [NeZero (2 * (2 * m_lat))]
    {β ε₁ : ℝ} (hβ : 1 / 30 ≤ β) (hε₁ : 0 < ε₁)
    (E : PrincipalEigenpair (spatialTorus3D (2 * (2 * m_lat))) β)
    (B_blk m_blk : ℕ)
    (Good_inner : ShiftClass → Set (ThreeSliceConfig (spatialTorus3D (2 * (2 * m_lat)))))
    (Q : ShiftClass → Finset ((spatialTorus3D (2 * (2 * m_lat))).Plaq))
    (Qmax : ℕ)
    (hQ_pos : ∀ s, 0 < (Q s).card) (hQ_le : ∀ s, (Q s).card ≤ Qmax)
    (hGood_meas : ∀ s, MeasurableSet[exteriorSigma (2 * (2 * m_lat)) B_blk m_blk s] (Good_inner s))
    (hGood_sub : ∀ s, (Good_inner s)ᶜ ⊆ Y0 ⁻¹' badSliceSet (Q s) ε₁)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * (2 * m_lat)))))
    {r : ℝ} (hr : r ≠ 0) (hf : doobMarkovOp E f = r • f) :
    avgBadExteriorCondVar E B_blk m_blk Good_inner f ≤
      (chessboardRho2 Qmax β ε₁ / r ^ 2) * l2NormSq (groundStateMeasure E) f := by
  let L := 2 * (2 * m_lat)
  let μ₃ := threeSliceLaw E
  let π := groundStateMeasure E
  have hβpos : 0 < β := by linarith
  have hshift : ∀ s : ShiftClass,
      ∫ p in (Good_inner s)ᶜ,
        Var[(fun q => f (Y0 q)); μ₃ | exteriorSigma L B_blk m_blk s] p ∂μ₃ ≤
      (chessboardRho2 Qmax β ε₁ / r ^ 2) * l2NormSq π f := by
    intro s
    have hms_le := exteriorSigma_le L B_blk m_blk s
    have hcompl_ms : MeasurableSet[exteriorSigma L B_blk m_blk s] (Good_inner s)ᶜ := (hGood_meas s).compl
    have hX_lp : MemLp (fun p => f (Y0 p)) 2 μ₃ := memLp_obs_Y0 E f
    have hce_lp : MemLp (μ₃[fun p => f (Y0 p) | exteriorSigma L B_blk m_blk s]) 2 μ₃ := hX_lp.condExp one_le_two
    have hdiff_int : Integrable (fun p => ((fun q => f (Y0 q)) p - μ₃[fun q => f (Y0 q) | exteriorSigma L B_blk m_blk s] p) ^ 2) μ₃ :=
      ((hX_lp.sub hce_lp).integrable_sq)
    have hXsq_int : Integrable (fun p => (f (Y0 p)) ^ 2) μ₃ := hX_lp.integrable_sq
    -- Step 1: `∫_{(Good_inner s)ᶜ} Var[X | ms] = ∫_{(Good_inner s)ᶜ} (X - E[X|ms])² ≤ ∫_{(Good_inner s)ᶜ} X²`
    have hvar_eq : ∫ p in (Good_inner s)ᶜ, Var[(fun q => f (Y0 q)); μ₃ | exteriorSigma L B_blk m_blk s] p ∂μ₃ =
        ∫ p in (Good_inner s)ᶜ, (f (Y0 p) - μ₃[fun q => f (Y0 q) | exteriorSigma L B_blk m_blk s] p) ^ 2 ∂μ₃ := by
      unfold condVar
      exact setIntegral_condExp hms_le hdiff_int hcompl_ms
    have hvar_le_sq : ∫ p in (Good_inner s)ᶜ, (f (Y0 p) - μ₃[fun q => f (Y0 q) | exteriorSigma L B_blk m_blk s] p) ^ 2 ∂μ₃ ≤
        ∫ p in (Good_inner s)ᶜ, (f (Y0 p)) ^ 2 ∂μ₃ := by
      set Z : ThreeSliceConfig (spatialTorus3D L) → ℝ := μ₃[fun q => f (Y0 q) | exteriorSigma L B_blk m_blk s]
      have hZsq_int : Integrable (fun p => (Z p) ^ 2) μ₃ := hce_lp.integrable_sq
      have hXZ_int : Integrable (fun p => f (Y0 p) * Z p) μ₃ := hX_lp.integrable_mul hce_lp
      have hZX_int : Integrable (fun p => Z p * f (Y0 p)) μ₃ := by
        have heq : (fun p => Z p * f (Y0 p)) = (fun p => f (Y0 p) * Z p) := funext fun p => mul_comm _ _
        rw [heq]; exact hXZ_int
      have hpull : ∫ p in (Good_inner s)ᶜ, f (Y0 p) * Z p ∂μ₃ =
          ∫ p in (Good_inner s)ᶜ, (Z p) ^ 2 ∂μ₃ := by
        have hce_pull : μ₃[fun p => Z p * f (Y0 p) | exteriorSigma L B_blk m_blk s] =ᵐ[μ₃] fun p => Z p * Z p :=
          condExp_mul_of_stronglyMeasurable_left (μ := μ₃) (m := exteriorSigma L B_blk m_blk s)
            stronglyMeasurable_condExp hZX_int (hX_lp.integrable one_le_two)
        calc ∫ p in (Good_inner s)ᶜ, f (Y0 p) * Z p ∂μ₃
            = ∫ p in (Good_inner s)ᶜ, Z p * f (Y0 p) ∂μ₃ := by congr 1; funext p; ring
          _ = ∫ p in (Good_inner s)ᶜ, μ₃[fun q => Z q * f (Y0 q) | exteriorSigma L B_blk m_blk s] p ∂μ₃ :=
                (setIntegral_condExp hms_le hZX_int hcompl_ms).symm
          _ = ∫ p in (Good_inner s)ᶜ, Z p * Z p ∂μ₃ :=
                setIntegral_congr_ae (hms_le _ hcompl_ms) (hce_pull.mono fun p hp _ => hp)
          _ = ∫ p in (Good_inner s)ᶜ, (Z p) ^ 2 ∂μ₃ := by congr 1; funext p; ring
      have hexp : ∫ p in (Good_inner s)ᶜ, (f (Y0 p) - Z p) ^ 2 ∂μ₃ =
          (∫ p in (Good_inner s)ᶜ, (f (Y0 p)) ^ 2 ∂μ₃) -
          2 * (∫ p in (Good_inner s)ᶜ, f (Y0 p) * Z p ∂μ₃) +
          (∫ p in (Good_inner s)ᶜ, (Z p) ^ 2 ∂μ₃) := by
        have hpt : (fun p => (f (Y0 p) - Z p) ^ 2) =
            fun p => ((f (Y0 p)) ^ 2 - 2 * (f (Y0 p) * Z p)) + (Z p) ^ 2 := by funext p; ring
        have h2XZ : Integrable (fun p => 2 * (f (Y0 p) * Z p)) (μ₃.restrict (Good_inner s)ᶜ) :=
          hXZ_int.integrableOn.const_mul 2
        have hsub : Integrable (fun p => (f (Y0 p)) ^ 2 - 2 * (f (Y0 p) * Z p)) (μ₃.restrict (Good_inner s)ᶜ) :=
          hXsq_int.integrableOn.sub h2XZ
        rw [hpt, integral_add hsub hZsq_int.integrableOn,
          integral_sub hXsq_int.integrableOn h2XZ, integral_const_mul]
      have hZsq_nn : 0 ≤ ∫ p in (Good_inner s)ᶜ, (Z p) ^ 2 ∂μ₃ :=
        setIntegral_nonneg (hms_le _ hcompl_ms) fun p _ => sq_nonneg _
      linarith
    -- Step 2: Monotonicity `(Good_inner s)ᶜ ⊆ Y0 ⁻¹' badSliceSet (Q s) ε₁` + `Y0`-marginal = `groundStateMeasure E`
    have hmono : ∫ p in (Good_inner s)ᶜ, (f (Y0 p)) ^ 2 ∂μ₃ ≤
        ∫ p in Y0 ⁻¹' badSliceSet (Q s) ε₁, (f (Y0 p)) ^ 2 ∂μ₃ :=
      setIntegral_mono_set hXsq_int.integrableOn (Eventually.of_forall fun p => sq_nonneg _)
        (Eventually.of_forall (hGood_sub s))
    have hmarg : ∫ p in Y0 ⁻¹' badSliceSet (Q s) ε₁, (f (Y0 p)) ^ 2 ∂μ₃ =
        ∫ U in badSliceSet (Q s) ε₁, (f U) ^ 2 ∂π := by
      have hlaw := (vacuumThreeSliceLaw_threeSliceLaw E).marg_0
        (indObs (badSliceSet (Q s) ε₁) (measurableSet_badSliceSet (Q s) ε₁) * (f.pow 2))
      have hBmeas : MeasurableSet (badSliceSet (Q s) ε₁) := measurableSet_badSliceSet (Q s) ε₁
      have hpre : MeasurableSet (Y0 (S := spatialTorus3D L) ⁻¹' badSliceSet (Q s) ε₁) :=
        (measurable_snd.comp measurable_fst) hBmeas
      have hL : ∫ p in Y0 ⁻¹' badSliceSet (Q s) ε₁, (f (Y0 p)) ^ 2 ∂μ₃ =
          ∫ p, (indObs (badSliceSet (Q s) ε₁) hBmeas * (f.pow 2)) (Y0 p) ∂μ₃ := by
        rw [← integral_indicator hpre]
        congr 1; funext p
        change (Y0 ⁻¹' badSliceSet (Q s) ε₁).indicator (fun p => (f (Y0 p)) ^ 2) p =
          indObs (badSliceSet (Q s) ε₁) hBmeas (Y0 p) * (f (Y0 p)) ^ 2
        by_cases hp : Y0 p ∈ badSliceSet (Q s) ε₁
        · have hp' : p ∈ Y0 ⁻¹' badSliceSet (Q s) ε₁ := hp
          rw [Set.indicator_of_mem hp', indObs_apply, Set.indicator_of_mem hp, one_mul]
        · have hp' : p ∉ Y0 ⁻¹' badSliceSet (Q s) ε₁ := hp
          rw [Set.indicator_of_notMem hp', indObs_apply, Set.indicator_of_notMem hp, zero_mul]
      have hR : ∫ U in badSliceSet (Q s) ε₁, (f U) ^ 2 ∂π =
          ∫ U, (indObs (badSliceSet (Q s) ε₁) hBmeas * (f.pow 2)) U ∂π := by
        rw [← integral_indicator hBmeas]
        congr 1; funext U
        change (badSliceSet (Q s) ε₁).indicator (fun U => (f U) ^ 2) U =
          indObs (badSliceSet (Q s) ε₁) hBmeas U * (f U) ^ 2
        by_cases hU : U ∈ badSliceSet (Q s) ε₁
        · rw [Set.indicator_of_mem hU, indObs_apply, Set.indicator_of_mem hU, one_mul]
        · rw [Set.indicator_of_notMem hU, indObs_apply, Set.indicator_of_notMem hU, zero_mul]
      rw [hL, hR]; exact hlaw
    -- Step 3: Apply Headline Theorem 2 + `(Q s).card ≤ Qmax`
    have hcb := eigenObs_badSlice_l2Mass_le_chessboard hβ hε₁ E (Q s) (hQ_pos s) f hr hf
    have hQmono : chessboardRho2 (Q s).card β ε₁ ≤ chessboardRho2 Qmax β ε₁ := by
      unfold chessboardRho2
      have hcast : ((Q s).card : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQ_le s
      have hrest : 0 ≤ C_chess ^ 2 * β ^ (3 : ℝ) * Real.exp (-β * ε₁ / 6) := by positivity
      nlinarith
    calc ∫ p in (Good_inner s)ᶜ, Var[(fun q => f (Y0 q)); μ₃ | exteriorSigma L B_blk m_blk s] p ∂μ₃
        = ∫ p in (Good_inner s)ᶜ, (f (Y0 p) - μ₃[fun q => f (Y0 q) | exteriorSigma L B_blk m_blk s] p) ^ 2 ∂μ₃ := hvar_eq
      _ ≤ ∫ p in (Good_inner s)ᶜ, (f (Y0 p)) ^ 2 ∂μ₃ := hvar_le_sq
      _ ≤ ∫ p in Y0 ⁻¹' badSliceSet (Q s) ε₁, (f (Y0 p)) ^ 2 ∂μ₃ := hmono
      _ = ∫ U in badSliceSet (Q s) ε₁, (f U) ^ 2 ∂π := hmarg
      _ ≤ (chessboardRho2 (Q s).card β ε₁ / r ^ 2) * l2NormSq π f := hcb
      _ ≤ (chessboardRho2 Qmax β ε₁ / r ^ 2) * l2NormSq π f :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQmono (sq_nonneg r)) (l2NormSq_nonneg π f)
  unfold avgBadExteriorCondVar
  calc (1 / 8 : ℝ) * ∑ s : ShiftClass,
        ∫ p in (Good_inner s)ᶜ, Var[(fun q => f (Y0 q)); μ₃ | exteriorSigma L B_blk m_blk s] p ∂μ₃
      ≤ (1 / 8 : ℝ) * ∑ _s : ShiftClass, (chessboardRho2 Qmax β ε₁ / r ^ 2) * l2NormSq π f :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hshift s) (by norm_num)
    _ = (chessboardRho2 Qmax β ε₁ / r ^ 2) * l2NormSq π f := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        have hcard : Fintype.card ShiftClass = 8 := by decide
        rw [hcard]; push_cast; ring

end HeadlineEigenfunctionMass

end

end MathIR.YM.SU2UnitaryTraceChessboardEscape

-- Axiom verification on all headline theorems
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.torus_chessboard_aniso4d_indicator_rpow
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.tempGaugeExpect_all_bad_le
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.tempGaugeExpect_even_bad_le
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.killedDoobP_l2NormSq_le_chessboard
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.doobMarkovOp_badSlice_l2NormSq_le_chessboard
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.killedLambdaK_ge_one_sub_liftedEigenval_chessboard
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.killedLambdaK_ge_eighth_chessboard
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.eigenObs_badSlice_l2Mass_le_chessboard
#print axioms MathIR.YM.SU2UnitaryTraceChessboardEscape.avgBadExteriorCondVar_le_chessboard
