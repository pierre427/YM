/-
  Wave 28-A dyadic adaptation credited to 0x90, Forgejo 0x90/yangs-mills-proof,
  PR 5 revision 4ce1f2882ed58b1d956431219c0a975b21993316 (Apache-2.0).
  Sources: continuum-gap/lean/NonConvexOttoReznikoffAndWannierInterlacing.lean,
  continuum-gap/audits/w28a-nonconvex-otto-reznikoff-and-wannier-lean.md,
  and continuum-gap/audits/w29a-blind-referee.md.

  MathIR/YM/YMMasterSynthesisBridge.lean
  --------------------------------------
  Unified Mathlib + MathIR Yang–Mills Master Synthesis Bridge (`leanprover/lean4:v4.32.0`,
  zero `sorryAx`, zero warnings, standard axioms `propext`, `Classical.choice`, `Quot.sound` only).

  Connects all five Wave-1 `MathIR/YM/` continuous real/functional-analysis modules and
  `HouseCertificateLowering` into one kernel-verified synthesis chain, and proves the
  functional-analytic **Cluster-Decay-to-OS-Spectral-Gap Bridge** linking exponential
  correlator decay directly to the exact Hilbert-space Osterwalder–Schrader mass gap.

  What IS formally proved in this module:
    1. **Cluster-Decay-to-Spectral-Radius / OS Mass-Gap Bridge (Section 1):**
       On any real inner product space `H` with a bounded self-adjoint operator
       `T : H →L[ℝ] H` (`∀ ψ φ, ⟪T ψ, φ⟫_ℝ = ⟪ψ, T φ⟫_ℝ`):
       - `selfAdjoint_pow_symm`: every power `T ^ n` is self-adjoint.
       - `selfAdjoint_pow_norm_sq_eq_inner`: exact norm–correlator identity
         `‖(T ^ n) ψ‖ ^ 2 = ⟪ψ, (T ^ (2 * n)) ψ⟫_ℝ`.
       - `selfAdjoint_decay_of_correlator_bound`: if `|⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C * r ^ k`
         for all `k : ℕ`, then `‖(T ^ n) ψ‖ ^ 2 ≤ C * (r ^ 2) ^ n` and
         `‖(T ^ n) ψ‖ ≤ Real.sqrt C * r ^ n`.
       - `selfAdjoint_norm_pow_two_pow_le`: iterated Cauchy–Schwarz inequality
         `‖T ψ‖ ^ (2 ^ k) ≤ ‖ψ‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) ψ‖` for all `k : ℕ`.
       - `selfAdjoint_single_step_bound_of_all_powers`: **prefactor elimination** —
         if `‖(T ^ n) ψ‖ ≤ C * r ^ n` for all `n : ℕ` (`C ≥ 0, r ≥ 0`), then the
         prefactor `C` drops out completely: `‖T ψ‖ ≤ r * ‖ψ‖`.
       - `correlator_exp_decay_implies_opNorm_bound`: if `|⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C * r ^ k`
         for all `k : ℕ`, then `‖T ψ‖ ≤ r * ‖ψ‖`.
       - `vacOrtho_mass_gap_iff_correlator_exp_decay`: exact equivalence on a real
         Hilbert space with unit vacuum `Ω` (`T Ω = Ω`):
         the uniform excited-sector OS spectral gap
         `∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖` holds IF AND ONLY IF every
         `ψ ∈ vacOrtho Ω` admits a state-dependent exponential clustering constant `C ≥ 0`
         with `∀ k, |⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C * Real.exp (-m * k)`.
       - `osHilbert_correlator_decay_implies_connected_exp_decay`: specializes the bridge
         directly to `OSHilbert F` and `osOpHilbert F S hc hContr`, upgrading diagonal
         clustering with state-dependent constants to uniform off-diagonal connected
         correlator decay with constant `1`.
    2. **House-to-OS-to-RG End-to-End Composition (Section 2):**
       - `osFormOfIsRealPSD`: lifts any symmetric real PSD matrix (`IsRealPSD W`) to a
         reflection-positive `OSForm (Fin d → ℝ)`.
       - `rgOSForm` & `house_ldl_to_os_hilbert_and_multiscale_rg`: given any House
         `RatMat (d 0) (d 0)` accepted by `checkLDLCert` and any multiscale coarsening
         schedule `K_k`, every RG iterate `W_k` is symmetric real PSD, induces a genuine
         Mathlib `OSHilbert` space whose inner product reproduces `xᵀ W_k y`, and any
         scale-dependent mass-gap sequence with summable fractional losses `0 ≤ ε k ≤ 1/2`
         stays uniformly bounded below by `m 0 * Real.exp (-2 * ∑' j, ε j) > 0`.
    3. **Unified Wave-1 Five-Pillar Synthesis (`ym_mathir_five_pillar_synthesis`, Section 3):**
       A single conjunction composing genuine headline theorems from all five Wave-1
       `MathIR/YM/` modules (`ContinuousS3IntegralBridge`, `OSHilbertCompletionBridge`,
       `SU2WeylCharacterBridge`, `CoarseBlockHolleyStroockBridge`, `ContinuumRGAndKPBridge`)
       together with the new `vacOrtho_mass_gap_iff_correlator_exp_decay` bridge.

  `what_it_does_not_establish`:
    - Does NOT solve the Clay Yang–Mills Existence and Mass Gap problem or construct a
      continuum 4D `SU(N)` Yang–Mills quantum field theory.
    - Does NOT prove the analytic Osterwalder–Schrader axioms OS-0 through OS-4, Stone's
      theorem / Hille–Yosida generation of an unbounded Hamiltonian, or Balaban's
      multiscale small/large-field RG bounds in 4D.
    - Does NOT prove that the physical 4D lattice Yang–Mills RG losses `ε_k` are summable
      or derive the single-step transfer-matrix clustering bound from the 4D Wilson action;
      those remain explicit mathematical hypotheses of the conditional bridge theorems.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.

  Alignment note (2026-12-03 audit; prose only, statements unchanged):
    - `vacOrtho_mass_gap_iff_correlator_exp_decay` assumes only self-adjointness and
      `T Ω = Ω`; the Lean statement does not require `‖Ω‖ = 1` (the "unit vacuum" wording
      describes the intended use, not a hypothesis).
    - In `house_ldl_to_os_hilbert_and_multiscale_rg`, `m` and `ε` are arbitrary real
      sequences tied to no operator and not linked to the RG iterates `W_k`; the "mass-gap
      floor" is the real-sequence consequence `(1 - ε) ≥ exp(-2 ε)` on `[0, 1/2]` of the
      assumed recurrence `hstep`.
    - `ym_mathir_five_pillar_synthesis` is a conjunction of previously proved results; per
      `YM_CONSTRUCTIVE_DIRECTIVE.md` §2 it enables no new deduction by itself. Pillar 4's
      contraction witness is a fixed `2 × 2` matrix, and Pillar 5's `U₄ = -2/15` is the
      Ursell function of the uniform distribution on `[-1, 1]`, not of a Yang–Mills
      measure.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.Core.Schema
import MathIR.Bridge.HouseCertificateLowering
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.ContinuumRGAndKPBridge

set_option maxHeartbeats 400000

open scoped BigOperators RealInnerProductSpace Matrix
open Filter Topology MeasureTheory
open MathIR.Core
open MathIR.Bridge.MatrixPSD
open MathIR.Bridge.HouseCertificateLowering
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.ContinuumRGAndKP

namespace MathIR.YM.YMMasterSynthesis

-- ============================================================================
-- Section 1: Cluster-Decay-to-Spectral-Radius / OS Mass-Gap Bridge
-- ============================================================================

section ClusterDecayToMassGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every nonnegative integer power `T ^ n` of a self-adjoint bounded operator
    `T : H →L[ℝ] H` is self-adjoint. -/
theorem selfAdjoint_pow_symm {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫) :
    ∀ (n : ℕ) (ψ φ : H), ⟪(T ^ n) ψ, φ⟫ = ⟪ψ, (T ^ n) φ⟫ := by
  intro n
  induction n with
  | zero =>
    intro ψ φ
    rfl
  | succ k ih =>
    intro ψ φ
    calc
      ⟪(T ^ (k + 1)) ψ, φ⟫ = ⟪T ((T ^ k) ψ), φ⟫ := by rw [pow_succ']; rfl
      _ = ⟪(T ^ k) ψ, T φ⟫ := hSymm _ _
      _ = ⟪ψ, (T ^ k) (T φ)⟫ := ih _ _
      _ = ⟪ψ, (T ^ (k + 1)) φ⟫ := by rw [pow_succ]; rfl

/-- Exact self-adjoint norm–correlator identity:
    `‖(T ^ n) ψ‖ ^ 2 = ⟪ψ, (T ^ (2 * n)) ψ⟫_ℝ`. -/
theorem selfAdjoint_pow_norm_sq_eq_inner {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (n : ℕ) (ψ : H) :
    ‖(T ^ n) ψ‖ ^ 2 = ⟪ψ, (T ^ (2 * n)) ψ⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  rw [selfAdjoint_pow_symm hSymm n ψ ((T ^ n) ψ)]
  have hmul : (T ^ n) ((T ^ n) ψ) = (T ^ (2 * n)) ψ := by
    have hpow : T ^ n * T ^ n = T ^ (2 * n) := by
      rw [← pow_add, two_mul]
    rw [← hpow]
    rfl
  rw [hmul]

/-- **Gelfand / Correlator-to-Norm Contraction (`selfAdjoint_decay_of_correlator_bound`):**
    If `0 ≤ r`, `0 ≤ C`, and `|⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C * r ^ k` for all `k : ℕ`, then
    `‖(T ^ n) ψ‖ ^ 2 ≤ C * (r ^ 2) ^ n` for every `n : ℕ`. -/
theorem selfAdjoint_decay_of_correlator_bound {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (_hr : 0 ≤ r) (_hC : 0 ≤ C) {ψ : H}
    (hCorr : ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * r ^ k)
    (n : ℕ) :
    ‖(T ^ n) ψ‖ ^ 2 ≤ C * (r ^ 2) ^ n := by
  rw [selfAdjoint_pow_norm_sq_eq_inner hSymm n ψ]
  calc
    ⟪ψ, (T ^ (2 * n)) ψ⟫ ≤ |⟪ψ, (T ^ (2 * n)) ψ⟫| := le_abs_self _
    _ ≤ C * r ^ (2 * n) := hCorr (2 * n)
    _ = C * (r ^ 2) ^ n := by rw [pow_mul]

/-- Square-root form of `selfAdjoint_decay_of_correlator_bound`:
    `‖(T ^ n) ψ‖ ≤ Real.sqrt C * r ^ n`. -/
theorem selfAdjoint_norm_decay_of_correlator_bound {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {ψ : H}
    (hCorr : ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * r ^ k)
    (n : ℕ) :
    ‖(T ^ n) ψ‖ ≤ Real.sqrt C * r ^ n := by
  have hsq : ‖(T ^ n) ψ‖ ^ 2 ≤ (Real.sqrt C * r ^ n) ^ 2 := by
    calc
      ‖(T ^ n) ψ‖ ^ 2 ≤ C * (r ^ 2) ^ n :=
        selfAdjoint_decay_of_correlator_bound hSymm hr hC hCorr n
      _ = (Real.sqrt C) ^ 2 * (r ^ n) ^ 2 := by
        rw [Real.sq_sqrt hC, ← pow_mul, mul_comm 2 n, pow_mul]
      _ = (Real.sqrt C * r ^ n) ^ 2 := by ring
  have hnonneg : 0 ≤ Real.sqrt C * r ^ n :=
    mul_nonneg (Real.sqrt_nonneg C) (pow_nonneg hr n)
  nlinarith [norm_nonneg ((T ^ n) ψ), sq_nonneg (‖(T ^ n) ψ‖ - Real.sqrt C * r ^ n)]

/-- Iterated Cauchy–Schwarz inequality for any self-adjoint `T : H →L[ℝ] H`:
    for every `k : ℕ`, `‖T ψ‖ ^ (2 ^ k) ≤ ‖ψ‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) ψ‖`. -/
theorem selfAdjoint_norm_pow_two_pow_le {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (ψ : H) :
    ∀ k : ℕ, ‖T ψ‖ ^ (2 ^ k) ≤ ‖ψ‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) ψ‖ := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hcs : ‖(T ^ (2 ^ k)) ψ‖ ^ 2 ≤ ‖ψ‖ * ‖(T ^ (2 ^ (k + 1))) ψ‖ := by
      rw [selfAdjoint_pow_norm_sq_eq_inner hSymm (2 ^ k) ψ]
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rw [hpow]
      exact le_trans (le_abs_self _) (abs_real_inner_le_norm ψ ((T ^ (2 ^ (k + 1))) ψ))
    have hsq_ih :
        (‖T ψ‖ ^ (2 ^ k)) ^ 2 ≤ (‖ψ‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) ψ‖) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hexp_lhs : (‖T ψ‖ ^ (2 ^ k)) ^ 2 = ‖T ψ‖ ^ (2 ^ (k + 1)) := by
      rw [← pow_mul]
      rw [show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
    have hexp_rhs : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    calc
      ‖T ψ‖ ^ (2 ^ (k + 1))
          = (‖T ψ‖ ^ (2 ^ k)) ^ 2 := hexp_lhs.symm
      _ ≤ (‖ψ‖ ^ (2 ^ k - 1) * ‖(T ^ (2 ^ k)) ψ‖) ^ 2 := hsq_ih
      _ = ‖ψ‖ ^ (2 * (2 ^ k - 1)) * ‖(T ^ (2 ^ k)) ψ‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ ‖ψ‖ ^ (2 * (2 ^ k - 1)) * (‖ψ‖ * ‖(T ^ (2 ^ (k + 1))) ψ‖) :=
        mul_le_mul_of_nonneg_left hcs (pow_nonneg (norm_nonneg _) _)
      _ = (‖ψ‖ ^ (2 * (2 ^ k - 1)) * ‖ψ‖) * ‖(T ^ (2 ^ (k + 1))) ψ‖ := by ring
      _ = ‖ψ‖ ^ (2 * (2 ^ k - 1) + 1) * ‖(T ^ (2 ^ (k + 1))) ψ‖ := by rw [← pow_succ]
      _ = ‖ψ‖ ^ (2 ^ (k + 1) - 1) * ‖(T ^ (2 ^ (k + 1))) ψ‖ := by rw [hexp_rhs]

/-- Dyadic norm powers suffice to remove the prefactor in the one-step estimate.
    The original all-powers proof only sampled these exponents. -/
theorem selfAdjoint_single_step_bound_of_dyadic_powers {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {ψ : H}
    (hPow : ∀ j : ℕ, ‖(T ^ (2 ^ j)) ψ‖ ≤ C * r ^ (2 ^ j)) :
    ‖T ψ‖ ≤ r * ‖ψ‖ := by
  by_cases hψ0 : ψ = 0
  · subst hψ0
    simp
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  by_contra hlt
  have hlt : r * ‖ψ‖ < ‖T ψ‖ := lt_of_not_ge hlt
  have hTψ_pos : 0 < ‖T ψ‖ := lt_of_le_of_lt (mul_nonneg hr (norm_nonneg ψ)) hlt
  set q : ℝ := r * ‖ψ‖ / ‖T ψ‖
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hr (norm_nonneg ψ)) (le_of_lt hTψ_pos)
  have hq1 : q < 1 := (div_lt_one hTψ_pos).mpr hlt
  have hbound : ∀ k : ℕ, ‖ψ‖ ≤ C * q ^ k := by
    intro k
    have h2k_ge_1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hiter := selfAdjoint_norm_pow_two_pow_le hSymm ψ k
    have hstep : ‖T ψ‖ ^ (2 ^ k) ≤ ‖ψ‖ ^ (2 ^ k - 1) * (C * r ^ (2 ^ k)) :=
      le_trans hiter (mul_le_mul_of_nonneg_left (hPow k) (pow_nonneg (norm_nonneg _) _))
    have hmulψ : ‖ψ‖ * ‖T ψ‖ ^ (2 ^ k) ≤ C * (r * ‖ψ‖) ^ (2 ^ k) := by
      have h1 := mul_le_mul_of_nonneg_left hstep (le_of_lt hψ_pos)
      have hpow_ψ : ‖ψ‖ * ‖ψ‖ ^ (2 ^ k - 1) = ‖ψ‖ ^ (2 ^ k) := by
        rw [← pow_succ', Nat.sub_add_cancel h2k_ge_1]
      calc
        ‖ψ‖ * ‖T ψ‖ ^ (2 ^ k)
            ≤ ‖ψ‖ * (‖ψ‖ ^ (2 ^ k - 1) * (C * r ^ (2 ^ k))) := h1
        _ = C * (r ^ (2 ^ k) * (‖ψ‖ * ‖ψ‖ ^ (2 ^ k - 1))) := by ring
        _ = C * (r ^ (2 ^ k) * ‖ψ‖ ^ (2 ^ k)) := by rw [hpow_ψ]
        _ = C * (r * ‖ψ‖) ^ (2 ^ k) := by rw [mul_pow]
    have hTpow_pos : 0 < ‖T ψ‖ ^ (2 ^ k) := pow_pos hTψ_pos (2 ^ k)
    have hdiv : ‖ψ‖ ≤ C * q ^ (2 ^ k) := by
      have hdiv0 := div_le_div_of_nonneg_right hmulψ (le_of_lt hTpow_pos)
      have hL : (‖ψ‖ * ‖T ψ‖ ^ (2 ^ k)) / ‖T ψ‖ ^ (2 ^ k) = ‖ψ‖ :=
        mul_div_cancel_right₀ ‖ψ‖ (ne_of_gt hTpow_pos)
      have hR : (C * (r * ‖ψ‖) ^ (2 ^ k)) / ‖T ψ‖ ^ (2 ^ k) = C * q ^ (2 ^ k) := by
        rw [mul_div_assoc, ← div_pow]
      rwa [hL, hR] at hdiv0
    have hk_le : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hq_mono : q ^ (2 ^ k) ≤ q ^ k := pow_le_pow_of_le_one hq0 (le_of_lt hq1) hk_le
    exact le_trans hdiv (mul_le_mul_of_nonneg_left hq_mono hC)
  have htend : Tendsto (fun k : ℕ => C * q ^ k) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    simpa [mul_zero] using hpow.const_mul C
  have hle0 : ‖ψ‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  linarith

/-- Wave 28-A dyadic prefactor elimination in the native real inner-product space.
    For each j the correlator is sampled at time 2 · 2^j. The prefactor can
    depend on the vector and the operator, but is fixed across these times. -/
theorem selfAdjoint_single_step_of_dyadic_correlator_decay {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {ψ : H}
    (hCorr : ∀ j : ℕ, |⟪ψ, (T ^ (2 * 2 ^ j)) ψ⟫| ≤ C * r ^ (2 * 2 ^ j)) :
    ‖T ψ‖ ^ 2 ≤ r ^ 2 * ‖ψ‖ ^ 2 := by
  have hnorm : ‖T ψ‖ ≤ r * ‖ψ‖ := by
    refine selfAdjoint_single_step_bound_of_dyadic_powers hSymm hr (Real.sqrt_nonneg C) ?_
    intro j
    have hs : ‖(T ^ (2 ^ j)) ψ‖ ^ 2 ≤ (Real.sqrt C * r ^ (2 ^ j)) ^ 2 := by
      rw [selfAdjoint_pow_norm_sq_eq_inner hSymm, mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm (2 ^ j) 2]
      exact (le_abs_self _).trans (hCorr j)
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hs
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- **Self-Adjoint Spectral-Gap Transfer (`selfAdjoint_single_step_bound_of_all_powers`):**
    For any self-adjoint `T : H →L[ℝ] H` and `ψ : H`, if there exist `C ≥ 0` and `r ≥ 0`
    such that `∀ n : ℕ, ‖(T ^ n) ψ‖ ≤ C * r ^ n`, then the prefactor `C` drops out
    completely: `‖T ψ‖ ≤ r * ‖ψ‖`. -/
theorem selfAdjoint_single_step_bound_of_all_powers {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (_hC : 0 ≤ C) {ψ : H}
    (hPow : ∀ n : ℕ, ‖(T ^ n) ψ‖ ≤ C * r ^ n) :
    ‖T ψ‖ ≤ r * ‖ψ‖ :=
  selfAdjoint_single_step_bound_of_dyadic_powers hSymm hr _hC (fun j => hPow (2 ^ j))

/-- **Cluster-Decay-to-Operator-Norm Bound (`correlator_exp_decay_implies_opNorm_bound`):**
    For any self-adjoint `T : H →L[ℝ] H`, `r ≥ 0`, and `ψ : H`, if there exists `C ≥ 0`
    such that `∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C * r ^ k`, then `‖T ψ‖ ≤ r * ‖ψ‖`. -/
theorem correlator_exp_decay_implies_opNorm_bound {T : H →L[ℝ] H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) {ψ : H}
    (hCorr : ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * r ^ k) :
    ‖T ψ‖ ≤ r * ‖ψ‖ :=
  selfAdjoint_single_step_bound_of_all_powers hSymm hr (Real.sqrt_nonneg C)
    (selfAdjoint_norm_decay_of_correlator_bound hSymm hr hC hCorr)

/-- **Correlator-Clustering-to-OS-Mass-Gap Equivalence (`vacOrtho_mass_gap_iff_correlator_exp_decay`):**
    On any real Hilbert space `H` with vacuum `Ω` (`T Ω = Ω`; `‖Ω‖ = 1` is not required) and
    bounded self-adjoint transfer operator `T : H →L[ℝ] H`, the uniform excited-sector
    OS mass gap `∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖` holds IF AND ONLY IF
    every excited state `ψ ∈ vacOrtho Ω` exhibits exponential diagonal correlator decay
    `|⟪ψ, (T ^ k) ψ⟫_ℝ| ≤ C_ψ * Real.exp (-m * k)` with some state-dependent `C_ψ ≥ 0`. -/
theorem vacOrtho_mass_gap_iff_correlator_exp_decay {T : H →L[ℝ] H} {Ω : H} {m : ℝ}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω) :
    (∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
    (∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * Real.exp (-m * (k : ℝ))) := by
  constructor
  · intro hGap ψ hψ
    refine ⟨‖ψ‖ ^ 2, sq_nonneg ‖ψ‖, ?_⟩
    intro k
    have hpow := pow_norm_le_of_vacOrtho_gap (le_of_lt (Real.exp_pos (-m))) hSymm hVac hGap k hψ
    have hexp : (Real.exp (-m)) ^ k = Real.exp (-m * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      |⟪ψ, (T ^ k) ψ⟫| ≤ ‖ψ‖ * ‖(T ^ k) ψ‖ := abs_real_inner_le_norm ψ ((T ^ k) ψ)
      _ ≤ ‖ψ‖ * ((Real.exp (-m)) ^ k * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg ψ)
      _ = ‖ψ‖ ^ 2 * Real.exp (-m * (k : ℝ)) := by rw [hexp]; ring
  · intro hClust ψ hψ
    rcases hClust ψ hψ with ⟨C, hC, hCorr⟩
    have hCorr' : ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * (Real.exp (-m)) ^ k := by
      intro k
      have hexp : (Real.exp (-m)) ^ k = Real.exp (-m * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp]
      exact hCorr k
    exact correlator_exp_decay_implies_opNorm_bound hSymm (le_of_lt (Real.exp_pos (-m))) hC hCorr'

/-- **End-to-End OS Hilbert Completion Cluster-to-Mass-Gap Upgrade:**
    On the completed OS Hilbert space `OSHilbert F` with continuously extended transfer
    operator `T := osOpHilbert F S hc hContr` fixing a unit vacuum `Ω`, state-dependent
    diagonal exponential clustering on `Ω⊥` implies the exact uniform spectral gap
    `‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖` on `Ω⊥` AND uniform off-diagonal connected correlator
    decay with prefactor `1` for ALL `ψ φ : OSHilbert F`. -/
theorem osHilbert_correlator_decay_implies_connected_exp_decay
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (S : E →ₗ[ℝ] E) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    {Ω : OSHilbert F} (hΩ : ‖Ω‖ = 1)
    (hVac : osOpHilbert F S hc hContr Ω = Ω)
    (hClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, ((osOpHilbert F S hc hContr) ^ k) ψ⟫| ≤ C * Real.exp (-m * (k : ℝ))) :
    (∀ ψ ∈ vacOrtho Ω, ‖osOpHilbert F S hc hContr ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ∧
    (∀ (n : ℕ) (ψ φ : OSHilbert F),
      |⟪ψ, ((osOpHilbert F S hc hContr) ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
        Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖) := by
  have hSA := osOpHilbert_selfAdjoint F S hc hSymm hContr
  have hGap : ∀ ψ ∈ vacOrtho Ω, ‖osOpHilbert F S hc hContr ψ‖ ≤ Real.exp (-m) * ‖ψ‖ :=
    (vacOrtho_mass_gap_iff_correlator_exp_decay hSA hVac).mpr hClust
  refine ⟨hGap, ?_⟩
  intro n ψ φ
  exact osHilbert_connected_correlator_exp_decay F S hc hm hSymm hContr hΩ hVac hGap n ψ φ

end ClusterDecayToMassGap

-- ============================================================================
-- Section 2: House-to-OS-to-RG End-to-End Composition
-- ============================================================================

section HouseToOSToRG

/-- Lift any symmetric real PSD matrix `W` (`ContinuumRGAndKP.IsRealPSD W`) to a
    reflection-positive `OSForm (Fin d → ℝ)` feeding directly into `OSHilbert`. -/
noncomputable def osFormOfIsRealPSD {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (hW : IsRealPSD W) : OSForm (Fin d → ℝ) where
  B := matrixBilin W
  symm := fun x y => by
    change (∑ i : Fin d, ∑ j : Fin d, x i * W i j * y j) =
      ∑ i : Fin d, ∑ j : Fin d, y i * W i j * x j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : W j i = W i j := by
      have h := congrFun (congrFun hW.1 i) j
      simpa [Matrix.transpose_apply] using h
    rw [hij]
    ring
  nonneg := fun x => by
    change 0 ≤ ∑ i : Fin d, ∑ j : Fin d, x i * W i j * x j
    rw [← dotProduct_mulVec_eq_double_sum]
    exact hW.2 x

/-- The `k`-th multiscale RG OS bilinear form induced by an `LDLCert`-certified
    House rational matrix `W₀_rat` and a block-spin coarsening schedule `K`. -/
noncomputable def rgOSForm (d : ℕ → ℕ)
    (K : ∀ k : ℕ, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (W₀_rat : RatMat (d 0) (d 0)) (cert : LDLCert (d 0))
    (hok : checkLDLCert W₀_rat cert = true) (k : ℕ) :
    OSForm (Fin (d k) → ℝ) :=
  osFormOfIsRealPSD (rgIterate d K (interpR W₀_rat) k)
    (checkLDLCert_sound_rgIterate_isRealPSD d K W₀_rat cert hok k)

/-- **House-to-OS-to-RG End-to-End Composition (`house_ldl_to_os_hilbert_and_multiscale_rg`):**
    Given any House `RatMat (d 0) (d 0)` accepted by `checkLDLCert`, any multiscale
    block-spin coarsening schedule `K_k`, and any scale-dependent mass-gap sequence `m k`
    with summable fractional RG losses `0 ≤ ε k ≤ 1/2`:
    1. Every RG iterate `W_k := rgIterate d K (interpR W₀_rat) k` is symmetric real PSD;
    2. Every RG iterate `W_k` induces a genuine Mathlib `OSHilbert` space whose inner
       product on embedded vectors reproduces the exact `k`-th RG pairing `xᵀ W_k y`;
    3. The floor `m 0 * Real.exp (-2 * ∑' j, ε j)` is strictly positive and uniformly
       bounds `m k` from below at every scale `k : ℕ`. Here `m` is an arbitrary real
       sequence obeying the assumed recurrence `hstep`; it is not linked to `W_k` or to
       any transfer operator, so "mass gap" names the intended use only. -/
theorem house_ldl_to_os_hilbert_and_multiscale_rg
    (d : ℕ → ℕ)
    (K : ∀ k : ℕ, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (W₀_rat : RatMat (d 0) (d 0)) (cert : LDLCert (d 0))
    (hok : checkLDLCert W₀_rat cert = true)
    (m ε : ℕ → ℝ) (hm0 : 0 < m 0)
    (hε : ∀ k : ℕ, 0 ≤ ε k ∧ ε k ≤ 1 / 2)
    (hsum : Summable ε)
    (hstep : ∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) :
    (∀ k : ℕ, IsRealPSD (rgIterate d K (interpR W₀_rat) k)) ∧
    (∀ (k : ℕ) (x y : Fin (d k) → ℝ),
      let Fk := rgOSForm d K W₀_rat cert hok k
      ⟪osToHilbert Fk (osMk Fk x), osToHilbert Fk (osMk Fk y)⟫ =
        dotProduct x ((rgIterate d K (interpR W₀_rat) k).mulVec y)) ∧
    (0 < m 0 * Real.exp (-2 * ∑' j, ε j) ∧
      ∀ k : ℕ, m 0 * Real.exp (-2 * ∑' j, ε j) ≤ m k) := by
  refine ⟨checkLDLCert_sound_rgIterate_isRealPSD d K W₀_rat cert hok, ?_, ?_⟩
  · intro k x y
    dsimp only
    rw [osToHilbert_inner_mk (rgOSForm d K W₀_rat cert hok k) x y]
    change (∑ i : Fin (d k), ∑ j : Fin (d k),
      x i * rgIterate d K (interpR W₀_rat) k i j * y j) =
      dotProduct x ((rgIterate d K (interpR W₀_rat) k).mulVec y)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact continuum_mass_gap_uniform_lower_bound m ε hm0 hε hsum hstep

end HouseToOSToRG

-- ============================================================================
-- Section 3: Unified Wave-1 Five-Pillar Synthesis Theorem
-- ============================================================================

/-- **Unified Wave-1 Five-Pillar Synthesis (`ym_mathir_five_pillar_synthesis`):**
    Single kernel-verified conjunction composing genuine headline theorems from all
    five Wave-1 `MathIR/YM/` modules together with `HouseCertificateLowering` and the
    new cluster-decay-to-OS-spectral-gap equivalence:
    - **Pillar 1 (`ContinuousS3IntegralBridge` + `HouseCertificateLowering`):**
      exact continuous `S³` Schwinger–Dyson IBP recurrence + collapsed House `z = 6`
      degree-4 continuous Lebesgue defect bound.
    - **Pillar 2 (`OSHilbertCompletionBridge` + Section 1):**
      for any bounded self-adjoint operator on a real Hilbert space fixing a unit vacuum,
      exact equivalence between uniform excited-sector OS mass gap and state-dependent
      diagonal exponential correlator clustering.
    - **Pillar 3 (`SU2WeylCharacterBridge`):**
      exact continuous `SU(2)` Weyl character orthogonality + strong-coupling KP
      contraction threshold.
    - **Pillar 4 (`CoarseBlockHolleyStroockBridge`):**
      continuous Holley–Stroock Poincaré & LSI perturbation constants + two-zone
      boundary-aware contraction witness (`unweighted row sum > 1`, `ρ = 4/5 < 1`).
    - **Pillar 5 (`ContinuumRGAndKPBridge`):**
      exact `1 / μ` continuous KP geometric cluster-tail sum + continuous non-Gaussian
      4-point Ursell witness (`U₄ = -2/15 ≠ 0`, uniform distribution on `[-1, 1]`).
    This is a conjunction bundle of existing results, not a new deduction. -/
theorem ym_mathir_five_pillar_synthesis :
    -- Pillar 1: Continuous S³ SD IBP recurrence + collapsed House z = 6 degree-4 defect bound
    ((∀ (z : ℝ) (k : ℕ), 1 ≤ k →
        z * s3Moment z (k + 2) =
          z * s3Moment z k + (k : ℝ) * s3Moment z (k - 1) -
            ((k + 3 : ℕ) : ℝ) * s3Moment z (k + 1)) ∧
      ((houseS3Z6Deg4D : ℝ) * s3DefectMass 6 0 ≤
        (315633906657884250 : ℝ) * s3Moment 6 0 +
        (-413354758783515000 : ℝ) * s3Moment 6 1)) ∧
    -- Pillar 2: Exact OS spectral-gap ↔ exponential correlator-clustering equivalence
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {T : H →L[ℝ] H} {Ω : H} {m : ℝ},
      (∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫) →
      T Ω = Ω →
      ((∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖) ↔
        (∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
          ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤ C * Real.exp (-m * (k : ℝ))))) ∧
    -- Pillar 3: Continuous SU(2) Weyl character orthogonality + strong-coupling KP contraction
    ((∀ m n : ℕ,
        su2WeylAvg (fun θ => su2Char m θ * su2Char n θ) = if m = n then 1 else 0) ∧
      (∀ K : ℝ, 0 < K →
        ∃ β₀ : ℝ, 0 < β₀ ∧
          ∀ β : ℝ, 0 ≤ β → β ≤ β₀ → ∀ n : ℕ, 1 ≤ n →
            K * |wilsonCharRatio β n| < 1)) ∧
    -- Pillar 4: Continuous Holley–Stroock Poincaré & LSI + two-zone boundary-aware contraction
    ((∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {V f Γf : Ω → ℝ} {m M C : ℝ},
      AEStronglyMeasurable V μ → (∀ ω, m ≤ V ω) → (∀ ω, V ω ≤ M) → 0 ≤ C →
      Integrable f μ → Integrable (fun ω => (f ω) ^ 2) μ →
      Integrable Γf μ → (∀ ω, 0 ≤ Γf ω) →
      probVariance μ f ≤ C * ∫ ω, Γf ω ∂μ →
      gibbsVariance μ V f ≤ (C * Real.exp (M - m)) * gibbsExpect μ V Γf) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {V g Γg : Ω → ℝ} {m M C_LSI : ℝ},
      AEStronglyMeasurable V μ → (∀ ω, m ≤ V ω) → (∀ ω, V ω ≤ M) → 0 ≤ C_LSI →
      (∀ ω, 0 ≤ g ω) → Integrable g μ → Integrable (fun ω => g ω * Real.log (g ω)) μ →
      Integrable Γg μ → (∀ ω, 0 ≤ Γg ω) →
      relEntropy μ g ≤ C_LSI * ∫ ω, Γg ω ∂μ →
      gibbsRelEntropy μ V g ≤ (C_LSI * Real.exp (M - m)) * gibbsExpect μ V Γg) ∧
      (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 5, 1 / 5; 6 / 5, 1 / 5]
       let isBdy : Fin 2 → Bool := fun i => decide (i = 1)
       (1 < ∑ j : Fin 2, A 1 j) ∧
       (∀ k : ℕ, ∀ v : Fin 2 → ℝ,
         weightedLinfNorm (twoZoneWeight isBdy 1 2) ((A ^ k).mulVec v) ≤
           ((4 : ℝ) / 5) ^ k * weightedLinfNorm (twoZoneWeight isBdy 1 2) v))) ∧
    -- Pillar 5: Exact 1/μ KP cluster-tail sum + continuous non-Gaussian U₄ = -2/15 ≠ 0
    ((∀ {μ ρ : ℝ}, 1 < μ → 0 < ρ → μ * ρ < 1 → ∀ A₀ : ℕ,
        (∑' (n : ℕ), (1 / μ) * (μ * ρ) ^ (A₀ + n)) =
          (1 / μ) * (μ * ρ) ^ A₀ / (1 - μ * ρ)) ∧
      (let S2 := unifExpect (fun x => x ^ 2)
       let S4 := unifExpect (fun x => x ^ 4)
       ursell4R S4 S2 S2 S2 S2 S2 S2 = -2 / 15 ∧
       ursell4R S4 S2 S2 S2 S2 S2 S2 ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun z k hk => s3Moment_sd_recurrence z k hk,
      house_s3_z6_deg4_continuous_defect_bound_collapsed⟩
  · intro H _ _ T Ω m hSymm hVac
    exact vacOrtho_mass_gap_iff_correlator_exp_decay hSymm hVac
  · exact ⟨su2Char_orthogonality, fun _ hK => strong_coupling_kp_contraction hK⟩
  · refine ⟨?_, ?_, twoZone_unweighted_rowsum_gt_one_contracts⟩
    · intro Ω _ μ _ V f Γf m M C hVm hVlo hVhi hC hf hf2 hΓ hΓnn hP
      exact holley_stroock_poincare μ hVm hVlo hVhi hC hf hf2 hΓ hΓnn hP
    · intro Ω _ μ _ V g Γg m M C_LSI hVm hVlo hVhi hC hgnn hg hglog hΓ hΓnn hLSI
      exact holley_stroock_lsi μ hVm hVlo hVhi hC hgnn hg hglog hΓ hΓnn hLSI
  · exact ⟨fun hμ hρ hμρ A₀ => kp_cluster_tail_tsum_eq hμ hρ hμρ A₀,
      ⟨unifExpect_ursell4R_eq, unifExpect_ursell4R_ne_zero⟩⟩

end MathIR.YM.YMMasterSynthesis

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_pow_norm_sq_eq_inner
#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_decay_of_correlator_bound
#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_norm_pow_two_pow_le
#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_single_step_bound_of_all_powers
#print axioms MathIR.YM.YMMasterSynthesis.correlator_exp_decay_implies_opNorm_bound
#print axioms MathIR.YM.YMMasterSynthesis.vacOrtho_mass_gap_iff_correlator_exp_decay
#print axioms MathIR.YM.YMMasterSynthesis.osHilbert_correlator_decay_implies_connected_exp_decay
#print axioms MathIR.YM.YMMasterSynthesis.house_ldl_to_os_hilbert_and_multiscale_rg
#print axioms MathIR.YM.YMMasterSynthesis.ym_mathir_five_pillar_synthesis

#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_single_step_bound_of_dyadic_powers
#print axioms MathIR.YM.YMMasterSynthesis.selfAdjoint_single_step_of_dyadic_correlator_decay
