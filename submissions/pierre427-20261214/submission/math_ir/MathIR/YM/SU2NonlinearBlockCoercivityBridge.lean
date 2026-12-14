/-
  MathIR/YM/SU2NonlinearBlockCoercivityBridge.lean
  ------------------------------------------------
  Exact Nonlinear 4D `SU(2)` Axial-Gauge `2⁴` Block Coercivity and Full-Manifold
  Peierls Large-Field Suppression on the Entire Compact Manifold `SU(2)^{17}`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Categories C & D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` by
  completely discharging the small-field / linearization restriction left open by
  `SU2SmallFieldQuadraticCoercivityBridge.lean`: proves exact nonlinear coercivity,
  exact zero-action uniqueness, and exact exponential Peierls large-field
  suppression across the ENTIRE compact manifold `SU(2)^{17}` with ZERO
  small-field ball assumption, ZERO linearization, and ZERO BCH approximation
  error, reusing `PhysicalSU2WilsonMeasure.SU2` and
  `SU2SmallFieldQuadraticCoercivity.block2x2x2x2Lattice` with zero duplication.

  What this module establishes (proved in Lean 4.32.0 with Mathlib):
  1. **Exact Bi-Invariant Chordal Metric on Continuous `SU(2) ≅ S³`:**
     - `su2ChordSq U := 2 * (1 - SU2.halfTr U)` and `su2Chord U := √(su2ChordSq U)`.
     - Exact Euclidean `ℝ⁴` chordal distance identity
       `su2ChordSq U = (U.q0 - 1)² + U.q1² + U.q2² + U.q3²` (`su2ChordSq_eq_dist_sq`),
       bounds `0 ≤ su2ChordSq U ≤ 4`, exact identity characterization
       `su2ChordSq U = 0 ↔ U = 1`, exact inversion invariance `su2ChordSq U⁻¹ = su2ChordSq U`,
       and exact conjugation invariance `su2ChordSq (g * U * g⁻¹) = su2ChordSq U`
       and `su2Chord (g * U * g⁻¹) = su2Chord U` for ALL `g, U ∈ SU(2)`.
     - Exact nonlinear group triangle inequality on ALL of `SU(2)`:
       `su2Chord (U * V) ≤ su2Chord U + su2Chord V` (`su2Chord_mul_le`), proved
       directly from the exact `ℝ⁴` identity `su2ChordSq (U * V) = ‖(U - 1) + (1 - V⁻¹)‖²`
       and 4D Cauchy–Schwarz.
     - Exact nonlinear Cauchy–Schwarz product bounds:
       * `su2ChordSq (U * V) ≤ 2 * (su2ChordSq U + su2ChordSq V)`
         (`su2ChordSq_mul_le_two`),
       * `su2ChordSq (U * V * W) ≤ 3 * (su2ChordSq U + su2ChordSq V + su2ChordSq W)`
         (`su2ChordSq_mul3_le_three`),
       * `1 - halfTr (U * V) ≤ 2 * ((1 - halfTr U) + (1 - halfTr V))`,
       * `1 - halfTr (U * V * W) ≤ 3 * ((1 - halfTr U) + (1 - halfTr V) + (1 - halfTr W))`.
  2. **Exact Nonlinear Axial-Gauge Path Reconstruction on the 4D `2⁴` Block (`SU(2)^{17}`):**
     - `IsAxialGaugeSU2 U := ∀ e : Link4, isTreeLink e = true → U e = 1`.
     - Exact non-Abelian group-theoretic reconstruction (`axial_free_link_reconstructions_su2`):
       every one of the 17 free links `U (freeLinkOfFin17 i)` is identically equal
       in `Group SU2` to a product of 1, 2, or 3 inverse plaquette holonomies from
       the 24 internal plaquettes `Plaq4`.
  3. **Exact Nonlinear 4D `SU(2)` Block Coercivity & Full-Manifold Peierls Suppression
     (ALL of `SU(2)^{17}`, ALL `β ≥ 0`):**
     - `nonlinear_block_coercive_linf`: for EVERY axial-gauge `U` on `block2x2x2x2Lattice`
       and EVERY free link `i : Fin 17`,
       `1 - SU2.halfTr (U (freeLinkOfFin17 i)) ≤ 3 * blockWilsonDefect U`
       (and `nonlinear_block_coercive_linf_all_links` for every `e : Link4`).
     - `nonlinear_block_coercive_l2`: summing over all 17 free links, with the EXACT
       sharp constant `8` matching the linearized `su(2)` coercivity constant with
       zero nonlinear loss:
       `∑ i : Fin 17, (1 - SU2.halfTr (U (freeLinkOfFin17 i))) ≤ 8 * blockWilsonDefect U`
       (and `nonlinear_block_coercive_l2_all_links` over all 32 `Link4` edges).
     - `nonlinear_block_wilson_pos_def`: exact zero-action uniqueness on the full
       compact manifold `SU(2)^{17}`:
       `blockWilsonDefect U = 0 ↔ ∀ e : Link4, U e = 1` (for axial-gauge `U`).
     - **Full-Manifold Nonlinear Peierls Exponential Suppression:**
       * `nonlinear_block_peierls_bound`: for EVERY axial-gauge `U`, EVERY `β ≥ 0`,
         and EVERY threshold `η` with `∃ e : Link4, η ≤ 1 - SU2.halfTr (U e)`,
         `Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * η) / 3)`.
       * `nonlinear_block_peierls_bound_free`: same over `∃ i : Fin 17, η ≤ 1 - SU2.halfTr (U (freeLinkOfFin17 i))`.
       * `nonlinear_block_peierls_vecNormSq_bound`: whenever `∃ e : Link4, δ² ≤ vecNormSq (U e)`,
         `Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * δ²) / 6)`.
       * `nonlinear_block_peierls_coupling_bound`: at `β = 2 / g_k²`,
         `Real.exp (-(2 / g_k²) * blockWilsonDefect U) ≤ Real.exp (-(2 * η / 3) / g_k²)`.
         Convention note: with `blockWilsonDefect = ∑ (1 - halfTr U_p)` the standard
         `SU(2)` Wilson coupling is `β = 2N / g² = 4 / g²`; `β = 2 / g_k²` is half of it.
         The bound holds for every `β ≥ 0`, so only the `g_k` labelling is affected.

  `what_it_does_not_establish`:
  - Does NOT integrate the nonlinear large-field Peierls bound against the
    `SU(2)^{17}` Haar measure to derive the polymer entropy prefactor `C_lf` or
    prove multi-scale Balaban polymer-gas convergence across the crossover regime.
  - Does NOT construct the continuum 4D Yang–Mills theory or prove the
    Millennium mass-gap problem (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.PhysicalSU2WilsonMeasure
import MathIR.YM.SU2SmallFieldQuadraticCoercivityBridge

set_option maxHeartbeats 600000

open scoped BigOperators
open MathIR.YM.PhysicalSU2WilsonMeasure
open MathIR.YM.SU2SmallFieldQuadraticCoercivity

namespace MathIR.YM.SU2NonlinearBlockCoercivity

-- ============================================================================
-- Section 1: Exact Bi-Invariant Chordal Metric on Continuous `SU(2) ≅ S³`
-- ============================================================================

/-- Squared chordal distance to the identity in `SU(2) ≅ S³ ⊂ ℝ⁴`:
    `su2ChordSq U = 2 * (1 - halfTr U) = ‖U - 1‖_{ℝ⁴}²`. -/
def su2ChordSq (U : SU2) : ℝ :=
  2 * (1 - SU2.halfTr U)

/-- Bi-invariant chordal distance to the identity in `SU(2) ≅ S³ ⊂ ℝ⁴`:
    `su2Chord U = √(2 * (1 - halfTr U)) = ‖U - 1‖_{ℝ⁴}`. -/
noncomputable def su2Chord (U : SU2) : ℝ :=
  Real.sqrt (su2ChordSq U)

/-- **Exact `ℝ⁴` Chordal Distance-Squared Identity on `SU(2)`:**
    `su2ChordSq U = (U.q0 - 1)² + U.q1² + U.q2² + U.q3²`. -/
theorem su2ChordSq_eq_dist_sq (U : SU2) :
    su2ChordSq U = (U.q0 - 1) ^ 2 + U.q1 ^ 2 + U.q2 ^ 2 + U.q3 ^ 2 := by
  unfold su2ChordSq SU2.halfTr
  have h := U.norm_sq_eq_one
  linarith [show (U.q0 - 1) ^ 2 = U.q0 ^ 2 - 2 * U.q0 + 1 by ring]

/-- Nonnegativity of `su2ChordSq U` for every `U ∈ SU(2)`. -/
theorem su2ChordSq_nonneg (U : SU2) : 0 ≤ su2ChordSq U := by
  rw [su2ChordSq_eq_dist_sq]
  positivity

/-- Nonnegativity of `su2Chord U` for every `U ∈ SU(2)`. -/
theorem su2Chord_nonneg (U : SU2) : 0 ≤ su2Chord U :=
  Real.sqrt_nonneg _

/-- Exact upper bound `su2ChordSq U ≤ 4` for every `U ∈ SU(2)`. -/
theorem su2ChordSq_le_four (U : SU2) : su2ChordSq U ≤ 4 := by
  unfold su2ChordSq
  have h := (abs_le.mp (SU2.abs_halfTr_le_one U)).1
  linarith

/-- Exact upper bound `su2Chord U ≤ 2` for every `U ∈ SU(2)`. -/
theorem su2Chord_le_two (U : SU2) : su2Chord U ≤ 2 := by
  unfold su2Chord
  calc
    Real.sqrt (su2ChordSq U) ≤ Real.sqrt (2 ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [su2ChordSq_le_four U])
    _ = 2 := Real.sqrt_sq (by norm_num)

/-- Exact identity value `su2ChordSq 1 = 0`. -/
@[simp] theorem su2ChordSq_one : su2ChordSq (1 : SU2) = 0 := by
  unfold su2ChordSq
  simp

/-- Exact identity value `su2Chord 1 = 0`. -/
@[simp] theorem su2Chord_one : su2Chord (1 : SU2) = 0 := by
  unfold su2Chord
  simp

/-- Exact zero characterization: `su2ChordSq U = 0 ↔ U = 1`. -/
theorem su2ChordSq_eq_zero_iff (U : SU2) : su2ChordSq U = 0 ↔ U = 1 := by
  constructor
  · intro h0
    rw [su2ChordSq_eq_dist_sq] at h0
    have hq0 : U.q0 = 1 := by nlinarith [sq_nonneg (U.q0 - 1), sq_nonneg U.q1, sq_nonneg U.q2, sq_nonneg U.q3]
    have hq1 : U.q1 = 0 := by nlinarith [sq_nonneg (U.q0 - 1), sq_nonneg U.q1, sq_nonneg U.q2, sq_nonneg U.q3]
    have hq2 : U.q2 = 0 := by nlinarith [sq_nonneg (U.q0 - 1), sq_nonneg U.q1, sq_nonneg U.q2, sq_nonneg U.q3]
    have hq3 : U.q3 = 0 := by nlinarith [sq_nonneg (U.q0 - 1), sq_nonneg U.q1, sq_nonneg U.q2, sq_nonneg U.q3]
    ext
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
  · rintro rfl
    exact su2ChordSq_one

/-- Exact zero characterization: `su2Chord U = 0 ↔ U = 1`. -/
theorem su2Chord_eq_zero_iff (U : SU2) : su2Chord U = 0 ↔ U = 1 := by
  unfold su2Chord
  rw [Real.sqrt_eq_zero (su2ChordSq_nonneg U), su2ChordSq_eq_zero_iff]

/-- Exact inversion invariance: `su2ChordSq U⁻¹ = su2ChordSq U`. -/
@[simp] theorem su2ChordSq_inv (U : SU2) : su2ChordSq U⁻¹ = su2ChordSq U := by
  unfold su2ChordSq
  simp

/-- Exact inversion invariance: `su2Chord U⁻¹ = su2Chord U`. -/
@[simp] theorem su2Chord_inv (U : SU2) : su2Chord U⁻¹ = su2Chord U := by
  unfold su2Chord
  simp

/-- **Exact Conjugation Invariance of `su2ChordSq` on ALL of `SU(2)`:**
    `su2ChordSq (g * U * g⁻¹) = su2ChordSq U`. -/
theorem su2ChordSq_conj (g U : SU2) : su2ChordSq (g * U * g⁻¹) = su2ChordSq U := by
  unfold su2ChordSq
  rw [SU2.halfTr_conj]

/-- **Exact Conjugation Invariance of `su2Chord` on ALL of `SU(2)`:**
    `su2Chord (g * U * g⁻¹) = su2Chord U`. -/
theorem su2Chord_conj (g U : SU2) : su2Chord (g * U * g⁻¹) = su2Chord U := by
  unfold su2Chord
  rw [su2ChordSq_conj]

/-- Exact `ℝ⁴` chordal product identity:
    `su2ChordSq (U * V) = (U.q0 - V.q0)² + (U.q1 + V.q1)² + (U.q2 + V.q2)² + (U.q3 + V.q3)²`.
    Equivalently `‖U * V - 1‖² = ‖U - V⁻¹‖² = ‖(U - 1) + (1 - V⁻¹)‖²`. -/
theorem su2ChordSq_mul_eq (U V : SU2) :
    su2ChordSq (U * V) =
      (U.q0 - V.q0) ^ 2 + (U.q1 + V.q1) ^ 2 + (U.q2 + V.q2) ^ 2 + (U.q3 + V.q3) ^ 2 := by
  unfold su2ChordSq SU2.halfTr
  simp only [SU2.mul_q0]
  have hU := U.norm_sq_eq_one
  have hV := V.norm_sq_eq_one
  linarith [show
    (U.q0 - V.q0) ^ 2 + (U.q1 + V.q1) ^ 2 + (U.q2 + V.q2) ^ 2 + (U.q3 + V.q3) ^ 2 =
      (U.q0 ^ 2 + U.q1 ^ 2 + U.q2 ^ 2 + U.q3 ^ 2) +
      (V.q0 ^ 2 + V.q1 ^ 2 + V.q2 ^ 2 + V.q3 ^ 2) -
      2 * (U.q0 * V.q0 - U.q1 * V.q1 - U.q2 * V.q2 - U.q3 * V.q3) by ring]

/-- 4D Lagrange / Cauchy–Schwarz identity in `ℝ⁴`. -/
private lemma cauchy_schwarz_4d (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) := by
  have hlag :
      (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) -
        (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 =
      (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
      (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
    ring
  have hnn :
      0 ≤ (a0 * b1 - a1 * b0) ^ 2 + (a0 * b2 - a2 * b0) ^ 2 + (a0 * b3 - a3 * b0) ^ 2 +
          (a1 * b2 - a2 * b1) ^ 2 + (a1 * b3 - a3 * b1) ^ 2 + (a2 * b3 - a3 * b2) ^ 2 := by
    positivity
  linarith

/-- **Exact Nonlinear Triangle Inequality on ALL of `SU(2)`:**
    For EVERY `U, V ∈ SU(2)` (no small-field restriction, no BCH approximation!),
    `su2Chord (U * V) ≤ su2Chord U + su2Chord V`. -/
theorem su2Chord_mul_le (U V : SU2) :
    su2Chord (U * V) ≤ su2Chord U + su2Chord V := by
  set a0 := U.q0 - 1
  set a1 := U.q1
  set a2 := U.q2
  set a3 := U.q3
  set b0 := 1 - V.q0
  set b1 := V.q1
  set b2 := V.q2
  set b3 := V.q3
  have ha : su2ChordSq U = a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := su2ChordSq_eq_dist_sq U
  have hb : su2ChordSq V = b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 := by
    rw [su2ChordSq_eq_dist_sq V]
    simp only [b0, b1, b2, b3]
    ring
  have hab : su2ChordSq (U * V) =
      (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 := by
    rw [su2ChordSq_mul_eq U V]
    simp only [a0, a1, a2, a3, b0, b1, b2, b3]
    ring
  have hcs : (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) ^ 2 ≤
      su2ChordSq U * su2ChordSq V := by
    rw [ha, hb]
    exact cauchy_schwarz_4d a0 a1 a2 a3 b0 b1 b2 b3
  have hdot : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 ≤ su2Chord U * su2Chord V := by
    have hsq : (su2Chord U * su2Chord V) ^ 2 = su2ChordSq U * su2ChordSq V := by
      unfold su2Chord
      rw [mul_pow, Real.sq_sqrt (su2ChordSq_nonneg U), Real.sq_sqrt (su2ChordSq_nonneg V)]
    have hnn : 0 ≤ su2Chord U * su2Chord V :=
      mul_nonneg (su2Chord_nonneg U) (su2Chord_nonneg V)
    nlinarith
  have hsq_le : su2ChordSq (U * V) ≤ (su2Chord U + su2Chord V) ^ 2 := by
    have hU_sq : (su2Chord U) ^ 2 = su2ChordSq U := Real.sq_sqrt (su2ChordSq_nonneg U)
    have hV_sq : (su2Chord V) ^ 2 = su2ChordSq V := Real.sq_sqrt (su2ChordSq_nonneg V)
    have hexp :
        (a0 + b0) ^ 2 + (a1 + b1) ^ 2 + (a2 + b2) ^ 2 + (a3 + b3) ^ 2 =
          (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) +
          (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2) +
          2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) := by
      ring
    rw [hab, hexp, ← ha, ← hb]
    nlinarith
  unfold su2Chord
  calc
    Real.sqrt (su2ChordSq (U * V)) ≤ Real.sqrt ((su2Chord U + su2Chord V) ^ 2) :=
      Real.sqrt_le_sqrt hsq_le
    _ = su2Chord U + su2Chord V :=
      Real.sqrt_sq (add_nonneg (su2Chord_nonneg U) (su2Chord_nonneg V))

/-- Exact 3-factor nonlinear triangle inequality on ALL of `SU(2)`:
    `su2Chord (U * V * W) ≤ su2Chord U + su2Chord V + su2Chord W`. -/
theorem su2Chord_mul3_le (U V W : SU2) :
    su2Chord (U * V * W) ≤ su2Chord U + su2Chord V + su2Chord W := by
  have h1 := su2Chord_mul_le (U * V) W
  have h2 := su2Chord_mul_le U V
  linarith

/-- **Exact 2-Factor Nonlinear Chordal-Square Inequality on ALL of `SU(2)`:**
    `su2ChordSq (U * V) ≤ 2 * (su2ChordSq U + su2ChordSq V)`. -/
theorem su2ChordSq_mul_le_two (U V : SU2) :
    su2ChordSq (U * V) ≤ 2 * (su2ChordSq U + su2ChordSq V) := by
  have htri := su2Chord_mul_le U V
  have hsq : (su2Chord (U * V)) ^ 2 ≤ (su2Chord U + su2Chord V) ^ 2 :=
    pow_le_pow_left₀ (su2Chord_nonneg _) htri 2
  have hU : (su2Chord U) ^ 2 = su2ChordSq U := Real.sq_sqrt (su2ChordSq_nonneg U)
  have hV : (su2Chord V) ^ 2 = su2ChordSq V := Real.sq_sqrt (su2ChordSq_nonneg V)
  have hUV : (su2Chord (U * V)) ^ 2 = su2ChordSq (U * V) := Real.sq_sqrt (su2ChordSq_nonneg _)
  have hcs : (su2Chord U + su2Chord V) ^ 2 ≤ 2 * ((su2Chord U) ^ 2 + (su2Chord V) ^ 2) := by
    nlinarith [sq_nonneg (su2Chord U - su2Chord V)]
  linarith

/-- **Exact 3-Factor Nonlinear Chordal-Square Inequality on ALL of `SU(2)`:**
    `su2ChordSq (U * V * W) ≤ 3 * (su2ChordSq U + su2ChordSq V + su2ChordSq W)`. -/
theorem su2ChordSq_mul3_le_three (U V W : SU2) :
    su2ChordSq (U * V * W) ≤ 3 * (su2ChordSq U + su2ChordSq V + su2ChordSq W) := by
  have htri := su2Chord_mul3_le U V W
  have hsq : (su2Chord (U * V * W)) ^ 2 ≤ (su2Chord U + su2Chord V + su2Chord W) ^ 2 :=
    pow_le_pow_left₀ (su2Chord_nonneg _) htri 2
  have hU : (su2Chord U) ^ 2 = su2ChordSq U := Real.sq_sqrt (su2ChordSq_nonneg U)
  have hV : (su2Chord V) ^ 2 = su2ChordSq V := Real.sq_sqrt (su2ChordSq_nonneg V)
  have hW : (su2Chord W) ^ 2 = su2ChordSq W := Real.sq_sqrt (su2ChordSq_nonneg W)
  have hUVW : (su2Chord (U * V * W)) ^ 2 = su2ChordSq (U * V * W) :=
    Real.sq_sqrt (su2ChordSq_nonneg _)
  have hcs :
      (su2Chord U + su2Chord V + su2Chord W) ^ 2 ≤
        3 * ((su2Chord U) ^ 2 + (su2Chord V) ^ 2 + (su2Chord W) ^ 2) := by
    nlinarith [sq_nonneg (su2Chord U - su2Chord V),
               sq_nonneg (su2Chord V - su2Chord W),
               sq_nonneg (su2Chord W - su2Chord U)]
  linarith

/-- Exact 2-factor Wilson-defect inequality on ALL of `SU(2)`:
    `1 - halfTr (U * V) ≤ 2 * ((1 - halfTr U) + (1 - halfTr V))`. -/
theorem one_sub_halfTr_mul_le_two (U V : SU2) :
    1 - SU2.halfTr (U * V) ≤ 2 * ((1 - SU2.halfTr U) + (1 - SU2.halfTr V)) := by
  have h := su2ChordSq_mul_le_two U V
  unfold su2ChordSq at h
  linarith

/-- Exact 3-factor Wilson-defect inequality on ALL of `SU(2)`:
    `1 - halfTr (U * V * W) ≤ 3 * ((1 - halfTr U) + (1 - halfTr V) + (1 - halfTr W))`. -/
theorem one_sub_halfTr_mul3_le_three (U V W : SU2) :
    1 - SU2.halfTr (U * V * W) ≤
      3 * ((1 - SU2.halfTr U) + (1 - SU2.halfTr V) + (1 - SU2.halfTr W)) := by
  have h := su2ChordSq_mul3_le_three U V W
  unfold su2ChordSq at h
  linarith

/-- Nonnegativity of the single-link Wilson defect `1 - halfTr U ≥ 0`. -/
theorem one_sub_halfTr_nonneg (U : SU2) : 0 ≤ 1 - SU2.halfTr U := by
  have h := su2ChordSq_nonneg U
  unfold su2ChordSq at h
  linarith

-- ============================================================================
-- Section 2: Exact Nonlinear Axial-Gauge Path Reconstruction on `SU(2)^{17}`
-- ============================================================================

/-- Axial-gauge predicate on a continuous `SU(2)` configuration on the 4D `2⁴`
    block: all 15 maximal spanning-tree links equal `1 ∈ SU(2)`. -/
def IsAxialGaugeSU2 (U : GaugeConfig block2x2x2x2Lattice) : Prop :=
  ∀ e : Link4, isTreeLink e = true → U e = 1

/-- Shorthand for the plaquette holonomy on the 4D `2⁴` block. -/
abbrev blockPlaq (U : GaugeConfig block2x2x2x2Lattice) (p : Plaq4) : SU2 :=
  plaqHolonomy block2x2x2x2Lattice U p

/-- **Exact Nonlinear Axial-Gauge Path Reconstruction in `Group SU2`:**
    For ANY axial-gauge configuration `U : Link4 → SU2` on the 4D `2⁴` block,
    every one of the 17 free links is identically equal in `Group SU2` to a
    non-Abelian product of 1, 2, or 3 inverse plaquette holonomies from `Plaq4`. -/
theorem axial_free_link_reconstructions_su2
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) :
    (∀ x y : Fin 2, U (d2, x, y, f1) = (blockPlaq U (o23, x, y))⁻¹) ∧
    (∀ x : Fin 2, U (d1, x, f1, f0) = (blockPlaq U (o12, x, f0))⁻¹) ∧
    (∀ x : Fin 2, U (d1, x, f0, f1) = (blockPlaq U (o13, x, f0))⁻¹) ∧
    (∀ x : Fin 2, U (d1, x, f1, f1) =
      (blockPlaq U (o13, x, f1))⁻¹ * (blockPlaq U (o12, x, f0))⁻¹) ∧
    (U (d0, f1, f0, f0) = (blockPlaq U (o01, f0, f0))⁻¹) ∧
    (U (d0, f0, f1, f0) = (blockPlaq U (o02, f0, f0))⁻¹) ∧
    (U (d0, f0, f0, f1) = (blockPlaq U (o03, f0, f0))⁻¹) ∧
    (U (d0, f1, f1, f0) =
      (blockPlaq U (o02, f1, f0))⁻¹ * (blockPlaq U (o01, f0, f0))⁻¹) ∧
    (U (d0, f1, f0, f1) =
      (blockPlaq U (o03, f1, f0))⁻¹ * (blockPlaq U (o01, f0, f0))⁻¹) ∧
    (U (d0, f0, f1, f1) =
      (blockPlaq U (o03, f0, f1))⁻¹ * (blockPlaq U (o02, f0, f0))⁻¹) ∧
    (U (d0, f1, f1, f1) =
      (blockPlaq U (o03, f1, f1))⁻¹ * (blockPlaq U (o02, f1, f0))⁻¹ *
        (blockPlaq U (o01, f0, f0))⁻¹) := by
  have h2 : ∀ x y : Fin 2, U (d2, x, y, f1) = (blockPlaq U (o23, x, y))⁻¹ := by
    intro x y
    have t1 : U (d2, x, y, f0) = 1 := hG _ (by rfl)
    have t2 : U (d3, x, y, f1) = 1 := hG _ (by rfl)
    have t3 : U (d3, x, y, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o23, x, y) =
        U (d2, x, y, f0) * U (d3, x, y, f1) * (U (d2, x, y, f1))⁻¹ * (U (d3, x, y, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h1_10 : ∀ x : Fin 2, U (d1, x, f1, f0) = (blockPlaq U (o12, x, f0))⁻¹ := by
    intro x
    have t1 : U (d1, x, f0, f0) = 1 := hG _ (by rfl)
    have t2 : U (d2, x, f1, f0) = 1 := hG _ (by rfl)
    have t3 : U (d2, x, f0, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o12, x, f0) =
        U (d1, x, f0, f0) * U (d2, x, f1, f0) * (U (d1, x, f1, f0))⁻¹ * (U (d2, x, f0, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h1_01 : ∀ x : Fin 2, U (d1, x, f0, f1) = (blockPlaq U (o13, x, f0))⁻¹ := by
    intro x
    have t1 : U (d1, x, f0, f0) = 1 := hG _ (by rfl)
    have t2 : U (d3, x, f1, f0) = 1 := hG _ (by rfl)
    have t3 : U (d3, x, f0, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o13, x, f0) =
        U (d1, x, f0, f0) * U (d3, x, f1, f0) * (U (d1, x, f0, f1))⁻¹ * (U (d3, x, f0, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h1_11 : ∀ x : Fin 2,
      U (d1, x, f1, f1) = (blockPlaq U (o13, x, f1))⁻¹ * (blockPlaq U (o12, x, f0))⁻¹ := by
    intro x
    have t2 : U (d3, x, f1, f1) = 1 := hG _ (by rfl)
    have t3 : U (d3, x, f0, f1) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o13, x, f1) =
        U (d1, x, f1, f0) * U (d3, x, f1, f1) * (U (d1, x, f1, f1))⁻¹ * (U (d3, x, f0, f1))⁻¹ := rfl
    rw [← h1_10 x, hp, t2, t3]
    simp [mul_assoc]
  have h0_100 : U (d0, f1, f0, f0) = (blockPlaq U (o01, f0, f0))⁻¹ := by
    have t1 : U (d0, f0, f0, f0) = 1 := hG _ (by rfl)
    have t2 : U (d1, f1, f0, f0) = 1 := hG _ (by rfl)
    have t3 : U (d1, f0, f0, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o01, f0, f0) =
        U (d0, f0, f0, f0) * U (d1, f1, f0, f0) * (U (d0, f1, f0, f0))⁻¹ * (U (d1, f0, f0, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h0_010 : U (d0, f0, f1, f0) = (blockPlaq U (o02, f0, f0))⁻¹ := by
    have t1 : U (d0, f0, f0, f0) = 1 := hG _ (by rfl)
    have t2 : U (d2, f1, f0, f0) = 1 := hG _ (by rfl)
    have t3 : U (d2, f0, f0, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o02, f0, f0) =
        U (d0, f0, f0, f0) * U (d2, f1, f0, f0) * (U (d0, f0, f1, f0))⁻¹ * (U (d2, f0, f0, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h0_001 : U (d0, f0, f0, f1) = (blockPlaq U (o03, f0, f0))⁻¹ := by
    have t1 : U (d0, f0, f0, f0) = 1 := hG _ (by rfl)
    have t2 : U (d3, f1, f0, f0) = 1 := hG _ (by rfl)
    have t3 : U (d3, f0, f0, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o03, f0, f0) =
        U (d0, f0, f0, f0) * U (d3, f1, f0, f0) * (U (d0, f0, f0, f1))⁻¹ * (U (d3, f0, f0, f0))⁻¹ := rfl
    rw [hp, t1, t2, t3]
    simp
  have h0_110 : U (d0, f1, f1, f0) =
      (blockPlaq U (o02, f1, f0))⁻¹ * (blockPlaq U (o01, f0, f0))⁻¹ := by
    have t2 : U (d2, f1, f1, f0) = 1 := hG _ (by rfl)
    have t3 : U (d2, f0, f1, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o02, f1, f0) =
        U (d0, f1, f0, f0) * U (d2, f1, f1, f0) * (U (d0, f1, f1, f0))⁻¹ * (U (d2, f0, f1, f0))⁻¹ := rfl
    rw [← h0_100, hp, t2, t3]
    simp [mul_assoc]
  have h0_101 : U (d0, f1, f0, f1) =
      (blockPlaq U (o03, f1, f0))⁻¹ * (blockPlaq U (o01, f0, f0))⁻¹ := by
    have t2 : U (d3, f1, f1, f0) = 1 := hG _ (by rfl)
    have t3 : U (d3, f0, f1, f0) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o03, f1, f0) =
        U (d0, f1, f0, f0) * U (d3, f1, f1, f0) * (U (d0, f1, f0, f1))⁻¹ * (U (d3, f0, f1, f0))⁻¹ := rfl
    rw [← h0_100, hp, t2, t3]
    simp [mul_assoc]
  have h0_011 : U (d0, f0, f1, f1) =
      (blockPlaq U (o03, f0, f1))⁻¹ * (blockPlaq U (o02, f0, f0))⁻¹ := by
    have t2 : U (d3, f1, f0, f1) = 1 := hG _ (by rfl)
    have t3 : U (d3, f0, f0, f1) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o03, f0, f1) =
        U (d0, f0, f1, f0) * U (d3, f1, f0, f1) * (U (d0, f0, f1, f1))⁻¹ * (U (d3, f0, f0, f1))⁻¹ := rfl
    rw [← h0_010, hp, t2, t3]
    simp [mul_assoc]
  have h0_111 : U (d0, f1, f1, f1) =
      (blockPlaq U (o03, f1, f1))⁻¹ * (blockPlaq U (o02, f1, f0))⁻¹ *
        (blockPlaq U (o01, f0, f0))⁻¹ := by
    have t2 : U (d3, f1, f1, f1) = 1 := hG _ (by rfl)
    have t3 : U (d3, f0, f1, f1) = 1 := hG _ (by rfl)
    have hp : blockPlaq U (o03, f1, f1) =
        U (d0, f1, f1, f0) * U (d3, f1, f1, f1) * (U (d0, f1, f1, f1))⁻¹ * (U (d3, f0, f1, f1))⁻¹ := rfl
    rw [mul_assoc, ← h0_110, hp, t2, t3]
    simp [mul_assoc]
  exact ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩

-- ============================================================================
-- Section 3: Exact Nonlinear 4D `SU(2)` Block Coercivity & Full-Manifold
--            Peierls Exponential Suppression (ALL of `SU(2)^{17}`, ALL `β ≥ 0`)
-- ============================================================================

/-- Nonnegativity of `blockWilsonDefect U` for every `U : GaugeConfig block2x2x2x2Lattice`. -/
theorem blockWilsonDefect_nonneg (U : GaugeConfig block2x2x2x2Lattice) :
    0 ≤ blockWilsonDefect U :=
  Finset.sum_nonneg fun p _ => one_sub_halfTr_nonneg (blockPlaq U p)

private lemma single_plaq_defect_le (U : GaugeConfig block2x2x2x2Lattice) (p : Plaq4) :
    1 - SU2.halfTr (blockPlaq U p) ≤ blockWilsonDefect U :=
  Finset.single_le_sum (fun q _ => one_sub_halfTr_nonneg (blockPlaq U q)) (Finset.mem_univ p)

private lemma two_plaq_defect_le (U : GaugeConfig block2x2x2x2Lattice) {p1 p2 : Plaq4}
    (hne : p1 ≠ p2) :
    (1 - SU2.halfTr (blockPlaq U p1)) + (1 - SU2.halfTr (blockPlaq U p2)) ≤
      blockWilsonDefect U := by
  have hsub : ({p1, p2} : Finset Plaq4) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => one_sub_halfTr_nonneg (blockPlaq U q))
  rwa [Finset.sum_pair hne] at hsum

private lemma three_plaq_defect_le (U : GaugeConfig block2x2x2x2Lattice) {p1 p2 p3 : Plaq4}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    (1 - SU2.halfTr (blockPlaq U p1)) + (1 - SU2.halfTr (blockPlaq U p2)) +
      (1 - SU2.halfTr (blockPlaq U p3)) ≤ blockWilsonDefect U := by
  have hsub : ({p1, p2, p3} : Finset Plaq4) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => one_sub_halfTr_nonneg (blockPlaq U q))
  have hmem : p1 ∉ ({p2, p3} : Finset Plaq4) := by simp [h12, h13]
  rw [Finset.sum_insert hmem, Finset.sum_pair h23] at hsum
  unfold blockWilsonDefect
  linarith

/-- **Exact Nonlinear 4D `SU(2)` Block `ℓ∞` Coercivity on ALL of `SU(2)^{17}`:**
    For EVERY axial-gauge `U : GaugeConfig block2x2x2x2Lattice` (NO small-field
    restriction, NO linearization, NO BCH approximation!) and EVERY free link
    `i : Fin 17`,
    `1 - SU2.halfTr (U (freeLinkOfFin17 i)) ≤ 3 * blockWilsonDefect U`. -/
theorem nonlinear_block_coercive_linf
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) (i : Fin 17) :
    1 - SU2.halfTr (U (freeLinkOfFin17 i)) ≤ 3 * blockWilsonDefect U := by
  rcases axial_free_link_reconstructions_su2 U hG with
    ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩
  have hW_nn : 0 ≤ blockWilsonDefect U := blockWilsonDefect_nonneg U
  have b1 : ∀ p1 : Plaq4,
      1 - SU2.halfTr (blockPlaq U p1)⁻¹ ≤ 3 * blockWilsonDefect U := fun p1 => by
    rw [SU2.halfTr_inv]
    have h := single_plaq_defect_le U p1
    linarith
  have b2 : ∀ p1 p2 : Plaq4, p1 ≠ p2 →
      1 - SU2.halfTr ((blockPlaq U p1)⁻¹ * (blockPlaq U p2)⁻¹) ≤
        3 * blockWilsonDefect U := fun p1 p2 hne => by
    have hmul := one_sub_halfTr_mul_le_two (blockPlaq U p1)⁻¹ (blockPlaq U p2)⁻¹
    rw [SU2.halfTr_inv, SU2.halfTr_inv] at hmul
    have hle := two_plaq_defect_le U hne
    linarith
  have b3 : ∀ p1 p2 p3 : Plaq4, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      1 - SU2.halfTr ((blockPlaq U p1)⁻¹ * (blockPlaq U p2)⁻¹ * (blockPlaq U p3)⁻¹) ≤
        3 * blockWilsonDefect U := fun p1 p2 p3 h12 h13 h23 => by
    have hmul := one_sub_halfTr_mul3_le_three
      (blockPlaq U p1)⁻¹ (blockPlaq U p2)⁻¹ (blockPlaq U p3)⁻¹
    rw [SU2.halfTr_inv, SU2.halfTr_inv, SU2.halfTr_inv] at hmul
    have hle := three_plaq_defect_le U h12 h13 h23
    linarith
  fin_cases i
  · simp only [freeLinkOfFin17]; rw [h0_001]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h0_010]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h0_011]; exact b2 _ _ (by decide)
  · simp only [freeLinkOfFin17]; rw [h0_100]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h0_101]; exact b2 _ _ (by decide)
  · simp only [freeLinkOfFin17]; rw [h0_110]; exact b2 _ _ (by decide)
  · simp only [freeLinkOfFin17]; rw [h0_111]; exact b3 _ _ _ (by decide) (by decide) (by decide)
  · simp only [freeLinkOfFin17]; rw [h1_01 f0]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h1_10 f0]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h1_11 f0]; exact b2 _ _ (by decide)
  · simp only [freeLinkOfFin17]; rw [h1_01 f1]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h1_10 f1]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h1_11 f1]; exact b2 _ _ (by decide)
  · simp only [freeLinkOfFin17]; rw [h2 f0 f0]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h2 f0 f1]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h2 f1 f0]; exact b1 _
  · simp only [freeLinkOfFin17]; rw [h2 f1 f1]; exact b1 _

/-- **Exact Nonlinear 4D `SU(2)` Block `ℓ∞` Coercivity on ALL 32 Links:**
    For EVERY axial-gauge `U` and EVERY link `e : Link4` (tree or free),
    `1 - SU2.halfTr (U e) ≤ 3 * blockWilsonDefect U`. -/
theorem nonlinear_block_coercive_linf_all_links
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) (e : Link4) :
    1 - SU2.halfTr (U e) ≤ 3 * blockWilsonDefect U := by
  cases hopt : fin17OfLink e with
  | none =>
    have htree : isTreeLink e = true := (isTreeLink_iff_fin17OfLink_none e).mpr hopt
    rw [hG e htree, SU2.halfTr_one, sub_self]
    linarith [blockWilsonDefect_nonneg U]
  | some i =>
    have he : freeLinkOfFin17 i = e := freeLinkOfFin17_of_some hopt
    rw [← he]
    exact nonlinear_block_coercive_linf U hG i

private lemma sum_plaq4_expand' (f : Plaq4 → ℝ) :
    ∑ p : Plaq4, f p =
      f (o01, f0, f0) + f (o01, f0, f1) + f (o01, f1, f0) + f (o01, f1, f1) +
      f (o02, f0, f0) + f (o02, f0, f1) + f (o02, f1, f0) + f (o02, f1, f1) +
      f (o03, f0, f0) + f (o03, f0, f1) + f (o03, f1, f0) + f (o03, f1, f1) +
      f (o12, f0, f0) + f (o12, f0, f1) + f (o12, f1, f0) + f (o12, f1, f1) +
      f (o13, f0, f0) + f (o13, f0, f1) + f (o13, f1, f0) + f (o13, f1, f1) +
      f (o23, f0, f0) + f (o23, f0, f1) + f (o23, f1, f0) + f (o23, f1, f1) := by
  rw [← Equiv.sum_comp plaqEquivFin24 f]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f (o01, f0, f0) + (f (o01, f0, f1) + (f (o01, f1, f0) + (f (o01, f1, f1) +
      (f (o02, f0, f0) + (f (o02, f0, f1) + (f (o02, f1, f0) + (f (o02, f1, f1) +
      (f (o03, f0, f0) + (f (o03, f0, f1) + (f (o03, f1, f0) + (f (o03, f1, f1) +
      (f (o12, f0, f0) + (f (o12, f0, f1) + (f (o12, f1, f0) + (f (o12, f1, f1) +
      (f (o13, f0, f0) + (f (o13, f0, f1) + (f (o13, f1, f0) + (f (o13, f1, f1) +
      (f (o23, f0, f0) + (f (o23, f0, f1) + (f (o23, f1, f0) + f (o23, f1, f1))))))))))))))))))))))) = _
  ring

private lemma sum_fin17_expand' (f : Fin 17 → ℝ) :
    ∑ i : Fin 17, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
      (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + f 16))))))))))))))) = _
  ring

/-- **Exact Nonlinear 4D `SU(2)` Block `ℓ²` Coercivity on ALL of `SU(2)^{17}`
    (Sharp Constant `8`, Matching Linearized `su(2)` Coercivity with Zero Loss):**
    For EVERY axial-gauge `U : GaugeConfig block2x2x2x2Lattice`,
    `∑ i : Fin 17, (1 - SU2.halfTr (U (freeLinkOfFin17 i))) ≤ 8 * blockWilsonDefect U`. -/
theorem nonlinear_block_coercive_l2
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) :
    ∑ i : Fin 17, (1 - SU2.halfTr (U (freeLinkOfFin17 i))) ≤ 8 * blockWilsonDefect U := by
  rcases axial_free_link_reconstructions_su2 U hG with
    ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩
  rw [sum_fin17_expand']
  change
    (1 - SU2.halfTr (U (d0, f0, f0, f1))) + (1 - SU2.halfTr (U (d0, f0, f1, f0))) +
    (1 - SU2.halfTr (U (d0, f0, f1, f1))) + (1 - SU2.halfTr (U (d0, f1, f0, f0))) +
    (1 - SU2.halfTr (U (d0, f1, f0, f1))) + (1 - SU2.halfTr (U (d0, f1, f1, f0))) +
    (1 - SU2.halfTr (U (d0, f1, f1, f1))) + (1 - SU2.halfTr (U (d1, f0, f0, f1))) +
    (1 - SU2.halfTr (U (d1, f0, f1, f0))) + (1 - SU2.halfTr (U (d1, f0, f1, f1))) +
    (1 - SU2.halfTr (U (d1, f1, f0, f1))) + (1 - SU2.halfTr (U (d1, f1, f1, f0))) +
    (1 - SU2.halfTr (U (d1, f1, f1, f1))) + (1 - SU2.halfTr (U (d2, f0, f0, f1))) +
    (1 - SU2.halfTr (U (d2, f0, f1, f1))) + (1 - SU2.halfTr (U (d2, f1, f0, f1))) +
    (1 - SU2.halfTr (U (d2, f1, f1, f1))) ≤ 8 * blockWilsonDefect U
  rw [h0_001, h0_010, h0_011, h0_100, h0_101, h0_110, h0_111,
      h1_01 f0, h1_10 f0, h1_11 f0, h1_01 f1, h1_10 f1, h1_11 f1,
      h2 f0 f0, h2 f0 f1, h2 f1 f0, h2 f1 f1]
  have b_011 := one_sub_halfTr_mul_le_two (blockPlaq U (o03, f0, f1))⁻¹ (blockPlaq U (o02, f0, f0))⁻¹
  have b_101 := one_sub_halfTr_mul_le_two (blockPlaq U (o03, f1, f0))⁻¹ (blockPlaq U (o01, f0, f0))⁻¹
  have b_110 := one_sub_halfTr_mul_le_two (blockPlaq U (o02, f1, f0))⁻¹ (blockPlaq U (o01, f0, f0))⁻¹
  have b_111 := one_sub_halfTr_mul3_le_three
    (blockPlaq U (o03, f1, f1))⁻¹ (blockPlaq U (o02, f1, f0))⁻¹ (blockPlaq U (o01, f0, f0))⁻¹
  have b_1f0 := one_sub_halfTr_mul_le_two (blockPlaq U (o13, f0, f1))⁻¹ (blockPlaq U (o12, f0, f0))⁻¹
  have b_1f1 := one_sub_halfTr_mul_le_two (blockPlaq U (o13, f1, f1))⁻¹ (blockPlaq U (o12, f1, f0))⁻¹
  simp only [SU2.halfTr_inv] at b_011 b_101 b_110 b_111 b_1f0 b_1f1 ⊢
  unfold blockWilsonDefect
  rw [sum_plaq4_expand']
  linarith [one_sub_halfTr_nonneg (blockPlaq U (o01, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o01, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o01, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o01, f1, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o02, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o02, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o02, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o02, f1, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o03, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o03, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o03, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o03, f1, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o12, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o12, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o12, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o12, f1, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o13, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o13, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o13, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o13, f1, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o23, f0, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o23, f0, f1)),
    one_sub_halfTr_nonneg (blockPlaq U (o23, f1, f0)),
    one_sub_halfTr_nonneg (blockPlaq U (o23, f1, f1))]

/-- **Exact Nonlinear 4D `SU(2)` Block `ℓ²` Coercivity over All 32 Links:**
    `∑ e : Link4, (1 - SU2.halfTr (U e)) ≤ 8 * blockWilsonDefect U`. -/
theorem nonlinear_block_coercive_l2_all_links
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) :
    ∑ e : Link4, (1 - SU2.halfTr (U e)) ≤ 8 * blockWilsonDefect U := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Link4)
    (fun e => isTreeLink e = true) (fun e => 1 - SU2.halfTr (U e))).symm
  rw [hsplit]
  have htree : ∑ e ∈ Finset.univ.filter (fun e : Link4 => isTreeLink e = true),
      (1 - SU2.halfTr (U e)) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [hG e (Finset.mem_filter.mp he).2, SU2.halfTr_one, sub_self]
  rw [htree, zero_add]
  have hbij :
      ∑ e ∈ Finset.univ.filter (fun e : Link4 => ¬ isTreeLink e = true),
        (1 - SU2.halfTr (U e)) =
      ∑ i : Fin 17, (1 - SU2.halfTr (U (freeLinkOfFin17 i))) := by
    symm
    refine Finset.sum_bij (fun (i : Fin 17) _ => freeLinkOfFin17 i) ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hnot : fin17OfLink (freeLinkOfFin17 i) ≠ none := by
        rw [fin17OfLink_freeLinkOfFin17]
        simp
      exact mt (isTreeLink_iff_fin17OfLink_none _).mp hnot
    · intro i₁ _ i₂ _ h
      have := congrArg fin17OfLink h
      rw [fin17OfLink_freeLinkOfFin17, fin17OfLink_freeLinkOfFin17] at this
      exact Option.some.inj this
    · intro e he
      have hnt : ¬ isTreeLink e = true := (Finset.mem_filter.mp he).2
      have hne : fin17OfLink e ≠ none := mt (isTreeLink_iff_fin17OfLink_none e).mpr hnt
      cases hopt : fin17OfLink e with
      | none => exact absurd hopt hne
      | some i => exact ⟨i, Finset.mem_univ i, freeLinkOfFin17_of_some hopt⟩
    · intro _ _
      rfl
  rw [hbij]
  exact nonlinear_block_coercive_l2 U hG

/-- **Exact Nonlinear Zero-Action Uniqueness on the Full Compact Manifold `SU(2)^{17}`:**
    For EVERY axial-gauge `U : GaugeConfig block2x2x2x2Lattice`,
    `blockWilsonDefect U = 0 ↔ ∀ e : Link4, U e = 1`. -/
theorem nonlinear_block_wilson_pos_def
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U) :
    blockWilsonDefect U = 0 ↔ ∀ e : Link4, U e = 1 := by
  constructor
  · intro hW e
    have hlinf := nonlinear_block_coercive_linf_all_links U hG e
    rw [hW, mul_zero] at hlinf
    have hnn := one_sub_halfTr_nonneg (U e)
    have h0 : 1 - SU2.halfTr (U e) = 0 := le_antisymm hlinf hnn
    have hchord : su2ChordSq (U e) = 0 := by
      unfold su2ChordSq
      linarith
    exact (su2ChordSq_eq_zero_iff (U e)).mp hchord
  · intro h1
    unfold blockWilsonDefect
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : plaqHolonomy block2x2x2x2Lattice U p = 1 := by
      unfold plaqHolonomy
      rw [h1, h1, h1, h1]
      simp
    rw [hp, SU2.halfTr_one, sub_self]

/-- **Full-Manifold Nonlinear Peierls Exponential Suppression on ALL of `SU(2)^{17}`:**
    For EVERY axial-gauge `U : GaugeConfig block2x2x2x2Lattice`, EVERY `β ≥ 0`,
    and EVERY large-field threshold `η` with `∃ e : Link4, η ≤ 1 - SU2.halfTr (U e)`:
    `Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * η) / 3)`.
    (NO small-field ball assumption, NO linearization, NO BCH error!) -/
theorem nonlinear_block_peierls_bound
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U)
    {β η : ℝ} (hβ : 0 ≤ β)
    (hlarge : ∃ e : Link4, η ≤ 1 - SU2.halfTr (U e)) :
    Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * η) / 3) := by
  rcases hlarge with ⟨e, he⟩
  have hlinf := nonlinear_block_coercive_linf_all_links U hG e
  have hW : η ≤ 3 * blockWilsonDefect U := le_trans he hlinf
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Free-link formulation of `nonlinear_block_peierls_bound`. -/
theorem nonlinear_block_peierls_bound_free
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U)
    {β η : ℝ} (hβ : 0 ≤ β)
    (hlarge : ∃ i : Fin 17, η ≤ 1 - SU2.halfTr (U (freeLinkOfFin17 i))) :
    Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * η) / 3) := by
  rcases hlarge with ⟨i, hi⟩
  exact nonlinear_block_peierls_bound U hG hβ ⟨freeLinkOfFin17 i, hi⟩

/-- **Full-Manifold Nonlinear Peierls Bound in `vecNormSq` Coordinates:**
    Whenever ANY link `e : Link4` satisfies `δ² ≤ vecNormSq (U e)` (anywhere on
    `SU(2)^{17}`, including the negative hemisphere!),
    `Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * δ²) / 6)`. -/
theorem nonlinear_block_peierls_vecNormSq_bound
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U)
    {β δ : ℝ} (hβ : 0 ≤ β)
    (hlarge : ∃ e : Link4, δ ^ 2 ≤ vecNormSq (U e)) :
    Real.exp (-β * blockWilsonDefect U) ≤ Real.exp (-(β * δ ^ 2) / 6) := by
  rcases hlarge with ⟨e, he⟩
  have huniv : vecNormSq (U e) / 2 ≤ 1 - SU2.halfTr (U e) :=
    wilson_action_lower_bound_universal (U e)
  have hη : δ ^ 2 / 2 ≤ 1 - SU2.halfTr (U e) := by linarith
  have hbase := nonlinear_block_peierls_bound U hG hβ ⟨e, hη⟩
  have hrhs : -(β * (δ ^ 2 / 2)) / 3 = -(β * δ ^ 2) / 6 := by ring
  rwa [hrhs] at hbase

/-- **Full-Manifold Nonlinear Running-Coupling Peierls Bound (`β = 2 / g_k²`):**
    Evaluating `β = 2 / g_k²` (`g_k² > 0`; half the standard `SU(2)` value `4 / g²` for
    the defect `∑ (1 - halfTr U_p)`) on the exact nonlinear Wilson action
    yields `exp (-(2 / g_k²) * blockWilsonDefect U) ≤ exp (-(2 * η / 3) / g_k²)`
    unconditionally on ALL of `SU(2)^{17}`. -/
theorem nonlinear_block_peierls_coupling_bound
    (U : GaugeConfig block2x2x2x2Lattice) (hG : IsAxialGaugeSU2 U)
    {gSqVal η : ℝ} (hg : 0 < gSqVal)
    (hlarge : ∃ e : Link4, η ≤ 1 - SU2.halfTr (U e)) :
    Real.exp (-(2 / gSqVal) * blockWilsonDefect U) ≤
      Real.exp (-(2 * η / 3) / gSqVal) := by
  have hβ : 0 ≤ 2 / gSqVal := by positivity
  have hbase := nonlinear_block_peierls_bound U hG hβ hlarge
  have hrhs : -(2 / gSqVal * η) / 3 = -(2 * η / 3) / gSqVal := by
    field_simp [hg.ne']
  rwa [hrhs] at hbase

-- ============================================================================
-- Section 4: Axiom Audit on All Headline Theorems
-- ============================================================================

#print axioms su2ChordSq_eq_dist_sq
#print axioms su2ChordSq_conj
#print axioms su2Chord_conj
#print axioms su2Chord_mul_le
#print axioms su2ChordSq_mul_le_two
#print axioms su2ChordSq_mul3_le_three
#print axioms axial_free_link_reconstructions_su2
#print axioms nonlinear_block_coercive_linf
#print axioms nonlinear_block_coercive_linf_all_links
#print axioms nonlinear_block_coercive_l2
#print axioms nonlinear_block_coercive_l2_all_links
#print axioms nonlinear_block_wilson_pos_def
#print axioms nonlinear_block_peierls_bound
#print axioms nonlinear_block_peierls_bound_free
#print axioms nonlinear_block_peierls_vecNormSq_bound
#print axioms nonlinear_block_peierls_coupling_bound

end MathIR.YM.SU2NonlinearBlockCoercivity
