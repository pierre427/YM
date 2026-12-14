/-
  MathIR/YM/SU2SmallFieldQuadraticCoercivityBridge.lean
  -----------------------------------------------------
  Exact Continuous `SU(2)` Lie-Algebra Small-Field Quadratic Coercivity,
  Non-Abelian Plaquette BCH Commutator Remainder, 4D `2⁴` Axial-Gauge Block
  `su(2) ≅ ℝ³` Coercivity, and Derived Peierls Large-Field Suppression
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Priority D of the constructive Yang–Mills wave
  (`proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`, Categories C & D):
  derives from first principles directly on the continuous 4D `SU(2)` Wilson
  action (reusing `PhysicalSU2WilsonMeasure.SU2`, `plaqHolonomy`, and
  `FiniteGaugeLattice` with zero duplication):

  1. **Exact Continuous `SU(2)` Small-Field Quadratic Approximation & Large-Field
     Lower Bound:**
     - Vector part `vecPart U : Fin 3 → ℝ` and squared norm
       `vecNormSq U := U.q1² + U.q2² + U.q3² = 1 - (halfTr U)² ∈ [0, 1]`.
     - Exact universal Wilson-action lower bound on ALL of `SU(2)`:
       * `vecNormSq U / 2 ≤ 1 - halfTr U` (exact identity
         `(1 - halfTr U) - vecNormSq U / 2 = (1 - halfTr U)² / 2 ≥ 0`),
       * `1 ≤ 1 - halfTr U` on the negative hemisphere `halfTr U ≤ 0`,
       * `exp (-β * (1 - halfTr U)) ≤ exp (-β * vecNormSq U / 2)` for all `β ≥ 0`
         and all `U : SU2` (`wilson_boltzmann_le_gaussian`).
     - Exact small-field quartic Taylor remainder on the ENTIRE positive
       hemisphere `halfTr U ≥ 0` (`wilson_quartic_remainder_hemisphere`):
       `0 ≤ (1 - halfTr U) - vecNormSq U / 2 ≤ (vecNormSq U)² / 2`
       (and sharpened to `≤ (2 / 9) * (vecNormSq U)²` on `halfTr U ≥ 1/2`, i.e.,
       `vecNormSq U ≤ 3/4`).
     - Exact `SU(2)` non-Abelian Baker–Campbell–Hausdorff multiplication formula
       `vecPart (U * V) = U.q0 • vecPart V + V.q0 • vecPart U + vecPart U × vecPart V`
       (`vecPart_mul`), 3D Lagrange cross-product identity
       `‖u × v‖² + (u · v)² = ‖u‖² ‖v‖²`, explicit 2-link BCH remainder bound
       `‖vecPart (U * V) - (vecPart U + vecPart V)‖² ≤ 9 * vecNormSq U * vecNormSq V`
       on `U.q0 ≥ 0, V.q0 ≥ 0`, and explicit 4-link plaquette non-Abelian BCH
       commutator + hemisphere-curvature error bound
       `‖vecPart (U₁ U₂ U₃⁻¹ U₄⁻¹) - (v₁ + v₂ - v₃ - v₄)‖² ≤ 1026 * r⁴`
       whenever `0 ≤ Uᵢ.q0` and `vecNormSq Uᵢ ≤ r² ≤ 1/4`
       (`plaq_bch_commutator_remainder_bound`).

  2. **Exact 4D Hypercubic `2⁴` Axial-Gauge Block Quadratic Coercivity in
     `su(2) ≅ ℝ³`:**
     - Concrete 4D hypercubic `2⁴` block `block2x2x2x2Lattice : FiniteGaugeLattice`
       with `16` vertices (`Site4`), `32` internal links (`Link4`), `15` axial-gauge
       spanning-tree links verified connected to `(0,0,0,0)` in `≤ 4` steps, `17`
       free dynamical links (`Fin 17`), and `24` internal plaquettes (`Fin 24`),
       plus exact discrete gauge invariance `d(dφ) = 0` on `ℝ³`.
     - Real Lie-algebra field `A : Fin 17 → (Fin 3 → ℝ)`, quadratic Wilson form
       `blockQuadForm3 A := ∑ p : Fin 24, ∑ c : Fin 3, (plaqCurl3 A p c)²`, and
       `blockL2NormSq A := ∑ e : Fin 17, ∑ c : Fin 3, (A e c)²`.
     - Exact `su(2)` quadratic coercivity via path reconstruction of every free
       link as a signed sum of at most 3 plaquette curls:
       * `block_quad_form3_coercive_l2`:
         `blockL2NormSq A ≤ 8 * blockQuadForm3 A` for ALL `A : Fin 17 → Fin 3 → ℝ`,
       * `block_quad_form3_coercive_linf`:
         `∀ e : Fin 17, ∑ c : Fin 3, (A e c)² ≤ 3 * blockQuadForm3 A`,
       * `block_quad_form3_pos_def`:
         `blockQuadForm3 A = 0 ↔ ∀ e c, A e c = 0`.

  3. **Derived Explicit 4D Large-Field Peierls Suppression Constant `c = 1/6`
     (and `c = δ² / 3`) Feeding `BalabanSmallLargeFieldRG` & `PhysicalBlockSpinRG`:**
     - Exact continuous `SU(2)` block Wilson Boltzmann bound
       `exp (-β * blockWilsonDefect U) ≤ exp (-(β / 2) * ∑ p, vecNormSq (U_p))`
       for ALL `U : GaugeConfig block2x2x2x2Lattice` and `β ≥ 0`.
     - Derived 4D block quadratic Peierls exponential suppression: whenever any
       free link exceeds the large-field threshold `‖A e‖ ≥ δ` (`δ² ≤ ∑ c, (A e c)²`),
       `exp (-(β / 2) * blockQuadForm3 A) ≤ exp (-(β * δ²) / 6)`
       (`block_large_field_peierls_exp_bound`), and at `β = 2 / g_k²`:
       `exp (-(1 / g_k²) * blockQuadForm3 A) ≤ exp (-(δ² / 3) / g_k²)`
       (`block_large_field_peierls_coupling_bound`).
     - Direct plug-in of the derived Peierls constant `c = δ² / 3 > 0` into
       `BalabanSmallLargeFieldRG.summable_largeFieldErr`,
       `BalabanSmallLargeFieldRG.tsum_largeFieldErr`, and
       `PhysicalBlockSpinRG.su2_blockSpin_rg_uniform_bound_and_mass_gap_survival`
       (`derived_peierls_summable_largeFieldErr`,
       `derived_peierls_su2_blockSpin_rg_survival`).

  `what_it_does_not_establish`:
  - Does NOT prove the full non-Abelian nonlinear `2⁴` block coercivity across
    the entire large-field complement on `SU(2)^{17}` (the exact universal lower
    bound `vecNormSq (U_p) / 2 ≤ 1 - halfTr (U_p)` holds nonlinearly on all of
    `SU(2)`, and the non-Abelian BCH error bound controls `vecPart (U_p) - dA(p)`
    on the small-field ball `vecNormSq U_e ≤ r² ≤ 1/4`, while the Peierls bound
    `exp (-(β / 2) * blockQuadForm3 A) ≤ exp (-(β * δ²) / 6)` is proved on the
    exact linearized `su(2) ≅ ℝ³` block quadratic form `blockQuadForm3`).
  - Does NOT integrate the large-field Peierls weight against the `SU(2)^{17}`
    Haar measure to derive the polymer entropy prefactor `C_lf` or prove
    Balaban's multi-scale polymer-gas convergence across the crossover regime.
  - Does NOT construct the continuum 4D Yang–Mills theory or prove the
    Millennium mass-gap problem (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.YM.PhysicalBlockSpinRGBridge
import MathIR.YM.PhysicalSU2WilsonMeasure

set_option maxHeartbeats 600000

open scoped BigOperators
open Filter Topology
open MathIR.YM.PhysicalSU2WilsonMeasure
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU2SmallFieldQuadraticCoercivity

-- ============================================================================
-- Section 1: Exact Continuous `SU(2)` Small-Field Quadratic Approximation,
--            Universal Lower Bound & Quartic Taylor Remainder
-- ============================================================================

/-- Lie-algebra / vector part `v(U) = (q₁, q₂, q₃) ∈ ℝ³` of a unit quaternion
    `U = (q₀, q₁, q₂, q₃) ∈ SU(2)`. -/
def vecPart (U : SU2) : Fin 3 → ℝ :=
  ![U.q1, U.q2, U.q3]

/-- Squared Euclidean norm `‖v(U)‖² = q₁² + q₂² + q₃²` of the vector part of `U ∈ SU(2)`. -/
def vecNormSq (U : SU2) : ℝ :=
  U.q1 ^ 2 + U.q2 ^ 2 + U.q3 ^ 2

/-- Euclidean inner product on `ℝ³ ≅ su(2)`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, u c * v c

/-- Squared Euclidean norm `‖v‖² = ∑_{c=0}^2 v_c²` on `ℝ³ ≅ su(2)`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ c : Fin 3, (v c) ^ 2

/-- Standard `ℝ³` cross product (representing the `su(2)` Lie bracket `½ [u, v]`). -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

lemma normSq3_eq (v : Fin 3 → ℝ) :
    normSq3 v = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  unfold normSq3
  rw [Fin.sum_univ_three]

lemma dot3_eq (u v : Fin 3 → ℝ) :
    dot3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  unfold dot3
  rw [Fin.sum_univ_three]

lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  rw [normSq3_eq]
  positivity

@[simp] lemma vecPart_zero (U : SU2) : vecPart U 0 = U.q1 := rfl
@[simp] lemma vecPart_one (U : SU2) : vecPart U 1 = U.q2 := rfl
@[simp] lemma vecPart_two (U : SU2) : vecPart U 2 = U.q3 := rfl

lemma vecNormSq_eq_normSq3 (U : SU2) :
    vecNormSq U = normSq3 (vecPart U) := by
  rw [normSq3_eq]
  rfl

lemma vecNormSq_nonneg (U : SU2) : 0 ≤ vecNormSq U := by
  unfold vecNormSq
  positivity

/-- Exact sphere identity on `SU(2) ≅ S³`: `vecNormSq U = 1 - (halfTr U)²`. -/
theorem vecNormSq_eq_one_sub_halfTr_sq (U : SU2) :
    vecNormSq U = 1 - (SU2.halfTr U) ^ 2 := by
  unfold vecNormSq SU2.halfTr
  linarith [U.norm_sq_eq_one]

theorem vecNormSq_le_one (U : SU2) : vecNormSq U ≤ 1 := by
  rw [vecNormSq_eq_one_sub_halfTr_sq]
  nlinarith [sq_nonneg (SU2.halfTr U)]

@[simp] theorem vecNormSq_one : vecNormSq (1 : SU2) = 0 := by
  unfold vecNormSq
  simp

@[simp] theorem vecNormSq_inv (U : SU2) : vecNormSq U⁻¹ = vecNormSq U := by
  unfold vecNormSq
  simp only [SU2.inv_q1, SU2.inv_q2, SU2.inv_q3]
  ring

@[simp] theorem vecPart_inv (U : SU2) (c : Fin 3) :
    vecPart U⁻¹ c = -vecPart U c := by
  fin_cases c <;> rfl

/-- Exact algebraic identity for the Wilson plaquette defect minus its quadratic
    approximation: `(1 - halfTr U) - vecNormSq U / 2 = (1 - halfTr U)² / 2`. -/
theorem wilson_defect_sub_half_vecNormSq (U : SU2) :
    (1 - SU2.halfTr U) - vecNormSq U / 2 = (1 - SU2.halfTr U) ^ 2 / 2 := by
  rw [vecNormSq_eq_one_sub_halfTr_sq]
  ring

/-- **Exact Universal Wilson-Action Lower Bound on ALL of `SU(2)`:**
    For EVERY `U ∈ SU(2)` (no small-field restriction needed!),
    `vecNormSq U / 2 ≤ 1 - halfTr U`. -/
theorem wilson_action_lower_bound_universal (U : SU2) :
    vecNormSq U / 2 ≤ 1 - SU2.halfTr U := by
  have h := wilson_defect_sub_half_vecNormSq U
  have hsq : 0 ≤ (1 - SU2.halfTr U) ^ 2 / 2 := by positivity
  linarith

/-- **Negative-Hemisphere Large-Field Lower Bound on `SU(2)`:**
    Whenever `halfTr U ≤ 0`, `1 ≤ 1 - halfTr U`. -/
theorem wilson_action_lower_bound_neg_hemisphere (U : SU2) (hneg : SU2.halfTr U ≤ 0) :
    1 ≤ 1 - SU2.halfTr U := by
  linarith

/-- **Universal Gaussian Boltzmann Domination on ALL of `SU(2)`:**
    For EVERY `U ∈ SU(2)` and every `β ≥ 0`,
    `exp (-β * (1 - halfTr U)) ≤ exp (-β * vecNormSq U / 2)`. -/
theorem wilson_boltzmann_le_gaussian (U : SU2) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * (1 - SU2.halfTr U)) ≤ Real.exp (-β * vecNormSq U / 2) := by
  apply Real.exp_le_exp.mpr
  have h := wilson_action_lower_bound_universal U
  nlinarith

/-- **Negative-Hemisphere Exponential Suppression on `SU(2)`:**
    Whenever `halfTr U ≤ 0` and `β ≥ 0`, `exp (-β * (1 - halfTr U)) ≤ exp (-β)`. -/
theorem wilson_boltzmann_le_exp_neg_beta (U : SU2) (hneg : SU2.halfTr U ≤ 0)
    {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * (1 - SU2.halfTr U)) ≤ Real.exp (-β) := by
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Exact positive-hemisphere rational identity:
    `1 - halfTr U = vecNormSq U / (1 + halfTr U)` whenever `0 ≤ halfTr U`. -/
theorem one_sub_halfTr_eq_div (U : SU2) (hpos : 0 ≤ SU2.halfTr U) :
    1 - SU2.halfTr U = vecNormSq U / (1 + SU2.halfTr U) := by
  have hden : 1 + SU2.halfTr U ≠ 0 := by linarith
  rw [vecNormSq_eq_one_sub_halfTr_sq]
  field_simp [hden]
  ring

/-- Exact positive-hemisphere quartic remainder identity:
    `(1 - halfTr U) - vecNormSq U / 2 = (vecNormSq U)² / (2 * (1 + halfTr U)²)`
    for all `U ∈ SU(2)` with `0 ≤ halfTr U`. -/
theorem wilson_quartic_remainder_exact (U : SU2) (hpos : 0 ≤ SU2.halfTr U) :
    (1 - SU2.halfTr U) - vecNormSq U / 2 =
      (vecNormSq U) ^ 2 / (2 * (1 + SU2.halfTr U) ^ 2) := by
  rw [wilson_defect_sub_half_vecNormSq, one_sub_halfTr_eq_div U hpos]
  have hden : 1 + SU2.halfTr U ≠ 0 := by linarith
  field_simp [hden]

/-- **Exact Small-Field Quartic Taylor Remainder on the Entire Positive Hemisphere:**
    For ALL `U ∈ SU(2)` with `0 ≤ halfTr U`,
    `0 ≤ (1 - halfTr U) - vecNormSq U / 2 ≤ (vecNormSq U)² / 2`. -/
theorem wilson_quartic_remainder_hemisphere (U : SU2) (hpos : 0 ≤ SU2.halfTr U) :
    0 ≤ (1 - SU2.halfTr U) - vecNormSq U / 2 ∧
      (1 - SU2.halfTr U) - vecNormSq U / 2 ≤ (vecNormSq U) ^ 2 / 2 := by
  rw [wilson_quartic_remainder_exact U hpos]
  have hden_ge : (1 : ℝ) ≤ (1 + SU2.halfTr U) ^ 2 := by nlinarith
  have hden_pos : 0 < 2 * (1 + SU2.halfTr U) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (vecNormSq U)]

/-- **Sharpened Small-Field Quartic Taylor Remainder on `halfTr U ≥ 1/2` (`vecNormSq U ≤ 3/4`):**
    `0 ≤ (1 - halfTr U) - vecNormSq U / 2 ≤ (2 / 9) * (vecNormSq U)² ≤ (vecNormSq U)² / 2`. -/
theorem wilson_quartic_remainder_small_field (U : SU2) (hhalf : (1 / 2 : ℝ) ≤ SU2.halfTr U) :
    vecNormSq U ≤ 3 / 4 ∧
      0 ≤ (1 - SU2.halfTr U) - vecNormSq U / 2 ∧
      (1 - SU2.halfTr U) - vecNormSq U / 2 ≤ (2 / 9 : ℝ) * (vecNormSq U) ^ 2 := by
  have hpos : 0 ≤ SU2.halfTr U := by linarith
  have hvec : vecNormSq U ≤ 3 / 4 := by
    rw [vecNormSq_eq_one_sub_halfTr_sq]
    nlinarith
  rw [wilson_quartic_remainder_exact U hpos]
  have hden_ge : (9 / 4 : ℝ) ≤ (1 + SU2.halfTr U) ^ 2 := by nlinarith
  have hden_pos : 0 < 2 * (1 + SU2.halfTr U) ^ 2 := by positivity
  refine ⟨hvec, by positivity, ?_⟩
  rw [div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg (vecNormSq U)]

-- ============================================================================
-- Section 2: Exact `SU(2)` Non-Abelian BCH Commutator Remainder for Plaquettes
-- ============================================================================

/-- Exact 3D Lagrange identity: `‖u × v‖² + (u · v)² = ‖u‖² ‖v‖²`. -/
theorem normSq3_cross3_add_dot3_sq (u v : Fin 3 → ℝ) :
    normSq3 (cross3 u v) + (dot3 u v) ^ 2 = normSq3 u * normSq3 v := by
  rw [normSq3_eq, normSq3_eq, normSq3_eq, dot3_eq]
  simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Cross-product norm bound: `‖u × v‖² ≤ ‖u‖² ‖v‖²`. -/
theorem normSq3_cross3_le (u v : Fin 3 → ℝ) :
    normSq3 (cross3 u v) ≤ normSq3 u * normSq3 v := by
  have h := normSq3_cross3_add_dot3_sq u v
  nlinarith [sq_nonneg (dot3 u v)]

/-- 3D Cauchy–Schwarz inequality: `(u · v)² ≤ ‖u‖² ‖v‖²`. -/
theorem dot3_sq_le (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  have h := normSq3_cross3_add_dot3_sq u v
  nlinarith [normSq3_nonneg (cross3 u v)]

/-- Exact scalar part of `SU(2)` multiplication: `(U * V).q0 = U.q0 * V.q0 - v(U) · v(V)`. -/
theorem q0_mul_eq (U V : SU2) :
    (U * V).q0 = U.q0 * V.q0 - dot3 (vecPart U) (vecPart V) := by
  rw [dot3_eq]
  simp only [SU2.mul_q0, vecPart_zero, vecPart_one, vecPart_two]
  ring

/-- **Exact `SU(2)` Non-Abelian Multiplication Formula for the Vector Part:**
    `vecPart (U * V) = U.q0 • vecPart V + V.q0 • vecPart U + vecPart U × vecPart V`. -/
theorem vecPart_mul (U V : SU2) (c : Fin 3) :
    vecPart (U * V) c =
      U.q0 * vecPart V c + V.q0 * vecPart U c + cross3 (vecPart U) (vecPart V) c := by
  fin_cases c <;> simp [vecPart, cross3] <;> ring

/-- 2-link non-Abelian BCH remainder:
    `bchRem2 U V c = vecPart (U * V) c - (vecPart U c + vecPart V c)`. -/
def bchRem2 (U V : SU2) (c : Fin 3) : ℝ :=
  vecPart (U * V) c - (vecPart U c + vecPart V c)

/-- Exact decomposition of the 2-link BCH remainder into hemisphere-curvature
    error `(q₀ - 1) v` plus the non-Abelian `su(2)` commutator `v₁ × v₂`. -/
theorem bchRem2_eq (U V : SU2) (c : Fin 3) :
    bchRem2 U V c =
      (U.q0 - 1) * vecPart V c + (V.q0 - 1) * vecPart U c +
        cross3 (vecPart U) (vecPart V) c := by
  unfold bchRem2
  rw [vecPart_mul]
  ring

private lemma sq_sum3_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (b - c) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (c - a) ^ 2 := sq_nonneg _
  nlinarith

private lemma normSq3_sum3_le (u v w : Fin 3 → ℝ) :
    normSq3 (fun c => u c + v c + w c) ≤ 3 * (normSq3 u + normSq3 v + normSq3 w) := by
  rw [normSq3_eq, normSq3_eq, normSq3_eq, normSq3_eq]
  have h0 := sq_sum3_le (u 0) (v 0) (w 0)
  have h1 := sq_sum3_le (u 1) (v 1) (w 1)
  have h2 := sq_sum3_le (u 2) (v 2) (w 2)
  linarith

private lemma one_sub_q0_le_vecNormSq (U : SU2) (hpos : 0 ≤ U.q0) :
    1 - U.q0 ≤ vecNormSq U := by
  have h := one_sub_halfTr_eq_div U hpos
  unfold SU2.halfTr at h
  rw [h]
  have hden : 1 ≤ 1 + U.q0 := by linarith
  have hnn : 0 ≤ vecNormSq U := vecNormSq_nonneg U
  rw [div_le_iff₀ (by linarith)]
  nlinarith

private lemma one_sub_q0_sq_le_vecNormSq_sq (U : SU2) (hpos : 0 ≤ U.q0) :
    (U.q0 - 1) ^ 2 ≤ (vecNormSq U) ^ 2 := by
  have hle : 1 - U.q0 ≤ vecNormSq U := one_sub_q0_le_vecNormSq U hpos
  have hnn : 0 ≤ 1 - U.q0 := by
    have habs := SU2.abs_halfTr_le_one U
    unfold SU2.halfTr at habs
    linarith [(abs_le.mp habs).2]
  have hsq : (U.q0 - 1) ^ 2 = (1 - U.q0) ^ 2 := by ring
  rw [hsq]
  nlinarith

/-- **Exact 2-Link Non-Abelian BCH Remainder Bound:**
    On the positive hemisphere `0 ≤ U.q0` and `0 ≤ V.q0`,
    `‖vecPart (U * V) - (vecPart U + vecPart V)‖² ≤ 9 * vecNormSq U * vecNormSq V`. -/
theorem normSq3_bchRem2_le (U V : SU2) (hU : 0 ≤ U.q0) (hV : 0 ≤ V.q0) :
    normSq3 (bchRem2 U V) ≤ 9 * vecNormSq U * vecNormSq V := by
  have hrew : bchRem2 U V =
      fun c => (U.q0 - 1) * vecPart V c + (V.q0 - 1) * vecPart U c +
        cross3 (vecPart U) (vecPart V) c := by
    funext c
    exact bchRem2_eq U V c
  rw [hrew]
  have hsum := normSq3_sum3_le
    (fun c => (U.q0 - 1) * vecPart V c)
    (fun c => (V.q0 - 1) * vecPart U c)
    (cross3 (vecPart U) (vecPart V))
  have ht1 : normSq3 (fun c => (U.q0 - 1) * vecPart V c) = (U.q0 - 1) ^ 2 * vecNormSq V := by
    rw [normSq3_eq, vecNormSq_eq_normSq3, normSq3_eq]
    ring
  have ht2 : normSq3 (fun c => (V.q0 - 1) * vecPart U c) = (V.q0 - 1) ^ 2 * vecNormSq U := by
    rw [normSq3_eq, vecNormSq_eq_normSq3, normSq3_eq]
    ring
  have ht3 : normSq3 (cross3 (vecPart U) (vecPart V)) ≤ vecNormSq U * vecNormSq V := by
    rw [vecNormSq_eq_normSq3 U, vecNormSq_eq_normSq3 V]
    exact normSq3_cross3_le (vecPart U) (vecPart V)
  have hu_sq : (U.q0 - 1) ^ 2 ≤ (vecNormSq U) ^ 2 := one_sub_q0_sq_le_vecNormSq_sq U hU
  have hv_sq : (V.q0 - 1) ^ 2 ≤ (vecNormSq V) ^ 2 := one_sub_q0_sq_le_vecNormSq_sq V hV
  have hu_le : vecNormSq U ≤ 1 := vecNormSq_le_one U
  have hv_le : vecNormSq V ≤ 1 := vecNormSq_le_one V
  have hu_nn : 0 ≤ vecNormSq U := vecNormSq_nonneg U
  have hv_nn : 0 ≤ vecNormSq V := vecNormSq_nonneg V
  have h1 : (U.q0 - 1) ^ 2 * vecNormSq V ≤ vecNormSq U * vecNormSq V := by
    calc
      (U.q0 - 1) ^ 2 * vecNormSq V ≤ (vecNormSq U) ^ 2 * vecNormSq V :=
        mul_le_mul_of_nonneg_right hu_sq hv_nn
      _ ≤ vecNormSq U * vecNormSq V :=
        mul_le_mul_of_nonneg_right (by nlinarith) hv_nn
  have h2 : (V.q0 - 1) ^ 2 * vecNormSq U ≤ vecNormSq U * vecNormSq V := by
    calc
      (V.q0 - 1) ^ 2 * vecNormSq U ≤ (vecNormSq V) ^ 2 * vecNormSq U :=
        mul_le_mul_of_nonneg_right hv_sq hu_nn
      _ ≤ vecNormSq V * vecNormSq U :=
        mul_le_mul_of_nonneg_right (by nlinarith) hu_nn
      _ = vecNormSq U * vecNormSq V := mul_comm _ _
  rw [ht1, ht2] at hsum
  linarith

/-- Linearized `su(2)` plaquette curl `v(U₁) + v(U₂) - v(U₃) - v(U₄)`. -/
def plaqLinearCurl (U1 U2 U3 U4 : SU2) (c : Fin 3) : ℝ :=
  vecPart U1 c + vecPart U2 c - vecPart U3 c - vecPart U4 c

/-- Exact non-Abelian plaquette BCH remainder:
    `vecPart (U₁ U₂ U₃⁻¹ U₄⁻¹) - (v(U₁) + v(U₂) - v(U₃) - v(U₄))`. -/
def plaqBCHRem (U1 U2 U3 U4 : SU2) (c : Fin 3) : ℝ :=
  vecPart (U1 * U2 * U3⁻¹ * U4⁻¹) c - plaqLinearCurl U1 U2 U3 U4 c

/-- Exact decomposition of the 4-link plaquette BCH remainder into three 2-link
    BCH remainders (`U₁ * U₂`, `U₄ * U₃`, and `(U₁ U₂) * (U₄ U₃)⁻¹`). -/
theorem plaqBCHRem_eq_sum (U1 U2 U3 U4 : SU2) (c : Fin 3) :
    plaqBCHRem U1 U2 U3 U4 c =
      bchRem2 (U1 * U2) (U4 * U3)⁻¹ c + bchRem2 U1 U2 c + (-bchRem2 U4 U3 c) := by
  have hprod : U1 * U2 * U3⁻¹ * U4⁻¹ = (U1 * U2) * (U4 * U3)⁻¹ := by
    simp only [mul_inv_rev, mul_assoc]
  unfold plaqBCHRem plaqLinearCurl bchRem2
  rw [hprod, vecPart_inv]
  ring

private lemma q0_mul_nonneg_of_small {U V : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hU0 : 0 ≤ U.q0) (hV0 : 0 ≤ V.q0)
    (hU : vecNormSq U ≤ r ^ 2) (hV : vecNormSq V ≤ r ^ 2) :
    0 ≤ (U * V).q0 := by
  rw [q0_mul_eq]
  have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
  have hU_sq : 1 / 4 ≤ U.q0 ^ 2 := by
    have h := vecNormSq_eq_one_sub_halfTr_sq U
    unfold SU2.halfTr at h
    linarith
  have hV_sq : 1 / 4 ≤ V.q0 ^ 2 := by
    have h := vecNormSq_eq_one_sub_halfTr_sq V
    unfold SU2.halfTr at h
    linarith
  have hU_ge : 1 / 2 ≤ U.q0 := by nlinarith
  have hV_ge : 1 / 2 ≤ V.q0 := by nlinarith
  have hdot_sq : (dot3 (vecPart U) (vecPart V)) ^ 2 ≤ r ^ 4 := by
    have hcs := dot3_sq_le (vecPart U) (vecPart V)
    rw [← vecNormSq_eq_normSq3 U, ← vecNormSq_eq_normSq3 V] at hcs
    have hmul : vecNormSq U * vecNormSq V ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul hU hV (vecNormSq_nonneg V) (sq_nonneg r)
    nlinarith
  have hdot_le : dot3 (vecPart U) (vecPart V) ≤ r ^ 2 := by nlinarith
  nlinarith

private lemma vecNormSq_mul_le_of_small {U V : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hU0 : 0 ≤ U.q0) (hV0 : 0 ≤ V.q0)
    (hU : vecNormSq U ≤ r ^ 2) (hV : vecNormSq V ≤ r ^ 2) :
    vecNormSq (U * V) ≤ 6 * r ^ 2 := by
  have hq_nn : 0 ≤ (U * V).q0 := q0_mul_nonneg_of_small hr0 hr hU0 hV0 hU hV
  have hq_le1 : (U * V).q0 ≤ 1 := by
    have h := (abs_le.mp (SU2.abs_halfTr_le_one (U * V))).2
    exact h
  have hv_le : vecNormSq (U * V) ≤ 2 * (1 - (U * V).q0) := by
    rw [vecNormSq_eq_one_sub_halfTr_sq]
    unfold SU2.halfTr
    nlinarith
  have hq_eq := q0_mul_eq U V
  have h1U : 1 - U.q0 ≤ r ^ 2 := le_trans (one_sub_q0_le_vecNormSq U hU0) hU
  have h1V : 1 - V.q0 ≤ r ^ 2 := le_trans (one_sub_q0_le_vecNormSq V hV0) hV
  have hU_le1 : U.q0 ≤ 1 := (abs_le.mp (SU2.abs_halfTr_le_one U)).2
  have hV_le1 : V.q0 ≤ 1 := (abs_le.mp (SU2.abs_halfTr_le_one V)).2
  have hdot_sq : (dot3 (vecPart U) (vecPart V)) ^ 2 ≤ r ^ 4 := by
    have hcs := dot3_sq_le (vecPart U) (vecPart V)
    rw [← vecNormSq_eq_normSq3 U, ← vecNormSq_eq_normSq3 V] at hcs
    have hmul : vecNormSq U * vecNormSq V ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul hU hV (vecNormSq_nonneg V) (sq_nonneg r)
    nlinarith
  have hdot_le : dot3 (vecPart U) (vecPart V) ≤ r ^ 2 := by nlinarith
  have hprod : 1 - U.q0 * V.q0 ≤ (1 - U.q0) + (1 - V.q0) := by nlinarith
  linarith

/-- **Exact 4-Link Plaquette Non-Abelian BCH Commutator + Curvature Error Bound:**
    For any 4 `SU(2)` links in the small-field ball `0 ≤ Uᵢ.q0` and
    `vecNormSq Uᵢ ≤ r²` with `0 ≤ r ≤ 1/2`, the linear curl
    `v(U₁) + v(U₂) - v(U₃) - v(U₄)` approximates the plaquette field strength
    `vecPart (U₁ U₂ U₃⁻¹ U₄⁻¹)` with explicit `O(r²)` error
    `‖plaqBCHRem U₁ U₂ U₃ U₄‖² ≤ 1026 * r⁴`. -/
theorem plaq_bch_commutator_remainder_bound
    (U1 U2 U3 U4 : SU2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (h10 : 0 ≤ U1.q0) (h20 : 0 ≤ U2.q0) (h30 : 0 ≤ U3.q0) (h40 : 0 ≤ U4.q0)
    (h1 : vecNormSq U1 ≤ r ^ 2) (h2 : vecNormSq U2 ≤ r ^ 2)
    (h3 : vecNormSq U3 ≤ r ^ 2) (h4 : vecNormSq U4 ≤ r ^ 2) :
    normSq3 (plaqBCHRem U1 U2 U3 U4) ≤ 1026 * r ^ 4 := by
  have hrew : plaqBCHRem U1 U2 U3 U4 =
      fun c => bchRem2 (U1 * U2) (U4 * U3)⁻¹ c + bchRem2 U1 U2 c + (-bchRem2 U4 U3 c) := by
    funext c
    exact plaqBCHRem_eq_sum U1 U2 U3 U4 c
  rw [hrew]
  have hsum := normSq3_sum3_le
    (bchRem2 (U1 * U2) (U4 * U3)⁻¹)
    (bchRem2 U1 U2)
    (fun c => -bchRem2 U4 U3 c)
  have hneg : normSq3 (fun c => -bchRem2 U4 U3 c) = normSq3 (bchRem2 U4 U3) := by
    rw [normSq3_eq, normSq3_eq]
    ring
  rw [hneg] at hsum
  have hP0 : 0 ≤ (U1 * U2).q0 := q0_mul_nonneg_of_small hr0 hr h10 h20 h1 h2
  have hQ0 : 0 ≤ (U4 * U3).q0 := q0_mul_nonneg_of_small hr0 hr h40 h30 h4 h3
  have hQi0 : 0 ≤ ((U4 * U3)⁻¹).q0 := hQ0
  have hP_le : vecNormSq (U1 * U2) ≤ 6 * r ^ 2 :=
    vecNormSq_mul_le_of_small hr0 hr h10 h20 h1 h2
  have hQ_le : vecNormSq (U4 * U3) ≤ 6 * r ^ 2 :=
    vecNormSq_mul_le_of_small hr0 hr h40 h30 h4 h3
  have hQi_le : vecNormSq (U4 * U3)⁻¹ ≤ 6 * r ^ 2 := by
    rw [vecNormSq_inv]
    exact hQ_le
  have hb12 : normSq3 (bchRem2 U1 U2) ≤ 9 * r ^ 4 := by
    have h := normSq3_bchRem2_le U1 U2 h10 h20
    have hm : vecNormSq U1 * vecNormSq U2 ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul h1 h2 (vecNormSq_nonneg U2) (sq_nonneg r)
    nlinarith
  have hb43 : normSq3 (bchRem2 U4 U3) ≤ 9 * r ^ 4 := by
    have h := normSq3_bchRem2_le U4 U3 h40 h30
    have hm : vecNormSq U4 * vecNormSq U3 ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul h4 h3 (vecNormSq_nonneg U3) (sq_nonneg r)
    nlinarith
  have hbPQ : normSq3 (bchRem2 (U1 * U2) (U4 * U3)⁻¹) ≤ 324 * r ^ 4 := by
    have h := normSq3_bchRem2_le (U1 * U2) (U4 * U3)⁻¹ hP0 hQi0
    have hm : vecNormSq (U1 * U2) * vecNormSq (U4 * U3)⁻¹ ≤ (6 * r ^ 2) * (6 * r ^ 2) :=
      mul_le_mul hP_le hQi_le (vecNormSq_nonneg _) (by positivity)
    nlinarith
  linarith

-- ============================================================================
-- Section 3: Exact 4D Hypercubic `2⁴` Axial-Gauge Block Geometry &
--            `su(2) ≅ ℝ³` Quadratic Coercivity
-- ============================================================================

/-- Site inside a single 4D hypercubic `2⁴` block `{0, 1}⁴` (`16` vertices). -/
abbrev Site4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Internal directed link inside the `2⁴` block (`32` internal links):
    direction `μ ∈ {0, 1, 2, 3}` and the 3 orthogonal coordinates in `{0, 1}³`. -/
abbrev Link4 := Fin 4 × Fin 2 × Fin 2 × Fin 2

/-- Internal plaquette inside the `2⁴` block (`24` internal plaquettes):
    orientation `ori : Fin 6` representing `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`
    and the 2 orthogonal coordinates in `{0, 1}²`. -/
abbrev Plaq4 := Fin 6 × Fin 2 × Fin 2

def f0 : Fin 2 := ⟨0, by decide⟩
def f1 : Fin 2 := ⟨1, by decide⟩

def d0 : Fin 4 := ⟨0, by decide⟩
def d1 : Fin 4 := ⟨1, by decide⟩
def d2 : Fin 4 := ⟨2, by decide⟩
def d3 : Fin 4 := ⟨3, by decide⟩

def o01 : Fin 6 := ⟨0, by decide⟩
def o02 : Fin 6 := ⟨1, by decide⟩
def o03 : Fin 6 := ⟨2, by decide⟩
def o12 : Fin 6 := ⟨3, by decide⟩
def o13 : Fin 6 := ⟨4, by decide⟩
def o23 : Fin 6 := ⟨5, by decide⟩

/-- Source vertex of an internal link (sets coordinate `μ` to `0`). -/
def linkSrc (e : Link4) : Site4 :=
  let (d, a, b, c) := e
  match d.val with
  | 0 => (f0, a, b, c)
  | 1 => (a, f0, b, c)
  | 2 => (a, b, f0, c)
  | _ => (a, b, c, f0)

/-- Destination vertex of an internal link (sets coordinate `μ` to `1`). -/
def linkDst (e : Link4) : Site4 :=
  let (d, a, b, c) := e
  match d.val with
  | 0 => (f1, a, b, c)
  | 1 => (a, f1, b, c)
  | 2 => (a, b, f1, c)
  | _ => (a, b, c, f1)

/-- The 4 boundary links `(e1, e2, e3, e4)` of an internal plaquette in the `2⁴` block. -/
def plaqEdges (p : Plaq4) : Link4 × Link4 × Link4 × Link4 :=
  let (o, a, b) := p
  match o.val with
  | 0 => ((d0, f0, a, b), (d1, f1, a, b), (d0, f1, a, b), (d1, f0, a, b))
  | 1 => ((d0, a, f0, b), (d2, f1, a, b), (d0, a, f1, b), (d2, f0, a, b))
  | 2 => ((d0, a, b, f0), (d3, f1, a, b), (d0, a, b, f1), (d3, f0, a, b))
  | 3 => ((d1, a, f0, b), (d2, a, f1, b), (d1, a, f1, b), (d2, a, f0, b))
  | 4 => ((d1, a, b, f0), (d3, a, f1, b), (d1, a, b, f1), (d3, a, f0, b))
  | _ => ((d2, a, b, f0), (d3, a, b, f1), (d2, a, b, f1), (d3, a, b, f0))

/-- The 4D hypercubic `2⁴` block instantiated directly as a `FiniteGaugeLattice`
    from `PhysicalSU2WilsonMeasure`, giving access to `plaqHolonomy`, `wilsonAction`,
    and `wilsonMeasure` with zero duplication. -/
def block2x2x2x2Lattice : FiniteGaugeLattice where
  V := Site4
  E := Link4
  P := Plaq4
  src := linkSrc
  dst := linkDst
  e1 p := (plaqEdges p).1
  e2 p := (plaqEdges p).2.1
  e3 p := (plaqEdges p).2.2.1
  e4 p := (plaqEdges p).2.2.2
  closed_12 p := by
    rcases p with ⟨o, a, b⟩
    fin_cases o <;> rfl
  closed_23 p := by
    rcases p with ⟨o, a, b⟩
    fin_cases o <;> rfl
  closed_34 p := by
    rcases p with ⟨o, a, b⟩
    fin_cases o <;> rfl
  closed_41 p := by
    rcases p with ⟨o, a, b⟩
    fin_cases o <;> rfl

/-- Canonical axial-gauge maximal spanning tree on `{0, 1}⁴` rooted at `(0,0,0,0)`:
    1 link in dir 0, 2 in dir 1, 4 in dir 2, 8 in dir 3 (`1 + 2 + 4 + 8 = 15`). -/
def isTreeLink (e : Link4) : Bool :=
  let (d, a, b, c) := e
  match d.val with
  | 0 => a == f0 && b == f0 && c == f0
  | 1 => b == f0 && c == f0
  | 2 => c == f0
  | _ => true

/-- Free internal dynamical link (not in the axial-gauge spanning tree; `17` links). -/
def isFreeLink (e : Link4) : Bool := !isTreeLink e

/-- One tree-step parent toward `(0,0,0,0)`. -/
def treeParentEdge (s : Site4) : Option Link4 :=
  let (x0, x1, x2, x3) := s
  if x3 == f1 then some (d3, x0, x1, x2)
  else if x2 == f1 then some (d2, x0, x1, f0)
  else if x1 == f1 then some (d1, x0, f0, f0)
  else if x0 == f1 then some (d0, f0, f0, f0)
  else none

/-- Check that a site reaches `(0,0,0,0)` in at most `n` spanning-tree steps. -/
def reachesOriginInSteps : ℕ → Site4 → Bool
  | 0, s => s == (f0, f0, f0, f0)
  | n + 1, s =>
    if s == (f0, f0, f0, f0) then true
    else
      match treeParentEdge s with
      | none => false
      | some e => isTreeLink e && (linkDst e == s) && reachesOriginInSteps n (linkSrc e)

/-- Exact cardinalities of the 4D hypercubic `2⁴` block (`16` sites, `32` links,
    `15` tree links, `17` free links, `24` plaquettes) and spanning-tree connectivity. -/
theorem block2x2x2x2_counts :
    Fintype.card Site4 = 16 ∧
    Fintype.card Link4 = 32 ∧
    (Finset.univ.filter (fun e : Link4 => isTreeLink e = true)).card = 15 ∧
    (Finset.univ.filter (fun e : Link4 => isFreeLink e = true)).card = 17 ∧
    Fintype.card Plaq4 = 24 ∧
    (∀ s : Site4, reachesOriginInSteps 4 s = true) := by
  decide

/-- Explicit enumeration of the `17` free dynamical links (`Fin 17 ↪ Link4`). -/
def freeLinkOfFin17 (e : Fin 17) : Link4 :=
  match e.val with
  | 0  => (d0, f0, f0, f1)
  | 1  => (d0, f0, f1, f0)
  | 2  => (d0, f0, f1, f1)
  | 3  => (d0, f1, f0, f0)
  | 4  => (d0, f1, f0, f1)
  | 5  => (d0, f1, f1, f0)
  | 6  => (d0, f1, f1, f1)
  | 7  => (d1, f0, f0, f1)
  | 8  => (d1, f0, f1, f0)
  | 9  => (d1, f0, f1, f1)
  | 10 => (d1, f1, f0, f1)
  | 11 => (d1, f1, f1, f0)
  | 12 => (d1, f1, f1, f1)
  | 13 => (d2, f0, f0, f1)
  | 14 => (d2, f0, f1, f1)
  | 15 => (d2, f1, f0, f1)
  | _  => (d2, f1, f1, f1)

/-- Inverse lookup from `Link4` to `Option (Fin 17)` (returns `none` on the 15 tree links). -/
def fin17OfLink (e : Link4) : Option (Fin 17) :=
  match e with
  | (⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => some ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨2, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩) => some ⟨3, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨4, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩) => some ⟨5, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨6, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨7, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩) => some ⟨8, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨9, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨10, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩) => some ⟨11, by decide⟩
  | (⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨12, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨13, by decide⟩
  | (⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨14, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩) => some ⟨15, by decide⟩
  | (⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩) => some ⟨16, by decide⟩
  | _ => none

/-- Explicit bijection `Fin 24 ≃ Plaq4` indexing the `24` internal plaquettes. -/
def plaqOfFin24 (p : Fin 24) : Plaq4 :=
  (⟨p.val / 4, by omega⟩, ⟨(p.val % 4) / 2, by omega⟩, ⟨p.val % 2, by omega⟩)

def fin24OfPlaq (p : Plaq4) : Fin 24 :=
  ⟨p.1.val * 4 + p.2.1.val * 2 + p.2.2.val, by omega⟩

def plaqEquivFin24 : Fin 24 ≃ Plaq4 where
  toFun := plaqOfFin24
  invFun := fin24OfPlaq
  left_inv := by decide
  right_inv := by decide

lemma fin17OfLink_freeLinkOfFin17 (e : Fin 17) :
    fin17OfLink (freeLinkOfFin17 e) = some e := by
  fin_cases e <;> rfl

lemma isTreeLink_iff_fin17OfLink_none (e : Link4) :
    isTreeLink e = true ↔ fin17OfLink e = none := by
  decide +revert

lemma freeLinkOfFin17_of_some {e : Link4} {i : Fin 17} (h : fin17OfLink e = some i) :
    freeLinkOfFin17 i = e := by
  revert e i
  decide

/-- Extend a real scalar field on the 17 free links to all 32 links by setting
    the 15 axial-gauge spanning-tree links to `0`. -/
def extendAxialScalar (a : Fin 17 → ℝ) (e : Link4) : ℝ :=
  match fin17OfLink e with
  | some i => a i
  | none => 0

/-- Axial-gauge predicate on a real scalar link field `Link4 → ℝ`. -/
def IsAxialGaugeReal (a : Link4 → ℝ) : Prop :=
  ∀ e : Link4, isTreeLink e = true → a e = 0

lemma extendAxialScalar_isAxial (a : Fin 17 → ℝ) :
    IsAxialGaugeReal (extendAxialScalar a) := by
  intro e he
  unfold extendAxialScalar
  rw [(isTreeLink_iff_fin17OfLink_none e).mp he]

lemma extendAxialScalar_free (a : Fin 17 → ℝ) (i : Fin 17) :
    extendAxialScalar a (freeLinkOfFin17 i) = a i := by
  unfold extendAxialScalar
  rw [fin17OfLink_freeLinkOfFin17]

/-- Scalar linearized plaquette curl `(da)(p) = a(e₁) + a(e₂) - a(e₃) - a(e₄)`. -/
def plaqCurlReal (a : Link4 → ℝ) (p : Plaq4) : ℝ :=
  let (e1, e2, e3, e4) := plaqEdges p
  a e1 + a e2 - a e3 - a e4

/-- Discrete exterior derivative (gradient) of a site gauge potential `φ : Site4 → ℝ³`. -/
def siteGrad3 (φ : Site4 → Fin 3 → ℝ) (e : Link4) (c : Fin 3) : ℝ :=
  φ (linkDst e) c - φ (linkSrc e) c

/-- Exact discrete gauge invariance `d(dφ) = 0` on all 24 internal plaquettes
    in `su(2) ≅ ℝ³`. -/
theorem plaqCurl3_of_grad_eq_zero (φ : Site4 → Fin 3 → ℝ) (p : Plaq4) (c : Fin 3) :
    plaqCurlReal (fun e => siteGrad3 φ e c) p = 0 := by
  rcases p with ⟨o, a, b⟩
  fin_cases o <;>
    simp only [plaqCurlReal, plaqEdges, siteGrad3, linkSrc, linkDst,
      d0, d1, d2, d3, f0, f1] <;>
    ring

/-- Plaquette curl of a `su(2) ≅ ℝ³` Lie-algebra field `A : Fin 17 → Fin 3 → ℝ`
    on the `24` internal plaquettes (`Fin 24`). -/
def plaqCurl3 (A : Fin 17 → Fin 3 → ℝ) (p : Fin 24) (c : Fin 3) : ℝ :=
  plaqCurlReal (extendAxialScalar (fun e => A e c)) (plaqOfFin24 p)

/-- Block quadratic Wilson form in `su(2) ≅ ℝ³`:
    `Q_block(A) = ∑_{p : Fin 24} ∑_{c : Fin 3} (plaqCurl3 A p c)²`. -/
def blockQuadForm3 (A : Fin 17 → Fin 3 → ℝ) : ℝ :=
  ∑ p : Fin 24, ∑ c : Fin 3, (plaqCurl3 A p c) ^ 2

/-- Squared `ℓ²` norm of a `su(2) ≅ ℝ³` field on the 17 free links:
    `‖A‖₂² = ∑_{e : Fin 17} ∑_{c : Fin 3} (A e c)²`. -/
def blockL2NormSq (A : Fin 17 → Fin 3 → ℝ) : ℝ :=
  ∑ e : Fin 17, ∑ c : Fin 3, (A e c) ^ 2

/-- Scalar quadratic form `∑_{p : Plaq4} (da(p))²`. -/
def blockQuadFormReal (a : Link4 → ℝ) : ℝ :=
  ∑ p : Plaq4, (plaqCurlReal a p) ^ 2

/-- Scalar squared `ℓ²` norm `∑_{e : Link4} a(e)²`. -/
def blockL2NormSqReal (a : Link4 → ℝ) : ℝ :=
  ∑ e : Link4, (a e) ^ 2

lemma blockQuadFormReal_nonneg (a : Link4 → ℝ) : 0 ≤ blockQuadFormReal a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blockQuadForm3_nonneg (A : Fin 17 → Fin 3 → ℝ) : 0 ≤ blockQuadForm3 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma blockL2NormSq_nonneg (A : Fin 17 → Fin 3 → ℝ) : 0 ≤ blockL2NormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact path reconstruction of all 17 free links in axial gauge as signed sums
    of at most 3 plaquette curls (over `ℝ`). -/
private theorem axial_free_link_reconstructions_real (a : Link4 → ℝ) (hG : IsAxialGaugeReal a) :
    (∀ x y : Fin 2, a (d2, x, y, f1) = -plaqCurlReal a (o23, x, y)) ∧
    (∀ x : Fin 2, a (d1, x, f1, f0) = -plaqCurlReal a (o12, x, f0)) ∧
    (∀ x : Fin 2, a (d1, x, f0, f1) = -plaqCurlReal a (o13, x, f0)) ∧
    (∀ x : Fin 2, a (d1, x, f1, f1) = -plaqCurlReal a (o12, x, f0) - plaqCurlReal a (o13, x, f1)) ∧
    (a (d0, f1, f0, f0) = -plaqCurlReal a (o01, f0, f0)) ∧
    (a (d0, f0, f1, f0) = -plaqCurlReal a (o02, f0, f0)) ∧
    (a (d0, f0, f0, f1) = -plaqCurlReal a (o03, f0, f0)) ∧
    (a (d0, f1, f1, f0) = -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o02, f1, f0)) ∧
    (a (d0, f1, f0, f1) = -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o03, f1, f0)) ∧
    (a (d0, f0, f1, f1) = -plaqCurlReal a (o02, f0, f0) - plaqCurlReal a (o03, f0, f1)) ∧
    (a (d0, f1, f1, f1) =
      -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o02, f1, f0) - plaqCurlReal a (o03, f1, f1)) := by
  have h2 : ∀ x y : Fin 2, a (d2, x, y, f1) = -plaqCurlReal a (o23, x, y) := by
    intro x y
    have t1 : a (d2, x, y, f0) = 0 := hG _ (by rfl)
    have t2 : a (d3, x, y, f1) = 0 := hG _ (by rfl)
    have t3 : a (d3, x, y, f0) = 0 := hG _ (by rfl)
    simp only [plaqCurlReal, plaqEdges, o23]
    linarith
  have h1_10 : ∀ x : Fin 2, a (d1, x, f1, f0) = -plaqCurlReal a (o12, x, f0) := by
    intro x
    have t1 : a (d1, x, f0, f0) = 0 := hG _ (by rfl)
    have t2 : a (d2, x, f1, f0) = 0 := hG _ (by rfl)
    have t3 : a (d2, x, f0, f0) = 0 := hG _ (by rfl)
    simp only [plaqCurlReal, plaqEdges, o12]
    linarith
  have h1_01 : ∀ x : Fin 2, a (d1, x, f0, f1) = -plaqCurlReal a (o13, x, f0) := by
    intro x
    have t1 : a (d1, x, f0, f0) = 0 := hG _ (by rfl)
    have t2 : a (d3, x, f1, f0) = 0 := hG _ (by rfl)
    have t3 : a (d3, x, f0, f0) = 0 := hG _ (by rfl)
    simp only [plaqCurlReal, plaqEdges, o13]
    linarith
  have h1_11 : ∀ x : Fin 2,
      a (d1, x, f1, f1) = -plaqCurlReal a (o12, x, f0) - plaqCurlReal a (o13, x, f1) := by
    intro x
    have hb := h1_10 x
    have t2 : a (d3, x, f1, f1) = 0 := hG _ (by rfl)
    have t3 : a (d3, x, f0, f1) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o13, x, f1) =
        a (d1, x, f1, f0) + a (d3, x, f1, f1) - a (d1, x, f1, f1) - a (d3, x, f0, f1) := rfl
    linarith
  have h0_100 : a (d0, f1, f0, f0) = -plaqCurlReal a (o01, f0, f0) := by
    have t1 : a (d0, f0, f0, f0) = 0 := hG _ (by rfl)
    have t2 : a (d1, f1, f0, f0) = 0 := hG _ (by rfl)
    have t3 : a (d1, f0, f0, f0) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o01, f0, f0) =
        a (d0, f0, f0, f0) + a (d1, f1, f0, f0) - a (d0, f1, f0, f0) - a (d1, f0, f0, f0) := rfl
    linarith
  have h0_010 : a (d0, f0, f1, f0) = -plaqCurlReal a (o02, f0, f0) := by
    have t1 : a (d0, f0, f0, f0) = 0 := hG _ (by rfl)
    have t2 : a (d2, f1, f0, f0) = 0 := hG _ (by rfl)
    have t3 : a (d2, f0, f0, f0) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o02, f0, f0) =
        a (d0, f0, f0, f0) + a (d2, f1, f0, f0) - a (d0, f0, f1, f0) - a (d2, f0, f0, f0) := rfl
    linarith
  have h0_001 : a (d0, f0, f0, f1) = -plaqCurlReal a (o03, f0, f0) := by
    have t1 : a (d0, f0, f0, f0) = 0 := hG _ (by rfl)
    have t2 : a (d3, f1, f0, f0) = 0 := hG _ (by rfl)
    have t3 : a (d3, f0, f0, f0) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o03, f0, f0) =
        a (d0, f0, f0, f0) + a (d3, f1, f0, f0) - a (d0, f0, f0, f1) - a (d3, f0, f0, f0) := rfl
    linarith
  have h0_110 : a (d0, f1, f1, f0) = -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o02, f1, f0) := by
    have t2 : a (d2, f1, f1, f0) = 0 := hG _ (by rfl)
    have t3 : a (d2, f0, f1, f0) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o02, f1, f0) =
        a (d0, f1, f0, f0) + a (d2, f1, f1, f0) - a (d0, f1, f1, f0) - a (d2, f0, f1, f0) := rfl
    linarith
  have h0_101 : a (d0, f1, f0, f1) = -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o03, f1, f0) := by
    have t2 : a (d3, f1, f1, f0) = 0 := hG _ (by rfl)
    have t3 : a (d3, f0, f1, f0) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o03, f1, f0) =
        a (d0, f1, f0, f0) + a (d3, f1, f1, f0) - a (d0, f1, f0, f1) - a (d3, f0, f1, f0) := rfl
    linarith
  have h0_011 : a (d0, f0, f1, f1) = -plaqCurlReal a (o02, f0, f0) - plaqCurlReal a (o03, f0, f1) := by
    have t2 : a (d3, f1, f0, f1) = 0 := hG _ (by rfl)
    have t3 : a (d3, f0, f0, f1) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o03, f0, f1) =
        a (d0, f0, f1, f0) + a (d3, f1, f0, f1) - a (d0, f0, f1, f1) - a (d3, f0, f0, f1) := rfl
    linarith
  have h0_111 : a (d0, f1, f1, f1) =
      -plaqCurlReal a (o01, f0, f0) - plaqCurlReal a (o02, f1, f0) - plaqCurlReal a (o03, f1, f1) := by
    have t2 : a (d3, f1, f1, f1) = 0 := hG _ (by rfl)
    have t3 : a (d3, f0, f1, f1) = 0 := hG _ (by rfl)
    have hp : plaqCurlReal a (o03, f1, f1) =
        a (d0, f1, f1, f0) + a (d3, f1, f1, f1) - a (d0, f1, f1, f1) - a (d3, f0, f1, f1) := rfl
    linarith
  exact ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩

private lemma sum_fin24_plaq_eq (f : Plaq4 → ℝ) :
    ∑ p : Fin 24, f (plaqOfFin24 p) = ∑ p : Plaq4, f p :=
  Equiv.sum_comp plaqEquivFin24 f

private lemma sq_neg_sub2_le (x y : ℝ) : (-x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

private lemma sq_neg_sub3_le (x y z : ℝ) :
    (-x - y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma sum_plaq4_expand (f : Plaq4 → ℝ) :
    ∑ p : Plaq4, f p =
      f (o01, f0, f0) + f (o01, f0, f1) + f (o01, f1, f0) + f (o01, f1, f1) +
      f (o02, f0, f0) + f (o02, f0, f1) + f (o02, f1, f0) + f (o02, f1, f1) +
      f (o03, f0, f0) + f (o03, f0, f1) + f (o03, f1, f0) + f (o03, f1, f1) +
      f (o12, f0, f0) + f (o12, f0, f1) + f (o12, f1, f0) + f (o12, f1, f1) +
      f (o13, f0, f0) + f (o13, f0, f1) + f (o13, f1, f0) + f (o13, f1, f1) +
      f (o23, f0, f0) + f (o23, f0, f1) + f (o23, f1, f0) + f (o23, f1, f1) := by
  rw [← sum_fin24_plaq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f (o01, f0, f0) + (f (o01, f0, f1) + (f (o01, f1, f0) + (f (o01, f1, f1) +
      (f (o02, f0, f0) + (f (o02, f0, f1) + (f (o02, f1, f0) + (f (o02, f1, f1) +
      (f (o03, f0, f0) + (f (o03, f0, f1) + (f (o03, f1, f0) + (f (o03, f1, f1) +
      (f (o12, f0, f0) + (f (o12, f0, f1) + (f (o12, f1, f0) + (f (o12, f1, f1) +
      (f (o13, f0, f0) + (f (o13, f0, f1) + (f (o13, f1, f0) + (f (o13, f1, f1) +
      (f (o23, f0, f0) + (f (o23, f0, f1) + (f (o23, f1, f0) + f (o23, f1, f1))))))))))))))))))))))) = _
  ring

private lemma sum_fin17_expand (f : Fin 17 → ℝ) :
    ∑ i : Fin 17, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
      f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 +
      (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + f 16))))))))))))))) = _
  ring

/-- **Exact Scalar `ℓ²` Coercivity on the `17`-Dimensional Axial-Gauge Space:**
    `∑_{i : Fin 17} a(i)² ≤ 8 * ∑_{p : Plaq4} (d(extendAxial a)(p))²`. -/
theorem block_quad_form_scalar_coercive_l2 (a : Fin 17 → ℝ) :
    ∑ i : Fin 17, (a i) ^ 2 ≤ 8 * blockQuadFormReal (extendAxialScalar a) := by
  set u : Link4 → ℝ := extendAxialScalar a
  have hG : IsAxialGaugeReal u := extendAxialScalar_isAxial a
  rcases axial_free_link_reconstructions_real u hG with
    ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩
  have hfree : ∀ i : Fin 17, a i = u (freeLinkOfFin17 i) := fun i =>
    (extendAxialScalar_free a i).symm
  rw [sum_fin17_expand]
  simp only [hfree]
  change
    u (d0, f0, f0, f1) ^ 2 + u (d0, f0, f1, f0) ^ 2 + u (d0, f0, f1, f1) ^ 2 +
    u (d0, f1, f0, f0) ^ 2 + u (d0, f1, f0, f1) ^ 2 + u (d0, f1, f1, f0) ^ 2 +
    u (d0, f1, f1, f1) ^ 2 + u (d1, f0, f0, f1) ^ 2 + u (d1, f0, f1, f0) ^ 2 +
    u (d1, f0, f1, f1) ^ 2 + u (d1, f1, f0, f1) ^ 2 + u (d1, f1, f1, f0) ^ 2 +
    u (d1, f1, f1, f1) ^ 2 + u (d2, f0, f0, f1) ^ 2 + u (d2, f0, f1, f1) ^ 2 +
    u (d2, f1, f0, f1) ^ 2 + u (d2, f1, f1, f1) ^ 2 ≤ 8 * blockQuadFormReal u
  rw [h0_001, h0_010, h0_011, h0_100, h0_101, h0_110, h0_111,
      h1_01 f0, h1_10 f0, h1_11 f0, h1_01 f1, h1_10 f1, h1_11 f1,
      h2 f0 f0, h2 f0 f1, h2 f1 f0, h2 f1 f1]
  unfold blockQuadFormReal
  rw [sum_plaq4_expand]
  have b1 := sq_neg_sub2_le (plaqCurlReal u (o01, f0, f0)) (plaqCurlReal u (o02, f1, f0))
  have b2 := sq_neg_sub2_le (plaqCurlReal u (o01, f0, f0)) (plaqCurlReal u (o03, f1, f0))
  have b3 := sq_neg_sub2_le (plaqCurlReal u (o02, f0, f0)) (plaqCurlReal u (o03, f0, f1))
  have b4 := sq_neg_sub3_le (plaqCurlReal u (o01, f0, f0)) (plaqCurlReal u (o02, f1, f0))
    (plaqCurlReal u (o03, f1, f1))
  have b5 := sq_neg_sub2_le (plaqCurlReal u (o12, f0, f0)) (plaqCurlReal u (o13, f0, f1))
  have b6 := sq_neg_sub2_le (plaqCurlReal u (o12, f1, f0)) (plaqCurlReal u (o13, f1, f1))
  nlinarith [sq_nonneg (plaqCurlReal u (o01, f0, f0)),
    sq_nonneg (plaqCurlReal u (o01, f0, f1)),
    sq_nonneg (plaqCurlReal u (o01, f1, f0)),
    sq_nonneg (plaqCurlReal u (o01, f1, f1)),
    sq_nonneg (plaqCurlReal u (o02, f0, f0)),
    sq_nonneg (plaqCurlReal u (o02, f0, f1)),
    sq_nonneg (plaqCurlReal u (o02, f1, f0)),
    sq_nonneg (plaqCurlReal u (o02, f1, f1)),
    sq_nonneg (plaqCurlReal u (o03, f0, f0)),
    sq_nonneg (plaqCurlReal u (o03, f0, f1)),
    sq_nonneg (plaqCurlReal u (o03, f1, f0)),
    sq_nonneg (plaqCurlReal u (o03, f1, f1)),
    sq_nonneg (plaqCurlReal u (o12, f0, f0)),
    sq_nonneg (plaqCurlReal u (o12, f0, f1)),
    sq_nonneg (plaqCurlReal u (o12, f1, f0)),
    sq_nonneg (plaqCurlReal u (o12, f1, f1)),
    sq_nonneg (plaqCurlReal u (o13, f0, f0)),
    sq_nonneg (plaqCurlReal u (o13, f0, f1)),
    sq_nonneg (plaqCurlReal u (o13, f1, f0)),
    sq_nonneg (plaqCurlReal u (o13, f1, f1)),
    sq_nonneg (plaqCurlReal u (o23, f0, f0)),
    sq_nonneg (plaqCurlReal u (o23, f0, f1)),
    sq_nonneg (plaqCurlReal u (o23, f1, f0)),
    sq_nonneg (plaqCurlReal u (o23, f1, f1))]

private lemma single_plaq_sq_le (a : Link4 → ℝ) (p : Plaq4) :
    (plaqCurlReal a p) ^ 2 ≤ blockQuadFormReal a :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

private lemma two_plaq_sq_le (a : Link4 → ℝ) {p1 p2 : Plaq4} (hne : p1 ≠ p2) :
    (plaqCurlReal a p1) ^ 2 + (plaqCurlReal a p2) ^ 2 ≤ blockQuadFormReal a := by
  have hsub : ({p1, p2} : Finset Plaq4) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => sq_nonneg (plaqCurlReal a q))
  rwa [Finset.sum_pair hne] at hsum

private lemma three_plaq_sq_le (a : Link4 → ℝ) {p1 p2 p3 : Plaq4}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3) :
    (plaqCurlReal a p1) ^ 2 + (plaqCurlReal a p2) ^ 2 + (plaqCurlReal a p3) ^ 2 ≤
      blockQuadFormReal a := by
  have hsub : ({p1, p2, p3} : Finset Plaq4) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q _ _ => sq_nonneg (plaqCurlReal a q))
  have hmem : p1 ∉ ({p2, p3} : Finset Plaq4) := by simp [h12, h13]
  rw [Finset.sum_insert hmem, Finset.sum_pair h23] at hsum
  unfold blockQuadFormReal
  linarith

/-- **Exact Scalar `ℓ∞` Coercivity on the `17` Free Links:**
    For every free link `e : Fin 17`, `a(e)² ≤ 3 * Q_block(a)`. -/
theorem block_quad_form_scalar_coercive_linf (a : Fin 17 → ℝ) (e : Fin 17) :
    (a e) ^ 2 ≤ 3 * blockQuadFormReal (extendAxialScalar a) := by
  set u : Link4 → ℝ := extendAxialScalar a
  have hG : IsAxialGaugeReal u := extendAxialScalar_isAxial a
  rcases axial_free_link_reconstructions_real u hG with
    ⟨h2, h1_10, h1_01, h1_11, h0_100, h0_010, h0_001, h0_110, h0_101, h0_011, h0_111⟩
  have hQ_nn : 0 ≤ blockQuadFormReal u := blockQuadFormReal_nonneg u
  have b1 : ∀ p1 : Plaq4, (-plaqCurlReal u p1) ^ 2 ≤ 3 * blockQuadFormReal u := fun p1 => by
    have h := single_plaq_sq_le u p1
    nlinarith
  have b2 : ∀ p1 p2 : Plaq4, p1 ≠ p2 →
      (-plaqCurlReal u p1 - plaqCurlReal u p2) ^ 2 ≤ 3 * blockQuadFormReal u := fun p1 p2 hne => by
    have hcs := sq_neg_sub2_le (plaqCurlReal u p1) (plaqCurlReal u p2)
    have hle := two_plaq_sq_le u hne
    linarith
  have b3 : ∀ p1 p2 p3 : Plaq4, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      (-plaqCurlReal u p1 - plaqCurlReal u p2 - plaqCurlReal u p3) ^ 2 ≤
        3 * blockQuadFormReal u := fun p1 p2 p3 h12 h13 h23 => by
    have hcs := sq_neg_sub3_le (plaqCurlReal u p1) (plaqCurlReal u p2) (plaqCurlReal u p3)
    have hle := three_plaq_sq_le u h12 h13 h23
    linarith
  have heq : a e = u (freeLinkOfFin17 e) := (extendAxialScalar_free a e).symm
  rw [heq]
  fin_cases e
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

lemma blockQuadForm3_eq_sum_color (A : Fin 17 → Fin 3 → ℝ) :
    blockQuadForm3 A =
      ∑ c : Fin 3, blockQuadFormReal (extendAxialScalar (fun e => A e c)) := by
  unfold blockQuadForm3 blockQuadFormReal plaqCurl3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_fin24_plaq_eq (fun p => (plaqCurlReal (extendAxialScalar (fun e => A e c)) p) ^ 2)

/-- **Exact 4D `2⁴` Block `su(2) ≅ ℝ³` `ℓ²` Quadratic Coercivity:**
    For ALL Lie-algebra fields `A : Fin 17 → Fin 3 → ℝ` on the 17 free links,
    `blockL2NormSq A ≤ 8 * blockQuadForm3 A` (spectral gap `λ_min ≥ 1/8`). -/
theorem block_quad_form3_coercive_l2 (A : Fin 17 → Fin 3 → ℝ) :
    blockL2NormSq A ≤ 8 * blockQuadForm3 A := by
  unfold blockL2NormSq
  rw [Finset.sum_comm, blockQuadForm3_eq_sum_color, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => block_quad_form_scalar_coercive_l2 (fun e => A e c)

/-- **Exact 4D `2⁴` Block `su(2) ≅ ℝ³` `ℓ∞` Quadratic Coercivity:**
    For ALL Lie-algebra fields `A : Fin 17 → Fin 3 → ℝ` and EVERY free link `e : Fin 17`,
    `∑ c : Fin 3, (A e c)² ≤ 3 * blockQuadForm3 A`. -/
theorem block_quad_form3_coercive_linf (A : Fin 17 → Fin 3 → ℝ) (e : Fin 17) :
    ∑ c : Fin 3, (A e c) ^ 2 ≤ 3 * blockQuadForm3 A := by
  rw [blockQuadForm3_eq_sum_color, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => block_quad_form_scalar_coercive_linf (fun i => A i c) e

/-- **Strict Positive Definiteness of the 4D `2⁴` `su(2)` Block Quadratic Form:**
    `blockQuadForm3 A = 0 ↔ ∀ e c, A e c = 0`. -/
theorem block_quad_form3_pos_def (A : Fin 17 → Fin 3 → ℝ) :
    blockQuadForm3 A = 0 ↔ ∀ (e : Fin 17) (c : Fin 3), A e c = 0 := by
  constructor
  · intro hQ e c
    have hlinf := block_quad_form3_coercive_linf A e
    rw [hQ, mul_zero] at hlinf
    have hc_le : (A e c) ^ 2 ≤ ∑ c' : Fin 3, (A e c') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    have hsq0 : (A e c) ^ 2 = 0 := le_antisymm (le_trans hc_le hlinf) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  · intro h0
    unfold blockQuadForm3 plaqCurl3
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => ?_
    have hext : extendAxialScalar (fun e => A e c) = fun _ => 0 := by
      funext e
      unfold extendAxialScalar
      cases fin17OfLink e with
      | none => rfl
      | some i => exact h0 i c
    rw [hext]
    simp [plaqCurlReal]

-- ============================================================================
-- Section 4: Derived Explicit 4D Large-Field Peierls Suppression (`c = 1/6`,
--            `c = δ² / 3`) & Direct Plug-In to Balaban / PhysicalBlockSpin RG
-- ============================================================================

/-- Continuous `SU(2)` Wilson defect action on the 24 internal plaquettes of
    the 4D `2⁴` block: `∑_{p : Plaq4} (1 - halfTr (U_p))`. -/
def blockWilsonDefect (U : GaugeConfig block2x2x2x2Lattice) : ℝ :=
  ∑ p : Plaq4, (1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p))

/-- **Exact Nonlinear Continuous `SU(2)` Block Boltzmann Domination:**
    For EVERY `U : GaugeConfig block2x2x2x2Lattice` (with no small-field
    restriction!) and every `β ≥ 0`,
    `exp (-β * blockWilsonDefect U) ≤ exp (-(β / 2) * ∑ p, vecNormSq (U_p))`. -/
theorem block_wilson_boltzmann_le_vecNormSq
    (U : GaugeConfig block2x2x2x2Lattice) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * blockWilsonDefect U) ≤
      Real.exp (-(β / 2) * ∑ p : Plaq4, vecNormSq (plaqHolonomy block2x2x2x2Lattice U p)) := by
  apply Real.exp_le_exp.mpr
  have hsum :
      (∑ p : Plaq4, vecNormSq (plaqHolonomy block2x2x2x2Lattice U p)) / 2 ≤
        blockWilsonDefect U := by
    unfold blockWilsonDefect
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun p _ => wilson_action_lower_bound_universal _
  nlinarith

/-- **Derived Explicit 4D Large-Field Peierls Exponential Bound (`c = 1/6`):**
    Whenever any dynamical link `e : Fin 17` in the `2⁴` block exceeds the
    large-field threshold `‖A e‖² ≥ δ²`, the quadratic block Boltzmann factor
    satisfies the explicit exponential Peierls suppression
    `exp (-(β / 2) * blockQuadForm3 A) ≤ exp (-(β * δ²) / 6)` for all `β ≥ 0`. -/
theorem block_large_field_peierls_exp_bound
    (A : Fin 17 → Fin 3 → ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hlarge : ∃ e : Fin 17, δ ^ 2 ≤ ∑ c : Fin 3, (A e c) ^ 2) :
    Real.exp (-(β / 2) * blockQuadForm3 A) ≤ Real.exp (-(β * δ ^ 2) / 6) := by
  rcases hlarge with ⟨e, he⟩
  have hlinf := block_quad_form3_coercive_linf A e
  have hQ : δ ^ 2 ≤ 3 * blockQuadForm3 A := le_trans he hlinf
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Equivalent form of `block_large_field_peierls_exp_bound` stated with the
    Euclidean link norm `δ ≤ √(∑ c, (A e c)²)`. -/
theorem block_large_field_peierls_exp_bound_norm
    (A : Fin 17 → Fin 3 → ℝ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hlarge : ∃ e : Fin 17, δ ≤ Real.sqrt (∑ c : Fin 3, (A e c) ^ 2)) :
    Real.exp (-(β / 2) * blockQuadForm3 A) ≤ Real.exp (-(β * δ ^ 2) / 6) := by
  refine block_large_field_peierls_exp_bound A hβ ?_
  rcases hlarge with ⟨e, he⟩
  refine ⟨e, ?_⟩
  have hnn : 0 ≤ ∑ c : Fin 3, (A e c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : δ ^ 2 ≤ (Real.sqrt (∑ c : Fin 3, (A e c) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hδ he 2
  rwa [Real.sq_sqrt hnn] at hsq

/-- **Derived Explicit Running-Coupling Peierls Bound (`β = 2 / g_k²`, `c = δ² / 3`):**
    Evaluating `β = 2 / g_k²` (`g_k² > 0`) directly yields
    `exp (-(1 / g_k²) * blockQuadForm3 A) ≤ exp (-(δ² / 3) / g_k²)`,
    deriving the explicit Peierls constant `c = δ² / 3 > 0` feeding
    `BalabanSmallLargeFieldRG.summable_largeFieldErr`. -/
theorem block_large_field_peierls_coupling_bound
    (A : Fin 17 → Fin 3 → ℝ) {gSqVal δ : ℝ} (hg : 0 < gSqVal)
    (hlarge : ∃ e : Fin 17, δ ^ 2 ≤ ∑ c : Fin 3, (A e c) ^ 2) :
    Real.exp (-(1 / gSqVal) * blockQuadForm3 A) ≤ Real.exp (-(δ ^ 2 / 3) / gSqVal) := by
  have hβ : 0 ≤ 2 / gSqVal := by positivity
  have hbase := block_large_field_peierls_exp_bound A hβ hlarge
  have hlhs : -(2 / gSqVal / 2) * blockQuadForm3 A = -(1 / gSqVal) * blockQuadForm3 A := by
    field_simp [hg.ne']
  have hrhs : -(2 / gSqVal * δ ^ 2) / 6 = -(δ ^ 2 / 3) / gSqVal := by
    field_simp [hg.ne']
    ring
  rw [hlhs, hrhs] at hbase
  exact hbase

/-- Derived Peierls suppression constant `c(δ) = δ² / 3` from 4D `2⁴` block coercivity. -/
noncomputable def derivedPeierlsConst (δ : ℝ) : ℝ := δ ^ 2 / 3

theorem derivedPeierlsConst_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < derivedPeierlsConst δ := by
  unfold derivedPeierlsConst
  positivity

/-- **Direct Plug-In to `BalabanSmallLargeFieldRG`:**
    With the derived 4D `2⁴` block Peierls constant `c = δ² / 3 > 0`, the
    dyadic large-field Peierls series `∑_k exp (-(δ² / 3) / g_k²)` for 4D `SU(2)`
    (`b₀ = ymBeta0 2`) is summable with exact closed-form geometric sum. -/
theorem derived_peierls_summable_largeFieldErr
    {δ g₀Sq : ℝ} (hδ : 0 < δ) (hg : 0 < g₀Sq) :
    Summable (fun k : ℕ => Real.exp (-derivedPeierlsConst δ / gSq (ymBeta0 2) g₀Sq k)) ∧
    (∑' k : ℕ, Real.exp (-derivedPeierlsConst δ / gSq (ymBeta0 2) g₀Sq k)) =
      Real.exp (-derivedPeierlsConst δ / g₀Sq) /
        (1 - Real.exp (-2 * derivedPeierlsConst δ * ymBeta0 2 * Real.log 2)) :=
  ⟨summable_largeFieldErr (derivedPeierlsConst_pos hδ) ymBeta0_two_pos hg,
   tsum_largeFieldErr (derivedPeierlsConst_pos hδ) ymBeta0_two_pos hg⟩

/-- **Direct Plug-In to `PhysicalBlockSpinRG.su2_blockSpin_rg_uniform_bound_and_mass_gap_survival`:**
    Instantiates the full 4D `SU(2)` block-spin RG uniform effective-action bound,
    UV convergence `effNorm w (R k) → 0`, and continuum mass-gap survival using
    the derived 4D `2⁴` block Peierls constant `c = δ² / 3 > 0`. -/
theorem derived_peierls_su2_blockSpin_rg_survival
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {Δ : ι → ℕ} (hΔ : ∀ i, 2 ≤ Δ i)
    {C_fluct C_pert C_lf δ g₀Sq : ℝ}
    (hCp : 0 ≤ C_pert) (hClf : 0 ≤ C_lf)
    (hδ : 0 < δ) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, PhysicalBlockSpinRG.contractionFactor C_fluct (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      (∀ k ≥ k₀, balabanErr C_pert C_lf (derivedPeierlsConst δ) (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      (∀ (R : ℕ → (ι → ℝ)) (M : ℕ → ι → ι → ℝ) (rem : ℕ → ι → ℝ),
        (∀ k, R (k + 1) = PhysicalBlockSpinRG.rgEffStep Δ (M k) (rem k) (R k)) →
        (∀ k i, ∑ j : ι, |M k i j| * w j ≤ C_fluct * gSq (ymBeta0 2) g₀Sq k * w i) →
        (∀ k i, |rem k i| ≤ balabanErr C_pert C_lf (derivedPeierlsConst δ) (ymBeta0 2) g₀Sq k * w i) →
        (∀ k ≥ k₀,
          PhysicalBlockSpinRG.effNorm w (R k) ≤
            PhysicalBlockSpinRG.effNorm w (R k₀) +
              ∑' j : ℕ, balabanErr C_pert C_lf (derivedPeierlsConst δ) (ymBeta0 2) g₀Sq (k₀ + j)) ∧
        Tendsto (fun k => PhysicalBlockSpinRG.effNorm w (R k)) atTop (𝓝 0)) ∧
      (∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k, 0 ≤ ε k) →
        (∀ k, ε k ≤ balabanErr C_pert C_lf (derivedPeierlsConst δ) (ymBeta0 2) g₀Sq k) →
        (∀ k, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k) :=
  PhysicalBlockSpinRG.su2_blockSpin_rg_uniform_bound_and_mass_gap_survival
    hw hΔ hCp hClf (derivedPeierlsConst_pos hδ) hg

-- ============================================================================
-- Section 5: Axiom Audit on All Headline Theorems
-- ============================================================================

#print axioms wilson_action_lower_bound_universal
#print axioms wilson_action_lower_bound_neg_hemisphere
#print axioms wilson_boltzmann_le_gaussian
#print axioms wilson_quartic_remainder_hemisphere
#print axioms wilson_quartic_remainder_small_field
#print axioms vecPart_mul
#print axioms normSq3_bchRem2_le
#print axioms plaq_bch_commutator_remainder_bound
#print axioms block2x2x2x2_counts
#print axioms plaqCurl3_of_grad_eq_zero
#print axioms block_quad_form3_coercive_l2
#print axioms block_quad_form3_coercive_linf
#print axioms block_quad_form3_pos_def
#print axioms block_wilson_boltzmann_le_vecNormSq
#print axioms block_large_field_peierls_exp_bound
#print axioms block_large_field_peierls_exp_bound_norm
#print axioms block_large_field_peierls_coupling_bound
#print axioms derived_peierls_summable_largeFieldErr
#print axioms derived_peierls_su2_blockSpin_rg_survival

end MathIR.YM.SU2SmallFieldQuadraticCoercivity
