/-
  MathIR/YM/SU2SixStapleWilsonMarginal.lean
  -----------------------------------------
  Exact Six-Staple Effective Potential, Strict Convexity of the Continuous `S³` Free Energy,
  and External-Lattice Remainder Perturbation Bounds directly from the Physical 4D `SU(2)`
  Wilson Lattice Gauge Measure (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses Priority B of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Category C):
  deriving the exact six-staple effective potential `V_eff(S) = -log c₀(β ‖W(S)‖)` and the
  external-lattice remainder decomposition `V_total = V_elem + R_Λ` directly from the actual
  physical `SU(2)` Wilson measure in `MathIR.YM.SU2PhysicalWilsonMeasure` (with zero synthetic
  independent-staple substitution), and connecting them directly to the continuous Holley–Stroock
  Poincaré perturbation theorem in `MathIR.YM.CoarseBlockHolleyStroockBridge`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact 6-Staple Quaternion Sum, Pairwise Overlap Identity & Polar Decomposition:**
     - `sixStapleSum S := ∑ i : Fin 6, (S i).val` and
       `sixStapleFieldNorm S := Real.sqrt (sixStapleSum S).normSq`.
     - `sixStapleSum_normSq_eq_sum_overlap` & `sixStapleSum_normSq_eq_overlap` (EXACT, zero
       approximation):
       `(sixStapleSum S).normSq = 6 + ∑ i : Fin 6, ∑ j : Fin 6, if i = j then 0 else halfTr (S i * (S j)⁻¹)`.
     - `sixStapleFieldNorm_bounds` & `sixStapleFieldNorm_aligned`:
       `0 ≤ sixStapleFieldNorm S ≤ 6`, sharp and attained when all 6 staples align (`S i = V`).
     - `sixStapleFieldNorm_gauge_invariant`: exact invariance under endpoint gauge transformations
       `S i ↦ g₀ * S i * g₁⁻¹`.
     - `sixStaple_action_eq_re` & `sixStaple_action_eq_polar`:
       `∑ i : Fin 6, halfTr (u * S i) = (u.val * sixStapleSum S).re = sixStapleFieldNorm S * halfTr (u * polarUnit (sixStapleSum S) hW)`.
  2. **Exact Single-Link Integration & Strict Convexity of `s3FreeEnergy`:**
     - `s3FreeEnergy z := Real.log (s3Moment z 0)` and
       `sixStapleEffPotential β S := -s3FreeEnergy (β * sixStapleFieldNorm S)`.
     - `s3Moment_hasDerivAt` & `s3Moment_zero_hasDerivAt`: exact differentiation under the
       continuous `S³` integral sign (`HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z`).
     - `s3FreeEnergy_hasDerivAt`: `HasDerivAt s3FreeEnergy (s3Moment z 1 / s3Moment z 0) z`,
       with exact bounds `-1 < m₁/m₀ < 1` for all `z : ℝ` (`s3Moment_ratio_mem_Ioo`) and
       `0 < m₁/m₀` for `z > 0` (`s3Moment_ratio_pos_of_pos`).
     - `s3FreeEnergy_second_deriv_hasDerivAt`, `s3Moment_var_numer_pos`,
       `s3FreeEnergy_second_deriv_pos`, and `s3FreeEnergy_strictConvexOn`:
       strict positivity of the conditional variance `(m₂ m₀ - m₁²) / m₀² > 0` for all `z : ℝ`,
       proving `StrictConvexOn ℝ Set.univ s3FreeEnergy`.
     - `sixStaple_marginal_exact_integration`: under any right-invariant Haar measure `μH`
       satisfying `HasWeylSemicircleLaw μH`, integrating out the central link `u : SU2` from
       `exp(β * ∑ i : Fin 6, halfTr (u * S i))` yields EXACTLY
       `(2 / Real.pi) * Real.exp (-sixStapleEffPotential β S)` (unconditionally for all `S`,
       including `sixStapleSum S = 0`).
  3. **Exact Oscillation Bounds on `V_eff` and External-Lattice Remainder `R_Λ`:**
     - `s3FreeEnergy_lipschitz` & `sixStapleEffPotential_oscillation`:
       for `0 ≤ β`, `0 ≤ s3FreeEnergy (β * sixStapleFieldNorm S) - s3FreeEnergy 0 ≤ 6 * β`,
       so `V_eff` has sharp oscillation `≤ 6 * |β|` (`sixStapleEffPotential_bounds`).
     - `SixStapleExternalSplit`, `extPartitionZ`, `extRemainderPotential`, `totalEffPotential`:
       exact decomposition `V_total = V_elem + R_Λ` for a finite `SU(2)` lattice split into
       6 central plaquettes and `P_ext` external plaquettes (`wilsonAction_eq_jointWilsonAction_of_partition`),
       with exact marginal integration `sixStaple_joint_marginal_exact_decomposition` via Fubini.
     - `extRemainderPotential_bounds` & `extRemainderPotential_oscillation`:
       `-|β| * P_ext ≤ R_Λ ≤ |β| * P_ext`, hence oscillation `≤ 2 * |β| * P_ext`.
     - `sixStaple_remainder_holley_stroock_poincare` & `sixStaple_full_marginal_holley_stroock_poincare`:
       explicit Holley–Stroock Poincaré variance perturbation bounds on the 6-staple marginal
       from `CoarseBlockHolleyStroock.holley_stroock_poincare`, both for perturbing `μ_elem`
       by `R_Λ` (factor `exp(2 * |β| * P_ext)`) and for perturbing flat boundary Haar `μ_bdy`
       by `V_total = V_elem + R_Λ` (factor `exp(2 * |β| * (3 + P_ext))`).

  `what_it_does_not_establish`:
  - The external-lattice remainder oscillation bound `2 * |β| * P_ext` grows linearly with the
    number `P_ext` of external plaquettes (a volume-dependent crude Holley–Stroock bound); it
    does NOT yet establish a volume-uniform (`P_ext`-independent) bound on `osc(R_Λ)` or
    connected multi-staple cluster decay of `R_Λ` as `Λ ↑ ℤ⁴`.
  - Does NOT yet prove the elementary 6-staple Poincaré constant `C_elem` (e.g. `Λ_6 ≥ 139/54`)
    directly on the continuous `SU(2)^6` marginal `μ_elem` or bound the mixed Hessian of `R_Λ`.
  - Inherits the `HasWeylSemicircleLaw μH` hypothesis from `SU2PhysicalWilsonMeasure` (equating
    `s3HypersphericalMeasure` with the bi-invariant `Measure.haarMeasure` on `SU2` remains open).
  - Does NOT establish the infinite-volume limit, continuum scaling, or mass gap of 4D `SU(2)`
    Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.CoarseBlockHolleyStroockBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.CoarseBlockHolleyStroock

namespace MathIR.YM.SU2SixStapleMarginal

noncomputable section

-- ============================================================================
-- Section 1: Exact 6-Staple Quaternion Sum, Pairwise Overlap & Polar Form
-- ============================================================================

/-- Exact quaternion sum `W(S) = ∑_{i=0}^5 S_i ∈ ℍ` of 6 physical `SU(2)` staples. -/
def sixStapleSum (S : Fin 6 → SU2) : Quaternion ℝ :=
  ∑ i : Fin 6, (S i).val

/-- Exact effective field magnitude `‖W(S)‖ = √(W(S).normSq)` of 6 physical `SU(2)` staples. -/
noncomputable def sixStapleFieldNorm (S : Fin 6 → SU2) : ℝ :=
  Real.sqrt (sixStapleSum S).normSq

lemma continuous_sixStapleSum : Continuous sixStapleSum := by
  unfold sixStapleSum
  exact continuous_finsetSum Finset.univ fun i _ => SU2.continuous_val.comp (continuous_apply i)

lemma continuous_quaternion_normSq : Continuous (fun q : Quaternion ℝ => q.normSq) := by
  have h : (fun q : Quaternion ℝ => q.normSq) =
      fun q => q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    funext q
    exact Quaternion.normSq_def' q
  rw [h]
  exact (((Quaternion.continuous_re.pow 2).add
    (Quaternion.continuous_imI.pow 2)).add
    (Quaternion.continuous_imJ.pow 2)).add
    (Quaternion.continuous_imK.pow 2)

lemma continuous_sixStapleFieldNorm : Continuous sixStapleFieldNorm :=
  Real.continuous_sqrt.comp (continuous_quaternion_normSq.comp continuous_sixStapleSum)

private lemma quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quaternion_imI_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).imI = ∑ i ∈ s, (f i).imI := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quaternion_imJ_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).imJ = ∑ i ∈ s, (f i).imJ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quaternion_imK_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (∑ i ∈ s, f i).imK = ∑ i ∈ s, (f i).imK := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sixStapleSum_re (S : Fin 6 → SU2) :
    (sixStapleSum S).re = ∑ i : Fin 6, coord (S i) 0 := by
  unfold sixStapleSum
  rw [quaternion_re_sum]
  rfl

private lemma sixStapleSum_imI (S : Fin 6 → SU2) :
    (sixStapleSum S).imI = ∑ i : Fin 6, coord (S i) 1 := by
  unfold sixStapleSum
  rw [quaternion_imI_sum]
  rfl

private lemma sixStapleSum_imJ (S : Fin 6 → SU2) :
    (sixStapleSum S).imJ = ∑ i : Fin 6, coord (S i) 2 := by
  unfold sixStapleSum
  rw [quaternion_imJ_sum]
  rfl

private lemma sixStapleSum_imK (S : Fin 6 → SU2) :
    (sixStapleSum S).imK = ∑ i : Fin 6, coord (S i) 3 := by
  unfold sixStapleSum
  rw [quaternion_imK_sum]
  rfl

/-- **Exact Pairwise Overlap Identity (Full Double Sum):**
    `(sixStapleSum S).normSq = ∑ i : Fin 6, ∑ j : Fin 6, halfTr (S i * (S j)⁻¹)`. -/
theorem sixStapleSum_normSq_eq_sum_overlap (S : Fin 6 → SU2) :
    (sixStapleSum S).normSq = ∑ i : Fin 6, ∑ j : Fin 6, halfTr (S i * (S j)⁻¹) := by
  rw [Quaternion.normSq_def', sixStapleSum_re, sixStapleSum_imI, sixStapleSum_imJ,
    sixStapleSum_imK]
  have hcoord :
      (∑ i : Fin 6, coord (S i) 0) ^ 2 +
      (∑ i : Fin 6, coord (S i) 1) ^ 2 +
      (∑ i : Fin 6, coord (S i) 2) ^ 2 +
      (∑ i : Fin 6, coord (S i) 3) ^ 2 =
        ∑ μ : Fin 4, (∑ i : Fin 6, coord (S i) μ) * (∑ j : Fin 6, coord (S j) μ) := by
    rw [Fin.sum_univ_four]
    ring
  rw [hcoord]
  have hmul : ∀ μ : Fin 4,
      (∑ i : Fin 6, coord (S i) μ) * (∑ j : Fin 6, coord (S j) μ) =
        ∑ i : Fin 6, ∑ j : Fin 6, coord (S i) μ * coord (S j) μ := by
    intro μ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (halfTr_mul_inv_eq_dot (S i) (S j)).symm

/-- **Exact 6-Staple Pairwise Overlap Identity (Diagonal + Off-Diagonal):**
    `(sixStapleSum S).normSq = 6 + ∑ i : Fin 6, ∑ j : Fin 6, if i = j then 0 else halfTr (S i * (S j)⁻¹)`.
    Zero approximation: holds identically for all 6 physical `SU(2)` staples. -/
theorem sixStapleSum_normSq_eq_overlap (S : Fin 6 → SU2) :
    (sixStapleSum S).normSq =
      6 + ∑ i : Fin 6, ∑ j : Fin 6, if i = j then 0 else halfTr (S i * (S j)⁻¹) := by
  rw [sixStapleSum_normSq_eq_sum_overlap]
  have hsplit : ∀ i : Fin 6,
      (∑ j : Fin 6, halfTr (S i * (S j)⁻¹)) =
        1 + ∑ j : Fin 6, if i = j then 0 else halfTr (S i * (S j)⁻¹) := by
    intro i
    have hrew : (fun j : Fin 6 => halfTr (S i * (S j)⁻¹)) =
        fun j : Fin 6 => (if i = j then (1 : ℝ) else 0) +
          (if i = j then 0 else halfTr (S i * (S j)⁻¹)) := by
      funext j
      split_ifs with hij
      · subst hij; simp
      · simp
    rw [hrew, Finset.sum_add_distrib]
    simp
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp

/-- **Sharp Physical Field-Magnitude Bounds:** `0 ≤ sixStapleFieldNorm S ≤ 6` for all `S`. -/
theorem sixStapleFieldNorm_bounds (S : Fin 6 → SU2) :
    0 ≤ sixStapleFieldNorm S ∧ sixStapleFieldNorm S ≤ 6 := by
  constructor
  · exact Real.sqrt_nonneg _
  · unfold sixStapleFieldNorm
    have hle : (sixStapleSum S).normSq ≤ 6 ^ 2 := by
      rw [sixStapleSum_normSq_eq_sum_overlap]
      calc
        ∑ i : Fin 6, ∑ j : Fin 6, halfTr (S i * (S j)⁻¹)
            ≤ ∑ _i : Fin 6, ∑ _j : Fin 6, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              exact (halfTr_mem_Icc (S i * (S j)⁻¹)).2
        _ = 6 ^ 2 := by norm_num
    calc
      Real.sqrt (sixStapleSum S).normSq ≤ Real.sqrt (6 ^ 2) := Real.sqrt_le_sqrt hle
      _ = 6 := Real.sqrt_sq (by norm_num)

/-- **Sharpness Witness:** when all 6 staples align (`S i = V`), `sixStapleFieldNorm = 6`. -/
theorem sixStapleFieldNorm_aligned (V : SU2) :
    sixStapleFieldNorm (fun _ => V) = 6 := by
  unfold sixStapleFieldNorm
  rw [sixStapleSum_normSq_eq_sum_overlap]
  have h36 : (∑ _i : Fin 6, ∑ _j : Fin 6, halfTr (V * V⁻¹)) = (6 : ℝ) ^ 2 := by
    simp
    norm_num
  rw [h36, Real.sqrt_sq (by norm_num)]

/-- **Exact Local Gauge Invariance of the 6-Staple Field Magnitude:**
    under endpoint gauge transformations `S i ↦ g₀ * S i * g₁⁻¹`, `‖W(S)‖` is unchanged. -/
theorem sixStapleFieldNorm_gauge_invariant (g₀ g₁ : SU2) (S : Fin 6 → SU2) :
    sixStapleFieldNorm (fun i => g₀ * S i * g₁⁻¹) = sixStapleFieldNorm S := by
  unfold sixStapleFieldNorm
  congr 1
  rw [sixStapleSum_normSq_eq_sum_overlap, sixStapleSum_normSq_eq_sum_overlap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hconj : (g₀ * S i * g₁⁻¹) * (g₀ * S j * g₁⁻¹)⁻¹ = g₀ * (S i * (S j)⁻¹) * g₀⁻¹ := by
    group
  rw [hconj, halfTr_conj]

/-- **Exact Single-Link 6-Plaquette Action as Quaternion Real Part:**
    `∑ i : Fin 6, halfTr (u * S i) = (u.val * sixStapleSum S).re`. -/
theorem sixStaple_action_eq_re (u : SU2) (S : Fin 6 → SU2) :
    ∑ i : Fin 6, halfTr (u * S i) = (u.val * sixStapleSum S).re := by
  unfold sixStapleSum
  rw [Finset.mul_sum, quaternion_re_sum]
  rfl

/-- **Exact Polar Form of the Single-Link 6-Plaquette Action:**
    when `sixStapleSum S ≠ 0`,
    `∑ i : Fin 6, halfTr (u * S i) = sixStapleFieldNorm S * halfTr (u * polarUnit (sixStapleSum S) hW)`. -/
theorem sixStaple_action_eq_polar (u : SU2) (S : Fin 6 → SU2) (hW : sixStapleSum S ≠ 0) :
    ∑ i : Fin 6, halfTr (u * S i) =
      sixStapleFieldNorm S * halfTr (u * polarUnit (sixStapleSum S) hW) := by
  rw [sixStaple_action_eq_re, su2_staple_polar u (sixStapleSum S) hW]
  rfl

-- ============================================================================
-- Section 2: Exact Single-Link Integration & Strict Convexity of `s3FreeEnergy`
-- ============================================================================

/-- Continuous `S³` single-link free energy `F(z) = log (s3Moment z 0)`. -/
noncomputable def s3FreeEnergy (z : ℝ) : ℝ :=
  Real.log (s3Moment z 0)

/-- Exact integrated 6-staple effective potential `V_eff(β, S) = -log (s3Moment (β ‖W(S)‖) 0)`. -/
noncomputable def sixStapleEffPotential (β : ℝ) (S : Fin 6 → SU2) : ℝ :=
  -s3FreeEnergy (β * sixStapleFieldNorm S)

/-- **Exact Differentiation Under the Continuous `S³` Integral Sign (All Moments `k : ℕ`):**
    `d/dz [s3Moment z k] = s3Moment z (k + 1)` for every `z : ℝ`. -/
theorem s3Moment_hasDerivAt (k : ℕ) (z : ℝ) :
    HasDerivAt (fun t => s3Moment t k) (s3Moment z (k + 1)) z := by
  let F : ℝ → ℝ → ℝ := fun t x => x ^ k * s3Weight t x
  let F' : ℝ → ℝ → ℝ := fun t x => x ^ (k + 1) * s3Weight t x
  let bound : ℝ → ℝ := fun _ => Real.exp (|z| + 1)
  have hs : Metric.ball z 1 ∈ nhds z := Metric.ball_mem_nhds z zero_lt_one
  have hmeas : ∀ᶠ t in nhds z,
      AEStronglyMeasurable (F t) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    Filter.Eventually.of_forall fun t =>
      ((continuous_pow k).mul (s3Weight_continuous t)).aestronglyMeasurable
  have hint : IntervalIntegrable (F z) volume (-1) 1 := s3Moment_integrable z k (-1) 1
  have hmeas' : AEStronglyMeasurable (F' z) (volume.restrict (uIoc (-1 : ℝ) 1)) :=
    ((continuous_pow (k + 1)).mul (s3Weight_continuous z)).aestronglyMeasurable
  have hbound_le : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z 1,
      ‖F' t x‖ ≤ bound x := by
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hpow_le : |x ^ (k + 1)| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx_abs
    have hsqrt_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      calc
        Real.sqrt (1 - x ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
        _ = 1 := Real.sqrt_one
    have ht_abs : |t| ≤ |z| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have htri : |t| - |z| ≤ |t - z| := abs_sub_abs_le_abs_sub t z
      linarith
    have htx : t * x ≤ |z| + 1 := by
      calc
        t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul t x
        _ ≤ (|z| + 1) * 1 := mul_le_mul ht_abs hx_abs (abs_nonneg x) (by positivity)
        _ = |z| + 1 := mul_one _
    have hexp_le : Real.exp (t * x) ≤ Real.exp (|z| + 1) := Real.exp_le_exp.mpr htx
    have hwt_le : s3Weight t x ≤ Real.exp (|z| + 1) := by
      unfold s3Weight
      calc
        Real.exp (t * x) * Real.sqrt (1 - x ^ 2)
            ≤ Real.exp (|z| + 1) * 1 :=
              mul_le_mul hexp_le hsqrt_le (Real.sqrt_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (|z| + 1) := mul_one _
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_nonneg (s3Weight_nonneg t x)]
    calc
      |x ^ (k + 1)| * s3Weight t x
          ≤ 1 * Real.exp (|z| + 1) :=
            mul_le_mul hpow_le hwt_le (s3Weight_nonneg t x) zero_le_one
      _ = Real.exp (|z| + 1) := one_mul _
  have hbound_int : IntervalIntegrable bound volume (-1) 1 :=
    continuous_const.intervalIntegrable (-1) 1
  have hderiv : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z 1,
      HasDerivAt (fun u => F u x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t _ => ?_
    have hlin : HasDerivAt (fun u : ℝ => u * x) x t := by
      simpa using (hasDerivAt_id t).mul_const x
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * x)) (Real.exp (t * x) * x) t := hlin.exp
    have hmul : HasDerivAt (fun u : ℝ => x ^ k * (Real.exp (u * x) * Real.sqrt (1 - x ^ 2)))
        (x ^ k * ((Real.exp (t * x) * x) * Real.sqrt (1 - x ^ 2))) t :=
      (hexp.mul_const (Real.sqrt (1 - x ^ 2))).const_mul (x ^ k)
    have hval : x ^ k * ((Real.exp (t * x) * x) * Real.sqrt (1 - x ^ 2)) = F' t x := by
      simp only [F', s3Weight, pow_succ]
      ring
    rw [hval] at hmul
    exact hmul
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hmeas hint hmeas' hbound_le hbound_int hderiv).2

/-- **Exact First Derivative of the Single-Link Partition Function `s3Moment z 0`:** -/
theorem s3Moment_zero_hasDerivAt (z : ℝ) :
    HasDerivAt (fun t => s3Moment t 0) (s3Moment z 1) z :=
  s3Moment_hasDerivAt 0 z

/-- **Exact First Derivative of `s3FreeEnergy`:**
    `d/dz [log (s3Moment z 0)] = s3Moment z 1 / s3Moment z 0`. -/
theorem s3FreeEnergy_hasDerivAt (z : ℝ) :
    HasDerivAt s3FreeEnergy (s3Moment z 1 / s3Moment z 0) z :=
  (s3Moment_zero_hasDerivAt z).log (ne_of_gt (s3Moment_zero_pos z))

lemma s3FreeEnergy_continuous : Continuous s3FreeEnergy :=
  continuous_iff_continuousAt.mpr fun z => (s3FreeEnergy_hasDerivAt z).continuousAt

lemma continuous_sixStapleEffPotential (β : ℝ) : Continuous (sixStapleEffPotential β) :=
  (s3FreeEnergy_continuous.comp (continuous_const.mul continuous_sixStapleFieldNorm)).neg

/-- **Strict Boundedness of the Tilted Mean (`-1 < m₁(z) / m₀(z) < 1`) for all `z : ℝ`:** -/
theorem s3Moment_ratio_mem_Ioo (z : ℝ) :
    -1 < s3Moment z 1 / s3Moment z 0 ∧ s3Moment z 1 / s3Moment z 0 < 1 := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  have hsub : 0 < s3Moment z 0 - s3Moment z 1 := by
    have hrew : s3Moment z 0 - s3Moment z 1 = ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight z x := by
      unfold s3Moment
      rw [← intervalIntegral.integral_sub (s3Moment_integrable z 0 (-1) 1)
        (s3Moment_integrable z 1 (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hrew]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      ((continuous_const.sub continuous_id).mul (s3Weight_continuous z)).continuousOn
      (fun x hx => mul_nonneg (by linarith [hx.2]) (s3Weight_nonneg z x)) ?_
    refine ⟨0, ⟨by norm_num, by norm_num⟩,
      mul_pos (by norm_num) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)⟩
  have hadd : 0 < s3Moment z 0 + s3Moment z 1 := by
    have hrew : s3Moment z 0 + s3Moment z 1 = ∫ x in (-1 : ℝ)..1, (1 + x) * s3Weight z x := by
      unfold s3Moment
      rw [← intervalIntegral.integral_add (s3Moment_integrable z 0 (-1) 1)
        (s3Moment_integrable z 1 (-1) 1)]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hrew]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      ((continuous_const.add continuous_id).mul (s3Weight_continuous z)).continuousOn
      (fun x hx => mul_nonneg (by linarith [hx.1]) (s3Weight_nonneg z x)) ?_
    refine ⟨0, ⟨by norm_num, by norm_num⟩,
      mul_pos (by norm_num) (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)⟩
  constructor
  · rw [lt_div_iff₀ hm0]; linarith
  · rw [div_lt_iff₀ hm0]; linarith

/-- **Evenness of `s3Moment z 0`:** `s3Moment (-z) 0 = s3Moment z 0`. -/
theorem s3Moment_zero_even (z : ℝ) : s3Moment (-z) 0 = s3Moment z 0 := by
  unfold s3Moment
  have hsub := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (f := fun x => x ^ 0 * s3Weight (-z) x)
  simp only [neg_neg] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [pow_zero, one_mul, s3Weight]
  have h1 : -z * -x = z * x := by ring
  have h2 : (-x) ^ 2 = x ^ 2 := by ring
  rw [h1, h2]

/-- **Evenness of `s3FreeEnergy`:** `s3FreeEnergy (-z) = s3FreeEnergy z`. -/
theorem s3FreeEnergy_even (z : ℝ) : s3FreeEnergy (-z) = s3FreeEnergy z := by
  unfold s3FreeEnergy
  rw [s3Moment_zero_even]

/-- **Strict Positivity of the First Moment for `z > 0`:** `0 < s3Moment z 1`. -/
theorem s3Moment_one_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < s3Moment z 1 := by
  have hsplit : s3Moment z 1 =
      (∫ x in (-1 : ℝ)..0, x * s3Weight z x) + (∫ x in (0 : ℝ)..1, x * s3Weight z x) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (s3Moment_integrable z 1 (-1) 0) (s3Moment_integrable z 1 0 1)
    simpa [s3Moment] using h.symm
  have hneg : ∫ x in (-1 : ℝ)..0, x * s3Weight z x =
      ∫ x in (0 : ℝ)..1, (-x) * s3Weight z (-x) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun x => x * s3Weight z x)
    simpa using h.symm
  have hcomb : s3Moment z 1 =
      ∫ x in (0 : ℝ)..1, x * (Real.exp (z * x) - Real.exp (-(z * x))) * Real.sqrt (1 - x ^ 2) := by
    rw [hsplit, hneg]
    have h1 : IntervalIntegrable (fun x => (-x) * s3Weight z (-x)) volume 0 1 := by
      have hc : Continuous (fun x : ℝ => (-x) * s3Weight z (-x)) :=
        continuous_neg.mul ((s3Weight_continuous z).comp continuous_neg)
      exact hc.intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x => x * s3Weight z x) volume 0 1 := by
      simpa using s3Moment_integrable z 1 0 1
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [s3Weight]
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    have hzx : z * -x = -(z * x) := by ring
    rw [hsq, hzx]
    ring
  rw [hcomb]
  have hcont : Continuous (fun x : ℝ =>
      x * (Real.exp (z * x) - Real.exp (-(z * x))) * Real.sqrt (1 - x ^ 2)) :=
    (continuous_id.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn (fun x hx => ?_) ?_
  · have hexp : Real.exp (-(z * x)) ≤ Real.exp (z * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hx.1])
    exact mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hexp)) (Real.sqrt_nonneg _)
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hexp : Real.exp (-(z * (1 / 2))) < Real.exp (z * (1 / 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hsq : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hexp)) hsq

/-- **Strict Positivity of the First Derivative `s3FreeEnergy'(z) > 0` for `z > 0`:** -/
theorem s3Moment_ratio_pos_of_pos {z : ℝ} (hz : 0 < z) :
    0 < s3Moment z 1 / s3Moment z 0 :=
  div_pos (s3Moment_one_pos_of_pos hz) (s3Moment_zero_pos z)

/-- **Exact Second Derivative of `s3FreeEnergy` (Conditional Variance Identity):**
    `d/dz [m₁(z) / m₀(z)] = (m₂(z) m₀(z) - m₁(z)²) / m₀(z)²`. -/
theorem s3FreeEnergy_second_deriv_hasDerivAt (z : ℝ) :
    HasDerivAt (fun t => s3Moment t 1 / s3Moment t 0)
      ((s3Moment z 2 * s3Moment z 0 - (s3Moment z 1) ^ 2) / (s3Moment z 0) ^ 2) z := by
  have h := (s3Moment_hasDerivAt 1 z).div (s3Moment_hasDerivAt 0 z) (ne_of_gt (s3Moment_zero_pos z))
  have hval : (s3Moment z (1 + 1) * s3Moment z 0 - s3Moment z 1 * s3Moment z (0 + 1)) /
      (s3Moment z 0) ^ 2 =
      (s3Moment z 2 * s3Moment z 0 - (s3Moment z 1) ^ 2) / (s3Moment z 0) ^ 2 := by
    simp only [Nat.reduceAdd]
    ring
  rwa [hval] at h

/-- **Strict Positivity of the Conditional Variance Numerator:**
    `0 < m₂(z) m₀(z) - m₁(z)²` for every `z : ℝ`. -/
theorem s3Moment_var_numer_pos (z : ℝ) :
    0 < s3Moment z 2 * s3Moment z 0 - (s3Moment z 1) ^ 2 := by
  have hm0 : 0 < s3Moment z 0 := s3Moment_zero_pos z
  set μ : ℝ := s3Moment z 1 / s3Moment z 0
  have hvar_eq :
      ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x =
        (s3Moment z 2 * s3Moment z 0 - (s3Moment z 1) ^ 2) / s3Moment z 0 := by
    have hpt : ∀ x : ℝ, (x - μ) ^ 2 * s3Weight z x =
        (x ^ 2 * s3Weight z x - (2 * μ) * (x ^ 1 * s3Weight z x)) +
          μ ^ 2 * (x ^ 0 * s3Weight z x) := by
      intro x; ring
    simp_rw [hpt]
    have i2 := s3Moment_integrable z 2 (-1) 1
    have i1 := (s3Moment_integrable z 1 (-1) 1).const_mul (2 * μ)
    have i0 := (s3Moment_integrable z 0 (-1) 1).const_mul (μ ^ 2)
    rw [intervalIntegral.integral_add (i2.sub i1) i0,
      intervalIntegral.integral_sub i2 i1,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    change s3Moment z 2 - (2 * μ) * s3Moment z 1 + μ ^ 2 * s3Moment z 0 = _
    simp only [μ]
    field_simp [ne_of_gt hm0]
    ring
  have hvar_pos : 0 < ∫ x in (-1 : ℝ)..1, (x - μ) ^ 2 * s3Weight z x := by
    have hcont : Continuous (fun x : ℝ => (x - μ) ^ 2 * s3Weight z x) :=
      ((continuous_id.sub continuous_const).pow 2).mul (s3Weight_continuous z)
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn
      (fun x _ => mul_nonneg (sq_nonneg _) (s3Weight_nonneg z x)) ?_
    by_cases hμ : μ = 0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hμ]
      exact mul_pos (by norm_num) (s3Weight_pos z (1 / 2) ⟨by norm_num, by norm_num⟩)
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsq : 0 < (0 - μ) ^ 2 := sq_pos_of_ne_zero (by simpa using hμ)
      exact mul_pos hsq (s3Weight_pos z 0 ⟨by norm_num, by norm_num⟩)
  rw [hvar_eq, lt_div_iff₀ hm0] at hvar_pos
  linarith

/-- **Strict Positivity of the Second Derivative of `s3FreeEnergy` on all of `ℝ`:** -/
theorem s3FreeEnergy_second_deriv_pos (z : ℝ) :
    0 < (s3Moment z 2 * s3Moment z 0 - (s3Moment z 1) ^ 2) / (s3Moment z 0) ^ 2 :=
  div_pos (s3Moment_var_numer_pos z) (sq_pos_of_pos (s3Moment_zero_pos z))

/-- **Strict Convexity of the Continuous `S³` Free Energy `s3FreeEnergy` on all of `ℝ`:** -/
theorem s3FreeEnergy_strictConvexOn : StrictConvexOn ℝ Set.univ s3FreeEnergy := by
  refine strictConvexOn_of_deriv2_pos convex_univ s3FreeEnergy_continuous.continuousOn ?_
  intro z _
  have hderiv1 : deriv s3FreeEnergy = fun t => s3Moment t 1 / s3Moment t 0 := by
    funext t
    exact (s3FreeEnergy_hasDerivAt t).deriv
  change 0 < deriv (deriv s3FreeEnergy) z
  rw [hderiv1, (s3FreeEnergy_second_deriv_hasDerivAt z).deriv]
  exact s3FreeEnergy_second_deriv_pos z

/-- **Exact Single-Link 6-Staple Marginal Integration (Physical `SU(2)` Haar → `V_eff`):**
    Under any right-invariant Haar measure `μH` satisfying `HasWeylSemicircleLaw μH`,
    integrating out the central link `u : SU2` from the 6-plaquette Boltzmann weight
    `exp(β * ∑ i : Fin 6, halfTr (u * S i))` yields EXACTLY
    `(2 / Real.pi) * Real.exp (-sixStapleEffPotential β S)` for EVERY `S : Fin 6 → SU2`
    (including the degenerate cancellation locus `sixStapleSum S = 0`). -/
theorem sixStaple_marginal_exact_integration
    (μH : Measure SU2) [μH.IsMulRightInvariant] (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (S : Fin 6 → SU2) :
    ∫ u, Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂μH =
      (2 / Real.pi) * Real.exp (-sixStapleEffPotential β S) := by
  have hexp_veff : Real.exp (-sixStapleEffPotential β S) =
      s3Moment (β * sixStapleFieldNorm S) 0 := by
    unfold sixStapleEffPotential s3FreeEnergy
    rw [neg_neg, Real.exp_log (s3Moment_zero_pos _)]
  rw [hexp_veff]
  by_cases hW : sixStapleSum S = 0
  · have hfn : sixStapleFieldNorm S = 0 := by
      unfold sixStapleFieldNorm
      rw [hW]
      simp
    have hact : ∀ u : SU2, ∑ i : Fin 6, halfTr (u * S i) = 0 := by
      intro u
      rw [sixStaple_action_eq_re, hW, mul_zero]
      rfl
    simp_rw [hact, mul_zero, Real.exp_zero, hfn, mul_zero]
    have h1 := hLaw (fun _ : ℝ => (1 : ℝ)) continuous_const
    simpa [s3Moment, s3Weight] using h1
  · have hfun :
        (fun u : SU2 => Real.exp (β * ∑ i : Fin 6, halfTr (u * S i))) =
          fun u : SU2 => (fun _ : ℝ => (1 : ℝ)) (halfTr (u * polarUnit (sixStapleSum S) hW)) *
            Real.exp (β * (u.val * sixStapleSum S).re) := by
      funext u
      rw [sixStaple_action_eq_re, one_mul]
    rw [hfun]
    have hcond := su2_conditional_staple_eq_s3Weight μH hLaw β (sixStapleSum S) hW
      (fun _ => 1) continuous_const
    simpa [sixStapleFieldNorm, s3Moment] using hcond

-- ============================================================================
-- Section 3: Exact Oscillation Bounds on `V_eff` and External-Lattice `R_Λ`
-- ============================================================================

/-- **1-Lipschitz Regularity of `s3FreeEnergy` on all of `ℝ`:**
    `|s3FreeEnergy z₂ - s3FreeEnergy z₁| ≤ |z₂ - z₁|`. -/
theorem s3FreeEnergy_lipschitz (z₁ z₂ : ℝ) :
    |s3FreeEnergy z₂ - s3FreeEnergy z₁| ≤ |z₂ - z₁| := by
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have hcont : ContinuousOn s3FreeEnergy (Icc z₁ z₂) := s3FreeEnergy_continuous.continuousOn
    have hderiv : ∀ x ∈ Ioo z₁ z₂, HasDerivAt s3FreeEnergy (s3Moment x 1 / s3Moment x 0) x :=
      fun x _ => s3FreeEnergy_hasDerivAt x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope s3FreeEnergy _ hlt hcont hderiv
    have hdiff : s3FreeEnergy z₂ - s3FreeEnergy z₁ = (s3Moment c 1 / s3Moment c 0) * (z₂ - z₁) := by
      have hne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hmul := (div_eq_iff hne).mp hc.symm
      linarith
    rw [hdiff, abs_mul]
    have hbd : |s3Moment c 1 / s3Moment c 0| ≤ 1 := by
      have h := s3Moment_ratio_mem_Ioo c
      exact abs_le.mpr ⟨h.1.le, h.2.le⟩
    calc
      |s3Moment c 1 / s3Moment c 0| * |z₂ - z₁| ≤ 1 * |z₂ - z₁| :=
        mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      _ = |z₂ - z₁| := one_mul _
  · simp
  · have hcont : ContinuousOn s3FreeEnergy (Icc z₂ z₁) := s3FreeEnergy_continuous.continuousOn
    have hderiv : ∀ x ∈ Ioo z₂ z₁, HasDerivAt s3FreeEnergy (s3Moment x 1 / s3Moment x 0) x :=
      fun x _ => s3FreeEnergy_hasDerivAt x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope s3FreeEnergy _ hgt hcont hderiv
    have hdiff : s3FreeEnergy z₁ - s3FreeEnergy z₂ = (s3Moment c 1 / s3Moment c 0) * (z₁ - z₂) := by
      have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hmul := (div_eq_iff hne).mp hc.symm
      linarith
    rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm]
    have hbd : |s3Moment c 1 / s3Moment c 0| ≤ 1 := by
      have h := s3Moment_ratio_mem_Ioo c
      exact abs_le.mpr ⟨h.1.le, h.2.le⟩
    calc
      |s3Moment c 1 / s3Moment c 0| * |z₂ - z₁| ≤ 1 * |z₂ - z₁| :=
        mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      _ = |z₂ - z₁| := one_mul _

/-- **Sharp Two-Sided Free-Energy Increment Bound for `z ≥ 0`:**
    `0 ≤ s3FreeEnergy z - s3FreeEnergy 0 ≤ z`. -/
theorem s3FreeEnergy_sub_zero_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ s3FreeEnergy z - s3FreeEnergy 0 ∧ s3FreeEnergy z - s3FreeEnergy 0 ≤ z := by
  rcases eq_or_lt_of_le hz with rfl | hpos
  · simp
  · have hcont : ContinuousOn s3FreeEnergy (Icc 0 z) := s3FreeEnergy_continuous.continuousOn
    have hderiv : ∀ x ∈ Ioo 0 z, HasDerivAt s3FreeEnergy (s3Moment x 1 / s3Moment x 0) x :=
      fun x _ => s3FreeEnergy_hasDerivAt x
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope s3FreeEnergy _ hpos hcont hderiv
    have hdiff : s3FreeEnergy z - s3FreeEnergy 0 = (s3Moment c 1 / s3Moment c 0) * z := by
      have hne : z - 0 ≠ 0 := by linarith
      have hmul := (div_eq_iff hne).mp hc.symm
      linarith
    have hc_pos : 0 < s3Moment c 1 / s3Moment c 0 := s3Moment_ratio_pos_of_pos hc_mem.1
    have hc_lt : s3Moment c 1 / s3Moment c 0 < 1 := (s3Moment_ratio_mem_Ioo c).2
    rw [hdiff]
    constructor
    · exact mul_nonneg hc_pos.le hpos.le
    · nlinarith

/-- **Sharp Oscillation Bound on the 6-Staple Effective Potential (`0 ≤ β`):**
    `0 ≤ s3FreeEnergy (β * sixStapleFieldNorm S) - s3FreeEnergy 0 ≤ 6 * β`. -/
theorem sixStapleEffPotential_oscillation {β : ℝ} (hβ : 0 ≤ β) (S : Fin 6 → SU2) :
    0 ≤ s3FreeEnergy (β * sixStapleFieldNorm S) - s3FreeEnergy 0 ∧
      s3FreeEnergy (β * sixStapleFieldNorm S) - s3FreeEnergy 0 ≤ 6 * β := by
  have hfn := sixStapleFieldNorm_bounds S
  have hz : 0 ≤ β * sixStapleFieldNorm S := mul_nonneg hβ hfn.1
  have hbd := s3FreeEnergy_sub_zero_bounds hz
  refine ⟨hbd.1, le_trans hbd.2 ?_⟩
  nlinarith [hfn.2]

/-- **Two-Sided Uniform Bounds on `sixStapleEffPotential β S` for All `β : ℝ`:**
    `-s3FreeEnergy 0 - 6 * |β| ≤ sixStapleEffPotential β S ≤ -s3FreeEnergy 0`
    (oscillation `M - m = 6 * |β|`). -/
theorem sixStapleEffPotential_bounds (β : ℝ) (S : Fin 6 → SU2) :
    -s3FreeEnergy 0 - 6 * |β| ≤ sixStapleEffPotential β S ∧
      sixStapleEffPotential β S ≤ -s3FreeEnergy 0 := by
  have heven : s3FreeEnergy (β * sixStapleFieldNorm S) =
      s3FreeEnergy (|β| * sixStapleFieldNorm S) := by
    rcases le_or_gt 0 β with hβ | hβ
    · rw [abs_of_nonneg hβ]
    · rw [abs_of_neg hβ, neg_mul, s3FreeEnergy_even]
  have hosc := sixStapleEffPotential_oscillation (abs_nonneg β) S
  unfold sixStapleEffPotential
  rw [heven]
  constructor <;> linarith [hosc.1, hosc.2]

-- ============================================================================
-- Section 4: External-Lattice Remainder `R_Λ` Decomposition & Holley–Stroock
-- ============================================================================

/-- Decomposition of a finite `SU(2)` lattice around a central link `ℓ`:
    - `E_bdy` boundary links determining the 6 staples `staples U_bdy : Fin 6 → SU2`
      and touching the external plaquettes;
    - `E_ext` external links to be integrated out;
    - `P_ext` external plaquettes not containing the central link `ℓ`. -/
structure SixStapleExternalSplit where
  E_bdy : ℕ
  E_ext : ℕ
  P_ext : ℕ
  staples : GaugeConfig E_bdy → Fin 6 → SU2
  extPlaq : Fin P_ext → GaugeConfig E_bdy → GaugeConfig E_ext → SU2
  continuous_staples : ∀ i, Continuous (fun U_bdy => staples U_bdy i)
  continuous_extPlaq : ∀ p, Continuous (fun q : GaugeConfig E_bdy × GaugeConfig E_ext => extPlaq p q.1 q.2)

/-- External-lattice Wilson action `S_ext(β, U_bdy, U_ext) = β ∑_{p=1}^{P_ext} halfTr (U_p)`. -/
def extAction (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  β * ∑ p : Fin sp.P_ext, halfTr (sp.extPlaq p U_bdy U_ext)

/-- Full split Wilson action `S_W = S_6(u, U_bdy) + S_ext(U_bdy, U_ext)`. -/
def jointWilsonAction (sp : SixStapleExternalSplit) (β : ℝ)
    (u : SU2) (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) : ℝ :=
  β * (∑ i : Fin 6, halfTr (u * sp.staples U_bdy i)) + extAction sp β U_bdy U_ext

/-- **Direct Bridge to `SU2PhysicalWilson.wilsonAction`:**
    whenever a finite lattice `L` has its plaquettes partitioned via `ePlaq : Fin 6 ⊕ Fin sp.P_ext ≃ Fin L.P`
    into the 6 central plaquettes (with holonomies `u * sp.staples U_bdy i`) and `sp.P_ext` external
    plaquettes (with holonomies `sp.extPlaq p U_bdy U_ext`), the physical Wilson action
    `wilsonAction β L U` equals `jointWilsonAction sp β u U_bdy U_ext` identically. -/
theorem wilsonAction_eq_jointWilsonAction_of_partition
    (sp : SixStapleExternalSplit) (L : FiniteLattice) (β : ℝ)
    (U : GaugeConfig L.E) (u : SU2) (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext)
    (ePlaq : Fin 6 ⊕ Fin sp.P_ext ≃ Fin L.P)
    (hcentral : ∀ i : Fin 6,
      halfTr (plaqHolonomy L U (ePlaq (Sum.inl i))) = halfTr (u * sp.staples U_bdy i))
    (hext : ∀ p : Fin sp.P_ext,
      halfTr (plaqHolonomy L U (ePlaq (Sum.inr p))) = halfTr (sp.extPlaq p U_bdy U_ext)) :
    wilsonAction β L U = jointWilsonAction sp β u U_bdy U_ext := by
  unfold wilsonAction jointWilsonAction extAction
  rw [← Equiv.sum_comp ePlaq, Fintype.sum_sum_type, mul_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i _ => hcentral i
  · congr 1
    exact Finset.sum_congr rfl fun p _ => hext p

/-- External-lattice partition function at fixed boundary configuration `U_bdy`:
    `Z_ext(U_bdy) = ∫ exp(S_ext(β, U_bdy, U_ext)) dH(U_ext)`. -/
noncomputable def extPartitionZ (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) (U_bdy : GaugeConfig sp.E_bdy) : ℝ :=
  ∫ U_ext, Real.exp (extAction sp β U_bdy U_ext) ∂(prodHaarMeasure sp.E_ext μH)

/-- Exact external-lattice remainder potential `R_Λ(U_bdy) = -log Z_ext(U_bdy)`. -/
noncomputable def extRemainderPotential (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) (U_bdy : GaugeConfig sp.E_bdy) : ℝ :=
  -Real.log (extPartitionZ sp β μH U_bdy)

/-- Total 6-staple effective potential `V_total(U_bdy) = V_elem(S(U_bdy)) + R_Λ(U_bdy)`. -/
noncomputable def totalEffPotential (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) (U_bdy : GaugeConfig sp.E_bdy) : ℝ :=
  sixStapleEffPotential β (sp.staples U_bdy) + extRemainderPotential sp β μH U_bdy

lemma continuous_extAction_uncurry (sp : SixStapleExternalSplit) (β : ℝ) :
    Continuous (fun q : GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext => extAction sp β q.1 q.2) := by
  unfold extAction
  refine continuous_const.mul ?_
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (sp.continuous_extPlaq p)

lemma extAction_abs_le (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    |extAction sp β U_bdy U_ext| ≤ |β| * (sp.P_ext : ℝ) := by
  unfold extAction
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
  calc
    |∑ p : Fin sp.P_ext, halfTr (sp.extPlaq p U_bdy U_ext)|
        ≤ ∑ p : Fin sp.P_ext, |halfTr (sp.extPlaq p U_bdy U_ext)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin sp.P_ext, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact abs_le.mpr (halfTr_mem_Icc _)
    _ = (sp.P_ext : ℝ) := by simp

lemma exp_extAction_bounds (sp : SixStapleExternalSplit) (β : ℝ)
    (U_bdy : GaugeConfig sp.E_bdy) (U_ext : GaugeConfig sp.E_ext) :
    Real.exp (-|β| * (sp.P_ext : ℝ)) ≤ Real.exp (extAction sp β U_bdy U_ext) ∧
      Real.exp (extAction sp β U_bdy U_ext) ≤ Real.exp (|β| * (sp.P_ext : ℝ)) := by
  have hle := abs_le.mp (extAction_abs_le sp β U_bdy U_ext)
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [hle.1])
  · exact Real.exp_le_exp.mpr hle.2

lemma integrable_exp_extAction (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_bdy : GaugeConfig sp.E_bdy) :
    Integrable (fun U_ext => Real.exp (extAction sp β U_bdy U_ext))
      (prodHaarMeasure sp.E_ext μH) := by
  have hcont : Continuous (fun U_ext => Real.exp (extAction sp β U_bdy U_ext)) :=
    Real.continuous_exp.comp
      ((continuous_extAction_uncurry sp β).comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
    (Real.exp (|β| * (sp.P_ext : ℝ))) (Filter.Eventually.of_forall fun U_ext => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (exp_extAction_bounds sp β U_bdy U_ext).2

/-- **Uniform Two-Sided Bounds on the External-Lattice Partition Function `Z_ext(U_bdy)`:**
    `exp(-|β| * P_ext) ≤ Z_ext(U_bdy) ≤ exp(|β| * P_ext)`. -/
theorem extPartitionZ_bounds (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_bdy : GaugeConfig sp.E_bdy) :
    Real.exp (-|β| * (sp.P_ext : ℝ)) ≤ extPartitionZ sp β μH U_bdy ∧
      extPartitionZ sp β μH U_bdy ≤ Real.exp (|β| * (sp.P_ext : ℝ)) := by
  have hint := integrable_exp_extAction sp β μH U_bdy
  unfold extPartitionZ
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-|β| * (sp.P_ext : ℝ)))) hint
      (fun U_ext => (exp_extAction_bounds sp β U_bdy U_ext).1)
    simpa [integral_const, probReal_univ] using h
  · have h := integral_mono hint (integrable_const (Real.exp (|β| * (sp.P_ext : ℝ))))
      (fun U_ext => (exp_extAction_bounds sp β U_bdy U_ext).2)
    simpa [integral_const, probReal_univ] using h

/-- **Strict Positivity of the External-Lattice Partition Function `Z_ext(U_bdy) > 0`:** -/
theorem extPartitionZ_pos (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_bdy : GaugeConfig sp.E_bdy) :
    0 < extPartitionZ sp β μH U_bdy :=
  lt_of_lt_of_le (Real.exp_pos _) (extPartitionZ_bounds sp β μH U_bdy).1

/-- **Uniform Two-Sided Bounds on the External-Lattice Remainder `R_Λ(U_bdy)`:**
    `-|β| * P_ext ≤ R_Λ(U_bdy) ≤ |β| * P_ext`. -/
theorem extRemainderPotential_bounds (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (U_bdy : GaugeConfig sp.E_bdy) :
    -|β| * (sp.P_ext : ℝ) ≤ extRemainderPotential sp β μH U_bdy ∧
      extRemainderPotential sp β μH U_bdy ≤ |β| * (sp.P_ext : ℝ) := by
  have hbd := extPartitionZ_bounds sp β μH U_bdy
  have hpos := extPartitionZ_pos sp β μH U_bdy
  have hlog_lo : -|β| * (sp.P_ext : ℝ) ≤ Real.log (extPartitionZ sp β μH U_bdy) := by
    rw [← Real.log_exp (-|β| * (sp.P_ext : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hbd.1
  have hlog_hi : Real.log (extPartitionZ sp β μH U_bdy) ≤ |β| * (sp.P_ext : ℝ) := by
    rw [← Real.log_exp (|β| * (sp.P_ext : ℝ))]
    exact Real.log_le_log hpos hbd.2
  unfold extRemainderPotential
  constructor <;> linarith

/-- **Exact Oscillation Bound on the External-Lattice Remainder `R_Λ`:**
    `|R_Λ(U₁) - R_Λ(U₂)| ≤ 2 * |β| * P_ext` for all boundary configurations `U₁, U₂`. -/
theorem extRemainderPotential_oscillation (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (U₁ U₂ : GaugeConfig sp.E_bdy) :
    |extRemainderPotential sp β μH U₁ - extRemainderPotential sp β μH U₂| ≤
      2 * |β| * (sp.P_ext : ℝ) := by
  have h1 := extRemainderPotential_bounds sp β μH U₁
  have h2 := extRemainderPotential_bounds sp β μH U₂
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- **Exact Joint Marginal Factorization (`V_total = V_elem + R_Λ`):**
    Integrating the physical joint Wilson Boltzmann weight `exp(S_6 + S_ext)` over the
    central link `u` and all external links `U_ext` under `μH ⊗ prodHaarMeasure E_ext μH`
    yields EXACTLY `(2 / Real.pi) * Real.exp (-totalEffPotential sp β μH U_bdy)`. -/
theorem sixStaple_joint_marginal_exact_decomposition
    (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) (U_bdy : GaugeConfig sp.E_bdy) :
    ∫ q : SU2 × GaugeConfig sp.E_ext,
        Real.exp (jointWilsonAction sp β q.1 U_bdy q.2)
        ∂(μH.prod (prodHaarMeasure sp.E_ext μH)) =
      (2 / Real.pi) * Real.exp (-totalEffPotential sp β μH U_bdy) := by
  have hsplit : (fun q : SU2 × GaugeConfig sp.E_ext =>
      Real.exp (jointWilsonAction sp β q.1 U_bdy q.2)) =
      fun q => Real.exp (β * ∑ i : Fin 6, halfTr (q.1 * sp.staples U_bdy i)) *
        Real.exp (extAction sp β U_bdy q.2) := by
    funext q
    unfold jointWilsonAction
    exact Real.exp_add _ _
  rw [hsplit]
  have hprod := MeasureTheory.integral_prod_mul
    (μ := μH) (ν := prodHaarMeasure sp.E_ext μH)
    (f := fun u : SU2 => Real.exp (β * ∑ i : Fin 6, halfTr (u * sp.staples U_bdy i)))
    (g := fun U_ext : GaugeConfig sp.E_ext => Real.exp (extAction sp β U_bdy U_ext))
  rw [hprod, sixStaple_marginal_exact_integration μH hLaw β (sp.staples U_bdy)]
  have hexp_R : Real.exp (-extRemainderPotential sp β μH U_bdy) = extPartitionZ sp β μH U_bdy := by
    unfold extRemainderPotential
    rw [neg_neg, Real.exp_log (extPartitionZ_pos sp β μH U_bdy)]
  unfold totalEffPotential
  rw [neg_add, Real.exp_add, hexp_R, mul_assoc]
  rfl

lemma stronglyMeasurable_extRemainderPotential (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    StronglyMeasurable (extRemainderPotential sp β μH) := by
  have hunc : StronglyMeasurable
      (Function.uncurry fun U_bdy U_ext => Real.exp (extAction sp β U_bdy U_ext)) :=
    (Real.continuous_exp.comp (continuous_extAction_uncurry sp β)).measurable.stronglyMeasurable
  have hZ : StronglyMeasurable (extPartitionZ sp β μH) :=
    hunc.integral_prod_right
  exact (Real.measurable_log.comp hZ.measurable).neg.stronglyMeasurable

lemma stronglyMeasurable_totalEffPotential (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] :
    StronglyMeasurable (totalEffPotential sp β μH) := by
  have hstaples : Continuous sp.staples := continuous_pi sp.continuous_staples
  have helem : StronglyMeasurable (fun U_bdy => sixStapleEffPotential β (sp.staples U_bdy)) :=
    ((continuous_sixStapleEffPotential β).comp hstaples).measurable.stronglyMeasurable
  exact helem.add (stronglyMeasurable_extRemainderPotential sp β μH)

/-- **Holley–Stroock Variance Perturbation Bound for the External-Lattice Remainder `R_Λ`:**
    Given any elementary 6-staple probability measure `μ_elem` on `GaugeConfig sp.E_bdy`
    satisfying a Poincaré inequality `Var_{μ_elem}(f) ≤ C_elem * E_{μ_elem}[Γ f]`,
    perturbing by the exact external-lattice remainder `R_Λ = extRemainderPotential sp β μH`
    satisfies:
    `Var_{μ_elem, R_Λ}(f) ≤ (C_elem * exp(2 * |β| * P_ext)) * E_{μ_elem, R_Λ}[Γ f]`. -/
theorem sixStaple_remainder_holley_stroock_poincare
    (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (μ_elem : Measure (GaugeConfig sp.E_bdy)) [IsProbabilityMeasure μ_elem]
    {f Γf : GaugeConfig sp.E_bdy → ℝ} {C_elem : ℝ}
    (hC : 0 ≤ C_elem)
    (hf : Integrable f μ_elem) (hf2 : Integrable (fun ω => (f ω) ^ 2) μ_elem)
    (hΓ : Integrable Γf μ_elem) (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance μ_elem f ≤ C_elem * ∫ ω, Γf ω ∂μ_elem) :
    gibbsVariance μ_elem (extRemainderPotential sp β μH) f ≤
      (C_elem * Real.exp (2 * |β| * (sp.P_ext : ℝ))) *
        gibbsExpect μ_elem (extRemainderPotential sp β μH) Γf := by
  have h := holley_stroock_poincare μ_elem
    (V := extRemainderPotential sp β μH)
    (m := -|β| * (sp.P_ext : ℝ)) (M := |β| * (sp.P_ext : ℝ))
    (stronglyMeasurable_extRemainderPotential sp β μH).aestronglyMeasurable
    (fun ω => (extRemainderPotential_bounds sp β μH ω).1)
    (fun ω => (extRemainderPotential_bounds sp β μH ω).2)
    hC hf hf2 hΓ hΓ_nonneg hPoincare
  have hosc : |β| * (sp.P_ext : ℝ) - (-|β| * (sp.P_ext : ℝ)) = 2 * |β| * (sp.P_ext : ℝ) := by
    ring
  rwa [hosc] at h

/-- **Holley–Stroock Variance Perturbation Bound for the Full 6-Staple Marginal (`V_elem + R_Λ`):**
    Perturbing the flat boundary product Haar measure `μ_bdy = prodHaarMeasure sp.E_bdy μH`
    directly by the full effective potential `V_total = V_elem + R_Λ` multiplies any Poincaré
    constant `C_0` of `μ_bdy` by at most `exp(2 * |β| * (3 + P_ext))`. -/
theorem sixStaple_full_marginal_holley_stroock_poincare
    (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {f Γf : GaugeConfig sp.E_bdy → ℝ} {C_0 : ℝ}
    (hC : 0 ≤ C_0)
    (hf : Integrable f (prodHaarMeasure sp.E_bdy μH))
    (hf2 : Integrable (fun ω => (f ω) ^ 2) (prodHaarMeasure sp.E_bdy μH))
    (hΓ : Integrable Γf (prodHaarMeasure sp.E_bdy μH))
    (hΓ_nonneg : ∀ ω, 0 ≤ Γf ω)
    (hPoincare : probVariance (prodHaarMeasure sp.E_bdy μH) f ≤
      C_0 * ∫ ω, Γf ω ∂(prodHaarMeasure sp.E_bdy μH)) :
    gibbsVariance (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp β μH) f ≤
      (C_0 * Real.exp (2 * |β| * (3 + (sp.P_ext : ℝ)))) *
        gibbsExpect (prodHaarMeasure sp.E_bdy μH) (totalEffPotential sp β μH) Γf := by
  have hlo : ∀ ω, (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_ext : ℝ)) ≤
      totalEffPotential sp β μH ω := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).1
    have h2 := (extRemainderPotential_bounds sp β μH ω).1
    unfold totalEffPotential
    linarith
  have hhi : ∀ ω, totalEffPotential sp β μH ω ≤ (-s3FreeEnergy 0 + |β| * (sp.P_ext : ℝ)) := by
    intro ω
    have h1 := (sixStapleEffPotential_bounds β (sp.staples ω)).2
    have h2 := (extRemainderPotential_bounds sp β μH ω).2
    unfold totalEffPotential
    linarith
  have h := holley_stroock_poincare (prodHaarMeasure sp.E_bdy μH)
    (V := totalEffPotential sp β μH)
    (m := -s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_ext : ℝ))
    (M := -s3FreeEnergy 0 + |β| * (sp.P_ext : ℝ))
    (stronglyMeasurable_totalEffPotential sp β μH).aestronglyMeasurable
    hlo hhi hC hf hf2 hΓ hΓ_nonneg hPoincare
  have hosc :
      (-s3FreeEnergy 0 + |β| * (sp.P_ext : ℝ)) -
        (-s3FreeEnergy 0 - 6 * |β| - |β| * (sp.P_ext : ℝ)) =
      2 * |β| * (3 + (sp.P_ext : ℝ)) := by
    ring
  rwa [hosc] at h

end

end MathIR.YM.SU2SixStapleMarginal

#print axioms MathIR.YM.SU2SixStapleMarginal.sixStapleSum_normSq_eq_overlap
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStapleFieldNorm_bounds
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStapleFieldNorm_aligned
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStapleFieldNorm_gauge_invariant
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStaple_action_eq_polar
#print axioms MathIR.YM.SU2SixStapleMarginal.s3Moment_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleMarginal.s3Moment_zero_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleMarginal.s3FreeEnergy_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleMarginal.s3Moment_ratio_mem_Ioo
#print axioms MathIR.YM.SU2SixStapleMarginal.s3Moment_ratio_pos_of_pos
#print axioms MathIR.YM.SU2SixStapleMarginal.s3FreeEnergy_second_deriv_hasDerivAt
#print axioms MathIR.YM.SU2SixStapleMarginal.s3Moment_var_numer_pos
#print axioms MathIR.YM.SU2SixStapleMarginal.s3FreeEnergy_strictConvexOn
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStaple_marginal_exact_integration
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStapleEffPotential_oscillation
#print axioms MathIR.YM.SU2SixStapleMarginal.wilsonAction_eq_jointWilsonAction_of_partition
#print axioms MathIR.YM.SU2SixStapleMarginal.extRemainderPotential_bounds
#print axioms MathIR.YM.SU2SixStapleMarginal.extRemainderPotential_oscillation
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStaple_joint_marginal_exact_decomposition
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStaple_remainder_holley_stroock_poincare
#print axioms MathIR.YM.SU2SixStapleMarginal.sixStaple_full_marginal_holley_stroock_poincare
