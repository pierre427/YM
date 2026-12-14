/-
  MathIR/YM/SU2MultiscaleEigenDyadicCompressionBridge.lean
  --------------------------------------------------------
  P0 Multiscale Dyadic Compression & Coarse Triangle Coupling Bridge (2026-12-02, Lean 4.32.0):
  Zero-Log-Loss Dyadic Eigenfunction Compression, Sharp Relativistic vs. Diffusive Scaling
  Threshold, Even-Step Coarse Triangle Bridge to `V_terminal` (Zero Commutation, Zero `hpullback`),
  and Reversed-Index Asymptotic-Freedom Geometric Error Closure into a `J`-Independent Physical
  Spectral Gap on Actual `groundStateMeasure E` and `doobDissip E k f`
  (the Section 3 gap is conditional: scale-`j` coercivity `C₀`, the reversed-index AF
  bad-region errors and the terminal coarse gap `C_term` enter as hypotheses)
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `unsafe`, zero `native_decide`, zero `implemented_by`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED on actual `SpatialConfig (spatialTorus3D L)`,
  `groundStateMeasure E`, `doobMarkovOp E`, `doobDissip E k f`, and
  `SU2MultiscaleSpectralAssembly`):

  1. **Section 1 — Zero-Log-Loss Dyadic Eigenfunction Compression & Relativistic Threshold:**
     - `sum_one_sub_pow_two_pow_le`: for all `0 < r ≤ 1` and `J : ℕ`,
       `∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ (1 - r ^ (2 ^ J)) / r ^ (2 ^ J)`
       (and `sum_one_sub_pow_two_pow_le_two`: `≤ 2 * (1 - r ^ (2 ^ J))` when `1 / 2 ≤ r ^ (2 ^ J)`).
     - `doobDissip_eigen_eq`, `doobDissip_eigen_dyadic_le`, and `sum_doobDissip_eigen_dyadic_le`:
       for any eigenfunction `P f = r f` (`0 ≤ r ≤ 1`) with `1 / 2 ≤ r ^ (2 ^ J)` and `2 ^ J ≤ k_phys`,
       `doobDissip E (2 ^ j) f ≤ 2 * (1 / 2) ^ (J - j) * doobDissip E k_phys f` and
       `∑ j : Fin J, doobDissip E (2 ^ (j : ℕ)) f ≤ 2 * doobDissip E k_phys f` (zero `J` log loss).
     - `doobDissip_highEnergy_eigen_ge_half`: for any eigenfunction `P f = r f` with
       `r ^ (2 ^ J) ≤ 1 / 2` and `2 ^ J ≤ k_phys`,
       `(1 / 2) * centeredVar (groundStateMeasure E) f ≤ doobDissip E k_phys f` unconditionally.
     - `relativistic_dyadic_sum_le` vs. `diffusive_dyadic_sum_eq`: sharp threshold showing
       relativistic weights `C_j k_j = 2^j` satisfy `(∑_{j<J} 2^j) / 2^J ≤ 1`, while diffusive
       weights `C_j k_j = 4^j` diverge exponentially as `(1/3) * (2^J - 2^{-J})`.

  2. **Section 2 — Even-Step Triangle Bridge to `V_terminal` (Zero Commutation, Zero `hpullback`):**
     - `doobDissip_parallelogram` and `doobDissip_add_le_two_mul`: exact parallelogram identity and
       factor-2 triangle inequality for `doobDissip E k` for every `k : ℕ`.
     - `doobDissip_even_eq_sub_l2NormSq` and `doobDissip_even_le_l2NormSq`: for even `k = 2 * m`,
       `doobDissip E (2 * m) h = l2NormSq π h - l2NormSq π (P^[m] h) ≤ l2NormSq π h`.
     - `coarsePullbackObs` and `compressedCoarseDissip`: exact compressed coarse physical-time
       dissipation `doobDissip E (2 * m) (g ∘ Φ)` on any measurable coarse map `Φ`.
     - `condExpBoundedObs`: clamped bounded representative of `π[f | m]` proved `=ᵐ[π] π[f | m]`.
     - `doobDissip_even_coarse_triangle_coupling`: for any decreasing filtration `m` with `m 0 = ⊤`,
       any `f`, and any bounded representative `h_J =ᵐ[π] π[f | m (Fin.last J)]`,
       `doobDissip E (2 * m_step) h_J ≤ 2 * doobDissip E (2 * m_step) f + 2 * ∑ j : Fin J, ∫ (Δ_j f)² dπ`.

  3. **Section 3 — Reversed-Index AF Geometric Error Closure & `J`-Independent Physical Spectral Gap:**
     - `sum_fin_geom_rev_le`: `∑ j : Fin J, q ^ (J - 1 - (j : ℕ)) ≤ 1 / (1 - q)` for `0 ≤ q < 1`.
     - `wilson_multiscale_dyadic_to_coarse_gap_closure`: combines scale-`j` dyadic coercivity
       `∫_{G j} (Δ_j f)² dπ ≤ C₀ * doobDissip E (2^j) f`, reversed-index AF bad-region errors
       `η₀ * q_AF ^ (J - 1 - j) * centeredVar π f`, and a single terminal coarse spectral gap
       `Var_π(Π_J f) ≤ C_term * doobDissip E (2 * m_step) h_J + ε_term * centeredVar π f`
       to yield the explicit `J`-independent physical spectral gap:
       `min (1/2) ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) / (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) * centeredVar π f ≤ doobDissip E (2 * m_step) f`.

  classification: derived_lemma (dyadic eigenfunction compression, relativistic vs. diffusive
    scaling threshold, even-step coarse triangle coupling, and reversed-index AF multiscale
    spectral-gap closure on `groundStateMeasure E` and `doobDissip E k f`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove scale-`j` relativistic local coercivity (`C₀ = O(1)` against `doobDissip E (2^j) f`),
    4D smearing/blocking renormalization, or volume-extensive bad-region error propagation across
    scales `j < J`.
  - Does NOT prove the non-Abelian terminal coarse spectral gap `C_term = O(1)` on `V_terminal`
    (which is where 4D SU(2) diverges from gapless 4D U(1)).
  - Does NOT construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation

namespace MathIR.YM.SU2MultiscaleEigenDyadicCompression

noncomputable section

-- ============================================================================
-- Section 1: Zero-Log-Loss Dyadic Eigenfunction Compression & Relativistic Threshold
-- ============================================================================

section DyadicCompression

/-- Elementary upper bound: for `0 ≤ r ≤ 1` and `n : ℕ`, `1 - r ^ n ≤ n * (1 - r)`. -/
lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    1 - r ^ n ≤ (n : ℝ) * (1 - r) := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk_nn : 0 ≤ r ^ k := pow_nonneg hr0 k
      have h1r : 0 ≤ 1 - r := by linarith
      have hstep : r ^ k * (1 - r) ≤ 1 - r := by
        have hle1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
        nlinarith
      have hpow : 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * (1 - r) := by
        rw [pow_succ]; ring
      rw [hpow, Nat.cast_succ]
      linarith

/-- Elementary lower bound: for `0 ≤ r ≤ 1` and `n : ℕ`, `n * r ^ n * (1 - r) ≤ 1 - r ^ n`. -/
lemma mul_pow_mul_one_sub_le_one_sub_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    (n : ℝ) * r ^ n * (1 - r) ≤ 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk_nn : 0 ≤ r ^ k := pow_nonneg hr0 k
      have h1r : 0 ≤ 1 - r := by linarith
      have hpow : 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * (1 - r) := by
        rw [pow_succ]; ring
      have hmono : (k : ℝ) * r ^ (k + 1) * (1 - r) ≤ (k : ℝ) * r ^ k * (1 - r) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hstep : r ^ (k + 1) ≤ r ^ k := by
          rw [pow_succ]; nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hk0) h1r
      have hlast : r ^ (k + 1) * (1 - r) ≤ r ^ k * (1 - r) := by
        have hstep : r ^ (k + 1) ≤ r ^ k := by
          rw [pow_succ]; nlinarith
        exact mul_le_mul_of_nonneg_right hstep h1r
      rw [hpow, Nat.cast_succ]
      linarith

/-- Exact geometric sum of powers of 2: `∑ j : Fin J, (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ J - 1`. -/
lemma sum_two_pow_fin (J : ℕ) :
    ∑ j : Fin J, (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring

/-- **3-Line Elementary Dyadic Sum Bound (Exact Constant `1 / r ^ (2 ^ J)`):**
For every `0 < r ≤ 1` and every `J : ℕ`:
`∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ (1 - r ^ (2 ^ J)) / r ^ (2 ^ J)`. -/
theorem sum_one_sub_pow_two_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (J : ℕ) :
    ∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ (1 - r ^ (2 ^ J)) / r ^ (2 ^ J) := by
  have h1r : 0 ≤ 1 - r := by linarith
  have hrJ_pos : 0 < r ^ (2 ^ J) := pow_pos hr0 (2 ^ J)
  have hupper : ∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ ((2 : ℝ) ^ J - 1) * (1 - r) := by
    calc ∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ)))
        ≤ ∑ j : Fin J, ((2 ^ (j : ℕ) : ℕ) : ℝ) * (1 - r) :=
            Finset.sum_le_sum fun j _ => one_sub_pow_le_mul hr0.le hr1 (2 ^ (j : ℕ))
      _ = (∑ j : Fin J, (2 : ℝ) ^ (j : ℕ)) * (1 - r) := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            norm_cast
      _ = ((2 : ℝ) ^ J - 1) * (1 - r) := by rw [sum_two_pow_fin]
  have hlower : (2 : ℝ) ^ J * r ^ (2 ^ J) * (1 - r) ≤ 1 - r ^ (2 ^ J) := by
    have h := mul_pow_mul_one_sub_le_one_sub_pow hr0.le hr1 (2 ^ J)
    simpa [Nat.cast_pow] using h
  rw [le_div_iff₀ hrJ_pos]
  nlinarith

/-- **Zero-Log-Loss Dyadic Sum Bound (`≤ 2 * (1 - r ^ (2 ^ J))` on `r ^ (2 ^ J) ≥ 1 / 2`):** -/
theorem sum_one_sub_pow_two_pow_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {J : ℕ}
    (hlow : (1 / 2 : ℝ) ≤ r ^ (2 ^ J)) :
    ∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ 2 * (1 - r ^ (2 ^ J)) := by
  have hr_pos : 0 < r := by
    rcases hr0.eq_or_lt with rfl | hpos
    · have h2J : 2 ^ J ≠ 0 := pow_ne_zero J (by norm_num)
      rw [zero_pow h2J] at hlow
      linarith
    · exact hpos
  have hbase := sum_one_sub_pow_two_pow_le hr_pos hr1 J
  have hrJ_pos : 0 < r ^ (2 ^ J) := pow_pos hr_pos (2 ^ J)
  have h1m : 0 ≤ 1 - r ^ (2 ^ J) := by
    have : r ^ (2 ^ J) ≤ 1 := pow_le_one₀ hr0 hr1
    linarith
  have hdiv : (1 - r ^ (2 ^ J)) / r ^ (2 ^ J) ≤ 2 * (1 - r ^ (2 ^ J)) := by
    rw [div_le_iff₀ hrJ_pos]
    nlinarith
  exact hbase.trans hdiv

/-- **Sharp Relativistic Dyadic Scaling Ratio (`≤ 1`, Zero Log Loss):**
For isotropic relativistic weights `C_j k_j = 2 ^ j`, `(∑_{j < J} 2^j) / 2^J ≤ 1`. -/
theorem relativistic_dyadic_sum_le (J : ℕ) :
    (∑ j : Fin J, (2 : ℝ) ^ (j : ℕ)) / (2 : ℝ) ^ J ≤ 1 := by
  rw [sum_two_pow_fin]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  rw [div_le_one hpos]
  linarith

/-- Exact geometric sum of powers of 4: `3 * ∑ j : Fin J, (4 : ℝ) ^ (j : ℕ) = (4 : ℝ) ^ J - 1`. -/
lemma three_mul_sum_four_pow_fin (J : ℕ) :
    3 * ∑ j : Fin J, (4 : ℝ) ^ (j : ℕ) = (4 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      ring

/-- **Sharp Diffusive Dyadic Scaling Blowup (`Ω(2 ^ J)` Exponential Loss):**
For diffusive 3D spatial weights `C_j k_j = 4 ^ j = (2 ^ j)²`,
`(∑_{j < J} 4^j) / 2^J = (1 / 3) * (2^J - 1 / 2^J)`, diverging exponentially in `J`. -/
theorem diffusive_dyadic_sum_eq (J : ℕ) :
    (∑ j : Fin J, (4 : ℝ) ^ (j : ℕ)) / (2 : ℝ) ^ J =
      (1 / 3 : ℝ) * ((2 : ℝ) ^ J - 1 / (2 : ℝ) ^ J) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have h4 : (4 : ℝ) ^ J = (2 : ℝ) ^ J * (2 : ℝ) ^ J := by
    rw [← mul_pow]; norm_num
  have hsum := three_mul_sum_four_pow_fin J
  field_simp [h2pos.ne']
  nlinarith

section EigenDoobDissip

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Iterated action of `doobMarkovOp E` on an eigenfunction `P f = r • f`. -/
lemma doobMarkovOp_iterate_eigen
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    ∀ (k : ℕ) (U : SpatialConfig (spatialTorus3D L)),
      ((doobMarkovOp E)^[k] f) U = r ^ k * f U := by
  intro k
  induction k with
  | zero =>
      intro U; simp
  | succ k ih =>
      intro U
      rw [Function.iterate_succ_apply']
      have hsmul : (doobMarkovOp E)^[k] f = r ^ k • f := by
        ext V; exact ih V
      rw [hsmul]
      have hlin : doobMarkovOp E (r ^ k • f) U = r ^ k * doobMarkovOp E f U := by
        rw [doobMarkovOp_apply, doobMarkovOp_apply]
        change (E.r0 * E.ψ0 U)⁻¹ *
              ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * (r ^ k • f)) V
                ∂(sliceHaar (spatialTorus3D L)) =
            r ^ k * ((E.r0 * E.ψ0 U)⁻¹ *
              ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * f) V
                ∂(sliceHaar (spatialTorus3D L)))
        have hpt : (fun V => wilsonTransferKernel (spatialTorus3D L) β U V *
              (E.ψ0 * (r ^ k • f)) V) =
            fun V => r ^ k * (wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * f) V) := by
          ext V
          change _ * (E.ψ0 V * (r ^ k * f V)) = r ^ k * (_ * (E.ψ0 V * f V))
          ring
        rw [hpt, integral_const_mul]
        ring
      rw [hlin, hf U, pow_succ]
      ring

/-- Exact evaluation of `doobDissip E k f` on an eigenfunction `P f = r • f`:
`doobDissip E k f = (1 - r ^ k) * l2NormSq (groundStateMeasure E) f`. -/
theorem doobDissip_eigen_eq
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hf : ∀ U, doobMarkovOp E f U = r * f U) :
    doobDissip E k f = (1 - r ^ k) * l2NormSq (groundStateMeasure E) f := by
  unfold doobDissip l2Inner l2NormSq
  have hpt : (fun U => f U * (f - (doobMarkovOp E)^[k] f) U) =
      fun U => (1 - r ^ k) * (f U) ^ 2 := by
    ext U
    change f U * (f U - ((doobMarkovOp E)^[k] f) U) = _
    rw [doobMarkovOp_iterate_eigen E f r hf k U]
    ring
  rw [hpt, integral_const_mul]

/-- **Per-Scale Dyadic Eigenfunction Dissipation Bound:**
For any eigenfunction `P f = r • f` (`0 ≤ r ≤ 1`) in the low-energy band `1 / 2 ≤ r ^ (2 ^ J)`,
and any `j ≤ J`, `2 ^ J ≤ k_phys`:
`doobDissip E (2 ^ j) f ≤ 2 * (1 / 2) ^ (J - j) * doobDissip E k_phys f`. -/
theorem doobDissip_eigen_dyadic_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    {J k_phys j : ℕ} (hj : j ≤ J) (hk : 2 ^ J ≤ k_phys)
    (hlow : (1 / 2 : ℝ) ≤ r ^ (2 ^ J)) :
    doobDissip E (2 ^ j) f ≤ 2 * (1 / 2 : ℝ) ^ (J - j) * doobDissip E k_phys f := by
  rw [doobDissip_eigen_eq E (2 ^ j) f r hf, doobDissip_eigen_eq E k_phys f r hf]
  have hnorm_nn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg _ _
  have h1 : 1 - r ^ (2 ^ j) ≤ (2 : ℝ) ^ j * (1 - r) := by
    simpa [Nat.cast_pow] using one_sub_pow_le_mul hr0 hr1 (2 ^ j)
  have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ J * (1 - r) ≤ 1 - r ^ (2 ^ J) := by
    have hm := mul_pow_mul_one_sub_le_one_sub_pow hr0 hr1 (2 ^ J)
    have h1r : 0 ≤ 1 - r := by linarith
    have h2J_nn : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
    have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by norm_cast
    rw [hcast] at hm
    have hhalf_le : (1 / 2 : ℝ) * (2 : ℝ) ^ J ≤ (2 : ℝ) ^ J * r ^ (2 ^ J) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hhalf_le h1r
    linarith
  have h3 : 1 - r ^ (2 ^ J) ≤ 1 - r ^ k_phys := by
    have hpow : r ^ k_phys ≤ r ^ (2 ^ J) := pow_le_pow_of_le_one hr0 hr1 hk
    linarith
  have h2pow_eq : (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ (J - j) * (2 : ℝ) ^ J := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hsplit : (2 : ℝ) ^ J = (2 : ℝ) ^ (J - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hsplit, one_div, inv_pow]
    field_simp [h2ne]
  have hscal : 1 - r ^ (2 ^ j) ≤ 2 * (1 / 2 : ℝ) ^ (J - j) * (1 - r ^ k_phys) := by
    have hhalf_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J - j) := by positivity
    calc 1 - r ^ (2 ^ j)
        ≤ (2 : ℝ) ^ j * (1 - r) := h1
      _ = 2 * (1 / 2 : ℝ) ^ (J - j) * ((1 / 2 : ℝ) * (2 : ℝ) ^ J * (1 - r)) := by
            rw [h2pow_eq]; ring
      _ ≤ 2 * (1 / 2 : ℝ) ^ (J - j) * (1 - r ^ (2 ^ J)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * (1 / 2 : ℝ) ^ (J - j) * (1 - r ^ k_phys) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hscal hnorm_nn
  linarith

/-- **Zero-Log-Loss Summed Dyadic Eigenfunction Dissipation Bound:**
For any eigenfunction `P f = r • f` (`0 ≤ r ≤ 1`) with `1 / 2 ≤ r ^ (2 ^ J)` and `2 ^ J ≤ k_phys`:
`∑ j : Fin J, doobDissip E (2 ^ (j : ℕ)) f ≤ 2 * doobDissip E k_phys f`. -/
theorem sum_doobDissip_eigen_dyadic_le
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    {J k_phys : ℕ} (hk : 2 ^ J ≤ k_phys)
    (hlow : (1 / 2 : ℝ) ≤ r ^ (2 ^ J)) :
    ∑ j : Fin J, doobDissip E (2 ^ (j : ℕ)) f ≤ 2 * doobDissip E k_phys f := by
  have hnorm_nn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg _ _
  have hsum_eq : ∑ j : Fin J, doobDissip E (2 ^ (j : ℕ)) f =
      (∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ)))) * l2NormSq (groundStateMeasure E) f := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => doobDissip_eigen_eq E (2 ^ (j : ℕ)) f r hf
  rw [hsum_eq, doobDissip_eigen_eq E k_phys f r hf]
  have h1 := sum_one_sub_pow_two_pow_le_two hr0 hr1 hlow
  have h2 : 1 - r ^ (2 ^ J) ≤ 1 - r ^ k_phys := by
    have hpow : r ^ k_phys ≤ r ^ (2 ^ J) := pow_le_pow_of_le_one hr0 hr1 hk
    linarith
  have hscal : ∑ j : Fin J, (1 - r ^ (2 ^ (j : ℕ))) ≤ 2 * (1 - r ^ k_phys) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hscal hnorm_nn
  linarith

/-- Variance is bounded by the uncentered second moment: `centeredVar π f ≤ l2NormSq π f`. -/
lemma centeredVar_le_l2NormSq
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    centeredVar (groundStateMeasure E) (fun U => f U) ≤
      l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let μ := ∫ V, f V ∂π
  have hf_int : Integrable (fun U => f U) π := f.integrable π
  have hsq_int : Integrable (fun U => (f U) ^ 2) π := (memLp_boundedObs (μ := π) f).integrable_sq
  have hlin_int : Integrable (fun U => 2 * μ * f U) π := hf_int.const_mul (2 * μ)
  have hconst_int : Integrable (fun _ : SpatialConfig (spatialTorus3D L) => μ ^ 2) π :=
    integrable_const _
  have hsub_int : Integrable (fun U => (f U) ^ 2 - 2 * μ * f U) π := hsq_int.sub hlin_int
  have hexp : (fun U => (f U - μ) ^ 2) = fun U => ((f U) ^ 2 - 2 * μ * f U) + μ ^ 2 := by
    ext U; ring
  unfold centeredVar l2NormSq
  change ∫ U, (f U - μ) ^ 2 ∂π ≤ ∫ U, (f U) ^ 2 ∂π
  rw [hexp, integral_add hsub_int hconst_int, integral_sub hsq_int hlin_int,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
  change (∫ U, (f U) ^ 2 ∂π) - 2 * μ * μ + μ ^ 2 ≤ ∫ U, (f U) ^ 2 ∂π
  linarith

/-- **High-Energy Band Immediate Closure (`r ^ (2 ^ J) ≤ 1 / 2`):**
For any eigenfunction `P f = r • f` (`0 ≤ r ≤ 1`) with `r ^ (2 ^ J) ≤ 1 / 2` and `2 ^ J ≤ k_phys`:
`(1 / 2) * centeredVar (groundStateMeasure E) f ≤ doobDissip E k_phys f` unconditionally. -/
theorem doobDissip_highEnergy_eigen_ge_half
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : ∀ U, doobMarkovOp E f U = r * f U)
    {J k_phys : ℕ} (hk : 2 ^ J ≤ k_phys)
    (hhigh : r ^ (2 ^ J) ≤ 1 / 2) :
    (1 / 2 : ℝ) * centeredVar (groundStateMeasure E) (fun U => f U) ≤
      doobDissip E k_phys f := by
  rw [doobDissip_eigen_eq E k_phys f r hf]
  have hpow : r ^ k_phys ≤ r ^ (2 ^ J) := pow_le_pow_of_le_one hr0 hr1 hk
  have hhalf : (1 / 2 : ℝ) ≤ 1 - r ^ k_phys := by linarith
  have hvar := centeredVar_le_l2NormSq E f
  have hnorm_nn : 0 ≤ l2NormSq (groundStateMeasure E) f := l2NormSq_nonneg _ _
  calc (1 / 2 : ℝ) * centeredVar (groundStateMeasure E) (fun U => f U)
      ≤ (1 / 2 : ℝ) * l2NormSq (groundStateMeasure E) f :=
          mul_le_mul_of_nonneg_left hvar (by norm_num)
    _ ≤ (1 - r ^ k_phys) * l2NormSq (groundStateMeasure E) f :=
          mul_le_mul_of_nonneg_right hhalf hnorm_nn

end EigenDoobDissip

end DyadicCompression

-- ============================================================================
-- Section 2: Even-Step Triangle Bridge to `V_terminal` (Zero Commutation)
-- ============================================================================

section EvenStepTriangleBridge

variable {L : ℕ} [NeZero L] {β : ℝ}

lemma doobMarkovOp_add (E : PrincipalEigenpair (spatialTorus3D L) β)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobMarkovOp E (a + b) = doobMarkovOp E a + doobMarkovOp E b := by
  ext U
  change doobMarkovOp E (a + b) U = doobMarkovOp E a U + doobMarkovOp E b U
  rw [doobMarkovOp_apply, doobMarkovOp_apply, doobMarkovOp_apply]
  change (E.r0 * E.ψ0 U)⁻¹ *
        ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * (a + b)) V
          ∂(sliceHaar (spatialTorus3D L)) =
      (E.r0 * E.ψ0 U)⁻¹ *
        ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * a) V
          ∂(sliceHaar (spatialTorus3D L)) +
      (E.r0 * E.ψ0 U)⁻¹ *
        ∫ V, wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * b) V
          ∂(sliceHaar (spatialTorus3D L))
  have hpt : (fun V => wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * (a + b)) V) =
      fun V => (wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * a) V) +
        (wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * b) V) := by
    ext V
    change _ * (E.ψ0 V * (a V + b V)) = _ * (E.ψ0 V * a V) + _ * (E.ψ0 V * b V)
    ring
  have hint : ∀ g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)),
      Integrable (fun V => wilsonTransferKernel (spatialTorus3D L) β U V * (E.ψ0 * g) V)
        (sliceHaar (spatialTorus3D L)) := by
    intro g
    obtain ⟨Mg, hMg⟩ := (E.ψ0 * g).bounded'
    have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hMg (fun _ => 1))
    set MK := kernelCMax (spatialTorus3D L) |β|
    refine Integrable.of_bound
      ((measurable_wilsonTransferKernel_comp (spatialTorus3D L) β measurable_const measurable_id).mul
        (E.ψ0 * g).measurable').aestronglyMeasurable
      (MK * Mg) (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonTransferKernel_pos _ _ _ _)]
    exact mul_le_mul (wilsonTransferKernel_bounds_abs _ _ _ _).2 (hMg V) (abs_nonneg _)
      (kernelCMax_pos _ _).le
  rw [hpt, integral_add (hint a) (hint b)]
  ring

lemma doobMarkovOp_sub (E : PrincipalEigenpair (spatialTorus3D L) β)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobMarkovOp E (a - b) = doobMarkovOp E a - doobMarkovOp E b := by
  have h : a = (a - b) + b := by ext U; change a U = (a U - b U) + b U; ring
  have hadd : doobMarkovOp E a = doobMarkovOp E (a - b) + doobMarkovOp E b := by
    conv_lhs => rw [h]
    exact doobMarkovOp_add E (a - b) b
  ext U
  have hU := congrArg (fun g => g U) hadd
  change _ = doobMarkovOp E a U - doobMarkovOp E b U
  change doobMarkovOp E a U = doobMarkovOp E (a - b) U + doobMarkovOp E b U at hU
  linarith

lemma doobMarkovOp_iterate_add (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (doobMarkovOp E)^[k] (a + b) = (doobMarkovOp E)^[k] a + (doobMarkovOp E)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, doobMarkovOp_add]

lemma doobMarkovOp_iterate_sub (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    (doobMarkovOp E)^[k] (a - b) = (doobMarkovOp E)^[k] a - (doobMarkovOp E)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, doobMarkovOp_sub]

lemma doobMarkovOp_iterate_selfAdjoint (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ (k : ℕ) (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))),
      l2Inner (groundStateMeasure E) a ((doobMarkovOp E)^[k] b) =
        l2Inner (groundStateMeasure E) ((doobMarkovOp E)^[k] a) b
  | 0, _, _ => rfl
  | k + 1, a, b => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
        doobMarkovOp_selfAdjoint, doobMarkovOp_iterate_selfAdjoint E k]

/-- **Exact Parallelogram Identity for `doobDissip E k` (Every `k : ℕ`):**
`doobDissip E k (a + b) + doobDissip E k (a - b) = 2 * doobDissip E k a + 2 * doobDissip E k b`. -/
theorem doobDissip_parallelogram (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E k (a + b) + doobDissip E k (a - b) =
      2 * doobDissip E k a + 2 * doobDissip E k b := by
  let π := groundStateMeasure E
  let Pa := (doobMarkovOp E)^[k] a
  let Pb := (doobMarkovOp E)^[k] b
  have h1 : doobDissip E k (a + b) = ∫ U, ((a + b) * ((a + b) - (Pa + Pb))) U ∂π := by
    unfold doobDissip l2Inner
    rw [doobMarkovOp_iterate_add E k a b]; rfl
  have h2 : doobDissip E k (a - b) = ∫ U, ((a - b) * ((a - b) - (Pa - Pb))) U ∂π := by
    unfold doobDissip l2Inner
    rw [doobMarkovOp_iterate_sub E k a b]; rfl
  rw [h1, h2, ← integral_add (((a + b) * ((a + b) - (Pa + Pb))).integrable π)
    (((a - b) * ((a - b) - (Pa - Pb))).integrable π)]
  have hpt : (fun U => ((a + b) * ((a + b) - (Pa + Pb))) U + ((a - b) * ((a - b) - (Pa - Pb))) U) =
      fun U => 2 * (a * (a - Pa)) U + 2 * (b * (b - Pb)) U := by
    ext U
    change (a U + b U) * ((a U + b U) - (Pa U + Pb U)) +
        (a U - b U) * ((a U - b U) - (Pa U - Pb U)) =
      2 * (a U * (a U - Pa U)) + 2 * (b U * (b U - Pb U))
    ring
  rw [hpt, integral_add (((a * (a - Pa)).integrable π).const_mul 2)
    (((b * (b - Pb)).integrable π).const_mul 2), integral_const_mul, integral_const_mul]
  rfl

/-- **Factor-2 Triangle Inequality for `doobDissip E k` (Every `k : ℕ`):**
`doobDissip E k (a + b) ≤ 2 * doobDissip E k a + 2 * doobDissip E k b`. -/
theorem doobDissip_add_le_two_mul (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E k (a + b) ≤ 2 * doobDissip E k a + 2 * doobDissip E k b := by
  have hpar := doobDissip_parallelogram E k a b
  have hnn := doobDissip_nonneg E k (a - b)
  linarith

/-- **Factor-2 Difference Triangle Inequality for `doobDissip E k`:**
`doobDissip E k (a - b) ≤ 2 * doobDissip E k a + 2 * doobDissip E k b`. -/
theorem doobDissip_sub_le_two_mul (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (a b : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E k (a - b) ≤ 2 * doobDissip E k a + 2 * doobDissip E k b := by
  have hpar := doobDissip_parallelogram E k a b
  have hnn := doobDissip_nonneg E k (a + b)
  linarith

/-- **Exact Even-Step Energy Identity:**
For `k = 2 * m`, `doobDissip E (2 * m) h = l2NormSq π h - l2NormSq π (P^[m] h)`. -/
theorem doobDissip_even_eq_sub_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β) (m : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E (2 * m) h =
      l2NormSq (groundStateMeasure E) h -
        l2NormSq (groundStateMeasure E) ((doobMarkovOp E)^[m] h) := by
  let π := groundStateMeasure E
  have h2m : (doobMarkovOp E)^[2 * m] h = (doobMarkovOp E)^[m] ((doobMarkovOp E)^[m] h) := by
    rw [two_mul, Function.iterate_add_apply]
  have hsub : doobDissip E (2 * m) h =
      l2NormSq π h - l2Inner π h ((doobMarkovOp E)^[2 * m] h) := by
    unfold doobDissip l2Inner l2NormSq
    have hpt : (fun U => h U * (h - (doobMarkovOp E)^[2 * m] h) U) =
        fun U => (h U) ^ 2 - (h * (doobMarkovOp E)^[2 * m] h) U := by
      ext U; change h U * (h U - _) = (h U) ^ 2 - h U * _; ring
    rw [hpt, integral_sub ((memLp_boundedObs (μ := π) h).integrable_sq)
      ((h * (doobMarkovOp E)^[2 * m] h).integrable π)]
    rfl
  rw [hsub, h2m, doobMarkovOp_iterate_selfAdjoint E m h ((doobMarkovOp E)^[m] h)]
  congr 1
  unfold l2Inner l2NormSq
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  ring

/-- **Even-Step Unit Upper Bound:** `doobDissip E (2 * m) h ≤ l2NormSq (groundStateMeasure E) h`. -/
theorem doobDissip_even_le_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β) (m : ℕ)
    (h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E (2 * m) h ≤ l2NormSq (groundStateMeasure E) h := by
  rw [doobDissip_even_eq_sub_l2NormSq]
  linarith [l2NormSq_nonneg (groundStateMeasure E) ((doobMarkovOp E)^[m] h)]

/-- Pullback of a coarse observable `g` along any measurable coarse map `Φ : Cfg L → Cfg L'`. -/
def coarsePullbackObs {L' : ℕ} [NeZero L']
    (Φ : SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L'))
    (hΦ : Measurable Φ)
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L'))) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) where
  toFun U := g (Φ U)
  measurable' := g.measurable'.comp hΦ
  bounded' := by
    obtain ⟨M, hM⟩ := g.bounded'
    exact ⟨M, fun U => hM (Φ U)⟩

/-- **Compressed Coarse Physical-Time Dissipation:**
For any measurable coarse map `Φ : Cfg L → Cfg L'` and coarse observable `g`:
`compressedCoarseDissip E k Φ hΦ g := doobDissip E k (coarsePullbackObs Φ hΦ g)`. -/
def compressedCoarseDissip {L' : ℕ} [NeZero L']
    (E : PrincipalEigenpair (spatialTorus3D L) β) (k : ℕ)
    (Φ : SpatialConfig (spatialTorus3D L) → SpatialConfig (spatialTorus3D L'))
    (hΦ : Measurable Φ)
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L'))) : ℝ :=
  doobDissip E k (coarsePullbackObs Φ hΦ g)

/-- **Clamped Bounded Representative of `π[f | m]`:**
Given `f : BoundedMeasurableObs Cfg` with bound `M` (`∀ U, |f U| ≤ M`), clamping `π[f | m]` to
`[-M, M]` yields a genuine `BoundedMeasurableObs Cfg` that agrees `π`-a.e. with `π[f | m]`. -/
def condExpBoundedObs (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (m : MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm : m ≤ MeasurableSpace.pi) :
    @BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) MeasurableSpace.pi := by
  letI : MeasurableSpace (SpatialConfig (spatialTorus3D L)) := MeasurableSpace.pi
  let M : ℝ := Classical.choose f.nonneg_bound
  have hM : 0 ≤ M := (Classical.choose_spec f.nonneg_bound).1
  exact
    { toFun := fun U => max (-M) (min M ((groundStateMeasure E)[fun V => f V | m] U))
      measurable' := by
        have hm_cond : Measurable (fun U => (groundStateMeasure E)[fun V => f V | m] U) :=
          (stronglyMeasurable_condExp.mono hm).measurable
        exact measurable_const.max (measurable_const.min hm_cond)
      bounded' := ⟨M, fun U => by
        rw [abs_le]
        constructor
        · exact le_max_left _ _
        · exact max_le (by linarith) (min_le_left _ _)⟩ }

/-- Generic probability-measure helper: clamping `μ[f | m]` to `[-M, M]` agrees `μ`-a.e. with
`μ[f | m]` whenever `∀ x, |f x| ≤ M`. -/
private lemma condExp_clamp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure[mΩ] Ω) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf_int : Integrable f μ) {M : ℝ} (hMbd : ∀ x, |f x| ≤ M) :
    (fun x => max (-M) (min M (μ[f | m] x))) =ᵐ[μ] μ[f | m] := by
  letI : MeasurableSpace Ω := mΩ
  haveI : SigmaFinite (μ.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hle_M : μ[f | m] ≤ᵐ[μ] fun _ => M := by
    have h1 : μ[f | m] ≤ᵐ[μ] μ[fun _ => M | m] :=
      condExp_mono hf_int (integrable_const M)
        (Eventually.of_forall fun x => (abs_le.mp (hMbd x)).2)
    have hconst : μ[fun _ => M | m] = fun _ => M := condExp_const hm M
    rwa [hconst] at h1
  have hge_M : (fun _ => -M) ≤ᵐ[μ] μ[f | m] := by
    have h1 : μ[fun _ => -M | m] ≤ᵐ[μ] μ[f | m] :=
      condExp_mono (integrable_const (-M)) hf_int
        (Eventually.of_forall fun x => (abs_le.mp (hMbd x)).1)
    have hconst : μ[fun _ => -M | m] = fun _ => -M := condExp_const hm (-M)
    rwa [hconst] at h1
  filter_upwards [hle_M, hge_M] with x hx_le hx_ge
  rw [min_eq_right hx_le, max_eq_right hx_ge]

/-- `condExpBoundedObs E f m hm` agrees `(groundStateMeasure E)`-a.e. with `π[f | m]`. -/
theorem condExpBoundedObs_ae_eq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (m : MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm : m ≤ MeasurableSpace.pi) :
    (fun U => condExpBoundedObs E f m hm U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m] := by
  letI : MeasurableSpace (SpatialConfig (spatialTorus3D L)) := MeasurableSpace.pi
  exact condExp_clamp_ae_eq (groundStateMeasure E) hm (f.integrable (groundStateMeasure E))
    (Classical.choose_spec f.nonneg_bound).2

/-- **Even-Step Coarse Triangle Bridge to `V_terminal` (Zero Commutation, Zero `hpullback`):**
For any decreasing filtration `m : Fin (J + 1) → MeasurableSpace Cfg` (`m 0 = ⊤`), any
`f : BoundedMeasurableObs Cfg`, any even physical step `2 * m_step`, and any bounded coarse
representative `h_J` with `h_J =ᵐ[π] π[f | m (Fin.last J)]`:
`doobDissip E (2 * m_step) h_J ≤ 2 * doobDissip E (2 * m_step) f + 2 * ∑ j : Fin J, ∫ (Δ_j f)² dπ`. -/
theorem doobDissip_even_coarse_triangle_coupling
    (E : PrincipalEigenpair (spatialTorus3D L) β) {J : ℕ}
    (m : Fin (J + 1) → MeasurableSpace (SpatialConfig (spatialTorus3D L)))
    (hm0 : m 0 = (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D L))))
    (hm_anti : ∀ j : Fin J, m j.succ ≤ m j.castSucc)
    (m_step : ℕ)
    (f h_J : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hh_J : (fun U => h_J U) =ᵐ[groundStateMeasure E]
      (groundStateMeasure E)[fun V => f V | m (Fin.last J)]) :
    doobDissip E (2 * m_step) h_J ≤
      2 * doobDissip E (2 * m_step) f +
        2 * ∑ j : Fin J,
          ∫ U, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
            (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) := by
  let π := groundStateMeasure E
  have hrew : h_J = f - (f - h_J) := by
    ext U; change h_J U = f U - (f U - h_J U); ring
  have htri : doobDissip E (2 * m_step) h_J ≤
      2 * doobDissip E (2 * m_step) f + 2 * doobDissip E (2 * m_step) (f - h_J) := by
    conv_lhs => rw [hrew]
    exact doobDissip_sub_le_two_mul E (2 * m_step) f (f - h_J)
  have heven : doobDissip E (2 * m_step) (f - h_J) ≤ l2NormSq π (f - h_J) :=
    doobDissip_even_le_l2NormSq E m_step (f - h_J)
  -- Express `l2NormSq π (f - h_J) = ∑ j : Fin J, ∫ (Δ_j f)² dπ` via Pythagoras!
  have hpyth_full := wilson_nested_condExp_variance_pythagoras E m hm0 hm_le hm_anti f
  have hpyth_two := twoStep_condExp_pythagoras (μ := π)
    (hm_le (Fin.last J)) le_rfl (memLp_boundedObs (μ := π) f) (∫ V, f V ∂π)
  have hm0_top : π[fun V => f V | (inferInstance : MeasurableSpace _)] = fun V => f V :=
    condExp_of_stronglyMeasurable le_rfl f.measurable'.stronglyMeasurable (f.integrable π)
  rw [hm0_top] at hpyth_two
  have hperp_eq : ∫ U, (f U - π[fun V => f V | m (Fin.last J)] U) ^ 2 ∂π =
      ∑ j : Fin J,
        ∫ U, (π[fun V => f V | m j.castSucc] U - π[fun V => f V | m j.succ] U) ^ 2 ∂π := by
    unfold centeredVar at hpyth_full
    linarith
  have hl2_eq : l2NormSq π (f - h_J) =
      ∫ U, (f U - π[fun V => f V | m (Fin.last J)] U) ^ 2 ∂π := by
    unfold l2NormSq
    refine integral_congr_ae ?_
    filter_upwards [hh_J] with U hU
    change (f U - h_J U) ^ 2 = _
    rw [hU]
  linarith

end EvenStepTriangleBridge

-- ============================================================================
-- Section 3: Reversed-Index AF Geometric Error Closure & J-Independent Gap
-- ============================================================================

section MultiscaleClosure

/-- Reversed-index finite geometric sum: for `0 ≤ q < 1` and any `J : ℕ`,
`∑ j : Fin J, q ^ (J - 1 - (j : ℕ)) ≤ 1 / (1 - q)`. -/
lemma sum_fin_geom_rev_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (J : ℕ) :
    ∑ j : Fin J, q ^ (J - 1 - (j : ℕ)) ≤ 1 / (1 - q) := by
  have hrev : ∑ j : Fin J, q ^ (J - 1 - (j : ℕ)) = ∑ j : Fin J, q ^ (j : ℕ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    change q ^ (J - 1 - (j : ℕ)) = q ^ ((Fin.rev j : Fin J) : ℕ)
    rw [Fin.val_rev]
    congr 1
    omega
  rw [hrev]
  exact sum_fin_geom_le hq0 hq1 J

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **End-to-End `J`-Independent Multiscale Dyadic-to-Coarse Physical Spectral Gap Closure:**
Combines on actual `groundStateMeasure E` and `doobDissip E (2 * m_step) f` (`2 ^ J ≤ 2 * m_step`)
for ANY eigenfunction `P f = r • f` (`0 ≤ r ≤ 1`):
1. Scale-`j` good coercivity against scale-`j`'s **own** dyadic time `2 ^ j`:
   `∫_{G j} (Δ_j f)² dπ ≤ C₀ * doobDissip E (2 ^ j) f`,
2. Reversed-index asymptotic-freedom bad-region errors (decaying from IR `j = J - 1` to UV `j = 0`):
   `∫_{(G j)ᶜ} (Δ_j f)² dπ ≤ η₀ * q_AF ^ (J - 1 - j) * centeredVar π f`,
3. Single terminal coarse spectral gap on `h_J =ᵐ[π] π[f | m (Fin.last J)]`:
   `∫ (π[f | m (Fin.last J)] - E_π[f])² dπ ≤ C_term * doobDissip E (2 * m_step) h_J + ε_term * centeredVar π f`,
to yield the explicit **`J`-independent** physical spectral gap (handling BOTH high-energy
`r ^ (2 ^ J) ≤ 1 / 2` and low-energy `1 / 2 ≤ r ^ (2 ^ J)` bands with zero `J` log loss,
zero `Π_J P = P Π_J` commutation, zero `hpullback`, and zero `c_cmp`):
```
min (1 / 2)
    ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
      (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
  centeredVar (groundStateMeasure E) f ≤ doobDissip E (2 * m_step) f
``` -/
theorem wilson_multiscale_dyadic_to_coarse_gap_closure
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
    {C₀ η₀ q_AF C_term ε_term : ℝ}
    (hC₀ : 0 ≤ C₀) (hη₀ : 0 ≤ η₀) (hq0 : 0 ≤ q_AF) (hq1 : q_AF < 1)
    (hC_term : 0 ≤ C_term)
    (hC_tot_pos : 0 < 2 * C₀ + 2 * C_term * (1 + 2 * C₀))
    (hHard : ∀ j : Fin J,
      ∫ U in G j, ((groundStateMeasure E)[fun V => f V | m j.castSucc] U -
          (groundStateMeasure E)[fun V => f V | m j.succ] U) ^ 2 ∂(groundStateMeasure E) ≤
        C₀ * doobDissip E (2 ^ (j : ℕ)) f)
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
    min (1 / 2 : ℝ)
        ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
          (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
      centeredVar (groundStateMeasure E) (fun U => f U) ≤
        doobDissip E (2 * m_step) f := by
  let π := groundStateMeasure E
  have hvar_nn : 0 ≤ centeredVar π (fun U => f U) := centeredVar_nonneg π _
  rcases le_total (r ^ (2 ^ J)) (1 / 2 : ℝ) with hhigh | hlow
  · -- High-energy band: `r ^ (2 ^ J) ≤ 1 / 2` closes immediately without multiscale splitting
    have hhi := doobDissip_highEnergy_eigen_ge_half E f r hr0 hr1 hf hk hhigh
    calc min (1 / 2 : ℝ)
            ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
              (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
          centeredVar π (fun U => f U)
        ≤ (1 / 2 : ℝ) * centeredVar π (fun U => f U) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hvar_nn
      _ ≤ doobDissip E (2 * m_step) f := hhi
  · -- Low-energy band: `1 / 2 ≤ r ^ (2 ^ J)` uses zero-log-loss dyadic sum + coarse triangle bridge
    have hf_lp : MemLp (fun U => f U) 2 π := memLp_boundedObs (μ := π) f
    set V_UV : ℝ := ∑ j : Fin J,
      ∫ U, (π[fun V => f V | m j.castSucc] U - π[fun V => f V | m j.succ] U) ^ 2 ∂π
    -- Step 1: Bound `V_UV` via dyadic sum (`≤ 2 C₀ Q`) + reversed AF geometric sum (`≤ (η₀/(1-q_AF)) Var`)
    have hUV_sum : V_UV ≤
        (2 * C₀) * doobDissip E (2 * m_step) f +
          (η₀ / (1 - q_AF)) * centeredVar π (fun U => f U) := by
      have hper : ∀ j : Fin J,
          ∫ U, (π[fun V => f V | m j.castSucc] U - π[fun V => f V | m j.succ] U) ^ 2 ∂π ≤
            C₀ * doobDissip E (2 ^ (j : ℕ)) f +
              η₀ * q_AF ^ (J - 1 - (j : ℕ)) * centeredVar π (fun U => f U) := by
        intro j
        have hint_j : Integrable (fun U =>
            (π[fun V => f V | m j.castSucc] U - π[fun V => f V | m j.succ] U) ^ 2) π :=
          ((hf_lp.condExp one_le_two).sub (hf_lp.condExp one_le_two)).integrable_sq
        rw [integral_eq_good_add_bad hint_j (hG j)]
        linarith [hHard j, hBad j]
      have hdyad := sum_doobDissip_eigen_dyadic_le E f r hr0 hr1 hf hk hlow
      have hgeom := sum_fin_geom_rev_le hq0 hq1 J
      calc V_UV
          ≤ ∑ j : Fin J, (C₀ * doobDissip E (2 ^ (j : ℕ)) f +
              η₀ * q_AF ^ (J - 1 - (j : ℕ)) * centeredVar π (fun U => f U)) :=
              Finset.sum_le_sum fun j _ => hper j
        _ = C₀ * (∑ j : Fin J, doobDissip E (2 ^ (j : ℕ)) f) +
              (η₀ * (∑ j : Fin J, q_AF ^ (J - 1 - (j : ℕ)))) * centeredVar π (fun U => f U) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ C₀ * (2 * doobDissip E (2 * m_step) f) +
              (η₀ * (1 / (1 - q_AF))) * centeredVar π (fun U => f U) := by
              refine add_le_add (mul_le_mul_of_nonneg_left hdyad hC₀) ?_
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom hη₀) hvar_nn
        _ = (2 * C₀) * doobDissip E (2 * m_step) f +
              (η₀ / (1 - q_AF)) * centeredVar π (fun U => f U) := by ring
    -- Step 2: Bound `doobDissip E (2 * m_step) h_J` via even-step coarse triangle bridge
    have htri := doobDissip_even_coarse_triangle_coupling E m hm0 hm_le hm_anti m_step f h_J hh_J
    have hQ_coarse : doobDissip E (2 * m_step) h_J ≤
        (2 * (1 + 2 * C₀)) * doobDissip E (2 * m_step) f +
          (2 * (η₀ / (1 - q_AF))) * centeredVar π (fun U => f U) := by
      change doobDissip E (2 * m_step) h_J ≤ 2 * doobDissip E (2 * m_step) f + 2 * V_UV at htri
      linarith
    -- Step 3: Combine `wilson_nested_condExp_variance_pythagoras` + `hUV_sum` + `hTerm` + `hQ_coarse`
    have hpyth := wilson_nested_condExp_variance_pythagoras E m hm0 hm_le hm_anti f
    change centeredVar π (fun U => f U) = V_UV +
      ∫ U, (π[fun V => f V | m (Fin.last J)] U - ∫ V, f V ∂π) ^ 2 ∂π at hpyth
    have hCterm_Q := mul_le_mul_of_nonneg_left hQ_coarse hC_term
    have hmain :
        (1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) * centeredVar π (fun U => f U) ≤
          (2 * C₀ + 2 * C_term * (1 + 2 * C₀)) * doobDissip E (2 * m_step) f := by
      nlinarith
    have hlow_ineq :
        ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
            (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
          centeredVar π (fun U => f U) ≤ doobDissip E (2 * m_step) f := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC_tot_pos]
      linarith
    calc min (1 / 2 : ℝ)
            ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
              (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
          centeredVar π (fun U => f U)
        ≤ ((1 - ((1 + 2 * C_term) * (η₀ / (1 - q_AF)) + ε_term)) /
            (2 * C₀ + 2 * C_term * (1 + 2 * C₀))) *
          centeredVar π (fun U => f U) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hvar_nn
      _ ≤ doobDissip E (2 * m_step) f := hlow_ineq

end MultiscaleClosure

end

end MathIR.YM.SU2MultiscaleEigenDyadicCompression

#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.sum_one_sub_pow_two_pow_le
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.sum_one_sub_pow_two_pow_le_two
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.relativistic_dyadic_sum_le
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.diffusive_dyadic_sum_eq
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_eigen_eq
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_eigen_dyadic_le
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.sum_doobDissip_eigen_dyadic_le
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_highEnergy_eigen_ge_half
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_parallelogram
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_even_eq_sub_l2NormSq
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.condExpBoundedObs_ae_eq
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.doobDissip_even_coarse_triangle_coupling
#print axioms MathIR.YM.SU2MultiscaleEigenDyadicCompression.wilson_multiscale_dyadic_to_coarse_gap_closure
