/-
  MathIR/YM/OSSpectralMeasureBernsteinWidderBridge.lean
  -----------------------------------------------------
  Constructive Yang–Mills Priority F Closure — Unconditional Borel Spectral Measure
  via Hausdorff–Bernstein Complete Monotonicity & Riesz–Markov–Kakutani:
  ("Unconditional" here means for every strongly continuous `OSSemigroup H`; directive §16
  class A, abstract spectral theory with no Wilson-measure input.)

    1. Hausdorff–Bernstein Positivity for Any `OSSemigroup H`:
       For any `S : OSSemigroup H` and `δ ≥ 0`, `A := S.T δ` and `I - A` are commuting
       positive self-adjoint contractions with `A = S.T (δ / 2)^2`, hence for ALL `k, m : ℕ`
       and ALL `ψ : H`:
         `0 ≤ ⟪ψ, (A ^ k * (1 - A) ^ m) ψ⟫`.
       Consequently, every Bernstein polynomial weight
         `L_A(bernsteinPolynomial ℝ n k) = (n.choose k) * ⟪ψ, (A ^ k * (1 - A) ^ (n - k)) ψ⟫`
       is nonnegative and sums to `‖ψ‖ ^ 2`.
    2. Bernstein Moment Functional & Riesz–Markov–Kakutani Borel Measure on `[0, 1]`:
       Using the exact falling-factorial expansion of `j^k` and `bernsteinApproximation_uniform`,
       the Bernstein approximating functionals `B_n(f)` converge for EVERY `f : C(I, ℝ)` to a
       positive linear functional `Λ : C_c(I, ℝ) →ₚ[ℝ] ℝ` satisfying
         `Λ (x ↦ x ^ k) = ⟪ψ, S.T (k * δ) ψ⟫` for all `k : ℕ`.
       Applying `RealRMK.rieszMeasure Λ` yields an actual regular finite Borel measure
       `μ_δ` on `I = Set.Icc (0 : ℝ) 1` reproducing all discrete moments.
    3. Dyadic Extension to All `t ≥ 0`, Zero-Atom Vanishing (`μ_0 {0} = 0`), and
       Pushforward to `[0, ∞)` (`osSpectralMeasure S hCont ψ : Measure ℝ`):
       - Comparing `(x ↦ x ^ (2 ^ r))_* μ_{2^{-r}}` with `μ_1` on all polynomials proves
         `∫ y : I, (y : ℝ) ^ (k / 2 ^ r) ∂μ_1 = ⟪ψ, S.T (k / 2 ^ r) ψ⟫` for all `k ≥ 1, r : ℕ`.
       - Strong continuity + Dominated Convergence extends this to ALL real `t > 0`:
         `∫ y : I, (y : ℝ) ^ t ∂μ_1 = ⟪ψ, S.T t ψ⟫`.
       - Letting `t → 0⁺` via Dominated Convergence forces `μ_1 {0} = 0` unconditionally.
       - Pushing `μ_1` forward under `y ↦ -Real.log (y : ℝ)` produces a finite Borel measure
         `osSpectralMeasure S hCont ψ : Measure ℝ` supported on `[0, ∞)` with
           `∀ t ≥ 0, ⟪ψ, S.T t ψ⟫ = laplaceCorr (osSpectralMeasure S hCont ψ) t`.
    4. Unconditional Discharges & Spectral-Gap Support Equivalence:
       - `osResolvent_stieltjes_unconditional`: discharges `hRep` in
         `OSSpectralMeasureAndGenerator.laplace_to_stieltjes_resolvent`.
       - `osSemigroup_uvTailMass_le_correlator_drop_unconditional` and
         `osSemigroup_uniform_uv_tight_iff_uniform_correlator_drop_vanishing_unconditional`:
         discharges `hRep` in `OSContinuousSemigroupAndTightness`.
       - `osSpectralMeasure_Iio_eq_zero_iff_exp_decay`: exact equivalence
           `osSpectralMeasure S hCont ψ (Set.Iio m) = 0 ↔ ∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    All theorems listed in sections 1–4 above, unconditionally for ANY strongly continuous
    `S : OSSemigroup H` and ANY `ψ : H` (requiring `[CompleteSpace H]` only where the
    Bochner-integral resolvent `osResolvent` is invoked).

  `what_it_does_not_establish`:
    - Constructs the scalar Borel spectral measure `ν_ψ` (`⟪ψ, E(dλ) ψ⟫`) for each vector `ψ`
      rather than a full projection-valued measure `E(Δ) : H →L[ℝ] H` (which follows from `ν_ψ`
      by polarization and Riesz representation of bounded quadratic forms).
    - Does NOT construct continuum 4D `SU(2)` Yang–Mills Schwinger functions or establish
      a physical mass gap `m > 0` for any lattice or continuum gauge theory.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge
import MathIR.YM.OSSpectralMeasureAndGeneratorBridge

open scoped BigOperators RealInnerProductSpace ENNReal unitInterval Topology
open MeasureTheory Filter Topology CompactlySupported CompactlySupportedContinuousMap
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.OSSpectralMeasureAndGenerator

namespace MathIR.YM.OSSpectralMeasureBernsteinWidder

-- ============================================================================
-- 1. Hausdorff–Bernstein Complete Monotonicity for `OSSemigroup H`
-- ============================================================================

section HausdorffBernsteinPositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Self-adjointness of any power `A ^ k` of a self-adjoint bounded linear operator. -/
lemma pow_selfAdjoint {A : H →L[ℝ] H} (hA : ∀ ψ φ : H, ⟪A ψ, φ⟫ = ⟪ψ, A φ⟫) (k : ℕ) :
    ∀ ψ φ : H, ⟪(A ^ k) ψ, φ⟫ = ⟪ψ, (A ^ k) φ⟫ := by
  induction k with
  | zero =>
    intro ψ φ
    simp
  | succ k ih =>
    intro ψ φ
    rw [pow_succ']
    change ⟪A ((A ^ k) ψ), φ⟫ = ⟪ψ, A ((A ^ k) φ)⟫
    rw [hA, ih]
    have hcomm : (A ^ k) (A φ) = A ((A ^ k) φ) := by
      have : A ^ k * A = A * A ^ k := (Commute.refl A).pow_left k
      exact congrFun (congrArg DFunLike.coe this) φ
    rw [hcomm]

/-- For `S : OSSemigroup H` and `δ ≥ 0`, `S.T (δ / 2)` commutes with `1 - S.T δ`. -/
lemma commute_half_one_sub (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) :
    Commute (S.T (δ / 2)) (1 - S.T δ) := by
  have hδ2 : 0 ≤ δ / 2 := by linarith
  have hsq : S.T δ = S.T (δ / 2) * S.T (δ / 2) := by
    have hsplit : δ = δ / 2 + δ / 2 := by ring
    conv_lhs => rw [hsplit]
    exact S.T_add (δ / 2) (δ / 2) hδ2 hδ2
  rw [hsq]
  exact (Commute.one_right _).sub_right ((Commute.refl _).mul_right (Commute.refl _))

/-- For `S : OSSemigroup H` and `δ ≥ 0`, `1 - S.T δ` is self-adjoint. -/
lemma one_sub_T_selfAdjoint (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ ψ φ : H, ⟪(1 - S.T δ) ψ, φ⟫ = ⟪ψ, (1 - S.T δ) φ⟫ := by
  intro ψ φ
  simp only [_root_.sub_apply, one_apply_eq_self,
    inner_sub_left, inner_sub_right, S.T_selfAdjoint δ hδ]

/-- For `S : OSSemigroup H` and `δ ≥ 0`, `1 - S.T δ` is positive semidefinite:
    `0 ≤ ⟪φ, (1 - S.T δ) φ⟫`. -/
lemma inner_one_sub_T_nonneg (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (φ : H) :
    0 ≤ ⟪φ, (1 - S.T δ) φ⟫ := by
  simp only [_root_.sub_apply, one_apply_eq_self,
    inner_sub_right, real_inner_self_eq_norm_sq]
  have hcorr : ⟪φ, S.T δ φ⟫ = ‖S.T (δ / 2) φ‖ ^ 2 := S.corr_eq_norm_sq_half φ hδ
  rw [hcorr]
  have hcontr := S.T_contraction (δ / 2) (by linarith) φ
  nlinarith [norm_nonneg (S.T (δ / 2) φ), norm_nonneg φ]

/-- **Hausdorff–Bernstein Positivity (`inner_T_pow_one_sub_pow_nonneg`):**
    For ANY `S : OSSemigroup H`, `δ ≥ 0`, `k m : ℕ`, and `ψ : H`,
    `0 ≤ ⟪ψ, ((S.T δ) ^ k * (1 - S.T δ) ^ m) ψ⟫`.
    Proved directly by 2-step induction on `m` using `S.T δ = S.T (δ / 2)^2`,
    with ZERO spectral theorem needed! -/
theorem inner_T_pow_one_sub_pow_nonneg (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    ∀ m : ℕ, ∀ ψ : H, 0 ≤ ⟪ψ, ((S.T δ) ^ k * (1 - S.T δ) ^ m) ψ⟫ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      intro ψ
      simp only [pow_zero, mul_one, ← S.T_nat_mul k hδ]
      exact S.corr_nonneg ψ (mul_nonneg (Nat.cast_nonneg k) hδ)
    | 1 =>
      intro ψ
      have hδ2 : 0 ≤ δ / 2 := by linarith
      have hsq : S.T δ = S.T (δ / 2) * S.T (δ / 2) := by
        have hsplit : δ = δ / 2 + δ / 2 := by ring
        conv_lhs => rw [hsplit]
        exact S.T_add (δ / 2) (δ / 2) hδ2 hδ2
      have hcomm : Commute (S.T (δ / 2) ^ k) (1 - S.T δ) :=
        (commute_half_one_sub S hδ).pow_left k
      have hfac : (S.T δ) ^ k * (1 - S.T δ) ^ 1 =
          S.T (δ / 2) ^ k * ((1 - S.T δ) * S.T (δ / 2) ^ k) := by
        rw [pow_one, hsq, (Commute.refl (S.T (δ / 2))).mul_pow k, mul_assoc, ← hsq, hcomm.eq]
      rw [hfac]
      change 0 ≤ ⟪ψ, (S.T (δ / 2) ^ k) ((1 - S.T δ) ((S.T (δ / 2) ^ k) ψ))⟫
      rw [← pow_selfAdjoint (S.T_selfAdjoint (δ / 2) hδ2) k]
      exact inner_one_sub_T_nonneg S hδ _
    | m + 2 =>
      intro ψ
      have hcommA : Commute (S.T δ) (1 - S.T δ) :=
        (Commute.one_right _).sub_right (Commute.refl _)
      have hcommAk : Commute ((S.T δ) ^ k) (1 - S.T δ) := hcommA.pow_left k
      have hfac : (S.T δ) ^ k * (1 - S.T δ) ^ (m + 2) =
          (1 - S.T δ) * (((S.T δ) ^ k * (1 - S.T δ) ^ m) * (1 - S.T δ)) := by
        calc
          (S.T δ) ^ k * (1 - S.T δ) ^ (m + 2)
              = (S.T δ) ^ k * ((1 - S.T δ) * (1 - S.T δ) ^ m * (1 - S.T δ)) := by
                  rw [pow_succ, pow_succ']
          _ = ((S.T δ) ^ k * (1 - S.T δ)) * (1 - S.T δ) ^ m * (1 - S.T δ) := by
                  simp only [mul_assoc]
          _ = ((1 - S.T δ) * (S.T δ) ^ k) * (1 - S.T δ) ^ m * (1 - S.T δ) := by
                  rw [hcommAk.eq]
          _ = (1 - S.T δ) * (((S.T δ) ^ k * (1 - S.T δ) ^ m) * (1 - S.T δ)) := by
                  simp only [mul_assoc]
      rw [hfac]
      change 0 ≤ ⟪ψ, (1 - S.T δ) (((S.T δ) ^ k * (1 - S.T δ) ^ m) ((1 - S.T δ) ψ))⟫
      rw [← one_sub_T_selfAdjoint S hδ]
      exact ih m (by omega) ((1 - S.T δ) ψ)

/-- Operator polynomial functional `L_{δ, ψ}(p) := ⟪ψ, (Polynomial.aeval (S.T δ) p) ψ⟫`. -/
noncomputable def opPolyFunctional (S : OSSemigroup H) (δ : ℝ) (ψ : H) :
    Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := ⟪ψ, (Polynomial.aeval (S.T δ) p) ψ⟫
  map_add' p q := by
    simp only [map_add, _root_.add_apply, inner_add_right]
  map_smul' c p := by
    simp only [map_smul, _root_.smul_apply, real_inner_smul_right, RingHom.id_apply,
      smul_eq_mul]

lemma opPolyFunctional_one (S : OSSemigroup H) (δ : ℝ) (ψ : H) :
    opPolyFunctional S δ ψ 1 = ‖ψ‖ ^ 2 := by
  simp [opPolyFunctional]

lemma opPolyFunctional_X_pow (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H) (k : ℕ) :
    opPolyFunctional S δ ψ (Polynomial.X ^ k) = ⟪ψ, S.T ((k : ℝ) * δ) ψ⟫ := by
  simp [opPolyFunctional, S.T_nat_mul k hδ]

/-- Every Bernstein polynomial weight `L_{δ, ψ}(bernsteinPolynomial ℝ n k)` is nonnegative. -/
lemma opPolyFunctional_bernstein_nonneg (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H)
    (n k : ℕ) :
    0 ≤ opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k) := by
  unfold opPolyFunctional bernsteinPolynomial
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_pow, map_sub, map_one,
    Polynomial.aeval_X, Polynomial.aeval_natCast]
  rw [show ((n.choose k : ℕ) : H →L[ℝ] H) = ((n.choose k : ℝ) • (1 : H →L[ℝ] H)) by
    simp [Nat.cast_smul_eq_nsmul]]
  rw [smul_mul_assoc, one_mul, smul_mul_assoc, _root_.smul_apply, real_inner_smul_right]
  exact mul_nonneg (Nat.cast_nonneg _) (inner_T_pow_one_sub_pow_nonneg S hδ k (n - k) ψ)

/-- The Bernstein weights sum to `‖ψ‖ ^ 2`. -/
lemma sum_opPolyFunctional_bernstein (S : OSSemigroup H) (δ : ℝ) (ψ : H) (n : ℕ) :
    ∑ k : Fin (n + 1), opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k) = ‖ψ‖ ^ 2 := by
  rw [← map_sum, ← Finset.sum_range (fun k => bernsteinPolynomial ℝ n k),
    bernsteinPolynomial.sum ℝ n, opPolyFunctional_one]

end HausdorffBernsteinPositivity

-- ============================================================================
-- 2. Falling-Factorial Identity & Bernstein Functional Convergence
-- ============================================================================

section BernsteinFunctionalConvergence

/-- Combinatorial identity in `ℕ`:
    `j.descFactorial r * n.choose j = n.descFactorial r * (n - r).choose (j - r)` for `r ≤ j ≤ n`. -/
lemma descFactorial_mul_choose (n j r : ℕ) (hrj : r ≤ j) (hjn : j ≤ n) :
    j.descFactorial r * n.choose j = n.descFactorial r * (n - r).choose (j - r) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hstep := ih (by omega)
    have hchoose : (j - r) * (n - r).choose (j - r) =
        (n - r) * (n - (r + 1)).choose (j - (r + 1)) := by
      have h := Nat.add_one_mul_choose_eq (n - (r + 1)) (j - (r + 1))
      have hn1 : n - (r + 1) + 1 = n - r := by omega
      have hj1 : j - (r + 1) + 1 = j - r := by omega
      rw [hn1, hj1] at h
      linarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc
      (j - r) * j.descFactorial r * n.choose j
          = (j - r) * (j.descFactorial r * n.choose j) := by ring
      _ = (j - r) * (n.descFactorial r * (n - r).choose (j - r)) := by rw [hstep]
      _ = n.descFactorial r * ((j - r) * (n - r).choose (j - r)) := by ring
      _ = n.descFactorial r * ((n - r) * (n - (r + 1)).choose (j - (r + 1))) := by rw [hchoose]
      _ = (n - r) * n.descFactorial r * (n - (r + 1)).choose (j - (r + 1)) := by ring

/-- Exact Bernstein falling-factorial polynomial identity:
    for all `r ≤ n`,
    `∑ j : Fin (n + 1), (j.descFactorial r : ℝ) • bernsteinPolynomial ℝ n j = (n.descFactorial r : ℝ) • X ^ r`. -/
lemma sum_descFactorial_bernsteinPolynomial (n r : ℕ) (hrn : r ≤ n) :
    ∑ j : Fin (n + 1), ((j : ℕ).descFactorial r : ℝ) • bernsteinPolynomial ℝ n j =
      (n.descFactorial r : ℝ) • (Polynomial.X : Polynomial ℝ) ^ r := by
  rw [← Finset.sum_range (fun j => (j.descFactorial r : ℝ) • bernsteinPolynomial ℝ n j)]
  have hsplit : ∑ j ∈ Finset.range (n + 1), (j.descFactorial r : ℝ) • bernsteinPolynomial ℝ n j =
      ∑ m ∈ Finset.range (n - r + 1),
        (((m + r).descFactorial r : ℝ) • bernsteinPolynomial ℝ n (m + r)) := by
    have h1 : Finset.range (n + 1) = Finset.range r ∪ Finset.Ico r (n + 1) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range r) (Finset.Ico r (n + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [h1, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ Finset.range r, (j.descFactorial r : ℝ) • bernsteinPolynomial ℝ n j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt : j < r := Finset.mem_range.mp hj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      simp
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      exact ⟨m + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hsub : j - r + r = j := by omega
      rw [hsub]
  rw [hsplit]
  have hterm : ∀ m ∈ Finset.range (n - r + 1),
      ((m + r).descFactorial r : ℝ) • bernsteinPolynomial ℝ n (m + r) =
        ((n.descFactorial r : ℝ) • (Polynomial.X : Polynomial ℝ) ^ r) *
          bernsteinPolynomial ℝ (n - r) m := by
    intro m hm
    have hmle : m + r ≤ n := by
      simp only [Finset.mem_range] at hm
      omega
    have hcomb := descFactorial_mul_choose n (m + r) r (by omega) hmle
    have hcombR : ((m + r).descFactorial r : ℝ) * (n.choose (m + r) : ℝ) =
        (n.descFactorial r : ℝ) * ((n - r).choose m : ℝ) := by
      have hsub : m + r - r = m := by omega
      rw [hsub] at hcomb
      exact_mod_cast hcomb
    unfold bernsteinPolynomial
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    have hexp_sub : n - (m + r) = n - r - m := by omega
    rw [hexp_sub, pow_add]
    have hC : Polynomial.C ((m + r).descFactorial r : ℝ) * (n.choose (m + r) : Polynomial ℝ) =
        Polynomial.C (n.descFactorial r : ℝ) * ((n - r).choose m : Polynomial ℝ) := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_eq_natCast, ← map_mul, ← map_mul, hcombR]
    calc
      Polynomial.C ((m + r).descFactorial r : ℝ) *
          ((n.choose (m + r) : Polynomial ℝ) * (Polynomial.X ^ m * Polynomial.X ^ r) *
            (1 - Polynomial.X) ^ (n - r - m))
          = (Polynomial.C ((m + r).descFactorial r : ℝ) * (n.choose (m + r) : Polynomial ℝ)) *
              (Polynomial.X ^ m * Polynomial.X ^ r) * (1 - Polynomial.X) ^ (n - r - m) := by ring
      _ = (Polynomial.C (n.descFactorial r : ℝ) * ((n - r).choose m : Polynomial ℝ)) *
              (Polynomial.X ^ m * Polynomial.X ^ r) * (1 - Polynomial.X) ^ (n - r - m) := by rw [hC]
      _ = Polynomial.C (n.descFactorial r : ℝ) * Polynomial.X ^ r *
              (((n - r).choose m : Polynomial ℝ) * Polynomial.X ^ m *
                (1 - Polynomial.X) ^ (n - r - m)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernsteinPolynomial.sum ℝ (n - r), mul_one]

/-- Real descending-factorial recurrence:
    `(j : ℝ) * (j.descFactorial r : ℝ) = (j.descFactorial (r + 1) : ℝ) + (r : ℝ) * (j.descFactorial r : ℝ)`. -/
lemma cast_mul_descFactorial_eq (j r : ℕ) :
    (j : ℝ) * (j.descFactorial r : ℝ) =
      (j.descFactorial (r + 1) : ℝ) + (r : ℝ) * (j.descFactorial r : ℝ) := by
  by_cases h : r ≤ j
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
    ring
  · have hlt : j < r := Nat.lt_of_not_ge h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hlt)]
    simp

/-- Every monomial `j ^ k` is a real linear combination of descending factorials `j.descFactorial r`
    (`0 ≤ r ≤ k`) with leading coefficient `c k = 1`. -/
lemma exists_descFactorial_expansion (k : ℕ) :
    ∃ c : ℕ → ℝ, c k = 1 ∧
      ∀ j : ℕ, (j : ℝ) ^ k = ∑ r ∈ Finset.range (k + 1), c r * (j.descFactorial r : ℝ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, rfl, fun j => ?_⟩
    simp
  | succ k ih =>
    rcases ih with ⟨c, hck, hsum⟩
    let c' : ℕ → ℝ := fun r =>
      (if r ≤ k then (r : ℝ) * c r else 0) + (if 1 ≤ r then c (r - 1) else 0)
    refine ⟨c', ?_, fun j => ?_⟩
    · simp only [c', show ¬ (k + 1 ≤ k) by omega, ↓reduceIte,
        show 1 ≤ k + 1 by omega, Nat.add_sub_cancel, zero_add, hck]
    · rw [pow_succ, hsum j, Finset.sum_mul]
      have hterm : ∀ r ∈ Finset.range (k + 1),
          c r * (j.descFactorial r : ℝ) * (j : ℝ) =
            ((r : ℝ) * c r) * (j.descFactorial r : ℝ) +
              c r * (j.descFactorial (r + 1) : ℝ) := by
        intro r _
        have hrec := cast_mul_descFactorial_eq j r
        calc
          c r * (j.descFactorial r : ℝ) * (j : ℝ)
              = c r * ((j : ℝ) * (j.descFactorial r : ℝ)) := by ring
          _ = c r * ((j.descFactorial (r + 1) : ℝ) + (r : ℝ) * (j.descFactorial r : ℝ)) := by
                rw [hrec]
          _ = ((r : ℝ) * c r) * (j.descFactorial r : ℝ) +
                c r * (j.descFactorial (r + 1) : ℝ) := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have h1 : ∑ r ∈ Finset.range (k + 1), ((r : ℝ) * c r) * (j.descFactorial r : ℝ) =
          ∑ r ∈ Finset.range (k + 2),
            (if r ≤ k then (r : ℝ) * c r else 0) * (j.descFactorial r : ℝ) := by
        symm
        rw [Finset.sum_range_succ]
        simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [hrk, ↓reduceIte]
      have h2 : ∑ r ∈ Finset.range (k + 1), c r * (j.descFactorial (r + 1) : ℝ) =
          ∑ r ∈ Finset.range (k + 2),
            (if 1 ≤ r then c (r - 1) else 0) * (j.descFactorial r : ℝ) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [show 1 ≤ r + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [c']
      rw [add_mul]

/-- Asymptotics of normalized descending factorials:
    `(n.descFactorial r : ℝ) / (n : ℝ) ^ k → 0` when `r < k`. -/
lemma tendsto_descFactorial_div_pow_zero {r k : ℕ} (hrk : r < k) :
    Tendsto (fun n : ℕ => (n.descFactorial r : ℝ) / (n : ℝ) ^ k) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hn_pos) k))]
  have hle_nat : n.descFactorial r ≤ n ^ r := Nat.descFactorial_le_pow n r
  have hle_R : (n.descFactorial r : ℝ) ≤ (n : ℝ) ^ r := by exact_mod_cast hle_nat
  have hpow : (n : ℝ) ^ r * (n : ℝ) ≤ (n : ℝ) ^ k := by
    rw [← pow_succ]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact pow_le_pow_right₀ hn1 (by omega)
  rw [div_le_div_iff₀ (pow_pos hn_pos k) hn_pos]
  nlinarith

/-- Asymptotics of normalized descending factorials:
    `(n.descFactorial k : ℝ) / (n : ℝ) ^ k → 1`. -/
lemma tendsto_descFactorial_div_pow_one (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (nhds 1) := by
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)))
      atTop (nhds (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
    refine tendsto_finsetProd (Finset.range k) fun i _ => ?_
    have h0 : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)
    simpa using tendsto_const_nhds.sub h0
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left k 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right k 1) hn))
  have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hdesc_prod : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hin : i ≤ n := le_trans (le_of_lt (Finset.mem_range.mp hi)) hkn
    exact Nat.cast_sub hin
  have hpow : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
  rw [hdesc_prod, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp [hne]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `n`-th Bernstein approximating functional on `C(I, ℝ)`:
    `B_n(f) := ∑ k : Fin (n + 1), f (k /_n) * L_{δ, ψ}(bernsteinPolynomial ℝ n k)`. -/
noncomputable def bernsteinFunctional (S : OSSemigroup H) (δ : ℝ) (ψ : H) (n : ℕ)
    (f : C(I, ℝ)) : ℝ :=
  ∑ k : Fin (n + 1), f (bernstein.z k) * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k)

lemma bernsteinFunctional_add (S : OSSemigroup H) (δ : ℝ) (ψ : H) (n : ℕ) (f g : C(I, ℝ)) :
    bernsteinFunctional S δ ψ n (f + g) =
      bernsteinFunctional S δ ψ n f + bernsteinFunctional S δ ψ n g := by
  unfold bernsteinFunctional
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_mul]

lemma bernsteinFunctional_sub (S : OSSemigroup H) (δ : ℝ) (ψ : H) (n : ℕ) (f g : C(I, ℝ)) :
    bernsteinFunctional S δ ψ n (f - g) =
      bernsteinFunctional S δ ψ n f - bernsteinFunctional S δ ψ n g := by
  unfold bernsteinFunctional
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sub_mul]

lemma bernsteinFunctional_smul (S : OSSemigroup H) (δ : ℝ) (ψ : H) (n : ℕ) (c : ℝ) (f : C(I, ℝ)) :
    bernsteinFunctional S δ ψ n (c • f) = c * bernsteinFunctional S δ ψ n f := by
  unfold bernsteinFunctional
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

lemma bernsteinFunctional_mono (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H) (n : ℕ)
    {f g : C(I, ℝ)} (hfg : f ≤ g) :
    bernsteinFunctional S δ ψ n f ≤ bernsteinFunctional S δ ψ n g := by
  unfold bernsteinFunctional
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (hfg (bernstein.z k))
    (opPolyFunctional_bernstein_nonneg S hδ ψ n k)

/-- Uniform norm bound `|B_n(f)| ≤ ‖f‖ * ‖ψ‖ ^ 2` for all `n : ℕ` and `f : C(I, ℝ)`. -/
lemma abs_bernsteinFunctional_le (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H) (n : ℕ)
    (f : C(I, ℝ)) :
    |bernsteinFunctional S δ ψ n f| ≤ ‖f‖ * ‖ψ‖ ^ 2 := by
  unfold bernsteinFunctional
  calc
    |∑ k : Fin (n + 1), f (bernstein.z k) * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k)|
        ≤ ∑ k : Fin (n + 1),
            |f (bernstein.z k) * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), ‖f‖ * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (opPolyFunctional_bernstein_nonneg S hδ ψ n k)]
          have hf_le : |f (bernstein.z k)| ≤ ‖f‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (bernstein.z k)
          exact mul_le_mul_of_nonneg_right hf_le (opPolyFunctional_bernstein_nonneg S hδ ψ n k)
    _ = ‖f‖ * ∑ k : Fin (n + 1), opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n k) := by
          rw [← Finset.mul_sum]
    _ = ‖f‖ * ‖ψ‖ ^ 2 := by rw [sum_opPolyFunctional_bernstein]

/-- Monomial function `x ↦ (x : ℝ) ^ k` as a continuous map `C(I, ℝ)`. -/
noncomputable def monomialMap (k : ℕ) : C(I, ℝ) :=
  (Polynomial.X ^ k : Polynomial ℝ).toContinuousMapOn I

@[simp]
lemma monomialMap_apply (k : ℕ) (x : I) : monomialMap k x = (x : ℝ) ^ k := by
  simp [monomialMap]

/-- **Exact Moment Convergence (`tendsto_bernsteinFunctional_monomial`):**
    For every `k : ℕ`, `B_n(x ↦ x ^ k) → L_{δ, ψ}(X ^ k) = ⟪ψ, S.T (k * δ) ψ⟫` as `n → ∞`. -/
theorem tendsto_bernsteinFunctional_monomial (S : OSSemigroup H) (δ : ℝ) (ψ : H)
    (k : ℕ) :
    Tendsto (fun n : ℕ => bernsteinFunctional S δ ψ n (monomialMap k)) atTop
      (nhds (opPolyFunctional S δ ψ (Polynomial.X ^ k))) := by
  obtain ⟨c, hck, hsum⟩ := exists_descFactorial_expansion k
  have hlim : Tendsto
      (fun n : ℕ => ∑ r ∈ Finset.range (k + 1),
        c r * ((n.descFactorial r : ℝ) / (n : ℝ) ^ k) * opPolyFunctional S δ ψ (Polynomial.X ^ r))
      atTop
      (nhds (∑ r ∈ Finset.range (k + 1),
        c r * (if r = k then (1 : ℝ) else 0) * opPolyFunctional S δ ψ (Polynomial.X ^ r))) := by
    refine tendsto_finsetSum (Finset.range (k + 1)) fun r hr => ?_
    have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrk : r = k
    · subst hrk
      simp only [↓reduceIte]
      exact (tendsto_const_nhds.mul (tendsto_descFactorial_div_pow_one r)).mul_const _
    · simp only [hrk, ↓reduceIte]
      have hlt : r < k := lt_of_le_of_ne hrle hrk
      exact (tendsto_const_nhds.mul (tendsto_descFactorial_div_pow_zero hlt)).mul_const _
  have htarget : (∑ r ∈ Finset.range (k + 1),
      c r * (if r = k then (1 : ℝ) else 0) * opPolyFunctional S δ ψ (Polynomial.X ^ r)) =
      opPolyFunctional S δ ψ (Polynomial.X ^ k) := by
    rw [Finset.sum_eq_single k]
    · simp [hck]
    · intro r _ hrne
      simp [hrne]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left k 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right k 1) hn))
  unfold bernsteinFunctional
  have hrew : ∀ j : Fin (n + 1),
      monomialMap k (bernstein.z j) * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n j) =
        ∑ r ∈ Finset.range (k + 1),
          (c r / (n : ℝ) ^ k) *
            (((j : ℕ).descFactorial r : ℝ) * opPolyFunctional S δ ψ (bernsteinPolynomial ℝ n j)) := by
    intro j
    rw [monomialMap_apply]
    change (((j : ℕ) : ℝ) / (n : ℝ)) ^ k * _ = _
    rw [div_pow, hsum (j : ℕ), Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hkn
  rw [← Finset.mul_sum]
  have hdesc := sum_descFactorial_bernsteinPolynomial n r hrn
  have happ := congrArg (opPolyFunctional S δ ψ) hdesc
  simp only [map_sum, map_smul, smul_eq_mul] at happ
  rw [happ]
  ring

/-- Every polynomial `p : Polynomial ℝ` has `B_n(p.toContinuousMapOn I) → L_{δ, ψ}(p)`. -/
lemma tendsto_bernsteinFunctional_polynomial (S : OSSemigroup H) (δ : ℝ) (ψ : H)
    (p : Polynomial ℝ) :
    Tendsto (fun n : ℕ => bernsteinFunctional S δ ψ n (p.toContinuousMapOn I)) atTop
      (nhds (opPolyFunctional S δ ψ p)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hfun : (fun n : ℕ => bernsteinFunctional S δ ψ n ((p + q).toContinuousMapOn I)) =
        (fun n : ℕ => bernsteinFunctional S δ ψ n (p.toContinuousMapOn I) +
          bernsteinFunctional S δ ψ n (q.toContinuousMapOn I)) := by
      ext n
      rw [← bernsteinFunctional_add]
      congr 1
      ext x
      simp
    rw [hfun, map_add]
    exact ihp.add ihq
  | monomial k a =>
    have hfun : (fun n : ℕ => bernsteinFunctional S δ ψ n ((Polynomial.monomial k a).toContinuousMapOn I)) =
        (fun n : ℕ => a * bernsteinFunctional S δ ψ n (monomialMap k)) := by
      ext n
      rw [← bernsteinFunctional_smul]
      congr 1
      ext x
      simp [monomialMap, ← Polynomial.C_mul_X_pow_eq_monomial]
    have hval : opPolyFunctional S δ ψ (Polynomial.monomial k a) =
        a * opPolyFunctional S δ ψ (Polynomial.X ^ k) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul, smul_eq_mul]
    rw [hfun, hval]
    exact tendsto_const_nhds.mul (tendsto_bernsteinFunctional_monomial S δ ψ k)

/-- **Cauchy Convergence for ALL `f : C(I, ℝ)` (`cauchySeq_bernsteinFunctional`):**
    By `bernsteinApproximation_uniform` (polynomial density in `C(I, ℝ)`) and the uniform bound
    `|B_n(f)| ≤ ‖f‖ * ‖ψ‖ ^ 2`, `n ↦ B_n(f)` is Cauchy in `ℝ` for every `f : C(I, ℝ)`. -/
theorem cauchySeq_bernsteinFunctional (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H)
    (f : C(I, ℝ)) :
    CauchySeq (fun n : ℕ => bernsteinFunctional S δ ψ n f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℝ := ‖ψ‖ ^ 2 + 1
  have hM : 0 < M := by positivity
  -- Pick a Bernstein polynomial approximation `p` of `f` within `ε / (3 * M)`.
  have happrox := bernsteinApproximation_uniform f
  rw [Metric.tendsto_atTop] at happrox
  obtain ⟨m, hm⟩ := happrox (ε / (3 * M)) (by positivity)
  have hdist_f : ‖f - bernsteinApproximation m f‖ < ε / (3 * M) := by
    have h := hm m le_rfl
    rwa [dist_comm, dist_eq_norm] at h
  -- Write `bernsteinApproximation m f` as `p.toContinuousMapOn I` for an explicit polynomial `p`.
  let p : Polynomial ℝ :=
    ∑ k : Fin (m + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ m k
  have hp_eq : p.toContinuousMapOn I = bernsteinApproximation m f := by
    ext x
    simp only [p, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      bernsteinApproximation.apply, smul_eq_mul, bernstein, mul_comm]
  have hp_cauchy : CauchySeq (fun n : ℕ => bernsteinFunctional S δ ψ n (p.toContinuousMapOn I)) :=
    (tendsto_bernsteinFunctional_polynomial S δ ψ p).cauchySeq
  rw [Metric.cauchySeq_iff] at hp_cauchy
  obtain ⟨N, hN⟩ := hp_cauchy (ε / 3) (by linarith)
  refine ⟨N, fun n hn k hk => ?_⟩
  have h1 : |bernsteinFunctional S δ ψ n (f - p.toContinuousMapOn I)| ≤
      ‖f - p.toContinuousMapOn I‖ * ‖ψ‖ ^ 2 :=
    abs_bernsteinFunctional_le S hδ ψ n _
  have h2 : |bernsteinFunctional S δ ψ k (f - p.toContinuousMapOn I)| ≤
      ‖f - p.toContinuousMapOn I‖ * ‖ψ‖ ^ 2 :=
    abs_bernsteinFunctional_le S hδ ψ k _
  have h3 : |bernsteinFunctional S δ ψ n (p.toContinuousMapOn I) -
      bernsteinFunctional S δ ψ k (p.toContinuousMapOn I)| < ε / 3 := by
    simpa [Real.dist_eq] using hN n hn k hk
  have hsmall : ‖f - p.toContinuousMapOn I‖ * ‖ψ‖ ^ 2 < ε / 3 := by
    rw [hp_eq]
    calc
      ‖f - bernsteinApproximation m f‖ * ‖ψ‖ ^ 2
          ≤ ‖f - bernsteinApproximation m f‖ * M := by
            refine mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (norm_nonneg _)
      _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hdist_f hM
      _ = ε / 3 := by field_simp [ne_of_gt hM]
  have hsplit : bernsteinFunctional S δ ψ n f - bernsteinFunctional S δ ψ k f =
      bernsteinFunctional S δ ψ n (f - p.toContinuousMapOn I) +
        (bernsteinFunctional S δ ψ n (p.toContinuousMapOn I) -
          bernsteinFunctional S δ ψ k (p.toContinuousMapOn I)) -
        bernsteinFunctional S δ ψ k (f - p.toContinuousMapOn I) := by
    rw [bernsteinFunctional_sub, bernsteinFunctional_sub]
    ring
  rw [Real.dist_eq, hsplit]
  have htri1 := abs_sub
    (bernsteinFunctional S δ ψ n (f - p.toContinuousMapOn I) +
      (bernsteinFunctional S δ ψ n (p.toContinuousMapOn I) -
        bernsteinFunctional S δ ψ k (p.toContinuousMapOn I)))
    (bernsteinFunctional S δ ψ k (f - p.toContinuousMapOn I))
  have htri2 := abs_add_le
    (bernsteinFunctional S δ ψ n (f - p.toContinuousMapOn I))
    (bernsteinFunctional S δ ψ n (p.toContinuousMapOn I) -
      bernsteinFunctional S δ ψ k (p.toContinuousMapOn I))
  linarith

/-- The limiting positive linear functional on `C(I, ℝ)`. -/
noncomputable def bernsteinLimitVal (S : OSSemigroup H) (δ : ℝ) (ψ : H) (f : C(I, ℝ)) : ℝ :=
  limUnder atTop (fun n : ℕ => bernsteinFunctional S δ ψ n f)

lemma tendsto_bernsteinFunctional (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H)
    (f : C(I, ℝ)) :
    Tendsto (fun n : ℕ => bernsteinFunctional S δ ψ n f) atTop
      (nhds (bernsteinLimitVal S δ ψ f)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_bernsteinFunctional S hδ ψ f)
  have hEq : bernsteinLimitVal S δ ψ f = L := hL.limUnder_eq
  rwa [hEq]

/-- The limiting positive linear functional `C_c(I, ℝ) →ₚ[ℝ] ℝ` feeding `RealRMK.rieszMeasure`. -/
noncomputable def bernsteinPositiveLinearMap (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H) :
    C_c(I, ℝ) →ₚ[ℝ] ℝ where
  toFun f := bernsteinLimitVal S δ ψ f.toContinuousMap
  map_add' f g := by
    have hf := tendsto_bernsteinFunctional S hδ ψ f.toContinuousMap
    have hg := tendsto_bernsteinFunctional S hδ ψ g.toContinuousMap
    have hfg := tendsto_bernsteinFunctional S hδ ψ (f + g).toContinuousMap
    have hsum : (fun n : ℕ => bernsteinFunctional S δ ψ n (f + g).toContinuousMap) =
        (fun n : ℕ => bernsteinFunctional S δ ψ n f.toContinuousMap +
          bernsteinFunctional S δ ψ n g.toContinuousMap) := by
      ext n
      exact bernsteinFunctional_add S δ ψ n f.toContinuousMap g.toContinuousMap
    rw [hsum] at hfg
    exact tendsto_nhds_unique hfg (hf.add hg)
  map_smul' c f := by
    have hf := tendsto_bernsteinFunctional S hδ ψ f.toContinuousMap
    have hcf := tendsto_bernsteinFunctional S hδ ψ (c • f).toContinuousMap
    have hmul : (fun n : ℕ => bernsteinFunctional S δ ψ n (c • f).toContinuousMap) =
        (fun n : ℕ => c * bernsteinFunctional S δ ψ n f.toContinuousMap) := by
      ext n
      exact bernsteinFunctional_smul S δ ψ n c f.toContinuousMap
    rw [hmul] at hcf
    simpa using tendsto_nhds_unique hcf (tendsto_const_nhds.mul hf)
  monotone' f g hfg := by
    have hf := tendsto_bernsteinFunctional S hδ ψ f.toContinuousMap
    have hg := tendsto_bernsteinFunctional S hδ ψ g.toContinuousMap
    exact le_of_tendsto_of_tendsto hf hg
      (Eventually.of_forall fun n => bernsteinFunctional_mono S hδ ψ n hfg)

/-- The Riesz–Markov–Kakutani Borel measure on `I = [0, 1]` for step size `δ ≥ 0`. -/
noncomputable def unitIntervalSpectralMeasure (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ) (ψ : H) :
    Measure I :=
  RealRMK.rieszMeasure (bernsteinPositiveLinearMap S hδ ψ)

instance unitIntervalSpectralMeasure_isFiniteMeasure (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ψ : H) :
    IsFiniteMeasure (unitIntervalSpectralMeasure S hδ ψ) := by
  unfold unitIntervalSpectralMeasure
  infer_instance

/-- **Discrete Moment Identity on `[0, 1]` (`integral_unitIntervalSpectralMeasure_pow`):**
    For every `δ ≥ 0` and `k : ℕ`,
    `∫ x : I, (x : ℝ) ^ k ∂(unitIntervalSpectralMeasure S hδ ψ) = ⟪ψ, S.T (k * δ) ψ⟫`. -/
theorem integral_unitIntervalSpectralMeasure_pow (S : OSSemigroup H) {δ : ℝ} (hδ : 0 ≤ δ)
    (ψ : H) (k : ℕ) :
    ∫ x : I, (x : ℝ) ^ k ∂(unitIntervalSpectralMeasure S hδ ψ) = ⟪ψ, S.T ((k : ℝ) * δ) ψ⟫ := by
  let fk : C_c(I, ℝ) := ⟨monomialMap k, HasCompactSupport.of_compactSpace _⟩
  have hrmk := RealRMK.integral_rieszMeasure (bernsteinPositiveLinearMap S hδ ψ) fk
  have hval : bernsteinPositiveLinearMap S hδ ψ fk = opPolyFunctional S δ ψ (Polynomial.X ^ k) := by
    change bernsteinLimitVal S δ ψ (monomialMap k) = _
    exact tendsto_nhds_unique
      (tendsto_bernsteinFunctional S hδ ψ (monomialMap k))
      (tendsto_bernsteinFunctional_monomial S δ ψ k)
  rw [hval, opPolyFunctional_X_pow S hδ ψ k] at hrmk
  simpa [unitIntervalSpectralMeasure, fk, monomialMap] using hrmk

/-- Two finite Borel measures on `I = [0, 1]` with identical polynomial moments have the same
    integral on EVERY continuous function `f : C(I, ℝ)`. -/
lemma integral_eq_of_pow_eq {μ₁ μ₂ : Measure I} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hpow : ∀ k : ℕ, ∫ x : I, (x : ℝ) ^ k ∂μ₁ = ∫ x : I, (x : ℝ) ^ k ∂μ₂) (f : C(I, ℝ)) :
    ∫ x : I, f x ∂μ₁ = ∫ x : I, f x ∂μ₂ := by
  -- Step 1: Agreement on all polynomials `p.toContinuousMapOn I`.
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ x : I, (p.toContinuousMapOn I) x ∂μ₁ = ∫ x : I, (p.toContinuousMapOn I) x ∂μ₂ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      have hp1 : Integrable (fun x : I => (p.toContinuousMapOn I) x) μ₁ :=
        (p.toContinuousMapOn I).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq1 : Integrable (fun x : I => (q.toContinuousMapOn I) x) μ₁ :=
        (q.toContinuousMapOn I).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hp2 : Integrable (fun x : I => (p.toContinuousMapOn I) x) μ₂ :=
        (p.toContinuousMapOn I).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hq2 : Integrable (fun x : I => (q.toContinuousMapOn I) x) μ₂ :=
        (q.toContinuousMapOn I).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfun : (fun x : I => ((p + q).toContinuousMapOn I) x) =
          (fun x : I => (p.toContinuousMapOn I) x + (q.toContinuousMapOn I) x) := by
        ext x; simp
      rw [hfun, integral_add hp1 hq1, integral_add hp2 hq2, ihp, ihq]
    | monomial k a =>
      have hfun : (fun x : I => ((Polynomial.monomial k a).toContinuousMapOn I) x) =
          (fun x : I => a * (x : ℝ) ^ k) := by
        ext x; simp [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [hfun, integral_const_mul, integral_const_mul, hpow k]
  -- Step 2: Agreement on `bernsteinApproximation n f` for every `n : ℕ`.
  have hbern : ∀ n : ℕ,
      ∫ x : I, bernsteinApproximation n f x ∂μ₁ = ∫ x : I, bernsteinApproximation n f x ∂μ₂ := by
    intro n
    let p : Polynomial ℝ :=
      ∑ k : Fin (n + 1), Polynomial.C (f (bernstein.z k)) * bernsteinPolynomial ℝ n k
    have hp_eq : ∀ x : I, (p.toContinuousMapOn I) x = bernsteinApproximation n f x := by
      intro x
      simp only [p, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        bernsteinApproximation.apply, smul_eq_mul, bernstein, mul_comm]
    simpa [hp_eq] using hpoly p
  -- Step 3: Pass to the uniform limit `n → ∞` using `bernsteinApproximation_uniform f`.
  have hlim : ∀ (μ : Measure I) [IsFiniteMeasure μ],
      Tendsto (fun n : ℕ => ∫ x : I, bernsteinApproximation n f x ∂μ) atTop
        (nhds (∫ x : I, f x ∂μ)) := by
    intro μ _
    have happrox := bernsteinApproximation_uniform f
    rw [Metric.tendsto_atTop] at happrox ⊢
    intro ε hε
    let M : ℝ := (μ Set.univ).toReal + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := happrox (ε / M) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hdist : ‖bernsteinApproximation n f - f‖ < ε / M := by
      simpa [dist_eq_norm] using hN n hn
    have h1 : Integrable (fun x : I => bernsteinApproximation n f x) μ :=
      (bernsteinApproximation n f).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : I => f x) μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub h1 h2]
    have hbound : ∀ x : I, ‖bernsteinApproximation n f x - f x‖ ≤ ‖bernsteinApproximation n f - f‖ := by
      intro x
      exact ContinuousMap.norm_coe_le_norm (bernsteinApproximation n f - f) x
    calc
      |∫ x : I, (bernsteinApproximation n f x - f x) ∂μ|
          = ‖∫ x : I, (bernsteinApproximation n f x - f x) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : I, ‖bernsteinApproximation n f x - f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : I, ‖bernsteinApproximation n f - f‖ ∂μ :=
            integral_mono (h1.sub h2).norm (integrable_const _) hbound
      _ = (μ Set.univ).toReal * ‖bernsteinApproximation n f - f‖ := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
      _ ≤ M * ‖bernsteinApproximation n f - f‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM
      _ = ε := by field_simp [ne_of_gt hM]
  have hlim1 := hlim μ₁
  have hlim2 := hlim μ₂
  simp_rw [hbern] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end BernsteinFunctionalConvergence

-- ============================================================================
-- 3. Dyadic Extension to All `t ≥ 0`, `μ_0 {0} = 0`, and Pushforward to `[0, ∞)`
-- ============================================================================

section ContinuousTimeAndPushforward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unit-interval power map `x ↦ x ^ m` (`m : ℕ`) as a continuous map `I → I`. -/
def unitIntervalPow (m : ℕ) : I → I :=
  fun x => ⟨(x : ℝ) ^ m, pow_nonneg x.2.1 m, pow_le_one₀ x.2.1 x.2.2⟩

lemma continuous_unitIntervalPow (m : ℕ) : Continuous (unitIntervalPow m) :=
  Continuous.subtype_mk (continuous_subtype_val.pow m) _

/-- **Dyadic Rational Moment Identity on `[0, 1]`:**
    For the SINGLE base measure `μ_1 := unitIntervalSpectralMeasure S zero_le_one ψ`,
    for EVERY `k ≥ 1` and `r : ℕ`,
    `∫ y : I, (y : ℝ) ^ ((k : ℝ) / (2 : ℝ) ^ r) ∂μ_1 = ⟪ψ, S.T ((k : ℝ) / (2 : ℝ) ^ r) ψ⟫`. -/
theorem integral_unitIntervalSpectralMeasure_dyadic (S : OSSemigroup H) (ψ : H)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∫ y : I, (y : ℝ) ^ ((k : ℝ) / (2 : ℝ) ^ r) ∂(unitIntervalSpectralMeasure S zero_le_one ψ) =
      ⟪ψ, S.T ((k : ℝ) / (2 : ℝ) ^ r) ψ⟫ := by
  let δr : ℝ := 1 / (2 : ℝ) ^ r
  have hδr : 0 ≤ δr := by positivity
  let μ1 : Measure I := unitIntervalSpectralMeasure S zero_le_one ψ
  let μr : Measure I := unitIntervalSpectralMeasure S hδr ψ
  let pr : I → I := unitIntervalPow (2 ^ r)
  have hpr_meas : Measurable pr := (continuous_unitIntervalPow (2 ^ r)).measurable
  -- Compare `μr.map pr` with `μ1` on all monomials `y ^ m`.
  have hpow : ∀ m : ℕ, ∫ y : I, (y : ℝ) ^ m ∂(μr.map pr) = ∫ y : I, (y : ℝ) ^ m ∂μ1 := by
    intro m
    have hcont : Continuous (fun y : I => (y : ℝ) ^ m) := continuous_subtype_val.pow m
    rw [integral_map hpr_meas.aemeasurable hcont.aestronglyMeasurable]
    have hfun : (fun x : I => ((pr x : I) : ℝ) ^ m) = (fun x : I => (x : ℝ) ^ (2 ^ r * m)) := by
      ext x
      dsimp [pr, unitIntervalPow]
      rw [← pow_mul]
    rw [hfun, integral_unitIntervalSpectralMeasure_pow S hδr ψ (2 ^ r * m),
      integral_unitIntervalSpectralMeasure_pow S zero_le_one ψ m]
    congr 2
    dsimp [δr]
    have h2ne : (2 : ℝ) ^ r ≠ 0 := by positivity
    push_cast
    field_simp [h2ne]
  -- Apply agreement to the continuous function `g(y) := (y : ℝ) ^ ((k : ℝ) / 2 ^ r)`.
  have hexp_pos : 0 < (k : ℝ) / (2 : ℝ) ^ r := by positivity
  let g : C(I, ℝ) :=
    ⟨fun y : I => (y : ℝ) ^ ((k : ℝ) / (2 : ℝ) ^ r),
      continuous_subtype_val.rpow_const fun _ => Or.inr (le_of_lt hexp_pos)⟩
  have hEq := integral_eq_of_pow_eq hpow g
  change ∫ y : I, g y ∂μ1 = _
  rw [← hEq, integral_map hpr_meas.aemeasurable g.continuous.aestronglyMeasurable]
  have hcomp : (fun x : I => g (pr x)) = (fun x : I => (x : ℝ) ^ k) := by
    ext x
    dsimp [g, pr, unitIntervalPow]
    rw [← Real.rpow_natCast (x : ℝ) (2 ^ r), ← Real.rpow_mul x.2.1]
    have h2ne : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hmul : ((2 ^ r : ℕ) : ℝ) * ((k : ℝ) / (2 : ℝ) ^ r) = (k : ℝ) := by
      push_cast
      field_simp [h2ne]
    rw [hmul, Real.rpow_natCast]
  rw [hcomp, integral_unitIntervalSpectralMeasure_pow S hδr ψ k]
  congr 2
  dsimp [δr]
  ring

/-- **Continuous-Time Moment Identity on `[0, 1]` (`integral_unitIntervalSpectralMeasure_rpow`):**
    For ANY strongly continuous `S : OSSemigroup H`, `ψ : H`, and ALL real `t > 0`:
    `∫ y : I, (y : ℝ) ^ t ∂(unitIntervalSpectralMeasure S zero_le_one ψ) = ⟪ψ, S.T t ψ⟫`. -/
theorem integral_unitIntervalSpectralMeasure_rpow (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    ∫ y : I, (y : ℝ) ^ t ∂(unitIntervalSpectralMeasure S zero_le_one ψ) = ⟪ψ, S.T t ψ⟫ := by
  let μ1 : Measure I := unitIntervalSpectralMeasure S zero_le_one ψ
  -- Choose positive dyadic approximants `q r := (⌊t * 2 ^ r⌋₊ + 1) / 2 ^ r → t`.
  let k : ℕ → ℕ := fun r => Nat.floor (t * (2 : ℝ) ^ r) + 1
  let q : ℕ → ℝ := fun r => (k r : ℝ) / (2 : ℝ) ^ r
  have hq_gt : ∀ r : ℕ, t < q r := by
    intro r
    dsimp [q, k]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    rw [lt_div_iff₀ h2pos]
    push_cast
    exact Nat.lt_floor_add_one (t * (2 : ℝ) ^ r)
  have hq_le : ∀ r : ℕ, q r ≤ t + 1 / (2 : ℝ) ^ r := by
    intro r
    dsimp [q, k]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hfl : (Nat.floor (t * (2 : ℝ) ^ r) : ℝ) ≤ t * (2 : ℝ) ^ r :=
      Nat.floor_le (by positivity)
    rw [div_le_iff₀ h2pos]
    push_cast
    have : (t + 1 / (2 : ℝ) ^ r) * (2 : ℝ) ^ r = t * (2 : ℝ) ^ r + 1 := by
      field_simp [ne_of_gt h2pos]
    linarith
  have hq_tendsto : Tendsto q atTop (nhds t) := by
    have hhalf : Tendsto (fun r : ℕ => t + 1 / (2 : ℝ) ^ r) atTop (nhds (t + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hinv : Tendsto (fun r : ℕ => ((1 / 2 : ℝ) ^ r)) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine hinv.congr fun r => ?_
      rw [one_div, inv_pow, one_div]
    rw [add_zero] at hhalf
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
      (fun r => le_of_lt (hq_gt r)) hq_le
  -- RHS limit: `⟪ψ, S.T (q r) ψ⟫ → ⟪ψ, S.T t ψ⟫`.
  have hRHS : Tendsto (fun r : ℕ => ⟪ψ, S.T (q r) ψ⟫) atTop (nhds ⟪ψ, S.T t ψ⟫) := by
    have hc : ContinuousWithinAt (fun s : ℝ => ⟪ψ, S.T s ψ⟫) (Set.Ici 0) t :=
      continuousWithinAt_const.inner (hCont t (le_of_lt ht))
    have hmem : Tendsto q atTop (nhdsWithin t (Set.Ici 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within q hq_tendsto
        (Eventually.of_forall fun r => le_of_lt (lt_trans ht (hq_gt r)))
    exact hc.tendsto.comp hmem
  -- LHS limit: by Dominated Convergence on `I`.
  have hLHS : Tendsto (fun r : ℕ => ∫ y : I, (y : ℝ) ^ (q r) ∂μ1) atTop
      (nhds (∫ y : I, (y : ℝ) ^ t ∂μ1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const (1 : ℝ)) ?_ ?_
    · intro r
      have hpos : 0 < q r := lt_trans ht (hq_gt r)
      exact (continuous_subtype_val.rpow_const fun _ => Or.inr (le_of_lt hpos)).aestronglyMeasurable
    · intro r
      refine Eventually.of_forall fun y => ?_
      have hpos : 0 < q r := lt_trans ht (hq_gt r)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg y.2.1 _)]
      exact Real.rpow_le_one y.2.1 y.2.2 (le_of_lt hpos)
    · refine Eventually.of_forall fun y => ?_
      by_cases hy0 : (y : ℝ) = 0
      · have hfun : (fun r : ℕ => (y : ℝ) ^ (q r)) = fun _ => (0 : ℝ) := by
          ext r
          rw [hy0, Real.zero_rpow (ne_of_gt (lt_trans ht (hq_gt r)))]
        rw [hfun, hy0, Real.zero_rpow (ne_of_gt ht)]
        exact tendsto_const_nhds
      · have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
        exact (ContinuousAt.tendsto (Real.continuousAt_const_rpow (ne_of_gt hy_pos))).comp hq_tendsto
  -- Identify LHS = RHS at every `r : ℕ`.
  have hEq_r : ∀ r : ℕ, ∫ y : I, (y : ℝ) ^ (q r) ∂μ1 = ⟪ψ, S.T (q r) ψ⟫ := by
    intro r
    exact integral_unitIntervalSpectralMeasure_dyadic S ψ (by dsimp [k]; omega) r
  simp_rw [hEq_r] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- **Unconditional Zero-Atom Vanishing (`unitIntervalSpectralMeasure_zero_eq_zero`):**
    For ANY strongly continuous `S : OSSemigroup H` and ANY `ψ : H`, the unit-interval
    spectral measure has ZERO mass at `0 ∈ [0, 1]`. -/
theorem unitIntervalSpectralMeasure_zero_eq_zero (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) :
    unitIntervalSpectralMeasure S zero_le_one ψ ({(0 : I)} : Set I) = 0 := by
  let μ1 : Measure I := unitIntervalSpectralMeasure S zero_le_one ψ
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_tendsto : Tendsto t atTop (nhds 0) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- RHS: `⟪ψ, S.T (t n) ψ⟫ → ⟪ψ, S.T 0 ψ⟫ = ‖ψ‖ ^ 2 = (μ1 univ).toReal`.
  have hRHS : Tendsto (fun n : ℕ => ⟪ψ, S.T (t n) ψ⟫) atTop (nhds (μ1 Set.univ).toReal) := by
    have hc : ContinuousWithinAt (fun s : ℝ => ⟪ψ, S.T s ψ⟫) (Set.Ici 0) 0 :=
      continuousWithinAt_const.inner (hCont 0 Set.self_mem_Ici)
    have hmem : Tendsto t atTop (nhdsWithin 0 (Set.Ici 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_tendsto
        (Eventually.of_forall fun n => le_of_lt (ht_pos n))
    have hlim := hc.tendsto.comp hmem
    have h0val : ⟪ψ, S.T 0 ψ⟫ = (μ1 Set.univ).toReal := by
      have h := integral_unitIntervalSpectralMeasure_pow S zero_le_one ψ 0
      simpa [μ1, Measure.real_def] using h.symm
    rwa [h0val] at hlim
  -- LHS: `∫ y, y ^ (t n) ∂μ1 → (μ1 ({0}ᶜ)).toReal` by Dominated Convergence.
  let ind : I → ℝ := ({(0 : I)}ᶜ : Set I).indicator (fun _ => (1 : ℝ))
  have hLHS : Tendsto (fun n : ℕ => ∫ y : I, (y : ℝ) ^ (t n) ∂μ1) atTop
      (nhds (∫ y : I, ind y ∂μ1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const (1 : ℝ)) ?_ ?_
    · intro n
      exact (continuous_subtype_val.rpow_const fun _ => Or.inr (le_of_lt (ht_pos n))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg y.2.1 _)]
      exact Real.rpow_le_one y.2.1 y.2.2 (le_of_lt (ht_pos n))
    · refine Eventually.of_forall fun y => ?_
      by_cases hy0 : y = (0 : I)
      · subst hy0
        have hfun : (fun n : ℕ => ((0 : I) : ℝ) ^ (t n)) = fun _ => (0 : ℝ) := by
          ext n
          exact Real.zero_rpow (ne_of_gt (ht_pos n))
        have hind0 : ind (0 : I) = 0 := by simp [ind]
        rw [hfun, hind0]
        exact tendsto_const_nhds
      · have hy_ne : (y : ℝ) ≠ 0 := fun h => hy0 (Subtype.ext h)
        have hind1 : ind y = 1 := by simp [ind, hy0]
        rw [hind1]
        have hlim := (ContinuousAt.tendsto (Real.continuousAt_const_rpow hy_ne)).comp ht_tendsto
        simpa [Function.comp_def, Real.rpow_zero] using hlim
  have hEq_n : ∀ n : ℕ, ∫ y : I, (y : ℝ) ^ (t n) ∂μ1 = ⟪ψ, S.T (t n) ψ⟫ := fun n =>
    integral_unitIntervalSpectralMeasure_rpow S ψ hCont (ht_pos n)
  simp_rw [hEq_n] at hLHS
  have hcompl_eq : (μ1 ({(0 : I)}ᶜ : Set I)).toReal = (μ1 Set.univ).toReal := by
    have h := tendsto_nhds_unique hLHS hRHS
    have hint_ind : ∫ y : I, ind y ∂μ1 = (μ1 ({(0 : I)}ᶜ : Set I)).toReal := by
      dsimp [ind]
      rw [integral_indicator (measurableSet_singleton (0 : I)).compl, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def]
    rwa [hint_ind] at h
  have hcompl_enn : μ1 ({(0 : I)}ᶜ : Set I) = μ1 Set.univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ1 _) (measure_ne_top μ1 _)).mp hcompl_eq
  have hadd : μ1 ({(0 : I)} : Set I) + μ1 ({(0 : I)}ᶜ : Set I) = μ1 Set.univ :=
    measure_add_measure_compl (measurableSet_singleton (0 : I))
  rw [hcompl_enn] at hadd
  have hfin : μ1 Set.univ ≠ ⊤ := measure_ne_top μ1 _
  exact ENNReal.add_right_inj hfin |>.mp (by simpa using hadd)

/-- Spectral energy map `y ↦ -Real.log (y : ℝ)` from `I = [0, 1]` to `[0, ∞) ⊆ ℝ`. -/
noncomputable def negLogMap (y : I) : ℝ :=
  -Real.log (y : ℝ)

lemma measurable_negLogMap : Measurable negLogMap :=
  (Real.measurable_log.comp measurable_subtype_coe).neg

lemma negLogMap_nonneg (y : I) : 0 ≤ negLogMap y := by
  unfold negLogMap
  by_cases hy0 : (y : ℝ) = 0
  · simp [hy0]
  · have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm hy0)
    have hlog : Real.log (y : ℝ) ≤ 0 := Real.log_nonpos (le_of_lt hy_pos) y.2.2
    linarith

/-- **Unconditional Borel Spectral Measure `osSpectralMeasure S ψ hCont : Measure ℝ`:**
    Constructed directly from ANY strongly continuous `S : OSSemigroup H` and ANY `ψ : H`
    as the pushforward of the Riesz–Markov–Kakutani measure on `[0, 1]` under `y ↦ -log y`. -/
noncomputable def osSpectralMeasure (S : OSSemigroup H) (ψ : H)
    (_hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) : Measure ℝ :=
  (unitIntervalSpectralMeasure S zero_le_one ψ).map negLogMap

instance osSpectralMeasure_isFiniteMeasure (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) :
    IsFiniteMeasure (osSpectralMeasure S ψ hCont) := by
  unfold osSpectralMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- The constructed spectral measure is supported on `[0, ∞)` (`ν_ψ (Iio 0) = 0`). -/
theorem osSpectralMeasure_support_nonneg (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) :
    osSpectralMeasure S ψ hCont (Set.Iio 0) = 0 := by
  unfold osSpectralMeasure
  rw [Measure.map_apply measurable_negLogMap measurableSet_Iio]
  have hempty : negLogMap ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact negLogMap_nonneg y
  rw [hempty, measure_empty]

/-- Total spectral mass equals `‖ψ‖ ^ 2`. -/
theorem osSpectralMeasure_univ (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) :
    (osSpectralMeasure S ψ hCont Set.univ).toReal = ‖ψ‖ ^ 2 := by
  unfold osSpectralMeasure
  rw [Measure.map_apply measurable_negLogMap MeasurableSet.univ, Set.preimage_univ]
  have h0 := integral_unitIntervalSpectralMeasure_pow S zero_le_one ψ 0
  simpa [Measure.real_def, real_inner_self_eq_norm_sq] using h0

/-- **UNCONDITIONAL BERNSTEIN–WIDDER SPECTRAL REPRESENTATION (`osSemigroup_corr_eq_laplaceCorr`):**
    For ANY strongly continuous `S : OSSemigroup H`, ANY `ψ : H`, and ALL real `t ≥ 0`:
    `⟪ψ, S.T t ψ⟫ = laplaceCorr (osSpectralMeasure S ψ hCont) t`. -/
theorem osSemigroup_corr_eq_laplaceCorr (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪ψ, S.T t ψ⟫ = laplaceCorr (osSpectralMeasure S ψ hCont) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [laplaceCorr_zero, osSpectralMeasure_univ, S.T_zero_apply, real_inner_self_eq_norm_sq]
  · unfold laplaceCorr osSpectralMeasure
    have hcont_exp : Continuous (fun E : ℝ => Real.exp (-t * E)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [integral_map measurable_negLogMap.aemeasurable hcont_exp.aestronglyMeasurable]
    have hae : ∀ᵐ y ∂(unitIntervalSpectralMeasure S zero_le_one ψ),
        Real.exp (-t * negLogMap y) = (y : ℝ) ^ t := by
      have hne0 : ∀ᵐ y ∂(unitIntervalSpectralMeasure S zero_le_one ψ), y ≠ (0 : I) := by
        rw [ae_iff]
        have hset : {y : I | ¬ (y ≠ (0 : I))} = ({(0 : I)} : Set I) := by
          ext y; simp
        rw [hset]
        exact unitIntervalSpectralMeasure_zero_eq_zero S ψ hCont
      filter_upwards [hne0] with y hy
      have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun h => hy (Subtype.ext h.symm))
      unfold negLogMap
      rw [Real.rpow_def_of_pos hy_pos]
      congr 1
      ring
    rw [integral_congr_ae hae, integral_unitIntervalSpectralMeasure_rpow S ψ hCont ht_pos]

end ContinuousTimeAndPushforward

-- ============================================================================
-- 4. Unconditional Discharges & Spectral-Gap Support Equivalence
-- ============================================================================

section UnconditionalDischargesAndSpectralGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Unconditional Stieltjes Resolvent Representation (`osResolvent_stieltjes_unconditional`):**
    Discharges the external `hRep` spectral-measure hypothesis in
    `OSSpectralMeasureAndGenerator.laplace_to_stieltjes_resolvent`: for ANY strongly continuous
    `S : OSSemigroup H` on a complete real inner-product space `H`, ANY `ψ : H`, and ANY `lam > 0`:
    `⟪ψ, osResolvent S lam ψ⟫ = ∫ E, (lam + E)⁻¹ ∂(osSpectralMeasure S ψ (hCont ψ))`. -/
theorem osResolvent_stieltjes_unconditional [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ φ : H, ContinuousOn (fun t : ℝ => S.T t φ) (Set.Ici 0))
    (ψ : H) {lam : ℝ} (hlam : 0 < lam) :
    ⟪ψ, osResolvent S lam ψ⟫ =
      ∫ E, (lam + E)⁻¹ ∂(osSpectralMeasure S ψ (hCont ψ)) :=
  laplace_to_stieltjes_resolvent S hCont
    (osSpectralMeasure_support_nonneg S ψ (hCont ψ))
    (fun _ ht => osSemigroup_corr_eq_laplaceCorr S ψ (hCont ψ) ht)
    hlam

/-- **Unconditional Correlator-Tail Markov Bound:**
    Discharges `hRep` in `OSContinuousSemigroupAndTightness.uvTailMass_le_correlator_drop`:
    `(1 - exp(-t * E_cut)) * uvTailMass ν_ψ E_cut ≤ ‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫`. -/
theorem osSemigroup_uvTailMass_le_correlator_drop_unconditional (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0))
    {t E_cut : ℝ} (ht : 0 < t) (hE : 0 < E_cut) :
    (1 - Real.exp (-t * E_cut)) * uvTailMass (osSpectralMeasure S ψ hCont) E_cut ≤
      ‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫ := by
  have h := uvTailMass_le_correlator_drop (osSpectralMeasure_support_nonneg S ψ hCont) ht hE
  rw [laplaceCorr_zero, osSpectralMeasure_univ,
    ← osSemigroup_corr_eq_laplaceCorr S ψ hCont (le_of_lt ht)] at h
  exact h

/-- **Unconditional Linearized Correlator-Drop Upper Bound:**
    `‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫ ≤ t * E_cut * ‖ψ‖ ^ 2 + uvTailMass ν_ψ E_cut`. -/
theorem osSemigroup_correlator_drop_le_linear_add_unconditional (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0))
    {t E_cut : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E_cut) :
    ‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫ ≤
      t * E_cut * ‖ψ‖ ^ 2 + uvTailMass (osSpectralMeasure S ψ hCont) E_cut := by
  have h := correlator_drop_le_linear_add (osSpectralMeasure_support_nonneg S ψ hCont) ht hE
  rw [laplaceCorr_zero, osSpectralMeasure_univ,
    ← osSemigroup_corr_eq_laplaceCorr S ψ hCont ht] at h
  exact h

/-- **Unconditional `P0.2-resolvent-drop-equiv` for Strongly Continuous OS Semigroups:**
    For any uniformly norm-bounded family of strongly continuous OS semigroups and states
    `(S_α, ψ_α)`, uniform UV spectral tightness of `osSpectralMeasure` is equivalent to
    uniform small-time correlator-drop vanishing `‖ψ_α‖ ^ 2 - ⟪ψ_α, S_α.T t ψ_α⟫ → 0`. -/
theorem osSemigroup_uniform_uv_tight_iff_uniform_correlator_drop_vanishing_unconditional
    {ι : Type*} (S : ι → OSSemigroup H) (ψ : ι → H)
    (hCont : ∀ α, ContinuousOn (fun t : ℝ => (S α).T t (ψ α)) (Set.Ici 0))
    (hbound : ∃ M : ℝ, 0 < M ∧ ∀ α, ‖ψ α‖ ^ 2 ≤ M) :
    (∀ ε > 0, ∃ E_cut > 0, ∀ α, uvTailMass (osSpectralMeasure (S α) (ψ α) (hCont α)) E_cut ≤ ε) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t ≤ δ → ∀ α,
        ‖ψ α‖ ^ 2 - ⟪ψ α, (S α).T t (ψ α)⟫ ≤ ε) := by
  have hbound' : ∃ M : ℝ, 0 < M ∧
      ∀ α, (osSpectralMeasure (S α) (ψ α) (hCont α) Set.univ).toReal ≤ M := by
    rcases hbound with ⟨M, hM, hle⟩
    exact ⟨M, hM, fun α => by rw [osSpectralMeasure_univ]; exact hle α⟩
  have hequiv := uniform_uv_tight_iff_uniform_correlator_drop_vanishing
    (fun α => osSpectralMeasure (S α) (ψ α) (hCont α))
    (fun α => osSpectralMeasure_support_nonneg (S α) (ψ α) (hCont α))
    hbound'
  refine hequiv.trans ?_
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hle⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht_pos ht_le α => ?_⟩
    have hα := hle t ht_pos ht_le α
    rwa [laplaceCorr_zero, osSpectralMeasure_univ,
      ← osSemigroup_corr_eq_laplaceCorr (S α) (ψ α) (hCont α) (le_of_lt ht_pos)] at hα
  · intro h ε hε
    obtain ⟨δ, hδ, hle⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht_pos ht_le α => ?_⟩
    rw [laplaceCorr_zero, osSpectralMeasure_univ,
      ← osSemigroup_corr_eq_laplaceCorr (S α) (ψ α) (hCont α) (le_of_lt ht_pos)]
    exact hle t ht_pos ht_le α

/-- **Exact Spectral-Gap Support Equivalence (`osSpectralMeasure_Iio_eq_zero_iff_exp_decay`):**
    For ANY strongly continuous `S : OSSemigroup H`, ANY `ψ : H`, and ANY `m : ℝ`:
    the spectral measure `ν_ψ` has zero mass below `m` (`ν_ψ (Set.Iio m) = 0`) if and only if
    `∀ t ≥ 0, ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖`! -/
theorem osSpectralMeasure_Iio_eq_zero_iff_exp_decay (S : OSSemigroup H) (ψ : H)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) (m : ℝ) :
    osSpectralMeasure S ψ hCont (Set.Iio m) = 0 ↔
      ∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖ := by
  let ν : Measure ℝ := osSpectralMeasure S ψ hCont
  have hsupp : ν (Set.Iio 0) = 0 := osSpectralMeasure_support_nonneg S ψ hCont
  have huniv : (ν Set.univ).toReal = ‖ψ‖ ^ 2 := osSpectralMeasure_univ S ψ hCont
  constructor
  · -- (⇒) `ν (Iio m) = 0` implies `‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖` for all `t ≥ 0`.
    intro hgap t ht
    have hae_m : ∀ᵐ E ∂ν, m ≤ E := by
      rw [ae_iff]
      have hset : {E : ℝ | ¬ (m ≤ E)} = Set.Iio m := by
        ext E; simp [Set.mem_Iio]
      rw [hset]
      exact hgap
    have h2t : 0 ≤ 2 * t := by linarith
    have hnorm_sq : ‖S.T t ψ‖ ^ 2 = ∫ E, Real.exp (-(2 * t) * E) ∂ν := by
      have h1 := S.corr_eq_norm_sq_half ψ h2t
      have h2 := osSemigroup_corr_eq_laplaceCorr S ψ hCont h2t
      have hdiv : 2 * t / 2 = t := by ring
      rw [hdiv] at h1
      exact h1.symm.trans h2
    have hle_int : ∫ E, Real.exp (-(2 * t) * E) ∂ν ≤
        ∫ _E, Real.exp (-(2 * t) * m) ∂ν := by
      refine integral_mono_ae (integrable_exp_neg_mul hsupp h2t) (integrable_const _) ?_
      filter_upwards [hae_m] with E hE
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hrhs_int : ∫ _E, Real.exp (-(2 * t) * m) ∂ν = (Real.exp (-m * t) * ‖ψ‖) ^ 2 := by
      rw [integral_const, smul_eq_mul, Measure.real_def, huniv, mul_pow, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (-m * t) = -(2 * t) * m := by push_cast; ring
      rw [hexp, mul_comm]
    have hsq_le : ‖S.T t ψ‖ ^ 2 ≤ (Real.exp (-m * t) * ‖ψ‖) ^ 2 := by
      rw [hnorm_sq, ← hrhs_int]
      exact hle_int
    nlinarith [norm_nonneg (S.T t ψ), mul_nonneg (le_of_lt (Real.exp_pos (-m * t))) (norm_nonneg ψ)]
  · -- (⇐) `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖` implies `ν (Iio m) = 0`.
    intro hdecay
    have hcut : ∀ δ : ℝ, 0 < δ → ν (Set.Iic (m - δ)) = 0 := by
      intro δ hδ
      have htoReal_le : ∀ t : ℝ, 0 < t →
          (ν (Set.Iic (m - δ))).toReal ≤ Real.exp (-(2 * δ) * t) * ‖ψ‖ ^ 2 := by
        intro t ht
        have h2t : 0 ≤ 2 * t := by linarith
        have hnorm_sq : ∫ E, Real.exp (-(2 * t) * E) ∂ν = ‖S.T t ψ‖ ^ 2 := by
          have h1 := S.corr_eq_norm_sq_half ψ h2t
          have h2 := osSemigroup_corr_eq_laplaceCorr S ψ hCont h2t
          have hdiv : 2 * t / 2 = t := by ring
          rw [hdiv] at h1
          exact h2.symm.trans h1
        have hind_le : (Set.Iic (m - δ)).indicator (fun _ => Real.exp (-(2 * t) * (m - δ))) ≤
            fun E : ℝ => Real.exp (-(2 * t) * E) := by
          intro E
          by_cases hE : E ∈ Set.Iic (m - δ)
          · rw [Set.indicator_of_mem hE]
            exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Iic.mp hE])
          · rw [Set.indicator_of_notMem hE]
            exact le_of_lt (Real.exp_pos _)
        have hlower : Real.exp (-(2 * t) * (m - δ)) * (ν (Set.Iic (m - δ))).toReal ≤
            ‖S.T t ψ‖ ^ 2 := by
          rw [← hnorm_sq]
          have h1 := integral_mono
            ((integrable_const (Real.exp (-(2 * t) * (m - δ)))).indicator measurableSet_Iic)
            (integrable_exp_neg_mul hsupp h2t)
            hind_le
          rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
            Measure.real_def, mul_comm] at h1
          exact h1
        have hupper : ‖S.T t ψ‖ ^ 2 ≤ Real.exp (-(2 * t) * m) * ‖ψ‖ ^ 2 := by
          have hd := hdecay t (le_of_lt ht)
          have hsq : ‖S.T t ψ‖ ^ 2 ≤ (Real.exp (-m * t) * ‖ψ‖) ^ 2 := by
            nlinarith [norm_nonneg (S.T t ψ),
              mul_nonneg (le_of_lt (Real.exp_pos (-m * t))) (norm_nonneg ψ)]
          rw [mul_pow, ← Real.exp_nat_mul] at hsq
          have hexp : (2 : ℕ) * (-m * t) = -(2 * t) * m := by push_cast; ring
          rwa [hexp] at hsq
        have hcomb : Real.exp (-(2 * t) * (m - δ)) * (ν (Set.Iic (m - δ))).toReal ≤
            Real.exp (-(2 * t) * m) * ‖ψ‖ ^ 2 := le_trans hlower hupper
        have hfac : Real.exp (-(2 * t) * (m - δ)) =
            Real.exp (-(2 * t) * m) * Real.exp ((2 * δ) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hfac, mul_assoc] at hcomb
        have hcancel := le_of_mul_le_mul_left hcomb (Real.exp_pos (-(2 * t) * m))
        have hmul_inv := mul_le_mul_of_nonneg_left hcancel (le_of_lt (Real.exp_pos (-(2 * δ) * t)))
        have hinv_cancel : Real.exp (-(2 * δ) * t) * Real.exp ((2 * δ) * t) = 1 := by
          rw [← Real.exp_add]
          have : -(2 * δ) * t + (2 * δ) * t = 0 := by ring
          rw [this, Real.exp_zero]
        calc
          (ν (Set.Iic (m - δ))).toReal
              = (Real.exp (-(2 * δ) * t) * Real.exp ((2 * δ) * t)) * (ν (Set.Iic (m - δ))).toReal := by
                  rw [hinv_cancel, one_mul]
          _ = Real.exp (-(2 * δ) * t) * (Real.exp ((2 * δ) * t) * (ν (Set.Iic (m - δ))).toReal) := by
                  ring
          _ ≤ Real.exp (-(2 * δ) * t) * ‖ψ‖ ^ 2 := hmul_inv
      have hlim : Tendsto (fun t : ℝ => Real.exp (-(2 * δ) * t) * ‖ψ‖ ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun t : ℝ => -(2 * δ) * t) atTop atBot := by
          have hneg : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
          have hmul := hneg.atBot_mul_const (by linarith : 0 < 2 * δ)
          refine hmul.congr fun t => ?_
          ring
        simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (‖ψ‖ ^ 2)
      have hle0 : (ν (Set.Iic (m - δ))).toReal ≤ 0 :=
        ge_of_tendsto hlim (Eventually.mono (eventually_gt_atTop (0 : ℝ)) htoReal_le)
      have heq0 : (ν (Set.Iic (m - δ))).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff (ν (Set.Iic (m - δ)))).mp heq0 |>.resolve_right
        (measure_ne_top ν _)
    have hunion : Set.Iio m = ⋃ n : ℕ, Set.Iic (m - 1 / ((n : ℝ) + 1)) := by
      ext E
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hEm
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hEm)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hle⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hunion]
    exact measure_iUnion_null fun n => hcut (1 / ((n : ℝ) + 1)) (by positivity)

/-- **Vacuum-Orthogonal Spectral Gap Support Theorem:**
    If `S : OSSemigroup H` has mass gap `m` on `vacOrtho Ω`, then for every `ψ ∈ vacOrtho Ω`,
    its spectral measure `osSpectralMeasure S ψ hCont` vanishes identically on `(-∞, m)`. -/
theorem osSpectralMeasure_vacOrtho_spectral_gap (S : OSSemigroup H) {Ω : H} {m : ℝ}
    (hGap : ∀ t : ℝ, 0 ≤ t → ∀ φ ∈ vacOrtho Ω, ‖S.T t φ‖ ≤ Real.exp (-m * t) * ‖φ‖)
    {ψ : H} (hψ : ψ ∈ vacOrtho Ω)
    (hCont : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ici 0)) :
    osSpectralMeasure S ψ hCont (Set.Iio m) = 0 :=
  (osSpectralMeasure_Iio_eq_zero_iff_exp_decay S ψ hCont m).mpr (fun t ht => hGap t ht ψ hψ)

end UnconditionalDischargesAndSpectralGap

end MathIR.YM.OSSpectralMeasureBernsteinWidder

-- ============================================================================
-- Axiom Verification (Standard Axioms Only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.inner_T_pow_one_sub_pow_nonneg
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.integral_unitIntervalSpectralMeasure_pow
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.unitIntervalSpectralMeasure_zero_eq_zero
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSpectralMeasure_support_nonneg
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSemigroup_corr_eq_laplaceCorr
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osResolvent_stieltjes_unconditional
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSemigroup_uvTailMass_le_correlator_drop_unconditional
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSemigroup_uniform_uv_tight_iff_uniform_correlator_drop_vanishing_unconditional
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSpectralMeasure_Iio_eq_zero_iff_exp_decay
#print axioms MathIR.YM.OSSpectralMeasureBernsteinWidder.osSpectralMeasure_vacOrtho_spectral_gap
