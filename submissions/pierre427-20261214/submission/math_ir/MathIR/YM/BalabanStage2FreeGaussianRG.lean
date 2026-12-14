/-
  MathIR/YM/BalabanStage2FreeGaussianRG.lean
  ------------------------------------------
  Bałaban programme, Stage 2 (bridge round 2, 2026-12-02), part 2 of 3.
  `leanprover/lean4:v4.32.0`, Mathlib.  Builds on `BalabanStage1BlockPropagator`.

  The EXACT free renormalisation-group identity of one soft block-spin step (Gawędzki–Kupiainen /
  Bałaban form), kernel-checked at three levels (axioms `propext, Classical.choice, Quot.sound`):
  A. quadratic forms: `complete_square` —
     `⟨φ,Aφ⟩ + a‖ψ−Qφ‖² = ⟨φ−Hψ, D(φ−Hψ)⟩ + ⟨ψ, A_eff ψ⟩`, `D = A + aQ*Q`, `H = aD⁻¹Q*`,
     `A_eff = a − a²QD⁻¹Q*` (Schur complement); `effOp_mul_cov` (Woodbury):
     `A_eff = (a⁻¹ + QA⁻¹Q*)⁻¹` when `A` is invertible;
  B. densities: `gaussian_rg_integral` —
     `∫ e^{−½[⟨φ,Aφ⟩ + a‖ψ−Qφ‖²]} dφ = (∫ e^{−½⟨φ,Dφ⟩} dφ) · e^{−½⟨ψ,A_eff ψ⟩}` (Lebesgue);
  C. laws: `map_matCLM_multivariateGaussian` (linear images of Mathlib's `multivariateGaussian`,
     `N(μ,S) ↦ N(Mμ, MSMᵀ)`), `soft_rg_step_law` (`ψ = Qφ + ξ` has law `N(0, QGQ* + a⁻¹)`);
  D. torus instance `balaban_stage2_free_rg_step`: for the massless field `A = −Δ` the
     fluctuation operator is exactly Stage 1's `−Δ + aQ*Q`; for `A_b = −Δ + bQ*Q` the coarse law
     and its Woodbury inverse.

  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").  classification: derived_lemma (exact Gaussian algebra).

  what_it_does_not_establish:
  - FREE Gaussian only: no interaction, no effective-action bounds, not UV stability of the
    interacting theory, not a mass gap.
  - Soft (Gaussian-smeared) constraint `a‖ψ − Qφ‖²`; the sharp constraint `δ(Qφ − ψ)` and Gaussian
    conditioning are not formalised (the `a → ∞` limit is not taken).
  - The normalising constant `∫ e^{−½⟨φ,Dφ⟩}` is not evaluated here; the identity holds as stated
    without it. It is evaluated as `(2π)^{n/2} det D^{−1/2}` in the consumer
    `MathIR.YM.BalabanStage2GaussianNormalizer` (`integral_gaussian_matrix`,
    `balaban_stage2_free_rg_step_closed_form`).
  - The joint law of `(φ, ξ)` is given by its block-diagonal covariance; that it is the product
    of its two marginals (independence) is not stated as a measure identity here.
  - Does NOT verify `src/mlx2/` inference runtime code.
-/
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathIR.YM.BalabanStage1BlockPropagator

set_option autoImplicit false

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory

namespace MathIR.YM.BalabanStage2FreeGaussianRG

/-! ## Part A. The exact quadratic-form (Schur complement) identity of one soft RG step -/

section Algebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The fluctuation operator `D = A + a Q*Q` of one soft RG step. -/
def flucOp (A : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (a : ℝ) : Matrix ι ι ℝ := A + a • (Qᵀ * Q)

/-- The background-field (minimiser) map `H = a D⁻¹ Q*`: `φ_min(ψ) = H ψ`. -/
noncomputable def bgMap (A : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (a : ℝ) : Matrix ι κ ℝ :=
  a • ((flucOp A Q a)⁻¹ * Qᵀ)

/-- The coarse effective operator `A_eff = a − a² Q D⁻¹ Q*`. -/
noncomputable def effOp (A : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (a : ℝ) : Matrix κ κ ℝ :=
  a • (1 : Matrix κ κ ℝ) - (a ^ 2) • (Q * (flucOp A Q a)⁻¹ * Qᵀ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem dot_mulVec_transpose (Q : Matrix κ ι ℝ) (φ : ι → ℝ) (ψ : κ → ℝ) :
    φ ⬝ᵥ (Qᵀ *ᵥ ψ) = (Q *ᵥ φ) ⬝ᵥ ψ := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

omit [DecidableEq ι] in
theorem dot_mulVec_symm {D : Matrix ι ι ℝ} (hD : Dᵀ = D) (x y : ι → ℝ) :
    x ⬝ᵥ (D *ᵥ y) = y ⬝ᵥ (D *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hD, dotProduct_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem flucOp_transpose {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Q : Matrix κ ι ℝ) (a : ℝ) :
    (flucOp A Q a)ᵀ = flucOp A Q a := by
  simp [flucOp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, hA]

/-- **Exact completion of the square (one soft RG step).** For symmetric `A`, any `Q`, `a`, and
invertible `D = A + a Q*Q`: for all fine `φ` and coarse `ψ`,
`⟨φ,Aφ⟩ + a‖ψ − Qφ‖² = ⟨φ − Hψ, D(φ − Hψ)⟩ + ⟨ψ, A_eff ψ⟩`,
with `H = a D⁻¹Q*` and `A_eff = a − a² Q D⁻¹ Q*` (the Schur complement of the joint form). -/
theorem complete_square {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Q : Matrix κ ι ℝ) (a : ℝ)
    (hD : IsUnit (flucOp A Q a).det) (φ : ι → ℝ) (ψ : κ → ℝ) :
    φ ⬝ᵥ (A *ᵥ φ) + a * ((ψ - Q *ᵥ φ) ⬝ᵥ (ψ - Q *ᵥ φ)) =
      (φ - bgMap A Q a *ᵥ ψ) ⬝ᵥ (flucOp A Q a *ᵥ (φ - bgMap A Q a *ᵥ ψ)) +
        ψ ⬝ᵥ (effOp A Q a *ᵥ ψ) := by
  set D := flucOp A Q a with hDdef
  have hDT : Dᵀ = D := flucOp_transpose hA Q a
  set w : ι → ℝ := Qᵀ *ᵥ ψ with hw
  set z : ι → ℝ := D⁻¹ *ᵥ w with hz
  have hDz : D *ᵥ z = w := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]
  have hh : bgMap A Q a *ᵥ ψ = a • z := by
    simp only [bgMap, ← hDdef, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hz, hw]
  have hDφ : D *ᵥ φ = A *ᵥ φ + a • ((Qᵀ * Q) *ᵥ φ) := by
    simp only [hDdef, flucOp, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hQQ : φ ⬝ᵥ ((Qᵀ * Q) *ᵥ φ) = (Q *ᵥ φ) ⬝ᵥ (Q *ᵥ φ) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_transpose]
  have hX : φ ⬝ᵥ w = (Q *ᵥ φ) ⬝ᵥ ψ := dot_mulVec_transpose Q φ ψ
  have hEff : ψ ⬝ᵥ (effOp A Q a *ᵥ ψ) = a * (ψ ⬝ᵥ ψ) - a ^ 2 * (w ⬝ᵥ z) := by
    simp only [effOp, ← hDdef, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec ψ Q, ← Matrix.mulVec_transpose]
  have hL : (ψ - Q *ᵥ φ) ⬝ᵥ (ψ - Q *ᵥ φ) =
      ψ ⬝ᵥ ψ - 2 * ((Q *ᵥ φ) ⬝ᵥ ψ) + (Q *ᵥ φ) ⬝ᵥ (Q *ᵥ φ) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm ψ (Q *ᵥ φ)]; ring
  have hR : (φ - a • z) ⬝ᵥ (D *ᵥ (φ - a • z)) =
      φ ⬝ᵥ (D *ᵥ φ) - 2 * a * (φ ⬝ᵥ w) + a ^ 2 * (w ⬝ᵥ z) := by
    have h1 : (a • z) ⬝ᵥ (D *ᵥ φ) = a * (φ ⬝ᵥ w) := by
      rw [smul_dotProduct, smul_eq_mul, dot_mulVec_symm hDT, hDz]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, Matrix.mulVec_smul,
      hDz, h1, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, dotProduct_comm z w]
    ring
  have hP : φ ⬝ᵥ (D *ᵥ φ) = φ ⬝ᵥ (A *ᵥ φ) + a * ((Q *ᵥ φ) ⬝ᵥ (Q *ᵥ φ)) := by
    rw [hDφ, dotProduct_add, dotProduct_smul, smul_eq_mul, hQQ]
  rw [hh, hR, hEff, hL, hP, hX]
  ring

/-- **Woodbury form of the coarse operator.** If moreover `A` is invertible (and `a ≠ 0`), then
`A_eff = (a⁻¹ + Q A⁻¹ Q*)⁻¹`: `A_eff · (a⁻¹ + Q A⁻¹ Q*) = 1`.  So the coarse effective operator
is the inverse of the covariance `Q A⁻¹ Q* + a⁻¹` of `ψ = Qφ + a^{-1/2} ξ`. -/
theorem effOp_mul_cov {A : Matrix ι ι ℝ} (Q : Matrix κ ι ℝ) {a : ℝ} (ha : a ≠ 0)
    (hA : IsUnit A.det) (hD : IsUnit (flucOp A Q a).det) :
    effOp A Q a * (a⁻¹ • (1 : Matrix κ κ ℝ) + Q * A⁻¹ * Qᵀ) = 1 := by
  set C := (flucOp A Q a)⁻¹ with hC
  set G := A⁻¹ with hG
  have hCD : C * flucOp A Q a = 1 := Matrix.nonsing_inv_mul _ hD
  have hAG : A * G = 1 := Matrix.mul_nonsing_inv _ hA
  -- the resolvent identity `G = C + a C Q* Q G`
  have key : G = C + a • (C * Qᵀ * Q * G) := by
    have h1 : C * flucOp A Q a * G = G := by rw [hCD, Matrix.one_mul]
    have h2 : C * flucOp A Q a * G = C + a • (C * Qᵀ * Q * G) := by
      simp only [flucOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc, hAG, Matrix.mul_one]
    exact h1.symm.trans h2
  have hk : Q * G * Qᵀ = Q * C * Qᵀ + a • (Q * C * Qᵀ * (Q * G * Qᵀ)) := by
    conv_lhs => rw [key]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  set P := Q * C * Qᵀ with hP
  set R := Q * G * Qᵀ with hR
  have hk' : a • R = a • P + a ^ 2 • (P * R) := by
    conv_lhs => rw [hk]
    rw [smul_add, smul_smul, sq]
  have e1 : effOp A Q a * (a⁻¹ • (1 : Matrix κ κ ℝ) + Q * A⁻¹ * Qᵀ) =
      (a • (1 : Matrix κ κ ℝ) - a ^ 2 • P) * (a⁻¹ • (1 : Matrix κ κ ℝ) + R) := rfl
  rw [e1, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, hk']
  have : a ^ 2 * a⁻¹ = a := by field_simp
  rw [this]
  abel

end Algebra

/-! ## Part B. Exact Gaussian integration of the fine field (density level) -/

section Integral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The exact free RG identity at the level of Gaussian densities.** Integrating the fine field
against the soft-constrained Gaussian weight produces the coarse Gaussian weight with operator
`A_eff`, times a `ψ`-independent constant:
`∫ exp(−½[⟨φ,Aφ⟩ + a‖ψ−Qφ‖²]) dφ = (∫ exp(−½⟨φ,Dφ⟩) dφ) · exp(−½⟨ψ, A_eff ψ⟩)`
(Lebesgue measure on `ι → ℝ`; exact, by completion of the square and translation invariance).
This is a Bochner-integral identity and needs no integrability; it is vacuous (`0 = 0·c`) when
the integrals diverge.  Finiteness and positivity of `Z` for coercive `D` are
`gaussian_integrable_pos` / `gaussian_rg_integrand_integrable` below. -/
theorem gaussian_rg_integral {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Q : Matrix κ ι ℝ) (a : ℝ)
    (hD : IsUnit (flucOp A Q a).det) (ψ : κ → ℝ) :
    ∫ φ : ι → ℝ, Real.exp (-(φ ⬝ᵥ (A *ᵥ φ) + a * ((ψ - Q *ᵥ φ) ⬝ᵥ (ψ - Q *ᵥ φ))) / 2) =
      (∫ φ : ι → ℝ, Real.exp (-(φ ⬝ᵥ (flucOp A Q a *ᵥ φ)) / 2)) *
        Real.exp (-(ψ ⬝ᵥ (effOp A Q a *ᵥ ψ)) / 2) := by
  simp_rw [complete_square hA Q a hD]
  have : ∀ φ : ι → ℝ,
      Real.exp (-((φ - bgMap A Q a *ᵥ ψ) ⬝ᵥ (flucOp A Q a *ᵥ (φ - bgMap A Q a *ᵥ ψ)) +
        ψ ⬝ᵥ (effOp A Q a *ᵥ ψ)) / 2) =
      Real.exp (-((φ - bgMap A Q a *ᵥ ψ) ⬝ᵥ (flucOp A Q a *ᵥ (φ - bgMap A Q a *ᵥ ψ))) / 2) *
        Real.exp (-(ψ ⬝ᵥ (effOp A Q a *ᵥ ψ)) / 2) := by
    intro φ; rw [← Real.exp_add]; congr 1; ring
  simp_rw [this]
  rw [integral_mul_const]
  congr 1
  exact integral_sub_right_eq_self
    (fun φ : ι → ℝ => Real.exp (-(φ ⬝ᵥ (flucOp A Q a *ᵥ φ)) / 2)) (bgMap A Q a *ᵥ ψ)

omit [DecidableEq ι] in
/-- **The Gaussian weight of a coercive operator is integrable with positive integral.** If
`m‖φ‖² ≤ ⟨φ,Dφ⟩` with `m > 0`, then `φ ↦ e^{−½⟨φ,Dφ⟩}` is Lebesgue-integrable (dominated by the
product of 1D Gaussians `∏ e^{−(m/2)φ_i²}`) and `0 < ∫ e^{−½⟨φ,Dφ⟩} dφ`. -/
theorem gaussian_integrable_pos {D : Matrix ι ι ℝ} {m : ℝ} (hm : 0 < m)
    (hcoer : ∀ f : ι → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * D.mulVec f x) :
    Integrable (fun φ : ι → ℝ => Real.exp (-(φ ⬝ᵥ (D *ᵥ φ)) / 2)) ∧
      0 < ∫ φ : ι → ℝ, Real.exp (-(φ ⬝ᵥ (D *ᵥ φ)) / 2) := by
  have hdom : Integrable (fun φ : ι → ℝ => ∏ i, Real.exp (-(m / 2) * φ i ^ 2)) := by
    have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-(m / 2) * x ^ 2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity))
    simpa [← MeasureTheory.volume_pi] using this
  have hint : Integrable (fun φ : ι → ℝ => Real.exp (-(φ ⬝ᵥ (D *ᵥ φ)) / 2)) := by
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    · refine Filter.Eventually.of_forall fun φ => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
      apply Real.exp_le_exp.mpr
      have h := hcoer φ
      have : φ ⬝ᵥ (D *ᵥ φ) = ∑ x, φ x * D.mulVec φ x := rfl
      rw [this]
      have e : ∑ i, -(m / 2) * φ i ^ 2 = -(m * ∑ i, φ i ^ 2) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; linarith
  exact ⟨hint, integral_exp_pos hint⟩

/-- Consequently the soft-constrained integrand of `gaussian_rg_integral` is integrable when the
fluctuation operator is coercive (so that identity is not vacuous). -/
theorem gaussian_rg_integrand_integrable {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (Q : Matrix κ ι ℝ)
    (a : ℝ) (hD : IsUnit (flucOp A Q a).det) {m : ℝ} (hm : 0 < m)
    (hcoer : ∀ f : ι → ℝ, m * ∑ x, f x ^ 2 ≤ ∑ x, f x * (flucOp A Q a).mulVec f x)
    (ψ : κ → ℝ) :
    Integrable (fun φ : ι → ℝ =>
      Real.exp (-(φ ⬝ᵥ (A *ᵥ φ) + a * ((ψ - Q *ᵥ φ) ⬝ᵥ (ψ - Q *ᵥ φ))) / 2)) := by
  have hint := ((gaussian_integrable_pos hm hcoer).1.comp_sub_right
    (bgMap A Q a *ᵥ ψ)).mul_const (Real.exp (-(ψ ⬝ᵥ (effOp A Q a *ᵥ ψ)) / 2))
  refine hint.congr (Filter.Eventually.of_forall fun φ => ?_)
  simp only
  rw [complete_square hA Q a hD, ← Real.exp_add]
  congr 1; ring

end Integral



/-! ## Part C. The law of the coarse field (Mathlib `multivariateGaussian`) -/

section Measure

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The continuous linear map `EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` of a matrix. -/
noncomputable def matCLM (M : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

theorem ofLp_matCLM (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (matCLM M x).ofLp = M *ᵥ x.ofLp := by
  simp [matCLM, Matrix.ofLp_toLpLin]

omit [DecidableEq ι] in
theorem real_inner_euclid (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem matCLM_adjoint [DecidableEq κ] (M : Matrix κ ι ℝ) :
    (matCLM M).adjoint = matCLM Mᵀ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [real_inner_euclid, real_inner_euclid, ofLp_matCLM, ofLp_matCLM, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, dotProduct_comm]

/-- **Linear images of multivariate Gaussians** (not in Mathlib, which has coordinate
restrictions only): `(N(μ, S)).map M = N(Mμ, M S Mᵀ)` for `S ⪰ 0` and any rectangular `M`. -/
theorem map_matCLM_multivariateGaussian [DecidableEq κ] (M : Matrix κ ι ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (μ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (matCLM M) =
      multivariateGaussian (matCLM M μ) (M * S * Mᵀ) := by
  have hS' : (M * S * Mᵀ).PosSemidef := by
    have := hS.mul_mul_conjTranspose_same M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  apply IsGaussian.ext
  · simp only [id]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp
  · ext u v
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hS', matCLM_adjoint, ofLp_matCLM, ofLp_matCLM]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ M,
      ← Matrix.mulVec_transpose]

variable [DecidableEq κ]

/-- Coordinate embedding of the fine field into the joint index `ι ⊕ κ`. -/
def inlMat : Matrix (ι ⊕ κ) ι ℝ := fun p i => if p = Sum.inl i then 1 else 0
/-- Coordinate embedding of the noise into the joint index `ι ⊕ κ`. -/
def inrMat : Matrix (ι ⊕ κ) κ ℝ := fun p j => if p = Sum.inr j then 1 else 0

theorem inlT_inl : (inlMat (ι := ι) (κ := κ))ᵀ * inlMat = (1 : Matrix ι ι ℝ) := by
  funext i j
  simp [Matrix.mul_apply, inlMat, Matrix.one_apply, eq_comm]

theorem inrT_inr : (inrMat (ι := ι) (κ := κ))ᵀ * inrMat = (1 : Matrix κ κ ℝ) := by
  funext i j
  simp [Matrix.mul_apply, inrMat, Matrix.one_apply, eq_comm]

theorem inlT_inr : (inlMat (ι := ι) (κ := κ))ᵀ * inrMat = (0 : Matrix ι κ ℝ) := by
  funext i j
  simp [Matrix.mul_apply, inlMat, inrMat]

theorem inrT_inl : (inrMat (ι := ι) (κ := κ))ᵀ * inlMat = (0 : Matrix κ ι ℝ) := by
  funext i j
  simp [Matrix.mul_apply, inlMat, inrMat]

section Assoc
variable {α : Type*}
theorem inlT_inl_mul (X : Matrix ι α ℝ) :
    (inlMat (ι := ι) (κ := κ))ᵀ * (inlMat * X) = X := by
  rw [← Matrix.mul_assoc, inlT_inl, Matrix.one_mul]
theorem inrT_inr_mul (X : Matrix κ α ℝ) :
    (inrMat (ι := ι) (κ := κ))ᵀ * (inrMat * X) = X := by
  rw [← Matrix.mul_assoc, inrT_inr, Matrix.one_mul]
theorem inlT_inr_mul (X : Matrix κ α ℝ) :
    (inlMat (ι := ι) (κ := κ))ᵀ * (inrMat * X) = (0 : Matrix ι α ℝ) := by
  rw [← Matrix.mul_assoc, inlT_inr, Matrix.zero_mul]
theorem inrT_inl_mul (X : Matrix ι α ℝ) :
    (inrMat (ι := ι) (κ := κ))ᵀ * (inlMat * X) = (0 : Matrix κ α ℝ) := by
  rw [← Matrix.mul_assoc, inrT_inl, Matrix.zero_mul]
end Assoc

/-- Joint covariance of `(φ, ξ)`: block diagonal `diag(G, a⁻¹·1)` (fine field and independent
white noise of variance `a⁻¹`). -/
noncomputable def jointCov (G : Matrix ι ι ℝ) (a : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  inlMat * G * inlMatᵀ + a⁻¹ • (inrMat * inrMatᵀ)

/-- The soft RG observation `(φ, ξ) ↦ Qφ + ξ`. -/
def stepMat (Q : Matrix κ ι ℝ) : Matrix κ (ι ⊕ κ) ℝ := Q * inlMatᵀ + inrMatᵀ

theorem jointCov_posSemidef {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (jointCov (κ := κ) G a).PosSemidef := by
  have h1 := hG.mul_mul_conjTranspose_same (inlMat (ι := ι) (κ := κ))
  have h2 := (Matrix.PosSemidef.one (n := κ) (R := ℝ)).mul_mul_conjTranspose_same
    (inrMat (ι := ι) (κ := κ))
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h1 h2
  exact h1.add (h2.smul (inv_nonneg.mpr ha))

theorem stepMat_cov (Q : Matrix κ ι ℝ) (G : Matrix ι ι ℝ) (a : ℝ) :
    stepMat Q * jointCov G a * (stepMat Q)ᵀ = Q * G * Qᵀ + a⁻¹ • (1 : Matrix κ κ ℝ) := by
  simp only [stepMat, jointCov, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, inlT_inl_mul, inrT_inr_mul, inlT_inr_mul, inrT_inl_mul, inrT_inr,
    inlT_inr, Matrix.mul_zero, smul_zero, add_zero, zero_add]

theorem inlT_jointCov (G : Matrix ι ι ℝ) (a : ℝ) :
    (inlMat (ι := ι) (κ := κ))ᵀ * jointCov G a * inlMat = G := by
  simp only [jointCov, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, inlT_inl_mul,
    inlT_inr_mul, inlT_inl, Matrix.mul_one, smul_zero, add_zero]

theorem inrT_jointCov (G : Matrix ι ι ℝ) (a : ℝ) :
    (inrMat (ι := ι) (κ := κ))ᵀ * jointCov G a * inrMat = a⁻¹ • (1 : Matrix κ κ ℝ) := by
  simp only [jointCov, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc, inrT_inr_mul,
    inrT_inl_mul, zero_add, Matrix.smul_mul, inrT_inr]

/-- **The exact free RG step at the level of laws.** Let the fine field have covariance `G` and
let `ξ` be independent white noise of variance `a⁻¹` (joint law `N(0, diag(G, a⁻¹))`; its two
marginals are `N(0,G)` and `N(0,a⁻¹)`; the zero cross-covariance holds by construction of
`jointCov`).  Then the coarse field `ψ = Qφ + ξ` has law `N(0, Q G Q* + a⁻¹)`.  (`a > 0` is
required: at `a = 0` Lean's `0⁻¹ = 0` would silently give zero noise.) -/
theorem soft_rg_step_law (Q : Matrix κ ι ℝ) {G : Matrix ι ι ℝ} (hG : G.PosSemidef) {a : ℝ}
    (ha : 0 < a) :
    (multivariateGaussian 0 (jointCov (κ := κ) G a)).map (matCLM (inlMat (κ := κ))ᵀ) =
      multivariateGaussian 0 G ∧
    (multivariateGaussian 0 (jointCov (κ := κ) G a)).map (matCLM (inrMat (ι := ι))ᵀ) =
      multivariateGaussian 0 (a⁻¹ • (1 : Matrix κ κ ℝ)) ∧
    (multivariateGaussian 0 (jointCov G a)).map (matCLM (stepMat Q)) =
      multivariateGaussian 0 (Q * G * Qᵀ + a⁻¹ • (1 : Matrix κ κ ℝ)) := by
  have hJ := jointCov_posSemidef (κ := κ) hG ha.le
  refine ⟨?_, ?_, ?_⟩
  · rw [map_matCLM_multivariateGaussian _ hJ, map_zero, Matrix.transpose_transpose,
      inlT_jointCov]
  · rw [map_matCLM_multivariateGaussian _ hJ, map_zero, Matrix.transpose_transpose,
      inrT_jointCov]
  · rw [map_matCLM_multivariateGaussian _ hJ, map_zero, stepMat_cov]

end Measure


/-! ## Part D. Instances on the actual torus `(ℤ/LNℤ)^d` (Stage 1 objects) -/

section Torus

open MathIR.YM.BalabanStage1BlockPropagator

variable {d L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
theorem negLap_transpose : (negLap (d := d) (L := L) (N := N))ᵀ = negLap := by
  funext x y; exact negLap_symm y x

theorem balabanOp_transpose (b : ℝ) :
    (balabanOp (d := d) (L := L) (N := N) b)ᵀ = balabanOp b := by
  funext x y; exact balabanOp_symm b y x

/-- The fluctuation operator of the soft RG step for the massless field `A = −Δ` is exactly
Stage 1's Bałaban operator. -/
theorem flucOp_negLap (a : ℝ) :
    flucOp (negLap (d := d) (L := L) (N := N)) blockAvg a = balabanOp a := rfl

theorem balabanOp_isUnit {a : ℝ} (ha : 0 < a) :
    IsUnit (balabanOp (d := d) (L := L) (N := N) a).det :=
  (balabanOp_decay (d := d) (L := L) (N := N) ha le_rfl (by
    simp only [zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero]
    exact (half_pos (coercConst_pos ha)).le)).1

theorem balabanOp_posSemidef {b : ℝ} (hb : 0 < b) :
    (balabanOp (d := d) (L := L) (N := N) b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · show (balabanOp b)ᴴ = balabanOp b
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, balabanOp_transpose]
  · simp only [star_trivial, dotProduct]
    rw [balabanOp_quadForm]
    have := dirichlet_nonneg x
    have : 0 ≤ ∑ y, ((blockAvg (d := d) (L := L) (N := N)).mulVec x y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity

theorem flucOp_balabanOp (b a : ℝ) :
    flucOp (balabanOp (d := d) (L := L) (N := N) b) blockAvg a = balabanOp (b + a) := by
  simp only [flucOp, balabanOp, QtQ, add_smul]
  abel

/-- **Stage 2 headline (item 2): the exact free RG step on the actual torus.**
(i) Massless field `A = −Δ` on `(ℤ/LNℤ)^d`, soft block constraint of strength `a > 0`: the
fluctuation operator is Stage 1's `−Δ + a Q*Q` (invertible), and for every coarse `ψ`
`∫ exp(−½[⟨φ,−Δφ⟩ + a‖ψ − Qφ‖²]) dφ = Z · exp(−½⟨ψ, A_eff ψ⟩)` with
`A_eff = a − a² Q (−Δ + aQ*Q)⁻¹ Q*` and `Z = ∫ exp(−½⟨φ,(−Δ+aQ*Q)φ⟩) dφ` independent of `ψ`;
the left integrand is integrable and `0 < Z` (Stage 1 coercivity), so the identity is not
vacuous.
(ii) Massive-in-block fine field with operator `A_b = −Δ + bQ*Q` (`b > 0`, covariance
`G = A_b⁻¹ ⪰ 0`): the coarse field `ψ = Qφ + ξ` (`ξ` white noise of variance `a⁻¹`) has law `N(0, Q G Q* + a⁻¹)` (Mathlib's
`multivariateGaussian`, pushforward of the joint law of `(φ,ξ)`), and that covariance is
inverted by the coarse effective operator: `A_eff(A_b) · (Q G Q* + a⁻¹) = 1`. -/
theorem balaban_stage2_free_rg_step {a : ℝ} (ha : 0 < a) :
    (flucOp (negLap (d := d) (L := L) (N := N)) blockAvg a = balabanOp a ∧
      IsUnit (balabanOp (d := d) (L := L) (N := N) a).det ∧
      (∀ ψ : Block d N → ℝ,
        ∫ φ : Site d L N → ℝ, Real.exp (-(φ ⬝ᵥ (negLap *ᵥ φ) +
            a * ((ψ - blockAvg (L := L) *ᵥ φ) ⬝ᵥ (ψ - blockAvg (L := L) *ᵥ φ))) / 2) =
          (∫ φ : Site d L N → ℝ, Real.exp (-(φ ⬝ᵥ (balabanOp a *ᵥ φ)) / 2)) *
            Real.exp (-(ψ ⬝ᵥ (effOp (negLap (d := d) (L := L) (N := N)) blockAvg a *ᵥ ψ)) / 2)) ∧
      (∀ ψ : Block d N → ℝ, Integrable (fun φ : Site d L N → ℝ => Real.exp (-(φ ⬝ᵥ (negLap *ᵥ φ) +
            a * ((ψ - blockAvg (L := L) *ᵥ φ) ⬝ᵥ (ψ - blockAvg (L := L) *ᵥ φ))) / 2))) ∧
      0 < ∫ φ : Site d L N → ℝ,
        Real.exp (-(φ ⬝ᵥ (balabanOp (d := d) (L := L) (N := N) a *ᵥ φ)) / 2)) ∧
    (∀ {b : ℝ}, 0 < b →
      (multivariateGaussian 0
          (jointCov (κ := Block d N) (balabanOp (d := d) (L := L) (N := N) b)⁻¹ a)).map
          (matCLM (stepMat (blockAvg (d := d) (L := L) (N := N)))) =
        multivariateGaussian 0
          (blockAvg * (balabanOp (d := d) (L := L) (N := N) b)⁻¹ * blockAvgᵀ +
            a⁻¹ • (1 : Matrix (Block d N) (Block d N) ℝ)) ∧
      effOp (balabanOp (d := d) (L := L) (N := N) b) blockAvg a *
          (a⁻¹ • (1 : Matrix (Block d N) (Block d N) ℝ) +
            blockAvg * (balabanOp (d := d) (L := L) (N := N) b)⁻¹ * blockAvgᵀ) = 1) := by
  have hcoer := fun f => balabanOp_coercive (d := d) (L := L) (N := N) ha f
  have hc := coercConst_pos (d := d) (L := L) ha
  refine ⟨⟨rfl, balabanOp_isUnit ha, fun ψ => ?_, fun ψ => ?_,
    (gaussian_integrable_pos hc hcoer).2⟩, fun {b} hb => ⟨?_, ?_⟩⟩
  · exact gaussian_rg_integral negLap_transpose (blockAvg (d := d) (L := L) (N := N)) a
      (balabanOp_isUnit ha) ψ
  · exact gaussian_rg_integrand_integrable negLap_transpose
      (blockAvg (d := d) (L := L) (N := N)) a (balabanOp_isUnit ha) hc hcoer ψ
  · exact (soft_rg_step_law blockAvg (balabanOp_posSemidef hb).inv ha).2.2
  · refine effOp_mul_cov blockAvg ha.ne' (balabanOp_isUnit hb) ?_
    rw [flucOp_balabanOp]; exact balabanOp_isUnit (by linarith)

end Torus

end MathIR.YM.BalabanStage2FreeGaussianRG

#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.complete_square
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.effOp_mul_cov
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.gaussian_rg_integral
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.gaussian_integrable_pos
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.gaussian_rg_integrand_integrable
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.map_matCLM_multivariateGaussian
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.stepMat_cov
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.soft_rg_step_law
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.balabanOp_posSemidef
#print axioms MathIR.YM.BalabanStage2FreeGaussianRG.balaban_stage2_free_rg_step
