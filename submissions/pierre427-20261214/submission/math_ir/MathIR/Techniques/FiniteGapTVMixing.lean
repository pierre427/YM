/-
  MathIR/Techniques/FiniteGapTVMixing.lean
  ----------------------------------------
  Spectral gap ⇒ total-variation mixing for a finite symmetric stochastic matrix.
  (`leanprover/lean4:v4.32.0`, Mathlib `81a5d257`.)

  Ported from the Apache-2.0 OpenAI corpus (`OAI.Probability.SwitchChain.SpectralFromSquare`,
  `OAI.Probability.SwitchChain.FiniteKernelTV`); see `FiniteGapTVMixing.PROVENANCE.md`.

  What is proved (KERNEL-CHECKED):
  * `norm_iterate_le_exp_of_inner_bounds`: a symmetric operator `T` on a finite-dimensional real
    inner-product space with `0 ≤ ⟪x, T x⟫ ≤ (1 − γ)‖x‖²` (`γ ≤ 1`) satisfies
    `‖Tᵗ x‖ ≤ e^{−γ t} ‖x‖` (spectral theorem, eigenvector basis).
  * `matrix_tv_bound_of_gap`: for a symmetric row-stochastic `K : Matrix α α ℝ` (so the uniform
    law is stationary and reversible) that is positive semidefinite (`0 ≤ ⟨f, K f⟩`) and has
    Dirichlet gap `γ ∑ f² ≤ ⟨f, (I − K) f⟩` on mean-zero `f`, the total-variation distance from
    every start `a` satisfies
      `½ ∑ᵢ |Kᵗ(a, i) − 1/|α|| ≤ (√|α| / 2) · e^{−γ t}`.
  * `matrix_tv_bound_of_gap_nonvacuous`: a concrete instance (`K = J/2` on `Fin 2`, `γ = 1`)
    satisfying every hypothesis.

  Inputs: none beyond Mathlib.

  classification: known_formalization (textbook: e.g. Levin–Peres–Wilmer, *Markov Chains and
  Mixing Times*, 2nd ed., Thm 12.4 / Lemma 12.18 style ℓ²→TV bound; the lazy/PSD form avoids
  the negative spectrum).  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Anything for non-symmetric (non-uniform stationary law) kernels: the stationary law here is
    uniform.  A `π`-reversible version needs the `√π`-conjugation (see CriticalSK `GapMixing`,
    not ported here).
  - Any spectral-gap estimate: `γ` is an input.  No bound on a Yang–Mills transfer matrix,
    Glauber dynamics, or heat-bath sampler is proved here.
  - Continuous-state or infinite-volume statements; the `√|α|` prefactor is the crude ℓ²→ℓ¹
    Cauchy–Schwarz factor and is exponential in volume for product spaces.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace MathIR.Techniques.FiniteGapTVMixing

noncomputable section

open scoped BigOperators RealInnerProductSpace
open WithLp

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_apply_le_of_inner_bounds [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    (hpos : ∀ x : E, 0 ≤ ⟪x, T x⟫)
    (hbound : ∀ x : E, ⟪x, T x⟫ ≤ r * ‖x‖ ^ 2)
    (x : E) : ‖T x‖ ≤ r * ‖x‖ := by
  classical
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have hbe (i : Fin (Module.finrank ℝ E)) : T (b i) = ev i • b i :=
    hT.apply_eigenvectorBasis rfl i
  have hunit (i : Fin (Module.finrank ℝ E)) : ⟪b i, b i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    norm_num
  have hev (i : Fin (Module.finrank ℝ E)) : 0 ≤ ev i ∧ ev i ≤ r := by
    constructor
    · simpa only [hbe, inner_smul_right, hunit, mul_one] using hpos (b i)
    · simpa only [hbe, inner_smul_right, hunit, mul_one, b.orthonormal.1 i,
        one_pow] using hbound (b i)
  have hsq : ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [mul_pow, ← b.sum_sq_inner_right (T x), ← b.sum_sq_inner_right x,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hcoord : ⟪b i, T x⟫ = ev i * ⟪b i, x⟫ := by
      rw [← hT (b i) x, hbe, inner_smul_left]
      simp
    rw [hcoord, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (hev i).1 (hev i).2 2
  nlinarith [norm_nonneg (T x), norm_nonneg x, mul_nonneg hr (norm_nonneg x)]

theorem norm_iterate_le
    (T : E →ₗ[ℝ] E) {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ x : E, ‖T x‖ ≤ r * ‖x‖) (t : ℕ) (x : E) :
    ‖(T : E → E)^[t] x‖ ≤ r ^ t * ‖x‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖T ((T : E → E)^[t] x)‖ ≤ r * ‖(T : E → E)^[t] x‖ := hbound _
        _ ≤ r * (r ^ t * ‖x‖) := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (t + 1) * ‖x‖ := by ring

/-- Spectral contraction: `0 ≤ T ≤ (1 − γ)` on a finite-dimensional space gives
`‖Tᵗ x‖ ≤ e^{−γ t}‖x‖`. -/
theorem norm_iterate_le_exp_of_inner_bounds [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) {γ : ℝ} (hγ : γ ≤ 1)
    (hpos : ∀ x : E, 0 ≤ ⟪x, T x⟫)
    (hgap : ∀ x : E, ⟪x, T x⟫ ≤ (1 - γ) * ‖x‖ ^ 2)
    (t : ℕ) (x : E) :
    ‖(T : E → E)^[t] x‖ ≤ Real.exp (-γ * (t : ℝ)) * ‖x‖ := by
  have hr : 0 ≤ 1 - γ := sub_nonneg.mpr hγ
  calc
    ‖(T : E → E)^[t] x‖ ≤ (1 - γ) ^ t * ‖x‖ :=
      norm_iterate_le T hr (norm_apply_le_of_inner_bounds T hT hr hpos hgap) t x
    _ ≤ (Real.exp (-γ)) ^ t * ‖x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
      exact pow_le_pow_left₀ hr (Real.one_sub_le_exp_neg γ) t
    _ = Real.exp (-γ * (t : ℝ)) * ‖x‖ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

end Spectral

section Matrix

variable {α : Type*} [Fintype α]

/-- Mean-zero vectors. -/
def zeroSumSpace (α : Type*) [Fintype α] : Submodule ℝ (EuclideanSpace ℝ α) where
  carrier := {f | ∑ i, f i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x + y) i = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, (c • x) i = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]

lemma euclidean_inner_eq_sum (f g : EuclideanSpace ℝ α) :
    ⟪f, g⟫ = ∑ i, f i * g i := by
  simp [PiLp.inner_apply, mul_comm]

lemma euclidean_norm_sq_eq_sum (f : EuclideanSpace ℝ α) :
    ‖f‖ ^ 2 = ∑ i, (f i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean_inner_eq_sum]
  simp [pow_two]

variable [DecidableEq α]

lemma matrix_preserves_zeroSum (K : Matrix α α ℝ)
    (hcols : ∀ j, ∑ i, K i j = 1) (f : EuclideanSpace ℝ α)
    (hf : f ∈ zeroSumSpace α) : Matrix.toEuclideanLin K f ∈ zeroSumSpace α := by
  change ∑ i, (Matrix.toEuclideanLin K f) i = 0
  simp only [Matrix.toLpLin_apply, ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hcols, one_mul]
  exact hf

theorem matrix_centered_norm_decay (K : Matrix α α ℝ)
    (hsymm : K.IsSymm) (hcols : ∀ j, ∑ i, K i j = 1)
    {γ : ℝ} (hγ : γ ≤ 1)
    (hpos : ∀ f : α → ℝ, 0 ≤ ∑ i, f i * ∑ j, K i j * f j)
    (hgap : ∀ f : α → ℝ, (∑ i, f i) = 0 →
      γ * (∑ i, (f i) ^ 2) ≤ ∑ i, f i * (f i - ∑ j, K i j * f j))
    (t : ℕ) (f : EuclideanSpace ℝ α) (hf : ∑ i, f i = 0) :
    ‖(Matrix.toEuclideanLin K : EuclideanSpace ℝ α → EuclideanSpace ℝ α)^[t] f‖ ≤
      Real.exp (-γ * (t : ℝ)) * ‖f‖ := by
  let T := Matrix.toEuclideanLin K
  have hinv := matrix_preserves_zeroSum K hcols
  let S := T.restrict hinv
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr hsymm)
  have hS : S.IsSymmetric := hT.restrict_invariant hinv
  have hSpos : ∀ x : zeroSumSpace α, 0 ≤ ⟪x, S x⟫ := by
    intro x
    change 0 ≤ ⟪(x : EuclideanSpace ℝ α), T x⟫
    simpa only [T, euclidean_inner_eq_sum, Matrix.toLpLin_apply, ofLp_toLp,
      Matrix.mulVec, dotProduct] using hpos (fun i => x.val i)
  have hSgap : ∀ x : zeroSumSpace α, ⟪x, S x⟫ ≤ (1 - γ) * ‖x‖ ^ 2 := by
    intro x
    change ⟪(x : EuclideanSpace ℝ α), T x⟫ ≤ (1 - γ) * ‖(x : EuclideanSpace ℝ α)‖ ^ 2
    rw [euclidean_inner_eq_sum, euclidean_norm_sq_eq_sum]
    simp only [T, Matrix.toLpLin_apply, ofLp_toLp, Matrix.mulVec, dotProduct]
    have hh := hgap (fun i => x.val i) x.property
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← pow_two] at hh
    linarith
  have hdec := norm_iterate_le_exp_of_inner_bounds S hS hγ hSpos hSgap t ⟨f, hf⟩
  have hiter (k : ℕ) :
      ((S : zeroSumSpace α → zeroSumSpace α)^[k] ⟨f, hf⟩).val =
        (T : EuclideanSpace ℝ α → EuclideanSpace ℝ α)^[k] f := by
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [Function.iterate_succ_apply']
        change T (((S : zeroSumSpace α → zeroSumSpace α)^[k] ⟨f, hf⟩).val) = _
        rw [ih]
  change ‖(((S : zeroSumSpace α → zeroSumSpace α)^[t] ⟨f, hf⟩).val)‖ ≤
    Real.exp (-γ * (t : ℝ)) * ‖f‖ at hdec
  rwa [hiter] at hdec

omit [DecidableEq α] in
lemma sum_abs_le_sqrt_card_mul_norm (f : EuclideanSpace ℝ α) :
    (∑ i, |f i|) ≤ Real.sqrt (Fintype.card α : ℝ) * ‖f‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : α => (1 : ℝ)) (fun i => |f i|)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sq_abs, ← euclidean_norm_sq_eq_sum, Real.sqrt_sq (norm_nonneg f)] using h

/-- `δ_a − uniform`. -/
def centeredPoint (a : α) : EuclideanSpace ℝ α :=
  toLp 2 (fun i => (if i = a then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ))

lemma centeredPoint_sum (a : α) : ∑ i, centeredPoint a i = 0 := by
  have : Nonempty α := ⟨a⟩
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [centeredPoint, Finset.sum_sub_distrib, hn]

lemma centeredPoint_norm_sq (a : α) :
    ‖centeredPoint a‖ ^ 2 = 1 - 1 / (Fintype.card α : ℝ) := by
  have : Nonempty α := ⟨a⟩
  have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [euclidean_norm_sq_eq_sum]
  simp only [centeredPoint, ofLp_toLp, sub_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [ite_pow, one_pow, zero_pow (by omega : (2 : ℕ) ≠ 0), Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma centeredPoint_norm_le_one (a : α) : ‖centeredPoint a‖ ≤ 1 := by
  have h := centeredPoint_norm_sq a
  have hn : 0 ≤ 1 / (Fintype.card α : ℝ) := by positivity
  nlinarith [norm_nonneg (centeredPoint a)]

lemma matrix_pow_row_sum (K : Matrix α α ℝ)
    (hrows : ∀ i, ∑ j, K i j = 1) (t : ℕ) : ∀ i, ∑ j, (K ^ t) i j = 1 := by
  induction t with
  | zero => intro i; simp [Matrix.one_apply]
  | succ t ih =>
      intro i
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrows, mul_one]
      exact ih i

lemma matrix_iterate_centeredPoint (K : Matrix α α ℝ)
    (hrows : ∀ i, ∑ j, K i j = 1) (t : ℕ) (a i : α) :
    ((Matrix.toEuclideanLin K : EuclideanSpace ℝ α → EuclideanSpace ℝ α)^[t]
      (centeredPoint a)) i = (K ^ t) i a - 1 / (Fintype.card α : ℝ) := by
  rw [← Module.End.pow_apply]
  change ((Matrix.toLpLin 2 2 K ^ t) (centeredPoint a)) i = _
  rw [← Matrix.toLpLin_pow, Matrix.toLpLin_apply]
  simp only [ofLp_toLp, Matrix.mulVec, dotProduct, centeredPoint, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, matrix_pow_row_sum K hrows t,
    one_mul]
  simp

/-- **Spectral gap ⇒ TV mixing** (finite symmetric stochastic matrix, PSD). -/
theorem matrix_tv_bound_of_gap (K : Matrix α α ℝ)
    (hsymm : K.IsSymm) (hrows : ∀ i, ∑ j, K i j = 1)
    {γ : ℝ} (hγ : γ ≤ 1)
    (hpos : ∀ f : α → ℝ, 0 ≤ ∑ i, f i * ∑ j, K i j * f j)
    (hgap : ∀ f : α → ℝ, (∑ i, f i) = 0 →
      γ * (∑ i, (f i) ^ 2) ≤ ∑ i, f i * (f i - ∑ j, K i j * f j))
    (t : ℕ) (a : α) :
    (1 / 2 : ℝ) * (∑ i, |(K ^ t) a i - 1 / (Fintype.card α : ℝ)|) ≤
      Real.sqrt (Fintype.card α : ℝ) / 2 * Real.exp (-γ * (t : ℝ)) := by
  have hcols : ∀ j, ∑ i, K i j = 1 := by
    intro j
    calc
      ∑ i, K i j = ∑ i, K j i := Finset.sum_congr rfl (fun i _ => hsymm.apply j i)
      _ = 1 := hrows j
  let f := (Matrix.toEuclideanLin K : EuclideanSpace ℝ α → EuclideanSpace ℝ α)^[t]
    (centeredPoint a)
  have heq (i : α) : f i = (K ^ t) a i - 1 / (Fintype.card α : ℝ) := by
    dsimp only [f]
    rw [matrix_iterate_centeredPoint K hrows, (hsymm.pow t).apply a i]
  have hnorm : ‖f‖ ≤ Real.exp (-γ * (t : ℝ)) := by
    calc
      ‖f‖ ≤ Real.exp (-γ * (t : ℝ)) * ‖centeredPoint a‖ :=
        matrix_centered_norm_decay K hsymm hcols hγ hpos hgap t
          (centeredPoint a) (centeredPoint_sum a)
      _ ≤ Real.exp (-γ * (t : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (centeredPoint_norm_le_one a) (Real.exp_nonneg _)
      _ = _ := mul_one _
  calc
    (1 / 2 : ℝ) * (∑ i, |(K ^ t) a i - 1 / (Fintype.card α : ℝ)|) =
        (1 / 2 : ℝ) * ∑ i, |f i| := by simp_rw [heq]
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (Fintype.card α : ℝ) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_norm f) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt (Fintype.card α : ℝ) *
        Real.exp (-γ * (t : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = _ := by ring

end Matrix

/-! ## Non-vacuity: the averaging kernel `J/2` on two states, gap `γ = 1`. -/

/-- `K = [[1/2, 1/2], [1/2, 1/2]]`. -/
def halfKernel : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1 / 2

theorem matrix_tv_bound_of_gap_nonvacuous :
    halfKernel.IsSymm ∧ (∀ i, ∑ j, halfKernel i j = 1) ∧
    (∀ f : Fin 2 → ℝ, 0 ≤ ∑ i, f i * ∑ j, halfKernel i j * f j) ∧
    (∀ f : Fin 2 → ℝ, (∑ i, f i) = 0 →
      (1 : ℝ) * (∑ i, (f i) ^ 2) ≤ ∑ i, f i * (f i - ∑ j, halfKernel i j * f j)) ∧
    ∀ (t : ℕ) (a : Fin 2),
      (1 / 2 : ℝ) * (∑ i, |(halfKernel ^ t) a i - 1 / (Fintype.card (Fin 2) : ℝ)|) ≤
        Real.sqrt (Fintype.card (Fin 2) : ℝ) / 2 * Real.exp (-1 * (t : ℝ)) := by
  have hsymm : halfKernel.IsSymm := by
    ext i j; simp [halfKernel, Matrix.transpose_apply]
  have hrows : ∀ i, ∑ j, halfKernel i j = 1 := by
    intro i; simp [halfKernel]
  have hpos : ∀ f : Fin 2 → ℝ, 0 ≤ ∑ i, f i * ∑ j, halfKernel i j * f j := by
    intro f
    simp only [halfKernel, Fin.sum_univ_two]
    nlinarith [sq_nonneg (f 0 + f 1)]
  have hgap : ∀ f : Fin 2 → ℝ, (∑ i, f i) = 0 →
      (1 : ℝ) * (∑ i, (f i) ^ 2) ≤ ∑ i, f i * (f i - ∑ j, halfKernel i j * f j) := by
    intro f hf
    simp only [halfKernel, Fin.sum_univ_two] at hf ⊢
    have h1 : f 1 = -f 0 := by linarith
    rw [h1]; nlinarith
  exact ⟨hsymm, hrows, hpos, hgap,
    fun t a => matrix_tv_bound_of_gap halfKernel hsymm hrows le_rfl hpos hgap t a⟩

end

end MathIR.Techniques.FiniteGapTVMixing

#print axioms MathIR.Techniques.FiniteGapTVMixing.norm_iterate_le_exp_of_inner_bounds
#print axioms MathIR.Techniques.FiniteGapTVMixing.matrix_tv_bound_of_gap
#print axioms MathIR.Techniques.FiniteGapTVMixing.matrix_tv_bound_of_gap_nonvacuous
