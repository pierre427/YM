/-
  MathIR/Bridge/OSHilbertAndPeterWeylBridge.lean
  ----------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Unifies two foundational bridges without duplicating `CompactHaarBridge`,
  `SpectralSchattenBridge`, or `OSHilbertCompletionBridge`:

  1. **Finite-Dimensional Unitary Matrix-Coefficient / Schur Orthogonality on Compact Groups**
     (extending `MathIR.Bridge.CompactHaarBridge` from 1D characters `χ : G →* ℂ` to
     arbitrary finite-dimensional unitary representations `ρ : G →* Matrix (Fin d) (Fin d) ℂ`):
     - `haarIntertwiner μ ρ₁ ρ₂ M`: entrywise Bochner Haar average
       `∫ g, ρ₁ g * M * star (ρ₂ g) ∂μ`.
     - `haarIntertwiner_intertwines`: `ρ₁ h * P_M = P_M * ρ₂ h` proved directly via
       `CompactHaar.haar_integral_mul_left`.
     - `schur_matrix_coeff_orthogonality_inequiv` & `schur_character_orthogonality_inequiv`:
       if `ρ₁, ρ₂` admit no nonzero intertwiner, then
       `∫ g, ρ₁ g i j * star (ρ₂ g k l) ∂μ = 0` and
       `∫ g, trace (ρ₁ g) * star (trace (ρ₂ g)) ∂μ = 0`.
     - `haarIntertwiner_trace`, `haarIntertwiner_eq_trace_div_dim_smul_one`,
       `schur_matrix_coeff_orthogonality_self` (Grand Orthogonality Relation):
       for a unitary representation `ρ` satisfying Schur's endomorphism condition
       (`∀ T, (∀ g, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1`) with `0 < d`,
       `∫ g, ρ g i j * star (ρ g k l) ∂μ = if i = k ∧ j = l then 1 / d else 0`.
     - `schur_character_self_inner`: `∫ g, trace (ρ g) * star (trace (ρ g)) ∂μ = 1`.
     - `schur_matrix_coeff_orthogonality_discrete`: specialization to finite groups via
       `CompactHaar.discreteUniformHaar G`.

  2. **Finite-Time OS Quotient, `SeminormedAddCommGroup` & Spectral-Gap Contraction**
     (lowering `proofs/lean/YangMillsOSReconstructionMassGap.lean` into Mathlib `ℝ`
     inner-product / `SeminormedAddCommGroup` quotients while reusing
     `SpectralSchattenBridge` and `OSHilbertCompletionBridge` directly):
     - `osHankelMatrix` / `osShiftedHankelMatrix` and `osHankelForm`: real Hankel OS
       bilinear form with eigenvalue-positivity equivalence
       (`osHankel_reflPos_iff_eigenvalues_nonneg`), Schatten-2 variance bound, and
       trace-determinant AM-GM bound directly from `SpectralSchattenBridge`.
     - `OSPreSeminormed F`: genuine Mathlib `SeminormedAddCommGroup` on the pre-quotient
       test space whose zero-seminorm kernel is `F.nullSpace` (`osPreSeminormed_norm_eq_zero_iff`)
       and whose quotient is the `InnerProductSpace ℝ` `OSPreHilbert F`.
     - `realSpecCorr`, `osShiftedQuad_realSpecCorr_eq`, `finite_mode_algebraic_contraction`,
       `finite_mode_vacuum_orthog_contraction`, and `cleared_denom_specShiftNormSq_lowering`:
       exact lowering of the integer cleared-denominator spectral-gap contraction and
       vacuum-isolation theorems from `YangMillsOSReconstructionMassGap.lean` to `ℝ`.
     - **Explicit Separation** (`finite_mode_contraction_in_osHilbert_norm` and
       `infinite_dim_os_completion_pairing_contraction`, Section 4):
       clearly separates the purely algebraic finite-mode contraction on `Fin T → ℝ`
       (which needs no `UniformSpace.Completion` or Stone/Hille–Yosida theorem) from
       the infinite-dimensional Hilbert-space completion `OSHilbert F` and continuous
       semigroup extension `osOpHilbert` from `OSHilbertCompletionBridge`.

  `what_it_does_not_establish`:
  - Does NOT prove the density/completeness half of Peter–Weyl (that matrix coefficients
    span a dense subalgebra of `C(G, ℂ)` / `L²(G, μ)`) or construct Haar measure on a
    specific Lie group; it assumes `[μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]` and
    Schur's intertwining/irreducibility hypotheses.
  - Does NOT prove Stone's theorem, Hille–Yosida generation, or continuum 4D `SU(N)`
    Yang–Mills reflection positivity / mass gap.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import MathIR.Bridge.CompactHaarBridge
import MathIR.Bridge.SpectralSchattenBridge
import MathIR.YM.OSHilbertCompletionBridge

open scoped BigOperators Matrix RealInnerProductSpace
open MeasureTheory
open MathIR.Bridge.CompactHaar
open MathIR.Bridge.SpectralSchatten
open MathIR.YM.OSHilbertCompletion

namespace MathIR.Bridge.OSHilbertAndPeterWeyl

-- ============================================================================
-- 1. Finite-Dimensional Unitary Matrix-Coefficient / Schur Orthogonality
-- ============================================================================

section PeterWeylDefs

variable {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)

/-- A finite-dimensional complex matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ`
    is unitary if `ρ g * (ρ g)ᴴ = 1` and `(ρ g)ᴴ * ρ g = 1` for all `g : G`. -/
def IsUnitaryRep {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ g : G, ρ g * star (ρ g) = 1 ∧ star (ρ g) * ρ g = 1

/-- Entrywise Bochner integrability of all matrix-coefficient products
    `g ↦ ρ₁ g i j * star (ρ₂ g k l)` with respect to `μ`. -/
def HaarMatrixIntegrable {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∀ (i j : Fin d₁) (k l : Fin d₂),
    Integrable (fun g : G => ρ₁ g i j * star (ρ₂ g k l)) μ

/-- Entrywise Haar-averaged intertwining matrix `P_M = ∫ g, ρ₁(g) M ρ₂(g)ᴴ dμ`. -/
noncomputable def haarIntertwiner {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  fun i k => ∫ g : G, (ρ₁ g * M * star (ρ₂ g)) i k ∂μ

/-- Explicit entry formula for `ρ₁(g) * M * (ρ₂(g))ᴴ`. -/
private lemma mul_matrix_star_apply {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (M : Matrix (Fin d₁) (Fin d₂) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) (i : Fin d₁) (k : Fin d₂) :
    (A * M * star B) i k = ∑ a : Fin d₁, ∑ b : Fin d₂, M a b * (A i a * star (B k b)) := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Entrywise integrability of `g ↦ (ρ₁(g) M ρ₂(g)ᴴ)_{i,k}` follows from `HaarMatrixIntegrable`. -/
lemma haarIntertwiner_entry_integrable {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (i : Fin d₁) (k : Fin d₂) :
    Integrable (fun g : G => (ρ₁ g * M * star (ρ₂ g)) i k) μ := by
  have hfun : (fun g : G => (ρ₁ g * M * star (ρ₂ g)) i k) =
      fun g : G => ∑ a : Fin d₁, ∑ b : Fin d₂, M a b * (ρ₁ g i a * star (ρ₂ g k b)) := by
    funext g
    exact mul_matrix_star_apply (ρ₁ g) M (ρ₂ g) i k
  rw [hfun]
  refine integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => (hint i a k b).const_mul (M a b)

/-- Evaluating `ρ₁(g) * E_{j,l} * ρ₂(g)ᴴ` at `(i, k)` picks out the single matrix-coefficient
    product `ρ₁(g)_{i,j} * star (ρ₂(g)_{k,l})`. -/
private lemma mul_single_star_apply {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (i j : Fin d₁) (k l : Fin d₂) :
    (A * Matrix.single j l (1 : ℂ) * star B) i k = A i j * star (B k l) := by
  rw [mul_matrix_star_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hbl
      simp [Ne.symm hbl]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  · intro a _ haj
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm haj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Trace Invariance of Haar Averaging:**
    For a probability Haar measure `μ` and unitary `ρ`, `trace (haarIntertwiner μ ρ ρ M) = trace M`. -/
theorem haarIntertwiner_trace [IsProbabilityMeasure μ] {d : ℕ}
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hint : HaarMatrixIntegrable μ ρ ρ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (haarIntertwiner μ ρ ρ M) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, haarIntertwiner]
  rw [← integral_finsetSum]
  · have htr : ∀ g : G, (∑ i : Fin d, (ρ g * M * star (ρ g)) i i) = Matrix.trace M := by
      intro g
      change Matrix.trace (ρ g * M * star (ρ g)) = Matrix.trace M
      rw [Matrix.trace_mul_cycle, (hunit g).2, Matrix.one_mul]
    simp_rw [htr]
    rw [integral_const, probReal_univ, one_smul]
    rfl
  · intro i _
    exact haarIntertwiner_entry_integrable μ hint M i i

end PeterWeylDefs

section PeterWeylSchur

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G)

/-- **Haar Intertwining Theorem (Compact-Group Matrix Averaging):**
    For any left-invariant Haar measure `μ` and unitary `ρ₂`, the Haar-averaged matrix
    `haarIntertwiner μ ρ₁ ρ₂ M` intertwines `ρ₁` and `ρ₂`:
    `ρ₁ h * P_M = P_M * ρ₂ h` for every `h : G`.
    Reuses `CompactHaar.haar_integral_mul_left` directly. -/
theorem haarIntertwiner_intertwines [μ.IsMulLeftInvariant] {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (h : G) :
    ρ₁ h * haarIntertwiner μ ρ₁ ρ₂ M = haarIntertwiner μ ρ₁ ρ₂ M * ρ₂ h := by
  ext i k
  have hlhs :
      (ρ₁ h * haarIntertwiner μ ρ₁ ρ₂ M) i k =
        ∫ g : G, (ρ₁ (h * g) * M * star (ρ₂ g)) i k ∂μ := by
    rw [Matrix.mul_apply]
    have hpull :
        (∑ a : Fin d₁, ρ₁ h i a * haarIntertwiner μ ρ₁ ρ₂ M a k) =
          ∑ a : Fin d₁, ∫ g : G, ρ₁ h i a * (ρ₁ g * M * star (ρ₂ g)) a k ∂μ := by
      refine Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
    rw [hpull, ← integral_finsetSum]
    · congr 1
      funext g
      have heq : ρ₁ (h * g) * M * star (ρ₂ g) = ρ₁ h * (ρ₁ g * M * star (ρ₂ g)) := by
        rw [map_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      rw [heq, Matrix.mul_apply]
    · intro a _
      exact (haarIntertwiner_entry_integrable μ hint M a k).const_mul (ρ₁ h i a)
  have hrhs :
      (haarIntertwiner μ ρ₁ ρ₂ M * ρ₂ h) i k =
        ∫ g : G, (ρ₁ g * M * star (ρ₂ g) * ρ₂ h) i k ∂μ := by
    rw [Matrix.mul_apply]
    have hpull :
        (∑ b : Fin d₂, haarIntertwiner μ ρ₁ ρ₂ M i b * ρ₂ h b k) =
          ∑ b : Fin d₂, ∫ g : G, (ρ₁ g * M * star (ρ₂ g)) i b * ρ₂ h b k ∂μ := by
      refine Finset.sum_congr rfl fun b _ => (integral_mul_const _ _).symm
    rw [hpull, ← integral_finsetSum]
    · rfl
    · intro b _
      exact (haarIntertwiner_entry_integrable μ hint M i b).mul_const (ρ₂ h b k)
  rw [hlhs, hrhs, ← haar_integral_mul_left μ (fun g : G => (ρ₁ g * M * star (ρ₂ g) * ρ₂ h) i k) h]
  congr 1
  funext g
  have hstar : star (ρ₂ (h * g)) * ρ₂ h = star (ρ₂ g) := by
    rw [map_mul, star_mul, Matrix.mul_assoc, (hunit₂ h).2, Matrix.mul_one]
  simp only [Matrix.mul_assoc, hstar]

/-- **Schur Intertwiner Vanishing for Inequivalent Irreps:**
    If every intertwiner `T` between `ρ₁` and `ρ₂` is zero, then `haarIntertwiner μ ρ₁ ρ₂ M = 0`. -/
theorem haarIntertwiner_eq_zero_of_no_intertwiner [μ.IsMulLeftInvariant] {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (hNoInt : ∀ T : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ g : G, ρ₁ g * T = T * ρ₂ g) → T = 0)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    haarIntertwiner μ ρ₁ ρ₂ M = 0 :=
  hNoInt (haarIntertwiner μ ρ₁ ρ₂ M) (haarIntertwiner_intertwines μ hunit₂ hint M)

/-- **Schur Matrix-Coefficient Orthogonality (Inequivalent Representations):**
    If `ρ₁` and `ρ₂` admit no nonzero intertwiner and `ρ₂` is unitary, then every pair of
    matrix coefficients is Haar-orthogonal: `∫ g, ρ₁ g i j * star (ρ₂ g k l) ∂μ = 0`. -/
theorem schur_matrix_coeff_orthogonality_inequiv [μ.IsMulLeftInvariant] {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (hNoInt : ∀ T : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ g : G, ρ₁ g * T = T * ρ₂ g) → T = 0)
    (i j : Fin d₁) (k l : Fin d₂) :
    ∫ g : G, ρ₁ g i j * star (ρ₂ g k l) ∂μ = 0 := by
  have hzero := haarIntertwiner_eq_zero_of_no_intertwiner μ hunit₂ hint hNoInt
    (Matrix.single j l (1 : ℂ))
  have hentry := congrFun (congrFun hzero i) k
  simpa [haarIntertwiner, mul_single_star_apply] using hentry

/-- **Finite-Dimensional Character Orthogonality (Inequivalent Representations):**
    Extends `CompactHaar.haar_char_orthogonality` from 1D characters to traces of
    arbitrary finite-dimensional inequivalent unitary representations:
    `∫ g, trace (ρ₁ g) * star (trace (ρ₂ g)) ∂μ = 0`. -/
theorem schur_character_orthogonality_inequiv [μ.IsMulLeftInvariant] {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (hNoInt : ∀ T : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ g : G, ρ₁ g * T = T * ρ₂ g) → T = 0) :
    ∫ g : G, Matrix.trace (ρ₁ g) * star (Matrix.trace (ρ₂ g)) ∂μ = 0 := by
  have hfun : (fun g : G => Matrix.trace (ρ₁ g) * star (Matrix.trace (ρ₂ g))) =
      fun g : G => ∑ i : Fin d₁, ∑ k : Fin d₂, ρ₁ g i i * star (ρ₂ g k k) := by
    funext g
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ =>
        schur_matrix_coeff_orthogonality_inequiv μ hunit₂ hint hNoInt i i k k
    · intro k _
      exact hint i i k k
  · intro i _
    exact integrable_finsetSum Finset.univ fun k _ => hint i i k k

/-- **Schur Averaging Formula for Irreducible Unitary Representations:**
    If `0 < d`, `ρ` is unitary, and every self-intertwiner of `ρ` is a scalar multiple of `1`
    (Schur's lemma hypothesis), then `haarIntertwiner μ ρ ρ M = (trace M / d) • 1`. -/
theorem haarIntertwiner_eq_trace_div_dim_smul_one [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hint : HaarMatrixIntegrable μ ρ ρ)
    (hIrred : ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    haarIntertwiner μ ρ ρ M = (Matrix.trace M / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hc⟩ := hIrred (haarIntertwiner μ ρ ρ M) (haarIntertwiner_intertwines μ hunit hint M)
  have htr := haarIntertwiner_trace μ hunit hint M
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hc_eq : c = Matrix.trace M / (d : ℂ) := by
    rw [eq_div_iff hd0]
    exact htr
  rw [hc, hc_eq]

/-- **Peter–Weyl / Schur Grand Orthogonality Relation (Self-Irrep Matrix Coefficients):**
    For an irreducible `d`-dimensional unitary representation `ρ` (`d > 0`) on a compact
    group with left-invariant probability Haar measure `μ`:
    `∫ g, ρ g i j * star (ρ g k l) ∂μ = if i = k ∧ j = l then 1 / d else 0`. -/
theorem schur_matrix_coeff_orthogonality_self [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hint : HaarMatrixIntegrable μ ρ ρ)
    (hIrred : ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1)
    (i j k l : Fin d) :
    ∫ g : G, ρ g i j * star (ρ g k l) ∂μ =
      if i = k ∧ j = l then (1 : ℂ) / (d : ℂ) else 0 := by
  have havg := haarIntertwiner_eq_trace_div_dim_smul_one μ hd hunit hint hIrred
    (Matrix.single j l (1 : ℂ))
  have hentry := congrFun (congrFun havg i) k
  have htr : Matrix.trace (Matrix.single j l (1 : ℂ)) = if j = l then (1 : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hjl : j = l <;> simp [hjl, eq_comm]
    · intro a _ haj
      simp [Ne.symm haj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [htr] at hentry
  simp only [haarIntertwiner, mul_single_star_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hentry
  rw [hentry]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- **Irreducible Character Normalization (Peter–Weyl `L²` Unit Norm):**
    Extends `CompactHaar.haar_char_self_inner` from 1D characters to arbitrary
    `d`-dimensional irreducible unitary representations (`d > 0`):
    `∫ g, trace (ρ g) * star (trace (ρ g)) ∂μ = 1`. -/
theorem schur_character_self_inner [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hint : HaarMatrixIntegrable μ ρ ρ)
    (hIrred : ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1) :
    ∫ g : G, Matrix.trace (ρ g) * star (Matrix.trace (ρ g)) ∂μ = 1 := by
  have hfun : (fun g : G => Matrix.trace (ρ g) * star (Matrix.trace (ρ g))) =
      fun g : G => ∑ i : Fin d, ∑ k : Fin d, ρ g i i * star (ρ g k k) := by
    funext g
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hfun, integral_finsetSum]
  · have hsum :
        (∑ i : Fin d, ∫ g : G, ∑ k : Fin d, ρ g i i * star (ρ g k k) ∂μ) =
          ∑ i : Fin d, ((1 : ℂ) / (d : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · have hinner :
            (∑ k : Fin d, ∫ g : G, ρ g i i * star (ρ g k k) ∂μ) =
              ∑ k : Fin d, (if i = k then (1 : ℂ) / (d : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simpa using schur_matrix_coeff_orthogonality_self μ hd hunit hint hIrred i i k k
        rw [hinner]
        simp
      · intro k _
        exact hint i i k k
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    field_simp [hd0]
  · intro i _
    exact integrable_finsetSum Finset.univ fun k _ => hint i i k k

end PeterWeylSchur

section DiscretePeterWeyl

variable {G : Type*} [Group G] [Fintype G] [Nonempty G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Complex integration against `CompactHaar.discreteUniformHaar G` equals the finite
    uniform average `(∑ g : G, f g) / (Fintype.card G : ℂ)`. -/
theorem integral_discreteUniformHaar_complex (f : G → ℂ) :
    ∫ g : G, f g ∂(discreteUniformHaar G) = (∑ g : G, f g) / (Fintype.card G : ℂ) := by
  rw [discreteUniformHaar, integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, div_eq_inv_mul]

/-- **Discrete Finite-Group Schur Orthogonality (Specialization of Compact-Group Peter–Weyl):**
    Reuses `CompactHaar.discreteUniformHaar G` directly to recover finite-group matrix-coefficient
    orthogonality from `schur_matrix_coeff_orthogonality_self`. -/
theorem schur_matrix_coeff_orthogonality_discrete {d : ℕ} (hd : 0 < d)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hIrred : ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1)
    (i j k l : Fin d) :
    (∑ g : G, ρ g i j * star (ρ g k l)) / (Fintype.card G : ℂ) =
      if i = k ∧ j = l then (1 : ℂ) / (d : ℂ) else 0 := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  haveI : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  haveI : BorelSpace G := ⟨by
    apply le_antisymm
    · intro s _
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
    · intro s _
      exact DiscreteMeasurableSpace.forall_measurableSet s⟩
  have hint : HaarMatrixIntegrable (discreteUniformHaar G) ρ ρ := by
    intro a b c e
    exact Integrable.of_finite
  rw [← integral_discreteUniformHaar_complex]
  exact schur_matrix_coeff_orthogonality_self (discreteUniformHaar G) hd hunit hint hIrred i j k l

end DiscretePeterWeyl

-- ============================================================================
-- 2. Finite-Time OS Hankel Form, `SeminormedAddCommGroup` & `SpectralSchatten`
-- ============================================================================

section OSHankelSpectral

/-- Finite-time OS Hankel matrix `H_{i,j} = G(i + j)` associated with a real Euclidean
    correlator `G : ℕ → ℝ`. -/
def osHankelMatrix (G : ℕ → ℝ) (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => G (i.val + j.val)

/-- Shifted finite-time OS Hankel matrix `H^{(s)}_{i,j} = G(i + j + s)`. -/
def osShiftedHankelMatrix (G : ℕ → ℝ) (T s : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => G (i.val + j.val + s)

/-- Shifted OS quadratic form `⟨S^s f, f⟩_OS = ∑_{i,j} f_i G(i + j + s) f_j`. -/
def osShiftedQuad (G : ℕ → ℝ) (T s : ℕ) (f : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, ∑ j : Fin T, f i * G (i.val + j.val + s) * f j

/-- Every shifted OS Hankel matrix is real symmetric (`IsHermitian`). -/
theorem osShiftedHankelMatrix_isHermitian (G : ℕ → ℝ) (T s : ℕ) :
    (osShiftedHankelMatrix G T s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, osShiftedHankelMatrix, Nat.add_comm i.val j.val]

/-- Every OS Hankel matrix is real symmetric (`IsHermitian`). -/
theorem osHankelMatrix_isHermitian (G : ℕ → ℝ) (T : ℕ) :
    (osHankelMatrix G T).IsHermitian :=
  osShiftedHankelMatrix_isHermitian G T 0

/-- **Spectral Characterization of Finite-Time Reflection Positivity:**
    Directly reuses `SpectralSchatten.hermitian_psd_iff_eigenvalues_nonneg`:
    a real Euclidean correlator `G` is reflection-positive at horizon `T` if and only if
    all real eigenvalues of `osHankelMatrix G T` are nonnegative. -/
theorem osHankel_reflPos_iff_eigenvalues_nonneg (G : ℕ → ℝ) (T : ℕ) :
    (∀ f : Fin T → ℝ, 0 ≤ osShiftedQuad G T 0 f) ↔
      ∀ i : Fin T, 0 ≤ (osHankelMatrix_isHermitian G T).eigenvalues i := by
  simpa [osShiftedQuad, osHankelMatrix] using
    (hermitian_psd_iff_eigenvalues_nonneg (osHankelMatrix_isHermitian G T))

/-- **Spectral Schatten-2 Variance Bound on OS Hankel Matrices:**
    Directly reuses `SpectralSchatten.spectral_schatten2_variance_nonneg`. -/
theorem osHankel_schatten2_variance_nonneg (G : ℕ → ℝ) (T : ℕ) :
    (Matrix.trace (osHankelMatrix G T)) ^ 2 ≤
      (T : ℝ) * Matrix.trace (osHankelMatrix G T * osHankelMatrix G T) :=
  spectral_schatten2_variance_nonneg (osHankelMatrix_isHermitian G T)

/-- **Trace–Determinant AM-GM Bound on Reflection-Positive OS Hankel Matrices:**
    Directly reuses `SpectralSchatten.hermitian_psd_det_le_trace_div_pow`. -/
theorem osHankel_det_le_trace_div_pow {G : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hRP : ∀ f : Fin T → ℝ, 0 ≤ osShiftedQuad G T 0 f) :
    Matrix.det (osHankelMatrix G T) ≤ (Matrix.trace (osHankelMatrix G T) / (T : ℝ)) ^ T :=
  hermitian_psd_det_le_trace_div_pow hT (osHankelMatrix_isHermitian G T)
    ((osHankel_reflPos_iff_eigenvalues_nonneg G T).mp hRP)

/-- Any reflection-positive real correlator `G` at horizon `T` induces an `OSForm (Fin T → ℝ)`
    via `OSHilbertCompletion.matrixBilin`. -/
noncomputable def osHankelForm (G : ℕ → ℝ) (T : ℕ)
    (hRP : ∀ f : Fin T → ℝ, 0 ≤ osShiftedQuad G T 0 f) : OSForm (Fin T → ℝ) where
  B := matrixBilin (osHankelMatrix G T)
  symm := fun x y => by
    change (∑ i : Fin T, ∑ j : Fin T, x i * G (i.val + j.val) * y j) =
      ∑ i : Fin T, ∑ j : Fin T, y i * G (i.val + j.val) * x j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_comm j.val i.val]
    ring
  nonneg := fun x => by
    simpa [matrixBilin, osShiftedQuad, osHankelMatrix] using hRP x

/-- Pre-quotient test-function space `E` equipped with the OS `SeminormedAddCommGroup`
    pulled back along the quotient map `osMk F : E →ₗ[ℝ] OSPreHilbert F`. -/
def OSPreSeminormed {E : Type*} [AddCommGroup E] [Module ℝ E] (_F : OSForm E) : Type _ := E

instance {E : Type*} [AddCommGroup E] [Module ℝ E] (F : OSForm E) :
    AddCommGroup (OSPreSeminormed F) :=
  inferInstanceAs (AddCommGroup E)

/-- Genuine Mathlib `SeminormedAddCommGroup` induced by any reflection-positive `OSForm F`
    prior to quotienting by `F.nullSpace`. -/
noncomputable instance {E : Type*} [AddCommGroup E] [Module ℝ E] (F : OSForm E) :
    SeminormedAddCommGroup (OSPreSeminormed F) :=
  SeminormedAddCommGroup.induced (OSPreSeminormed F) (OSPreHilbert F) (osMk F).toAddMonoidHom

/-- The OS seminorm squared on `OSPreSeminormed F` equals the bilinear pairing `F.B x x`. -/
theorem osPreSeminormed_norm_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (x : OSPreSeminormed F) :
    ‖x‖ ^ 2 = F.B x x := by
  change ‖osMk F x‖ ^ 2 = F.B x x
  exact osPreHilbert_norm_sq_mk F x

/-- **Seminorm Kernel = OS Null Space:**
    A test vector `x` has zero OS seminorm in `OSPreSeminormed F` iff `x ∈ F.nullSpace`,
    identically characterizing `OSPreHilbert F = E ⧸ F.nullSpace` as the normed
    `InnerProductSpace ℝ` quotient of the `SeminormedAddCommGroup` `OSPreSeminormed F`. -/
theorem osPreSeminormed_norm_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (x : OSPreSeminormed F) :
    ‖x‖ = 0 ↔ (x : E) ∈ F.nullSpace := by
  constructor
  · intro h
    have hsq := osPreSeminormed_norm_sq F x
    rw [h] at hsq
    change F.B x x = 0
    linarith
  · intro hx
    have hsq := osPreSeminormed_norm_sq F x
    have hx0 : F.B x x = 0 := hx
    rw [hx0] at hsq
    exact sq_eq_zero_iff.mp hsq

end OSHankelSpectral

-- ============================================================================
-- 3. Lowering Finite-Mode Spectral-Gap Contraction & Vacuum Isolation
-- ============================================================================

section FiniteModeLowering

/-- Real finite-mode spectral correlator `∑_k w_k * lam_k^t`. -/
def realSpecCorr {K : ℕ} (w lam : Fin K → ℝ) (t : ℕ) : ℝ :=
  ∑ k : Fin K, w k * (lam k) ^ t

/-- Real spectral mode amplitude `∑_{i < T} f_i * lam^i`. -/
def realSpecModeAmp (lamVal : ℝ) (T : ℕ) (f : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, f i * lamVal ^ i.val

/-- Full finite-mode correlator with vacuum mode `w₀` at `λ₀ = 1` plus excited modes. -/
def realFullCorr {K : ℕ} (w₀ : ℝ) (w lam : Fin K → ℝ) (t : ℕ) : ℝ :=
  w₀ + realSpecCorr w lam t

/-- Exact spectral sum-of-squares decomposition for `osShiftedQuad` on `realSpecCorr`:
    `∑_{i,j} f_i (∑_k w_k lam_k^{i+j+2n}) f_j = ∑_k w_k lam_k^{2n} (∑_i f_i lam_k^i)^2`. -/
theorem osShiftedQuad_realSpecCorr_eq {K : ℕ} (w lam : Fin K → ℝ) (T n : ℕ) (f : Fin T → ℝ) :
    osShiftedQuad (realSpecCorr w lam) T (2 * n) f =
      ∑ k : Fin K, w k * (lam k) ^ (2 * n) * (realSpecModeAmp (lam k) T f) ^ 2 := by
  unfold osShiftedQuad realSpecCorr realSpecModeAmp
  calc
    ∑ i : Fin T, ∑ j : Fin T, f i * (∑ k : Fin K, w k * (lam k) ^ (i.val + j.val + 2 * n)) * f j
      = ∑ i : Fin T, ∑ j : Fin T, ∑ k : Fin K,
          f i * (w k * (lam k) ^ (i.val + j.val + 2 * n)) * f j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin T, ∑ k : Fin K, ∑ j : Fin T,
          f i * (w k * (lam k) ^ (i.val + j.val + 2 * n)) * f j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin K, ∑ i : Fin T, ∑ j : Fin T,
          f i * (w k * (lam k) ^ (i.val + j.val + 2 * n)) * f j := Finset.sum_comm
    _ = ∑ k : Fin K, w k * (lam k) ^ (2 * n) * (∑ i : Fin T, f i * (lam k) ^ i.val) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add, pow_add]
        ring

/-- Every finite non-negative real spectral mixture is reflection-positive at every horizon `T`. -/
theorem realSpecCorr_reflPos {K : ℕ} {w lam : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (T : ℕ) :
    ∀ f : Fin T → ℝ, 0 ≤ osShiftedQuad (realSpecCorr w lam) T 0 f := by
  intro f
  have h := osShiftedQuad_realSpecCorr_eq w lam T 0 f
  simp only [Nat.mul_zero, pow_zero, mul_one] at h
  rw [h]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)

/-- **Finite-Mode Algebraic Spectral-Gap Contraction (Lowered from `YangMillsOSReconstructionMassGap`):**
    If `0 ≤ w k` and `|lam k| ≤ r` for all `k : Fin K`, then for every `n : ℕ` and `f : Fin T → ℝ`,
    `osShiftedQuad (realSpecCorr w lam) T (2 * n) f ≤ r ^ (2 * n) * osShiftedQuad (realSpecCorr w lam) T 0 f`. -/
theorem finite_mode_algebraic_contraction {K : ℕ} {w lam : Fin K → ℝ} {r : ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k)
    (hgap : ∀ k : Fin K, |lam k| ≤ r)
    (T n : ℕ) (f : Fin T → ℝ) :
    osShiftedQuad (realSpecCorr w lam) T (2 * n) f ≤
      r ^ (2 * n) * osShiftedQuad (realSpecCorr w lam) T 0 f := by
  have hn := osShiftedQuad_realSpecCorr_eq w lam T n f
  have h0 := osShiftedQuad_realSpecCorr_eq w lam T 0 f
  simp only [Nat.mul_zero, pow_zero, mul_one] at h0
  rw [hn, h0, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hsq : (lam k) ^ 2 ≤ r ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg (lam k)) (hgap k)
    simpa [sq, sq_abs] using h1
  have hpow : (lam k) ^ (2 * n) ≤ r ^ (2 * n) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg (lam k)) hsq n
  have hnonneg : 0 ≤ w k * (realSpecModeAmp (lam k) T f) ^ 2 :=
    mul_nonneg (hw k) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hpow hnonneg
  linarith

/-- **Finite-Mode Vacuum Subtraction & Vacuum-Orthogonal Sector Isolation:**
    For `realFullCorr w₀ w lam t = w₀ + realSpecCorr w lam t` with `0 ≤ w k` and `|lam k| ≤ r`:
    1. On the vacuum-orthogonal subspace `∑ i, f i = 0`, the vacuum term `w₀` drops out
       identically and `osShiftedQuad (realFullCorr w₀ w lam) T (2 * n) f` contracts at rate `r ^ (2 * n)`. -/
theorem finite_mode_vacuum_orthog_contraction {K : ℕ} (w₀ : ℝ) {w lam : Fin K → ℝ} {r : ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k)
    (hgap : ∀ k : Fin K, |lam k| ≤ r)
    (T n : ℕ) {f : Fin T → ℝ} (horth : ∑ i : Fin T, f i = 0) :
    osShiftedQuad (realFullCorr w₀ w lam) T (2 * n) f ≤
      r ^ (2 * n) * osShiftedQuad (realFullCorr w₀ w lam) T 0 f := by
  have hsplit : ∀ s : ℕ,
      osShiftedQuad (realFullCorr w₀ w lam) T s f = osShiftedQuad (realSpecCorr w lam) T s f := by
    intro s
    unfold osShiftedQuad realFullCorr
    have hexp :
        (∑ i : Fin T, ∑ j : Fin T, f i * (w₀ + realSpecCorr w lam (i.val + j.val + s)) * f j) =
          (∑ i : Fin T, ∑ j : Fin T, w₀ * (f i * f j)) +
            ∑ i : Fin T, ∑ j : Fin T, f i * realSpecCorr w lam (i.val + j.val + s) * f j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hvac0 : (∑ i : Fin T, ∑ j : Fin T, w₀ * (f i * f j)) = 0 := by
      have hfactor : (∑ i : Fin T, ∑ j : Fin T, w₀ * (f i * f j)) =
          w₀ * ((∑ i : Fin T, f i) * (∑ j : Fin T, f j)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [hfactor, horth]
      ring
    rw [hexp, hvac0, zero_add]
  rw [hsplit (2 * n), hsplit 0]
  exact finite_mode_algebraic_contraction hw hgap T n f

/-- **Exact Lowering of Cleared-Denominator `YangMillsOSReconstructionMassGap.specShiftNormSq`:**
    Dividing the cleared-denominator integer spectral norm squared from
    `proofs/lean/YangMillsOSReconstructionMassGap.lean` by `D^(2*(T-1) + 2*n)` yields
    identically `osShiftedQuad (realSpecCorr (fun k => (w k : ℝ)) (fun k => (lam k : ℝ) / D)) T (2 * n) f`. -/
theorem cleared_denom_specShiftNormSq_lowering {K : ℕ} (w lam : Fin K → ℕ)
    {D : ℕ} (hD : 0 < D) (T n : ℕ) (f : Fin T → ℤ) :
    (∑ k : Fin K, (w k : ℝ) * (lam k : ℝ) ^ (2 * n) *
        (∑ i : Fin T, (f i : ℝ) * (lam k : ℝ) ^ i.val * (D : ℝ) ^ (T - 1 - i.val)) ^ 2) /
        (D : ℝ) ^ (2 * (T - 1) + 2 * n) =
      osShiftedQuad
        (realSpecCorr (fun k => (w k : ℝ)) (fun k => (lam k : ℝ) / (D : ℝ)))
        T (2 * n) (fun i => (f i : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDpos
  rw [osShiftedQuad_realSpecCorr_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hamp :
      (∑ i : Fin T, (f i : ℝ) * (lam k : ℝ) ^ i.val * (D : ℝ) ^ (T - 1 - i.val)) /
          (D : ℝ) ^ (T - 1) =
        realSpecModeAmp ((lam k : ℝ) / (D : ℝ)) T (fun i => (f i : ℝ)) := by
    unfold realSpecModeAmp
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val ≤ T - 1 := Nat.le_sub_one_of_lt i.isLt
    have hsplit : (D : ℝ) ^ (T - 1) = (D : ℝ) ^ i.val * (D : ℝ) ^ (T - 1 - i.val) := by
      rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [hsplit, div_pow]
    have hdi : (D : ℝ) ^ i.val ≠ 0 := pow_ne_zero _ hDne
    have hdt : (D : ℝ) ^ (T - 1 - i.val) ≠ 0 := pow_ne_zero _ hDne
    field_simp [hdi, hdt]
  have hpowD : (D : ℝ) ^ (2 * (T - 1) + 2 * n) =
      (D : ℝ) ^ (2 * n) * ((D : ℝ) ^ (T - 1)) ^ 2 := by
    rw [pow_add, pow_mul', mul_comm]
  rw [hpowD, ← hamp, div_pow, div_pow]
  have hdn : (D : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hDne
  have hdt2 : ((D : ℝ) ^ (T - 1)) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hDne)
  field_simp [hdn, hdt2]

end FiniteModeLowering

-- ============================================================================
-- 4. Explicit Separation: Finite-Mode Algebraic Contraction vs. Hilbert Completion
-- ============================================================================

section SeparationBridge

/-- **Finite-Mode Algebraic Layer Connected to `OSPreHilbert` / `OSHilbert`:**
    For any finite non-negative spectral mixture `realSpecCorr w lam` with `|lam k| ≤ r`,
    the reflection-positive Hankel form `F := osHankelForm (realSpecCorr w lam) T hRP`
    embeds isometrically into `OSHilbert F`, and the finite-mode algebraic contraction
    bounds `osShiftedQuad ... (2 * n) f` directly in terms of the squared Hilbert norm
    `‖osToHilbert F (osMk F f)‖ ^ 2` (and `‖(f : OSPreSeminormed F)‖ ^ 2`) — WITHOUT
    requiring `UniformSpace.Completion` or Stone/Hille–Yosida generation. -/
theorem finite_mode_contraction_in_osHilbert_norm {K : ℕ} {w lam : Fin K → ℝ} {r : ℝ}
    (hw : ∀ k : Fin K, 0 ≤ w k)
    (hgap : ∀ k : Fin K, |lam k| ≤ r)
    (T n : ℕ) (f : Fin T → ℝ) :
    let F := osHankelForm (realSpecCorr w lam) T (realSpecCorr_reflPos hw T)
    osShiftedQuad (realSpecCorr w lam) T (2 * n) f ≤
      r ^ (2 * n) * ‖osToHilbert F (osMk F f)‖ ^ 2 := by
  intro F
  have hnorm : ‖osToHilbert F (osMk F f)‖ ^ 2 = osShiftedQuad (realSpecCorr w lam) T 0 f := by
    rw [(osToHilbert F).norm_map, osPreHilbert_norm_sq_mk]
    rfl
  rw [hnorm]
  exact finite_mode_algebraic_contraction hw hgap T n f

/-- **Infinite-Dimensional Completion Layer (Explicitly Distinguished):**
    For an arbitrary (possibly infinite-dimensional) real vector space `E`, an `OSForm F`
    induces the `SeminormedAddCommGroup` `OSPreSeminormed F`, its normed inner-product
    quotient `OSPreHilbert F`, and its Cauchy completion `OSHilbert F`, on which the
    continuous extension `osOpHilbert F S hc hContr` contracts pairings against any
    completed state `ψ : OSHilbert F` in terms of the pre-quotient seminorm `‖x‖`:
    `|⟪osToHilbert F (osMk F x), ((osOpHilbert F S hc hContr) ^ n) ψ⟫| ≤ c ^ n * ‖x‖ * ‖ψ‖`. -/
theorem infinite_dim_os_completion_pairing_contraction
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (n : ℕ) (x : OSPreSeminormed F) (ψ : OSHilbert F) :
    |⟪osToHilbert F (osMk F x), ((osOpHilbert F S hc hContr) ^ n) ψ⟫| ≤
      c ^ n * ‖x‖ * ‖ψ‖ := by
  have hcs := abs_real_inner_le_norm (osToHilbert F (osMk F x))
    (((osOpHilbert F S hc hContr) ^ n) ψ)
  have hpow := osOpHilbert_pow_norm_le F S hc hContr n ψ
  have hnorm_x : ‖osToHilbert F (osMk F x)‖ = ‖x‖ := by
    rw [(osToHilbert F).norm_map]
    rfl
  rw [hnorm_x] at hcs
  calc
    |⟪osToHilbert F (osMk F x), ((osOpHilbert F S hc hContr) ^ n) ψ⟫|
        ≤ ‖x‖ * ‖((osOpHilbert F S hc hContr) ^ n) ψ‖ := hcs
    _ ≤ ‖x‖ * (c ^ n * ‖ψ‖) := mul_le_mul_of_nonneg_left hpow (norm_nonneg x)
    _ = c ^ n * ‖x‖ * ‖ψ‖ := by ring

end SeparationBridge

/-! ## Axiom Audits -/

#print axioms haarIntertwiner_intertwines
#print axioms schur_matrix_coeff_orthogonality_inequiv
#print axioms schur_character_orthogonality_inequiv
#print axioms schur_matrix_coeff_orthogonality_self
#print axioms schur_character_self_inner
#print axioms schur_matrix_coeff_orthogonality_discrete
#print axioms osHankel_reflPos_iff_eigenvalues_nonneg
#print axioms osHankel_schatten2_variance_nonneg
#print axioms osHankel_det_le_trace_div_pow
#print axioms osPreSeminormed_norm_eq_zero_iff
#print axioms finite_mode_algebraic_contraction
#print axioms finite_mode_vacuum_orthog_contraction
#print axioms cleared_denom_specShiftNormSq_lowering
#print axioms finite_mode_contraction_in_osHilbert_norm
#print axioms infinite_dim_os_completion_pairing_contraction

end MathIR.Bridge.OSHilbertAndPeterWeyl
