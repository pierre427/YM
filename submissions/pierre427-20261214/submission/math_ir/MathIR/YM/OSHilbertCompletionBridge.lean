/-
  MathIR/YM/OSHilbertCompletionBridge.lean
  ----------------------------------------
  Yang–Mills Wall 6 Lift (Osterwalder–Schrader Hilbert-Space Completion &
  Continuous Contraction Semigroup Spectral-Gap Bridge)

  Lifts the finite-time integer OS quotient & semigroup contraction of
  `proofs/lean/YangMillsOSReconstructionMassGap.lean` into Mathlib's genuine
  real Hilbert-space completion (`UniformSpace.Completion`) and bounded
  self-adjoint contraction semigroup theory.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    1. Real reflection-positive pre-Hilbert space & null-space quotient (`OSForm`,
       `OSForm.cauchy_schwarz`, `OSForm.null_iff_ortho_all`, `OSForm.nullSpace`,
       `OSPreHilbert F`, genuine Mathlib `NormedAddCommGroup` and
       `InnerProductSpace ℝ (OSPreHilbert F)` instances).
    2. Hilbert-space completion (`OSHilbert F := UniformSpace.Completion (OSPreHilbert F)`)
       with verified Mathlib `CompleteSpace (OSHilbert F)` and
       `InnerProductSpace ℝ (OSHilbert F)` instances, canonical isometric embedding
       `osToHilbert F : OSPreHilbert F →ₗᵢ[ℝ] OSHilbert F` with dense range
       (`osToHilbert_denseRange`) preserving the OS pairing (`osToHilbert_inner`).
    3. Continuous extension of a `B`-symmetric contractive time-translation operator
       `S : E →ₗ[ℝ] E` (`B (S x) y = B x (S y)` and `B (S x) (S x) ≤ c^2 * B x x`):
       null-space invariance (`osOp_preserves_nullSpace`), bounded quotient descent
       `osOpQuot` with `‖osOpQuot‖ ≤ c`, unique continuous linear extension
       `osOpHilbert : OSHilbert F →L[ℝ] OSHilbert F` that is self-adjoint on all of
       `OSHilbert F` (`osOpHilbert_selfAdjoint`), contractive on all of `OSHilbert F`
       (`osOpHilbert_norm_le`, `osOpHilbert_opNorm_le`), and satisfies semigroup
       iteration `‖(T ^ n) ψ‖ ≤ c ^ n * ‖ψ‖` (`osOpHilbert_pow_norm_le`).
    4. Vacuum projection & excited-sector mass gap on `Ω⊥ := (Submodule.span ℝ {Ω})ᗮ`:
       invariance of `Ω⊥` under `T` (`selfAdjoint_preserves_vacOrtho`), vacuum-subtracted
       state `vacSubtract Ω ψ := ψ - ⟪Ω, ψ⟫_ℝ • Ω ∈ Ω⊥` (`vacSubtract_mem_vacOrtho`),
       exact connected two-point identity
       `⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫_ℝ = ⟪ψ, (T ^ n) φ⟫_ℝ - ⟪Ω, ψ⟫_ℝ * ⟪Ω, φ⟫_ℝ`,
       and exponential connected-correlator decay
       `|⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫_ℝ| ≤ Real.exp (-m * n) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖`
       when `‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖` on `Ω⊥` (`connected_correlator_exp_decay`).
    5. House DAG bridge from `MathIR.Core.Schema` / `MatrixPSDBridge` / `SpectralSchattenBridge`:
       any `LDLCert`-certified `RatMat n n` induces a concrete `OSForm (Fin n → ℝ)`
       (`osFormOfLDLCert`) feeding directly into `OSHilbert`.

  `what_it_does_not_establish`:
    - Does NOT prove Stone's theorem, Hille–Yosida generation, or construct an
      unbounded self-adjoint Hamiltonian generator `H` from a continuous 1-parameter
      semigroup `t ↦ T(t)`.
    - Does NOT construct continuum 4D `SU(N)` Yang–Mills Schwinger functions or verify
      the analytic Osterwalder–Schrader axioms OS-0 through OS-4.
    - Does NOT establish the existence of a mass gap `m > 0` for any physical gauge
      theory; it proves the conditional functional-analytic reconstruction and decay
      theorems from reflection positivity and an excited-sector spectral gap hypothesis.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.Core.Schema
import MathIR.Bridge.MatrixPSDBridge
import MathIR.Bridge.SpectralSchattenBridge

open scoped BigOperators RealInnerProductSpace
open MathIR.Core
open MathIR.Bridge.MatrixPSD
open MathIR.Bridge.SpectralSchatten

namespace MathIR.YM.OSHilbertCompletion

-- ============================================================================
-- 1. Real Reflection-Positive Pre-Hilbert Space & Null-Space Quotient
-- ============================================================================

/-- A symmetric positive semidefinite real bilinear form on a real vector space `E`,
    modeling the Osterwalder–Schrader Euclidean pairing `⟨f, Θ g⟩` on positive-time
    test functions. -/
structure OSForm (E : Type*) [AddCommGroup E] [Module ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  symm : ∀ x y : E, B x y = B y x
  nonneg : ∀ x : E, 0 ≤ B x x

section OSPreHilbert

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Expansion of the OS quadratic form on a linear combination `x + t • y`. -/
lemma OSForm.quad_add_smul (F : OSForm E) (x y : E) (t : ℝ) :
    F.B (x + t • y) (x + t • y) =
      F.B x x + 2 * t * F.B x y + t ^ 2 * F.B y y := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [F.symm y x]
  ring

/-- Cauchy–Schwarz inequality for any symmetric positive semidefinite real bilinear form:
    `(B x y)^2 ≤ B x x * B y y`. -/
theorem OSForm.cauchy_schwarz (F : OSForm E) (x y : E) :
    (F.B x y) ^ 2 ≤ F.B x x * F.B y y := by
  by_cases hy : F.B y y = 0
  · have hxy : F.B x y = 0 := by
      by_contra hne
      let t : ℝ := -(F.B x x + 1) / (2 * F.B x y)
      have h0 : 0 ≤ F.B (x + t • y) (x + t • y) := F.nonneg (x + t • y)
      rw [F.quad_add_smul, hy, mul_zero, add_zero] at h0
      have h2 : 2 * F.B x y ≠ 0 := mul_ne_zero two_ne_zero hne
      have hcalc : F.B x x + 2 * t * F.B x y = -1 := by
        dsimp [t]
        field_simp [h2]
        ring
      linarith
    rw [hxy, hy]
    norm_num
  · have hy_pos : 0 < F.B y y := lt_of_le_of_ne (F.nonneg y) (Ne.symm hy)
    let t : ℝ := -F.B x y / F.B y y
    have h0 : 0 ≤ F.B (x + t • y) (x + t • y) := F.nonneg (x + t • y)
    rw [F.quad_add_smul] at h0
    have hmul : 0 ≤ F.B y y * (F.B x x + 2 * t * F.B x y + t ^ 2 * F.B y y) :=
      mul_nonneg (le_of_lt hy_pos) h0
    have hsimp :
        F.B y y * (F.B x x + 2 * t * F.B x y + t ^ 2 * F.B y y) =
          F.B x x * F.B y y - (F.B x y) ^ 2 := by
      dsimp [t]
      field_simp [hy]
      ring
    linarith

/-- Null-space characterization: `B x x = 0` iff `x` is `B`-orthogonal to all of `E`. -/
theorem OSForm.null_iff_ortho_all (F : OSForm E) (x : E) :
    F.B x x = 0 ↔ ∀ y : E, F.B x y = 0 := by
  constructor
  · intro hx y
    have hcs := F.cauchy_schwarz x y
    rw [hx, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  · intro hall
    exact hall x

/-- The OS null space `N = {x ∈ E | B x x = 0}` as an `ℝ`-submodule of `E`. -/
def OSForm.nullSpace (F : OSForm E) : Submodule ℝ E where
  carrier := {x : E | F.B x x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change F.B (a + b) (a + b) = 0
    have ha' : ∀ y, F.B a y = 0 := (F.null_iff_ortho_all a).mp ha
    have hb' : ∀ y, F.B b y = 0 := (F.null_iff_ortho_all b).mp hb
    simp [map_add, ha', hb']
  smul_mem' := by
    intro c x hx
    change F.B (c • x) (c • x) = 0
    have hx' : F.B x x = 0 := hx
    simp [map_smul, hx']

lemma OSForm.mem_nullSpace_iff (F : OSForm E) (x : E) :
    x ∈ F.nullSpace ↔ F.B x x = 0 :=
  Iff.rfl

/-- The OS pre-Hilbert quotient space `E ⧸ N`. Defined as a distinct type so that
    its `NormedAddCommGroup` and `InnerProductSpace ℝ` instances depend cleanly on `F`. -/
def OSPreHilbert (F : OSForm E) : Type _ :=
  E ⧸ F.nullSpace

instance (F : OSForm E) : AddCommGroup (OSPreHilbert F) :=
  inferInstanceAs (AddCommGroup (E ⧸ F.nullSpace))

instance (F : OSForm E) : Module ℝ (OSPreHilbert F) :=
  inferInstanceAs (Module ℝ (E ⧸ F.nullSpace))

/-- Canonical quotient map `E →ₗ[ℝ] OSPreHilbert F`. -/
def osMk (F : OSForm E) : E →ₗ[ℝ] OSPreHilbert F :=
  F.nullSpace.mkQ

lemma osMk_surjective (F : OSForm E) : Function.Surjective (osMk F) :=
  Submodule.Quotient.mk_surjective F.nullSpace

/-- Descend `F.B` to a bilinear form on `OSPreHilbert F`. -/
def OSForm.quotBilin (F : OSForm E) : OSPreHilbert F →ₗ[ℝ] OSPreHilbert F →ₗ[ℝ] ℝ :=
  Submodule.liftQ F.nullSpace
    { toFun := fun x =>
        Submodule.liftQ F.nullSpace (F.B x) (by
          intro y hy
          rw [LinearMap.mem_ker]
          have hy' : ∀ z, F.B y z = 0 := (F.null_iff_ortho_all y).mp hy
          rw [F.symm, hy' x])
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext
        intro u
        obtain ⟨y, rfl⟩ := osMk_surjective F u
        change F.B (x₁ + x₂) y = F.B x₁ y + F.B x₂ y
        simp
      map_smul' := fun c x => by
        apply LinearMap.ext
        intro u
        obtain ⟨y, rfl⟩ := osMk_surjective F u
        change F.B (c • x) y = c * F.B x y
        simp }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro u
      obtain ⟨y, rfl⟩ := osMk_surjective F u
      have hx' : ∀ z, F.B x z = 0 := (F.null_iff_ortho_all x).mp hx
      exact hx' y)

@[simp]
lemma OSForm.quotBilin_mk (F : OSForm E) (x y : E) :
    F.quotBilin (osMk F x) (osMk F y) = F.B x y :=
  rfl

lemma OSForm.quotBilin_symm (F : OSForm E) (u v : OSPreHilbert F) :
    F.quotBilin u v = F.quotBilin v u := by
  obtain ⟨x, rfl⟩ := osMk_surjective F u
  obtain ⟨y, rfl⟩ := osMk_surjective F v
  exact F.symm x y

lemma OSForm.quotBilin_nonneg (F : OSForm E) (u : OSPreHilbert F) :
    0 ≤ F.quotBilin u u := by
  obtain ⟨x, rfl⟩ := osMk_surjective F u
  exact F.nonneg x

lemma OSForm.quotBilin_definite (F : OSForm E) (u : OSPreHilbert F)
    (hu : F.quotBilin u u = 0) : u = 0 := by
  obtain ⟨x, rfl⟩ := osMk_surjective F u
  have hx : x ∈ F.nullSpace := hu
  exact (Submodule.Quotient.mk_eq_zero F.nullSpace).mpr hx

/-- Mathlib `InnerProductSpace.Core ℝ (OSPreHilbert F)` built from `F.quotBilin`. -/
@[implicit_reducible]
def OSForm.innerProductCore (F : OSForm E) : InnerProductSpace.Core ℝ (OSPreHilbert F) where
  inner u v := F.quotBilin u v
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact F.quotBilin_symm v u
  re_inner_nonneg u := F.quotBilin_nonneg u
  definite u hu := F.quotBilin_definite u hu
  add_left u v w := by simp
  smul_left u v c := by simp

noncomputable instance (F : OSForm E) : NormedAddCommGroup (OSPreHilbert F) :=
  (F.innerProductCore).toNormedAddCommGroup

noncomputable instance (F : OSForm E) : InnerProductSpace ℝ (OSPreHilbert F) :=
  InnerProductSpace.ofCore F.innerProductCore.toCore

@[simp]
theorem osPreHilbert_inner_mk (F : OSForm E) (x y : E) :
    ⟪osMk F x, osMk F y⟫ = F.B x y :=
  rfl

theorem osPreHilbert_norm_sq_mk (F : OSForm E) (x : E) :
    ‖osMk F x‖ ^ 2 = F.B x x := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

end OSPreHilbert

-- ============================================================================
-- 2. Hilbert-Space Completion (`OSHilbert F`)
-- ============================================================================

section OSHilbert

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The completed Osterwalder–Schrader real Hilbert space
    `ℋ = UniformSpace.Completion (OSPreHilbert F)`. -/
abbrev OSHilbert (F : OSForm E) :=
  UniformSpace.Completion (OSPreHilbert F)

/-- Explicit witness that `OSHilbert F` is a complete metric/uniform space. -/
noncomputable example (F : OSForm E) : CompleteSpace (OSHilbert F) := inferInstance

/-- Explicit witness that `OSHilbert F` is a genuine Mathlib real `InnerProductSpace`. -/
noncomputable example (F : OSForm E) : InnerProductSpace ℝ (OSHilbert F) := inferInstance

/-- Canonical linear isometric embedding `OSPreHilbert F →ₗᵢ[ℝ] OSHilbert F`. -/
noncomputable def osToHilbert (F : OSForm E) : OSPreHilbert F →ₗᵢ[ℝ] OSHilbert F :=
  UniformSpace.Completion.toComplₗᵢ

/-- The canonical embedding `osToHilbert F` has dense range in `OSHilbert F`. -/
theorem osToHilbert_denseRange (F : OSForm E) :
    DenseRange (osToHilbert F) :=
  UniformSpace.Completion.denseRange_coe

/-- The canonical embedding `osToHilbert F` preserves the OS inner product. -/
@[simp]
theorem osToHilbert_inner (F : OSForm E) (u v : OSPreHilbert F) :
    ⟪osToHilbert F u, osToHilbert F v⟫ = ⟪u, v⟫ :=
  (osToHilbert F).inner_map_map u v

/-- On test-function representatives, the completed Hilbert inner product reproduces `F.B x y`. -/
@[simp]
theorem osToHilbert_inner_mk (F : OSForm E) (x y : E) :
    ⟪osToHilbert F (osMk F x), osToHilbert F (osMk F y)⟫ = F.B x y := by
  rw [osToHilbert_inner, osPreHilbert_inner_mk]

end OSHilbert

-- ============================================================================
-- 3. Continuous Extension of the OS Time-Translation Semigroup
-- ============================================================================

section OSTimeShift

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A `B`-symmetric contractive time-translation operator `S : E →ₗ[ℝ] E` preserves
    the OS null space `F.nullSpace`. -/
theorem osOp_preserves_nullSpace (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ}
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    F.nullSpace ≤ F.nullSpace.comap S := by
  intro x hx
  change F.B (S x) (S x) = 0
  have hx0 : F.B x x = 0 := hx
  have hle : F.B (S x) (S x) ≤ 0 := by
    simpa [hx0] using hContr x
  exact le_antisymm hle (F.nonneg (S x))

/-- Linear descent of `S` to `OSPreHilbert F`. -/
def osOpQuotLinear (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ}
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    OSPreHilbert F →ₗ[ℝ] OSPreHilbert F :=
  Submodule.mapQ F.nullSpace F.nullSpace S (osOp_preserves_nullSpace F S hContr)

@[simp]
lemma osOpQuotLinear_mk (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ}
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) (x : E) :
    osOpQuotLinear F S hContr (osMk F x) = osMk F (S x) :=
  rfl

/-- Norm bound on the quotient pre-Hilbert space: `‖S_quot u‖ ≤ c * ‖u‖`. -/
theorem osOpQuotLinear_bound (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) (u : OSPreHilbert F) :
    ‖osOpQuotLinear F S hContr u‖ ≤ c * ‖u‖ := by
  obtain ⟨x, rfl⟩ := osMk_surjective F u
  have hsq : ‖osOpQuotLinear F S hContr (osMk F x)‖ ^ 2 ≤ (c * ‖osMk F x‖) ^ 2 := by
    rw [osOpQuotLinear_mk, osPreHilbert_norm_sq_mk, mul_pow, osPreHilbert_norm_sq_mk]
    exact hContr x
  nlinarith [norm_nonneg (osOpQuotLinear F S hContr (osMk F x)),
    mul_nonneg hc (norm_nonneg (osMk F x))]

/-- Bounded linear operator `S_quot : OSPreHilbert F →L[ℝ] OSPreHilbert F`. -/
noncomputable def osOpQuot (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    OSPreHilbert F →L[ℝ] OSPreHilbert F :=
  (osOpQuotLinear F S hContr).mkContinuous c (osOpQuotLinear_bound F S hc hContr)

@[simp]
lemma osOpQuot_mk (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) (x : E) :
    osOpQuot F S hc hContr (osMk F x) = osMk F (S x) :=
  rfl

theorem osOpQuot_opNorm_le (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    ‖osOpQuot F S hc hContr‖ ≤ c :=
  LinearMap.mkContinuous_norm_le _ hc _

theorem osOpQuot_symm (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (u v : OSPreHilbert F) :
    ⟪osOpQuot F S hc hContr u, v⟫ = ⟪u, osOpQuot F S hc hContr v⟫ := by
  obtain ⟨x, rfl⟩ := osMk_surjective F u
  obtain ⟨y, rfl⟩ := osMk_surjective F v
  simpa using hSymm x y

/-- Unique continuous linear extension `T : OSHilbert F →L[ℝ] OSHilbert F` of `S_quot`
    to the completed Hilbert space `OSHilbert F`. -/
noncomputable def osOpHilbert (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    OSHilbert F →L[ℝ] OSHilbert F :=
  ((osToHilbert F).toContinuousLinearMap.comp (osOpQuot F S hc hContr)).extend
    (osToHilbert F).toContinuousLinearMap

@[simp]
theorem osOpHilbert_apply_toHilbert (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) (u : OSPreHilbert F) :
    osOpHilbert F S hc hContr (osToHilbert F u) =
      osToHilbert F (osOpQuot F S hc hContr u) := by
  unfold osOpHilbert
  exact ContinuousLinearMap.extend_eq _ (osToHilbert_denseRange F)
    (osToHilbert F).isometry.isUniformInducing u

/-- Uniqueness of the continuous linear extension on `OSHilbert F`. -/
theorem osOpHilbert_unique (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (T' : OSHilbert F →L[ℝ] OSHilbert F)
    (hT' : ∀ u : OSPreHilbert F, T' (osToHilbert F u) = osToHilbert F (osOpQuot F S hc hContr u)) :
    T' = osOpHilbert F S hc hContr := by
  ext ψ
  have hfun : (T' : OSHilbert F → OSHilbert F) = (osOpHilbert F S hc hContr : OSHilbert F → OSHilbert F) :=
    (osToHilbert_denseRange F).equalizer T'.continuous (osOpHilbert F S hc hContr).continuous
      (funext fun u => by simp [hT' u])
  exact congrFun hfun ψ

/-- **Self-Adjointness on the Full Hilbert Completion:**
    If `S` is `B`-symmetric and contractive on `E`, its continuous extension `T` is
    self-adjoint on all of `OSHilbert F`: `⟪T ψ, φ⟫ = ⟪ψ, T φ⟫`. -/
theorem osOpHilbert_selfAdjoint (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (ψ φ : OSHilbert F) :
    ⟪osOpHilbert F S hc hContr ψ, φ⟫ = ⟪ψ, osOpHilbert F S hc hContr φ⟫ := by
  let T := osOpHilbert F S hc hContr
  have hstep1 : ∀ u : OSPreHilbert F, ∀ φ' : OSHilbert F,
      ⟪T (osToHilbert F u), φ'⟫ = ⟪osToHilbert F u, T φ'⟫ := by
    intro u
    have hcont1 : Continuous (fun φ' : OSHilbert F => ⟪T (osToHilbert F u), φ'⟫) :=
      continuous_const.inner continuous_id
    have hcont2 : Continuous (fun φ' : OSHilbert F => ⟪osToHilbert F u, T φ'⟫) :=
      continuous_const.inner T.continuous
    have hfun := (osToHilbert_denseRange F).equalizer hcont1 hcont2 (funext fun v => by
      dsimp [T]
      rw [osOpHilbert_apply_toHilbert, osOpHilbert_apply_toHilbert,
        osToHilbert_inner, osToHilbert_inner]
      exact osOpQuot_symm F S hc hSymm hContr u v)
    intro φ'
    exact congrFun hfun φ'
  have hcont1 : Continuous (fun ψ' : OSHilbert F => ⟪T ψ', φ⟫) :=
    T.continuous.inner continuous_const
  have hcont2 : Continuous (fun ψ' : OSHilbert F => ⟪ψ', T φ⟫) :=
    continuous_id.inner continuous_const
  have hfun := (osToHilbert_denseRange F).equalizer hcont1 hcont2 (funext fun u => hstep1 u φ)
  exact congrFun hfun ψ

/-- **Contraction on the Full Hilbert Completion:**
    `‖T ψ‖ ≤ c * ‖ψ‖` for every `ψ ∈ OSHilbert F`. -/
theorem osOpHilbert_norm_le (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) (ψ : OSHilbert F) :
    ‖osOpHilbert F S hc hContr ψ‖ ≤ c * ‖ψ‖ := by
  let T := osOpHilbert F S hc hContr
  have hclosed : IsClosed {ψ' : OSHilbert F | ‖T ψ'‖ ≤ c * ‖ψ'‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hmem : ψ ∈ {ψ' : OSHilbert F | ‖T ψ'‖ ≤ c * ‖ψ'‖} := by
    refine (osToHilbert_denseRange F).induction_on ψ hclosed fun u => ?_
    change ‖T (osToHilbert F u)‖ ≤ c * ‖osToHilbert F u‖
    dsimp [T]
    rw [osOpHilbert_apply_toHilbert, (osToHilbert F).norm_map, (osToHilbert F).norm_map]
    exact osOpQuotLinear_bound F S hc hContr u
  exact hmem

/-- Operator-norm bound `‖T‖ ≤ c` on `OSHilbert F`. -/
theorem osOpHilbert_opNorm_le (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x) :
    ‖osOpHilbert F S hc hContr‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc (osOpHilbert_norm_le F S hc hContr)

/-- **Semigroup Iteration on the Full Hilbert Completion:**
    `‖(T ^ n) ψ‖ ≤ c ^ n * ‖ψ‖` for all `n : ℕ` and all `ψ ∈ OSHilbert F`. -/
theorem osOpHilbert_pow_norm_le (F : OSForm E) (S : E →ₗ[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    (n : ℕ) (ψ : OSHilbert F) :
    ‖((osOpHilbert F S hc hContr) ^ n) ψ‖ ≤ c ^ n * ‖ψ‖ := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change ‖osOpHilbert F S hc hContr (((osOpHilbert F S hc hContr) ^ k) ψ)‖ ≤ c * c ^ k * ‖ψ‖
    calc
      ‖osOpHilbert F S hc hContr (((osOpHilbert F S hc hContr) ^ k) ψ)‖
          ≤ c * ‖((osOpHilbert F S hc hContr) ^ k) ψ‖ :=
            osOpHilbert_norm_le F S hc hContr _
      _ ≤ c * (c ^ k * ‖ψ‖) := mul_le_mul_of_nonneg_left ih hc
      _ = c * c ^ k * ‖ψ‖ := by ring

end OSTimeShift

-- ============================================================================
-- 4. Vacuum Projection & Excited-Sector Mass Gap on `Ω⊥`
-- ============================================================================

section VacuumMassGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The closed orthogonal complement `Ω⊥ := (Submodule.span ℝ {Ω})ᗮ` of the vacuum ray. -/
noncomputable def vacOrtho (Ω : H) : Submodule ℝ H :=
  (Submodule.span ℝ ({Ω} : Set H))ᗮ

/-- Membership characterization: `ψ ∈ Ω⊥ ↔ ⟪Ω, ψ⟫ = 0`. -/
theorem mem_vacOrtho_iff (Ω ψ : H) :
    ψ ∈ vacOrtho Ω ↔ ⟪Ω, ψ⟫ = 0 := by
  unfold vacOrtho
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    exact h Ω (Submodule.subset_span (Set.mem_singleton Ω))
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, rfl⟩
    rw [real_inner_smul_left, h, mul_zero]

/-- Vacuum-subtracted (connected) state `ψ_conn := ψ - ⟪Ω, ψ⟫ • Ω`. -/
def vacSubtract (Ω ψ : H) : H :=
  ψ - ⟪Ω, ψ⟫ • Ω

/-- For a unit vacuum vector `‖Ω‖ = 1`, `vacSubtract Ω ψ` lies in `Ω⊥`. -/
theorem vacSubtract_mem_vacOrtho {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    vacSubtract Ω ψ ∈ vacOrtho Ω := by
  rw [mem_vacOrtho_iff]
  unfold vacSubtract
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΩ]
  ring

/-- Orthogonal decomposition norm identity: `‖ψ_conn‖² + ⟪Ω, ψ⟫² = ‖ψ‖²`. -/
theorem vacSubtract_norm_sq_add {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    ‖vacSubtract Ω ψ‖ ^ 2 + ⟪Ω, ψ⟫ ^ 2 = ‖ψ‖ ^ 2 := by
  unfold vacSubtract
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hΩ, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm]
  ring

/-- Vacuum subtraction does not increase norm: `‖ψ_conn‖ ≤ ‖ψ‖`. -/
theorem vacSubtract_norm_le {Ω : H} (hΩ : ‖Ω‖ = 1) (ψ : H) :
    ‖vacSubtract Ω ψ‖ ≤ ‖ψ‖ := by
  have h := vacSubtract_norm_sq_add hΩ ψ
  have hsq : ‖vacSubtract Ω ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by nlinarith [sq_nonneg ⟪Ω, ψ⟫]
  nlinarith [norm_nonneg (vacSubtract Ω ψ), norm_nonneg ψ]

/-- A self-adjoint operator `T` fixing the vacuum (`T Ω = Ω`) preserves `Ω⊥`. -/
theorem selfAdjoint_preserves_vacOrtho {T : H →L[ℝ] H} {Ω : H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω) {ψ : H} (hψ : ψ ∈ vacOrtho Ω) :
    T ψ ∈ vacOrtho Ω := by
  rw [mem_vacOrtho_iff] at hψ ⊢
  rw [← hSymm, hVac, hψ]

/-- Powers `T ^ n` fix `Ω` when `T Ω = Ω`. -/
lemma pow_fix_vac {T : H →L[ℝ] H} {Ω : H} (hVac : T Ω = Ω) (n : ℕ) :
    (T ^ n) Ω = Ω := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) Ω) = Ω
    rw [ih, hVac]

/-- Powers `T ^ n` preserve `Ω⊥`. -/
theorem selfAdjoint_pow_preserves_vacOrtho {T : H →L[ℝ] H} {Ω : H}
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω) (n : ℕ) {ψ : H} (hψ : ψ ∈ vacOrtho Ω) :
    (T ^ n) ψ ∈ vacOrtho Ω := by
  induction n with
  | zero => simpa using hψ
  | succ k ih =>
    rw [pow_succ']
    change T ((T ^ k) ψ) ∈ vacOrtho Ω
    exact selfAdjoint_preserves_vacOrtho hSymm hVac ih

/-- Exact connected two-point function identity:
    `⟪ψ_conn, (T ^ n) φ_conn⟫ = ⟪ψ, (T ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫`. -/
theorem connected_correlator_eq {T : H →L[ℝ] H} {Ω : H}
    (hΩ : ‖Ω‖ = 1)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω) (n : ℕ) (ψ φ : H) :
    ⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫ =
      ⟪ψ, (T ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫ := by
  have hTpow_symm : ∀ a b : H, ⟪(T ^ n) a, b⟫ = ⟪a, (T ^ n) b⟫ := by
    induction n with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      calc
        ⟪(T ^ (k + 1)) a, b⟫ = ⟪T ((T ^ k) a), b⟫ := by rw [pow_succ']; rfl
        _ = ⟪(T ^ k) a, T b⟫ := hSymm _ _
        _ = ⟪a, (T ^ k) (T b)⟫ := ih _ _
        _ = ⟪a, (T ^ (k + 1)) b⟫ := by rw [pow_succ]; rfl
  have hTpow_vac : (T ^ n) Ω = Ω := pow_fix_vac hVac n
  unfold vacSubtract
  rw [map_sub, map_smul, hTpow_vac, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have h1 : ⟪Ω, (T ^ n) φ⟫ = ⟪Ω, φ⟫ := by
    rw [← hTpow_symm, hTpow_vac]
  have h2 : ⟪Ω, Ω⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hΩ]; norm_num
  have h3 : ⟪ψ, Ω⟫ = ⟪Ω, ψ⟫ := real_inner_comm Ω ψ
  rw [h1, h2, h3]
  ring

/-- Spectral-gap contraction on `Ω⊥` iterates to `‖(T ^ n) ψ‖ ≤ r ^ n * ‖ψ‖`. -/
theorem pow_norm_le_of_vacOrtho_gap {T : H →L[ℝ] H} {Ω : H} {r : ℝ} (hr : 0 ≤ r)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ r * ‖ψ‖)
    (n : ℕ) {ψ : H} (hψ : ψ ∈ vacOrtho Ω) :
    ‖(T ^ n) ψ‖ ≤ r ^ n * ‖ψ‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change ‖T ((T ^ k) ψ)‖ ≤ r * r ^ k * ‖ψ‖
    have hmem : (T ^ k) ψ ∈ vacOrtho Ω :=
      selfAdjoint_pow_preserves_vacOrtho hSymm hVac k hψ
    calc
      ‖T ((T ^ k) ψ)‖ ≤ r * ‖(T ^ k) ψ‖ := hGap _ hmem
      _ ≤ r * (r ^ k * ‖ψ‖) := mul_le_mul_of_nonneg_left ih hr
      _ = r * r ^ k * ‖ψ‖ := by ring

/-- For EVERY `ψ : H`, the vacuum-subtracted state decays as `‖(T ^ n) ψ_conn‖ ≤ r ^ n * ‖ψ_conn‖`. -/
theorem vacSubtract_pow_norm_le {T : H →L[ℝ] H} {Ω : H} {r : ℝ} (hr : 0 ≤ r)
    (hΩ : ‖Ω‖ = 1)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ r * ‖ψ‖)
    (n : ℕ) (ψ : H) :
    ‖(T ^ n) (vacSubtract Ω ψ)‖ ≤ r ^ n * ‖vacSubtract Ω ψ‖ :=
  pow_norm_le_of_vacOrtho_gap hr hSymm hVac hGap n (vacSubtract_mem_vacOrtho hΩ ψ)

/-- **Connected Correlator Spectral-Gap Decay:**
    `|⟪ψ_conn, (T ^ n) φ_conn⟫| ≤ r ^ n * ‖ψ_conn‖ * ‖φ_conn‖`. -/
theorem connected_correlator_decay {T : H →L[ℝ] H} {Ω : H} {r : ℝ} (hr : 0 ≤ r)
    (hΩ : ‖Ω‖ = 1)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ r * ‖ψ‖)
    (n : ℕ) (ψ φ : H) :
    |⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫| ≤
      r ^ n * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  have hcs := abs_real_inner_le_norm (vacSubtract Ω ψ) ((T ^ n) (vacSubtract Ω φ))
  have hnorm := vacSubtract_pow_norm_le hr hΩ hSymm hVac hGap n φ
  calc
    |⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫|
        ≤ ‖vacSubtract Ω ψ‖ * ‖(T ^ n) (vacSubtract Ω φ)‖ := hcs
    _ ≤ ‖vacSubtract Ω ψ‖ * (r ^ n * ‖vacSubtract Ω φ‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = r ^ n * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by ring

/-- **Exponential Mass-Gap Decay of Connected Correlators:**
    When `T` has mass gap `m > 0` on `Ω⊥` (i.e. `‖T ψ‖ ≤ exp(-m) * ‖ψ‖` on `Ω⊥`),
    `|⟪ψ_conn, (T ^ n) φ_conn⟫| ≤ exp(-m * n) * ‖ψ_conn‖ * ‖φ_conn‖`. -/
theorem connected_correlator_exp_decay {T : H →L[ℝ] H} {Ω : H} {m : ℝ} (_hm : 0 < m)
    (hΩ : ‖Ω‖ = 1)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-m) * ‖ψ‖)
    (n : ℕ) (ψ φ : H) :
    |⟪vacSubtract Ω ψ, (T ^ n) (vacSubtract Ω φ)⟫| ≤
      Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  have hdec := connected_correlator_decay (le_of_lt (Real.exp_pos (-m))) hΩ hSymm hVac hGap n ψ φ
  have hexp : (Real.exp (-m)) ^ n = Real.exp (-m * (n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp] at hdec

/-- Direct specialization to the OS Hilbert-space completion `OSHilbert F` and its
    continuously extended time-translation operator `osOpHilbert F S hc hContr`. -/
theorem osHilbert_connected_correlator_exp_decay
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (S : E →ₗ[ℝ] E) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    {Ω : OSHilbert F} (hΩ : ‖Ω‖ = 1)
    (hVac : osOpHilbert F S hc hContr Ω = Ω)
    (hGap : ∀ ψ ∈ vacOrtho Ω, ‖osOpHilbert F S hc hContr ψ‖ ≤ Real.exp (-m) * ‖ψ‖)
    (n : ℕ) (ψ φ : OSHilbert F) :
    |⟪ψ, ((osOpHilbert F S hc hContr) ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
      Real.exp (-m * (n : ℝ)) * ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖ := by
  have hSA := osOpHilbert_selfAdjoint F S hc hSymm hContr
  rw [← connected_correlator_eq hΩ hSA hVac n ψ φ]
  exact connected_correlator_exp_decay hm hΩ hSA hVac hGap n ψ φ

end VacuumMassGap

-- ============================================================================
-- 5. Bridge from MathIR `RatMat` / `LDLCert` (House DAG)
-- ============================================================================

section RatMatBridge

/-- Bilinear form on `Fin n → ℝ` induced by any real matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def matrixBilin {n : Nat} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => ∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
  map_add' := fun x₁ x₂ => by
    apply LinearMap.ext
    intro y
    change (∑ i : Fin n, ∑ j : Fin n, (x₁ i + x₂ i) * M i j * y j) =
      (∑ i : Fin n, ∑ j : Fin n, x₁ i * M i j * y j) +
        (∑ i : Fin n, ∑ j : Fin n, x₂ i * M i j * y j)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' := fun r x => by
    apply LinearMap.ext
    intro y
    change (∑ i : Fin n, ∑ j : Fin n, (r * x i) * M i j * y j) =
      r * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **House DAG Bridge (`osFormOfLDLCert`):**
    Any rational matrix `A : RatMat n n` certified positive semidefinite by the
    executable integer checker `checkLDLCert A cert = true` induces a concrete
    reflection-positive `OSForm (Fin n → ℝ)`, feeding directly into `OSPreHilbert`
    and `OSHilbert`. -/
noncomputable def osFormOfLDLCert {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) : OSForm (Fin n → ℝ) where
  B := matrixBilin (interpR A)
  symm := fun x y => by
    have hH : (interpR A).IsHermitian := checkLDLCert_isHermitian A cert hok
    change (∑ i : Fin n, ∑ j : Fin n, x i * interpR A i j * y j) =
      ∑ i : Fin n, ∑ j : Fin n, y i * interpR A i j * x j
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : interpR A j i = interpR A i j := by
      have h := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply, star_trivial] using h
    rw [hij]
    ring
  nonneg := fun x => checkLDLCert_sound_real_psd A cert hok x

/-- The Hilbert-space completion associated with an `LDLCert`-certified `RatMat n n`
    reproduces the exact quadratic pairing `∑ i, ∑ j, x i * interpR A i j * y j`. -/
theorem osHilbert_of_LDLCert_inner {n : Nat} (A : RatMat n n) (cert : LDLCert n)
    (hok : checkLDLCert A cert = true) (x y : Fin n → ℝ) :
    let F := osFormOfLDLCert A cert hok
    ⟪osToHilbert F (osMk F x), osToHilbert F (osMk F y)⟫ =
      ∑ i : Fin n, ∑ j : Fin n, x i * interpR A i j * y j :=
  osToHilbert_inner_mk (osFormOfLDLCert A cert hok) x y

end RatMatBridge

end MathIR.YM.OSHilbertCompletion
