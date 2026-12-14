/-
  MathIR/YM/R2ZeroModeH2ToronNonDominationBridge.lean
  ---------------------------------------------------
  Bridge round 2, P1 H2 toron-variety non-domination & minimal repairs, 2026-12-02.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Proves that the canonical 6D zero-mode coordinate `zeroModeFull n α = (Z, Y)` of
  `R2ZeroModeCoordinate` cannot have its Wilson ground-state pushforward
  `ν = Measure.map (zeroModeFull n α) (groundStateMeasure E)` dominated by ANY reference measure
  `ν_ref` supported on the 3D flat-toron algebraic variety `toronVariety ⊆ (Fin 3 → ℝ) × (Fin 3 → ℝ)`
  (for any lattice size `L ≥ 1`, any coupling `β : ℝ`, any principal eigenpair `E`, any number of
  unprojected APE smearing steps `n : ℕ`, and any smearing parameter `α ∈ [0, 1]`).
  Then establishes the two minimal structural repairs wiring back into
  `R2ZeroModeH2ChangeOfMeasureBridge.zeroModeH2_of_dirichlet_change_of_measure`.

  1. **Exact Flat-Toron Algebraic Variety (`toronDefect`, `toronVariety`):**
     * `toronDefect j (Z, Y) := (Y_j - Z_{j+1} Z_{j+2})² - Z_{j+1}(1 - Z_{j+1}) Z_{j+2}(1 - Z_{j+2})`.
     * `toronVariety := {p | ∀ j : Fin 3, toronDefect j p = 0}` is closed (`isClosed_toronVariety`).
     * `toronDefect_zero_on_abelianToron`: for every `L ≥ 1`, `n : ℕ`, `α : ℝ`, `φ : Fin 3 → ℝ`,
       and `j : Fin 3`, `toronDefect j (zeroModeFull n α (flatConst (abelianToron L φ))) = 0`,
       so every flat abelian toron maps into `toronVariety`.

  2. **Explicit Non-Abelian Wilson Slice, Unprojected Smearing (`n : ℕ`, `α ∈ [0, 1]`),
     and Exact Measure-Theoretic Non-Domination:**
     * `nonAbelianSlice L`: constant `SU(2)` slice with `U_(x,0) = 1`,
       `U_(x,1) = exp(i (π / (4 L)) σ₁)`, `U_(x,2) = exp(i (π / (4 L)) σ₂)`.
     * `smearN_nonAbelianSlice`: under `n` steps of unprojected linear APE smearing `smearN n α`,
       the non-commuting `i σ₃` staple commutators cancel identically between opposite staples,
       preserving the 3-parameter real ansatz `(r_n I, a_n I + b_n i σ₁, a_n I + b_n i σ₂)`.
     * `toronDefect_nonAbelianSlice_n0`: at `n = 0`, for every `L ≥ 1` and `α : ℝ`,
       `toronDefect 0 (zeroModeFull 0 α (nonAbelianSlice L)) = -(1 / 16)`.
     * `toronDefect_nonAbelianSlice_neg`: for EVERY `L ≥ 1`, EVERY `n : ℕ`, and EVERY `α ∈ [0, 1]`,
       `toronDefect 0 (zeroModeFull n α (nonAbelianSlice L)) < 0`, so
       `zeroModeFull n α (nonAbelianSlice L) ∉ toronVariety`.
     * `wilson_pushforward_off_toron_pos` & `wilson_pushforward_not_dominated_by_toron_ref`:
       by continuity of `zeroModeFull n α` and `toronDefect 0`, full open-set support of
       `sliceHaar (spatialTorus3D L)`, and the strictly positive ground-state lower density
       `E.m_ψ² > 0`, the pushforward `Measure.map (zeroModeFull n α) (groundStateMeasure E)`
       assigns strictly positive mass to `toronVarietyᶜ`, and therefore fails
       `ν ≤ ENNReal.ofReal c_hi • ν_ref` for EVERY `c_hi : ℝ` and EVERY measure `ν_ref` with
       `ν_ref toronVarietyᶜ = 0`.

  3. **Minimal Repairs & Explicit Remaining Two-Time Obligation:**
     * **Repair A (Transverse Thickening):** `zeroModeH2_of_thickened_reference` wires a thickened
       reference probability measure `ν_thick` into `zeroModeH2_of_dirichlet_change_of_measure`.
       `toron_gap_alone_does_not_give_thickened_gap` proves that for any convex thickening
       `ν_thick = (1 - η) ν_toron + η ν_trans` (`η ∈ (0, 1)`) with `ν_toron toronVarietyᶜ = 0`
       and `ν_trans toronVariety = 0`, a pure toron-only Dirichlet form vanishing on
       `1_{toronVarietyᶜ}` cannot satisfy a positive spectral gap on `ν_thick`.
     * **Repair B (Common Projected Coordinate):** `projectedCoord` and `zeroModeCoordZ`
       (projecting `(Z, Y) ↦ Z`) construct gauge-invariant, centre-even `ZeroModeCoord`s on a
       reduced target space `Ω_red`, and `zeroModeH2_of_projected_change_of_measure` wires them
       into `zeroModeH2_of_dirichlet_change_of_measure`.

  classification: derived_lemma; Category C/D structural obstruction on the actual 4D `SU(2)`
  Wilson ground-state pushforward and minimal repairs for the H2 change-of-measure route.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - A pure toron-model spectral gap on `ν_toron` alone does NOT close `ZeroModeH2`: Section 2
    proves the 6D pushforward cannot be dominated by any measure supported on `toronVariety`,
    and Section 3A proves a pure toron-only Dirichlet form cannot gap a transversely thickened
    measure `ν_thick`.
  - After Repair A (transverse thickening `ν_thick` on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`), the exact
    open obligations remaining to close `ZeroModeH2` are:
    (i) the one-time upper density bound `Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤
    ENNReal.ofReal c_hi1 • ν_thick` (uniformly in the cutoff `a`),
    (ii) a genuine thickened Dirichlet form `E_thick` with spectral gap `(1 - θ_thick) *
    probVar ν_thick g ≤ E_thick g` (including transverse mixing), and
    (iii) the two-time Dirichlet lower comparison
    `c_lo2 * E_thick g ≤ coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g`.
  - After Repair B (projected coordinate `projectedCoord L n α π_proj hmeas` on `Ω_red`, e.g.
    `zeroModeCoordZ` on `Fin 3 → ℝ`), the exact open obligations remaining are:
    (i) the one-time marginal upper bound on `Ω_red`,
    (ii) the two-time Dirichlet lower comparison
    `c_lo2 * E_ref g ≤ coarseDirichlet2M E (projectedCoord L n α π_proj hmeas) ⌈τ / a⌉₊ g`, and
    (iii) note that projecting `(Z, Y) ↦ Z` discards the relative-orientation coordinate `Y`,
    moving orientation modes into the orthogonal complement (`hardSpace`).
  - Does NOT prove `ZeroModeH2` or `hH1` at weak coupling, does NOT construct a continuum limit,
    and does NOT prove a 4D `SU(2)` Yang–Mills mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeH2ToronNonDominationBridge

open MeasureTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeCoordinate
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly
open MathIR.YM.R2ZeroModeH2CoarseTransitionBridge
open MathIR.YM.R2ZeroModeH2CompressedOperatorBridge
open MathIR.YM.R2ZeroModeH2ChangeOfMeasureBridge
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

-- ============================================================================
-- Section 1: Exact Flat-Toron Algebraic Variety (`toronDefect`)
-- ============================================================================

section ToronVariety

/-- Exact polynomial defect defining the 3D flat-toron algebraic relation between `Z` and `Y`
    for component `j : Fin 3` (matching `zeroModeY`'s pair `(j + 1, j + 2)` in `Fin 3`):
    `(Y_j - Z_{j+1} Z_{j+2})² - Z_{j+1}(1 - Z_{j+1}) Z_{j+2}(1 - Z_{j+2})`. -/
def toronDefect (j : Fin 3) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  (p.2 j - p.1 (j + 1) * p.1 (j + 2)) ^ 2 -
    p.1 (j + 1) * (1 - p.1 (j + 1)) * p.1 (j + 2) * (1 - p.1 (j + 2))

/-- The flat-toron algebraic variety in `(Fin 3 → ℝ) × (Fin 3 → ℝ)`: the common zero locus
    of `toronDefect j` for all `j : Fin 3`. -/
def toronVariety : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {p | ∀ j : Fin 3, toronDefect j p = 0}

lemma continuous_toronDefect (j : Fin 3) : Continuous (toronDefect j) := by
  unfold toronDefect
  have hz1 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 (j + 1) :=
    (continuous_apply (j + 1)).comp continuous_fst
  have hz2 : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 (j + 2) :=
    (continuous_apply (j + 2)).comp continuous_fst
  have hy : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.2 j :=
    (continuous_apply j).comp continuous_snd
  exact ((hy.sub (hz1.mul hz2)).pow 2).sub
    (((hz1.mul (continuous_const.sub hz1)).mul hz2).mul (continuous_const.sub hz2))

theorem isClosed_toronVariety : IsClosed toronVariety := by
  have heq : toronVariety = ⋂ j : Fin 3, toronDefect j ⁻¹' ({0} : Set ℝ) := by
    ext p; simp [toronVariety]
  rw [heq]
  exact isClosed_iInter fun j => isClosed_singleton.preimage (continuous_toronDefect j)

lemma measurableSet_toronVariety : MeasurableSet toronVariety :=
  isClosed_toronVariety.measurableSet

/-- **Exact vanishing of `toronDefect` on every flat abelian toron**, for every lattice size
    `L ≥ 1`, every smearing depth `n : ℕ`, every smearing weight `α : ℝ`, every holonomy angle
    triple `φ : Fin 3 → ℝ`, and every component `j : Fin 3`. -/
theorem toronDefect_zero_on_abelianToron {L : ℕ} [NeZero L]
    (n : ℕ) (α : ℝ) (φ : Fin 3 → ℝ) (j : Fin 3) :
    toronDefect j (zeroModeFull n α (flatConst (L := L) (abelianToron L φ))) = 0 := by
  unfold toronDefect zeroModeFull
  dsimp only
  rw [zeroModeZ_abelianToron, zeroModeZ_abelianToron, zeroModeY_abelianToron, Real.cos_add]
  have h1 : 1 - Real.cos (φ (j + 1)) ^ 2 = Real.sin (φ (j + 1)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (φ (j + 1))]
  have h2 : 1 - Real.cos (φ (j + 2)) ^ 2 = Real.sin (φ (j + 2)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (φ (j + 2))]
  rw [h1, h2]
  ring

theorem abelianToron_mem_toronVariety {L : ℕ} [NeZero L]
    (n : ℕ) (α : ℝ) (φ : Fin 3 → ℝ) :
    zeroModeFull n α (flatConst (L := L) (abelianToron L φ)) ∈ toronVariety :=
  fun j => toronDefect_zero_on_abelianToron n α φ j

end ToronVariety

-- ============================================================================
-- Section 2: Non-Abelian Wilson Slice, Unprojected Smearing & Non-Domination
-- ============================================================================

section NonAbelianNonDomination

/-! ### 2A: Concrete `SU(2)` Pauli-generated matrices and `nonAbelianSlice L` -/

/-- Real scalar multiple of the `2 × 2` identity matrix: `r I`. -/
def matI (r : ℝ) : Mat2 :=
  !![(r : ℂ), 0; 0, (r : ℂ)]

/-- `a I + b (i σ₁)` as a `2 × 2` complex matrix. -/
def matX (a b : ℝ) : Mat2 :=
  !![(a : ℂ), (b : ℂ) * Complex.I; (b : ℂ) * Complex.I, (a : ℂ)]

/-- `a I + b (i σ₂)` as a `2 × 2` complex matrix. -/
def matY (a b : ℝ) : Mat2 :=
  !![(a : ℂ), (b : ℂ); -(b : ℂ), (a : ℂ)]

lemma matI_one : matI 1 = (1 : Mat2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matI]

lemma star_matI (r : ℝ) : star (matI r) = matI r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matI, Matrix.star_apply]

lemma star_matX (a b : ℝ) : star (matX a b) = matX a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, Matrix.star_apply]

lemma star_matY (a b : ℝ) : star (matY a b) = matY a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matY, Matrix.star_apply]

lemma matX_mul (a b c d : ℝ) :
    matX a b * matX c d = matX (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matX, Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

lemma matY_mul (a b c d : ℝ) :
    matY a b * matY c d = matY (a * c - b * d) (a * d + b * c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matY, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · ring

lemma matX_smul (c a b : ℝ) : c • matX a b = matX (c * a) (c * b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matX, Complex.real_smul, mul_assoc]

lemma matY_smul (c a b : ℝ) : c • matY a b = matY (c * a) (c * b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matY, Complex.real_smul]

lemma matI_smul (c r : ℝ) : c • matI r = matI (c * r) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matI, Complex.real_smul]

lemma matI_add (r₁ r₂ : ℝ) : matI r₁ + matI r₂ = matI (r₁ + r₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matI]

lemma matX_add (a₁ b₁ a₂ b₂ : ℝ) :
    matX a₁ b₁ + matX a₂ b₂ = matX (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, add_mul]

lemma matY_add (a₁ b₁ a₂ b₂ : ℝ) :
    matY a₁ b₁ + matY a₂ b₂ = matY (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matY, add_comm]

lemma halfRe_matX (a b : ℝ) : halfRe (matX a b) = a := by
  unfold halfRe
  simp [matX, Matrix.trace, Fin.sum_univ_two]

lemma halfRe_matY (a b : ℝ) : halfRe (matY a b) = a := by
  unfold halfRe
  simp [matY, Matrix.trace, Fin.sum_univ_two]

lemma halfRe_matX_mul_matY (a b c d : ℝ) :
    halfRe (matX a b * matY c d) = a * c := by
  unfold halfRe
  simp [matX, matY, Matrix.trace, Fin.sum_univ_two]

/-- `exp(i θ σ₁) ∈ SU(2)`. -/
def su2RotX (θ : ℝ) : SU2Mat where
  val := matX (Real.cos θ) (Real.sin θ)
  unitary_right := by
    rw [star_matX, matX_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matX] <;>
      norm_cast <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  unitary_left := by
    rw [star_matX, matX_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matX] <;>
      norm_cast <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  det_eq_one := by
    simp [matX, Matrix.det_fin_two]
    ring_nf
    rw [Complex.I_sq]
    linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)

/-- `exp(i θ σ₂) ∈ SU(2)`. -/
def su2RotY (θ : ℝ) : SU2Mat where
  val := matY (Real.cos θ) (Real.sin θ)
  unitary_right := by
    rw [star_matY, matY_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matY] <;>
      norm_cast <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  unitary_left := by
    rw [star_matY, matY_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matY] <;>
      norm_cast <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  det_eq_one := by
    simp [matY, Matrix.det_fin_two]
    linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)

/-- Exact polar power formula for `matX`: `(ρ cos φ I + ρ sin φ i σ₁)^k`. -/
lemma matX_polar_pow (ρ φ : ℝ) :
    ∀ k : ℕ, (matX (ρ * Real.cos φ) (ρ * Real.sin φ)) ^ k =
      matX (ρ ^ k * Real.cos (k * φ)) (ρ ^ k * Real.sin (k * φ))
  | 0 => by
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
        mul_one, mul_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [matX]
  | k + 1 => by
      rw [pow_succ, matX_polar_pow ρ φ k, matX_mul]
      congr 1
      · rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, pow_succ]; ring
      · rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, pow_succ]; ring

/-- Exact polar power formula for `matY`: `(ρ cos φ I + ρ sin φ i σ₂)^k`. -/
lemma matY_polar_pow (ρ φ : ℝ) :
    ∀ k : ℕ, (matY (ρ * Real.cos φ) (ρ * Real.sin φ)) ^ k =
      matY (ρ ^ k * Real.cos (k * φ)) (ρ ^ k * Real.sin (k * φ))
  | 0 => by
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero,
        mul_one, mul_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [matY]
  | k + 1 => by
      rw [pow_succ, matY_polar_pow ρ φ k, matY_mul]
      congr 1
      · rw [Nat.cast_succ, add_mul, one_mul, Real.cos_add, pow_succ]; ring
      · rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, pow_succ]; ring

/-- Explicit non-abelian constant-link `SU(2)` slice on `spatialTorus3D L`:
    dir `0` is `1`, dir `1` is `exp(i (π / (4 L)) σ₁)`, dir `2` is `exp(i (π / (4 L)) σ₂)`. -/
def nonAbelianLinks (L : ℕ) : Fin 3 → SU2Mat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => su2RotX (Real.pi / (4 * L))
  | ⟨2, _⟩ => su2RotY (Real.pi / (4 * L))

/-- Concrete non-abelian Wilson slice configuration on `spatialTorus3D L`. -/
def nonAbelianSlice (L : ℕ) [NeZero L] : SpatialConfig (spatialTorus3D L) :=
  flatConst (L := L) (nonAbelianLinks L)

/-! ### 2B & 2C: Exact unprojected APE smearing recurrence on `nonAbelianSlice L` -/

/-- Three-parameter real matrix field `M(r, a, b)` on `spatialTorus3D L`:
    dir `0` is `r I`, dir `1` is `a I + b (i σ₁)`, dir `2` is `a I + b (i σ₂)`. -/
def nonAbelianField (L : ℕ) [NeZero L] (r a b : ℝ) : MatField (spatialTorus3D L) :=
  fun e =>
    match e.2 with
    | ⟨0, _⟩ => matI r
    | ⟨1, _⟩ => matX a b
    | ⟨2, _⟩ => matY a b

lemma linkField_nonAbelianSlice (L : ℕ) [NeZero L] :
    linkField (nonAbelianSlice L) =
      nonAbelianField L 1 (Real.cos (Real.pi / (4 * L))) (Real.sin (Real.pi / (4 * L))) := by
  funext ⟨x, d⟩
  fin_cases d
  · change (1 : Mat2) = matI 1; exact matI_one.symm
  · rfl
  · rfl

-- Staple algebra for the 3-parameter ansatz `(matI r, matX a b, matY a b)`:

private lemma staple_conj_matX_matI (r a b : ℝ) :
    matX a b * matI r * star (matX a b) = matI ((a ^ 2 + b ^ 2) * r) := by
  rw [star_matX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matI]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

private lemma staple_conj_matX_matI' (r a b : ℝ) :
    star (matX a b) * matI r * matX a b = matI ((a ^ 2 + b ^ 2) * r) := by
  rw [star_matX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matI]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

private lemma staple_conj_matY_matI (r a b : ℝ) :
    matY a b * matI r * star (matY a b) = matI ((a ^ 2 + b ^ 2) * r) := by
  rw [star_matY]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matY, matI]; ring)

private lemma staple_conj_matY_matI' (r a b : ℝ) :
    star (matY a b) * matI r * matY a b = matI ((a ^ 2 + b ^ 2) * r) := by
  rw [star_matY]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matY, matI]; ring)

private lemma staple_conj_matI_matX (r a b : ℝ) :
    matI r * matX a b * star (matI r) = matX (r ^ 2 * a) (r ^ 2 * b) := by
  rw [star_matI]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matX, matI]; ring)

private lemma staple_conj_matI_matX' (r a b : ℝ) :
    star (matI r) * matX a b * matI r = matX (r ^ 2 * a) (r ^ 2 * b) := by
  have h := staple_conj_matI_matX r a b
  rw [star_matI] at h ⊢
  exact h

private lemma staple_conj_matI_matY (r a b : ℝ) :
    matI r * matY a b * star (matI r) = matY (r ^ 2 * a) (r ^ 2 * b) := by
  rw [star_matI]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matY, matI]; ring)

private lemma staple_conj_matI_matY' (r a b : ℝ) :
    star (matI r) * matY a b * matI r = matY (r ^ 2 * a) (r ^ 2 * b) := by
  have h := staple_conj_matI_matY r a b
  rw [star_matI] at h ⊢
  exact h

/-- Exact cancellation of the `i σ₃` commutator terms in the two opposite `(1, 2)` staples
    around a direction-1 edge. -/
private lemma staple_matY_matX_pair (a b : ℝ) :
    matY a b * matX a b * star (matY a b) + star (matY a b) * matX a b * matY a b =
      matX (2 * (a ^ 2 + b ^ 2) * a) (2 * (a ^ 2 - b ^ 2) * b) := by
  rw [star_matY]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matX, matY]; ring)

/-- Exact cancellation of the `i σ₃` commutator terms in the two opposite `(2, 1)` staples
    around a direction-2 edge. -/
private lemma staple_matX_matY_pair (a b : ℝ) :
    matX a b * matY a b * star (matX a b) + star (matX a b) * matY a b * matX a b =
      matY (2 * (a ^ 2 + b ^ 2) * a) (2 * (a ^ 2 - b ^ 2) * b) := by
  rw [star_matX]
  ext i j; fin_cases i <;> fin_cases j <;> simp [matX, matY]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring

-- Exact incidence filters on `spatialTorus3D L`:

private def plaqOfEdge {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    (spatialTorus3D L).Plaq :=
  (e.1, e.2)

private lemma filter_p0_eq {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p0 p = e) = {plaqOfEdge e} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨x, d⟩; rcases e with ⟨y, d'⟩
  fin_cases d <;> simp [spatialTorus3D, plaqOfEdge]

private lemma filter_p1_eq {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p1 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨2, by omega⟩)
       | ⟨1, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨0, by omega⟩)
       | ⟨2, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨1, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨⟨x1, x2, x3⟩, d⟩; rcases e with ⟨⟨y1, y2, y3⟩, d'⟩
  fin_cases d <;> fin_cases d' <;>
    simp [spatialTorus3D, eq_sub_iff_add_eq]

private lemma filter_p2_eq {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p2 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => ((e.1.1, e.1.2.1 - 1, e.1.2.2), ⟨0, by omega⟩)
       | ⟨1, _⟩ => ((e.1.1, e.1.2.1, e.1.2.2 - 1), ⟨1, by omega⟩)
       | ⟨2, _⟩ => ((e.1.1 - 1, e.1.2.1, e.1.2.2), ⟨2, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨⟨x1, x2, x3⟩, d⟩; rcases e with ⟨⟨y1, y2, y3⟩, d'⟩
  fin_cases d <;> fin_cases d' <;>
    simp [spatialTorus3D, eq_sub_iff_add_eq]

private lemma filter_p3_eq {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    Finset.univ.filter (fun p => (spatialTorus3D L).p3 p = e) =
      {match e.2 with
       | ⟨0, _⟩ => (e.1, ⟨2, by omega⟩)
       | ⟨1, _⟩ => (e.1, ⟨0, by omega⟩)
       | ⟨2, _⟩ => (e.1, ⟨1, by omega⟩)} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rcases p with ⟨x, d⟩; rcases e with ⟨y, d'⟩
  fin_cases d <;> fin_cases d' <;> simp [spatialTorus3D]

lemma nInc_spatialTorus3D {L : ℕ} [NeZero L] (e : (spatialTorus3D L).Edge) :
    nInc e = 4 := by
  unfold nInc
  rw [filter_p0_eq, filter_p1_eq, filter_p2_eq, filter_p3_eq]
  norm_num

/-- One step of unprojected APE smearing preserves `nonAbelianField` exactly. -/
theorem smearStep_nonAbelianField {L : ℕ} [NeZero L] (α r a b : ℝ) :
    smearStep α (nonAbelianField L r a b) =
      nonAbelianField L
        ((1 - α) * r + α * (a ^ 2 + b ^ 2) * r)
        ((1 - α) * a + (α / 2) * (r ^ 2 + a ^ 2 + b ^ 2) * a)
        ((1 - α) * b + (α / 2) * (r ^ 2 + a ^ 2 - b ^ 2) * b) := by
  funext ⟨x, d⟩
  unfold smearStep stapleSum
  rw [nInc_spatialTorus3D, filter_p0_eq, filter_p1_eq, filter_p2_eq, filter_p3_eq]
  simp only [Finset.sum_singleton]
  fin_cases d
  · -- dir 0
    have hst : staple0 (nonAbelianField L r a b) (x, 0) +
        staple1 (nonAbelianField L r a b) ((x.1, x.2.1, x.2.2 - 1), 2) +
        staple2 (nonAbelianField L r a b) ((x.1, x.2.1 - 1, x.2.2), 0) +
        staple3 (nonAbelianField L r a b) (x, 2) =
        matI (4 * ((a ^ 2 + b ^ 2) * r)) := by
      change matX a b * matI r * star (matX a b) +
          star (matY a b) * matI r * matY a b +
          star (matX a b) * matI r * matX a b +
          matY a b * matI r * star (matY a b) = _
      rw [staple_conj_matX_matI, staple_conj_matY_matI',
        staple_conj_matX_matI', staple_conj_matY_matI,
        matI_add, matI_add, matI_add]
      congr 1; ring
    change (1 - α) • matI r + (α / 4) •
        (staple0 (nonAbelianField L r a b) (x, 0) +
          staple1 (nonAbelianField L r a b) ((x.1, x.2.1, x.2.2 - 1), 2) +
          staple2 (nonAbelianField L r a b) ((x.1, x.2.1 - 1, x.2.2), 0) +
          staple3 (nonAbelianField L r a b) (x, 2)) = matI _
    rw [hst, matI_smul, matI_smul, matI_add]
    congr 1; ring
  · -- dir 1
    have hst : staple0 (nonAbelianField L r a b) (x, 1) +
        staple1 (nonAbelianField L r a b) ((x.1 - 1, x.2.1, x.2.2), 0) +
        staple2 (nonAbelianField L r a b) ((x.1, x.2.1, x.2.2 - 1), 1) +
        staple3 (nonAbelianField L r a b) (x, 0) =
        matX (2 * (r ^ 2 + a ^ 2 + b ^ 2) * a) (2 * (r ^ 2 + a ^ 2 - b ^ 2) * b) := by
      change matY a b * matX a b * star (matY a b) +
          star (matI r) * matX a b * matI r +
          star (matY a b) * matX a b * matY a b +
          matI r * matX a b * star (matI r) = _
      have hre : matY a b * matX a b * star (matY a b) +
          star (matI r) * matX a b * matI r +
          star (matY a b) * matX a b * matY a b +
          matI r * matX a b * star (matI r) =
          (matY a b * matX a b * star (matY a b) + star (matY a b) * matX a b * matY a b) +
          (star (matI r) * matX a b * matI r + matI r * matX a b * star (matI r)) := by
        abel
      rw [hre, staple_matY_matX_pair, staple_conj_matI_matX', staple_conj_matI_matX,
        matX_add, matX_add]
      congr 1 <;> ring
    change (1 - α) • matX a b + (α / 4) •
        (staple0 (nonAbelianField L r a b) (x, 1) +
          staple1 (nonAbelianField L r a b) ((x.1 - 1, x.2.1, x.2.2), 0) +
          staple2 (nonAbelianField L r a b) ((x.1, x.2.1, x.2.2 - 1), 1) +
          staple3 (nonAbelianField L r a b) (x, 0)) = matX _ _
    rw [hst, matX_smul, matX_smul, matX_add]
    congr 1 <;> ring
  · -- dir 2
    have hst : staple0 (nonAbelianField L r a b) (x, 2) +
        staple1 (nonAbelianField L r a b) ((x.1, x.2.1 - 1, x.2.2), 1) +
        staple2 (nonAbelianField L r a b) ((x.1 - 1, x.2.1, x.2.2), 2) +
        staple3 (nonAbelianField L r a b) (x, 1) =
        matY (2 * (r ^ 2 + a ^ 2 + b ^ 2) * a) (2 * (r ^ 2 + a ^ 2 - b ^ 2) * b) := by
      change matI r * matY a b * star (matI r) +
          star (matX a b) * matY a b * matX a b +
          star (matI r) * matY a b * matI r +
          matX a b * matY a b * star (matX a b) = _
      have hre : matI r * matY a b * star (matI r) +
          star (matX a b) * matY a b * matX a b +
          star (matI r) * matY a b * matI r +
          matX a b * matY a b * star (matX a b) =
          (matX a b * matY a b * star (matX a b) + star (matX a b) * matY a b * matX a b) +
          (matI r * matY a b * star (matI r) + star (matI r) * matY a b * matI r) := by
        abel
      rw [hre, staple_matX_matY_pair, staple_conj_matI_matY, staple_conj_matI_matY',
        matY_add, matY_add]
      congr 1 <;> ring
    change (1 - α) • matY a b + (α / 4) •
        (staple0 (nonAbelianField L r a b) (x, 2) +
          staple1 (nonAbelianField L r a b) ((x.1, x.2.1 - 1, x.2.2), 1) +
          staple2 (nonAbelianField L r a b) ((x.1 - 1, x.2.1, x.2.2), 2) +
          staple3 (nonAbelianField L r a b) (x, 1)) = matY _ _
    rw [hst, matY_smul, matY_smul, matY_add]
    congr 1 <;> ring

/-- Exact 3-parameter real recurrence `(r_n, a_n, b_n)` for `smearN n α (linkField (nonAbelianSlice L))`. -/
def smearCoeff (L : ℕ) (α : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, Real.cos (Real.pi / (4 * L)), Real.sin (Real.pi / (4 * L)))
  | n + 1 =>
      let c := smearCoeff L α n
      ( (1 - α) * c.1 + α * (c.2.1 ^ 2 + c.2.2 ^ 2) * c.1,
        (1 - α) * c.2.1 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * c.2.1,
        (1 - α) * c.2.2 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) * c.2.2 )

/-- `smearN n α` applied to `nonAbelianSlice L` equals `nonAbelianField L r_n a_n b_n`. -/
theorem smearN_nonAbelianSlice {L : ℕ} [NeZero L] (n : ℕ) (α : ℝ) :
    smearN n α (linkField (nonAbelianSlice L)) =
      nonAbelianField L (smearCoeff L α n).1 (smearCoeff L α n).2.1 (smearCoeff L α n).2.2 := by
  induction n with
  | zero => exact linkField_nonAbelianSlice L
  | succ n ih =>
      unfold smearN at *
      rw [Function.iterate_succ_apply', ih, smearStep_nonAbelianField]
      rfl

/-- Induction invariant on `(r_n, a_n, b_n)` for every `n : ℕ` and every `α ∈ [0, 1]`. -/
lemma smearCoeff_invariant {L : ℕ} [NeZero L] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    let c := smearCoeff L α n
    0 < c.1 ∧ c.1 ≤ 1 ∧ 0 < c.2.1 ∧ 0 < c.2.2 ∧
      c.2.2 ≤ c.2.1 * Real.tan (Real.pi / (4 * L)) ∧
      c.2.1 ^ 2 + c.2.2 ^ 2 ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hθ_pos : 0 < Real.pi / (4 * (L : ℝ)) := by positivity
  have hθ_le : Real.pi / (4 * (L : ℝ)) ≤ Real.pi / 4 := by
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hθ_lt : Real.pi / (4 * (L : ℝ)) < Real.pi / 2 := by linarith [Real.pi_pos]
  have htan_le_one : Real.tan (Real.pi / (4 * (L : ℝ))) ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], hθ_lt⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hθ_le
  induction n with
  | zero =>
      dsimp only [smearCoeff]
      have hcos_pos : 0 < Real.cos (Real.pi / (4 * (L : ℝ))) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
      have hsin_pos : 0 < Real.sin (Real.pi / (4 * (L : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      refine ⟨by norm_num, le_rfl, hcos_pos, hsin_pos, ?_, ?_⟩
      · rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_pos.ne']
      · rw [Real.cos_sq_add_sin_sq]
  | succ n ih =>
      rcases ih with ⟨hr0, hr1, ha0, hb0, hba_tan, hnorm⟩
      set c := smearCoeff L α n
      have hba : c.2.2 ≤ c.2.1 := by
        calc c.2.2 ≤ c.2.1 * Real.tan (Real.pi / (4 * (L : ℝ))) := hba_tan
          _ ≤ c.2.1 * 1 := mul_le_mul_of_nonneg_left htan_le_one ha0.le
          _ = c.2.1 := mul_one _
      have hab_sq : c.2.2 ^ 2 ≤ c.2.1 ^ 2 := by nlinarith
      have hα0 : 0 ≤ α := hα.1
      have hα1 : α ≤ 1 := hα.2
      have hcr_pos : 0 < (1 - α) + α * (c.2.1 ^ 2 + c.2.2 ^ 2) := by
        by_cases h0 : α = 0
        · rw [h0]; norm_num
        · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
          nlinarith
      have hcr_le : (1 - α) + α * (c.2.1 ^ 2 + c.2.2 ^ 2) ≤ 1 := by nlinarith
      have hca_pos : 0 < (1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) := by
        by_cases h0 : α = 0
        · rw [h0]; norm_num
        · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
          nlinarith
      have hr_sq_pos : 0 < c.1 ^ 2 := pow_pos hr0 2
      have hr_sq_le : c.1 ^ 2 ≤ 1 := by nlinarith
      have hca_le : (1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) ≤ 1 := by nlinarith
      have hcb_pos : 0 < (1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) := by
        by_cases h0 : α = 0
        · rw [h0]; norm_num
        · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
          nlinarith
      have hcb_le_ca : (1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) ≤
          (1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) := by nlinarith
      dsimp only [smearCoeff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : (1 - α) * c.1 + α * (c.2.1 ^ 2 + c.2.2 ^ 2) * c.1 =
            ((1 - α) + α * (c.2.1 ^ 2 + c.2.2 ^ 2)) * c.1 := by ring
        rw [this]; exact mul_pos hcr_pos hr0
      · have : (1 - α) * c.1 + α * (c.2.1 ^ 2 + c.2.2 ^ 2) * c.1 =
            ((1 - α) + α * (c.2.1 ^ 2 + c.2.2 ^ 2)) * c.1 := by ring
        rw [this]; nlinarith
      · have : (1 - α) * c.2.1 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * c.2.1 =
            ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2)) * c.2.1 := by ring
        rw [this]; exact mul_pos hca_pos ha0
      · have : (1 - α) * c.2.2 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) * c.2.2 =
            ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2)) * c.2.2 := by ring
        rw [this]; exact mul_pos hcb_pos hb0
      · have ha' : (1 - α) * c.2.1 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * c.2.1 =
            ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2)) * c.2.1 := by ring
        have hb' : (1 - α) * c.2.2 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) * c.2.2 =
            ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2)) * c.2.2 := by ring
        rw [ha', hb']
        calc ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2)) * c.2.2
            ≤ ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2)) * c.2.2 :=
              mul_le_mul_of_nonneg_right hcb_le_ca hb0.le
          _ ≤ ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2)) *
                (c.2.1 * Real.tan (Real.pi / (4 * (L : ℝ)))) :=
              mul_le_mul_of_nonneg_left hba_tan hca_pos.le
          _ = ((1 - α) + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2)) * c.2.1 *
                Real.tan (Real.pi / (4 * (L : ℝ))) := by ring
      · have ha_le : (1 - α) * c.2.1 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * c.2.1 ≤ c.2.1 := by
          nlinarith
        have hb_le : (1 - α) * c.2.2 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) * c.2.2 ≤ c.2.2 := by
          nlinarith
        have ha_nn : 0 ≤ (1 - α) * c.2.1 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) * c.2.1 := by
          nlinarith
        have hb_nn : 0 ≤ (1 - α) * c.2.2 + (α / 2) * (c.1 ^ 2 + c.2.1 ^ 2 - c.2.2 ^ 2) * c.2.2 := by
          nlinarith
        nlinarith

-- Line products of `nonAbelianField`:

private lemma lineProd_nonAbelianField_dir1 {L : ℕ} [NeZero L] (r a b : ℝ) (u v : Fin L) :
    lineProd 1 u v (nonAbelianField L r a b) = (matX a b) ^ L := by
  unfold lineProd
  have : ((List.range L).map fun k => nonAbelianField L r a b (lineEdge 1 k u v)) =
      (List.range L).map fun _ => matX a b := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

private lemma lineProd_nonAbelianField_dir2 {L : ℕ} [NeZero L] (r a b : ℝ) (u v : Fin L) :
    lineProd 2 u v (nonAbelianField L r a b) = (matY a b) ^ L := by
  unfold lineProd
  have : ((List.range L).map fun k => nonAbelianField L r a b (lineEdge 2 k u v)) =
      (List.range L).map fun _ => matY a b := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

private lemma lineAt_nonAbelianField_dir1 {L : ℕ} [NeZero L] (r a b : ℝ)
    (x : Fin L × Fin L × Fin L) :
    lineAt 1 x (nonAbelianField L r a b) = (matX a b) ^ L := by
  unfold lineAt lineProdOff
  have : ((List.range L).map fun k => nonAbelianField L r a b
      (lineEdge 1 ((coord x 1).val + k) (transU 1 x) (transV 1 x))) =
      (List.range L).map fun _ => matX a b := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

private lemma lineAt_nonAbelianField_dir2 {L : ℕ} [NeZero L] (r a b : ℝ)
    (x : Fin L × Fin L × Fin L) :
    lineAt 2 x (nonAbelianField L r a b) = (matY a b) ^ L := by
  unfold lineAt lineProdOff
  have : ((List.range L).map fun k => nonAbelianField L r a b
      (lineEdge 2 ((coord x 2).val + k) (transU 2 x) (transV 2 x))) =
      (List.range L).map fun _ => matY a b := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

/-- Exact polar formula for `toronDefect 0 (zeroModeFull n α (nonAbelianSlice L))`:
    whenever `(matX a b)^L = matX A B` and `(matY a b)^L = matY A B`,
    `Z_1 = Z_2 = A²`, `Y_0 = A⁴ = Z_1 Z_2`, and `toronDefect 0 = -(A² (1 - A²))²`. -/
lemma toronDefect_nonAbelianSlice_eq {L : ℕ} [NeZero L] (n : ℕ) (α ρ φ : ℝ)
    (ha : (smearCoeff L α n).2.1 = ρ * Real.cos φ)
    (hb : (smearCoeff L α n).2.2 = ρ * Real.sin φ) :
    toronDefect 0 (zeroModeFull n α (nonAbelianSlice L)) =
      -(((ρ ^ L * Real.cos (L * φ)) ^ 2 * (1 - (ρ ^ L * Real.cos (L * φ)) ^ 2)) ^ 2) := by
  set A : ℝ := ρ ^ L * Real.cos (L * φ)
  set B : ℝ := ρ ^ L * Real.sin (L * φ)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hsm := smearN_nonAbelianSlice (L := L) n α
  have hXpow : (matX (smearCoeff L α n).2.1 (smearCoeff L α n).2.2) ^ L = matX A B := by
    rw [ha, hb]; exact matX_polar_pow ρ φ L
  have hYpow : (matY (smearCoeff L α n).2.1 (smearCoeff L α n).2.2) ^ L = matY A B := by
    rw [ha, hb]; exact matY_polar_pow ρ φ L
  have hZ1 : zeroModeZ n α (nonAbelianSlice L) 1 = A ^ 2 := by
    unfold zeroModeZ lineVal
    simp only [hsm, lineProd_nonAbelianField_dir1, hXpow, halfRe_matX, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hZ2 : zeroModeZ n α (nonAbelianSlice L) 2 = A ^ 2 := by
    unfold zeroModeZ lineVal
    simp only [hsm, lineProd_nonAbelianField_dir2, hYpow, halfRe_matY, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  have hY0 : zeroModeY n α (nonAbelianSlice L) 0 = A ^ 4 := by
    unfold zeroModeY crossVal
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h02 : (0 : Fin 3) + 2 = 2 := by decide
    rw [h01, h02]
    simp only [hsm, lineAt_nonAbelianField_dir1, lineAt_nonAbelianField_dir2,
      hXpow, hYpow, halfRe_matX, halfRe_matY, halfRe_matX_mul_matY, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  unfold toronDefect zeroModeFull
  dsimp only
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h02 : (0 : Fin 3) + 2 = 2 := by decide
  rw [h01, h02, hZ1, hZ2, hY0]
  ring

/-- **Exact `n = 0` violation for EVERY `L ≥ 1` and EVERY `α : ℝ`:**
    `toronDefect 0 (zeroModeFull 0 α (nonAbelianSlice L)) = -(1 / 16)`. -/
theorem toronDefect_nonAbelianSlice_n0 {L : ℕ} [NeZero L] (α : ℝ) :
    toronDefect 0 (zeroModeFull 0 α (nonAbelianSlice L)) = -(1 / 16 : ℝ) := by
  have h := toronDefect_nonAbelianSlice_eq (L := L) 0 α 1 (Real.pi / (4 * L))
    (by simp [smearCoeff]) (by simp [smearCoeff])
  rw [h, one_pow, one_mul]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have harg : (L : ℝ) * (Real.pi / (4 * (L : ℝ))) = Real.pi / 4 := by field_simp
  rw [harg, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Strict violation for ALL `L ≥ 1`, ALL `n : ℕ`, and ALL `α ∈ [0, 1]`:**
    `toronDefect 0 (zeroModeFull n α (nonAbelianSlice L)) < 0`. -/
theorem toronDefect_nonAbelianSlice_neg {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    toronDefect 0 (zeroModeFull n α (nonAbelianSlice L)) < 0 := by
  obtain ⟨_, _, ha0, hb0, hba_tan, hnorm⟩ := smearCoeff_invariant (L := L) hα n
  set a : ℝ := (smearCoeff L α n).2.1
  set b : ℝ := (smearCoeff L α n).2.2
  set ρ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  set φ : ℝ := Real.arctan (b / a)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρ_sq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_le_one : ρ ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hnorm
  have h1ba : 0 < 1 + (b / a) ^ 2 := by positivity
  have hsqrt_ba : Real.sqrt (1 + (b / a) ^ 2) = ρ / a := by
    rw [eq_div_iff ha0.ne']
    have hsq : (Real.sqrt (1 + (b / a) ^ 2) * a) ^ 2 = ρ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ba.le, hρ_sq]
      field_simp [ha0.ne']
    have hnn1 : 0 ≤ Real.sqrt (1 + (b / a) ^ 2) * a := by positivity
    nlinarith [hρ_pos]
  have ha_eq : a = ρ * Real.cos φ := by
    rw [Real.cos_arctan, hsqrt_ba]
    field_simp [ha0.ne', hρ_pos.ne']
  have hb_eq : b = ρ * Real.sin φ := by
    rw [Real.sin_arctan, hsqrt_ba]
    field_simp [ha0.ne', hρ_pos.ne']
  rw [toronDefect_nonAbelianSlice_eq (L := L) n α ρ φ ha_eq hb_eq]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hθ_pos : 0 < Real.pi / (4 * (L : ℝ)) := by positivity
  have hθ_le : Real.pi / (4 * (L : ℝ)) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hφ_pos : 0 < φ := by
    change 0 < Real.arctan (b / a)
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hb0 ha0)
  have hφ_le : φ ≤ Real.pi / (4 * (L : ℝ)) := by
    have hba_div : b / a ≤ Real.tan (Real.pi / (4 * (L : ℝ))) :=
      (div_le_iff₀ ha0).mpr (by linarith)
    have hmem : Real.pi / (4 * (L : ℝ)) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc φ = Real.arctan (b / a) := rfl
      _ ≤ Real.arctan (Real.tan (Real.pi / (4 * (L : ℝ)))) := Real.arctan_mono hba_div
      _ = Real.pi / (4 * (L : ℝ)) := Real.arctan_tan hmem.1 hmem.2
  have hLφ_pos : 0 < (L : ℝ) * φ := mul_pos hL_pos hφ_pos
  have hLφ_le : (L : ℝ) * φ ≤ Real.pi / 4 := by
    calc (L : ℝ) * φ ≤ (L : ℝ) * (Real.pi / (4 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hφ_le hL_pos.le
      _ = Real.pi / 4 := by field_simp [hL_pos.ne']
  have hA_pos : 0 < ρ ^ L * Real.cos ((L : ℝ) * φ) :=
    mul_pos (pow_pos hρ_pos L)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hB_pos : 0 < ρ ^ L * Real.sin ((L : ℝ) * φ) :=
    mul_pos (pow_pos hρ_pos L)
      (Real.sin_pos_of_pos_of_lt_pi hLφ_pos (by linarith [Real.pi_pos]))
  have hAB_le : (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2 + (ρ ^ L * Real.sin ((L : ℝ) * φ)) ^ 2 ≤ 1 := by
    have heq : (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2 + (ρ ^ L * Real.sin ((L : ℝ) * φ)) ^ 2 =
        (ρ ^ L) ^ 2 * (Real.cos ((L : ℝ) * φ) ^ 2 + Real.sin ((L : ℝ) * φ) ^ 2) := by ring
    rw [heq, Real.cos_sq_add_sin_sq, mul_one]
    have hρL_le : ρ ^ L ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le_one
    nlinarith [pow_nonneg hρ_pos.le L]
  have hA2_pos : 0 < (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2 := pow_pos hA_pos 2
  have hA2_lt1 : (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2 < 1 := by nlinarith
  have hprod_pos : 0 < (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2 *
      (1 - (ρ ^ L * Real.cos ((L : ℝ) * φ)) ^ 2) :=
    mul_pos hA2_pos (sub_pos.mpr hA2_lt1)
  linarith [pow_pos hprod_pos 2]

theorem nonAbelianSlice_not_mem_toronVariety {L : ℕ} [NeZero L]
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    zeroModeFull n α (nonAbelianSlice L) ∉ toronVariety := by
  intro hmem
  have h0 := hmem 0
  linarith [toronDefect_nonAbelianSlice_neg (L := L) n hα]

/-! ### 2D: Exact Measure-Theoretic Non-Domination of the Wilson Pushforward -/

/-- **Strictly Positive Off-Variety Mass of the Wilson Ground-State Pushforward:**
    For every `L ≥ 1`, every coupling `β : ℝ`, every `PrincipalEigenpair E`, every smearing
    depth `n : ℕ`, and every `α ∈ [0, 1]`, the pushforward of `groundStateMeasure E` along
    `zeroModeFull n α` assigns strictly positive mass to `toronVarietyᶜ`. -/
theorem wilson_pushforward_off_toron_pos {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    0 < Measure.map (zeroModeFull n α) (groundStateMeasure E) toronVarietyᶜ := by
  have hopen_c : IsOpen toronVarietyᶜ := isClosed_toronVariety.isOpen_compl
  rw [Measure.map_apply (measurable_zeroModeFull n α) hopen_c.measurableSet]
  set U_open : Set (SpatialConfig (spatialTorus3D L)) := zeroModeFull n α ⁻¹' toronVarietyᶜ
  have hU_open : IsOpen U_open := hopen_c.preimage (continuous_zeroModeFull n α)
  have hU_ne : U_open.Nonempty := ⟨nonAbelianSlice L, nonAbelianSlice_not_mem_toronVariety n hα⟩
  have hHaar_pos : 0 < sliceHaar (spatialTorus3D L) U_open :=
    hU_open.measure_pos (sliceHaar (spatialTorus3D L)) hU_ne
  have hm_pos : 0 < ENNReal.ofReal (E.m_ψ ^ 2) :=
    ENNReal.ofReal_pos.mpr (pow_pos E.m_ψ_pos 2)
  have hge : ENNReal.ofReal (E.m_ψ ^ 2) * sliceHaar (spatialTorus3D L) U_open ≤
      groundStateMeasure E U_open := by
    rw [groundStateMeasure, withDensity_apply _ hU_open.measurableSet]
    calc ENNReal.ofReal (E.m_ψ ^ 2) * sliceHaar (spatialTorus3D L) U_open
        = ∫⁻ _U in U_open, ENNReal.ofReal (E.m_ψ ^ 2) ∂(sliceHaar (spatialTorus3D L)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ U in U_open, ENNReal.ofReal ((E.ψ0 U) ^ 2) ∂(sliceHaar (spatialTorus3D L)) :=
          lintegral_mono fun U =>
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ E.m_ψ_pos.le (E.ψ0_lower U) 2)
  exact lt_of_lt_of_le (ENNReal.mul_pos hm_pos.ne' hHaar_pos.ne') hge

/-- **Exact Measure-Theoretic Non-Domination by Any Toron-Supported Reference Measure:**
    For every `L ≥ 1`, `β : ℝ`, `E : PrincipalEigenpair (spatialTorus3D L) β`, `n : ℕ`,
    `α ∈ [0, 1]`, EVERY measure `ν_ref` supported on `toronVariety` (`ν_ref toronVarietyᶜ = 0`),
    and EVERY `c_hi : ℝ`:
    `¬ (Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤ ENNReal.ofReal c_hi • ν_ref)`. -/
theorem wilson_pushforward_not_dominated_by_toron_ref {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ν_ref : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (hsupp : ν_ref toronVarietyᶜ = 0) (c_hi : ℝ) :
    ¬ (Measure.map (zeroModeFull n α) (groundStateMeasure E) ≤ ENNReal.ofReal c_hi • ν_ref) := by
  intro hle
  have hpos := wilson_pushforward_off_toron_pos E n hα
  have h0 : Measure.map (zeroModeFull n α) (groundStateMeasure E) toronVarietyᶜ ≤ 0 := by
    calc Measure.map (zeroModeFull n α) (groundStateMeasure E) toronVarietyᶜ
        ≤ (ENNReal.ofReal c_hi • ν_ref) toronVarietyᶜ := hle toronVarietyᶜ
      _ = ENNReal.ofReal c_hi * ν_ref toronVarietyᶜ := rfl
      _ = 0 := by rw [hsupp, mul_zero]
  exact not_lt_of_ge h0 hpos

end NonAbelianNonDomination

-- ============================================================================
-- Section 3: Minimal Repairs & Explicit Remaining Two-Time Obligation
-- ============================================================================

section MinimalRepairs

variable {L : ℕ} [NeZero L] {β : ℝ}

/-! ### 3A: Repair A — Transverse Thickening on `(Fin 3 → ℝ) × (Fin 3 → ℝ)` -/

/-- **Repair A (Transverse Thickening) wired into `zeroModeH2_of_dirichlet_change_of_measure`:**
    A transverse reference can address the support obstruction if its one-time and two-time
    comparisons hold. For any Wilson coordinate law giving the exact toron variety zero mass,
    a reference that gives positive mass to both the variety and its complement fails the
    all-observable comparison: the off-toron indicator is Wilson-almost everywhere constant,
    with zero Wilson Dirichlet energy and positive reference variance.
    The conditional theorem uses a reference Dirichlet gap `(1 - θ_thick) * probVar ν_thick g ≤
    E_thick g`, the one-time upper bound `ν ≤ c_hi1 • ν_thick`, AND the two-time lower comparison
    `c_lo2 * E_thick g ≤ coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g`. -/
theorem zeroModeH2_of_thickened_reference
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    (ν_thick : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ))) [IsProbabilityMeasure ν_thick]
    {τ a θ_thick c_hi1 c_lo2 : ℝ}
    (hθ_thick : θ_thick < 1) (hc_hi1 : 0 < c_hi1) (hc_lo2 : 0 < c_lo2)
    (E_thick : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ)
    (hGap_thick : ∀ g, (1 - θ_thick) * probVar ν_thick g ≤ E_thick g)
    (hMarg : Measure.map (zeroModeCoordFull L n α).toFun (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_thick)
    (hDir : ∀ g, c_lo2 * E_thick g ≤
      coarseDirichlet2M E (zeroModeCoordFull L n α) ⌈τ / a⌉₊ g) :
    ZeroModeH2 E (zeroModeCoordFull L n α) τ a (1 - (c_lo2 / c_hi1) * (1 - θ_thick)) ∧
      1 - (c_lo2 / c_hi1) * (1 - θ_thick) < 1 :=
  zeroModeH2_of_dirichlet_change_of_measure E (zeroModeCoordFull L n α) ν_thick
    hθ_thick hc_hi1 hc_lo2 E_thick hGap_thick hMarg hDir

/-- Bounded measurable indicator of `toronVarietyᶜ` in `(Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def offToronIndicator : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun := toronVarietyᶜ.indicator (fun _ => (1 : ℝ))
  measurable' := measurable_const.indicator isClosed_toronVariety.isOpen_compl.measurableSet
  bounded' := ⟨1, fun p => by
    by_cases hp : p ∈ toronVarietyᶜ
    · simp [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp]⟩

/-- **A Pure Toron-Model Gap Alone Does Not Gap a Transversely Thickened Reference:**
    For any convex thickening `ν_thick = (1 - η) • ν_toron + η • ν_trans` (`η ∈ (0, 1)`) of a
    toron-supported probability measure `ν_toron` (`ν_toron toronVarietyᶜ = 0`) with a transverse
    probability measure `ν_trans` (`ν_trans toronVariety = 0`), the off-variety indicator
    `offToronIndicator` has strictly positive variance `η * (1 - η) > 0` under `ν_thick` and
    zero variance under `ν_toron`. Consequently, any pure toron-only Dirichlet form `E_toron`
    that vanishes on `offToronIndicator` (since `offToronIndicator = 0` on `toronVariety`) fails
    `(1 - θ_thick) * probVar ν_thick g ≤ E_toron g` for every `θ_thick < 1`. -/
theorem toron_gap_alone_does_not_give_thickened_gap
    (ν_toron ν_trans : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    [IsProbabilityMeasure ν_toron] [IsProbabilityMeasure ν_trans]
    (hsupp_toron : ν_toron toronVarietyᶜ = 0)
    (hsupp_trans : ν_trans toronVariety = 0)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (E_toron : BoundedMeasurableObs ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ)
    (hE_zero : E_toron offToronIndicator = 0) :
    let ν_thick := ENNReal.ofReal (1 - η) • ν_toron + ENNReal.ofReal η • ν_trans
    probVar ν_toron offToronIndicator = 0 ∧
      probVar ν_thick offToronIndicator = η * (1 - η) ∧
      ∀ θ_thick : ℝ, θ_thick < 1 →
        ¬ (∀ g, (1 - θ_thick) * probVar ν_thick g ≤ E_toron g) := by
  intro ν_thick
  have hmc : MeasurableSet toronVarietyᶜ := isClosed_toronVariety.isOpen_compl.measurableSet
  have hm : MeasurableSet toronVariety := isClosed_toronVariety.measurableSet
  have hμ_toron_c : ν_toron.real toronVarietyᶜ = 0 := by
    simp [Measure.real_def, hsupp_toron]
  have hμ_trans_c : ν_trans.real toronVarietyᶜ = 1 := by
    have huniv : ν_trans toronVarietyᶜ = 1 := by
      rw [measure_compl hm (measure_ne_top ν_trans _), hsupp_trans, measure_univ, tsub_zero]
    simp [Measure.real_def, huniv]
  have hμ_thick_c : ν_thick.real toronVarietyᶜ = η := by
    change ((ENNReal.ofReal (1 - η) • ν_toron + ENNReal.ofReal η • ν_trans) toronVarietyᶜ).toReal = η
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hsupp_toron, mul_zero, zero_add]
    have huniv : ν_trans toronVarietyᶜ = 1 := by
      rw [measure_compl hm (measure_ne_top ν_trans _), hsupp_trans, measure_univ, tsub_zero]
    rw [huniv, mul_one, ENNReal.toReal_ofReal hη0.le]
  have hμ_thick_t : ν_thick.real toronVariety = 1 - η := by
    change ((ENNReal.ofReal (1 - η) • ν_toron + ENNReal.ofReal η • ν_trans) toronVariety).toReal = 1 - η
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hsupp_trans, mul_zero, add_zero]
    have huniv : ν_toron toronVariety = 1 := by
      have := measure_compl hmc (measure_ne_top ν_toron _)
      rw [compl_compl, hsupp_toron, measure_univ, tsub_zero] at this
      exact this
    rw [huniv, mul_one, ENNReal.toReal_ofReal (by linarith)]
  haveI : IsProbabilityMeasure ν_thick := by
    constructor
    change (ENNReal.ofReal (1 - η) • ν_toron + ENNReal.ofReal η • ν_trans) Set.univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hη0.le]
    norm_num
  have hInt_toron : ∫ p, offToronIndicator p ∂ν_toron = 0 := by
    change ∫ p, toronVarietyᶜ.indicator (fun _ => (1 : ℝ)) p ∂ν_toron = 0
    rw [integral_indicator_const _ hmc, smul_eq_mul, mul_one, hμ_toron_c]
  have hVar_toron : probVar ν_toron offToronIndicator = 0 := by
    unfold probVar
    rw [hInt_toron]
    have hae_nmem : ∀ᵐ p ∂ν_toron, p ∉ toronVarietyᶜ := by
      rw [ae_iff]
      convert hsupp_toron using 2
      ext p; simp
    have hae : (fun p => (offToronIndicator p - 0) ^ 2) =ᵐ[ν_toron] (fun _ => (0 : ℝ)) := by
      filter_upwards [hae_nmem] with p hp
      change (toronVarietyᶜ.indicator (fun _ => (1 : ℝ)) p - 0) ^ 2 = 0
      rw [Set.indicator_of_notMem hp]; ring
    rw [integral_congr_ae hae, integral_zero]
  have hInt_thick : ∫ p, offToronIndicator p ∂ν_thick = η := by
    change ∫ p, toronVarietyᶜ.indicator (fun _ => (1 : ℝ)) p ∂ν_thick = η
    rw [integral_indicator_const _ hmc, smul_eq_mul, mul_one, hμ_thick_c]
  have hVar_thick : probVar ν_thick offToronIndicator = η * (1 - η) := by
    unfold probVar
    rw [hInt_thick]
    have hsplit : (fun p => (offToronIndicator p - η) ^ 2) =
        fun p => toronVarietyᶜ.indicator (fun _ => (1 - η) ^ 2) p +
          toronVariety.indicator (fun _ => η ^ 2) p := by
      funext p
      by_cases hp : p ∈ toronVarietyᶜ
      · have hnt : p ∉ toronVariety := hp
        change (toronVarietyᶜ.indicator (fun _ => (1 : ℝ)) p - η) ^ 2 = _
        simp [Set.indicator_of_mem hp, Set.indicator_of_notMem hnt]
      · have ht : p ∈ toronVariety := not_not.mp hp
        change (toronVarietyᶜ.indicator (fun _ => (1 : ℝ)) p - η) ^ 2 = _
        simp [Set.indicator_of_notMem hp, Set.indicator_of_mem ht]
    rw [hsplit,
      integral_add ((integrable_const ((1 - η) ^ 2)).indicator hmc)
        ((integrable_const (η ^ 2)).indicator hm),
      integral_indicator_const _ hmc, integral_indicator_const _ hm,
      smul_eq_mul, smul_eq_mul, hμ_thick_c, hμ_thick_t]
    ring
  refine ⟨hVar_toron, hVar_thick, fun θ_thick hθ hgap => ?_⟩
  have h := hgap offToronIndicator
  rw [hVar_thick, hE_zero] at h
  have hpos : 0 < (1 - θ_thick) * (η * (1 - η)) :=
    mul_pos (sub_pos.mpr hθ) (mul_pos hη0 (sub_pos.mpr hη1))
  linarith

/-! ### 3B: Repair B — Common Projected Coordinate (`projectedCoord`, `zeroModeCoordZ`) -/

/-- **Repair B (Common Projected Coordinate):**
    Composing `zeroModeFull n α` with any measurable projection
    `π_proj : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → Ω_red` produces a valid gauge-invariant,
    centre-even `ZeroModeCoord L Ω_red`. -/
def projectedCoord (L : ℕ) [NeZero L] (n : ℕ) (α : ℝ)
    {Ω_red : Type} [MeasurableSpace Ω_red]
    (π_proj : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → Ω_red) (hmeas : Measurable π_proj) :
    ZeroModeCoord L Ω_red where
  toFun U := π_proj (zeroModeFull n α U)
  measurable := hmeas.comp (measurable_zeroModeFull n α)
  gauge_inv g U := congrArg π_proj (zeroModeFull_gaugeInvariant n α g U)
  centre_even i c U := congrArg π_proj (zeroModeFull_centreEven n α i c U)

/-- Canonical 3D projection `(Z, Y) ↦ Z` onto `Fin 3 → ℝ`. -/
def zeroModeCoordZ (L : ℕ) [NeZero L] (n : ℕ) (α : ℝ) : ZeroModeCoord L (Fin 3 → ℝ) :=
  projectedCoord L n α Prod.fst measurable_fst

lemma zeroModeCoordZ_toFun (L : ℕ) [NeZero L] (n : ℕ) (α : ℝ) :
    (zeroModeCoordZ L n α).toFun = zeroModeZ (L := L) n α := rfl

/-- **Repair B wired into `zeroModeH2_of_dirichlet_change_of_measure`:**
    On any reduced target space `Ω_red` via `projectedCoord L n α π_proj hmeas` (for instance
    `zeroModeCoordZ` on `Fin 3 → ℝ`), a reference probability measure `ν_ref` on `Ω_red` with
    Dirichlet gap `E_ref`, one-time marginal upper bound, and two-time Dirichlet lower comparison
    `c_lo2 * E_ref g ≤ coarseDirichlet2M E (projectedCoord L n α π_proj hmeas) ⌈τ / a⌉₊ g`
    yields strict `ZeroModeH2` contraction on the projected coordinate. -/
theorem zeroModeH2_of_projected_change_of_measure
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {Ω_red : Type} [MeasurableSpace Ω_red]
    (π_proj : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → Ω_red) (hmeas : Measurable π_proj)
    (ν_ref : Measure Ω_red) [IsProbabilityMeasure ν_ref]
    {τ a θ_ref c_hi1 c_lo2 : ℝ}
    (hθ_ref : θ_ref < 1) (hc_hi1 : 0 < c_hi1) (hc_lo2 : 0 < c_lo2)
    (E_ref : BoundedMeasurableObs Ω_red → ℝ)
    (hGap_ref : ∀ g, (1 - θ_ref) * probVar ν_ref g ≤ E_ref g)
    (hMarg : Measure.map (projectedCoord L n α π_proj hmeas).toFun (groundStateMeasure E) ≤
      ENNReal.ofReal c_hi1 • ν_ref)
    (hDir : ∀ g, c_lo2 * E_ref g ≤
      coarseDirichlet2M E (projectedCoord L n α π_proj hmeas) ⌈τ / a⌉₊ g) :
    ZeroModeH2 E (projectedCoord L n α π_proj hmeas) τ a
        (1 - (c_lo2 / c_hi1) * (1 - θ_ref)) ∧
      1 - (c_lo2 / c_hi1) * (1 - θ_ref) < 1 :=
  zeroModeH2_of_dirichlet_change_of_measure E (projectedCoord L n α π_proj hmeas) ν_ref
    hθ_ref hc_hi1 hc_lo2 E_ref hGap_ref hMarg hDir

end MinimalRepairs

end

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms isClosed_toronVariety
#print axioms toronDefect_zero_on_abelianToron
#print axioms smearN_nonAbelianSlice
#print axioms toronDefect_nonAbelianSlice_n0
#print axioms toronDefect_nonAbelianSlice_neg
#print axioms wilson_pushforward_off_toron_pos
#print axioms wilson_pushforward_not_dominated_by_toron_ref
#print axioms zeroModeH2_of_thickened_reference
#print axioms toron_gap_alone_does_not_give_thickened_gap
#print axioms zeroModeH2_of_projected_change_of_measure

end MathIR.YM.R2ZeroModeH2ToronNonDominationBridge
