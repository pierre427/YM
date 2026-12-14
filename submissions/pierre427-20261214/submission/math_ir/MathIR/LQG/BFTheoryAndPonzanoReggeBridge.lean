/-
  MathIR/LQG/BFTheoryAndPonzanoReggeBridge.lean
  ---------------------------------------------
  Exact `SU(2)` Spin-Foam Clebsch–Gordan Triangle Admissibility, Heat-Kernel
  Regularized `SU(2)` BF / 3D Quantum Gravity Face Weight, Finite-Complex Gauge-
  Invariant State Sum, and Exact Migdal–Witten Sphere (`g = 0`) & Torus (`g = 1`)
  Formulas (`Lean 4.32.0 | scope: exploratory_research`, Mathlib-backed, zero
  `sorry`, zero custom axioms).

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib, reusing verified
  `SU2Mat`, `su2Haar`, `su2WeylAvg`, `su2Char`, `SpatialSlice`, `sliceHaar`,
  `plaqHolonomy`, and `gaugeAct` from `MathIR.YM`):
    1. **Exact `SU(2)` Spin-`j` Characters on `SU2Mat` (`chiJ`) & Haar Orthonormality:**
       - `chebU n x` (Chebyshev polynomial of the second kind, `chebU n (cos θ) = su2Char n θ`)
         and `chiJ n g := chebU n (halfReTr g)` (`n = 2j ∈ ℕ`, irrep dimension `n + 1`).
       - Exact conjugation invariance (`chiJ_conj`), inversion invariance (`chiJ_inv`),
         identity value (`chiJ_one : chiJ n 1 = n + 1`), continuity (`continuous_chiJ`),
         and exact Haar orthonormality on `SU2Mat`:
         `su2Haar_integral_chiJ_mul : ∫ g, chiJ m g * chiJ n g ∂su2Haar = if m = n then 1 else 0`.
    2. **Exact Spin-Foam Clebsch–Gordan Triangle Admissibility Theorem:**
       - `SpinAdmissible n₁ n₂ n₃ : Prop := n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₁ + n₃ ∧ n₃ ≤ n₁ + n₂ ∧ Even (n₁ + n₂ + n₃)`.
       - Exact algebraic Clebsch–Gordan character product identity on `SU2Mat`:
         `chiJ_mul : chiJ n₁ g * chiJ n₂ g = ∑ k ∈ Finset.range (min n₁ n₂ + 1), chiJ (n₁ + n₂ - 2 * k) g`.
       - Exact Ponzano–Regge / spin-foam 3-valent intertwiner dimension theorem unconditionally
         on the real `SU(2)` Haar measure `su2Haar`:
         `su2Haar_integral_triple_character : ∫ g, chiJ n₁ g * chiJ n₂ g * chiJ n₃ g ∂su2Haar = if SpinAdmissible n₁ n₂ n₃ then 1 else 0`.
    3. **Regularized `SU(2)` BF / 3D Quantum Gravity Face Weight & Finite-Complex State Sum:**
       - Quadratic Casimir `su2Casimir n := n * (n + 2) / 4` (`= j (j + 1)` for `j = n / 2`)
         and heat-kernel-regularized Plancherel delta-function approximation
         `bfFaceWeight t N g := ∑ n ∈ Finset.range (N + 1), (n + 1) * exp (-t * su2Casimir n) * chiJ n g`.
       - Exact conjugation invariance (`bfFaceWeight_conj`), inversion invariance (`bfFaceWeight_inv`),
         continuity (`continuous_bfFaceWeight`), and exact Haar normalization
         `su2Haar_integral_bfFaceWeight : ∫ g, bfFaceWeight t N g ∂su2Haar = 1` for every `t : ℝ, N : ℕ`.
       - Finite-complex `SU(2)` BF partition function `bfPartitionFunction S t N` on any
         `SpatialSlice`, with exact gauge invariance of the integrand under `gaugeAct S g U`
         (`bfIntegrand_gauge_invariant`).
    4. **Exact Migdal–Witten 2D BF State-Sum Formulas & 3-Valent Spin-Foam Gluing:**
       - Exact genus `g = 0` (2-plaquette closed `S²` glued along a shared boundary edge):
         `migdalWitten_sphere_two_face : ∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g⁻¹ ∂su2Haar = ∑ n ∈ Finset.range (N + 1), (n + 1)^2 * exp (-(t₁ + t₂) * su2Casimir n)`
         (exact `(n + 1)^{2 - 2g} = (n + 1)^2` Euler-characteristic factor), plus strict
         positivity (`migdalWitten_sphere_two_face_pos`) and instantiation as
         `bfPartitionFunction sphereTwoFaceSlice t N` on a concrete 2-plaquette closed `S²`
         `SpatialSlice` (`bfPartitionFunction_sphereTwoFaceSlice`).
       - Exact 3-valent spin-foam face gluing identity (`bfFaceWeight_triple_gluing`):
         `∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g * bfFaceWeight t₃ N g ∂su2Haar`
         evaluates to the exact `SpinAdmissible`-filtered triple sum over `(n₁, n₂, n₃)`.
       - Exact genus `g = 1` 1-face torus (`torusOneFaceSlice`, commutator holonomy `[a, b] = a b a⁻¹ b⁻¹`):
         exact commutator Haar integral `su2Haar_integral_chiJ_one_commutator : ∫ a, ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / 2`
         via conjugation-averaging over the four quaternion units `{1, i, j, k} ⊂ SU(2)`
         (coset representatives of `Q₈ / {±1}`; not a group themselves), yielding the exact
         Migdal–Witten `g = 1` (`(n + 1)^{2 - 2g} = 1`) state-sum formula
         `bfPartitionFunction torusOneFaceSlice t 1 = 1 + exp (-t * su2Casimir 1)`.

  What this module does NOT establish (`what_it_does_not_establish`):
    - Does NOT prove distributional convergence of the unregularized Plancherel delta-function
      limit `N → ∞, t → 0⁺` or handle UV divergences of the unregularized 3D Ponzano–Regge
      state sum (e.g. Turaev–Viro quantum-group `SU_q(2)` regularization).
    - Does NOT construct explicit Wigner `6j` symbols or prove the Ponzano–Regge large-spin
      asymptotic formula relating `{6j}` to `cos(S_Regge + π/4)`.
    - Does NOT prove the general-`n` commutator character integral
      `∫ a, ∫ b, chiJ n (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / (n + 1)` for `n ≥ 2`
      (only `n = 0` and `n = 1` are proved here; general `n` requires constructing the
      `(n + 1)`-dimensional unitary irreps of `SU2Mat` and Schur orthogonality).
    - Does NOT formalize 4D Plebanski / EPRL-FK simplicity constraints or 4D spin-foam
      dynamics; strictly `scope: "exploratory_research"` with no claim about `src/mlx2/`.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.CanonicalTransferOperatorVacuum

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum

namespace MathIR.LQG.BFTheoryAndPonzanoRegge

noncomputable section

-- ============================================================================
-- Section 1: Chebyshev Polynomials of the Second Kind & SU(2) Characters `chiJ`
-- ============================================================================

/-- Chebyshev polynomial of the second kind `U_n(x)` on `ℝ`, defined via the
    standard 3-term recurrence `U_0(x) = 1`, `U_1(x) = 2x`,
    `U_{n+2}(x) = 2x U_{n+1}(x) - U_n(x)`. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

/-- Continuity of `chebU n` on `ℝ`. -/
theorem continuous_chebU : ∀ n : ℕ, Continuous (chebU n)
  | 0 => continuous_const
  | 1 => continuous_const.mul continuous_id
  | n + 2 =>
    ((continuous_const.mul continuous_id).mul (continuous_chebU (n + 1))).sub
      (continuous_chebU n)

/-- Exact identification `chebU n (cos θ) = su2Char n θ` with the verified Weyl
    character `SU2WeylCharacter.su2Char`. -/
theorem chebU_cos : ∀ (n : ℕ) (θ : ℝ), chebU n (Real.cos θ) = su2Char n θ
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, θ => by
    simp only [chebU, su2Char, chebU_cos (n + 1) θ, chebU_cos n θ]

/-- Value at `x = 1`: `chebU n 1 = n + 1` (dimension of spin-`n/2` irrep). -/
theorem chebU_one (n : ℕ) : chebU n 1 = (n : ℝ) + 1 := by
  have h := chebU_cos n 0
  rw [Real.cos_zero, su2Char_zero] at h
  exact h

/-- Spin-`j` irreducible character (`n = 2j ∈ ℕ`, irrep dimension `n + 1`) on the
    actual compact Lie group `SU2Mat`, defined as `χ_n(g) = U_n(½ Re Tr g)`. -/
def chiJ (n : ℕ) (g : SU2Mat) : ℝ :=
  chebU n (halfReTr g)

theorem continuous_chiJ (n : ℕ) : Continuous (chiJ n) :=
  (continuous_chebU n).comp continuous_halfReTr

theorem integrable_chiJ (n : ℕ) : Integrable (chiJ n) su2Haar :=
  (continuous_chiJ n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem chiJ_zero (g : SU2Mat) : chiJ 0 g = 1 := rfl

theorem chiJ_one_apply (g : SU2Mat) : chiJ 1 g = 2 * halfReTr g := rfl

/-- Value at the group identity `1 ∈ SU(2)`: `chiJ n 1 = n + 1`. -/
theorem chiJ_one (n : ℕ) : chiJ n 1 = (n : ℝ) + 1 := by
  unfold chiJ
  rw [halfReTr_one, chebU_one]

/-- Exact class-function (conjugation) invariance: `chiJ n (h * g * h⁻¹) = chiJ n g`. -/
theorem chiJ_conj (n : ℕ) (g h : SU2Mat) : chiJ n (h * g * h⁻¹) = chiJ n g := by
  unfold chiJ
  rw [halfReTr_conj]

/-- Exact inversion invariance (`SU(2)` representations are pseudoreal/self-dual):
    `chiJ n g⁻¹ = chiJ n g`. -/
theorem chiJ_inv (n : ℕ) (g : SU2Mat) : chiJ n g⁻¹ = chiJ n g := by
  unfold chiJ
  rw [halfReTr_inv]

/-- **Exact `SU(2)` Character Orthonormality on `SU2Mat` under `su2Haar`:**
    `∫ g, chiJ m g * chiJ n g ∂su2Haar = if m = n then 1 else 0`. -/
theorem su2Haar_integral_chiJ_mul (m n : ℕ) :
    ∫ g, chiJ m g * chiJ n g ∂su2Haar = if m = n then 1 else 0 := by
  have hcont : Continuous (fun x : ℝ => chebU m x * chebU n x) :=
    (continuous_chebU m).mul (continuous_chebU n)
  have hweyl := su2Haar_integral_halfReTr_eq_su2WeylAvg hcont
  change ∫ g, chebU m (halfReTr g) * chebU n (halfReTr g) ∂su2Haar = if m = n then 1 else 0
  rw [hweyl]
  have hfun : (fun θ => chebU m (Real.cos θ) * chebU n (Real.cos θ)) =
      fun θ => su2Char m θ * su2Char n θ := by
    funext θ
    rw [chebU_cos, chebU_cos]
  rw [hfun, su2Char_orthogonality]

/-- Corollary: `∫ g, chiJ n g ∂su2Haar = if n = 0 then 1 else 0`. -/
theorem su2Haar_integral_chiJ (n : ℕ) :
    ∫ g, chiJ n g ∂su2Haar = if n = 0 then 1 else 0 := by
  have h := su2Haar_integral_chiJ_mul n 0
  simpa [chiJ_zero] using h

-- ============================================================================
-- Section 2: Exact Spin-Foam Clebsch–Gordan Triangle Admissibility Theorem
-- ============================================================================

/-- Exact spin-foam / Wigner `3j` admissibility predicate for three half-integer
    spins represented as doubled natural numbers `n₁ = 2j₁, n₂ = 2j₂, n₃ = 2j₃ : ℕ`:
    the three triangle inequalities plus parity integrality `2 ∣ (n₁ + n₂ + n₃)`. -/
def SpinAdmissible (n₁ n₂ n₃ : ℕ) : Prop :=
  n₁ ≤ n₂ + n₃ ∧ n₂ ≤ n₁ + n₃ ∧ n₃ ≤ n₁ + n₂ ∧ Even (n₁ + n₂ + n₃)

instance decidable_spinAdmissible (n₁ n₂ n₃ : ℕ) : Decidable (SpinAdmissible n₁ n₂ n₃) := by
  unfold SpinAdmissible
  infer_instance

theorem spinAdmissible_zero_zero_zero : SpinAdmissible 0 0 0 := by
  refine ⟨by omega, by omega, by omega, ⟨0, rfl⟩⟩

theorem spinAdmissible_comm_12 (n₁ n₂ n₃ : ℕ) :
    SpinAdmissible n₁ n₂ n₃ ↔ SpinAdmissible n₂ n₁ n₃ := by
  unfold SpinAdmissible
  constructor <;> rintro ⟨h1, h2, h3, ⟨r, hr⟩⟩ <;>
    exact ⟨by omega, by omega, by omega, ⟨r, by omega⟩⟩

theorem spinAdmissible_comm_23 (n₁ n₂ n₃ : ℕ) :
    SpinAdmissible n₁ n₂ n₃ ↔ SpinAdmissible n₁ n₃ n₂ := by
  unfold SpinAdmissible
  constructor <;> rintro ⟨h1, h2, h3, ⟨r, hr⟩⟩ <;>
    exact ⟨by omega, by omega, by omega, ⟨r, by omega⟩⟩

/-- Auxiliary Chebyshev product identity for `n₁ ≤ n₂` by 2-step induction on `n₁`. -/
private lemma chebU_mul_of_le (x : ℝ) :
    ∀ (n₁ n₂ : ℕ), n₁ ≤ n₂ →
      chebU n₁ x * chebU n₂ x = ∑ k ∈ Finset.range (n₁ + 1), chebU (n₁ + n₂ - 2 * k) x
  | 0, n₂, _ => by
    simp [chebU]
  | 1, 0, h => by omega
  | 1, m + 1, _ => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : 1 + (m + 1) - 2 * 0 = m + 2 := by omega
    have h2 : 1 + (m + 1) - 2 * 1 = m := by omega
    rw [h1, h2]
    simp only [chebU]
    ring
  | m + 2, n₂, hle => by
    have hm1 : m + 1 ≤ n₂ := by omega
    have hm0 : m ≤ n₂ := by omega
    have ih1 := chebU_mul_of_le x (m + 1) n₂ hm1
    have ih0 := chebU_mul_of_le x m n₂ hm0
    have hstep :
        chebU (m + 2) x * chebU n₂ x =
          2 * x * (chebU (m + 1) x * chebU n₂ x) - chebU m x * chebU n₂ x := by
      simp only [chebU]
      ring
    rw [hstep, ih1, ih0, Finset.mul_sum]
    have hterm :
        ∀ k ∈ Finset.range (m + 2),
          2 * x * chebU (m + 1 + n₂ - 2 * k) x =
            chebU (m + 2 + n₂ - 2 * k) x + chebU (m + n₂ - 2 * k) x := by
      intro k hk
      rw [Finset.mem_range] at hk
      set r : ℕ := m + n₂ - 2 * k
      have hr1 : m + 1 + n₂ - 2 * k = r + 1 := by omega
      have hr2 : m + 2 + n₂ - 2 * k = r + 2 := by omega
      rw [hr1, hr2]
      simp only [chebU]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun k => chebU (m + n₂ - 2 * k) x) (m + 1)]
    have htail : m + n₂ - 2 * (m + 1) = m + 2 + n₂ - 2 * (m + 2) := by omega
    rw [Finset.sum_range_succ (fun k => chebU (m + 2 + n₂ - 2 * k) x) (m + 2), ← htail]
    ring

/-- **Exact Algebraic Clebsch–Gordan Product Identity for Chebyshev Polynomials `U_n`:**
    For all `n₁ n₂ : ℕ` and `x : ℝ`,
    `chebU n₁ x * chebU n₂ x = ∑ k ∈ Finset.range (min n₁ n₂ + 1), chebU (n₁ + n₂ - 2 * k) x`. -/
theorem chebU_mul (n₁ n₂ : ℕ) (x : ℝ) :
    chebU n₁ x * chebU n₂ x = ∑ k ∈ Finset.range (min n₁ n₂ + 1), chebU (n₁ + n₂ - 2 * k) x := by
  rcases le_total n₁ n₂ with h | h
  · rw [min_eq_left h]
    exact chebU_mul_of_le x n₁ n₂ h
  · rw [min_eq_right h, mul_comm, add_comm n₁ n₂]
    exact chebU_mul_of_le x n₂ n₁ h

/-- **Exact Clebsch–Gordan Character Product Identity on `SU2Mat`:**
    `chiJ n₁ g * chiJ n₂ g = ∑ k ∈ Finset.range (min n₁ n₂ + 1), chiJ (n₁ + n₂ - 2 * k) g`. -/
theorem chiJ_mul (n₁ n₂ : ℕ) (g : SU2Mat) :
    chiJ n₁ g * chiJ n₂ g = ∑ k ∈ Finset.range (min n₁ n₂ + 1), chiJ (n₁ + n₂ - 2 * k) g :=
  chebU_mul n₁ n₂ (halfReTr g)

/-- **Exact Ponzano–Regge / Spin-Foam 3-Valent Intertwiner Dimension Theorem:**
    Unconditionally on the real `SU(2)` Haar probability measure `su2Haar`,
    `∫ g, chiJ n₁ g * chiJ n₂ g * chiJ n₃ g ∂su2Haar = if SpinAdmissible n₁ n₂ n₃ then 1 else 0`. -/
theorem su2Haar_integral_triple_character (n₁ n₂ n₃ : ℕ) :
    ∫ g, chiJ n₁ g * chiJ n₂ g * chiJ n₃ g ∂su2Haar =
      if SpinAdmissible n₁ n₂ n₃ then 1 else 0 := by
  have hexpand :
      (fun g => chiJ n₁ g * chiJ n₂ g * chiJ n₃ g) =
        fun g => ∑ k ∈ Finset.range (min n₁ n₂ + 1), chiJ (n₁ + n₂ - 2 * k) g * chiJ n₃ g := by
    funext g
    rw [chiJ_mul n₁ n₂ g, Finset.sum_mul]
  rw [hexpand]
  have hint : ∀ k ∈ Finset.range (min n₁ n₂ + 1),
      Integrable (fun g => chiJ (n₁ + n₂ - 2 * k) g * chiJ n₃ g) su2Haar := by
    intro k _
    exact ((continuous_chiJ (n₁ + n₂ - 2 * k)).mul (continuous_chiJ n₃)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint]
  have hterm :
      ∑ k ∈ Finset.range (min n₁ n₂ + 1), ∫ g, chiJ (n₁ + n₂ - 2 * k) g * chiJ n₃ g ∂su2Haar =
        ∑ k ∈ Finset.range (min n₁ n₂ + 1), if n₁ + n₂ - 2 * k = n₃ then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    exact su2Haar_integral_chiJ_mul (n₁ + n₂ - 2 * k) n₃
  rw [hterm]
  by_cases hadm : SpinAdmissible n₁ n₂ n₃
  · rw [if_pos hadm]
    rcases hadm with ⟨h1, h2, h3, ⟨r, hr⟩⟩
    let k₀ : ℕ := (n₁ + n₂ - n₃) / 2
    have hk₀_mem : k₀ ∈ Finset.range (min n₁ n₂ + 1) := by
      rw [Finset.mem_range]
      omega
    have hk₀_eq : n₁ + n₂ - 2 * k₀ = n₃ := by omega
    rw [Finset.sum_eq_single k₀]
    · exact if_pos hk₀_eq
    · intro k hk hne
      rw [Finset.mem_range] at hk
      refine if_neg ?_
      omega
    · intro hnot
      exact absurd hk₀_mem hnot
  · rw [if_neg hadm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    refine if_neg ?_
    intro heq
    apply hadm
    refine ⟨by omega, by omega, by omega, ⟨n₃ + k, by omega⟩⟩

-- ============================================================================
-- Section 3: Regularized SU(2) BF Face Weight & Finite-Complex State Sum
-- ============================================================================

/-- `SU(2)` quadratic Casimir eigenvalue `C₂(j) = j(j + 1) = n(n + 2) / 4` for `n = 2j`. -/
def su2Casimir (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 2) / 4

theorem su2Casimir_zero : su2Casimir 0 = 0 := by
  unfold su2Casimir; norm_num

theorem su2Casimir_nonneg (n : ℕ) : 0 ≤ su2Casimir n := by
  unfold su2Casimir; positivity

/-- Heat-kernel-regularized `SU(2)` Plancherel delta-function approximation
    (the 2D/3D BF theory face weight with cutoff `N` and heat-kernel time `t`):
    `w_{t,N}(g) = ∑_{n=0}^N (n + 1) exp(-t · n(n + 2)/4) χ_n(g)`. -/
def bfFaceWeight (t : ℝ) (N : ℕ) (g : SU2Mat) : ℝ :=
  ∑ n ∈ Finset.range (N + 1),
    ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) * ((n : ℝ) + 2) / 4)) * chiJ n g

theorem continuous_bfFaceWeight (t : ℝ) (N : ℕ) : Continuous (bfFaceWeight t N) := by
  unfold bfFaceWeight
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_chiJ n)

theorem integrable_bfFaceWeight (t : ℝ) (N : ℕ) : Integrable (bfFaceWeight t N) su2Haar :=
  (continuous_bfFaceWeight t N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Exact conjugation (class-function) invariance of `bfFaceWeight`:
    `bfFaceWeight t N (h * g * h⁻¹) = bfFaceWeight t N g`. -/
theorem bfFaceWeight_conj (t : ℝ) (N : ℕ) (g h : SU2Mat) :
    bfFaceWeight t N (h * g * h⁻¹) = bfFaceWeight t N g := by
  unfold bfFaceWeight
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [chiJ_conj]

/-- Exact inversion invariance of `bfFaceWeight`:
    `bfFaceWeight t N g⁻¹ = bfFaceWeight t N g`. -/
theorem bfFaceWeight_inv (t : ℝ) (N : ℕ) (g : SU2Mat) :
    bfFaceWeight t N g⁻¹ = bfFaceWeight t N g := by
  unfold bfFaceWeight
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [chiJ_inv]

/-- Exact Haar normalization of the BF face weight:
    `∫ g, bfFaceWeight t N g ∂su2Haar = 1` for every `t : ℝ` and `N : ℕ`. -/
theorem su2Haar_integral_bfFaceWeight (t : ℝ) (N : ℕ) :
    ∫ g, bfFaceWeight t N g ∂su2Haar = 1 := by
  unfold bfFaceWeight
  have hint : ∀ n ∈ Finset.range (N + 1),
      Integrable (fun g =>
        ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) * ((n : ℝ) + 2) / 4)) * chiJ n g) su2Haar := by
    intro n _
    exact (integrable_chiJ n).const_mul _
  rw [integral_finsetSum _ hint]
  have hterm :
      ∑ n ∈ Finset.range (N + 1),
        ∫ g, ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) * ((n : ℝ) + 2) / 4)) * chiJ n g ∂su2Haar =
      ∑ n ∈ Finset.range (N + 1),
        ((n : ℝ) + 1) * Real.exp (-t * ((n : ℝ) * ((n : ℝ) + 2) / 4)) *
          (if n = 0 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, su2Haar_integral_chiJ]
  rw [hterm, Finset.sum_eq_single 0]
  · norm_num
  · intro n _ hn
    simp [hn]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0

/-- Pointwise BF Boltzmann integrand on a finite oriented cell complex `SpatialSlice`:
    `∏_{p ∈ S.Plaq} bfFaceWeight t N (plaqHolonomy S U p)`. -/
def bfIntegrand (S : SpatialSlice) (t : ℝ) (N : ℕ) (U : SpatialConfig S) : ℝ :=
  ∏ p : S.Plaq, bfFaceWeight t N (plaqHolonomy S U p)

/-- Finite-complex `SU(2)` BF partition function:
    `Z_BF(S; t, N) = ∫ U, ∏_{p ∈ S.Plaq} bfFaceWeight t N (plaqHolonomy S U p) ∂(sliceHaar S)`. -/
def bfPartitionFunction (S : SpatialSlice) (t : ℝ) (N : ℕ) : ℝ :=
  ∫ U, ∏ p : S.Plaq, bfFaceWeight t N (plaqHolonomy S U p) ∂sliceHaar S

theorem continuous_bfIntegrand (S : SpatialSlice) (t : ℝ) (N : ℕ) :
    Continuous (bfIntegrand S t N) := by
  unfold bfIntegrand
  exact continuous_finsetProd Finset.univ fun p _ =>
    (continuous_bfFaceWeight t N).comp (continuous_plaqHolonomy S p)

/-- **Exact Gauge Invariance of the BF Partition-Function Integrand:**
    Under any spatial gauge transformation `g : GaugeGroup S`,
    `bfIntegrand S t N (gaugeAct S g U) = bfIntegrand S t N U`. -/
theorem bfIntegrand_gauge_invariant (S : SpatialSlice) (t : ℝ) (N : ℕ)
    (g : GaugeGroup S) (U : SpatialConfig S) :
    bfIntegrand S t N (gaugeAct S g U) = bfIntegrand S t N U := by
  unfold bfIntegrand
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold bfFaceWeight chiJ
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [halfReTr_plaqHolonomy_gauge_invariant]

-- ============================================================================
-- Section 4: Exact Migdal–Witten 2D BF Sphere (`g = 0`) & 3-Valent Gluing
-- ============================================================================

/-- **Exact Migdal–Witten Genus-`0` (`S²`) Two-Face Gluing State-Sum Formula:**
    Gluing two regularized BF faces along a shared boundary edge yields the exact
    Euler-characteristic weight `(n + 1)^{2 - 2g} = (n + 1)^2`:
    `∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g⁻¹ ∂su2Haar = ∑_{n=0}^N (n + 1)^2 exp(-(t₁ + t₂) C₂(n/2))`. -/
theorem migdalWitten_sphere_two_face (t₁ t₂ : ℝ) (N : ℕ) :
    ∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g⁻¹ ∂su2Haar =
      ∑ n ∈ Finset.range (N + 1),
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(t₁ + t₂) * ((n : ℝ) * ((n : ℝ) + 2) / 4)) := by
  have hinv : (fun g => bfFaceWeight t₁ N g * bfFaceWeight t₂ N g⁻¹) =
      fun g => ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (((m : ℝ) + 1) * Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
         (((n : ℝ) + 1) * Real.exp (-t₂ * ((n : ℝ) * ((n : ℝ) + 2) / 4)))) *
        (chiJ m g * chiJ n g) := by
    funext g
    rw [bfFaceWeight_inv]
    unfold bfFaceWeight
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hinv]
  have hint_inner : ∀ m ∈ Finset.range (N + 1), ∀ n ∈ Finset.range (N + 1),
      Integrable (fun g =>
        (((m : ℝ) + 1) * Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
         (((n : ℝ) + 1) * Real.exp (-t₂ * ((n : ℝ) * ((n : ℝ) + 2) / 4)))) *
        (chiJ m g * chiJ n g)) su2Haar := by
    intro m _ n _
    exact (continuous_const.mul ((continuous_chiJ m).mul (continuous_chiJ n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_outer : ∀ m ∈ Finset.range (N + 1),
      Integrable (fun g => ∑ n ∈ Finset.range (N + 1),
        (((m : ℝ) + 1) * Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
         (((n : ℝ) + 1) * Real.exp (-t₂ * ((n : ℝ) * ((n : ℝ) + 2) / 4)))) *
        (chiJ m g * chiJ n g)) su2Haar := by
    intro m hm
    exact integrable_finsetSum _ fun n hn => hint_inner m hm n hn
  rw [integral_finsetSum _ hint_outer]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [integral_finsetSum _ (fun n hn => hint_inner m hm n hn)]
  rw [Finset.sum_eq_single m]
  · rw [integral_const_mul, su2Haar_integral_chiJ_mul, if_pos rfl, mul_one]
    have hexp :
        Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
          Real.exp (-t₂ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) =
        Real.exp (-(t₁ + t₂) * ((m : ℝ) * ((m : ℝ) + 2) / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ((m : ℝ) + 1) * Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
          (((m : ℝ) + 1) * Real.exp (-t₂ * ((m : ℝ) * ((m : ℝ) + 2) / 4)))
          = ((m : ℝ) + 1) ^ 2 *
              (Real.exp (-t₁ * ((m : ℝ) * ((m : ℝ) + 2) / 4)) *
               Real.exp (-t₂ * ((m : ℝ) * ((m : ℝ) + 2) / 4))) := by ring
      _ = ((m : ℝ) + 1) ^ 2 * Real.exp (-(t₁ + t₂) * ((m : ℝ) * ((m : ℝ) + 2) / 4)) := by
            rw [hexp]
  · intro n _ hne
    rw [integral_const_mul, su2Haar_integral_chiJ_mul, if_neg (Ne.symm hne), mul_zero]
  · intro hnot
    exact absurd hm hnot

/-- Strict positivity of the 2-face Migdal–Witten `S²` state sum for every `t₁, t₂ : ℝ` and `N : ℕ`. -/
theorem migdalWitten_sphere_two_face_pos (t₁ t₂ : ℝ) (N : ℕ) :
    0 < ∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g⁻¹ ∂su2Haar := by
  rw [migdalWitten_sphere_two_face]
  exact Finset.sum_pos (fun n _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩

/-- Minimal 2-plaquette closed 2-sphere `S²` cell complex as a `SpatialSlice`:
    1 vertex, 2 edges (`e₀, e₁`), and 2 plaquettes with opposite boundary holonomies
    `U_{p₀} = U₀ U₁⁻¹` and `U_{p₁} = U₁ U₀⁻¹ = U_{p₀}⁻¹`. -/
def sphereTwoFaceSlice : SpatialSlice where
  Site := Unit
  Edge := Fin 2
  Plaq := Fin 2
  src _ := ()
  dst _ := ()
  p0 p := match p with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  p1 p := match p with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  p2 p := match p with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  p3 p := match p with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  loop01 _ := rfl
  loop12 _ := rfl
  loop23 _ := rfl
  loop30 _ := rfl

/-- Measurable equivalence `(Fin 2 → SU2Mat) ≃ᵐ SU2Mat × SU2Mat` preserving product Haar measure. -/
private def fin2ProdMeasurableEquiv : (Fin 2 → SU2Mat) ≃ᵐ SU2Mat × SU2Mat where
  toFun U := (U 0, U 1)
  invFun p := Fin.cases p.1 (fun _ => p.2)
  left_inv U := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd

private lemma measurePreserving_fin2Prod :
    MeasurePreserving fin2ProdMeasurableEquiv
      (Measure.pi (fun _ : Fin 2 => su2Haar)) (su2Haar.prod su2Haar) := by
  refine ⟨fin2ProdMeasurableEquiv.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply fin2ProdMeasurableEquiv.measurable (hs.prod ht)]
  have hpre : fin2ProdMeasurableEquiv ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun i : Fin 2 => Fin.cases s (fun _ => t) i) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, fin2ProdMeasurableEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
    · intro h
      exact ⟨h 0, h 1⟩
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  rfl

/-- Helper reducing a continuous integral over `Fin 2 → SU2Mat` to an iterated `su2Haar` integral. -/
private lemma integral_fin2_su2Haar {f : SU2Mat → SU2Mat → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    ∫ U : Fin 2 → SU2Mat, f (U 0) (U 1) ∂(Measure.pi (fun _ : Fin 2 => su2Haar)) =
      ∫ a, (∫ b, f a b ∂su2Haar) ∂su2Haar := by
  have hmp := measurePreserving_fin2Prod
  have h1 :
      ∫ U : Fin 2 → SU2Mat, f (U 0) (U 1) ∂(Measure.pi (fun _ : Fin 2 => su2Haar)) =
        ∫ p : SU2Mat × SU2Mat, f p.1 p.2 ∂(su2Haar.prod su2Haar) := by
    have hcomp := hmp.integral_comp' (g := fun p : SU2Mat × SU2Mat => f p.1 p.2)
    simpa [fin2ProdMeasurableEquiv] using hcomp
  rw [h1]
  exact integral_prod _ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Exact Evaluation of `bfPartitionFunction` on the 2-Plaquette Closed Sphere `S²`:**
    `bfPartitionFunction sphereTwoFaceSlice t N = ∑_{n=0}^N (n + 1)^2 exp(-2t C₂(n/2))`. -/
theorem bfPartitionFunction_sphereTwoFaceSlice (t : ℝ) (N : ℕ) :
    bfPartitionFunction sphereTwoFaceSlice t N =
      ∑ n ∈ Finset.range (N + 1),
        ((n : ℝ) + 1) ^ 2 * Real.exp (-(2 * t) * ((n : ℝ) * ((n : ℝ) + 2) / 4)) := by
  unfold bfPartitionFunction sliceHaar
  have hprod :
      ∫ U : SpatialConfig sphereTwoFaceSlice,
        (∏ p : sphereTwoFaceSlice.Plaq, bfFaceWeight t N (plaqHolonomy sphereTwoFaceSlice U p))
        ∂(Measure.pi (fun _ : sphereTwoFaceSlice.Edge => su2Haar)) =
      ∫ U : Fin 2 → SU2Mat,
        bfFaceWeight t N (U 0 * (U 1)⁻¹) * bfFaceWeight t N ((U 0 * (U 1)⁻¹)⁻¹)
        ∂(Measure.pi (fun _ : Fin 2 => su2Haar)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U : Fin 2 → SU2Mat => ?_)
    change ∏ p : Fin 2, bfFaceWeight t N (plaqHolonomy sphereTwoFaceSlice U p) = _
    rw [Fin.prod_univ_two]
    have h0 : plaqHolonomy sphereTwoFaceSlice U (0 : Fin 2) = U 0 * (U 1)⁻¹ := by
      unfold plaqHolonomy sphereTwoFaceSlice
      dsimp
      group
    have h1 : plaqHolonomy sphereTwoFaceSlice U (1 : Fin 2) = (U 0 * (U 1)⁻¹)⁻¹ := by
      unfold plaqHolonomy sphereTwoFaceSlice
      dsimp
      group
    rw [h0, h1]
  rw [hprod]
  have hcont : Continuous (Function.uncurry fun a b : SU2Mat =>
      bfFaceWeight t N (a * b⁻¹) * bfFaceWeight t N ((a * b⁻¹)⁻¹)) := by
    unfold Function.uncurry
    exact ((continuous_bfFaceWeight t N).comp (continuous_fst.mul continuous_snd.inv)).mul
      ((continuous_bfFaceWeight t N).comp (continuous_fst.mul continuous_snd.inv).inv)
  rw [integral_fin2_su2Haar hcont]
  have hinner : ∀ a : SU2Mat,
      ∫ b, bfFaceWeight t N (a * b⁻¹) * bfFaceWeight t N ((a * b⁻¹)⁻¹) ∂su2Haar =
        ∫ g, bfFaceWeight t N g * bfFaceWeight t N g⁻¹ ∂su2Haar := by
    intro a
    have hinv_eq :
        (fun b : SU2Mat => bfFaceWeight t N (a * b⁻¹) * bfFaceWeight t N ((a * b⁻¹)⁻¹)) =
        fun b : SU2Mat => bfFaceWeight t N (b * a⁻¹) * bfFaceWeight t N ((b * a⁻¹)⁻¹) := by
      funext b
      have hba : (b * a⁻¹)⁻¹ = a * b⁻¹ := by group
      rw [hba, bfFaceWeight_inv t N (a * b⁻¹), ← hba, bfFaceWeight_inv t N (b * a⁻¹)]
    rw [hinv_eq]
    exact integral_mul_right_eq_self
      (fun g => bfFaceWeight t N g * bfFaceWeight t N g⁻¹) a⁻¹
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul, migdalWitten_sphere_two_face]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  ring

/-- **Exact 3-Valent Spin-Foam Face Gluing Identity:**
    Gluing three regularized BF faces along a shared 3-valent edge evaluates to the
    exact `SpinAdmissible`-filtered triple spin sum (connecting `su2Haar_integral_triple_character`
    directly to `bfFaceWeight`). -/
theorem bfFaceWeight_triple_gluing (t₁ t₂ t₃ : ℝ) (N : ℕ) :
    ∫ g, bfFaceWeight t₁ N g * bfFaceWeight t₂ N g * bfFaceWeight t₃ N g ∂su2Haar =
      ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
        if SpinAdmissible n₁ n₂ n₃ then
          ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) *
            Real.exp (-(t₁ * su2Casimir n₁ + t₂ * su2Casimir n₂ + t₃ * su2Casimir n₃))
        else 0 := by
  let c : ℝ → ℕ → ℝ := fun t n => ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n)
  have hexpand :
      (fun g => bfFaceWeight t₁ N g * bfFaceWeight t₂ N g * bfFaceWeight t₃ N g) =
      fun g => ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
        (c t₁ n₁ * c t₂ n₂ * c t₃ n₃) * (chiJ n₁ g * chiJ n₂ g * chiJ n₃ g) := by
    funext g
    unfold bfFaceWeight
    simp only [c, su2Casimir]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    have h12 :
        (((n₁ : ℝ) + 1) * Real.exp (-t₁ * ((n₁ : ℝ) * ((n₁ : ℝ) + 2) / 4)) * chiJ n₁ g *
            ∑ n₂ ∈ Finset.range (N + 1),
              ((n₂ : ℝ) + 1) * Real.exp (-t₂ * ((n₂ : ℝ) * ((n₂ : ℝ) + 2) / 4)) * chiJ n₂ g) *
          ∑ n₃ ∈ Finset.range (N + 1),
            ((n₃ : ℝ) + 1) * Real.exp (-t₃ * ((n₃ : ℝ) * ((n₃ : ℝ) + 2) / 4)) * chiJ n₃ g =
        ∑ n₂ ∈ Finset.range (N + 1),
          (((n₁ : ℝ) + 1) * Real.exp (-t₁ * ((n₁ : ℝ) * ((n₁ : ℝ) + 2) / 4)) * chiJ n₁ g *
            (((n₂ : ℝ) + 1) * Real.exp (-t₂ * ((n₂ : ℝ) * ((n₂ : ℝ) + 2) / 4)) * chiJ n₂ g)) *
          ∑ n₃ ∈ Finset.range (N + 1),
            ((n₃ : ℝ) + 1) * Real.exp (-t₃ * ((n₃ : ℝ) * ((n₃ : ℝ) + 2) / 4)) * chiJ n₃ g := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
    rw [h12]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₃ _ => ?_
    ring
  rw [hexpand]
  have hint3 : ∀ n₁ n₂ n₃ : ℕ,
      Integrable (fun g => (c t₁ n₁ * c t₂ n₂ * c t₃ n₃) * (chiJ n₁ g * chiJ n₂ g * chiJ n₃ g)) su2Haar :=
    fun n₁ n₂ n₃ =>
      (continuous_const.mul (((continuous_chiJ n₁).mul (continuous_chiJ n₂)).mul (continuous_chiJ n₃))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hint2 : ∀ n₁ n₂ : ℕ,
      Integrable (fun g => ∑ n₃ ∈ Finset.range (N + 1),
        (c t₁ n₁ * c t₂ n₂ * c t₃ n₃) * (chiJ n₁ g * chiJ n₂ g * chiJ n₃ g)) su2Haar :=
    fun n₁ n₂ => integrable_finsetSum _ fun n₃ _ => hint3 n₁ n₂ n₃
  have hint1 : ∀ n₁ : ℕ,
      Integrable (fun g => ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
        (c t₁ n₁ * c t₂ n₂ * c t₃ n₃) * (chiJ n₁ g * chiJ n₂ g * chiJ n₃ g)) su2Haar :=
    fun n₁ => integrable_finsetSum _ fun n₂ _ => hint2 n₁ n₂
  rw [integral_finsetSum _ (fun n₁ _ => hint1 n₁)]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [integral_finsetSum _ (fun n₂ _ => hint2 n₁ n₂)]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  rw [integral_finsetSum _ (fun n₃ _ => hint3 n₁ n₂ n₃)]
  refine Finset.sum_congr rfl fun n₃ _ => ?_
  rw [integral_const_mul, su2Haar_integral_triple_character]
  by_cases hadm : SpinAdmissible n₁ n₂ n₃
  · rw [if_pos hadm, if_pos hadm, mul_one]
    simp only [c]
    have hexp :
        Real.exp (-t₁ * su2Casimir n₁) * Real.exp (-t₂ * su2Casimir n₂) *
            Real.exp (-t₃ * su2Casimir n₃) =
          Real.exp (-(t₁ * su2Casimir n₁ + t₂ * su2Casimir n₂ + t₃ * su2Casimir n₃)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      ((n₁ : ℝ) + 1) * Real.exp (-t₁ * su2Casimir n₁) *
          (((n₂ : ℝ) + 1) * Real.exp (-t₂ * su2Casimir n₂)) *
          (((n₃ : ℝ) + 1) * Real.exp (-t₃ * su2Casimir n₃))
          = ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) *
              (Real.exp (-t₁ * su2Casimir n₁) * Real.exp (-t₂ * su2Casimir n₂) *
               Real.exp (-t₃ * su2Casimir n₃)) := by ring
      _ = ((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) * ((n₃ : ℝ) + 1) *
            Real.exp (-(t₁ * su2Casimir n₁ + t₂ * su2Casimir n₂ + t₃ * su2Casimir n₃)) := by
          rw [hexp]
  · rw [if_neg hadm, if_neg hadm, mul_zero]

-- ============================================================================
-- Section 5: Exact Genus-1 Torus (`g = 1`) 1-Face Cell Complex & Commutator
-- ============================================================================

/-- Minimal 1-face closed 2-torus `T²` cell complex as a `SpatialSlice`:
    1 vertex, 2 cycle edges (`a, b`), and 1 plaquette whose boundary holonomy
    is the group commutator `U_p = a * b * a⁻¹ * b⁻¹`. -/
def torusOneFaceSlice : SpatialSlice where
  Site := Unit
  Edge := Fin 2
  Plaq := Unit
  src _ := ()
  dst _ := ()
  p0 _ := 0
  p1 _ := 1
  p2 _ := 0
  p3 _ := 1
  loop01 _ := rfl
  loop12 _ := rfl
  loop23 _ := rfl
  loop30 _ := rfl

/-- Unit quaternion basis elements `qI, qJ, qK ∈ SU2Mat` used to average out the
    traceless `su(2)` part via `w + qI w qI⁻¹ + qJ w qJ⁻¹ + qK w qK⁻¹ = 4 (halfReTr w) I`. -/
private def qI : SU2Mat :=
  s3ToSU2 ⟨![0, 1, 0, 0], by unfold sqNorm4; simp⟩

private def qJ : SU2Mat :=
  s3ToSU2 ⟨![0, 0, 1, 0], by unfold sqNorm4; simp⟩

private def qK : SU2Mat :=
  s3ToSU2 ⟨![0, 0, 0, 1], by unfold sqNorm4; simp⟩

/-- Matrix-level 4-element quaternion averaging identity:
    `w + qI w qI⁻¹ + qJ w qJ⁻¹ + qK w qK⁻¹ = (4 * halfReTr w) • 1`. -/
private lemma quaternion_avg_matrix (w : SU2Mat) :
    w.val + qI.val * w.val * star qI.val +
      qJ.val * w.val * star qJ.val + qK.val * w.val * star qK.val =
      ((4 * halfReTr w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hw := su2Mat_entries w
  have hw11_re : (w.val 1 1).re = (w.val 0 0).re := by
    have := congrArg Complex.re hw.1; simpa using this
  have hw11_im : (w.val 1 1).im = -(w.val 0 0).im := by
    have := congrArg Complex.im hw.1; simpa using this
  have hw10_re : (w.val 1 0).re = -(w.val 0 1).re := by
    have := congrArg Complex.re hw.2.1; simpa using this
  have hw10_im : (w.val 1 0).im = (w.val 0 1).im := by
    have := congrArg Complex.im hw.2.1; simpa using this
  have htr : halfReTr w = (w.val 0 0).re := by
    unfold halfReTr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, hw11_re]
    ring
  rw [htr]
  ext r c
  fin_cases r <;> fin_cases c <;> apply Complex.ext <;>
    simp [qI, qJ, qK, s3ToSU2, Matrix.vecMul, Matrix.mul_apply, Matrix.star_apply, dotProduct,
      Fin.sum_univ_two, hw11_re, hw11_im, hw10_re, hw10_im] <;> ring

/-- Exact 4-element quaternion averaging identity in `SU2Mat`:
    `halfReTr(a w) + halfReTr(a (qI w qI⁻¹)) + halfReTr(a (qJ w qJ⁻¹)) + halfReTr(a (qK w qK⁻¹)) = 4 halfReTr(a) halfReTr(w)`. -/
private lemma halfReTr_quaternion_avg (a w : SU2Mat) :
    halfReTr (a * w) + halfReTr (a * (qI * w * qI⁻¹)) +
      halfReTr (a * (qJ * w * qJ⁻¹)) + halfReTr (a * (qK * w * qK⁻¹)) =
      4 * halfReTr a * halfReTr w := by
  have hmat :
      a.val * w.val + a.val * (qI.val * w.val * star qI.val) +
        a.val * (qJ.val * w.val * star qJ.val) + a.val * (qK.val * w.val * star qK.val) =
      ((4 * halfReTr w : ℝ) : ℂ) • a.val := by
    calc
      a.val * w.val + a.val * (qI.val * w.val * star qI.val) +
          a.val * (qJ.val * w.val * star qJ.val) + a.val * (qK.val * w.val * star qK.val)
          = a.val * (w.val + qI.val * w.val * star qI.val +
              qJ.val * w.val * star qJ.val + qK.val * w.val * star qK.val) := by
            simp only [Matrix.mul_add]
      _ = a.val * (((4 * halfReTr w : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [quaternion_avg_matrix]
      _ = ((4 * halfReTr w : ℝ) : ℂ) • a.val := by
            rw [Matrix.mul_smul, Matrix.mul_one]
  have htr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (Matrix.trace M).re / 2) hmat
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htr
  change ((Matrix.trace (a.val * w.val)).re / 2) +
      ((Matrix.trace (a.val * (qI.val * w.val * star qI.val))).re / 2) +
      ((Matrix.trace (a.val * (qJ.val * w.val * star qJ.val))).re / 2) +
      ((Matrix.trace (a.val * (qK.val * w.val * star qK.val))).re / 2) =
      4 * ((Matrix.trace a.val).re / 2) * halfReTr w
  linarith

/-- Inner Haar integral of the fundamental character over the commutator `[a, b]`:
    `∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar = (halfReTr a)^2`. -/
theorem su2Haar_integral_halfReTr_commutator_inner (a : SU2Mat) :
    ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar = (halfReTr a) ^ 2 := by
  have hshift : ∀ c : SU2Mat,
      ∫ b, halfReTr (a * (c * (b * a⁻¹ * b⁻¹) * c⁻¹)) ∂su2Haar =
        ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar := by
    intro c
    have hmul :
        (fun b : SU2Mat => halfReTr (a * (c * (b * a⁻¹ * b⁻¹) * c⁻¹))) =
        fun b : SU2Mat => halfReTr (a * (c * b) * a⁻¹ * (c * b)⁻¹) := by
      funext b
      congr 1
      group
    rw [hmul]
    exact integral_mul_left_eq_self (fun b => halfReTr (a * b * a⁻¹ * b⁻¹)) c
  have hint_c : ∀ c : SU2Mat,
      Integrable (fun b : SU2Mat => halfReTr (a * (c * (b * a⁻¹ * b⁻¹) * c⁻¹))) su2Haar := by
    intro c
    have hcont : Continuous (fun b : SU2Mat => halfReTr (a * (c * (b * a⁻¹ * b⁻¹) * c⁻¹))) :=
      continuous_halfReTr.comp
        (continuous_const.mul
          ((continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_inv)).mul
            continuous_const))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint0 : Integrable (fun b : SU2Mat => halfReTr (a * (b * a⁻¹ * b⁻¹))) su2Haar := by
    have hcont : Continuous (fun b : SU2Mat => halfReTr (a * (b * a⁻¹ * b⁻¹))) :=
      continuous_halfReTr.comp
        (continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_inv))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint01 : Integrable (fun b : SU2Mat =>
      halfReTr (a * (b * a⁻¹ * b⁻¹)) + halfReTr (a * (qI * (b * a⁻¹ * b⁻¹) * qI⁻¹))) su2Haar :=
    hint0.add (hint_c qI)
  have hint012 : Integrable (fun b : SU2Mat =>
      halfReTr (a * (b * a⁻¹ * b⁻¹)) + halfReTr (a * (qI * (b * a⁻¹ * b⁻¹) * qI⁻¹)) +
        halfReTr (a * (qJ * (b * a⁻¹ * b⁻¹) * qJ⁻¹))) su2Haar :=
    hint01.add (hint_c qJ)
  have hsum :
      ∫ b, (halfReTr (a * (b * a⁻¹ * b⁻¹)) +
            halfReTr (a * (qI * (b * a⁻¹ * b⁻¹) * qI⁻¹)) +
            halfReTr (a * (qJ * (b * a⁻¹ * b⁻¹) * qJ⁻¹)) +
            halfReTr (a * (qK * (b * a⁻¹ * b⁻¹) * qK⁻¹))) ∂su2Haar =
      4 * ∫ b, halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar := by
    rw [integral_add hint012 (hint_c qK),
      integral_add hint01 (hint_c qJ),
      integral_add hint0 (hint_c qI),
      hshift qI, hshift qJ, hshift qK]
    have h0 : (fun b : SU2Mat => halfReTr (a * (b * a⁻¹ * b⁻¹))) =
        fun b : SU2Mat => halfReTr (a * b * a⁻¹ * b⁻¹) := by
      funext b; congr 1; group
    rw [h0]
    ring
  have hpt :
      (fun b : SU2Mat =>
        halfReTr (a * (b * a⁻¹ * b⁻¹)) +
        halfReTr (a * (qI * (b * a⁻¹ * b⁻¹) * qI⁻¹)) +
        halfReTr (a * (qJ * (b * a⁻¹ * b⁻¹) * qJ⁻¹)) +
        halfReTr (a * (qK * (b * a⁻¹ * b⁻¹) * qK⁻¹))) =
      fun _ => 4 * (halfReTr a) ^ 2 := by
    funext b
    rw [halfReTr_quaternion_avg a (b * a⁻¹ * b⁻¹), halfReTr_conj, halfReTr_inv]
    ring
  rw [hpt, integral_const, probReal_univ, one_smul] at hsum
  linarith

/-- **Exact Fundamental Character Commutator Haar Integral on `SU(2)`:**
    `∫ a, ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar ∂su2Haar = 1 / 2`
    (matching the Frobenius–Schur / Migdal–Witten genus-1 factor `1 / (n + 1)` at `n = 1`). -/
theorem su2Haar_integral_chiJ_one_commutator :
    ∫ a, (∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) ∂su2Haar = 1 / 2 := by
  have hinner : ∀ a : SU2Mat,
      ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar = (1 / 2 : ℝ) * (chiJ 1 a * chiJ 1 a) := by
    intro a
    change ∫ b, 2 * halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar = _
    rw [integral_const_mul, su2Haar_integral_halfReTr_commutator_inner]
    simp only [chiJ_one_apply]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, su2Haar_integral_chiJ_mul 1 1, if_pos rfl, mul_one]

/-- **Exact Migdal–Witten Genus-`1` (`T²`) BF Partition Function at Cutoff `N = 0`:**
    `bfPartitionFunction torusOneFaceSlice t 0 = 1`. -/
theorem bfPartitionFunction_torusOneFaceSlice_zero (t : ℝ) :
    bfPartitionFunction torusOneFaceSlice t 0 = 1 := by
  unfold bfPartitionFunction sliceHaar
  have h1 :
      ∫ U : SpatialConfig torusOneFaceSlice,
        (∏ p : torusOneFaceSlice.Plaq, bfFaceWeight t 0 (plaqHolonomy torusOneFaceSlice U p))
        ∂(Measure.pi (fun _ : torusOneFaceSlice.Edge => su2Haar)) =
      ∫ _U : SpatialConfig torusOneFaceSlice, (1 : ℝ)
        ∂(Measure.pi (fun _ : torusOneFaceSlice.Edge => su2Haar)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    have hprod : ∏ p : torusOneFaceSlice.Plaq, bfFaceWeight t 0 (plaqHolonomy torusOneFaceSlice U p) =
        bfFaceWeight t 0 (plaqHolonomy torusOneFaceSlice U ()) :=
      Fintype.prod_unique (fun p : Unit => bfFaceWeight t 0 (plaqHolonomy torusOneFaceSlice U p))
    rw [hprod]
    unfold bfFaceWeight
    simp [chiJ_zero]
  rw [h1, integral_const, probReal_univ, one_smul]

/-- **Exact Migdal–Witten Genus-`1` (`T²`) BF Partition Function at Cutoff `N = 1`:**
    `bfPartitionFunction torusOneFaceSlice t 1 = 1 + exp (-t * su2Casimir 1)`
    (showing exact cancellation of `(n + 1)` with `1 / (n + 1)` to produce
    the genus-1 Euler-characteristic weight `(n + 1)^{2 - 2g} = 1`). -/
theorem bfPartitionFunction_torusOneFaceSlice_one (t : ℝ) :
    bfPartitionFunction torusOneFaceSlice t 1 =
      ∑ n ∈ Finset.range 2, ((n : ℝ) + 1) ^ 0 * Real.exp (-t * su2Casimir n) := by
  unfold bfPartitionFunction sliceHaar
  have hfn :
      ∫ U : SpatialConfig torusOneFaceSlice,
        (∏ p : torusOneFaceSlice.Plaq, bfFaceWeight t 1 (plaqHolonomy torusOneFaceSlice U p))
        ∂(Measure.pi (fun _ : torusOneFaceSlice.Edge => su2Haar)) =
      ∫ U : Fin 2 → SU2Mat,
        (1 + 2 * Real.exp (-t * su2Casimir 1) * chiJ 1 (U 0 * U 1 * (U 0)⁻¹ * (U 1)⁻¹))
        ∂(Measure.pi (fun _ : Fin 2 => su2Haar)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U : Fin 2 → SU2Mat => ?_)
    dsimp only
    have hprod : ∏ p : torusOneFaceSlice.Plaq, bfFaceWeight t 1 (plaqHolonomy torusOneFaceSlice U p) =
        bfFaceWeight t 1 (plaqHolonomy torusOneFaceSlice U ()) :=
      Fintype.prod_unique (fun p : Unit => bfFaceWeight t 1 (plaqHolonomy torusOneFaceSlice U p))
    rw [hprod]
    unfold bfFaceWeight plaqHolonomy torusOneFaceSlice su2Casimir
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [chiJ_zero]
    norm_num
  rw [hfn]
  have hcont : Continuous (Function.uncurry fun a b : SU2Mat =>
      1 + 2 * Real.exp (-t * su2Casimir 1) * chiJ 1 (a * b * a⁻¹ * b⁻¹)) := by
    unfold Function.uncurry
    exact continuous_const.add
      (continuous_const.mul
        ((continuous_chiJ 1).comp
          (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv)))
  rw [integral_fin2_su2Haar hcont]
  have hinner : ∀ a : SU2Mat,
      ∫ b, (1 + 2 * Real.exp (-t * su2Casimir 1) * chiJ 1 (a * b * a⁻¹ * b⁻¹)) ∂su2Haar =
        1 + 2 * Real.exp (-t * su2Casimir 1) * ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar := by
    intro a
    have hint_chi : Integrable (fun b : SU2Mat =>
        2 * Real.exp (-t * su2Casimir 1) * chiJ 1 (a * b * a⁻¹ * b⁻¹)) su2Haar :=
      (continuous_const.mul
        ((continuous_chiJ 1).comp
          (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_add (integrable_const _) hint_chi, integral_const, probReal_univ, one_smul,
      integral_const_mul]
  simp_rw [hinner]
  have hint_outer : Integrable (fun a : SU2Mat =>
      2 * Real.exp (-t * su2Casimir 1) * ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) su2Haar := by
    have heq : (fun a : SU2Mat =>
        2 * Real.exp (-t * su2Casimir 1) * ∫ b, chiJ 1 (a * b * a⁻¹ * b⁻¹) ∂su2Haar) =
        fun a : SU2Mat => 2 * Real.exp (-t * su2Casimir 1) * (2 * (halfReTr a) ^ 2) := by
      funext a
      congr 1
      change ∫ b, 2 * halfReTr (a * b * a⁻¹ * b⁻¹) ∂su2Haar = 2 * (halfReTr a) ^ 2
      rw [integral_const_mul, su2Haar_integral_halfReTr_commutator_inner]
    rw [heq]
    exact (continuous_const.mul (continuous_const.mul (continuous_halfReTr.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add (integrable_const _) hint_outer, integral_const, probReal_univ, one_smul,
    integral_const_mul, su2Haar_integral_chiJ_one_commutator]
  rw [Finset.sum_range_succ, Finset.sum_range_one, su2Casimir_zero]
  norm_num
  ring

end

end MathIR.LQG.BFTheoryAndPonzanoRegge
