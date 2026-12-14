/-
  MathIR/Bridge/CompactGroupOSInstantiationBridge.lean
  ----------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Closes the concrete compact-group & `SU(2)` Wilson transfer-matrix instantiation gap
  connecting `MathIR.Bridge.OSHilbertAndPeterWeylBridge` and
  `MathIR.YM.SU2WeylCharacterBridge` without duplicating any upstream definitions or lemmas:

  1. **Concrete 2D Irreducible Unitary Representation of `Q₈ ⊂ SU(2)`:**
     - Reuses `GroupComplex.q8Table` and `GroupComplex.TableElem 8 q8Table` directly (`Q8`).
     - Defines the concrete 2D complex Pauli/quaternion matrix representation
       `q8Rep : Q8 →* Matrix (Fin 2) (Fin 2) ℂ` (`±1, ±iσ₃, ±iσ₂, ±iσ₁`, each with `det = 1`
       and `star M * M = 1`).
     - Proves `q8Rep_isUnitary`, `q8Rep_det_one`, and `q8Rep_isIrred` via the elementary 2×2
       commutator lemma `commutes_with_pauli_ij_eq_scalar`.
     - Instantiates `OSHilbertAndPeterWeyl.schur_matrix_coeff_orthogonality_discrete` and
       `OSHilbertAndPeterWeyl.schur_character_self_inner` directly on `q8Rep` to obtain
       concrete kernel-checked 2D non-Abelian matrix-coefficient orthogonality (`1 / 2` on
       matched indices, `0` off-diagonal) and unit `L²` character norm.

  2. **Concrete `SU(2)` Matrix Group (`SU2Mat`) & Fundamental 2D Irreducible Unitary Rep:**
     - Defines `SU2Mat := { val : Matrix (Fin 2) (Fin 2) ℂ // val * star val = 1 ∧ star val * val = 1 ∧ det val = 1 }`
       with its `Group` instance, faithful 2D fundamental representation `su2FundRep`,
       and group embedding `q8ToSU2 : Q8 →* SU2Mat`.
     - Proves `su2FundRep_isUnitary` and `su2FundRep_isIrred` (reusing `commutes_with_pauli_ij_eq_scalar`).
     - Constructs the maximal-torus element `su2Torus θ = diag(e^{iθ}, e^{-iθ}) ∈ SU2Mat` and
       proves `trace_su2FundRep_su2Torus`:
       `Matrix.trace (su2FundRep (su2Torus θ)) = (SU2WeylCharacter.su2Char 1 θ : ℂ)`.

  3. **End-to-End `SU(2)` Wilson Transfer-Matrix OS Spectral-Gap Contraction:**
     - Defines `su2WilsonExcitedLam`, `su2WilsonExcitedCorr`, and `su2WilsonFullCorr` directly
       from `SU2WeylCharacter.wilsonCharRatio` and `OSHilbertAndPeterWeyl.realSpecCorr` /
       `realFullCorr`.
     - Proves vacuum-orthogonal contraction at rate `(Real.exp β - 1) ^ (2 * n)` for `0 ≤ β`
       (`su2Wilson_vacuum_orthog_strong_coupling_contraction`); this rate is `< 1` (a genuine
       contraction) only for `β < log 2`, and is vacuous for `β ≥ log 2`.
     - Proves all-coupling (`∀ β : ℝ`, `0 < K`) strict contraction with explicit rate
       `su2WilsonMaxExcitedRate β hK < 1` in both the `OSHilbert` norm
       (`su2Wilson_all_coupling_contraction_in_osHilbert_norm`) and the vacuum-orthogonal
       sector (`su2Wilson_all_coupling_vacuum_orthog_contraction`).

  `what_it_does_not_establish`:
  - Instantiates finite-truncation single-plaquette `SU(2)` transfer-matrix contraction and
    concrete `Q₈` / `SU(2)` 2D irreducibility; it does NOT establish 4D continuum Yang–Mills
    mass gap, multi-plaquette lattice cluster-expansion convergence, or infinite-rank
    `L²(SU(2))` Peter–Weyl completeness.
  - Does NOT construct the 3D Haar measure on `SU2Mat` or prove the Weyl integration formula
    reducing `∫_{SU2Mat} f(U) dU` to `SU2WeylCharacter.su2WeylAvg`.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import MathIR.Bridge.OSHilbertAndPeterWeylBridge
import MathIR.YM.SU2WeylCharacterBridge

open scoped BigOperators Matrix
open MeasureTheory
open MathIR.Bridge.GroupComplex
open MathIR.Bridge.CompactHaar
open MathIR.Bridge.OSHilbertAndPeterWeyl
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.SU2WeylCharacter

namespace MathIR.Bridge.CompactGroupOSInstantiation

-- ============================================================================
-- 1. Concrete 2D Irreducible Unitary Representation of Q₈ ⊂ SU(2)
-- ============================================================================

section Q8Representation

/-- The finite quaternion group `Q₈` of order 8, reusing `GroupComplex.q8Table`. -/
abbrev Q8 := TableElem 8 q8Table

instance : Group Q8 :=
  FinGroupTable.toGroup q8Table q8Table_valid_and_nonabelian.1

instance : Fintype Q8 :=
  Fintype.ofEquiv (Fin 8)
    { toFun := TableElem.mk
      invFun := TableElem.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

instance : Nonempty Q8 := ⟨⟨0⟩⟩

instance : MeasurableSpace Q8 := ⊤

instance : DiscreteMeasurableSpace Q8 := ⟨fun _ => trivial⟩

theorem card_q8 : Fintype.card Q8 = 8 := by
  rw [Fintype.card_congr
    { toFun := TableElem.val
      invFun := TableElem.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl }]
  exact Fintype.card_fin 8

/-- Pauli/quaternion generator `iσ₃ = diag(i, -i)`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 0; 0, -Complex.I]

/-- Pauli/quaternion generator `iσ₂ = [[0, 1], [-1, 0]]`. -/
def pauliJ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

/-- Pauli/quaternion generator `iσ₁ = [[0, i], [i, 0]]`. -/
def pauliK : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I; Complex.I, 0]

/-- Integer sign factor (`1` for even index, `-1` for odd index) in `q8Table`'s encoding
    `0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k`. -/
private def q8SignInt (a : Fin 8) : ℤ :=
  if a.val % 2 = 0 then 1 else -1

/-- Complex sign factor lifted from `q8SignInt`. -/
private def q8Sign (a : Fin 8) : ℂ :=
  (q8SignInt a : ℂ)

/-- Basis quaternion matrix (`0 ↦ 1, 1 ↦ iσ₃, 2 ↦ iσ₂, 3 ↦ iσ₁`). -/
private def q8Base : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliI
  | ⟨2, _⟩ => pauliJ
  | ⟨3, _⟩ => pauliK

/-- Concrete 2D complex matrix assigned to each element of `Q₈`. -/
def q8Mat (a : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  q8Sign a • q8Base ⟨a.val / 2, by omega⟩

private lemma q8Base_mul_table (p q : Fin 4) :
    q8Base p * q8Base q =
      q8Mat (q8Mul ⟨2 * p.val, by omega⟩ ⟨2 * q.val, by omega⟩) := by
  fin_cases p <;> fin_cases q <;>
    (ext r c; fin_cases r <;> fin_cases c <;>
      simp [q8Base, q8Mat, q8Sign, q8SignInt, q8Mul, pauliI, pauliJ, pauliK,
        Matrix.mul_apply, Fin.sum_univ_two])

private lemma q8SignInt_mul_eq : ∀ a b : Fin 8,
    q8SignInt (q8Mul a b) =
      q8SignInt a * q8SignInt b *
        q8SignInt (q8Mul ⟨2 * (a.val / 2), by omega⟩ ⟨2 * (b.val / 2), by omega⟩) := by
  decide

private lemma q8Sign_mul_eq (a b : Fin 8) :
    q8Sign (q8Mul a b) =
      q8Sign a * q8Sign b * q8Sign (q8Mul ⟨2 * (a.val / 2), by omega⟩ ⟨2 * (b.val / 2), by omega⟩) := by
  unfold q8Sign
  exact_mod_cast q8SignInt_mul_eq a b

private lemma q8Base_div_eq : ∀ a b : Fin 8,
    (q8Mul a b).val / 2 =
      (q8Mul ⟨2 * (a.val / 2), by omega⟩ ⟨2 * (b.val / 2), by omega⟩).val / 2 := by
  decide

/-- **Concrete 2D Complex Pauli/Quaternion Representation of `Q₈`:**
    `0 ↦ 1, 1 ↦ -1, 2 ↦ iσ₃, 3 ↦ -iσ₃, 4 ↦ iσ₂, 5 ↦ -iσ₂, 6 ↦ iσ₁, 7 ↦ -iσ₁`. -/
def q8Rep : Q8 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := q8Mat g.val
  map_one' := by
    change q8Mat 0 = 1
    simp [q8Mat, q8Sign, q8SignInt, q8Base]
  map_mul' a b := by
    change q8Mat (q8Mul a.val b.val) = q8Mat a.val * q8Mat b.val
    unfold q8Mat
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, q8Base_mul_table]
    unfold q8Mat
    rw [smul_smul, ← q8Sign_mul_eq a.val b.val]
    congr 2
    exact Fin.ext (q8Base_div_eq a.val b.val)

/-- Every matrix in the image of `q8Rep` is unitary (`M * Mᴴ = 1` and `Mᴴ * M = 1`). -/
theorem q8Rep_isUnitary : IsUnitaryRep q8Rep := by
  intro g
  rcases g with ⟨a⟩
  have hsign : star (q8Sign a) * q8Sign a = 1 ∧ q8Sign a * star (q8Sign a) = 1 := by
    unfold q8Sign q8SignInt
    split_ifs <;> simp
  have hbase : ∀ p : Fin 4, q8Base p * star (q8Base p) = 1 ∧ star (q8Base p) * q8Base p = 1 := by
    intro p
    fin_cases p <;> constructor <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        simp [q8Base, pauliI, pauliJ, pauliK, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two])
  obtain ⟨hbr, hbl⟩ := hbase ⟨a.val / 2, by omega⟩
  constructor
  · change q8Mat a * star (q8Mat a) = 1
    unfold q8Mat
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign.2, one_smul, hbr]
  · change star (q8Mat a) * q8Mat a = 1
    unfold q8Mat
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign.1, one_smul, hbl]

/-- Every matrix in the image of `q8Rep` has determinant `1` (hence `Q₈ ⊂ SU(2)`). -/
theorem q8Rep_det_one (g : Q8) : Matrix.det (q8Rep g) = 1 := by
  rcases g with ⟨a⟩
  change Matrix.det (q8Mat a) = 1
  unfold q8Mat
  rw [Matrix.det_smul, Fintype.card_fin]
  have hsign2 : q8Sign a ^ 2 = 1 := by
    unfold q8Sign q8SignInt
    split_ifs <;> norm_num
  have hbase_det : ∀ p : Fin 4, Matrix.det (q8Base p) = 1 := by
    intro p
    fin_cases p <;> simp [q8Base, pauliI, pauliJ, pauliK, Matrix.det_fin_two]
  rw [hsign2, hbase_det, one_mul]

/-- **Elementary 2×2 Schur Commutant Lemma:**
    Any `2 × 2` complex matrix commuting with both `iσ₃` (`pauliI`) and `iσ₂` (`pauliJ`)
    is a scalar multiple of the identity `1`. Shared by both `q8Rep_isIrred` and
    `su2FundRep_isIrred`. -/
theorem commutes_with_pauli_ij_eq_scalar (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hI : pauliI * T = T * pauliI)
    (hJ : pauliJ * T = T * pauliJ) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI01 := congrFun (congrFun hI 0) 1
  have hI10 := congrFun (congrFun hI 1) 0
  have hJ01 := congrFun (congrFun hJ 0) 1
  simp only [pauliI, pauliJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] at hI01 hI10 hJ01
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hT01 : T 0 1 = 0 := by
    have hmul : (2 : ℂ) * Complex.I * T 0 1 = 0 := by linear_combination hI01
    exact (mul_eq_zero.mp hmul).resolve_left h2I
  have hT10 : T 1 0 = 0 := by
    have hmul : (2 : ℂ) * Complex.I * T 1 0 = 0 := by linear_combination -hI10
    exact (mul_eq_zero.mp hmul).resolve_left h2I
  have hT11 : T 1 1 = T 0 0 := hJ01
  refine ⟨T 0 0, ?_⟩
  ext r c
  fin_cases r <;> fin_cases c <;> simp [hT01, hT10, hT11]

/-- **Irreducibility of the 2D `Q₈` Representation:**
    Every self-intertwiner of `q8Rep` is a scalar multiple of `1`. -/
theorem q8Rep_isIrred (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ∀ g : Q8, q8Rep g * T = T * q8Rep g) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI : pauliI * T = T * pauliI := by
    simpa [q8Rep, q8Mat, q8Sign, q8SignInt, q8Base] using hcomm ⟨2⟩
  have hJ : pauliJ * T = T * pauliJ := by
    simpa [q8Rep, q8Mat, q8Sign, q8SignInt, q8Base] using hcomm ⟨4⟩
  exact commutes_with_pauli_ij_eq_scalar T hI hJ

/-- **Concrete 2D Non-Abelian Schur Matrix-Coefficient Orthogonality on `Q₈`:**
    Direct instantiation of `OSHilbertAndPeterWeyl.schur_matrix_coeff_orthogonality_discrete`
    on `q8Rep`:
    `(∑ g : Q8, q8Rep g i j * star (q8Rep g k l)) / (Fintype.card Q8 : ℂ) = if i = k ∧ j = l then 1 / 2 else 0`. -/
theorem q8Rep_matrix_coeff_orthogonality (i j k l : Fin 2) :
    (∑ g : Q8, q8Rep g i j * star (q8Rep g k l)) / (Fintype.card Q8 : ℂ) =
      if i = k ∧ j = l then (1 : ℂ) / 2 else 0 := by
  simpa using schur_matrix_coeff_orthogonality_discrete (G := Q8) (d := 2) (by decide)
    q8Rep_isUnitary q8Rep_isIrred i j k l

/-- **Concrete 2D Non-Abelian Irreducible Character Normalization on `Q₈`:**
    Direct instantiation of `OSHilbertAndPeterWeyl.schur_character_self_inner` on `q8Rep`
    with `CompactHaar.discreteUniformHaar Q8`:
    `(∑ g : Q8, trace (q8Rep g) * star (trace (q8Rep g))) / (Fintype.card Q8 : ℂ) = 1`. -/
theorem q8Rep_character_self_inner :
    (∑ g : Q8, Matrix.trace (q8Rep g) * star (Matrix.trace (q8Rep g))) / (Fintype.card Q8 : ℂ) = 1 := by
  letI : TopologicalSpace Q8 := ⊥
  haveI : DiscreteTopology Q8 := ⟨rfl⟩
  haveI : IsTopologicalGroup Q8 :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  haveI : BorelSpace Q8 := ⟨by
    apply le_antisymm
    · intro s _
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
    · intro s _
      exact DiscreteMeasurableSpace.forall_measurableSet s⟩
  have hint : HaarMatrixIntegrable (discreteUniformHaar Q8) q8Rep q8Rep := by
    intro a b c e
    exact Integrable.of_finite
  rw [← integral_discreteUniformHaar_complex]
  exact schur_character_self_inner (discreteUniformHaar Q8) (d := 2) (by decide)
    q8Rep_isUnitary hint q8Rep_isIrred

end Q8Representation

-- ============================================================================
-- 2. Concrete SU(2) Matrix Group (SU2Mat) & Fundamental 2D Unitary Rep
-- ============================================================================

section SU2MatrixGroup

/-- Concrete `SU(2)` matrix group: `2 × 2` complex unitary matrices of determinant `1`. -/
@[ext]
structure SU2Mat where
  val : Matrix (Fin 2) (Fin 2) ℂ
  unitary_right : val * star val = 1
  unitary_left : star val * val = 1
  det_eq_one : Matrix.det val = 1

instance : Group SU2Mat where
  one := ⟨1, by simp, by simp, Matrix.det_one⟩
  mul A B :=
    { val := A.val * B.val
      unitary_right := by
        rw [star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A.val, B.unitary_right,
          Matrix.mul_one, A.unitary_right]
      unitary_left := by
        rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star A.val), A.unitary_left,
          Matrix.one_mul, B.unitary_left]
      det_eq_one := by
        rw [Matrix.det_mul, A.det_eq_one, B.det_eq_one, mul_one] }
  inv A :=
    { val := star A.val
      unitary_right := by rw [star_star]; exact A.unitary_left
      unitary_left := by rw [star_star]; exact A.unitary_right
      det_eq_one := by
        rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, A.det_eq_one, star_one] }
  mul_assoc A B C := by
    ext i j
    exact congrFun (congrFun (Matrix.mul_assoc A.val B.val C.val) i) j
  one_mul A := by
    ext i j
    exact congrFun (congrFun (Matrix.one_mul A.val) i) j
  mul_one A := by
    ext i j
    exact congrFun (congrFun (Matrix.mul_one A.val) i) j
  inv_mul_cancel A := by
    ext i j
    exact congrFun (congrFun A.unitary_left i) j

/-- Faithful 2D fundamental matrix representation of `SU2Mat`. -/
def su2FundRep : SU2Mat →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := SU2Mat.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Group homomorphism embedding the finite quaternion group `Q₈` into `SU2Mat`. -/
def q8ToSU2 : Q8 →* SU2Mat where
  toFun g := ⟨q8Rep g, (q8Rep_isUnitary g).1, (q8Rep_isUnitary g).2, q8Rep_det_one g⟩
  map_one' := by
    ext i j
    exact congrFun (congrFun q8Rep.map_one i) j
  map_mul' a b := by
    ext i j
    exact congrFun (congrFun (q8Rep.map_mul a b) i) j

/-- The fundamental 2D representation of `SU2Mat` is unitary. -/
theorem su2FundRep_isUnitary : IsUnitaryRep su2FundRep :=
  fun g => ⟨g.unitary_right, g.unitary_left⟩

/-- **Irreducibility of the Fundamental 2D `SU(2)` Representation:**
    Every self-intertwiner of `su2FundRep` is a scalar multiple of `1`, proved by
    restricting to the two Pauli generators `iσ₃, iσ₂ ∈ SU2Mat` via `q8ToSU2`. -/
theorem su2FundRep_isIrred (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hcomm : ∀ g : SU2Mat, su2FundRep g * T = T * su2FundRep g) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hI : pauliI * T = T * pauliI := by
    simpa [su2FundRep, q8ToSU2, q8Rep, q8Mat, q8Sign, q8SignInt, q8Base] using hcomm (q8ToSU2 ⟨2⟩)
  have hJ : pauliJ * T = T * pauliJ := by
    simpa [su2FundRep, q8ToSU2, q8Rep, q8Mat, q8Sign, q8SignInt, q8Base] using hcomm (q8ToSU2 ⟨4⟩)
  exact commutes_with_pauli_ij_eq_scalar T hI hJ

private lemma conj_exp_real_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj]
  simp

private lemma conj_exp_neg_real_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (-((θ : ℂ) * Complex.I))) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj]
  simp

/-- Diagonal maximal-torus element `diag(e^{iθ}, e^{-iθ}) ∈ SU2Mat`. -/
noncomputable def su2Torus (θ : ℝ) : SU2Mat where
  val := !![Complex.exp ((θ : ℂ) * Complex.I), 0; 0, Complex.exp (-((θ : ℂ) * Complex.I))]
  unitary_right := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        conj_exp_real_mul_I, conj_exp_neg_real_mul_I, ← Complex.exp_add]
  unitary_left := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
        conj_exp_real_mul_I, conj_exp_neg_real_mul_I, ← Complex.exp_add]
  det_eq_one := by
    simp [Matrix.det_fin_two, ← Complex.exp_add]

/-- The maximal torus is a one-parameter subgroup: `su2Torus θ * su2Torus φ = su2Torus (θ + φ)`. -/
theorem su2Torus_add (θ φ : ℝ) : su2Torus θ * su2Torus φ = su2Torus (θ + φ) := by
  apply SU2Mat.ext
  change (su2Torus θ).val * (su2Torus φ).val = (su2Torus (θ + φ)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Torus, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, add_mul]
  exact congrArg Complex.exp (add_comm _ _)

theorem su2Torus_zero : su2Torus 0 = 1 := by
  apply SU2Mat.ext
  change (su2Torus 0).val = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Torus]

theorem su2Torus_inv (θ : ℝ) : (su2Torus θ)⁻¹ = su2Torus (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [su2Torus_add, add_neg_cancel, su2Torus_zero]

/-- **Maximal-Torus Trace Link to `SU2WeylCharacter.su2Char 1`:**
    The matrix trace of the fundamental 2D `SU(2)` representation on the maximal-torus
    element `su2Torus θ = diag(e^{iθ}, e^{-iθ})` equals `(su2Char 1 θ : ℂ) = 2 cos θ`. -/
theorem trace_su2FundRep_su2Torus (θ : ℝ) :
    Matrix.trace (su2FundRep (su2Torus θ)) = (su2Char 1 θ : ℂ) := by
  have htr : Matrix.trace (su2FundRep (su2Torus θ)) =
      Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, su2FundRep, su2Torus]
  rw [htr]
  have hneg : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, su2Char, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

end SU2MatrixGroup

-- ============================================================================
-- 3. End-to-End SU(2) Wilson Transfer-Matrix OS Spectral-Gap Contraction
-- ============================================================================

section SU2WilsonOSContraction

/-- Excited-sector `SU(2)` Wilson character-expansion eigenvalues `u_{k+1}(β)`
    for a finite irrep truncation `K : ℕ`. -/
noncomputable def su2WilsonExcitedLam (β : ℝ) (K : ℕ) : Fin K → ℝ :=
  fun k => wilsonCharRatio β (k.val + 1)

/-- Truncated excited-sector `SU(2)` Wilson correlator `∑_{k < K} w_k * u_{k+1}(β)^t`. -/
noncomputable def su2WilsonExcitedCorr (β : ℝ) {K : ℕ} (w : Fin K → ℝ) (t : ℕ) : ℝ :=
  realSpecCorr w (su2WilsonExcitedLam β K) t

/-- Full truncated `SU(2)` Wilson correlator `w₀ + ∑_{k < K} w_k * u_{k+1}(β)^t`. -/
noncomputable def su2WilsonFullCorr (β : ℝ) (w₀ : ℝ) {K : ℕ} (w : Fin K → ℝ) (t : ℕ) : ℝ :=
  realFullCorr w₀ w (su2WilsonExcitedLam β K) t

/-- **Strong-Coupling `SU(2)` Wilson Vacuum-Orthogonal OS Contraction:**
    For any coupling `0 ≤ β`, nonnegative excited weights `w : Fin K → ℝ`, and any
    vacuum-orthogonal test vector `f : Fin T → ℝ` (`∑ i, f i = 0`), the full truncated
    `SU(2)` Wilson correlator contracts at rate `(Real.exp β - 1) ^ (2 * n)`
    (informative only when `Real.exp β - 1 < 1`, i.e. `β < log 2`). -/
theorem su2Wilson_vacuum_orthog_strong_coupling_contraction {β : ℝ} (hβ : 0 ≤ β)
    (w₀ : ℝ) {K : ℕ} {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (T n : ℕ) {f : Fin T → ℝ} (horth : ∑ i : Fin T, f i = 0) :
    osShiftedQuad (su2WilsonFullCorr β w₀ w) T (2 * n) f ≤
      (Real.exp β - 1) ^ (2 * n) * osShiftedQuad (su2WilsonFullCorr β w₀ w) T 0 f := by
  exact finite_mode_vacuum_orthog_contraction w₀ hw
    (fun k => abs_wilsonCharRatio_le_exp_sub_one hβ (Nat.succ_le_succ (Nat.zero_le k.val)))
    T n horth

/-- Maximum excited-mode contraction rate `max_{k < K} |u_{k+1}(β)|` for a nonempty
    finite irrep truncation `0 < K`. -/
noncomputable def su2WilsonMaxExcitedRate (β : ℝ) {K : ℕ} (hK : 0 < K) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (fun k : Fin K => |wilsonCharRatio β (k.val + 1)|)

/-- The maximal excited contraction rate is nonnegative. -/
theorem su2WilsonMaxExcitedRate_nonneg (β : ℝ) {K : ℕ} (hK : 0 < K) :
    0 ≤ su2WilsonMaxExcitedRate β hK := by
  let k0 : Fin K := ⟨0, hK⟩
  have hle : |wilsonCharRatio β (k0.val + 1)| ≤ su2WilsonMaxExcitedRate β hK :=
    Finset.le_sup' (f := fun k : Fin K => |wilsonCharRatio β (k.val + 1)|) (Finset.mem_univ k0)
  exact le_trans (abs_nonneg _) hle

/-- **Strict All-Coupling Spectral Gap (`r < 1`) for Every `β : ℝ`:**
    For ANY real coupling `β : ℝ` (not restricted to small `β`) and any nonempty finite
    truncation `0 < K`, `su2WilsonMaxExcitedRate β hK < 1`, directly from
    `SU2WeylCharacter.abs_wilsonCharRatio_lt_one`. -/
theorem su2WilsonMaxExcitedRate_lt_one (β : ℝ) {K : ℕ} (hK : 0 < K) :
    su2WilsonMaxExcitedRate β hK < 1 := by
  unfold su2WilsonMaxExcitedRate
  rw [Finset.sup'_lt_iff]
  intro k _
  exact abs_wilsonCharRatio_lt_one β (Nat.succ_le_succ (Nat.zero_le k.val))

/-- Every excited eigenvalue `su2WilsonExcitedLam β K k` is bounded in magnitude by
    `su2WilsonMaxExcitedRate β hK`. -/
theorem abs_su2WilsonExcitedLam_le_maxRate (β : ℝ) {K : ℕ} (hK : 0 < K) (k : Fin K) :
    |su2WilsonExcitedLam β K k| ≤ su2WilsonMaxExcitedRate β hK :=
  Finset.le_sup' (f := fun j : Fin K => |wilsonCharRatio β (j.val + 1)|) (Finset.mem_univ k)

/-- **All-Coupling `SU(2)` Wilson OS Contraction in `OSHilbert` Norm:**
    For ANY real coupling `β : ℝ` and nonempty finite truncation `0 < K`, the excited-sector
    `SU(2)` Wilson transfer matrix contracts strictly (rate `su2WilsonMaxExcitedRate β hK < 1`)
    in the completed `OSHilbert` norm via `OSHilbertAndPeterWeyl.finite_mode_contraction_in_osHilbert_norm`. -/
theorem su2Wilson_all_coupling_contraction_in_osHilbert_norm (β : ℝ) {K : ℕ} (hK : 0 < K)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k) (T n : ℕ) (f : Fin T → ℝ) :
    let F := osHankelForm (su2WilsonExcitedCorr β w) T (realSpecCorr_reflPos hw T)
    osShiftedQuad (su2WilsonExcitedCorr β w) T (2 * n) f ≤
      (su2WilsonMaxExcitedRate β hK) ^ (2 * n) * ‖osToHilbert F (osMk F f)‖ ^ 2 :=
  finite_mode_contraction_in_osHilbert_norm hw (abs_su2WilsonExcitedLam_le_maxRate β hK) T n f

/-- **All-Coupling `SU(2)` Wilson Vacuum-Orthogonal OS Contraction:**
    For ANY real coupling `β : ℝ` and nonempty finite truncation `0 < K`, the full truncated
    `SU(2)` Wilson correlator contracts at strict rate `su2WilsonMaxExcitedRate β hK < 1` on
    the vacuum-orthogonal sector `∑ i, f i = 0`. -/
theorem su2Wilson_all_coupling_vacuum_orthog_contraction (β : ℝ) (w₀ : ℝ) {K : ℕ} (hK : 0 < K)
    {w : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ w k)
    (T n : ℕ) {f : Fin T → ℝ} (horth : ∑ i : Fin T, f i = 0) :
    osShiftedQuad (su2WilsonFullCorr β w₀ w) T (2 * n) f ≤
      (su2WilsonMaxExcitedRate β hK) ^ (2 * n) * osShiftedQuad (su2WilsonFullCorr β w₀ w) T 0 f :=
  finite_mode_vacuum_orthog_contraction w₀ hw (abs_su2WilsonExcitedLam_le_maxRate β hK) T n horth

end SU2WilsonOSContraction

/-! ## Axiom Audits -/

#print axioms q8Rep_isUnitary
#print axioms q8Rep_det_one
#print axioms commutes_with_pauli_ij_eq_scalar
#print axioms q8Rep_isIrred
#print axioms q8Rep_matrix_coeff_orthogonality
#print axioms q8Rep_character_self_inner
#print axioms su2FundRep_isUnitary
#print axioms su2FundRep_isIrred
#print axioms trace_su2FundRep_su2Torus
#print axioms su2Wilson_vacuum_orthog_strong_coupling_contraction
#print axioms su2WilsonMaxExcitedRate_lt_one
#print axioms su2Wilson_all_coupling_contraction_in_osHilbert_norm
#print axioms su2Wilson_all_coupling_vacuum_orthog_contraction

end MathIR.Bridge.CompactGroupOSInstantiation
