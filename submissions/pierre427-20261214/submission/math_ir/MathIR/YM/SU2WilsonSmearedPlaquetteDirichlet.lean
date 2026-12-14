import MathIR.YM.SU2WilsonSlabSurvivalToContinuumBridge
import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge

/-!
  MathIR/YM/SU2WilsonSmearedPlaquetteDirichlet.lean
  -------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Defines exact **gauge-covariant 3D APE / staple spatial link smearing** on any
  `SpatialSlice` (`SU(2)` Wilson lattice) and wires the resulting pre-squaring smeared
  spatial-plaquette observable at fixed physical smearing radius `r₀ > 0`
  (`N_sm(k) = Nat.floor (r₀ / a k) ^ 2` steps) directly into the reconciled continuum
  consumer `SU2WilsonSlabSurvivalToContinuum.wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint`.

  1. **Exact `SU(2)` Cayley–Klein polar projection (`projSU2`):**
     Any real linear combination of `SU(2)` matrices satisfies `IsQuatMat M`
     (`M 1 1 = star (M 0 0)` and `M 1 0 = -star (M 0 1)`), with `M.det = (quatNormSq M : ℂ)`.
     Projecting nonzero `M` by `(Real.sqrt (quatNormSq M))⁻¹ • M` and falling back to the
     unsmeared link `U e` on the measure-zero singular set `quatNormSq M = 0` yields an
     everywhere **gauge-covariant** (`projSU2_gaugeCovariant`) and **measurable**
     (`measurable_projSU2`) map into `SU2Mat`.

  2. **Exact 3D APE / staple link smearing (`apeSmearStep`, `apeSmear`):**
     Combines each spatial link `U e` with all incident spatial plaquette staples
     `(1 - α) • U e + α • ∑ staples` and projects via `projSU2`.
     - `apeSmear_gaugeCovariant`: exact gauge covariance `(apeSmearStep S α)^[n] (gaugeAct S g U) =
       gaugeAct S g ((apeSmearStep S α)^[n] U)` for all `n : ℕ`.
     - `measurable_apeSmear`: measurability on `SpatialConfig S` for all `n : ℕ`.

  3. **Smeared spatial-plaquette observables & continuum consumer wiring:**
     - `smearedSpatialPlaquetteObs S α n p` (bounded by `1`, `IsGaugeInvariantObs`)
     - `smearedSpatialPlaqSumObs S α n` (sum over `S.Plaq`, `IsGaugeInvariantObs`)
     - `smearedSpatialPlaqVec S E α n` (`centeredMark`, orthogonal to `psi0Phys S E`)
     - `wilson_smeared_plaquette_dirichlet_to_continuum_decay`: exposes the exact `O(a)`
       1-step Dirichlet energy premise at fixed physical smearing radius `r₀ > 0`
       (`N_sm(k) = ⌊r₀ / a_k⌋²`) feeding directly into the reflection-positive continuum
       limit with mass gap `≥ mass` and nonvanishing excited state `1/4 ≤ ‖ψ_exc‖²`.

  `what_it_does_not_establish`:
  - Does NOT prove the weak-coupling `O(a)` Dirichlet energy bound
    `oneStepDirichletEnergy ≤ K * a * corr 0` along `β(a) → ∞` (requires UV control down to
    physical smearing scale `r₀`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.ContinuumSchwingerLimitAndMassGap
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet

/-! ## 1. Quaternion-subspace matrices and exact gauge-covariant `SU(2)` projection -/

/-- Real quaternion subspace of `2 × 2` complex matrices (real span of `SU(2)`). -/
def IsQuatMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)

/-- Quaternion coordinate vector `q(M) ∈ ℝ⁴`. -/
def quatCoords (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im]

/-- Squared quaternion norm `|M 0 0|² + |M 0 1|²`. -/
def quatNormSq (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  sqNorm4 (quatCoords M)

theorem quatNormSq_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ quatNormSq M := by
  unfold quatNormSq sqNorm4
  positivity

theorem continuous_quatCoords : Continuous quatCoords := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp (continuous_apply 0))
  · exact Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 0))
  · exact Complex.continuous_im.comp ((continuous_apply 1).comp (continuous_apply 0))

theorem continuous_quatNormSq : Continuous quatNormSq := by
  unfold quatNormSq sqNorm4
  exact (((((continuous_apply 0).comp continuous_quatCoords).pow 2).add
    (((continuous_apply 1).comp continuous_quatCoords).pow 2)).add
    (((continuous_apply 2).comp continuous_quatCoords).pow 2)).add
    (((continuous_apply 3).comp continuous_quatCoords).pow 2)

theorem isQuatMat_of_su2 (U : SU2Mat) : IsQuatMat U.val :=
  ⟨(su2Mat_entries U).1, (su2Mat_entries U).2.1⟩

theorem isQuatMat_zero : IsQuatMat (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> simp

theorem isQuatMat_add {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) (hN : IsQuatMat N) : IsQuatMat (M + N) := by
  constructor <;> simp [hM.1, hM.2, hN.1, hN.2, add_comm]

theorem isQuatMat_smul_real (c : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) : IsQuatMat ((c : ℂ) • M) := by
  constructor <;> simp [hM.1, hM.2]

theorem isQuatMat_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i ∈ s, IsQuatMat (f i)) : IsQuatMat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuatMat_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isQuatMat_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isQuatMat_mul {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) (hN : IsQuatMat N) : IsQuatMat (M * N) := by
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hM.1, hM.2, hN.1, hN.2]

theorem isQuatMat_det_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    M.det = (quatNormSq M : ℂ) := by
  rw [Matrix.det_fin_two, hM.1, hM.2]
  have hq : quatNormSq M = (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 0 1).re ^ 2 + (M 0 1).im ^ 2 := rfl
  have h1 : M 0 0 * star (M 0 0) = (((M 0 0).re ^ 2 + (M 0 0).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, sq]
    · simp [Complex.mul_im, sq]; ring
  have h2 : M 0 1 * -star (M 0 1) = -(((M 0 1).re ^ 2 + (M 0 1).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re, sq]
    · simp [Complex.mul_im, sq]; ring
  rw [hq, h1, h2]
  push_cast
  ring

theorem quatNormSq_gauge_invariant (g₁ g₂ : SU2Mat) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) :
    quatNormSq (g₁.val * M * (g₂⁻¹).val) = quatNormSq M := by
  have hQ : IsQuatMat (g₁.val * M * (g₂⁻¹).val) :=
    isQuatMat_mul (isQuatMat_mul (isQuatMat_of_su2 g₁) hM) (isQuatMat_of_su2 g₂⁻¹)
  have hdet : (g₁.val * M * (g₂⁻¹).val).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, g₁.det_eq_one, (g₂⁻¹).det_eq_one, one_mul, mul_one]
  have hC : (quatNormSq (g₁.val * M * (g₂⁻¹).val) : ℂ) = (quatNormSq M : ℂ) := by
    rw [← isQuatMat_det_eq hQ, ← isQuatMat_det_eq hM, hdet]
  exact_mod_cast hC

private theorem su2Mat_ext {A B : SU2Mat} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only at h; subst h; rfl

/-- Exact `SU(2)` polar projection on quaternion-subspace matrices, with gauge-covariant
fallback `fallback` on the measure-zero singular set `quatNormSq M = 0`. -/
def projSU2 (M : Matrix (Fin 2) (Fin 2) ℂ) (fallback : SU2Mat) : SU2Mat :=
  if h : 0 < quatNormSq M then
    s3ToSU2 ⟨fun i => (Real.sqrt (quatNormSq M))⁻¹ * quatCoords M i, by
      unfold sqNorm4
      have hr : Real.sqrt (quatNormSq M) ^ 2 = quatNormSq M := Real.sq_sqrt h.le
      have hsum :
          quatCoords M 0 ^ 2 + quatCoords M 1 ^ 2 +
            quatCoords M 2 ^ 2 + quatCoords M 3 ^ 2 = quatNormSq M := rfl
      have hfactor :
          ((Real.sqrt (quatNormSq M))⁻¹ * quatCoords M 0) ^ 2 +
            ((Real.sqrt (quatNormSq M))⁻¹ * quatCoords M 1) ^ 2 +
            ((Real.sqrt (quatNormSq M))⁻¹ * quatCoords M 2) ^ 2 +
            ((Real.sqrt (quatNormSq M))⁻¹ * quatCoords M 3) ^ 2 =
          (Real.sqrt (quatNormSq M) ^ 2)⁻¹ *
            (quatCoords M 0 ^ 2 + quatCoords M 1 ^ 2 +
              quatCoords M 2 ^ 2 + quatCoords M 3 ^ 2) := by ring
      rw [hfactor, hsum, hr, inv_mul_cancel₀ h.ne']⟩
  else
    fallback

theorem projSU2_val_of_pos {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M)
    (hpos : 0 < quatNormSq M) (fallback : SU2Mat) :
    (projSU2 M fallback).val = ((Real.sqrt (quatNormSq M))⁻¹ : ℂ) • M := by
  unfold projSU2
  rw [dif_pos hpos]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s3ToSU2, quatCoords, hM.1, hM.2] <;>
    apply Complex.ext <;> simp

theorem projSU2_gaugeCovariant (g₁ g₂ : SU2Mat) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) (fallback : SU2Mat) :
    projSU2 (g₁.val * M * (g₂⁻¹).val) (g₁ * fallback * g₂⁻¹) =
      g₁ * projSU2 M fallback * g₂⁻¹ := by
  have hQ : IsQuatMat (g₁.val * M * (g₂⁻¹).val) :=
    isQuatMat_mul (isQuatMat_mul (isQuatMat_of_su2 g₁) hM) (isQuatMat_of_su2 g₂⁻¹)
  have hnorm := quatNormSq_gauge_invariant g₁ g₂ hM
  by_cases hpos : 0 < quatNormSq M
  · have hpos' : 0 < quatNormSq (g₁.val * M * (g₂⁻¹).val) := hnorm.symm ▸ hpos
    apply su2Mat_ext
    rw [projSU2_val_of_pos hQ hpos', hnorm]
    change _ = g₁.val * (projSU2 M fallback).val * (g₂⁻¹).val
    rw [projSU2_val_of_pos hM hpos, Matrix.mul_smul, Matrix.smul_mul]
  · have hpos' : ¬ 0 < quatNormSq (g₁.val * M * (g₂⁻¹).val) := hnorm.symm ▸ hpos
    unfold projSU2
    rw [dif_neg hpos', dif_neg hpos]

theorem measurable_projSU2 {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {M : X → Matrix (Fin 2) (Fin 2) ℂ} {fb : X → SU2Mat}
    (hM : Continuous M) (hfb : Measurable fb) :
    Measurable (fun x => projSU2 (M x) (fb x)) := by
  have hnorm : Measurable (fun x => quatNormSq (M x)) := (continuous_quatNormSq.comp hM).measurable
  have hcoords : Measurable (fun x => quatCoords (M x)) := (continuous_quatCoords.comp hM).measurable
  have hset : MeasurableSet {x : X | 0 < quatNormSq (M x)} :=
    measurableSet_lt measurable_const hnorm
  have hq : Measurable (fun x =>
      (fun i : Fin 4 => (Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) i)) := by
    refine measurable_pi_lambda _ fun i => ?_
    exact ((Real.continuous_sqrt.measurable.comp hnorm).inv).mul
      ((continuous_apply i).measurable.comp hcoords)
  let normVec : X → S3 := fun x =>
    if h : 0 < quatNormSq (M x) then
      ⟨fun i => (Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) i, by
        unfold sqNorm4
        have hr : Real.sqrt (quatNormSq (M x)) ^ 2 = quatNormSq (M x) := Real.sq_sqrt h.le
        have hsum :
            quatCoords (M x) 0 ^ 2 + quatCoords (M x) 1 ^ 2 +
              quatCoords (M x) 2 ^ 2 + quatCoords (M x) 3 ^ 2 = quatNormSq (M x) := rfl
        have hfactor :
            ((Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) 0) ^ 2 +
              ((Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) 1) ^ 2 +
              ((Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) 2) ^ 2 +
              ((Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) 3) ^ 2 =
            (Real.sqrt (quatNormSq (M x)) ^ 2)⁻¹ *
              (quatCoords (M x) 0 ^ 2 + quatCoords (M x) 1 ^ 2 +
                quatCoords (M x) 2 ^ 2 + quatCoords (M x) 3 ^ 2) := by ring
        rw [hfactor, hsum, hr, inv_mul_cancel₀ h.ne']⟩
    else su2ToS3 1
  have hnormVec : Measurable normVec := by
    refine Measurable.subtype_mk ?_
    change Measurable (fun x => (normVec x).1)
    have heq : (fun x => (normVec x).1) =
        Set.piecewise {x : X | 0 < quatNormSq (M x)}
          (fun x i => (Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) i)
          (fun _ => (su2ToS3 1).1) := by
      funext x
      dsimp only [normVec, Set.piecewise]
      by_cases h : 0 < quatNormSq (M x) <;> simp [h]
    rw [heq]
    exact Measurable.piecewise hset hq measurable_const
  have hpiece : Measurable (Set.piecewise {x : X | 0 < quatNormSq (M x)}
      (fun x => su2ToS3Homeomorph.symm (normVec x)) fb) :=
    Measurable.piecewise hset (su2ToS3Homeomorph.symm.continuous.measurable.comp hnormVec) hfb
  have hfun : (fun x => projSU2 (M x) (fb x)) =
      Set.piecewise {x : X | 0 < quatNormSq (M x)}
        (fun x => su2ToS3Homeomorph.symm (normVec x)) fb := by
    funext x
    dsimp only [Set.piecewise, projSU2, normVec]
    by_cases h : 0 < quatNormSq (M x)
    · simp only [Set.mem_setOf_eq, h, ↓reduceIte, ↓reduceDIte]; rfl
    · simp only [Set.mem_setOf_eq, h, ↓reduceIte, ↓reduceDIte]
  rw [hfun]
  exact hpiece

/-! ## 2. Exact gauge-covariant 3D APE / staple spatial link smearing -/

/-- Plaquette staple matrix contributing to edge `e` from plaquette `p` on `SpatialSlice S`.
Every nonzero term transforms covariantly as `g (S.src e) * (·) * (g (S.dst e))⁻¹`. -/
def plaqStapleMat (S : SpatialSlice) (U : SpatialConfig S) (e : S.Edge) (p : S.Plaq) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val else 0) +
  (if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val else 0) +
  (if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val else 0) +
  (if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val else 0)

theorem isQuatMat_plaqStapleMat (S : SpatialSlice) (U : SpatialConfig S) (e : S.Edge) (p : S.Plaq) :
    IsQuatMat (plaqStapleMat S U e p) := by
  unfold plaqStapleMat
  refine isQuatMat_add (isQuatMat_add (isQuatMat_add ?_ ?_) ?_) ?_
  · split_ifs; exact isQuatMat_of_su2 _; exact isQuatMat_zero
  · split_ifs; exact isQuatMat_of_su2 _; exact isQuatMat_zero
  · split_ifs; exact isQuatMat_of_su2 _; exact isQuatMat_zero
  · split_ifs; exact isQuatMat_of_su2 _; exact isQuatMat_zero

theorem plaqStapleMat_gaugeCovariant (S : SpatialSlice) (g : GaugeGroup S)
    (U : SpatialConfig S) (e : S.Edge) (p : S.Plaq) :
    plaqStapleMat S (gaugeAct S g U) e p =
      (g (S.src e)).val * plaqStapleMat S U e p * ((g (S.dst e))⁻¹).val := by
  have hmul : ∀ (A B C : SU2Mat), (A * B * C).val = A.val * B.val * C.val := fun _ _ _ => rfl
  have hterm0 :
      (if S.p0 p = e then
        (gaugeAct S g U (S.p3 p) * gaugeAct S g U (S.p2 p) * (gaugeAct S g U (S.p1 p))⁻¹).val
       else 0) =
      (g (S.src e)).val *
        (if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val else 0) *
        ((g (S.dst e))⁻¹).val := by
    split_ifs with h
    · subst h
      rw [← hmul]
      congr 1
      simp only [gaugeAct, mul_inv_rev, inv_inv, S.loop30, S.loop23, S.loop12, S.loop01]
      group
    · simp
  have hterm1 :
      (if S.p1 p = e then
        ((gaugeAct S g U (S.p0 p))⁻¹ * gaugeAct S g U (S.p3 p) * gaugeAct S g U (S.p2 p)).val
       else 0) =
      (g (S.src e)).val *
        (if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val else 0) *
        ((g (S.dst e))⁻¹).val := by
    split_ifs with h
    · subst h
      rw [← hmul]
      congr 1
      simp only [gaugeAct, mul_inv_rev, inv_inv, S.loop01, S.loop30, S.loop23, S.loop12]
      group
    · simp
  have hterm2 :
      (if S.p2 p = e then
        ((gaugeAct S g U (S.p3 p))⁻¹ * gaugeAct S g U (S.p0 p) * gaugeAct S g U (S.p1 p)).val
       else 0) =
      (g (S.src e)).val *
        (if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val else 0) *
        ((g (S.dst e))⁻¹).val := by
    split_ifs with h
    · subst h
      rw [← hmul]
      congr 1
      simp only [gaugeAct, mul_inv_rev, inv_inv, S.loop23, S.loop30, S.loop01, S.loop12]
      group
    · simp
  have hterm3 :
      (if S.p3 p = e then
        (gaugeAct S g U (S.p0 p) * gaugeAct S g U (S.p1 p) * (gaugeAct S g U (S.p2 p))⁻¹).val
       else 0) =
      (g (S.src e)).val *
        (if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val else 0) *
        ((g (S.dst e))⁻¹).val := by
    split_ifs with h
    · subst h
      rw [← hmul]
      congr 1
      simp only [gaugeAct, mul_inv_rev, inv_inv, S.loop30, S.loop01, S.loop12, S.loop23]
      group
    · simp
  unfold plaqStapleMat
  rw [hterm0, hterm1, hterm2, hterm3]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- Weighted link + staple sum `M_e(U) = (1 - α) U_e + α ∑_p staple_p(U, e)`. -/
def apeStapleSumMat (S : SpatialSlice) (α : ℝ) (U : SpatialConfig S) (e : S.Edge) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - α : ℝ) : ℂ) • (U e).val + (α : ℂ) • ∑ p : S.Plaq, plaqStapleMat S U e p

theorem isQuatMat_apeStapleSumMat (S : SpatialSlice) (α : ℝ) (U : SpatialConfig S) (e : S.Edge) :
    IsQuatMat (apeStapleSumMat S α U e) :=
  isQuatMat_add (isQuatMat_smul_real (1 - α) (isQuatMat_of_su2 (U e)))
    (isQuatMat_smul_real α (isQuatMat_sum Finset.univ fun p _ => isQuatMat_plaqStapleMat S U e p))

theorem apeStapleSumMat_gaugeCovariant (S : SpatialSlice) (α : ℝ) (g : GaugeGroup S)
    (U : SpatialConfig S) (e : S.Edge) :
    apeStapleSumMat S α (gaugeAct S g U) e =
      (g (S.src e)).val * apeStapleSumMat S α U e * ((g (S.dst e))⁻¹).val := by
  unfold apeStapleSumMat
  have hsum :
      ∑ p : S.Plaq, plaqStapleMat S (gaugeAct S g U) e p =
        (g (S.src e)).val * (∑ p : S.Plaq, plaqStapleMat S U e p) * ((g (S.dst e))⁻¹).val := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ => plaqStapleMat_gaugeCovariant S g U e p
  rw [hsum]
  change ((1 - α : ℝ) : ℂ) • ((g (S.src e)).val * (U e).val * ((g (S.dst e))⁻¹).val) + _ = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- One gauge-covariant 3D APE / staple link-smearing step on `SpatialConfig S`. -/
def apeSmearStep (S : SpatialSlice) (α : ℝ) (U : SpatialConfig S) : SpatialConfig S :=
  fun e => projSU2 (apeStapleSumMat S α U e) (U e)

/-- `n`-step iterated 3D APE / staple link smearing. -/
def apeSmear (S : SpatialSlice) (α : ℝ) (n : ℕ) (U : SpatialConfig S) : SpatialConfig S :=
  (apeSmearStep S α)^[n] U

theorem apeSmearStep_gaugeCovariant (S : SpatialSlice) (α : ℝ) (g : GaugeGroup S)
    (U : SpatialConfig S) :
    apeSmearStep S α (gaugeAct S g U) = gaugeAct S g (apeSmearStep S α U) := by
  funext e
  unfold apeSmearStep
  rw [apeStapleSumMat_gaugeCovariant S α g U e]
  exact projSU2_gaugeCovariant (g (S.src e)) (g (S.dst e))
    (isQuatMat_apeStapleSumMat S α U e) (U e)

theorem apeSmear_gaugeCovariant (S : SpatialSlice) (α : ℝ) (n : ℕ) (g : GaugeGroup S)
    (U : SpatialConfig S) :
    apeSmear S α n (gaugeAct S g U) = gaugeAct S g (apeSmear S α n U) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold apeSmear at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      apeSmearStep_gaugeCovariant]

private theorem continuous_su2Mat_val : Continuous SU2Mat.val := by
  have heq : SU2Mat.val = fun U : SU2Mat => (s3ToSU2 (su2ToS3 U)).val := by
    funext U
    exact congrArg SU2Mat.val (su2ToS3Homeomorph.left_inv U).symm
  rw [heq]
  have hs3 : Continuous (fun q : S3 => (s3ToSU2 q).val) := by
    refine continuous_matrix fun i j => ?_
    have hc : ∀ k : Fin 4, Continuous (fun q : S3 => q.1 k) :=
      fun k => (continuous_apply k).comp continuous_subtype_val
    have hmk : ∀ (f g : S3 → ℝ), Continuous f → Continuous g →
        Continuous (fun q : S3 => (⟨f q, g q⟩ : ℂ)) := by
      intro f g hf hg
      have h : (fun q : S3 => (⟨f q, g q⟩ : ℂ)) = fun q => (f q : ℂ) + (g q : ℂ) * Complex.I := by
        funext q; apply Complex.ext <;> simp
      rw [h]
      exact (Complex.continuous_ofReal.comp hf).add
        ((Complex.continuous_ofReal.comp hg).mul continuous_const)
    fin_cases i <;> fin_cases j <;> simp [s3ToSU2]
    · exact hmk _ _ (hc 0) (hc 1)
    · exact hmk _ _ (hc 2) (hc 3)
    · exact hmk _ _ (hc 2).neg (hc 3)
    · exact hmk _ _ (hc 0) (hc 1).neg
  exact hs3.comp su2ToS3Homeomorph.continuous

theorem continuous_plaqStapleMat (S : SpatialSlice) (e : S.Edge) (p : S.Plaq) :
    Continuous (fun U : SpatialConfig S => plaqStapleMat S U e p) := by
  unfold plaqStapleMat
  refine (((?_: Continuous _).add ?_).add ?_).add ?_
  · split_ifs
    · exact continuous_su2Mat_val.comp
        (((continuous_apply (S.p3 p)).mul (continuous_apply (S.p2 p))).mul
          (continuous_apply (S.p1 p)).inv)
    · exact continuous_const
  · split_ifs
    · exact continuous_su2Mat_val.comp
        (((continuous_apply (S.p0 p)).inv.mul (continuous_apply (S.p3 p))).mul
          (continuous_apply (S.p2 p)))
    · exact continuous_const
  · split_ifs
    · exact continuous_su2Mat_val.comp
        (((continuous_apply (S.p3 p)).inv.mul (continuous_apply (S.p0 p))).mul
          (continuous_apply (S.p1 p)))
    · exact continuous_const
  · split_ifs
    · exact continuous_su2Mat_val.comp
        (((continuous_apply (S.p0 p)).mul (continuous_apply (S.p1 p))).mul
          (continuous_apply (S.p2 p)).inv)
    · exact continuous_const

theorem continuous_apeStapleSumMat (S : SpatialSlice) (α : ℝ) (e : S.Edge) :
    Continuous (fun U : SpatialConfig S => apeStapleSumMat S α U e) := by
  unfold apeStapleSumMat
  exact ((continuous_su2Mat_val.comp (continuous_apply e)).const_smul ((1 - α : ℝ) : ℂ)).add
    ((continuous_finsetSum Finset.univ fun p _ =>
      continuous_plaqStapleMat S e p).const_smul (α : ℂ))

theorem measurable_apeSmearStep (S : SpatialSlice) (α : ℝ) :
    Measurable (apeSmearStep S α) := by
  refine measurable_pi_lambda _ fun e => ?_
  exact measurable_projSU2 (continuous_apeStapleSumMat S α e)
    (measurable_pi_apply e)

theorem measurable_apeSmear (S : SpatialSlice) (α : ℝ) (n : ℕ) :
    Measurable (apeSmear S α n) := by
  induction n with
  | zero => exact measurable_id
  | succ k ih =>
    unfold apeSmear at ih ⊢
    rw [Function.iterate_succ']
    exact (measurable_apeSmearStep S α).comp ih

/-! ## 3. Smeared spatial-plaquette observables and continuum consumer wiring -/

/-- Single pre-squaring `n`-step APE-smeared spatial plaquette observable
`½ Re tr U_p^{(n)}`. -/
def smearedSpatialPlaquetteObs (S : SpatialSlice) (α : ℝ) (n : ℕ) (p : S.Plaq) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun := fun U => halfReTr (plaqHolonomy S (apeSmear S α n U) p)
  measurable' :=
    (measurable_halfReTr.comp (measurable_plaqHolonomy S p)).comp (measurable_apeSmear S α n)
  bounded' := ⟨1, fun U => abs_le.mpr (halfReTr_mem_Icc (plaqHolonomy S (apeSmear S α n U) p))⟩

theorem smearedSpatialPlaquetteObs_gaugeInvariant (S : SpatialSlice) (α : ℝ) (n : ℕ) (p : S.Plaq) :
    IsGaugeInvariantObs S (smearedSpatialPlaquetteObs S α n p) := by
  intro g U
  change halfReTr (plaqHolonomy S (apeSmear S α n (gaugeAct S g U)) p) = _
  rw [apeSmear_gaugeCovariant]
  exact halfReTr_plaqHolonomy_gauge_invariant S g (apeSmear S α n U) p

/-- Zero-momentum spatial sum of pre-squaring `n`-step APE-smeared spatial plaquettes
`∑_{p ∈ S.Plaq} ½ Re tr U_p^{(n)}`. -/
def smearedSpatialPlaqSumObs (S : SpatialSlice) (α : ℝ) (n : ℕ) :
    BoundedMeasurableObs (SpatialConfig S) where
  toFun := fun U => ∑ p : S.Plaq, smearedSpatialPlaquetteObs S α n p U
  measurable' := Finset.measurable_sum Finset.univ fun p _ =>
    (smearedSpatialPlaquetteObs S α n p).measurable'
  bounded' := by
    refine ⟨(Fintype.card S.Plaq : ℝ), fun U => ?_⟩
    calc |∑ p : S.Plaq, smearedSpatialPlaquetteObs S α n p U|
        ≤ ∑ p : S.Plaq, |smearedSpatialPlaquetteObs S α n p U| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : S.Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ =>
          abs_le.mpr (halfReTr_mem_Icc (plaqHolonomy S (apeSmear S α n U) p))
      _ = (Fintype.card S.Plaq : ℝ) := by simp

theorem smearedSpatialPlaqSumObs_gaugeInvariant (S : SpatialSlice) (α : ℝ) (n : ℕ) :
    IsGaugeInvariantObs S (smearedSpatialPlaqSumObs S α n) := by
  intro g U
  change ∑ p : S.Plaq, smearedSpatialPlaquetteObs S α n p (gaugeAct S g U) =
    ∑ p : S.Plaq, smearedSpatialPlaquetteObs S α n p U
  exact Finset.sum_congr rfl fun p _ => smearedSpatialPlaquetteObs_gaugeInvariant S α n p g U

/-- Centered gauge-invariant vector in `physSubspace S` associated to the `n`-step
APE-smeared spatial plaquette sum. -/
def smearedSpatialPlaqVec (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (α : ℝ) (n : ℕ) : physSubspace S :=
  centeredMark S E (smearedSpatialPlaqSumObs S α n)
    (smearedSpatialPlaqSumObs_gaugeInvariant S α n)

theorem smearedSpatialPlaqVec_orth (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (α : ℝ) (n : ℕ) :
    ⟪psi0Phys S E, smearedSpatialPlaqVec S E α n⟫ = 0 :=
  centeredMark_orth S E (smearedSpatialPlaqSumObs S α n)
    (smearedSpatialPlaqSumObs_gaugeInvariant S α n)

/-- **Phase 2 continuum consumer for pre-squaring smeared spatial plaquettes:**
At fixed physical smearing radius `r₀ > 0` (`N_sm(k) = Nat.floor (r₀ / a k) ^ 2` APE steps),
cofinal `O(a)` 1-step Dirichlet energy control together with dense late-time envelopes
yields a reflection-positive continuum limit with mass gap `≥ mass` and nonvanishing
excited state `1/4 ≤ ‖ψ_exc‖²`. -/
theorem wilson_smeared_plaquette_dirichlet_to_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {α r₀ σ b K mass : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hLag : ∀ k, 1 ≤ lag k)
    (hNonzero : ∀ k, smearedSpatialPlaqVec (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2) ≠ 0)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      let v := smearedSpatialPlaqVec (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2)
      (oneStepDirichletEnergy (S k) (E k) v ≤ K * a k * corr (S k) (E k) v 0) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let v := fun k => smearedSpatialPlaqVec (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) :=
  wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint S hβ E
    (fun k => smearedSpatialPlaqVec (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2))
    D lag hσ hb hK hMass ha ha_zero
    (fun k => smearedSpatialPlaqVec_orth (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2))
    hNonzero hLag hJoint

#print axioms projSU2_gaugeCovariant
#print axioms measurable_projSU2
#print axioms apeSmear_gaugeCovariant
#print axioms measurable_apeSmear
#print axioms smearedSpatialPlaquetteObs_gaugeInvariant
#print axioms smearedSpatialPlaqSumObs_gaugeInvariant
#print axioms smearedSpatialPlaqVec_orth
#print axioms wilson_smeared_plaquette_dirichlet_to_continuum_decay

end MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
