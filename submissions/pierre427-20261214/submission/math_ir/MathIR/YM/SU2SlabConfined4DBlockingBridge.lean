/-
  MathIR/YM/SU2SlabConfined4DBlockingBridge.lean
  ----------------------------------------------
  P0 4D Spacetime-Smeared Gauge-Covariant Slab-Confined Blocking Bridge (2026-12-02, Lean 4.32.0):
  1. **Section 1 — Measurable `SU(2)` Polar Projection (`su2PolarProj`, `su2MatPolarProj`):**
     - Exact quaternion/Cayley–Klein polar projection `q ↦ q / ‖q‖` (defaulting to `1` at `q = 0`)
       into `SU2Mat`, reusing `SU2HaarWeylPushforward.S3`, `sqNorm4`, `s3ToSU2`, `su2ToS3`.
     - Proved: `measurable_su2PolarProj`, left/right `SU(2)`-equivariance on regular Cayley–Klein
       matrices (`su2MatPolarProj_equivariant`), positive-scalar idempotence
       (`su2MatPolarProj_smul_su2`), and constant-sum invariance (`su2MatPolarProj_sum_const`).
  2. **Section 2 — 1-Step `2⁴` Slab-Confined Gauge-Covariant Blocking (`slabBlockStep`, Option I):**
     - On a 2-slice temporal slab `Cfg (2 * L) × Cfg (2 * L)` (`[2K, 2K+1]` in temporal gauge),
       averages the 8 transverse offsets `δ_⊥ ∈ {0, 1}³` inside `[2X, 2X+1]³ × {0, 1}` via
       covariant L-paths and projects to `SU2Mat` via `su2MatPolarProj`.
     - Proved: `measurable_slabBlockStep`, exact 3D spatial gauge covariance
       (`slabBlockStep_gauge_covariant`), and exact 2-step parallel transport on constant fields
       (`slabBlockStep_constant_field`).
  3. **Section 3 — Recursive Dyadic Tower `slabBlockTower`, Exact Nesting, Zero-Leakage Slab
     Confinement, Stationary Slab Path Measure & Transfer Positivity, and Option II Halo Bound:**
     - Zero-cast recursive dyadic tower `slabBlockTower` (`Φ_{j+1} = slabBlockMultiStep ∘ Φ_j`).
     - Proved: `measurable_slabBlockTower`, exact factorization (`slabBlockTower_succ_eq`),
       exact σ-algebra nesting (`slabSigma_antitone : j ≤ k → slabSigma k ≤ slabSigma j` via
       `MeasurableSpace.comap_comp`), exact zero-leakage temporal slab confinement
       (`slabBlockTower_slab_confinement`: coarse slice `K` at scale `j` depends ONLY on fine
       slices in `[K * 2^j, (K + 1) * 2^j - 1]`), stationary Markov slab path law
       `slabPathMeasure E n` (`IsProbabilityMeasure`, exact slice-0 marginal `groundStateMeasure E`,
       exact variance preservation for slice-0 observables, nested Pythagorean decomposition on
       `slabSigma`), positivity of the even powers of the slice Doob operator (`doobMarkovOp_two_pow_psd`), and
       the Option II geometric halo containment identity (`optionII_halo_sum`).

  Status: exploratory_research (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `native_decide`,
  zero `implemented_by`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  classification: derived_lemma (measurable SU(2) polar projection, 1-step 2^4 slab-confined
    gauge-covariant blocking, recursive dyadic tower with exact nesting, zero-leakage temporal
    slab confinement, stationary slab path law, and positivity of the even powers of the slice Doob operator).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT derive the running effective action `S_eff^(j)(β_j)` or asymptotic-freedom
    coupling flow `β_j ≈ β - (11 / (3π²)) j ln 2` under `slabBlockTower`.
  - Does NOT prove nonlinear 4D SU(2) small-field slab HGR contraction `ρ_slab(j) ≤ 1/2`
    or scale-`j` fibre Poincaré coercivity constants.
  - Does NOT prove the non-Abelian terminal coarse spectral gap `C_term = O(1)` on `V_terminal`.
  - Does NOT construct the continuum 4D SU(2) Yang–Mills theory or prove the mass gap
    (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.VacuumThreeSliceLawWitness
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2MultiscaleEigenDyadicCompressionBridge
import MathIR.YM.SU2ExitAssistedPoincareAndSlabHGRBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR

namespace MathIR.YM.SU2SlabConfined4DBlocking

noncomputable section

-- ============================================================================
-- Section 1: Measurable SU(2) Polar Projection (`su2PolarProj`, `su2MatPolarProj`)
-- ============================================================================

section SU2PolarProjection

/-- Cayley–Klein matrix constructed from a real 4-vector `q : Fin 4 → ℝ`:
    `[[q₀ + i q₁, q₂ + i q₃], [-q₂ + i q₃, q₀ - i q₁]]`. -/
def quatToMat (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q 0, q 1⟩, ⟨q 2, q 3⟩; ⟨-q 2, q 3⟩, ⟨q 0, -q 1⟩]

/-- Extract the 4 real Cayley–Klein coordinates `(Re A₀₀, Im A₀₀, Re A₀₁, Im A₀₁)`
    of a `2 × 2` complex matrix `A`. -/
def matToQuat (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im]

/-- Predicate characterizing real-linear combinations of `SU(2)` matrices
    (the 4D real algebra `ℍ ↪ M₂(ℂ)`). -/
def IsCayleyKlein (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A 1 1 = star (A 0 0) ∧ A 1 0 = -star (A 0 1)

lemma sqNorm4_nonneg (q : Fin 4 → ℝ) : 0 ≤ sqNorm4 q :=
  MathIR.YM.SU2HaarWeylPushforward.sqNorm4_nonneg q

lemma sqNorm4_pos_of_ne_zero {q : Fin 4 → ℝ} (hq : sqNorm4 q ≠ 0) : 0 < sqNorm4 q :=
  lt_of_le_of_ne (sqNorm4_nonneg q) hq.symm

lemma continuous_sqNorm4 : Continuous sqNorm4 :=
  MathIR.YM.SU2HaarWeylPushforward.continuous_sqNorm4

lemma matToQuat_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    matToQuat (∑ i ∈ s, f i) = ∑ i ∈ s, matToQuat (f i) := by
  funext k
  fin_cases k <;>
    (simp only [matToQuat, Finset.sum_apply, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]; rfl)

lemma matToQuat_su2 (U : SU2Mat) : matToQuat U.val = (su2ToS3 U).1 := by
  funext k
  fin_cases k <;> rfl

lemma isCayleyKlein_su2 (U : SU2Mat) : IsCayleyKlein U.val :=
  ⟨(su2Mat_entries U).1, (su2Mat_entries U).2.1⟩

lemma isCayleyKlein_zero : IsCayleyKlein (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> simp

lemma isCayleyKlein_add {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCayleyKlein A) (hB : IsCayleyKlein B) : IsCayleyKlein (A + B) := by
  rcases hA with ⟨hA11, hA10⟩
  rcases hB with ⟨hB11, hB10⟩
  constructor
  · simp [hA11, hB11, star_add]
  · simp [hA10, hB10, star_add]; ring

lemma isCayleyKlein_smul_real {c : ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCayleyKlein A) : IsCayleyKlein ((c : ℂ) • A) := by
  rcases hA with ⟨hA11, hA10⟩
  constructor
  · simp [hA11, star_mul, mul_comm]
  · simp [hA10, star_mul, mul_comm]

lemma isCayleyKlein_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hf : ∀ i ∈ s, IsCayleyKlein (f i)) : IsCayleyKlein (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCayleyKlein_zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact isCayleyKlein_add (hf a (Finset.mem_insert_self a t))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCayleyKlein_mul {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCayleyKlein A) (hB : IsCayleyKlein B) : IsCayleyKlein (A * B) := by
  rcases hA with ⟨hA11, hA10⟩
  rcases hB with ⟨hB11, hB10⟩
  constructor
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA11, hA10, hB11, hB10,
      star_add, star_mul, star_neg, star_star]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA11, hA10, hB11, hB10,
      star_add, star_mul, star_star]
    ring

lemma det_of_isCayleyKlein {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsCayleyKlein A) :
    Matrix.det A = (sqNorm4 (matToQuat A) : ℂ) := by
  rcases hA with ⟨h11, h10⟩
  have hq0 : matToQuat A 0 = (A 0 0).re := rfl
  have hq1 : matToQuat A 1 = (A 0 0).im := rfl
  have hq2 : matToQuat A 2 = (A 0 1).re := rfl
  have hq3 : matToQuat A 3 = (A 0 1).im := rfl
  apply Complex.ext
  · simp only [Matrix.det_fin_two, h11, h10, Complex.sub_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      sqNorm4, hq0, hq1, hq2, hq3]
    ring
  · simp only [Matrix.det_fin_two, h11, h10, Complex.sub_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im]
    ring

/-- Normalized `S³` polar projection on quaternion coordinates `ℝ⁴ → S3`,
    mapping `q ↦ q / ‖q‖` for `q ≠ 0` and defaulting to `su2ToS3 1` at `q = 0`. -/
def normalizeS3 (q : Fin 4 → ℝ) : S3 :=
  if h : sqNorm4 q = 0 then su2ToS3 1
  else
    let r := Real.sqrt (sqNorm4 q)
    ⟨fun i => q i / r, by
      have hpos : 0 < sqNorm4 q := sqNorm4_pos_of_ne_zero h
      have hr2 : r ^ 2 = sqNorm4 q := Real.sq_sqrt hpos.le
      have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      unfold sqNorm4 at hr2 ⊢
      field_simp [hr_ne]
      linarith⟩

/-- Exact `SU(2)` polar projection on quaternion coordinates `ℝ⁴ → SU2Mat`:
    maps `q ↦ q / ‖q‖` (via `s3ToSU2`) for `q ≠ 0`, and defaults to `1` at `q = 0`. -/
def su2PolarProj (q : Fin 4 → ℝ) : SU2Mat :=
  s3ToSU2 (normalizeS3 q)

/-- Matrix-level `SU(2)` polar projection `M₂(ℂ) → SU2Mat` via Cayley–Klein coordinates. -/
def su2MatPolarProj (A : Matrix (Fin 2) (Fin 2) ℂ) : SU2Mat :=
  su2PolarProj (matToQuat A)

lemma measurable_normalizeS3 : Measurable normalizeS3 := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun q : Fin 4 → ℝ => (normalizeS3 q).1)
  have hS : MeasurableSet {q : Fin 4 → ℝ | sqNorm4 q = 0} :=
    (isClosed_eq continuous_sqNorm4 continuous_const).measurableSet
  have hrew : (fun q : Fin 4 → ℝ => (normalizeS3 q).1) =
      fun q => if sqNorm4 q = 0 then (su2ToS3 1).1
        else fun i => q i / Real.sqrt (sqNorm4 q) := by
    funext q
    unfold normalizeS3
    by_cases h : sqNorm4 q = 0
    · simp [h]
    · simp [h]
  rw [hrew]
  refine Measurable.ite hS measurable_const ?_
  refine measurable_pi_lambda _ fun i => ?_
  exact (measurable_pi_apply i).div
    (Real.continuous_sqrt.measurable.comp continuous_sqNorm4.measurable)

/-- **Measurability of `su2PolarProj` (`ℝ⁴ → SU2Mat`).** -/
theorem measurable_su2PolarProj : Measurable su2PolarProj :=
  su2ToS3Homeomorph.continuous_invFun.measurable.comp measurable_normalizeS3

/-- Explicit matrix value of `su2MatPolarProj A` on a regular Cayley–Klein matrix `A`:
    `(su2MatPolarProj A).val = ((√(sqNorm4 (matToQuat A)))⁻¹ : ℂ) • A`. -/
lemma su2MatPolarProj_val_eq_smul {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCayleyKlein A) (hreg : sqNorm4 (matToQuat A) ≠ 0) :
    (su2MatPolarProj A).val = (((Real.sqrt (sqNorm4 (matToQuat A)))⁻¹ : ℝ) : ℂ) • A := by
  unfold su2MatPolarProj su2PolarProj normalizeS3
  rw [dif_neg hreg]
  rcases hA with ⟨h11, h10⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    (simp only [Fin.zero_eta, Fin.mk_one, s3ToSU2, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      div_eq_inv_mul];
     try rw [h11];
     try rw [h10];
     simp [matToQuat, mul_comm])

/-- **Exact Left/Right `SU(2)`-Equivariance of `su2MatPolarProj`:**
    For any `g, h : SU2Mat` and any regular Cayley–Klein matrix `A`
    (`IsCayleyKlein A`, `sqNorm4 (matToQuat A) ≠ 0`):
    `su2MatPolarProj (g.val * A * h.val) = g * su2MatPolarProj A * h`. -/
theorem su2MatPolarProj_equivariant (g h : SU2Mat) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsCayleyKlein A) (hreg : sqNorm4 (matToQuat A) ≠ 0) :
    su2MatPolarProj (g.val * A * h.val) = g * su2MatPolarProj A * h := by
  have hCK : IsCayleyKlein (g.val * A * h.val) :=
    isCayleyKlein_mul (isCayleyKlein_mul (isCayleyKlein_su2 g) hA) (isCayleyKlein_su2 h)
  have hnorm_eq : sqNorm4 (matToQuat (g.val * A * h.val)) = sqNorm4 (matToQuat A) := by
    have hdet : Matrix.det (g.val * A * h.val) = Matrix.det A := by
      rw [Matrix.det_mul, Matrix.det_mul, g.det_eq_one, h.det_eq_one, one_mul, mul_one]
    rw [det_of_isCayleyKlein hCK, det_of_isCayleyKlein hA] at hdet
    exact Complex.ofReal_injective hdet
  have hreg' : sqNorm4 (matToQuat (g.val * A * h.val)) ≠ 0 := by rwa [hnorm_eq]
  apply SU2Mat.ext
  rw [su2MatPolarProj_val_eq_smul hCK hreg', hnorm_eq]
  change (((Real.sqrt (sqNorm4 (matToQuat A)))⁻¹ : ℝ) : ℂ) • (g.val * A * h.val) =
    g.val * (su2MatPolarProj A).val * h.val
  rw [su2MatPolarProj_val_eq_smul hA hreg, Matrix.mul_smul, Matrix.smul_mul]

/-- **Positive-Scalar Idempotence on `SU2Mat`:**
    For every `c > 0` and `g : SU2Mat`, `su2MatPolarProj ((c : ℂ) • g.val) = g`. -/
theorem su2MatPolarProj_smul_su2 {c : ℝ} (hc : 0 < c) (g : SU2Mat) :
    su2MatPolarProj ((c : ℂ) • g.val) = g := by
  have hCK : IsCayleyKlein ((c : ℂ) • g.val) := isCayleyKlein_smul_real (isCayleyKlein_su2 g)
  have hnorm : sqNorm4 (matToQuat ((c : ℂ) • g.val)) = c ^ 2 := by
    have hdet : Matrix.det ((c : ℂ) • g.val) = (c : ℂ) ^ 2 := by
      rw [Matrix.det_smul, Fintype.card_fin, g.det_eq_one, mul_one]
    rw [det_of_isCayleyKlein hCK] at hdet
    exact Complex.ofReal_injective (by simpa using hdet)
  have hreg : sqNorm4 (matToQuat ((c : ℂ) • g.val)) ≠ 0 := by
    rw [hnorm]; positivity
  apply SU2Mat.ext
  rw [su2MatPolarProj_val_eq_smul hCK hreg, hnorm, Real.sqrt_sq hc.le, smul_smul]
  have hinv : ((c⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  rw [hinv, one_smul]

/-- **Constant-Sum Invariance on `SU2Mat`:**
    For any nonempty finite index set `s` and `g : SU2Mat`,
    `su2MatPolarProj (∑ _ ∈ s, g.val) = g`. -/
theorem su2MatPolarProj_sum_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : SU2Mat) :
    su2MatPolarProj (∑ _ ∈ s, g.val) = g := by
  rw [Finset.sum_const]
  have hsmul : s.card • g.val = ((s.card : ℝ) : ℂ) • g.val := by
    ext i j; simp
  rw [hsmul]
  exact su2MatPolarProj_smul_su2 (Nat.cast_pos.mpr hs.card_pos) g

end SU2PolarProjection

-- ============================================================================
-- Section 2: 1-Step `2⁴` Slab-Confined Gauge-Covariant Blocking (`slabBlockStep`)
-- ============================================================================

section SlabBlockStep

/-- First transverse spatial axis to `d : Fin 3` (cyclic). -/
def transAxis1 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

/-- Second transverse spatial axis to `d : Fin 3` (cyclic). -/
def transAxis2 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

/-- Commutativity of `shiftSite` along any two axes `a, b : Fin 3`. -/
lemma shiftSite_comm {L : ℕ} [NeZero L] (p : Fin L × Fin L × Fin L)
    (a b : Fin 3) (m n : ℕ) :
    shiftSite (shiftSite p a m) b n = shiftSite (shiftSite p b n) a m := by
  fin_cases a <;> fin_cases b <;>
    simp only [shiftSite, add_right_comm]

/-- Optional single-link step along axis `d` (`U (p, d)` if `b = true`, `1` if `b = false`). -/
def stepOpt {L : ℕ} [NeZero L] (U : SpatialConfig (spatialTorus3D L))
    (p : Fin L × Fin L × Fin L) (d : Fin 3) (b : Bool) : SU2Mat :=
  if b then U (p, d) else 1

/-- Indicator integer `1` if `b = true`, `0` if `b = false`. -/
def boolToNat (b : Bool) : ℕ := if b then 1 else 0

/-- 3D spatial gauge transformation acting on `SpatialConfig (spatialTorus3D L)`:
    `(gaugeAct g U) (p, d) = g p * U (p, d) * (g (shiftSite p d 1))⁻¹`. -/
def gaugeAct {L : ℕ} [NeZero L]
    (g : Fin L × Fin L × Fin L → SU2Mat)
    (U : SpatialConfig (spatialTorus3D L)) : SpatialConfig (spatialTorus3D L) :=
  fun e => g e.1 * U e * (g (shiftSite e.1 e.2 1))⁻¹

lemma stepOpt_gaugeAct {L : ℕ} [NeZero L]
    (g : Fin L × Fin L × Fin L → SU2Mat)
    (U : SpatialConfig (spatialTorus3D L))
    (p : Fin L × Fin L × Fin L) (d : Fin 3) (b : Bool) :
    stepOpt (gaugeAct g U) p d b =
      g p * stepOpt U p d b * (g (shiftSite p d (boolToNat b)))⁻¹ := by
  cases b
  · simp [stepOpt, boolToNat, shiftSite_zero]
  · simp [stepOpt, boolToNat, gaugeAct]

/-- Covariant staple path inside the 2-slice temporal slab `S = (U₀, U₁)` for coarse edge `(P, d)`
    and transverse offset `δ = (δ₁, δ₂, δ_t) : Bool × Bool × Bool`:
    selects slice `U_t = if δ_t then U₁ else U₀`, moves along `transAxis1 d` by `δ₁` and
    `transAxis2 d` by `δ₂`, traverses 2 links along `d`, and returns via the inverse L-path. -/
def slabPath (L : ℕ) [NeZero L]
    (S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) (δ : Bool × Bool × Bool) : SU2Mat :=
  let U_t := if δ.2.2 then S.2 else S.1
  let d₁ := transAxis1 d
  let d₂ := transAxis2 d
  let p₀ := scaleSite 2 L P
  let p₁ := shiftSite p₀ d 2
  let p₀_1 := shiftSite p₀ d₁ (boolToNat δ.1)
  let p_off := shiftSite p₀_1 d₂ (boolToNat δ.2.1)
  let p₁_1 := shiftSite p₁ d₁ (boolToNat δ.1)
  let legStart := stepOpt U_t p₀ d₁ δ.1 * stepOpt U_t p₀_1 d₂ δ.2.1
  let seg2 := U_t (p_off, d) * U_t (shiftSite p_off d 1, d)
  let legEnd := stepOpt U_t p₁ d₁ δ.1 * stepOpt U_t p₁_1 d₂ δ.2.1
  legStart * seg2 * legEnd⁻¹

/-- Unnormalized matrix sum over all 8 transverse offsets `δ ∈ {0, 1}³` inside the 2-slice slab. -/
def slabRawSum (L : ℕ) [NeZero L]
    (S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ δ : Bool × Bool × Bool, (slabPath L S P d δ).val

lemma isCayleyKlein_slabRawSum (L : ℕ) [NeZero L]
    (S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) :
    IsCayleyKlein (slabRawSum L S P d) :=
  isCayleyKlein_sum _ _ fun δ _ => isCayleyKlein_su2 (slabPath L S P d δ)

/-- **1-Step `2⁴` Slab-Confined Gauge-Covariant Blocking (`slabBlockStep`, Option I):**
    Maps a 2-slice temporal slab `(U₀, U₁)` on `spatialTorus3D (2 * L)` to a single coarse slice
    on `spatialTorus3D L` via covariant 8-path averaging and `SU(2)` polar projection. -/
def slabBlockStep (L : ℕ) [NeZero L]
    (S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L))) :
    SpatialConfig (spatialTorus3D L) :=
  fun e => su2MatPolarProj (slabRawSum L S e.1 e.2)

lemma measurable_stepOpt {L : ℕ} [NeZero L]
    (p : Fin L × Fin L × Fin L) (d : Fin 3) (b : Bool) :
    Measurable (fun U : SpatialConfig (spatialTorus3D L) => stepOpt U p d b) := by
  cases b
  · exact measurable_const
  · exact measurable_pi_apply (p, d)

lemma measurable_slabPath (L : ℕ) [NeZero L]
    (P : Fin L × Fin L × Fin L) (d : Fin 3) (δ : Bool × Bool × Bool) :
    Measurable (fun S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) =>
      slabPath L S P d δ) := by
  let Sel : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) →
      SpatialConfig (spatialTorus3D (2 * L)) := fun S => if δ.2.2 then S.2 else S.1
  have hsel : Measurable Sel := by
    dsimp only [Sel]
    cases δ.2.2
    · exact measurable_fst
    · exact measurable_snd
  unfold slabPath
  have h1 : Measurable (fun S => stepOpt (Sel S) (scaleSite 2 L P) (transAxis1 d) δ.1) :=
    (measurable_stepOpt _ _ _).comp hsel
  have h2 : Measurable (fun S => stepOpt (Sel S)
      (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat δ.1)) (transAxis2 d) δ.2.1) :=
    (measurable_stepOpt _ _ _).comp hsel
  have h3 : Measurable (fun S => (Sel S)
      (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat δ.1))
        (transAxis2 d) (boolToNat δ.2.1), d)) :=
    (measurable_pi_apply _).comp hsel
  have h4 : Measurable (fun S => (Sel S)
      (shiftSite (shiftSite (shiftSite (scaleSite 2 L P) (transAxis1 d) (boolToNat δ.1))
        (transAxis2 d) (boolToNat δ.2.1)) d 1, d)) :=
    (measurable_pi_apply _).comp hsel
  have h5 : Measurable (fun S => stepOpt (Sel S)
      (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) δ.1) :=
    (measurable_stepOpt _ _ _).comp hsel
  have h6 : Measurable (fun S => stepOpt (Sel S)
      (shiftSite (shiftSite (scaleSite 2 L P) d 2) (transAxis1 d) (boolToNat δ.1))
      (transAxis2 d) δ.2.1) :=
    (measurable_stepOpt _ _ _).comp hsel
  exact ((h1.mul h2).mul (h3.mul h4)).mul (continuous_inv.measurable.comp (h5.mul h6))

/-- **Measurability of `slabBlockStep L`.** -/
theorem measurable_slabBlockStep (L : ℕ) [NeZero L] :
    Measurable (slabBlockStep L) := by
  refine measurable_pi_lambda _ fun e => ?_
  have hrew : (fun S : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)) =>
        slabBlockStep L S e) =
      fun S => su2PolarProj (∑ δ : Bool × Bool × Bool, (su2ToS3 (slabPath L S e.1 e.2 δ)).1) := by
    funext S
    unfold slabBlockStep su2MatPolarProj slabRawSum
    rw [matToQuat_sum]
    congr 1
  rw [hrew]
  refine measurable_su2PolarProj.comp ?_
  refine Finset.measurable_sum _ fun δ _ => ?_
  exact continuous_subtype_val.measurable.comp
    (su2ToS3Homeomorph.continuous_toFun.measurable.comp (measurable_slabPath L e.1 e.2 δ))

/-- Exact gauge covariance of each covariant staple path `slabPath`. -/
lemma slabPath_gaugeAct (L : ℕ) [NeZero L]
    (g : Fin (2 * L) × Fin (2 * L) × Fin (2 * L) → SU2Mat)
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) (δ : Bool × Bool × Bool) :
    slabPath L (gaugeAct g U₀, gaugeAct g U₁) P d δ =
      g (scaleSite 2 L P) * slabPath L (U₀, U₁) P d δ *
        (g (scaleSite 2 L (shiftSite P d 1)))⁻¹ := by
  have hsel : (if δ.2.2 then gaugeAct g U₁ else gaugeAct g U₀) =
      gaugeAct g (if δ.2.2 then U₁ else U₀) := by
    cases δ.2.2 <;> rfl
  dsimp only [slabPath]
  rw [hsel]
  set U_t : SpatialConfig (spatialTorus3D (2 * L)) := if δ.2.2 then U₁ else U₀
  set d₁ := transAxis1 d
  set d₂ := transAxis2 d
  set p₀ := scaleSite 2 L P
  set p₁ := shiftSite p₀ d 2
  set p₀_1 := shiftSite p₀ d₁ (boolToNat δ.1)
  set p_off := shiftSite p₀_1 d₂ (boolToNat δ.2.1)
  set p₁_1 := shiftSite p₁ d₁ (boolToNat δ.1)
  set p₁_off := shiftSite p₁_1 d₂ (boolToNat δ.2.1)
  have hp_end : shiftSite (shiftSite p_off d 1) d 1 = p₁_off := by
    rw [shiftSite_add]
    change shiftSite (shiftSite (shiftSite p₀ d₁ (boolToNat δ.1)) d₂ (boolToNat δ.2.1)) d 2 =
      shiftSite (shiftSite (shiftSite p₀ d 2) d₁ (boolToNat δ.1)) d₂ (boolToNat δ.2.1)
    rw [shiftSite_comm _ d₂ d, shiftSite_comm p₀ d₁ d]
  have hp₁_scale : p₁ = scaleSite 2 L (shiftSite P d 1) := by
    simpa [p₁, p₀] using (shiftSite_scaleSite 2 L P d 1).symm
  rw [stepOpt_gaugeAct g U_t p₀ d₁ δ.1,
    stepOpt_gaugeAct g U_t p₀_1 d₂ δ.2.1,
    stepOpt_gaugeAct g U_t p₁ d₁ δ.1,
    stepOpt_gaugeAct g U_t p₁_1 d₂ δ.2.1]
  have hg1 : gaugeAct g U_t (p_off, d) =
      g p_off * U_t (p_off, d) * (g (shiftSite p_off d 1))⁻¹ := rfl
  have hg2 : gaugeAct g U_t (shiftSite p_off d 1, d) =
      g (shiftSite p_off d 1) * U_t (shiftSite p_off d 1, d) * (g p₁_off)⁻¹ := by
    change g (shiftSite p_off d 1) * U_t (shiftSite p_off d 1, d) *
        (g (shiftSite (shiftSite p_off d 1) d 1))⁻¹ = _
    rw [hp_end]
  rw [hg1, hg2, ← hp₁_scale]
  simp only [p₁_off, p₁_1, p_off, p₀_1, mul_inv_rev, inv_inv]
  group

/-- **Exact 3D Spatial Gauge Covariance of `slabBlockStep L`:**
    On the regular set `sqNorm4 (matToQuat (slabRawSum L (U₀, U₁) P d)) ≠ 0`,
    `slabBlockStep L (gaugeAct g U₀, gaugeAct g U₁) (P, d) =
     gaugeAct (fun Q => g (scaleSite 2 L Q)) (slabBlockStep L (U₀, U₁)) (P, d)`. -/
theorem slabBlockStep_gauge_covariant (L : ℕ) [NeZero L]
    (g : Fin (2 * L) × Fin (2 * L) × Fin (2 * L) → SU2Mat)
    (U₀ U₁ : SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3)
    (hreg : sqNorm4 (matToQuat (slabRawSum L (U₀, U₁) P d)) ≠ 0) :
    slabBlockStep L (gaugeAct g U₀, gaugeAct g U₁) (P, d) =
      gaugeAct (fun Q => g (scaleSite 2 L Q)) (slabBlockStep L (U₀, U₁)) (P, d) := by
  have hsum : slabRawSum L (gaugeAct g U₀, gaugeAct g U₁) P d =
      (g (scaleSite 2 L P)).val * slabRawSum L (U₀, U₁) P d *
        ((g (scaleSite 2 L (shiftSite P d 1)))⁻¹).val := by
    unfold slabRawSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [slabPath_gaugeAct L g U₀ U₁ P d δ]
    rfl
  unfold slabBlockStep
  rw [hsum, su2MatPolarProj_equivariant (g (scaleSite 2 L P))
    ((g (scaleSite 2 L (shiftSite P d 1)))⁻¹) (isCayleyKlein_slabRawSum L (U₀, U₁) P d) hreg]
  rfl

/-- Constant spatial gauge configuration `e ↦ u`. -/
def constSpatialCfg (L : ℕ) [NeZero L] (u : SU2Mat) : SpatialConfig (spatialTorus3D L) :=
  fun _ => u

/-- **Exact 2-Step Parallel Transport on Constant Fields (`slabBlockStep_constant_field`):**
    On a constant configuration `U₀ = U₁ = constSpatialCfg (2 * L) u`,
    `slabBlockStep L (U₀, U₁) e = u * u`. -/
theorem slabBlockStep_constant_field (L : ℕ) [NeZero L] (u : SU2Mat)
    (e : (spatialTorus3D L).Edge) :
    slabBlockStep L (constSpatialCfg (2 * L) u, constSpatialCfg (2 * L) u) e = u * u := by
  have hpath : ∀ δ : Bool × Bool × Bool,
      slabPath L (constSpatialCfg (2 * L) u, constSpatialCfg (2 * L) u) e.1 e.2 δ = u * u := by
    intro δ
    unfold slabPath
    have hsel : (if δ.2.2 then constSpatialCfg (2 * L) u else constSpatialCfg (2 * L) u) =
        constSpatialCfg (2 * L) u := by cases δ.2.2 <;> rfl
    rw [hsel]
    rcases δ with ⟨b₁, b₂, _⟩
    cases b₁ <;> cases b₂ <;> simp [stepOpt, constSpatialCfg, mul_assoc]
  unfold slabBlockStep slabRawSum
  have hsum : (∑ δ : Bool × Bool × Bool,
      (slabPath L (constSpatialCfg (2 * L) u, constSpatialCfg (2 * L) u) e.1 e.2 δ).val) =
      ∑ _ : Bool × Bool × Bool, (u * u).val :=
    Finset.sum_congr rfl fun δ _ => by rw [hpath δ]
  rw [hsum]
  exact su2MatPolarProj_sum_const Finset.univ Finset.univ_nonempty (u * u)

end SlabBlockStep

-- ============================================================================
-- Section 3: Recursive Dyadic Tower, Exact Nesting, Zero-Leakage Confinement,
--            Stationary Slab Path Law, Transfer Positivity, & Option II Halo
-- ============================================================================

section RecursiveDyadicTower

/-- Tail-recursive dyadic scaling `mulPow2 n j = 2^j * n`, definitionally satisfying
    `mulPow2 n 0 = n` and `mulPow2 n (j + 1) = mulPow2 (2 * n) j` (zero dependent casts). -/
def mulPow2 : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, j + 1 => mulPow2 (2 * n) j

lemma mulPow2_eq (n j : ℕ) : mulPow2 n j = 2 ^ j * n := by
  induction j generalizing n with
  | zero => simp [mulPow2]
  | succ j ih =>
      rw [mulPow2, ih, pow_succ]
      ring

instance neZero_mulPow2 (n j : ℕ) [NeZero n] : NeZero (mulPow2 n j) := by
  rw [mulPow2_eq]
  have h2 : 0 < 2 ^ j := pow_pos (by norm_num) j
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact ⟨(Nat.mul_pos h2 hn).ne'⟩

/-- Multi-slab 1-step blocking on `2 * T` consecutive slices of `spatialTorus3D (2 * L)`
    producing `T` consecutive slices of `spatialTorus3D L`:
    coarse slice `K` depends ONLY on fine slices `2 * K` and `2 * K + 1`. -/
def slabBlockMultiStep (L T : ℕ) [NeZero L]
    (U : Fin (2 * T) → SpatialConfig (spatialTorus3D (2 * L))) :
    Fin T → SpatialConfig (spatialTorus3D L) :=
  fun K => slabBlockStep L (U ⟨2 * K.val, by omega⟩, U ⟨2 * K.val + 1, by omega⟩)

theorem measurable_slabBlockMultiStep (L T : ℕ) [NeZero L] :
    Measurable (slabBlockMultiStep L T) := by
  refine measurable_pi_lambda _ fun K => ?_
  exact (measurable_slabBlockStep L).comp
    ((measurable_pi_apply (⟨2 * K.val, by omega⟩ : Fin (2 * T))).prodMk
      (measurable_pi_apply (⟨2 * K.val + 1, by omega⟩ : Fin (2 * T))))

/-- **Recursive `j`-Scale Dyadic 4D Slab-Confined Blocking Tower (`slabBlockTower`):**
    Maps `mulPow2 T j` fine slices on `spatialTorus3D (mulPow2 L j)` to `T` coarse slices
    on `spatialTorus3D L` by recursively composing `slabBlockMultiStep` on disjoint pairs of slabs. -/
def slabBlockTower : (j L T : ℕ) → [NeZero L] →
    (Fin (mulPow2 T j) → SpatialConfig (spatialTorus3D (mulPow2 L j))) →
    (Fin T → SpatialConfig (spatialTorus3D L))
  | 0, _, _, _, U => U
  | j + 1, L, T, _, U =>
      slabBlockMultiStep L T (slabBlockTower j (2 * L) (2 * T) U)

/-- Exact definitional factorization: `slabBlockTower (j + 1) = slabBlockMultiStep ∘ slabBlockTower j`. -/
theorem slabBlockTower_succ_eq (j L T : ℕ) [NeZero L]
    (U : Fin (mulPow2 T (j + 1)) → SpatialConfig (spatialTorus3D (mulPow2 L (j + 1)))) :
    slabBlockTower (j + 1) L T U =
      slabBlockMultiStep L T (slabBlockTower j (2 * L) (2 * T) U) :=
  rfl

/-- **Measurability of `slabBlockTower j L T`.** -/
theorem measurable_slabBlockTower (j L T : ℕ) [NeZero L] :
    Measurable (slabBlockTower j L T) := by
  induction j generalizing L T with
  | zero => exact measurable_id
  | succ j ih =>
      exact (measurable_slabBlockMultiStep L T).comp (ih (2 * L) (2 * T))

/-- **Exact Zero-Leakage Temporal Slab Confinement:**
    The `K`-th coarse slice of `slabBlockTower j L T U` depends ONLY on fine time slices
    `t` in the disjoint `2^j`-slab `[K * 2^j, (K + 1) * 2^j - 1]`. -/
theorem slabBlockTower_slab_confinement (j L T : ℕ) [NeZero L]
    (U V : Fin (mulPow2 T j) → SpatialConfig (spatialTorus3D (mulPow2 L j)))
    (K : Fin T)
    (hagree : ∀ t : Fin (mulPow2 T j),
      K.val * 2 ^ j ≤ t.val → t.val < (K.val + 1) * 2 ^ j → U t = V t) :
    slabBlockTower j L T U K = slabBlockTower j L T V K := by
  induction j generalizing L T with
  | zero =>
      exact hagree K (by simp) (by simp)
  | succ j ih =>
      rw [slabBlockTower_succ_eq, slabBlockTower_succ_eq]
      unfold slabBlockMultiStep
      have h0 : slabBlockTower j (2 * L) (2 * T) U ⟨2 * K.val, by omega⟩ =
          slabBlockTower j (2 * L) (2 * T) V ⟨2 * K.val, by omega⟩ := by
        refine ih (2 * L) (2 * T) U V ⟨2 * K.val, by omega⟩ fun t ht1 ht2 => hagree t ?_ ?_
        · rw [pow_succ]; linarith
        · rw [pow_succ]; linarith
      have h1 : slabBlockTower j (2 * L) (2 * T) U ⟨2 * K.val + 1, by omega⟩ =
          slabBlockTower j (2 * L) (2 * T) V ⟨2 * K.val + 1, by omega⟩ := by
        refine ih (2 * L) (2 * T) U V ⟨2 * K.val + 1, by omega⟩ fun t ht1 ht2 => hagree t ?_ ?_
        · rw [pow_succ]; linarith
        · rw [pow_succ]; linarith
      rw [h0, h1]

/-- Helper transport of a `SpatialConfig (spatialTorus3D n)` along `h : n = m`. -/
def castSpatialCfg {n m : ℕ} [NeZero n] [NeZero m] (h : n = m)
    (U : SpatialConfig (spatialTorus3D n)) : SpatialConfig (spatialTorus3D m) := by
  subst h; exact U

lemma measurable_castSpatialCfg {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    Measurable (castSpatialCfg h) := by
  subst h; exact measurable_id

/-- Path space of `2^J` consecutive spatial slices at bare torus side `mulPow2 L_J J`. -/
abbrev SlabPath (J L_J : ℕ) [NeZero L_J] :=
  Fin (mulPow2 1 J) → SpatialConfig (spatialTorus3D (mulPow2 L_J J))

/-- Scale-`j` coarse blocking map on `SlabPath J L_J` (`j ≤ J`), mapping `2^J` bare slices
    to `2^{J - j}` coarse slices on `spatialTorus3D (mulPow2 L_J (J - j))`. -/
def slabCoarseAt (J L_J : ℕ) [NeZero L_J] :
    (j : ℕ) → (hj : j ≤ J) →
    SlabPath J L_J →
    (Fin (mulPow2 1 (J - j)) → SpatialConfig (spatialTorus3D (mulPow2 L_J (J - j))))
  | 0, _, U => U
  | j + 1, hj, U =>
      have hsub : J - j = (J - (j + 1)) + 1 := by omega
      have hL : mulPow2 L_J (J - j) = 2 * mulPow2 L_J (J - (j + 1)) := by
        rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
      have hT : mulPow2 1 (J - j) = 2 * mulPow2 1 (J - (j + 1)) := by
        rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
      slabBlockMultiStep (mulPow2 L_J (J - (j + 1))) (mulPow2 1 (J - (j + 1))) (fun t =>
        castSpatialCfg hL (slabCoarseAt J L_J j (by omega) U (Fin.cast hT.symm t)))

lemma measurable_slabCoarseAt (J L_J : ℕ) [NeZero L_J] (j : ℕ) (hj : j ≤ J) :
    Measurable (slabCoarseAt J L_J j hj) := by
  induction j with
  | zero =>
      change Measurable (fun U : SlabPath J L_J => U)
      exact measurable_id
  | succ j ih =>
      dsimp only [slabCoarseAt]
      refine (measurable_slabBlockMultiStep _ _).comp ?_
      refine measurable_pi_lambda _ fun t => ?_
      have hsub : J - j = (J - (j + 1)) + 1 := by omega
      have hL : mulPow2 L_J (J - j) = 2 * mulPow2 L_J (J - (j + 1)) := by
        rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
      have hT : mulPow2 1 (J - j) = 2 * mulPow2 1 (J - (j + 1)) := by
        rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
      exact (measurable_castSpatialCfg hL).comp
        ((measurable_pi_apply (Fin.cast hT.symm t)).comp (ih (by omega)))

/-- **Nested Scale-`j` Coarse Sub-σ-Algebra `slabSigma J L_J j` on `SlabPath J L_J`.** -/
@[implicit_reducible]
def slabSigma (J L_J : ℕ) [NeZero L_J] (j : Fin (J + 1)) :
    MeasurableSpace (SlabPath J L_J) :=
  MeasurableSpace.comap (slabCoarseAt J L_J j.val (Nat.le_of_lt_succ j.isLt))
    (inferInstance : MeasurableSpace _)

lemma slabSigma_zero (J L_J : ℕ) [NeZero L_J] :
    slabSigma J L_J ⟨0, Nat.succ_pos J⟩ = (inferInstance : MeasurableSpace (SlabPath J L_J)) := by
  unfold slabSigma
  change MeasurableSpace.comap (id : SlabPath J L_J → SlabPath J L_J)
    (inferInstance : MeasurableSpace (SlabPath J L_J)) =
    (inferInstance : MeasurableSpace (SlabPath J L_J))
  exact MeasurableSpace.comap_id

lemma slabSigma_le (J L_J : ℕ) [NeZero L_J] (j : Fin (J + 1)) :
    slabSigma J L_J j ≤ (inferInstance : MeasurableSpace (SlabPath J L_J)) :=
  (measurable_slabCoarseAt J L_J j.val (Nat.le_of_lt_succ j.isLt)).comap_le

lemma slabSigma_succ_le (J L_J : ℕ) [NeZero L_J] (j : Fin J) :
    slabSigma J L_J j.succ ≤ slabSigma J L_J j.castSucc := by
  unfold slabSigma
  have hsub : J - j.val = (J - (j.val + 1)) + 1 := by omega
  have hL : mulPow2 L_J (J - j.val) = 2 * mulPow2 L_J (J - (j.val + 1)) := by
    rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
  have hT : mulPow2 1 (J - j.val) = 2 * mulPow2 1 (J - (j.val + 1)) := by
    rw [mulPow2_eq, mulPow2_eq, hsub, pow_succ]; ring
  let step : (Fin (mulPow2 1 (J - j.val)) → SpatialConfig (spatialTorus3D (mulPow2 L_J (J - j.val)))) →
      (Fin (mulPow2 1 (J - (j.val + 1))) → SpatialConfig (spatialTorus3D (mulPow2 L_J (J - (j.val + 1))))) :=
    fun prev => slabBlockMultiStep _ _ (fun t =>
      castSpatialCfg hL (prev (Fin.cast hT.symm t)))
  have hstep_meas : Measurable step := by
    refine (measurable_slabBlockMultiStep _ _).comp ?_
    refine measurable_pi_lambda _ fun t => ?_
    exact (measurable_castSpatialCfg hL).comp (measurable_pi_apply (Fin.cast hT.symm t))
  have hcomp : slabCoarseAt J L_J (j.val + 1) (by omega) =
      step ∘ slabCoarseAt J L_J j.val (by omega) := rfl
  change MeasurableSpace.comap (slabCoarseAt J L_J (j.val + 1) (by omega)) inferInstance ≤
    MeasurableSpace.comap (slabCoarseAt J L_J j.val (by omega)) inferInstance
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hstep_meas.comap_le

/-- **Exact Monotone Nesting (`slabSigma_antitone`):**
    For all `j ≤ k` in `Fin (J + 1)`, `slabSigma J L_J k ≤ slabSigma J L_J j`. -/
theorem slabSigma_antitone (J L_J : ℕ) [NeZero L_J] :
    Antitone (slabSigma J L_J) := by
  intro j k hjk
  have hnat : ∀ d : ℕ, ∀ (hd : j.val + d ≤ J),
      slabSigma J L_J ⟨j.val + d, Nat.lt_succ_of_le hd⟩ ≤ slabSigma J L_J j := by
    intro d
    induction d with
    | zero =>
        intro hd
        have heq : (⟨j.val + 0, Nat.lt_succ_of_le hd⟩ : Fin (J + 1)) = j := Fin.ext (by simp)
        rw [heq]
    | succ d ih =>
        intro hd
        let m : Fin J := ⟨j.val + d, by omega⟩
        have hstep : slabSigma J L_J m.succ ≤ slabSigma J L_J m.castSucc :=
          slabSigma_succ_le J L_J m
        have h1 : (⟨j.val + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (J + 1)) = m.succ :=
          Fin.ext (by simp [m]; omega)
        have h2 : m.castSucc = ⟨j.val + d, Nat.lt_succ_of_le (by omega)⟩ :=
          Fin.ext (by simp [m])
        rw [h1]
        exact hstep.trans (h2 ▸ ih (by omega))
  have hk_eq : k = ⟨j.val + (k.val - j.val), Nat.lt_succ_of_le (by
      have hle : j.val ≤ k.val := hjk
      have hklt : k.val < J + 1 := k.isLt
      omega)⟩ :=
    Fin.ext (by
      have hle : j.val ≤ k.val := hjk
      change k.val = j.val + (k.val - j.val)
      omega)
  rw [hk_eq]
  exact hnat (k.val - j.val) (by
    have hle : j.val ≤ k.val := hjk
    have hklt : k.val < J + 1 := k.isLt
    omega)

-- ============================================================================
-- Stationary Markov Slab Path Law & Coarse Transfer-Operator Positivity
-- ============================================================================

section SlabPathLawAndPositivity

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- Stationary `(n + 1)`-slice Markov path law of `doobMarkovOp E` on
    `Fin (n + 1) → SpatialConfig (spatialTorus3D L)`, built inductively via `⊗ₘ` and `Fin.snoc`. -/
def slabPathMeasure (E : PrincipalEigenpair (spatialTorus3D L) β) :
    (n : ℕ) → Measure (Fin (n + 1) → SpatialConfig (spatialTorus3D L))
  | 0 => (groundStateMeasure E).map (fun U _ => U)
  | n + 1 =>
      let prev := slabPathMeasure E n
      let ker : Kernel (Fin (n + 1) → SpatialConfig (spatialTorus3D L))
          (SpatialConfig (spatialTorus3D L)) :=
        (doobKernelK E).comap (fun p => p (Fin.last n)) (measurable_pi_apply (Fin.last n))
      (prev ⊗ₘ ker).map (fun q => Fin.snoc q.1 q.2)

instance isMarkovKernel_doobKernelK (E : PrincipalEigenpair (spatialTorus3D L) β) :
    IsMarkovKernel (doobKernelK E) := by
  refine ⟨fun U => ?_⟩
  have h1 := integral_doobKernelK E (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) U
  rw [doobMarkovOp_one] at h1
  have hL : ∫ V, (1 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) V ∂(doobKernelK E U) =
      (doobKernelK E U).real Set.univ := by
    change ∫ _, (1 : ℝ) ∂(doobKernelK E U) = _
    rw [integral_const, smul_eq_mul, mul_one]
  rw [hL, measureReal_def] at h1
  change (doobKernelK E U Set.univ).toReal = 1 at h1
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h1⟩

lemma measurable_fin_snoc {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun q : (Fin (n + 1) → α) × α => Fin.snoc (α := fun _ => α) q.1 q.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i.val < n + 1
  · let i' : Fin (n + 1) := ⟨i.val, hi⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    rw [hi_eq]
    have hrew : (fun q : (Fin (n + 1) → α) × α =>
        Fin.snoc (α := fun _ => α) q.1 q.2 i'.castSucc) = fun q => q.1 i' := by
      funext q
      simp [Fin.snoc_castSucc]
    rw [hrew]
    exact (measurable_pi_apply i').comp measurable_fst
  · have hlast : i = Fin.last (n + 1) := Fin.ext (by
      have hlt : i.val < n + 2 := i.isLt
      simp only [Fin.val_last]
      omega)
    rw [hlast]
    have hrew : (fun q : (Fin (n + 1) → α) × α =>
        Fin.snoc (α := fun _ => α) q.1 q.2 (Fin.last (n + 1))) = fun q => q.2 := by
      funext q
      simp [Fin.snoc_last]
    rw [hrew]
    exact measurable_snd

/-- `slabPathMeasure E n` is a genuine probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_slabPathMeasure (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ n : ℕ, IsProbabilityMeasure (slabPathMeasure E n)
  | 0 => by
      unfold slabPathMeasure
      exact Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun _ => measurable_id).aemeasurable
  | n + 1 => by
      haveI : IsProbabilityMeasure (slabPathMeasure E n) := isProbabilityMeasure_slabPathMeasure E n
      unfold slabPathMeasure
      exact Measure.isProbabilityMeasure_map (measurable_fin_snoc n).aemeasurable

/-- **Exact Slice-0 Marginal Identity:**
    Projecting `slabPathMeasure E n` onto slice `0` recovers `groundStateMeasure E` identically. -/
theorem slabPathMeasure_map_zero (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) :
    (slabPathMeasure E n).map (fun U => U 0) = groundStateMeasure E := by
  induction n with
  | zero =>
      unfold slabPathMeasure
      have hconst : Measurable (fun (U : SpatialConfig (spatialTorus3D L)) (_ : Fin 1) => U) :=
        measurable_pi_lambda _ fun _ => measurable_id
      rw [Measure.map_map (measurable_pi_apply 0) hconst]
      have hid : ((fun U : Fin 1 → SpatialConfig (spatialTorus3D L) => U 0) ∘
          fun (U : SpatialConfig (spatialTorus3D L)) (_ : Fin 1) => U) = id := rfl
      rw [hid, Measure.map_id]
  | succ n ih =>
      unfold slabPathMeasure
      rw [Measure.map_map (measurable_pi_apply 0) (measurable_fin_snoc n)]
      have hcomp : ((fun U : Fin (n + 2) → SpatialConfig (spatialTorus3D L) => U 0) ∘
          fun q : (Fin (n + 1) → SpatialConfig (spatialTorus3D L)) × SpatialConfig (spatialTorus3D L) =>
            Fin.snoc (α := fun _ => SpatialConfig (spatialTorus3D L)) q.1 q.2) = fun q => q.1 0 := by
        funext q
        change Fin.snoc (α := fun _ => SpatialConfig (spatialTorus3D L)) q.1 q.2 (0 : Fin (n + 1)).castSucc = q.1 0
        simp
      rw [hcomp]
      have hcomp2 : (fun q : (Fin (n + 1) → SpatialConfig (spatialTorus3D L)) ×
          SpatialConfig (spatialTorus3D L) => q.1 0) =
          (fun p => p 0) ∘ Prod.fst := rfl
      rw [hcomp2, ← Measure.map_map (measurable_pi_apply 0) measurable_fst]
      change ((slabPathMeasure E n ⊗ₘ
          ((doobKernelK E).comap (fun p => p (Fin.last n)) (measurable_pi_apply (Fin.last n)))).fst).map
            (fun p => p 0) = groundStateMeasure E
      rw [Measure.fst_compProd, ih]

/-- Lift a single-slice observable `f` to slice `0` of the `(n + 1)`-slice slab path space. -/
def liftSlice0 (n : ℕ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    BoundedMeasurableObs (Fin (n + 1) → SpatialConfig (spatialTorus3D L)) where
  toFun U := f (U 0)
  measurable' := f.measurable'.comp (measurable_pi_apply 0)
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM (U 0)⟩

/-- **Exact Variance Preservation Under Lifting to the Slab Path Space:**
    `centeredVar (slabPathMeasure E n) (liftSlice0 n f) = centeredVar (groundStateMeasure E) f`. -/
theorem centeredVar_slabPathMeasure_liftSlice0 (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    centeredVar (slabPathMeasure E n) (fun U => liftSlice0 n f U) =
      centeredVar (groundStateMeasure E) (fun U => f U) := by
  unfold centeredVar
  have hmean : ∫ U, liftSlice0 n f U ∂(slabPathMeasure E n) =
      ∫ U, f U ∂(groundStateMeasure E) := by
    rw [← slabPathMeasure_map_zero E n,
      integral_map (measurable_pi_apply 0).aemeasurable f.measurable'.aestronglyMeasurable]
    rfl
  rw [hmean]
  let c := ∫ U, f U ∂(groundStateMeasure E)
  have hsq_meas : Measurable (fun U : SpatialConfig (spatialTorus3D L) => (f U - c) ^ 2) :=
    (f.measurable'.sub measurable_const).pow_const 2
  have hint := integral_map (μ := slabPathMeasure E n)
    (measurable_pi_apply 0).aemeasurable hsq_meas.aestronglyMeasurable
  rw [slabPathMeasure_map_zero E n] at hint
  exact hint.symm

/-- **Exact Nested Pythagorean Variance Decomposition on the 4D Slab-Smeared Filtration:**
    For any `J, L_J` (`L = mulPow2 L_J J`, `n = mulPow2 1 J - 1`), any single-slice observable `f`
    decomposes orthogonally along `slabSigma J L_J` on `slabPathMeasure E`, preserving
    `centeredVar (groundStateMeasure E) f` identically. -/
theorem slabSigma_nested_variance_pythagoras (J L_J : ℕ) [NeZero L_J]
    (E : PrincipalEigenpair (spatialTorus3D (mulPow2 L_J J)) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (mulPow2 L_J J)))) :
    let hpos : 0 < mulPow2 1 J := Nat.pos_of_ne_zero (NeZero.ne (mulPow2 1 J))
    let μ := (slabPathMeasure E (mulPow2 1 J - 1)).map
      (fun U : Fin (mulPow2 1 J - 1 + 1) → SpatialConfig (spatialTorus3D (mulPow2 L_J J)) =>
        fun t : Fin (mulPow2 1 J) => U (Fin.cast (Nat.sub_add_cancel hpos).symm t))
    let F : SlabPath J L_J → ℝ := fun U => f (U ⟨0, hpos⟩)
    centeredVar (groundStateMeasure E) (fun U => f U) =
      (∑ j : Fin J, ∫ U, (μ[F | slabSigma J L_J j.castSucc] U -
          μ[F | slabSigma J L_J j.succ] U) ^ 2 ∂μ) +
        centeredVar μ (μ[F | slabSigma J L_J (Fin.last J)]) := by
  intro hpos μ F
  have hcast_meas : Measurable
      (fun U : Fin (mulPow2 1 J - 1 + 1) → SpatialConfig (spatialTorus3D (mulPow2 L_J J)) =>
        fun t : Fin (mulPow2 1 J) => U (Fin.cast (Nat.sub_add_cancel hpos).symm t)) :=
    measurable_pi_lambda _ fun t => measurable_pi_apply _
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hcast_meas.aemeasurable
  let idx0 : Fin (mulPow2 1 J) := ⟨0, hpos⟩
  have hF_meas : Measurable F := f.measurable'.comp (measurable_pi_apply idx0)
  have hF_lp : MemLp F 2 μ := by
    rcases f.bounded' with ⟨M, hM⟩
    exact MemLp.of_bound hF_meas.aestronglyMeasurable M
      (Eventually.of_forall fun U => by
        change ‖f (U idx0)‖ ≤ M
        rw [Real.norm_eq_abs]
        exact hM (U idx0))
  have hanti : ∀ k : Fin J, slabSigma J L_J k.succ ≤ slabSigma J L_J k.castSucc :=
    fun k => slabSigma_succ_le J L_J k
  have hpyth := nested_condExp_pythagoras (μ := μ) (slabSigma J L_J)
    (slabSigma_le J L_J) hanti hF_lp (∫ x, F x ∂μ)
  have h0 : μ[F | slabSigma J L_J 0] = F := by
    change μ[F | slabSigma J L_J ⟨0, Nat.succ_pos J⟩] = F
    rw [slabSigma_zero]
    exact condExp_of_stronglyMeasurable le_rfl hF_meas.stronglyMeasurable (hF_lp.integrable one_le_two)
  rw [h0] at hpyth
  have hvar_eq : centeredVar μ F = centeredVar (groundStateMeasure E) (fun U => f U) := by
    have hmap0 : μ.map (fun U : SlabPath J L_J => U idx0) = groundStateMeasure E := by
      dsimp only [μ]
      rw [Measure.map_map (measurable_pi_apply idx0) hcast_meas]
      have hcomp : ((fun U : SlabPath J L_J => U idx0) ∘
          fun U : Fin (mulPow2 1 J - 1 + 1) → SpatialConfig (spatialTorus3D (mulPow2 L_J J)) =>
            fun t : Fin (mulPow2 1 J) => U (Fin.cast (Nat.sub_add_cancel hpos).symm t)) =
          fun U => U 0 := by
        funext U
        exact congrArg U (Fin.ext rfl)
      rw [hcomp]
      exact slabPathMeasure_map_zero E (mulPow2 1 J - 1)
    unfold centeredVar
    have hmean : ∫ U, F U ∂μ = ∫ U, f U ∂(groundStateMeasure E) := by
      rw [← hmap0, integral_map (measurable_pi_apply idx0).aemeasurable
        f.measurable'.aestronglyMeasurable]
    rw [hmean]
    let c := ∫ U, f U ∂(groundStateMeasure E)
    have hsq_meas : Measurable (fun U : SpatialConfig (spatialTorus3D (mulPow2 L_J J)) => (f U - c) ^ 2) :=
      (f.measurable'.sub measurable_const).pow_const 2
    have hint := integral_map (μ := μ) (measurable_pi_apply idx0).aemeasurable hsq_meas.aestronglyMeasurable
    rw [hmap0] at hint
    exact hint.symm
  have hterm_eq : ∫ U, (μ[F | slabSigma J L_J (Fin.last J)] U - ∫ x, F x ∂μ) ^ 2 ∂μ =
      centeredVar μ (μ[F | slabSigma J L_J (Fin.last J)]) := by
    unfold centeredVar
    rw [integral_condExp (slabSigma_le J L_J (Fin.last J))]
  rw [← hvar_eq, ← hterm_eq]
  exact hpyth

/-- **Exact Coarse Slab Transfer-Operator Positivity (`doobMarkovOp_two_pow_psd`):**
    For every `j ≥ 1` and every `f : BoundedMeasurableObs Cfg`, the coarse `2^j`-slab shift
    operator `T^{(j)} = P^{2^j}` is positive semidefinite on `L²(groundStateMeasure E)`:
    `l2Inner π f (P^[2^j] f) = l2NormSq π (P^[2^(j-1)] f) ≥ 0`. -/
theorem doobMarkovOp_two_pow_psd (E : PrincipalEigenpair (spatialTorus3D L) β)
    {j : ℕ} (hj : 1 ≤ j) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    0 ≤ l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[2 ^ j] f) := by
  have h2 : 2 ^ j = 2 ^ (j - 1) + 2 ^ (j - 1) := by
    have hj' : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
    conv_lhs => rw [hj', pow_succ]
    ring
  rw [h2, Function.iterate_add_apply, doobMarkovOp_iterate_selfAdjoint E (2 ^ (j - 1))]
  exact integral_nonneg fun U => by
    change 0 ≤ ((doobMarkovOp E)^[2 ^ (j - 1)] f U) * ((doobMarkovOp E)^[2 ^ (j - 1)] f U)
    exact mul_self_nonneg _

/-- A dyadic halo sum for the proposed blocking construction with temporal links.
    Its use requires a separate support proof for that construction. -/
theorem optionII_halo_sum (j : ℕ) :
    (∑ m ∈ Finset.range j, 2 ^ m) + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega

end SlabPathLawAndPositivity

end RecursiveDyadicTower

end

end MathIR.YM.SU2SlabConfined4DBlocking

#print axioms MathIR.YM.SU2SlabConfined4DBlocking.measurable_su2PolarProj
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.su2MatPolarProj_equivariant
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.su2MatPolarProj_smul_su2
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.su2MatPolarProj_sum_const
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.measurable_slabBlockStep
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabBlockStep_gauge_covariant
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabBlockStep_constant_field
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.measurable_slabBlockTower
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabBlockTower_succ_eq
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabBlockTower_slab_confinement
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabSigma_antitone
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabPathMeasure_map_zero
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.centeredVar_slabPathMeasure_liftSlice0
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.slabSigma_nested_variance_pythagoras
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.doobMarkovOp_two_pow_psd
#print axioms MathIR.YM.SU2SlabConfined4DBlocking.optionII_halo_sum
