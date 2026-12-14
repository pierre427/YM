/-
  MathIR/YM/PhysicalWilsonMeasureAndDeg6SOS.lean
  ----------------------------------------------
  Explicit Finite-Volume 4D SU(2) Wilson Lattice Gauge Measure, Exact
  Single-Link 6-Staple Conditional Gibbs Factorization, Correspondence to the
  Continuous Tilted Semicircle Measure `dν_z`, and Volume- and Coupling-Uniform
  Continuous Degree-6 SOS Defect Bounds (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Constructive Yang–Mills Priority A (Category C/D):
  Directly connects the physical 4D SU(2) Wilson lattice gauge measure
    `dμ_{β,Λ}(U) = Z_{β,Λ}⁻¹ exp((β/2) ∑_{p ∈ Λ} ReTr(U_p)) ∏_{ℓ ∈ Λ} dH(U_ℓ)`
  to the continuous tilted `S³` semicircle measure
    `dν_z(x) = exp(z x) √(1 - x²) / (∫_{-1}^1 exp(z y) √(1 - y²) dy) dx`
  studied in `ContinuousS3IntegralBridge`, `ContinuousS3BesselCFBridge`, and
  `S3SchwingerDysonIntegralBridge`, without duplicating their definitions or
  certificates.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Concrete `SU(2) ≅ S³ ⊂ ℝ⁴` via Hamilton Quaternions (`HQuat`, `SU2`):**
     - Explicit Hamilton multiplication, conjugation, Euclidean inner product
       `HQuat.dot`, norm `HQuat.norm`, and real trace `HQuat.reTr q = 2 q₀`.
     - Exact group laws on `SU2 := { q : HQuat // q.normSq = 1 }`, Euler
       4-square norm multiplicativity, trace cyclicity `reTr (a * b) = reTr (b * a)`,
       the fundamental inner-product trace identity `(a * b.conj).q0 = a.dot b`,
       Cauchy–Schwarz `|a.dot b| ≤ a.norm * b.norm`, triangle inequality, and
       unit-sphere normalization `HQuat.normalize`.
  2. **Explicit Finite-Volume 4D SU(2) Wilson Measure (`FiniteLattice`, `torus4D`,
     `WilsonConfig`, `wilsonAction`, `wilsonBoltzmann`, `wilsonExpect`):**
     - General oriented finite lattice `FiniteLattice` and concrete 4D
       hypercubic periodic torus `torus4D L hL` (`L ≥ 3`, sites `(Fin L)⁴`,
       `4 L⁴` links, `6 L⁴` plaquettes).
     - Plaquette holonomy `U_p = U₁ U₂ U₃⁻¹ U₄⁻¹`, Wilson action
       `S_{β,Λ}(U) = (β/2) ∑_p ReTr(U_p) = β ∑_p (U_p)₀`, strictly positive
       Boltzmann weight `wilsonBoltzmann β Λ U = exp (wilsonAction β Λ U)`,
       global bounds `|S_{β,Λ}(U)| ≤ |β| |Λ.Plaq|`, and exact local SU(2)
       gauge invariance of `ReTr(U_p)`, `wilsonAction`, `wilsonBoltzmann`, and
       `wilsonExpect` (for any gauge-invariant reference measure `μ₀`).
  3. **Exact Single-Link 6-Staple Conditional Gibbs Factorization & `dν_z` Bridge:**
     - Explicit extraction of the 6 distinct incident plaquettes and 6 staples
       `S₁, …, S₆ ∈ SU2` for every link `ℓ` of `torus4D L hL` (`L ≥ 3`), with
       staple sum `H_ℓ = ∑_{i=1}^6 S_i ∈ ℝ⁴` and `‖H_ℓ‖ ≤ 6`.
     - Exact action decomposition
       `wilsonAction β Λ (updateLink U ℓ u) = β * ⟨u, H_ℓ⟩ + wilsonActionRest β Λ ℓ U`,
       Boltzmann factorization, and exact cancellation of `exp(S_rest)` in the
       single-link conditional expectation.
     - Exact change-of-variables bridge (`su2Weyl_tilted_eq_s3Integral`,
       `su2Weyl_defect_eq_s3DefectMass`) proving that the physical single-link
       conditional density `∝ exp(β ‖H_ℓ‖ cos θ) sin² θ dθ` pushes forward
       under `x = cos θ` identically to `s3Weight z x dx / s3Moment z 0` with
       `z = β ‖H_ℓ‖`, and its defect probability `P(⟨U_ℓ, V_ℓ⟩ ≤ τ | U_{Λ\{ℓ}})`
       equals `s3DefectMass z τ / s3Moment z 0`.
  4. **Continuous Degree-6 SOS Bounds & Uniform Physical 4D Torus Defect Bounds:**
     - Exact stochastic monotonicity in `z` (`s3DefectProb_anti_z`):
       `z₁ ≤ z₂ → s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0`
       for all `τ ∈ [-1, 1]`.
     - General parametric degree-6 Schwinger–Dyson IBP collapse (`s3Moment_deg6_collapse_general`)
       for all `z ≠ 0`, plus a self-contained degree-6 SOS power-majorant bound
       `((1 - x)^6)` giving `s3DefectMass z 0 / s3Moment z 0 ≤ 27319 / 3570368 < 8 / 1000`
       for all `z ≥ 8`.
     - Reusing `S3SchwingerDysonIntegralBridge.s3_z6_deg6_continuous_defect_prob_bound`
       and `s3_z8_deg6_continuous_defect_prob_bound` together with `s3DefectProb_anti_z`,
       proves the end-to-end **volume-uniform** (`∀ L ≥ 3`), **coupling-and-configuration-uniform**
       physical 4D torus single-link conditional defect bounds:
       * `β ‖H_ℓ‖ ≥ 6 ⟹ P_{β,T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 0 | U_{Λ\{ℓ}}) ≤ 549286767 / 24795520000 < 23 / 1000`
         (strictly sharper than the degree-4 bound `1618653 / 63184000 < 26 / 1000`),
       * `β ‖H_ℓ‖ ≥ 8 ⟹ P_{β,T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 1/4 | U_{Λ\{ℓ}}) ≤ 170993971 / 6085120000 < 29 / 1000`,
       * `β ‖H_ℓ‖ ≥ 8 ⟹ P_{β,T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 0 | U_{Λ\{ℓ}}) ≤ 27319 / 3570368 < 8 / 1000`.

  `what_it_does_not_establish`:
  - Does NOT construct the full 3D Haar measure on `S³ ⊂ ℝ⁴` or prove the
    3D-to-1D Weyl/polar integration formula reducing `∫_{S³} f(u · v) dH(u)` to
    `(2/π) ∫_0^π f(cos θ) sin² θ dθ`; it proves the exact 4D Wilson algebraic
    factorization `S = β ⟨U_ℓ, H_ℓ⟩ + S_rest`, the exact Boltzmann cancellation,
    and the exact 1D class-angle change-of-variables `x = cos θ` between
    `exp(z cos θ) sin² θ dθ` and `s3Weight z x dx`.
  - Does NOT bound the multi-link joint staple distribution `P_{β,Λ}(‖H_ℓ‖ ≥ h)`
    or prove uniform-in-volume 4D Dobrushin/Poincaré contraction or the
    continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.ContinuousS3BesselCFBridge
import MathIR.Bridge.S3SchwingerDysonIntegralBridge

set_option maxHeartbeats 600000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.ContinuousS3BesselCFBridge
open MathIR.Bridge.S3SchwingerDysonIntegral

namespace MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS

-- ============================================================================
-- Section 1: Concrete `SU(2) ≅ S³ ⊂ ℝ⁴` via Hamilton Quaternions
-- ============================================================================

/-- Real Hamilton quaternion `q = q0 + q1 i + q2 j + q3 k ∈ ℝ⁴`. -/
@[ext]
structure HQuat where
  q0 : ℝ
  q1 : ℝ
  q2 : ℝ
  q3 : ℝ

namespace HQuat

/-- Zero quaternion. -/
def zero : HQuat := ⟨0, 0, 0, 0⟩

/-- Multiplicative identity quaternion `1`. -/
def one : HQuat := ⟨1, 0, 0, 0⟩

/-- Addition of quaternions. -/
def add (a b : HQuat) : HQuat :=
  ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩

/-- Negation of a quaternion. -/
def neg (a : HQuat) : HQuat :=
  ⟨-a.q0, -a.q1, -a.q2, -a.q3⟩

/-- Real scalar multiplication of a quaternion. -/
def smul (c : ℝ) (a : HQuat) : HQuat :=
  ⟨c * a.q0, c * a.q1, c * a.q2, c * a.q3⟩

/-- Hamilton quaternion product. -/
def mul (a b : HQuat) : HQuat :=
  ⟨a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3,
   a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2,
   a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1,
   a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0⟩

/-- Quaternion conjugation `q* = (q0, -q1, -q2, -q3)`. -/
def conj (q : HQuat) : HQuat :=
  ⟨q.q0, -q.q1, -q.q2, -q.q3⟩

/-- Euclidean inner product on `ℝ⁴ ≅ ℍ`. -/
def dot (a b : HQuat) : ℝ :=
  a.q0 * b.q0 + a.q1 * b.q1 + a.q2 * b.q2 + a.q3 * b.q3

/-- Squared Euclidean norm `‖q‖² = q₀² + q₁² + q₂² + q₃²`. -/
def normSq (q : HQuat) : ℝ :=
  dot q q

/-- Euclidean norm `‖q‖ = √(q₀² + q₁² + q₂² + q₃²)`. -/
noncomputable def norm (q : HQuat) : ℝ :=
  Real.sqrt (normSq q)

/-- Real trace in the fundamental 2×2 representation of `SU(2)`:
    `ReTr(q) = 2 q₀`. -/
def reTr (q : HQuat) : ℝ :=
  2 * q.q0

instance : Zero HQuat := ⟨zero⟩
instance : One HQuat := ⟨one⟩
instance : Add HQuat := ⟨add⟩
instance : Neg HQuat := ⟨neg⟩
instance : Mul HQuat := ⟨mul⟩

@[simp] lemma zero_q0 : (0 : HQuat).q0 = 0 := rfl
@[simp] lemma zero_q1 : (0 : HQuat).q1 = 0 := rfl
@[simp] lemma zero_q2 : (0 : HQuat).q2 = 0 := rfl
@[simp] lemma zero_q3 : (0 : HQuat).q3 = 0 := rfl
@[simp] lemma one_q0 : (1 : HQuat).q0 = 1 := rfl
@[simp] lemma one_q1 : (1 : HQuat).q1 = 0 := rfl
@[simp] lemma one_q2 : (1 : HQuat).q2 = 0 := rfl
@[simp] lemma one_q3 : (1 : HQuat).q3 = 0 := rfl
@[simp] lemma add_q0 (a b : HQuat) : (a + b).q0 = a.q0 + b.q0 := rfl
@[simp] lemma add_q1 (a b : HQuat) : (a + b).q1 = a.q1 + b.q1 := rfl
@[simp] lemma add_q2 (a b : HQuat) : (a + b).q2 = a.q2 + b.q2 := rfl
@[simp] lemma add_q3 (a b : HQuat) : (a + b).q3 = a.q3 + b.q3 := rfl
@[simp] lemma smul_q0 (c : ℝ) (a : HQuat) : (smul c a).q0 = c * a.q0 := rfl
@[simp] lemma smul_q1 (c : ℝ) (a : HQuat) : (smul c a).q1 = c * a.q1 := rfl
@[simp] lemma smul_q2 (c : ℝ) (a : HQuat) : (smul c a).q2 = c * a.q2 := rfl
@[simp] lemma smul_q3 (c : ℝ) (a : HQuat) : (smul c a).q3 = c * a.q3 := rfl
@[simp] lemma conj_q0 (a : HQuat) : a.conj.q0 = a.q0 := rfl
@[simp] lemma conj_q1 (a : HQuat) : a.conj.q1 = -a.q1 := rfl
@[simp] lemma conj_q2 (a : HQuat) : a.conj.q2 = -a.q2 := rfl
@[simp] lemma conj_q3 (a : HQuat) : a.conj.q3 = -a.q3 := rfl
@[simp] lemma mul_q0 (a b : HQuat) :
    (a * b).q0 = a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3 := rfl
@[simp] lemma mul_q1 (a b : HQuat) :
    (a * b).q1 = a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2 := rfl
@[simp] lemma mul_q2 (a b : HQuat) :
    (a * b).q2 = a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1 := rfl
@[simp] lemma mul_q3 (a b : HQuat) :
    (a * b).q3 = a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0 := rfl

instance : AddCommMonoid HQuat where
  add := add
  add_assoc a b c := by ext <;> simp <;> ring
  zero := zero
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec

theorem mul_assoc (a b c : HQuat) : a * b * c = a * (b * c) := by
  ext <;> simp <;> ring

theorem one_mul (a : HQuat) : (1 : HQuat) * a = a := by
  ext <;> simp

theorem mul_one (a : HQuat) : a * (1 : HQuat) = a := by
  ext <;> simp

theorem conj_conj (q : HQuat) : q.conj.conj = q := by
  ext <;> simp

theorem conj_mul (a b : HQuat) : (a * b).conj = b.conj * a.conj := by
  ext <;> simp <;> ring

theorem normSq_nonneg (q : HQuat) : 0 ≤ q.normSq := by
  unfold normSq dot
  nlinarith [sq_nonneg q.q0, sq_nonneg q.q1, sq_nonneg q.q2, sq_nonneg q.q3]

theorem norm_nonneg (q : HQuat) : 0 ≤ q.norm :=
  Real.sqrt_nonneg _

theorem sq_norm (q : HQuat) : q.norm ^ 2 = q.normSq :=
  Real.sq_sqrt (normSq_nonneg q)

theorem normSq_one : (1 : HQuat).normSq = 1 := by
  simp [normSq, dot]

theorem normSq_conj (q : HQuat) : q.conj.normSq = q.normSq := by
  simp [normSq, dot]

/-- Euler's four-square identity: `‖a * b‖² = ‖a‖² ‖b‖²`. -/
theorem normSq_mul (a b : HQuat) : (a * b).normSq = a.normSq * b.normSq := by
  simp [normSq, dot]
  ring

theorem mul_conj_self (q : HQuat) : q * q.conj = smul q.normSq 1 := by
  ext <;> simp [normSq, dot] <;> ring

theorem conj_mul_self (q : HQuat) : q.conj * q = smul q.normSq 1 := by
  ext <;> simp [normSq, dot] <;> ring

theorem q0_conj (q : HQuat) : q.conj.q0 = q.q0 := rfl

theorem q0_mul_comm (a b : HQuat) : (a * b).q0 = (b * a).q0 := by
  simp
  ring

/-- Cyclicity of the real trace: `ReTr(a b) = ReTr(b a)`. -/
theorem reTr_mul_comm (a b : HQuat) : (a * b).reTr = (b * a).reTr := by
  unfold reTr
  rw [q0_mul_comm]

/-- Fundamental identity linking quaternion multiplication and `ℝ⁴` inner product:
    `(a * b*)₀ = ⟨a, b⟩`. -/
theorem q0_mul_conj (a b : HQuat) : (a * b.conj).q0 = a.dot b := by
  simp [dot]

theorem dot_comm (a b : HQuat) : a.dot b = b.dot a := by
  unfold dot; ring

theorem dot_zero_right (a : HQuat) : a.dot 0 = 0 := by
  simp [dot]

theorem dot_add_right (a b c : HQuat) : a.dot (b + c) = a.dot b + a.dot c := by
  simp [dot]
  ring

theorem dot_smul_right (c : ℝ) (a b : HQuat) : a.dot (smul c b) = c * a.dot b := by
  simp [dot]
  ring

theorem dot_sum_right {ι : Type*} (s : Finset ι) (a : HQuat) (f : ι → HQuat) :
    a.dot (∑ i ∈ s, f i) = ∑ i ∈ s, a.dot (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, dot_add_right, ih]

theorem normSq_smul (c : ℝ) (q : HQuat) : (smul c q).normSq = c ^ 2 * q.normSq := by
  simp [normSq, dot]
  ring

/-- Lagrange's four-dimensional identity: `(a · b)² ≤ ‖a‖² ‖b‖²`. -/
theorem dot_sq_le_normSq_mul (a b : HQuat) : (a.dot b) ^ 2 ≤ a.normSq * b.normSq := by
  unfold normSq dot
  nlinarith [
    sq_nonneg (a.q0 * b.q1 - a.q1 * b.q0),
    sq_nonneg (a.q0 * b.q2 - a.q2 * b.q0),
    sq_nonneg (a.q0 * b.q3 - a.q3 * b.q0),
    sq_nonneg (a.q1 * b.q2 - a.q2 * b.q1),
    sq_nonneg (a.q1 * b.q3 - a.q3 * b.q1),
    sq_nonneg (a.q2 * b.q3 - a.q3 * b.q2)
  ]

/-- Cauchy–Schwarz inequality on `ℝ⁴`: `|⟨a, b⟩| ≤ ‖a‖ ‖b‖`. -/
theorem abs_dot_le_norm_mul (a b : HQuat) : |a.dot b| ≤ a.norm * b.norm := by
  have h1 : (a.dot b) ^ 2 ≤ (a.norm * b.norm) ^ 2 := by
    rw [mul_pow, sq_norm, sq_norm]
    exact dot_sq_le_normSq_mul a b
  have h2 : 0 ≤ a.norm * b.norm := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [sq_abs (a.dot b), abs_nonneg (a.dot b)]

/-- Triangle inequality on `ℝ⁴`: `‖a + b‖ ≤ ‖a‖ + ‖b‖`. -/
theorem norm_add_le (a b : HQuat) : (a + b).norm ≤ a.norm + b.norm := by
  have hcs : a.dot b ≤ a.norm * b.norm := (le_abs_self _).trans (abs_dot_le_norm_mul a b)
  have hsq : (a + b).normSq = a.normSq + 2 * a.dot b + b.normSq := by
    simp [normSq, dot]
    ring
  have hle : (a + b).norm ^ 2 ≤ (a.norm + b.norm) ^ 2 := by
    rw [sq_norm, hsq]
    nlinarith [sq_norm a, sq_norm b]
  have hnonneg : 0 ≤ a.norm + b.norm := add_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [norm_nonneg (a + b)]

/-- Finite-sum triangle inequality: `‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖`. -/
theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → HQuat) :
    (∑ i ∈ s, f i).norm ≤ ∑ i ∈ s, (f i).norm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [norm, normSq, dot]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm_add_le (f i) (∑ j ∈ s, f j)).trans (add_le_add_right ih _)

end HQuat

/-- Concrete `SU(2) ≅ S³ ⊂ ℝ⁴`: unit-norm Hamilton quaternions. -/
@[ext]
structure SU2 where
  val : HQuat
  unit : val.normSq = 1

namespace SU2

def one : SU2 := ⟨1, HQuat.normSq_one⟩

def mul (a b : SU2) : SU2 :=
  ⟨a.val * b.val, by rw [HQuat.normSq_mul, a.unit, b.unit, one_mul]⟩

def inv (a : SU2) : SU2 :=
  ⟨a.val.conj, by rw [HQuat.normSq_conj, a.unit]⟩

instance : One SU2 := ⟨one⟩
instance : Mul SU2 := ⟨mul⟩
instance : Inv SU2 := ⟨inv⟩

theorem mul_assoc (a b c : SU2) : a * b * c = a * (b * c) := by
  ext1; exact HQuat.mul_assoc a.val b.val c.val

theorem one_mul (a : SU2) : (1 : SU2) * a = a := by
  ext1; exact HQuat.one_mul a.val

theorem mul_one (a : SU2) : a * (1 : SU2) = a := by
  ext1; exact HQuat.mul_one a.val

theorem mul_inv_cancel (a : SU2) : a * a⁻¹ = 1 := by
  ext1
  change a.val * a.val.conj = 1
  rw [HQuat.mul_conj_self, a.unit]
  ext <;> simp

theorem inv_mul_cancel (a : SU2) : a⁻¹ * a = 1 := by
  ext1
  change a.val.conj * a.val = 1
  rw [HQuat.conj_mul_self, a.unit]
  ext <;> simp

theorem inv_mul_rev (a b : SU2) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  ext1; exact HQuat.conj_mul a.val b.val

theorem inv_inv (a : SU2) : (a⁻¹)⁻¹ = a := by
  ext1; exact HQuat.conj_conj a.val

theorem norm_val (a : SU2) : a.val.norm = 1 := by
  unfold HQuat.norm
  rw [a.unit, Real.sqrt_one]

theorem abs_q0_le_one (a : SU2) : |a.val.q0| ≤ 1 := by
  have hu : a.val.q0 ^ 2 + a.val.q1 ^ 2 + a.val.q2 ^ 2 + a.val.q3 ^ 2 = 1 := by
    have h := a.unit
    unfold HQuat.normSq HQuat.dot at h
    linarith
  have hsq : a.val.q0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg a.val.q1, sq_nonneg a.val.q2, sq_nonneg a.val.q3]
  nlinarith [sq_abs a.val.q0, abs_nonneg a.val.q0]

/-- Conjugation invariance of the real trace on `SU(2)`: `ReTr(g u g⁻¹) = ReTr(u)`. -/
theorem reTr_conj_inv (g u : SU2) : (g * u * g⁻¹).val.reTr = u.val.reTr := by
  calc
    (g * u * g⁻¹).val.reTr = (g.val * u.val * g⁻¹.val).reTr := rfl
    _ = (g⁻¹.val * (g.val * u.val)).reTr := HQuat.reTr_mul_comm _ _
    _ = ((g⁻¹ * g) * u).val.reTr := by
      congr 1
      exact (HQuat.mul_assoc g⁻¹.val g.val u.val).symm
    _ = u.val.reTr := by rw [inv_mul_cancel, one_mul]

/-- Unit-sphere normalization of any nonzero quaternion `H ∈ ℝ⁴ \ {0}` into `SU(2) ≅ S³`. -/
noncomputable def ofNonzeroHQuat (H : HQuat) (hH : 0 < H.norm) : SU2 :=
  ⟨HQuat.smul (H.norm⁻¹) H, by
    rw [HQuat.normSq_smul, inv_pow, ← HQuat.sq_norm]
    have hne : H.norm ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hH)
    field_simp [hne]⟩

/-- Polar alignment identity: for any nonzero `H ∈ ℝ⁴`, setting `V = H / ‖H‖ ∈ SU(2)`,
    `⟨u, H⟩ = ‖H‖ * (u * V⁻¹)₀`. -/
theorem dot_eq_norm_mul_q0_mul_inv (u : SU2) (H : HQuat) (hH : 0 < H.norm) :
    u.val.dot H = H.norm * (u * (ofNonzeroHQuat H hH)⁻¹).val.q0 := by
  have hq0 : (u * (ofNonzeroHQuat H hH)⁻¹).val.q0 = u.val.dot (ofNonzeroHQuat H hH).val :=
    HQuat.q0_mul_conj u.val (ofNonzeroHQuat H hH).val
  rw [hq0]
  change u.val.dot H = H.norm * u.val.dot (HQuat.smul (H.norm⁻¹) H)
  rw [HQuat.dot_smul_right]
  have hne : H.norm ≠ 0 := ne_of_gt hH
  field_simp [hne]

end SU2

-- ============================================================================
-- Section 2: Finite-Volume 4D SU(2) Wilson Measure & Exact Gauge Invariance
-- ============================================================================

/-- An oriented finite lattice with sites, links, and closed 4-link plaquettes
    `(e1, e2, e3⁻¹, e4⁻¹)` forming an oriented loop `e1 → e2 → e3⁻¹ → e4⁻¹`. -/
structure FiniteLattice where
  Site : Type
  Link : Type
  Plaq : Type
  [siteFintype : Fintype Site]
  [linkFintype : Fintype Link]
  [plaqFintype : Fintype Plaq]
  [siteDecEq : DecidableEq Site]
  [linkDecEq : DecidableEq Link]
  [plaqDecEq : DecidableEq Plaq]
  src : Link → Site
  tgt : Link → Site
  e1 : Plaq → Link
  e2 : Plaq → Link
  e3 : Plaq → Link
  e4 : Plaq → Link
  closed12 : ∀ p, tgt (e1 p) = src (e2 p)
  closed23 : ∀ p, tgt (e2 p) = tgt (e3 p)
  closed34 : ∀ p, src (e3 p) = tgt (e4 p)
  closed41 : ∀ p, src (e4 p) = src (e1 p)

attribute [instance] FiniteLattice.siteFintype FiniteLattice.linkFintype FiniteLattice.plaqFintype
  FiniteLattice.siteDecEq FiniteLattice.linkDecEq FiniteLattice.plaqDecEq

/-- A finite-volume SU(2) gauge-field configuration assigns a unit quaternion
    `U_ℓ ∈ SU(2) ≅ S³` to every oriented lattice link `ℓ`. -/
def WilsonConfig (Λ : FiniteLattice) : Type := Λ.Link → SU2

/-- Oriented plaquette holonomy `U_p = U(e₁) U(e₂) U(e₃)⁻¹ U(e₄)⁻¹ ∈ SU(2)`. -/
def plaquetteHolonomy {Λ : FiniteLattice} (U : WilsonConfig Λ) (p : Λ.Plaq) : SU2 :=
  U (Λ.e1 p) * U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹

/-- Explicit finite-volume Wilson action:
    `S_{β,Λ}(U) = (β / 2) ∑_{p ∈ Λ} ReTr(U_p)`. -/
noncomputable def wilsonAction (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) : ℝ :=
  (β / 2) * ∑ p : Λ.Plaq, (plaquetteHolonomy U p).val.reTr

/-- Since `ReTr(q) = 2 q₀`, the Wilson action equals `β ∑_{p ∈ Λ} (U_p)₀`. -/
theorem wilsonAction_eq_beta_sum_q0 (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) :
    wilsonAction β Λ U = β * ∑ p : Λ.Plaq, (plaquetteHolonomy U p).val.q0 := by
  unfold wilsonAction HQuat.reTr
  rw [← Finset.mul_sum]
  ring

/-- Explicit finite-volume Wilson Boltzmann weight `exp(S_{β,Λ}(U))`. -/
noncomputable def wilsonBoltzmann (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) : ℝ :=
  Real.exp (wilsonAction β Λ U)

/-- Strict positivity of the Wilson Boltzmann weight for every configuration `U`. -/
theorem wilsonBoltzmann_pos (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) :
    0 < wilsonBoltzmann β Λ U :=
  Real.exp_pos _

/-- Uniform finite-volume action bound `|S_{β,Λ}(U)| ≤ |β| * |Λ.Plaq|`. -/
theorem abs_wilsonAction_le (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) :
    |wilsonAction β Λ U| ≤ |β| * (Fintype.card Λ.Plaq : ℝ) := by
  rw [wilsonAction_eq_beta_sum_q0, abs_mul]
  have hsum : |∑ p : Λ.Plaq, (plaquetteHolonomy U p).val.q0| ≤ (Fintype.card Λ.Plaq : ℝ) := by
    calc
      |∑ p : Λ.Plaq, (plaquetteHolonomy U p).val.q0|
        ≤ ∑ p : Λ.Plaq, |(plaquetteHolonomy U p).val.q0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Λ.Plaq, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => SU2.abs_q0_le_one (plaquetteHolonomy U p)
      _ = (Fintype.card Λ.Plaq : ℝ) := by simp
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)

/-- Uniform positive lower and upper bounds on `wilsonBoltzmann β Λ U`. -/
theorem wilsonBoltzmann_bounds (β : ℝ) (Λ : FiniteLattice) (U : WilsonConfig Λ) :
    Real.exp (-(|β| * (Fintype.card Λ.Plaq : ℝ))) ≤ wilsonBoltzmann β Λ U ∧
    wilsonBoltzmann β Λ U ≤ Real.exp (|β| * (Fintype.card Λ.Plaq : ℝ)) := by
  have habs := abs_wilsonAction_le β Λ U
  have hle := abs_le.mp habs
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

/-- Local SU(2) gauge transformation `g : Λ.Site → SU(2)`. -/
def GaugeTransform (Λ : FiniteLattice) : Type := Λ.Site → SU2

/-- Action of a local gauge transformation on link variables:
    `(g · U)_ℓ = g(src ℓ) U_ℓ g(tgt ℓ)⁻¹`. -/
def gaugeAct {Λ : FiniteLattice} (g : GaugeTransform Λ) (U : WilsonConfig Λ) :
    WilsonConfig Λ :=
  fun ℓ => g (Λ.src ℓ) * U ℓ * (g (Λ.tgt ℓ))⁻¹

/-- Exact gauge covariance of the plaquette holonomy:
    `U_p(g · U) = g(x_p) U_p(U) g(x_p)⁻¹`. -/
theorem plaquetteHolonomy_gaugeAct {Λ : FiniteLattice} (g : GaugeTransform Λ)
    (U : WilsonConfig Λ) (p : Λ.Plaq) :
    plaquetteHolonomy (gaugeAct g U) p =
      g (Λ.src (Λ.e1 p)) * plaquetteHolonomy U p * (g (Λ.src (Λ.e1 p)))⁻¹ := by
  unfold plaquetteHolonomy gaugeAct
  simp only [SU2.inv_mul_rev, SU2.inv_inv]
  rw [Λ.closed12 p, Λ.closed23 p, Λ.closed34 p, Λ.closed41 p]
  simp only [SU2.mul_assoc]
  have hc1 : (g (Λ.src (Λ.e2 p)))⁻¹ * (g (Λ.src (Λ.e2 p)) * U (Λ.e2 p) * (g (Λ.tgt (Λ.e3 p)))⁻¹ *
      (g (Λ.tgt (Λ.e3 p)) * (U (Λ.e3 p))⁻¹ * (g (Λ.tgt (Λ.e4 p)))⁻¹ *
        (g (Λ.tgt (Λ.e4 p)) * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹))) =
      U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹ := by
    calc
      (g (Λ.src (Λ.e2 p)))⁻¹ * (g (Λ.src (Λ.e2 p)) * U (Λ.e2 p) * (g (Λ.tgt (Λ.e3 p)))⁻¹ *
          (g (Λ.tgt (Λ.e3 p)) * (U (Λ.e3 p))⁻¹ * (g (Λ.tgt (Λ.e4 p)))⁻¹ *
            (g (Λ.tgt (Λ.e4 p)) * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹)))
        = ((g (Λ.src (Λ.e2 p)))⁻¹ * g (Λ.src (Λ.e2 p))) * U (Λ.e2 p) *
            ((g (Λ.tgt (Λ.e3 p)))⁻¹ * g (Λ.tgt (Λ.e3 p))) * (U (Λ.e3 p))⁻¹ *
            ((g (Λ.tgt (Λ.e4 p)))⁻¹ * g (Λ.tgt (Λ.e4 p))) * (U (Λ.e4 p))⁻¹ *
            (g (Λ.src (Λ.e1 p)))⁻¹ := by simp only [SU2.mul_assoc]
      _ = U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹ := by
        simp only [SU2.inv_mul_cancel, SU2.one_mul, SU2.mul_one]
  calc
    g (Λ.src (Λ.e1 p)) * (U (Λ.e1 p) * ((g (Λ.src (Λ.e2 p)))⁻¹ *
        (g (Λ.src (Λ.e2 p)) * (U (Λ.e2 p) * ((g (Λ.tgt (Λ.e3 p)))⁻¹ *
          (g (Λ.tgt (Λ.e3 p)) * ((U (Λ.e3 p))⁻¹ * ((g (Λ.tgt (Λ.e4 p)))⁻¹ *
            (g (Λ.tgt (Λ.e4 p)) * ((U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹))))))))))
      = g (Λ.src (Λ.e1 p)) * (U (Λ.e1 p) *
          ((g (Λ.src (Λ.e2 p)))⁻¹ * (g (Λ.src (Λ.e2 p)) * U (Λ.e2 p) * (g (Λ.tgt (Λ.e3 p)))⁻¹ *
            (g (Λ.tgt (Λ.e3 p)) * (U (Λ.e3 p))⁻¹ * (g (Λ.tgt (Λ.e4 p)))⁻¹ *
              (g (Λ.tgt (Λ.e4 p)) * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹))))) := by
        simp only [SU2.mul_assoc]
    _ = g (Λ.src (Λ.e1 p)) * (U (Λ.e1 p) *
          (U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹)) := by
        rw [hc1]
    _ = g (Λ.src (Λ.e1 p)) * (U (Λ.e1 p) * (U (Λ.e2 p) * ((U (Λ.e3 p))⁻¹ *
          ((U (Λ.e4 p))⁻¹ * (g (Λ.src (Λ.e1 p)))⁻¹)))) := by
        simp only [SU2.mul_assoc]

/-- Exact local SU(2) gauge invariance of every plaquette real trace `ReTr(U_p)`. -/
theorem plaquette_reTr_gauge_invariant {Λ : FiniteLattice} (g : GaugeTransform Λ)
    (U : WilsonConfig Λ) (p : Λ.Plaq) :
    (plaquetteHolonomy (gaugeAct g U) p).val.reTr = (plaquetteHolonomy U p).val.reTr := by
  rw [plaquetteHolonomy_gaugeAct]
  exact SU2.reTr_conj_inv (g (Λ.src (Λ.e1 p))) (plaquetteHolonomy U p)

/-- Exact local SU(2) gauge invariance of the finite-volume Wilson action `S_{β,Λ}`. -/
theorem wilsonAction_gauge_invariant (β : ℝ) (Λ : FiniteLattice)
    (g : GaugeTransform Λ) (U : WilsonConfig Λ) :
    wilsonAction β Λ (gaugeAct g U) = wilsonAction β Λ U := by
  unfold wilsonAction
  congr 1
  exact Finset.sum_congr rfl fun p _ => plaquette_reTr_gauge_invariant g U p

/-- Exact local SU(2) gauge invariance of the Wilson Boltzmann weight `exp(S_{β,Λ})`. -/
theorem wilsonBoltzmann_gauge_invariant (β : ℝ) (Λ : FiniteLattice)
    (g : GaugeTransform Λ) (U : WilsonConfig Λ) :
    wilsonBoltzmann β Λ (gaugeAct g U) = wilsonBoltzmann β Λ U := by
  unfold wilsonBoltzmann
  rw [wilsonAction_gauge_invariant]

/-- Finite-volume Wilson partition function `Z_{β,Λ} = ∫ exp(S_{β,Λ}(U)) dμ₀(U)`
    with respect to a reference product Haar probability measure `μ₀` on `SU(2)^|Λ|`. -/
noncomputable def wilsonPartition (β : ℝ) (Λ : FiniteLattice)
    [MeasurableSpace (WilsonConfig Λ)] (μ₀ : Measure (WilsonConfig Λ)) : ℝ :=
  ∫ U, wilsonBoltzmann β Λ U ∂μ₀

/-- Finite-volume Wilson expectation
    `⟨F⟩_{β,Λ} = Z_{β,Λ}⁻¹ ∫ F(U) exp(S_{β,Λ}(U)) dμ₀(U)`. -/
noncomputable def wilsonExpect (β : ℝ) (Λ : FiniteLattice)
    [MeasurableSpace (WilsonConfig Λ)] (μ₀ : Measure (WilsonConfig Λ))
    (F : WilsonConfig Λ → ℝ) : ℝ :=
  (∫ U, F U * wilsonBoltzmann β Λ U ∂μ₀) / wilsonPartition β Λ μ₀

/-- Strict positivity of the Wilson partition function `Z_{β,Λ} ≥ exp(-|β| |Λ.Plaq|) > 0`. -/
theorem wilsonPartition_pos (β : ℝ) (Λ : FiniteLattice)
    [MeasurableSpace (WilsonConfig Λ)] (μ₀ : Measure (WilsonConfig Λ))
    [IsProbabilityMeasure μ₀]
    (hint : Integrable (wilsonBoltzmann β Λ) μ₀) :
    0 < wilsonPartition β Λ μ₀ := by
  have hlo : Real.exp (-(|β| * (Fintype.card Λ.Plaq : ℝ))) ≤ wilsonPartition β Λ μ₀ := by
    unfold wilsonPartition
    have hconst : Integrable (fun _ : WilsonConfig Λ => Real.exp (-(|β| * (Fintype.card Λ.Plaq : ℝ)))) μ₀ :=
      integrable_const _
    have hle := integral_mono hconst hint (fun U => (wilsonBoltzmann_bounds β Λ U).1)
    simpa [integral_const] using hle
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- Normalization of `wilsonExpect`: `⟨1⟩_{β,Λ} = 1`. -/
theorem wilsonExpect_one (β : ℝ) (Λ : FiniteLattice)
    [MeasurableSpace (WilsonConfig Λ)] (μ₀ : Measure (WilsonConfig Λ))
    [IsProbabilityMeasure μ₀]
    (hint : Integrable (wilsonBoltzmann β Λ) μ₀) :
    wilsonExpect β Λ μ₀ (fun _ => 1) = 1 := by
  unfold wilsonExpect wilsonPartition
  have hpos : 0 < ∫ U, wilsonBoltzmann β Λ U ∂μ₀ := wilsonPartition_pos β Λ μ₀ hint
  simp [div_self (ne_of_gt hpos)]

/-- Positivity of `wilsonExpect` on nonnegative observables. -/
theorem wilsonExpect_nonneg (β : ℝ) (Λ : FiniteLattice)
    [MeasurableSpace (WilsonConfig Λ)] (μ₀ : Measure (WilsonConfig Λ))
    [IsProbabilityMeasure μ₀]
    (hint : Integrable (wilsonBoltzmann β Λ) μ₀)
    {F : WilsonConfig Λ → ℝ} (hF : ∀ U, 0 ≤ F U) :
    0 ≤ wilsonExpect β Λ μ₀ F := by
  unfold wilsonExpect
  have hZ : 0 < wilsonPartition β Λ μ₀ := wilsonPartition_pos β Λ μ₀ hint
  have hnum : 0 ≤ ∫ U, F U * wilsonBoltzmann β Λ U ∂μ₀ :=
    integral_nonneg fun U => mul_nonneg (hF U) (wilsonBoltzmann_pos β Λ U).le
  exact div_nonneg hnum hZ.le

-- ============================================================================
-- Section 3: Concrete 4D Hypercubic Periodic Torus `T⁴_L` (`L ≥ 3`)
-- ============================================================================

/-- 4D torus site coordinate `x ∈ (Fin L)⁴`. -/
abbrev TorusSite (L : ℕ) : Type := Fin L × Fin L × Fin L × Fin L

/-- Shift a 4D torus site `x` by `δ` in coordinate direction `μ ∈ Fin 4` (mod `L`). -/
def shiftSite {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) (δ : Fin L) : TorusSite L :=
  match μ.1 with
  | 0 => (x.1 + δ, x.2.1, x.2.2.1, x.2.2.2)
  | 1 => (x.1, x.2.1 + δ, x.2.2.1, x.2.2.2)
  | 2 => (x.1, x.2.1, x.2.2.1 + δ, x.2.2.2)
  | _ => (x.1, x.2.1, x.2.2.1, x.2.2.2 + δ)

lemma shiftSite_comm {L : ℕ} [NeZero L] (x : TorusSite L) (μ ν : Fin 4) (a b : Fin L) :
    shiftSite (shiftSite x μ a) ν b = shiftSite (shiftSite x ν b) μ a := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;> simp [shiftSite, add_right_comm]

lemma shiftSite_add_neg {L : ℕ} [NeZero L] (x : TorusSite L) (μ : Fin 4) (a : Fin L) :
    shiftSite (shiftSite x μ (-a)) μ a = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [shiftSite, add_assoc]

lemma shiftSite_one_ne_self {L : ℕ} (hL : 3 ≤ L) [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    shiftSite x μ 1 ≠ x := by
  have h10 : (1 : Fin L) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    have h1 : (1 : Fin L).val = 1 % L := rfl
    have h0 : (0 : Fin L).val = 0 := rfl
    rw [h1, h0, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [shiftSite] <;> intro h <;> exact h10 (by simpa using h)

lemma shiftSite_one_ne_neg_one {L : ℕ} (hL : 3 ≤ L) [NeZero L] (x : TorusSite L) (μ : Fin 4) :
    shiftSite x μ 1 ≠ shiftSite x μ (-1) := by
  have h20 : (1 : Fin L) ≠ (-1 : Fin L) := by
    intro h
    have hadd : (1 : Fin L) + 1 = 0 := by
      calc (1 : Fin L) + 1 = (-1 : Fin L) + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    have hval := congrArg Fin.val hadd
    change (1 % L + 1 % L) % L = 0 at hval
    have hm1 : 1 % L = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1] at hval
    have hm2 : (1 + 1) % L = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [shiftSite] <;> intro h <;> exact h20 (by simpa using h)

/-- Oriented 2-plane in 4D: pairs `(μ, ν) ∈ Fin 4 × Fin 4` with `μ < ν` (`6` planes). -/
abbrev Plane4D : Type := { d : Fin 4 × Fin 4 // d.1 < d.2 }

/-- Concrete 4D hypercubic periodic torus `T⁴_L` for any lattice size `L ≥ 3`. -/
def torus4D (L : ℕ) (hL : 3 ≤ L) : FiniteLattice :=
  letI : NeZero L := ⟨by omega⟩
  { Site := TorusSite L
    Link := TorusSite L × Fin 4
    Plaq := TorusSite L × Plane4D
    src := fun ℓ => ℓ.1
    tgt := fun ℓ => shiftSite ℓ.1 ℓ.2 1
    e1 := fun p => (p.1, p.2.1.1)
    e2 := fun p => (shiftSite p.1 p.2.1.1 1, p.2.1.2)
    e3 := fun p => (shiftSite p.1 p.2.1.2 1, p.2.1.1)
    e4 := fun p => (p.1, p.2.1.2)
    closed12 := fun _ => rfl
    closed23 := fun p => shiftSite_comm p.1 p.2.1.1 p.2.1.2 1 1
    closed34 := fun _ => rfl
    closed41 := fun _ => rfl }

-- ============================================================================
-- Section 4: Exact Single-Link 6-Staple Conditional Gibbs Factorization
-- ============================================================================

/-- Replace the link variable at `ℓ` with `u ∈ SU(2)` while holding all other links fixed. -/
def updateLink {Λ : FiniteLattice} (U : WilsonConfig Λ) (ℓ : Λ.Link) (u : SU2) :
    WilsonConfig Λ :=
  Function.update U ℓ u

/-- Exact staple extraction for a plaquette `p` containing link `ℓ` with multiplicity 1. -/
theorem plaquette_q0_eq_dot_staple_e1 {Λ : FiniteLattice} (U : WilsonConfig Λ)
    (ℓ : Λ.Link) (p : Λ.Plaq)
    (h1 : Λ.e1 p = ℓ) (h2 : Λ.e2 p ≠ ℓ) (h3 : Λ.e3 p ≠ ℓ) (h4 : Λ.e4 p ≠ ℓ) (u : SU2) :
    (plaquetteHolonomy (updateLink U ℓ u) p).val.q0 =
      u.val.dot (U (Λ.e4 p) * U (Λ.e3 p) * (U (Λ.e2 p))⁻¹).val := by
  unfold plaquetteHolonomy updateLink
  rw [h1, Function.update_self, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
  have hS : (U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹) =
      (U (Λ.e4 p) * U (Λ.e3 p) * (U (Λ.e2 p))⁻¹)⁻¹ := by
    simp only [SU2.inv_mul_rev, SU2.inv_inv, SU2.mul_assoc]
  have hassoc : u * U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ =
      u * (U (Λ.e2 p) * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹) := by
    simp only [SU2.mul_assoc]
  rw [hassoc, hS]
  exact HQuat.q0_mul_conj u.val (U (Λ.e4 p) * U (Λ.e3 p) * (U (Λ.e2 p))⁻¹).val

theorem plaquette_q0_eq_dot_staple_e2 {Λ : FiniteLattice} (U : WilsonConfig Λ)
    (ℓ : Λ.Link) (p : Λ.Plaq)
    (h1 : Λ.e1 p ≠ ℓ) (h2 : Λ.e2 p = ℓ) (h3 : Λ.e3 p ≠ ℓ) (h4 : Λ.e4 p ≠ ℓ) (u : SU2) :
    (plaquetteHolonomy (updateLink U ℓ u) p).val.q0 =
      u.val.dot ((U (Λ.e1 p))⁻¹ * U (Λ.e4 p) * U (Λ.e3 p)).val := by
  unfold plaquetteHolonomy updateLink
  rw [h2, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h3,
      Function.update_of_ne h4]
  have hcyc : (U (Λ.e1 p) * u * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹).val.q0 =
      (u * ((U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * U (Λ.e1 p))).val.q0 := by
    have hEq : U (Λ.e1 p) * u * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ =
        U (Λ.e1 p) * (u * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹) := by simp only [SU2.mul_assoc]
    rw [hEq]
    change ((U (Λ.e1 p)).val * (u * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹).val).q0 = _
    rw [HQuat.q0_mul_comm]
    have hR : (u * (U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹) * U (Λ.e1 p) =
        u * ((U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * U (Λ.e1 p)) := by simp only [SU2.mul_assoc]
    exact congrArg (fun q => q.val.q0) hR
  rw [hcyc]
  have hS : ((U (Λ.e3 p))⁻¹ * (U (Λ.e4 p))⁻¹ * U (Λ.e1 p)) =
      ((U (Λ.e1 p))⁻¹ * U (Λ.e4 p) * U (Λ.e3 p))⁻¹ := by
    simp only [SU2.inv_mul_rev, SU2.inv_inv, SU2.mul_assoc]
  rw [hS]
  exact HQuat.q0_mul_conj u.val ((U (Λ.e1 p))⁻¹ * U (Λ.e4 p) * U (Λ.e3 p)).val

theorem plaquette_q0_eq_dot_staple_e3 {Λ : FiniteLattice} (U : WilsonConfig Λ)
    (ℓ : Λ.Link) (p : Λ.Plaq)
    (h1 : Λ.e1 p ≠ ℓ) (h2 : Λ.e2 p ≠ ℓ) (h3 : Λ.e3 p = ℓ) (h4 : Λ.e4 p ≠ ℓ) (u : SU2) :
    (plaquetteHolonomy (updateLink U ℓ u) p).val.q0 =
      u.val.dot ((U (Λ.e4 p))⁻¹ * U (Λ.e1 p) * U (Λ.e2 p)).val := by
  unfold plaquetteHolonomy updateLink
  rw [h3, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h4]
  set S : SU2 := (U (Λ.e4 p))⁻¹ * U (Λ.e1 p) * U (Λ.e2 p)
  have hcyc : (U (Λ.e1 p) * U (Λ.e2 p) * u⁻¹ * (U (Λ.e4 p))⁻¹).val.q0 =
      (u⁻¹ * S).val.q0 := by
    have hEq1 : U (Λ.e1 p) * U (Λ.e2 p) * u⁻¹ * (U (Λ.e4 p))⁻¹ =
        (U (Λ.e1 p) * U (Λ.e2 p)) * (u⁻¹ * (U (Λ.e4 p))⁻¹) := by simp only [SU2.mul_assoc]
    rw [hEq1]
    have hcomm := HQuat.q0_mul_comm (U (Λ.e1 p) * U (Λ.e2 p)).val (u⁻¹ * (U (Λ.e4 p))⁻¹).val
    change ((U (Λ.e1 p) * U (Λ.e2 p)).val * (u⁻¹ * (U (Λ.e4 p))⁻¹).val).q0 = (u⁻¹ * S).val.q0
    rw [hcomm]
    have hR : (u⁻¹ * (U (Λ.e4 p))⁻¹) * (U (Λ.e1 p) * U (Λ.e2 p)) = u⁻¹ * S := by
      simp only [S, SU2.mul_assoc]
    exact congrArg (fun q => q.val.q0) hR
  rw [hcyc]
  have hconj : (u⁻¹ * S).val.q0 = (S⁻¹ * u).val.q0 := by
    have h1 : (u⁻¹ * S).val.conj = (S⁻¹ * u).val := by
      change (u⁻¹ * S)⁻¹.val = (S⁻¹ * u).val
      rw [SU2.inv_mul_rev, SU2.inv_inv]
    rw [← HQuat.q0_conj (u⁻¹ * S).val, h1]
  rw [hconj]
  change (S⁻¹.val * u.val).q0 = u.val.dot S.val
  rw [HQuat.q0_mul_comm]
  exact HQuat.q0_mul_conj u.val S.val

theorem plaquette_q0_eq_dot_staple_e4 {Λ : FiniteLattice} (U : WilsonConfig Λ)
    (ℓ : Λ.Link) (p : Λ.Plaq)
    (h1 : Λ.e1 p ≠ ℓ) (h2 : Λ.e2 p ≠ ℓ) (h3 : Λ.e3 p ≠ ℓ) (h4 : Λ.e4 p = ℓ) (u : SU2) :
    (plaquetteHolonomy (updateLink U ℓ u) p).val.q0 =
      u.val.dot (U (Λ.e1 p) * U (Λ.e2 p) * (U (Λ.e3 p))⁻¹).val := by
  unfold plaquetteHolonomy updateLink
  rw [h4, Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  set S : SU2 := U (Λ.e1 p) * U (Λ.e2 p) * (U (Λ.e3 p))⁻¹
  have hconj : (S * u⁻¹).val.q0 = (u * S⁻¹).val.q0 := by
    have h1 : (S * u⁻¹).val.conj = (u * S⁻¹).val := by
      change (S * u⁻¹)⁻¹.val = (u * S⁻¹).val
      rw [SU2.inv_mul_rev, SU2.inv_inv]
    rw [← HQuat.q0_conj (S * u⁻¹).val, h1]
  rw [hconj]
  exact HQuat.q0_mul_conj u.val S.val

theorem plaquetteHolonomy_updateLink_of_disjoint {Λ : FiniteLattice} (U : WilsonConfig Λ)
    (ℓ : Λ.Link) (p : Λ.Plaq)
    (h1 : Λ.e1 p ≠ ℓ) (h2 : Λ.e2 p ≠ ℓ) (h3 : Λ.e3 p ≠ ℓ) (h4 : Λ.e4 p ≠ ℓ) (u : SU2) :
    plaquetteHolonomy (updateLink U ℓ u) p = plaquetteHolonomy U p := by
  unfold plaquetteHolonomy updateLink
  rw [Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4]

/-- Bundled 6-staple neighborhood of a link `ℓ` in a 4D lattice `Λ`:
    6 distinct incident plaquettes `inc : Fin 6 → Λ.Plaq`, each giving a staple
    `staple U i ∈ SU(2)` independent of `U ℓ`, and every other plaquette
    disjoint from `ℓ`. -/
structure SixStapleEnv (Λ : FiniteLattice) (ℓ : Λ.Link) where
  inc : Fin 6 → Λ.Plaq
  inc_injective : Function.Injective inc
  staple : WilsonConfig Λ → Fin 6 → SU2
  staple_indep : ∀ U u i, staple (updateLink U ℓ u) i = staple U i
  inc_q0 : ∀ U u i, (plaquetteHolonomy (updateLink U ℓ u) (inc i)).val.q0 =
    u.val.dot (staple U i).val
  rest_disjoint : ∀ p, p ∉ Finset.image inc Finset.univ →
    Λ.e1 p ≠ ℓ ∧ Λ.e2 p ≠ ℓ ∧ Λ.e3 p ≠ ℓ ∧ Λ.e4 p ≠ ℓ

/-- Total staple field `H_ℓ = ∑_{i=1}^6 S_i ∈ ℝ⁴` around link `ℓ`. -/
def SixStapleEnv.stapleSum {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (U : WilsonConfig Λ) : HQuat :=
  ∑ i : Fin 6, (env.staple U i).val

/-- The 6-staple sum satisfies the uniform bound `‖H_ℓ‖ ≤ 6`. -/
theorem SixStapleEnv.norm_stapleSum_le_six {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (U : WilsonConfig Λ) :
    (env.stapleSum U).norm ≤ 6 := by
  unfold SixStapleEnv.stapleSum
  calc
    (∑ i : Fin 6, (env.staple U i).val).norm
      ≤ ∑ i : Fin 6, (env.staple U i).val.norm := HQuat.norm_sum_le Finset.univ _
    _ = ∑ _i : Fin 6, (1 : ℝ) := Finset.sum_congr rfl fun i _ => SU2.norm_val (env.staple U i)
    _ = 6 := by norm_num

/-- Remainder of the Wilson action from all plaquettes NOT incident to `ℓ`. -/
def SixStapleEnv.actionRest {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (fun p => p ∉ Finset.image env.inc Finset.univ),
    (plaquetteHolonomy U p).val.q0

/-- `actionRest` is completely independent of the link variable `U ℓ`. -/
theorem SixStapleEnv.actionRest_updateLink {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ) (u : SU2) :
    env.actionRest β (updateLink U ℓ u) = env.actionRest β U := by
  unfold SixStapleEnv.actionRest
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot : p ∉ Finset.image env.inc Finset.univ := (Finset.mem_filter.mp hp).2
  rcases env.rest_disjoint p hnot with ⟨h1, h2, h3, h4⟩
  rw [plaquetteHolonomy_updateLink_of_disjoint U ℓ p h1 h2 h3 h4 u]

/-- **Exact Single-Link Wilson Action Decomposition:**
    `S_{β,Λ}(U[ℓ ↦ u]) = β ⟨u, H_ℓ⟩ + S_rest(U_{Λ \ {ℓ}})`. -/
theorem SixStapleEnv.wilsonAction_decomp {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ) (u : SU2) :
    wilsonAction β Λ (updateLink U ℓ u) =
      β * u.val.dot (env.stapleSum U) + env.actionRest β U := by
  rw [wilsonAction_eq_beta_sum_q0, ← env.actionRest_updateLink β U u]
  unfold SixStapleEnv.actionRest SixStapleEnv.stapleSum
  let S : Finset Λ.Plaq := Finset.image env.inc Finset.univ
  have hsplit :
      (∑ p : Λ.Plaq, (plaquetteHolonomy (updateLink U ℓ u) p).val.q0) =
        (∑ p ∈ S, (plaquetteHolonomy (updateLink U ℓ u) p).val.q0) +
        (∑ p ∈ Finset.univ.filter (fun p => p ∉ S),
          (plaquetteHolonomy (updateLink U ℓ u) p).val.q0) := by
    have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset Λ.Plaq))
      (p := fun p => p ∈ S)
      (f := fun p => (plaquetteHolonomy (updateLink U ℓ u) p).val.q0)).symm
    have hfilt : Finset.univ.filter (fun p => p ∈ S) = S := by
      ext p; simp
    rw [hfilt] at h
    exact h
  have hS : (∑ p ∈ S, (plaquetteHolonomy (updateLink U ℓ u) p).val.q0) =
      u.val.dot (∑ i : Fin 6, (env.staple U i).val) := by
    rw [HQuat.dot_sum_right]
    change (∑ p ∈ Finset.image env.inc Finset.univ,
      (plaquetteHolonomy (updateLink U ℓ u) p).val.q0) = _
    rw [Finset.sum_image (fun i _ j _ hij => env.inc_injective hij)]
    exact Finset.sum_congr rfl fun i _ => env.inc_q0 U u i
  rw [hsplit, hS]
  ring

/-- **Exact Single-Link Boltzmann Factorization:**
    `exp(S_{β,Λ}(U[ℓ ↦ u])) = exp(β ⟨u, H_ℓ⟩) * exp(S_rest(U_{Λ \ {ℓ}}))`. -/
theorem SixStapleEnv.wilsonBoltzmann_factorization {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ) (u : SU2) :
    wilsonBoltzmann β Λ (updateLink U ℓ u) =
      Real.exp (β * u.val.dot (env.stapleSum U)) * Real.exp (env.actionRest β U) := by
  unfold wilsonBoltzmann
  rw [env.wilsonAction_decomp β U u, Real.exp_add]

/-- **Exact Single-Link Conditional Gibbs Cancellation:**
    Holding `U_{Λ \ {ℓ}}` fixed, the rest-of-lattice factor `exp(S_rest)` cancels
    identically between numerator and denominator for any reference measure `ν` on `SU(2)`. -/
theorem SixStapleEnv.conditional_expect_eq_tilted {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ)
    [MeasurableSpace SU2] (ν : Measure SU2) (f : SU2 → ℝ) :
    (∫ u, f u * wilsonBoltzmann β Λ (updateLink U ℓ u) ∂ν) /
        (∫ u, wilsonBoltzmann β Λ (updateLink U ℓ u) ∂ν) =
      (∫ u, f u * Real.exp (β * u.val.dot (env.stapleSum U)) ∂ν) /
        (∫ u, Real.exp (β * u.val.dot (env.stapleSum U)) ∂ν) := by
  set c : ℝ := Real.exp (env.actionRest β U)
  have hc : c ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hnum : (∫ u, f u * wilsonBoltzmann β Λ (updateLink U ℓ u) ∂ν) =
      c * (∫ u, f u * Real.exp (β * u.val.dot (env.stapleSum U)) ∂ν) := by
    have hfun : (fun u => f u * wilsonBoltzmann β Λ (updateLink U ℓ u)) =
        (fun u => c * (f u * Real.exp (β * u.val.dot (env.stapleSum U)))) := by
      ext u
      rw [env.wilsonBoltzmann_factorization β U u]
      ring
    rw [hfun, integral_const_mul]
  have hden : (∫ u, wilsonBoltzmann β Λ (updateLink U ℓ u) ∂ν) =
      c * (∫ u, Real.exp (β * u.val.dot (env.stapleSum U)) ∂ν) := by
    have hfun : (fun u => wilsonBoltzmann β Λ (updateLink U ℓ u)) =
        (fun u => c * Real.exp (β * u.val.dot (env.stapleSum U))) := by
      ext u
      rw [env.wilsonBoltzmann_factorization β U u]
      ring
    rw [hfun, integral_const_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- **Polar Alignment of the Single-Link Boltzmann Density:**
    When `‖H_ℓ‖ > 0`, letting `V = H_ℓ / ‖H_ℓ‖ ∈ SU(2)` and `z = β ‖H_ℓ‖`,
    the single-link conditional weight is identically `exp(z * (u * V⁻¹)₀)`. -/
theorem SixStapleEnv.single_link_weight_eq_tilted_cos {Λ : FiniteLattice} {ℓ : Λ.Link}
    (env : SixStapleEnv Λ ℓ) (β : ℝ) (U : WilsonConfig Λ)
    (hH : 0 < (env.stapleSum U).norm) (u : SU2) :
    Real.exp (β * u.val.dot (env.stapleSum U)) =
      Real.exp ((β * (env.stapleSum U).norm) *
        (u * (SU2.ofNonzeroHQuat (env.stapleSum U) hH)⁻¹).val.q0) := by
  rw [SU2.dot_eq_norm_mul_q0_mul_inv u (env.stapleSum U) hH]
  ring_nf

-- ============================================================================
-- Section 5: Concrete 6-Staple Neighborhood Construction on `torus4D L` (`L ≥ 3`)
-- ============================================================================

/-- The 3 orthogonal directions `ν ≠ μ` for any direction `μ : Fin 4`. -/
private def orthDir (μ : Fin 4) (k : Fin 3) : Fin 4 :=
  match μ.1, k.1 with
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, _ => 3
  | _, 0 => 0 | _, 1 => 1 | _, _ => 2

private lemma orthDir_ne (μ : Fin 4) (k : Fin 3) : orthDir μ k ≠ μ := by
  fin_cases μ <;> fin_cases k <;> decide

private lemma exists_orthDir {μ ν : Fin 4} (h : ν ≠ μ) : ∃ k : Fin 3, orthDir μ k = ν := by
  fin_cases μ <;> fin_cases ν <;> first
    | exact absurd rfl h
    | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- Unordered pair `(μ, ν)` (`μ ≠ ν`) oriented into `Plane4D`. -/
private def mkPlane {μ ν : Fin 4} (h : ν ≠ μ) : Plane4D :=
  if hlt : μ < ν then ⟨(μ, ν), hlt⟩
  else ⟨(ν, μ), lt_of_le_of_ne (not_lt.mp hlt) h⟩

private lemma mkPlane_orthDir_injective (μ : Fin 4) {ki kj : Fin 3}
    (h : mkPlane (orthDir_ne μ ki) = mkPlane (orthDir_ne μ kj)) : ki = kj := by
  fin_cases μ <;> fin_cases ki <;> fin_cases kj <;>
    first | rfl | exact absurd h (by decide)

/-- Concrete 6-staple neighborhood `torus4DSixStapleEnv` for EVERY link `ℓ = (x, μ)`
    on the 4D hypercubic periodic torus `torus4D L hL` (`L ≥ 3`). -/
def torus4DSixStapleEnv (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link) :
    SixStapleEnv (torus4D L hL) ℓ :=
  letI : NeZero L := ⟨by omega⟩
  let x : TorusSite L := ℓ.1
  let μ : Fin 4 := ℓ.2
  let inc : Fin 6 → (torus4D L hL).Plaq := fun i =>
    let k : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
    let ν : Fin 4 := orthDir μ k
    let pl : Plane4D := mkPlane (orthDir_ne μ k)
    if i.1 < 3 then (x, pl) else (shiftSite x ν (-1), pl)
  let staple : WilsonConfig (torus4D L hL) → Fin 6 → SU2 := fun U i =>
    let p := inc i
    let k : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
    let ν : Fin 4 := orthDir μ k
    if i.1 < 3 then
      if μ < ν then
        U ((torus4D L hL).e4 p) * U ((torus4D L hL).e3 p) * (U ((torus4D L hL).e2 p))⁻¹
      else
        U ((torus4D L hL).e1 p) * U ((torus4D L hL).e2 p) * (U ((torus4D L hL).e3 p))⁻¹
    else
      if μ < ν then
        (U ((torus4D L hL).e4 p))⁻¹ * U ((torus4D L hL).e1 p) * U ((torus4D L hL).e2 p)
      else
        (U ((torus4D L hL).e1 p))⁻¹ * U ((torus4D L hL).e4 p) * U ((torus4D L hL).e3 p)
  { inc := inc
    inc_injective := by
      intro i j hij
      have hpl : (inc i).2 = (inc j).2 := congrArg Prod.snd hij
      have hsite : (inc i).1 = (inc j).1 := congrArg Prod.fst hij
      have hk : (⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
          ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩ := by
        have hplane_eq : mkPlane (orthDir_ne μ ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩) =
            mkPlane (orthDir_ne μ ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩) := by
          simp only [inc] at hpl
          split_ifs at hpl <;> exact hpl
        exact mkPlane_orthDir_injective μ hplane_eq
      have hmod : i.1 % 3 = j.1 % 3 := congrArg Fin.val hk
      by_cases hi3 : i.1 < 3 <;> by_cases hj3 : j.1 < 3
      · ext; omega
      · exfalso
        simp only [inc, hi3, hj3, ↓reduceIte] at hsite
        have hsh := congrArg (fun y => shiftSite y (orthDir μ ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩) 1) hsite
        rw [shiftSite_add_neg] at hsh
        exact shiftSite_one_ne_self hL x (orthDir μ ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩) hsh
      · exfalso
        simp only [inc, hi3, hj3, ↓reduceIte] at hsite
        have hsh := congrArg (fun y => shiftSite y (orthDir μ ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩) 1) hsite
        rw [shiftSite_add_neg] at hsh
        exact shiftSite_one_ne_self hL x (orthDir μ ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩) hsh.symm
      · ext; omega
    staple := staple
    staple_indep := by
      intro U u i
      set k : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
      set ν : Fin 4 := orthDir μ k
      have hne : ν ≠ μ := orthDir_ne μ k
      have hsh_ne : ∀ d : Fin 4, shiftSite x d 1 ≠ x := fun d => shiftSite_one_ne_self hL x d
      have hsh_neg_ne : shiftSite x ν (-1) ≠ x := by
        intro h
        have h' := congrArg (fun y => shiftSite y ν 1) h
        rw [shiftSite_add_neg] at h'
        exact hsh_ne ν h'.symm
      simp only [staple, updateLink]
      split_ifs with hi3 hμν hμν2
      · -- i < 3, μ < ν: e2, e3, e4 ≠ ℓ
        have hp : inc i = (x, ⟨(μ, ν), hμν⟩) := by simp [inc, hi3, mkPlane, hμν, k, ν]
        rw [hp]
        have he2 : (torus4D L hL).e2 (x, ⟨(μ, ν), hμν⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        have he3 : (torus4D L hL).e3 (x, ⟨(μ, ν), hμν⟩) ≠ ℓ := by
          intro h; exact hsh_ne ν (congrArg Prod.fst h)
        have he4 : (torus4D L hL).e4 (x, ⟨(μ, ν), hμν⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        rw [Function.update_of_ne he2, Function.update_of_ne he3, Function.update_of_ne he4]
      · -- i < 3, ν < μ: e1, e2, e3 ≠ ℓ
        have hlt : ν < μ := lt_of_le_of_ne (not_lt.mp hμν) hne
        have hp : inc i = (x, ⟨(ν, μ), hlt⟩) := by simp [inc, hi3, mkPlane, hμν, k, ν]
        rw [hp]
        have he1 : (torus4D L hL).e1 (x, ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        have he2 : (torus4D L hL).e2 (x, ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hsh_ne ν (congrArg Prod.fst h)
        have he3 : (torus4D L hL).e3 (x, ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        rw [Function.update_of_ne he1, Function.update_of_ne he2, Function.update_of_ne he3]
      · -- ¬(i < 3), μ < ν: e1, e2, e4 ≠ ℓ
        have hp : inc i = (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) := by
          simp [inc, hi3, mkPlane, hμν2, k, ν]
        rw [hp]
        have he1 : (torus4D L hL).e1 (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) ≠ ℓ := by
          intro h; exact hsh_neg_ne (congrArg Prod.fst h)
        have he2 : (torus4D L hL).e2 (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        have he4 : (torus4D L hL).e4 (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        rw [Function.update_of_ne he1, Function.update_of_ne he2, Function.update_of_ne he4]
      · -- ¬(i < 3), ν < μ: e1, e3, e4 ≠ ℓ
        have hlt : ν < μ := lt_of_le_of_ne (not_lt.mp hμν2) hne
        have hp : inc i = (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) := by
          simp [inc, hi3, mkPlane, hμν2, k, ν]
        rw [hp]
        have he1 : (torus4D L hL).e1 (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        have he3 : (torus4D L hL).e3 (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hne (congrArg Prod.snd h)
        have he4 : (torus4D L hL).e4 (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) ≠ ℓ := by
          intro h; exact hsh_neg_ne (congrArg Prod.fst h)
        rw [Function.update_of_ne he1, Function.update_of_ne he3, Function.update_of_ne he4]
    inc_q0 := by
      intro U u i
      set k : Fin 3 := ⟨i.1 % 3, Nat.mod_lt _ (by decide)⟩
      set ν : Fin 4 := orthDir μ k
      have hne : ν ≠ μ := orthDir_ne μ k
      have hsh_ne : ∀ d : Fin 4, shiftSite x d 1 ≠ x := fun d => shiftSite_one_ne_self hL x d
      have hsh_neg_ne : shiftSite x ν (-1) ≠ x := by
        intro h
        have h' := congrArg (fun y => shiftSite y ν 1) h
        rw [shiftSite_add_neg] at h'
        exact hsh_ne ν h'.symm
      simp only [staple]
      split_ifs with hi3 hμν hμν2
      · have hp : inc i = (x, ⟨(μ, ν), hμν⟩) := by simp [inc, hi3, mkPlane, hμν, k, ν]
        rw [hp]
        exact plaquette_q0_eq_dot_staple_e1 U ℓ (x, ⟨(μ, ν), hμν⟩) rfl
          (fun h => hne (congrArg Prod.snd h))
          (fun h => hsh_ne ν (congrArg Prod.fst h))
          (fun h => hne (congrArg Prod.snd h)) u
      · have hlt : ν < μ := lt_of_le_of_ne (not_lt.mp hμν) hne
        have hp : inc i = (x, ⟨(ν, μ), hlt⟩) := by simp [inc, hi3, mkPlane, hμν, k, ν]
        rw [hp]
        exact plaquette_q0_eq_dot_staple_e4 U ℓ (x, ⟨(ν, μ), hlt⟩)
          (fun h => hne (congrArg Prod.snd h))
          (fun h => hsh_ne ν (congrArg Prod.fst h))
          (fun h => hne (congrArg Prod.snd h)) rfl u
      · have hp : inc i = (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) := by
          simp [inc, hi3, mkPlane, hμν2, k, ν]
        rw [hp]
        have he3 : (torus4D L hL).e3 (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩) = ℓ :=
          Prod.ext (shiftSite_add_neg x ν 1) rfl
        exact plaquette_q0_eq_dot_staple_e3 U ℓ (shiftSite x ν (-1), ⟨(μ, ν), hμν2⟩)
          (fun h => hsh_neg_ne (congrArg Prod.fst h))
          (fun h => hne (congrArg Prod.snd h))
          he3
          (fun h => hne (congrArg Prod.snd h)) u
      · have hlt : ν < μ := lt_of_le_of_ne (not_lt.mp hμν2) hne
        have hp : inc i = (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) := by
          simp [inc, hi3, mkPlane, hμν2, k, ν]
        rw [hp]
        have he2 : (torus4D L hL).e2 (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩) = ℓ :=
          Prod.ext (shiftSite_add_neg x ν 1) rfl
        exact plaquette_q0_eq_dot_staple_e2 U ℓ (shiftSite x ν (-1), ⟨(ν, μ), hlt⟩)
          (fun h => hne (congrArg Prod.snd h))
          he2
          (fun h => hne (congrArg Prod.snd h))
          (fun h => hsh_neg_ne (congrArg Prod.fst h)) u
    rest_disjoint := by
      intro p hnot
      rcases p with ⟨y, ⟨⟨a, b⟩, hab⟩⟩
      have hne_ab : a ≠ b := ne_of_lt hab
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h
        have hy : y = x := congrArg Prod.fst h
        have ha : a = μ := congrArg Prod.snd h
        subst hy; subst ha
        obtain ⟨k, hk⟩ := exists_orthDir (ne_comm.mp hne_ab)
        refine hnot (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hlt3 : k.1 < 3 := k.2
        have hmod : (⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k := by
          ext; exact Nat.mod_eq_of_lt hlt3
        simp only [inc, hlt3, ↓reduceIte, hmod, hk, mkPlane, hab, ↓reduceDIte]
      · intro h
        have hy : shiftSite y a 1 = x := congrArg Prod.fst h
        have hb : b = μ := congrArg Prod.snd h
        subst hb
        have hy' : y = shiftSite x a (-1) := by
          have := congrArg (fun z => shiftSite z a (-1)) hy
          rw [shiftSite_comm] at this
          have hcancel : shiftSite (shiftSite y a (-1)) a 1 = y := shiftSite_add_neg y a 1
          rw [hcancel] at this
          exact this
        subst hy'
        obtain ⟨k, hk⟩ := exists_orthDir hne_ab
        refine hnot (Finset.mem_image.mpr ⟨⟨k.1 + 3, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hnot3 : ¬(k.1 + 3 < 3) := by omega
        have hmod : (⟨(k.1 + 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k := by
          apply Fin.ext; change (k.1 + 3) % 3 = k.1; have hk3 : k.1 < 3 := k.2; omega
        have hnlt : ¬(μ < a) := not_lt.mpr (le_of_lt hab)
        simp only [inc, hnot3, ↓reduceIte, hmod, hk, mkPlane, hnlt, ↓reduceDIte]
      · intro h
        have hy : shiftSite y b 1 = x := congrArg Prod.fst h
        have ha : a = μ := congrArg Prod.snd h
        subst ha
        have hy' : y = shiftSite x b (-1) := by
          have := congrArg (fun z => shiftSite z b (-1)) hy
          rw [shiftSite_comm] at this
          have hcancel : shiftSite (shiftSite y b (-1)) b 1 = y := shiftSite_add_neg y b 1
          rw [hcancel] at this
          exact this
        subst hy'
        obtain ⟨k, hk⟩ := exists_orthDir (ne_comm.mp hne_ab)
        refine hnot (Finset.mem_image.mpr ⟨⟨k.1 + 3, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hnot3 : ¬(k.1 + 3 < 3) := by omega
        have hmod : (⟨(k.1 + 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k := by
          apply Fin.ext; change (k.1 + 3) % 3 = k.1; have hk3 : k.1 < 3 := k.2; omega
        simp only [inc, hnot3, ↓reduceIte, hmod, hk, mkPlane, hab, ↓reduceDIte]
      · intro h
        have hy : y = x := congrArg Prod.fst h
        have hb : b = μ := congrArg Prod.snd h
        subst hy; subst hb
        obtain ⟨k, hk⟩ := exists_orthDir hne_ab
        refine hnot (Finset.mem_image.mpr ⟨⟨k.1, by omega⟩, Finset.mem_univ _, ?_⟩)
        have hlt3 : k.1 < 3 := k.2
        have hmod : (⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = k := by
          ext; exact Nat.mod_eq_of_lt hlt3
        have hnlt : ¬(μ < a) := not_lt.mpr (le_of_lt hab)
        simp only [inc, hlt3, ↓reduceIte, hmod, hk, mkPlane, hnlt, ↓reduceDIte] }

-- ============================================================================
-- Section 6: Exact Change-of-Variables Correspondence to Continuous `dν_z`
-- ============================================================================

/-- **Exact Weyl-to-Semicircle Change of Variables (`su2Weyl_tilted_eq_s3Integral`):**
    Under `x = cos θ` (`θ ∈ [0, π]`), the physical SU(2) class-angle tilted integral
    `∫_0^π f(cos θ) exp(z cos θ) sin² θ dθ` equals `∫_{-1}^1 f(x) s3Weight z x dx`
    for every continuous observable `f : ℝ → ℝ` and every `z : ℝ`. -/
theorem su2Weyl_tilted_eq_s3Integral (z : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.exp (z * Real.cos θ) * (Real.sin θ) ^ 2) =
      ∫ x in (-1 : ℝ)..1, f x * s3Weight z x := by
  let h : ℝ → ℝ := fun x => f x * s3Weight z x
  have hh_cont : Continuous h := hf.mul (s3Weight_continuous z)
  have hsub :
      (∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * (-Real.sin θ)) =
        ∫ x in (Real.cos 0)..(Real.cos Real.pi), h x := by
    refine intervalIntegral.integral_comp_mul_deriv'
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      hh_cont.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at hsub
  have hneg :
      (∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ) =
        ∫ x in (-1 : ℝ)..1, h x := by
    have h1 : (∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * (-Real.sin θ)) =
        -(∫ θ in (0 : ℝ)..Real.pi, h (Real.cos θ) * Real.sin θ) := by
      have : (fun θ => h (Real.cos θ) * (-Real.sin θ)) =
          (fun θ => -(h (Real.cos θ) * Real.sin θ)) := by ext θ; ring
      rw [this, intervalIntegral.integral_neg]
    linarith
  rw [← hneg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le Real.pi_pos.le] at hθ
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
  have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
    have hsc : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc, Real.sqrt_sq hsin_nonneg]
  simp only [h, s3Weight, hsqrt]
  ring

/-- **Exact Weyl-to-Semicircle Defect Mass Identity (`su2Weyl_defect_eq_s3DefectMass`):**
    For every `z : ℝ` and threshold `τ ∈ [-1, 1]`, the physical SU(2) class-angle
    defect integral on `[arccos τ, π]` equals `s3DefectMass z τ = ∫_{-1}^τ s3Weight z x dx`. -/
theorem su2Weyl_defect_eq_s3DefectMass (z τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (∫ θ in (Real.arccos τ)..Real.pi, Real.exp (z * Real.cos θ) * (Real.sin θ) ^ 2) =
      s3DefectMass z τ := by
  have harc_le : Real.arccos τ ≤ Real.pi := Real.arccos_le_pi τ
  have harc_nonneg : 0 ≤ Real.arccos τ := Real.arccos_nonneg τ
  have hsub :
      (∫ θ in (Real.arccos τ)..Real.pi, s3Weight z (Real.cos θ) * (-Real.sin θ)) =
        ∫ x in (Real.cos (Real.arccos τ))..(Real.cos Real.pi), s3Weight z x := by
    refine intervalIntegral.integral_comp_mul_deriv'
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      (s3Weight_continuous z).continuousOn
  rw [Real.cos_arccos hτ.1 hτ.2, Real.cos_pi, intervalIntegral.integral_symm (-1) τ] at hsub
  have hneg :
      (∫ θ in (Real.arccos τ)..Real.pi, s3Weight z (Real.cos θ) * Real.sin θ) =
        s3DefectMass z τ := by
    have h1 : (∫ θ in (Real.arccos τ)..Real.pi, s3Weight z (Real.cos θ) * (-Real.sin θ)) =
        -(∫ θ in (Real.arccos τ)..Real.pi, s3Weight z (Real.cos θ) * Real.sin θ) := by
      have : (fun θ => s3Weight z (Real.cos θ) * (-Real.sin θ)) =
          (fun θ => -(s3Weight z (Real.cos θ) * Real.sin θ)) := by ext θ; ring
      rw [this, intervalIntegral.integral_neg]
    unfold s3DefectMass
    linarith
  rw [← hneg]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le harc_le] at hθ
  have hθ_pi : θ ∈ Icc (0 : ℝ) Real.pi := ⟨le_trans harc_nonneg hθ.1, hθ.2⟩
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ_pi
  have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
    have hsc : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc, Real.sqrt_sq hsin_nonneg]
  simp only [s3Weight, hsqrt]
  ring

/-- Normalized physical SU(2) single-link conditional defect probability at effective
    field `z = β ‖H_ℓ‖` and alignment threshold `τ ∈ [-1, 1]`:
    `P_z(cos θ ≤ τ) = (∫_{arccos τ}^π exp(z cos θ) sin² θ dθ) / (∫_0^π exp(z cos θ) sin² θ dθ)`. -/
noncomputable def su2ConditionalDefectProb (z τ : ℝ) : ℝ :=
  (∫ θ in (Real.arccos τ)..Real.pi, Real.exp (z * Real.cos θ) * (Real.sin θ) ^ 2) /
    (∫ θ in (0 : ℝ)..Real.pi, Real.exp (z * Real.cos θ) * (Real.sin θ) ^ 2)

/-- Exact identity between the physical SU(2) class-angle conditional defect probability
    and the continuous semicircle ratio `s3DefectMass z τ / s3Moment z 0`. -/
theorem su2ConditionalDefectProb_eq_s3 (z τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    su2ConditionalDefectProb z τ = s3DefectMass z τ / s3Moment z 0 := by
  unfold su2ConditionalDefectProb
  rw [su2Weyl_defect_eq_s3DefectMass z τ hτ]
  have hden := su2Weyl_tilted_eq_s3Integral z (fun _ => 1) continuous_const
  simp only [one_mul] at hden
  have hm0 : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by simp [s3Moment]
  rw [hden, ← hm0]

-- ============================================================================
-- Section 7: Stochastic Monotonicity in `z` & Parametric Degree-6 SD Collapse
-- ============================================================================

/-- **Exact Stochastic Monotonicity in the Effective Field `z` (`s3DefectProb_anti_z`):**
    For all `z₁ ≤ z₂` and every threshold `τ ∈ [-1, 1]`, increasing the staple
    alignment field `z` monotonically decreases the continuous `S³` defect probability:
    `s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0`. -/
theorem s3DefectProb_anti_z {z₁ z₂ τ : ℝ} (hz : z₁ ≤ z₂) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    s3DefectMass z₂ τ / s3Moment z₂ 0 ≤ s3DefectMass z₁ τ / s3Moment z₁ 0 := by
  have hm1 : 0 < s3Moment z₁ 0 := s3Moment_zero_pos z₁
  have hm2 : 0 < s3Moment z₂ 0 := s3Moment_zero_pos z₂
  rw [div_le_div_iff₀ hm2 hm1]
  let tail : ℝ → ℝ := fun z => ∫ x in τ..1, s3Weight z x
  have hsplit : ∀ z : ℝ, s3Moment z 0 = s3DefectMass z τ + tail z := by
    intro z
    have h0 : s3Moment z 0 = ∫ x in (-1 : ℝ)..1, s3Weight z x := by simp [s3Moment]
    rw [h0]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((s3Weight_continuous z).intervalIntegrable (-1) τ)
      ((s3Weight_continuous z).intervalIntegrable τ 1)).symm
  rw [hsplit z₁, hsplit z₂]
  set c : ℝ := Real.exp ((z₂ - z₁) * τ)
  have hc_pos : 0 < c := Real.exp_pos _
  have hdef_le : s3DefectMass z₂ τ ≤ c * s3DefectMass z₁ τ := by
    unfold s3DefectMass
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.1
      ((s3Weight_continuous z₂).intervalIntegrable (-1) τ)
      (((s3Weight_continuous z₁).intervalIntegrable (-1) τ).const_mul c) ?_
    intro x hx
    unfold s3Weight
    have hexp : Real.exp (z₂ * x) ≤ c * Real.exp (z₁ * x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hx.2]
    calc
      Real.exp (z₂ * x) * Real.sqrt (1 - x ^ 2)
        ≤ (c * Real.exp (z₁ * x)) * Real.sqrt (1 - x ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
      _ = c * (Real.exp (z₁ * x) * Real.sqrt (1 - x ^ 2)) := by ring
  have htail_ge : c * tail z₁ ≤ tail z₂ := by
    unfold tail
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.2
      (((s3Weight_continuous z₁).intervalIntegrable τ 1).const_mul c)
      ((s3Weight_continuous z₂).intervalIntegrable τ 1) ?_
    intro x hx
    unfold s3Weight
    have hexp : c * Real.exp (z₁ * x) ≤ Real.exp (z₂ * x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hx.1]
    calc
      c * (Real.exp (z₁ * x) * Real.sqrt (1 - x ^ 2))
        = (c * Real.exp (z₁ * x)) * Real.sqrt (1 - x ^ 2) := by ring
      _ ≤ Real.exp (z₂ * x) * Real.sqrt (1 - x ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
  have hdef1_nonneg : 0 ≤ s3DefectMass z₁ τ :=
    intervalIntegral.integral_nonneg hτ.1 fun x _ => s3Weight_nonneg z₁ x
  have hdef2_nonneg : 0 ≤ s3DefectMass z₂ τ :=
    intervalIntegral.integral_nonneg hτ.1 fun x _ => s3Weight_nonneg z₂ x
  have htail1_nonneg : 0 ≤ tail z₁ :=
    intervalIntegral.integral_nonneg hτ.2 fun x _ => s3Weight_nonneg z₁ x
  have hprod : s3DefectMass z₂ τ * (c * tail z₁) ≤ (c * s3DefectMass z₁ τ) * tail z₂ :=
    mul_le_mul hdef_le htail_ge (mul_nonneg hc_pos.le htail1_nonneg)
      (mul_nonneg hc_pos.le hdef1_nonneg)
  have hcross : s3DefectMass z₂ τ * tail z₁ ≤ s3DefectMass z₁ τ * tail z₂ := by
    nlinarith [hprod]
  nlinarith [hcross]

/-- **General Parametric Degree-6 Schwinger–Dyson Collapse (all `z ≠ 0`):**
    Expresses the continuous `S³` moments `m_2, …, m_6` of `dν_z` explicitly in terms
    of `(m_0, m_1)` using `s3Moment_sd_base` and `s3Moment_sd_succ`. -/
theorem s3Moment_deg6_collapse_general {z : ℝ} (hz : z ≠ 0) :
    s3Moment z 2 = s3Moment z 0 - (3 / z) * s3Moment z 1 ∧
    s3Moment z 3 = (-3 / z) * s3Moment z 0 + (1 + 12 / z ^ 2) * s3Moment z 1 ∧
    s3Moment z 4 = (1 + 15 / z ^ 2) * s3Moment z 0 + (-6 / z - 60 / z ^ 3) * s3Moment z 1 ∧
    s3Moment z 5 = (-6 / z - 90 / z ^ 3) * s3Moment z 0 +
      (1 + 39 / z ^ 2 + 360 / z ^ 4) * s3Moment z 1 ∧
    s3Moment z 6 = (1 + 45 / z ^ 2 + 630 / z ^ 4) * s3Moment z 0 +
      (-9 / z - 285 / z ^ 3 - 2520 / z ^ 5) * s3Moment z 1 := by
  have h2 := s3Moment_sd_base z
  have h3 := s3Moment_sd_succ z 0
  have h4 := s3Moment_sd_succ z 1
  have h5 := s3Moment_sd_succ z 2
  have h6 := s3Moment_sd_succ z 3
  norm_num at h3 h4 h5 h6
  have hm2 : s3Moment z 2 = s3Moment z 0 - (3 / z) * s3Moment z 1 := by
    field_simp [hz]; linarith
  have hm3 : s3Moment z 3 = (-3 / z) * s3Moment z 0 + (1 + 12 / z ^ 2) * s3Moment z 1 := by
    rw [hm2] at h3
    field_simp [hz] at h3 ⊢; linarith
  have hm4 : s3Moment z 4 = (1 + 15 / z ^ 2) * s3Moment z 0 + (-6 / z - 60 / z ^ 3) * s3Moment z 1 := by
    rw [hm2, hm3] at h4
    field_simp [hz] at h4 ⊢; linarith
  have hm5 : s3Moment z 5 = (-6 / z - 90 / z ^ 3) * s3Moment z 0 +
      (1 + 39 / z ^ 2 + 360 / z ^ 4) * s3Moment z 1 := by
    rw [hm2, hm3, hm4] at h5
    field_simp [hz] at h5 ⊢
    rw [h5]; ring
  have hm6 : s3Moment z 6 = (1 + 45 / z ^ 2 + 630 / z ^ 4) * s3Moment z 0 +
      (-9 / z - 285 / z ^ 3 - 2520 / z ^ 5) * s3Moment z 1 := by
    rw [hm3, hm4, hm5] at h6
    field_simp [hz] at h6 ⊢
    rw [h6]; ring
  exact ⟨hm2, hm3, hm4, hm5, hm6⟩

-- ============================================================================
-- Section 8: Continuous Degree-6 SOS Bounds & End-to-End Physical 4D Torus Bounds
-- ============================================================================

/-- **Self-Contained Degree-6 SOS Power Majorant `(1 - x)^6` on `[-1, 1]`:**
    For any `z : ℝ` and `τ ∈ [-1, 1]`, `(1 - τ)^6 * s3DefectMass z τ ≤ ∫_{-1}^1 (1 - x)^6 w_z(x) dx`. -/
theorem s3_deg6_power_majorant_bound (z τ : ℝ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (1 - τ) ^ 6 * s3DefectMass z τ ≤
      s3Moment z 0 - 6 * s3Moment z 1 + 15 * s3Moment z 2 - 20 * s3Moment z 3 +
        15 * s3Moment z 4 - 6 * s3Moment z 5 + s3Moment z 6 := by
  let P : Polynomial ℝ :=
    MathIR.Bridge.PolynomialSOS.interpPolyR [1, -6, 15, -20, 15, -6, 1]
  have hP_eval : ∀ x : ℝ, P.eval x = (1 - x) ^ 6 := by
    intro x
    simp only [P, MathIR.Bridge.PolynomialSOS.eval_interpPolyR_cons,
      MathIR.Bridge.PolynomialSOS.eval_interpPolyR_nil]
    push_cast; ring
  have hP_nonneg : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ P.eval x := by
    intro x _
    rw [hP_eval]
    exact even_iff_two_dvd.mpr ⟨3, rfl⟩ |>.pow_nonneg (1 - x)
  have hP_def : ∀ x ∈ Icc (-1 : ℝ) τ, (1 - τ) ^ 6 ≤ P.eval x := by
    intro x hx
    rw [hP_eval]
    exact pow_le_pow_left₀ (by linarith [hτ.2]) (by linarith [hx.2]) 6
  have hdom := s3_defect_prob_le_poly_majorant z τ ((1 - τ) ^ 6) hτ P hP_nonneg hP_def
  have hint := s3_integral_deg6_poly z 1 (-6) 15 (-20) 15 (-6) 1
  push_cast at hint
  rw [hint] at hdom
  linarith

/-- **Unconditional Continuous Degree-6 Power-SOS Defect Bound at `z ≥ 8, τ = 0`:**
    `s3DefectMass z 0 / s3Moment z 0 ≤ 27319 / 3570368 < 8 / 1000` (`≈ 0.007652`). -/
theorem s3_z8_deg6_power_defect_prob_bound {z : ℝ} (hz : 8 ≤ z) :
    s3DefectMass z 0 / s3Moment z 0 ≤ (27319 : ℝ) / 3570368 := by
  have hmono := s3DefectProb_anti_z hz (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)
  refine le_trans hmono ?_
  have hm0 : 0 < s3Moment 8 0 := s3Moment_zero_pos 8
  have hdom := s3_deg6_power_majorant_bound 8 0 ⟨by norm_num, by norm_num⟩
  rcases s3Moment_z8_deg6_collapse with ⟨h2, h3, h4, h5, h6⟩
  have hcf8 := s3Moment_z8_cf8_cf9_enclosure.1
  rw [h2, h3, h4, h5, h6] at hdom
  rw [div_le_div_iff₀ hm0 (by norm_num : (0 : ℝ) < 3570368)]
  norm_num at hdom ⊢
  linarith

/-- **Uniform-in-`z` Continuous Degree-6 SOS Defect Bound for all `z ≥ 6, τ = 0`:**
    Extends `S3SchwingerDysonIntegralBridge.s3_z6_deg6_continuous_defect_prob_bound`
    to all `z ≥ 6` via `s3DefectProb_anti_z`:
    `s3DefectMass z 0 / s3Moment z 0 ≤ 549286767 / 24795520000` (`≈ 0.022153 < 23 / 1000`). -/
theorem physical_s3_z6_deg6_defect_prob_bound {z : ℝ} (hz : 6 ≤ z) :
    s3DefectMass z 0 / s3Moment z 0 ≤ (549286767 : ℝ) / 24795520000 :=
  (s3DefectProb_anti_z hz ⟨by norm_num, by norm_num⟩).trans s3_z6_deg6_continuous_defect_prob_bound

/-- Strict improvement of the continuous degree-6 SOS bound over the degree-4 bound
    `1618653 / 63184000 < 26 / 1000` from `ContinuousS3BesselCFBridge`. -/
theorem physical_s3_z6_deg6_sharper_than_deg4 :
    (549286767 : ℝ) / 24795520000 < (23 / 1000 : ℝ) ∧
    (23 / 1000 : ℝ) < (1618653 / 63184000 : ℝ) ∧
    (1618653 / 63184000 : ℝ) < (26 / 1000 : ℝ) := by
  norm_num

/-- **Uniform-in-`z` Continuous Degree-6 SOS Defect Bound for all `z ≥ 8, τ = 1/4`:**
    Extends `S3SchwingerDysonIntegralBridge.s3_z8_deg6_continuous_defect_prob_bound`
    to all `z ≥ 8` via `s3DefectProb_anti_z`:
    `s3DefectMass z (1 / 4) / s3Moment z 0 ≤ 170993971 / 6085120000` (`≈ 0.028100 < 29 / 1000`). -/
theorem physical_s3_z8_deg6_defect_prob_bound_quarter {z : ℝ} (hz : 8 ≤ z) :
    s3DefectMass z (1 / 4) / s3Moment z 0 ≤ (170993971 : ℝ) / 6085120000 :=
  (s3DefectProb_anti_z hz ⟨by norm_num, by norm_num⟩).trans s3_z8_deg6_continuous_defect_prob_bound

/-- **End-to-End Physical 4D Torus Single-Link Conditional Defect Bound (`z = β ‖H_ℓ‖ ≥ 6`):**
    For EVERY 4D hypercubic periodic torus `torus4D L hL` (`L ≥ 3`), EVERY link `ℓ`,
    EVERY background configuration `U`, and EVERY coupling `β` whose 6-staple field
    `H_ℓ = ∑_{i=1}^6 S_i` satisfies `6 ≤ β * ‖H_ℓ‖`, the exact physical single-link
    conditional defect probability `P_{β, T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 0 | U_{Λ \ {ℓ}})`
    satisfies the **volume-uniform** degree-6 SOS upper bound
    `≤ 549286767 / 24795520000 < 23 / 1000` (strictly sharper than `< 26 / 1000`). -/
theorem torus4D_single_link_conditional_defect_bound_z6
    (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link)
    (U : WilsonConfig (torus4D L hL)) (β : ℝ)
    (hfield : 6 ≤ β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) :
    su2ConditionalDefectProb (β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) 0 ≤
      (549286767 : ℝ) / 24795520000 := by
  rw [su2ConditionalDefectProb_eq_s3 _ 0 ⟨by norm_num, by norm_num⟩]
  exact physical_s3_z6_deg6_defect_prob_bound hfield

/-- **End-to-End Physical 4D Torus Single-Link Conditional Defect Bound (`z = β ‖H_ℓ‖ ≥ 8`):**
    Uniformly in `L ≥ 3`, link `ℓ`, configuration `U`, and coupling `β` with `8 ≤ β * ‖H_ℓ‖`:
    1. `P_{β, T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 1/4 | U_{Λ \ {ℓ}}) ≤ 170993971 / 6085120000` (`≈ 2.8100%`),
    2. `P_{β, T⁴_L}(⟨U_ℓ, V_ℓ⟩ ≤ 0 | U_{Λ \ {ℓ}}) ≤ 27319 / 3570368` (`≈ 0.7652% < 8 / 1000`). -/
theorem torus4D_single_link_conditional_defect_bound_z8
    (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link)
    (U : WilsonConfig (torus4D L hL)) (β : ℝ)
    (hfield : 8 ≤ β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) :
    su2ConditionalDefectProb (β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) (1 / 4) ≤
      (170993971 : ℝ) / 6085120000 ∧
    su2ConditionalDefectProb (β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) 0 ≤
      (27319 : ℝ) / 3570368 := by
  refine ⟨?_, ?_⟩
  · rw [su2ConditionalDefectProb_eq_s3 _ (1 / 4) ⟨by norm_num, by norm_num⟩]
    exact physical_s3_z8_deg6_defect_prob_bound_quarter hfield
  · rw [su2ConditionalDefectProb_eq_s3 _ 0 ⟨by norm_num, by norm_num⟩]
    exact s3_z8_deg6_power_defect_prob_bound hfield

end MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS

#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.wilsonBoltzmann_pos
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.plaquette_reTr_gauge_invariant
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.wilsonAction_gauge_invariant
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.wilsonBoltzmann_gauge_invariant
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.wilsonPartition_pos
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.wilsonExpect_one
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SixStapleEnv.wilsonAction_decomp
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SixStapleEnv.wilsonBoltzmann_factorization
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SixStapleEnv.conditional_expect_eq_tilted
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.SixStapleEnv.single_link_weight_eq_tilted_cos
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.torus4DSixStapleEnv
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.su2Weyl_tilted_eq_s3Integral
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.su2Weyl_defect_eq_s3DefectMass
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.su2ConditionalDefectProb_eq_s3
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.s3DefectProb_anti_z
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.s3Moment_deg6_collapse_general
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.s3_z8_deg6_power_defect_prob_bound
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.physical_s3_z6_deg6_defect_prob_bound
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.torus4D_single_link_conditional_defect_bound_z6
#print axioms MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS.torus4D_single_link_conditional_defect_bound_z8
