/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Lamy
-/
import Mathlib.Analysis.Calculus.MeanValue
import MathIR.YM.BlockSpinCorrelatedCumulantDischarge

/-!
# 4D SU(2) 2^4-Block-Spin RG (Track B3, Wave 2): Concrete SU(2) Wilson Plaquette Remainder

Proves an explicit, zero-`sorry` cubic/quartic remainder bound for the 4-link SU(2) Wilson
plaquette action in **full-angle** Lie-algebra coordinates `r = ‖a‖`
(`exp(a) = cos(r/2) I - i sin(r/2) (a/r)·σ`, identifying `(i, j, k) ↔ (-i σ₁, -i σ₂, -i σ₃)`
so `i * j = +k`), for **arbitrary** background SU(2) links
`V₀, V₁, V₂, V₃ ∈ S³ ≅ SU(2)`, and plugs the resulting concrete rational constants
`k3 = 48, k4 = 48` directly into `BlockSpinCorrelatedCumulantDischarge`:

1. **Unit-Quaternion `SU(2)` Algebra (`SU2Quat`):**
   - Exact Hamilton product `quatMul`, conjugation `quatConj`, norm `quatNorm`, and
     Euler's 4-square multiplicativity `quatNorm_mul : ‖p * q‖ = ‖p‖ * ‖q‖`.
   - Full-angle exponential map `su2Exp (a : Fin 3 → ℝ) : SU2Quat`, with unit norm
     `quatNorm_su2Exp = 1` and exact inversion `su2Exp (-a) = (su2Exp a)†`.

2. **Exact 5-Term Parity-Graded Taylor Decomposition of `su2Exp a`:**
   - Proves the elementary Taylor inequalities `x - x³/6 ≤ sin x ≤ x` and
     `1 - x²/2 ≤ cos x ≤ 1 - x²/2 + x⁴/24` for all `x ≥ 0` via `monotoneOn_of_deriv_nonneg`.
   - Decomposes `su2Exp a = ∑ d : Fin 5, su2ExpTerm d a` where:
     - `d = 0, 1, 2` are the exact 0th, 1st, 2nd order Taylor terms (`1`, `(1/2) a`, `-r²/8`),
     - `d = 3` is odd with `‖su2ExpTerm 3 a‖ ≤ (1/48) r³`,
     - `d = 4` is even with `‖su2ExpTerm 4 a‖ ≤ (1/384) r⁴`,
     - Every term has exact parity `su2ExpTerm d (-a) = (-1)^d • su2ExpTerm d a`.

3. **4-Link Plaquette Remainder for Arbitrary Background `V₀, V₁, V₂, V₃ ∈ SU(2)`:**
   - For `U_p(V; a) = (V₀ * e(a₀)) * (V₁ * e(a₁)) * (V₂ * e(a₂))† * (V₃ * e(a₃))†`,
     decomposes the Wilson action remainder `R_p(V; a) = S_W(U_p(V; a)) - T_{≤2} S_W(V; a)`
     into exact odd (`deg ≥ 3`) and even (`deg ≥ 4`) parts `R_p = R_p^odd + R_p^even`, proving:
     - `|R_p^odd(V; a)| ≤ 8 * (‖a₀‖³ + ‖a₁‖³ + ‖a₂‖³ + ‖a₃‖³)`
     - `|R_p^even(V; a)| ≤ 8 * (‖a₀‖⁴ + ‖a₁‖⁴ + ‖a₂‖⁴ + ‖a₃‖⁴)`
     for all `‖a_k‖ ≤ 1` and all unit-quaternion backgrounds `V_k`.

4. **Cell-Level Plaquette Sum (`k3 = 48, k4 = 48`) & Concrete End-to-End Discharge:**
   - For any finite plaquette collection `P` on a `2⁴` cell where each of the 45 internal
     fluctuation links appears in at most 6 plaquettes (the 4D hypercubic incidence bound
     `2(d - 1) = 6`), proves unconditionally that the total Wilson action remainder
     `R_act = β ∑_{p ∈ P} R_p` satisfies `hSplit`, `hOdd`, `hPoly`, `hEvenBound`, and
     `hOddBound` with **concrete `k3 = 48, k4 = 48`**.
   - Composes with `hessianFluctuation_log_polymer_bound` and instantiates both
     Session 1's flat coercivity floor `lam_min = 117/1000` and perturbed floor
     `lam_min = 67/1000` with explicit non-vacuity witnesses (`β₀, M_cell`).
-/

open scoped BigOperators NNReal Matrix
open MeasureTheory ProbabilityTheory

namespace MathIR.YM.BlockSpinWilsonPlaquetteRemainder

open MathIR.YM.BlockSpinSmallFieldGaussian
open MathIR.YM.BlockSpinSmallFieldExtraction
open MathIR.YM.BlockSpinSmearedExtraction
open MathIR.YM.BlockSpinSingleCellFluctuationIntegral
open MathIR.YM.BlockSpinConcreteGaussianTail
open MathIR.YM.BlockSpinCorrelatedGaussianTail
open MathIR.YM.BlockSpinCorrelatedCumulantDischarge

-- ============================================================================
-- Section 1: Unit-Quaternion `SU(2)` Algebra (`SU2Quat`)
-- ============================================================================

/-- Quaternion representation of `SU(2)`: `q = w I - i (x σ₁ + y σ₂ + z σ₃)`
    (identifying `i, j, k` with `-i σ₁, -i σ₂, -i σ₃` so `i * j = +k`),
    with `(1/2) Re Tr(U) = q.w` and `det(U) = w² + x² + y² + z²`. -/
@[ext]
structure SU2Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

namespace SU2Quat

def zero : SU2Quat := ⟨0, 0, 0, 0⟩
def one : SU2Quat := ⟨1, 0, 0, 0⟩

def add (p q : SU2Quat) : SU2Quat :=
  ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩

def neg (p : SU2Quat) : SU2Quat :=
  ⟨-p.w, -p.x, -p.y, -p.z⟩

def smul (c : ℝ) (p : SU2Quat) : SU2Quat :=
  ⟨c * p.w, c * p.x, c * p.y, c * p.z⟩

def conj (p : SU2Quat) : SU2Quat :=
  ⟨p.w, -p.x, -p.y, -p.z⟩

def mul (p q : SU2Quat) : SU2Quat :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

instance : Zero SU2Quat := ⟨zero⟩
instance : One SU2Quat := ⟨one⟩
instance : Add SU2Quat := ⟨add⟩
instance : Neg SU2Quat := ⟨neg⟩
instance : SMul ℝ SU2Quat := ⟨smul⟩
instance : Mul SU2Quat := ⟨mul⟩

@[simp] theorem zero_w : (0 : SU2Quat).w = 0 := rfl
@[simp] theorem zero_x : (0 : SU2Quat).x = 0 := rfl
@[simp] theorem zero_y : (0 : SU2Quat).y = 0 := rfl
@[simp] theorem zero_z : (0 : SU2Quat).z = 0 := rfl

@[simp] theorem add_w (a b : SU2Quat) : (a + b).w = a.w + b.w := rfl
@[simp] theorem add_x (a b : SU2Quat) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_y (a b : SU2Quat) : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_z (a b : SU2Quat) : (a + b).z = a.z + b.z := rfl

@[simp] theorem neg_w (a : SU2Quat) : (-a).w = -a.w := rfl
@[simp] theorem neg_x (a : SU2Quat) : (-a).x = -a.x := rfl
@[simp] theorem neg_y (a : SU2Quat) : (-a).y = -a.y := rfl
@[simp] theorem neg_z (a : SU2Quat) : (-a).z = -a.z := rfl

instance : AddCommGroup SU2Quat where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring

@[simp] theorem smul_w (c : ℝ) (a : SU2Quat) : (c • a).w = c * a.w := rfl
@[simp] theorem smul_x (c : ℝ) (a : SU2Quat) : (c • a).x = c * a.x := rfl
@[simp] theorem smul_y (c : ℝ) (a : SU2Quat) : (c • a).y = c * a.y := rfl
@[simp] theorem smul_z (c : ℝ) (a : SU2Quat) : (c • a).z = c * a.z := rfl

@[simp] theorem conj_w (a : SU2Quat) : (conj a).w = a.w := rfl
@[simp] theorem conj_x (a : SU2Quat) : (conj a).x = -a.x := rfl
@[simp] theorem conj_y (a : SU2Quat) : (conj a).y = -a.y := rfl
@[simp] theorem conj_z (a : SU2Quat) : (conj a).z = -a.z := rfl

@[simp] theorem mul_w (p q : SU2Quat) :
    (p * q).w = p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z := rfl
@[simp] theorem mul_x (p q : SU2Quat) :
    (p * q).x = p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y := rfl
@[simp] theorem mul_y (p q : SU2Quat) :
    (p * q).y = p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x := rfl
@[simp] theorem mul_z (p q : SU2Quat) :
    (p * q).z = p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w := rfl

theorem mul_assoc (a b c : SU2Quat) : a * b * c = a * (b * c) := by
  ext <;> simp <;> ring

theorem add_mul (a b c : SU2Quat) : (a + b) * c = a * c + b * c := by
  ext <;> simp <;> ring

theorem mul_add (a b c : SU2Quat) : a * (b + c) = a * b + a * c := by
  ext <;> simp <;> ring

theorem zero_mul (a : SU2Quat) : (0 : SU2Quat) * a = 0 := by
  ext <;> simp

theorem mul_zero (a : SU2Quat) : a * (0 : SU2Quat) = 0 := by
  ext <;> simp

theorem smul_mul (c : ℝ) (a b : SU2Quat) : (c • a) * b = c • (a * b) := by
  ext <;> simp <;> ring

theorem mul_smul (c : ℝ) (a b : SU2Quat) : a * (c • b) = c • (a * b) := by
  ext <;> simp <;> ring

theorem smul_smul (c d : ℝ) (a : SU2Quat) : c • (d • a) = (c * d) • a := by
  ext <;> simp <;> ring

theorem conj_mul (a b : SU2Quat) : conj (a * b) = conj b * conj a := by
  ext <;> simp <;> ring

theorem conj_add (a b : SU2Quat) : conj (a + b) = conj a + conj b := by
  ext <;> simp <;> ring

theorem conj_smul (c : ℝ) (a : SU2Quat) : conj (c • a) = c • conj a := by
  ext <;> simp

theorem w_add (a b : SU2Quat) : (a + b).w = a.w + b.w := rfl
theorem w_smul (c : ℝ) (a : SU2Quat) : (c • a).w = c * a.w := rfl

theorem w_sum {ι : Type*} (s : Finset ι) (f : ι → SU2Quat) :
    (∑ i ∈ s, f i).w = ∑ i ∈ s, (f i).w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w_add, ih]

theorem sum_mul {ι : Type*} (s : Finset ι) (f : ι → SU2Quat) (q : SU2Quat) :
    (∑ i ∈ s, f i) * q = ∑ i ∈ s, (f i * q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mul, ih]

theorem mul_sum {ι : Type*} (s : Finset ι) (p : SU2Quat) (f : ι → SU2Quat) :
    p * (∑ i ∈ s, f i) = ∑ i ∈ s, (p * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

/-- Squared Euclidean norm `w² + x² + y² + z²`. -/
def normSq (p : SU2Quat) : ℝ :=
  p.w ^ 2 + p.x ^ 2 + p.y ^ 2 + p.z ^ 2

/-- Euclidean norm `√(w² + x² + y² + z²)`. -/
noncomputable def norm (p : SU2Quat) : ℝ :=
  Real.sqrt (normSq p)

theorem normSq_nonneg (p : SU2Quat) : 0 ≤ normSq p := by
  unfold normSq; positivity

theorem norm_nonneg (p : SU2Quat) : 0 ≤ norm p :=
  Real.sqrt_nonneg _

/-- Euler's four-square identity: `normSq (p * q) = normSq p * normSq q`. -/
theorem normSq_mul (p q : SU2Quat) : normSq (p * q) = normSq p * normSq q := by
  unfold normSq; simp; ring

theorem norm_mul (p q : SU2Quat) : norm (p * q) = norm p * norm q := by
  unfold norm
  rw [normSq_mul, Real.sqrt_mul (normSq_nonneg p)]

theorem normSq_conj (p : SU2Quat) : normSq (conj p) = normSq p := by
  unfold normSq conj; ring

theorem norm_conj (p : SU2Quat) : norm (conj p) = norm p := by
  unfold norm; rw [normSq_conj]

theorem abs_w_le_norm (p : SU2Quat) : |p.w| ≤ norm p := by
  unfold norm
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold normSq
  nlinarith [sq_nonneg p.x, sq_nonneg p.y, sq_nonneg p.z]

theorem norm_add_le (p q : SU2Quat) : norm (p + q) ≤ norm p + norm q := by
  unfold norm
  have h1 : 0 ≤ Real.sqrt (normSq p) + Real.sqrt (normSq q) := by positivity
  rw [Real.sqrt_le_left h1]
  have hcs : p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z ≤
      Real.sqrt (normSq p) * Real.sqrt (normSq q) := by
    rw [← Real.sqrt_mul (normSq_nonneg p)]
    have hsq : (p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z) ^ 2 ≤ normSq p * normSq q := by
      unfold normSq
      nlinarith [sq_nonneg (p.w * q.x - p.x * q.w), sq_nonneg (p.w * q.y - p.y * q.w),
        sq_nonneg (p.w * q.z - p.z * q.w), sq_nonneg (p.x * q.y - p.y * q.x),
        sq_nonneg (p.x * q.z - p.z * q.x), sq_nonneg (p.y * q.z - p.z * q.y)]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hexp : normSq (p + q) = normSq p + normSq q +
      2 * (p.w * q.w + p.x * q.x + p.y * q.y + p.z * q.z) := by
    unfold normSq; simp; ring
  rw [hexp, add_sq, Real.sq_sqrt (normSq_nonneg p), Real.sq_sqrt (normSq_nonneg q)]
  linarith

theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → SU2Quat) :
    norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold norm normSq
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (norm_add_le _ _) (add_le_add le_rfl ih)

/-- Unit-quaternion predicate (`q ∈ S³ ≅ SU(2)`). -/
def IsUnit (q : SU2Quat) : Prop :=
  normSq q = 1

theorem norm_of_isUnit {q : SU2Quat} (hq : IsUnit q) : norm q = 1 := by
  unfold norm; rw [hq, Real.sqrt_one]

theorem isUnit_conj {q : SU2Quat} (hq : IsUnit q) : IsUnit (conj q) := by
  unfold IsUnit; rw [normSq_conj]; exact hq

end SU2Quat

-- ============================================================================
-- Section 2: Elementary Scalar Taylor Bounds & Full-Angle `su2Exp` Expansion
-- ============================================================================

/-- `1 - x²/2 ≤ cos x` for all `x ≥ 0`. -/
theorem one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  set f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Real.sin t + t) t := fun t =>
    ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ)))).congr_deriv
      (by norm_num)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hpos : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [Real.sin_le hpos])
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  dsimp only [f] at h0
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
  linarith

/-- `x - x³/6 ≤ sin x` for all `x ≥ 0`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  set f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := fun t =>
    ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (6 : ℝ)))).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hpos : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [one_sub_sq_div_two_le_cos hpos])
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  dsimp only [f] at h0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for all `x ≥ 0`. -/
theorem cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  set f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t =>
    ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
      ((hasDerivAt_pow 4 t).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        have hpos : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        linarith [sub_cube_div_six_le_sin hpos])
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  dsimp only [f] at h0
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
    zero_div, sub_zero, add_zero, sub_self] at h0
  linarith

/-- Full-angle half-sinc factor `sincHalf r = sin(r/2) / r` (with `sincHalf 0 = 1/2`). -/
noncomputable def sincHalf (r : ℝ) : ℝ :=
  if r = 0 then 1 / 2 else Real.sin (r / 2) / r

/-- Exact full-angle SU(2) exponential map:
    `su2Exp a = cos(‖a‖/2) I + i (sin(‖a‖/2)/‖a‖) (a · σ)`. -/
noncomputable def su2Exp (a : Fin 3 → ℝ) : SU2Quat :=
  let r := linkNorm a
  let s := sincHalf r
  ⟨Real.cos (r / 2), s * a 0, s * a 1, s * a 2⟩

/-- `su2Exp a` is ALWAYS a unit quaternion (`det(exp(a)) = 1`). -/
theorem isUnit_su2Exp (a : Fin 3 → ℝ) : (su2Exp a).IsUnit := by
  unfold SU2Quat.IsUnit SU2Quat.normSq su2Exp sincHalf
  dsimp only
  by_cases hr : linkNorm a = 0
  · have ha0 : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
      have hsq : linkNorm a ^ 2 = 0 := by rw [hr]; ring
      rw [linkNorm_sq_eq] at hsq
      exact ⟨by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)],
        by nlinarith [sq_nonneg (a 0), sq_nonneg (a 2)],
        by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]⟩
    rw [if_pos hr, hr, zero_div, Real.cos_zero, ha0.1, ha0.2.1, ha0.2.2]
    ring
  · rw [if_neg hr]
    have hsum : (Real.sin (linkNorm a / 2) / linkNorm a * a 0) ^ 2 +
        (Real.sin (linkNorm a / 2) / linkNorm a * a 1) ^ 2 +
        (Real.sin (linkNorm a / 2) / linkNorm a * a 2) ^ 2 =
        Real.sin (linkNorm a / 2) ^ 2 := by
      have h1 : (Real.sin (linkNorm a / 2) / linkNorm a * a 0) ^ 2 +
          (Real.sin (linkNorm a / 2) / linkNorm a * a 1) ^ 2 +
          (Real.sin (linkNorm a / 2) / linkNorm a * a 2) ^ 2 =
          (Real.sin (linkNorm a / 2) / linkNorm a) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by ring
      rw [h1, ← linkNorm_sq_eq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
    have hcs := Real.cos_sq_add_sin_sq (linkNorm a / 2)
    linarith

/-- Exact inversion identity: `su2Exp (-a) = (su2Exp a)†`. -/
theorem su2Exp_neg (a : Fin 3 → ℝ) : su2Exp (-a) = SU2Quat.conj (su2Exp a) := by
  have hnorm : linkNorm (-a) = linkNorm a := by
    unfold linkNorm
    congr 1
    simp only [Pi.neg_apply, neg_sq]
  ext <;> simp only [su2Exp, SU2Quat.conj, hnorm, Pi.neg_apply, mul_neg]

/-- 5-term parity-graded Taylor decomposition of `su2Exp a`:
    - `d = 0`: `1` (even, norm `1`),
    - `d = 1`: `(1/2) a` (odd, norm `r/2`),
    - `d = 2`: `-r²/8` (even, norm `r²/8`),
    - `d = 3`: `(sincHalf r - 1/2) a` (odd, norm `≤ r³/48`),
    - `d = 4`: `cos(r/2) - 1 + r²/8` (even, norm `≤ r⁴/384`). -/
noncomputable def su2ExpTerm (d : Fin 5) (a : Fin 3 → ℝ) : SU2Quat :=
  let r := linkNorm a
  match d with
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, (1 / 2) * a 0, (1 / 2) * a 1, (1 / 2) * a 2⟩
  | ⟨2, _⟩ => ⟨-(r ^ 2 / 8), 0, 0, 0⟩
  | ⟨3, _⟩ => ⟨0, (sincHalf r - 1 / 2) * a 0, (sincHalf r - 1 / 2) * a 1, (sincHalf r - 1 / 2) * a 2⟩
  | ⟨4, _⟩ => ⟨Real.cos (r / 2) - 1 + r ^ 2 / 8, 0, 0, 0⟩

/-- Exact reconstruction: `su2Exp a = ∑ d : Fin 5, su2ExpTerm d a`. -/
theorem su2Exp_eq_sum_terms (a : Fin 3 → ℝ) :
    su2Exp a = ∑ d : Fin 5, su2ExpTerm d a := by
  rw [Fin.sum_univ_five]
  ext <;> simp [su2Exp, su2ExpTerm] <;> ring

/-- Exact parity of each Taylor term: `su2ExpTerm d (-a) = (-1)^d.val • su2ExpTerm d a`. -/
theorem su2ExpTerm_neg (d : Fin 5) (a : Fin 3 → ℝ) :
    su2ExpTerm d (-a) = ((-1 : ℝ) ^ d.val) • su2ExpTerm d a := by
  have hnorm : linkNorm (-a) = linkNorm a := by
    unfold linkNorm; congr 1; simp only [Pi.neg_apply, neg_sq]
  fin_cases d <;> (ext <;> simp [su2ExpTerm, hnorm] <;> ring)

/-- Conjugation parity of each Taylor term: `conj (su2ExpTerm d a) = (-1)^d.val • su2ExpTerm d a`. -/
theorem conj_su2ExpTerm (d : Fin 5) (a : Fin 3 → ℝ) :
    SU2Quat.conj (su2ExpTerm d a) = ((-1 : ℝ) ^ d.val) • su2ExpTerm d a := by
  fin_cases d <;> (ext <;> simp [su2ExpTerm] <;> ring)

/-- Taylor coefficient bounds `c_0 = 1, c_1 = 1/2, c_2 = 1/8, c_3 = 1/48, c_4 = 1/384`. -/
noncomputable def taylorCoeff (d : Fin 5) : ℝ :=
  match d with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 1 / 8
  | ⟨3, _⟩ => 1 / 48
  | ⟨4, _⟩ => 1 / 384

theorem taylorCoeff_nonneg (d : Fin 5) : 0 ≤ taylorCoeff d := by
  fin_cases d <;> norm_num [taylorCoeff]

theorem sum_taylorCoeff_eq : ∑ d : Fin 5, taylorCoeff d = 211 / 128 := by
  rw [Fin.sum_univ_five]
  norm_num [taylorCoeff]

/-- Exact quaternion norm bound on each Taylor term:
    `‖su2ExpTerm d a‖ ≤ taylorCoeff d * (linkNorm a)^d.val`. -/
theorem norm_su2ExpTerm_le (d : Fin 5) (a : Fin 3 → ℝ) :
    (su2ExpTerm d a).norm ≤ taylorCoeff d * linkNorm a ^ d.val := by
  have hr : 0 ≤ linkNorm a := linkNorm_nonneg a
  fin_cases d
  · -- d = 0
    simp only [su2ExpTerm, taylorCoeff, pow_zero, mul_one, SU2Quat.norm, SU2Quat.normSq]
    norm_num
  · -- d = 1
    simp only [su2ExpTerm, taylorCoeff, pow_one, SU2Quat.norm, SU2Quat.normSq]
    have hsq : 0 ^ 2 + ((1 / 2 : ℝ) * a 0) ^ 2 + ((1 / 2 : ℝ) * a 1) ^ 2 + ((1 / 2 : ℝ) * a 2) ^ 2 =
        ((1 / 2 : ℝ) * linkNorm a) ^ 2 := by
      have h1 : 0 ^ 2 + ((1 / 2 : ℝ) * a 0) ^ 2 + ((1 / 2 : ℝ) * a 1) ^ 2 + ((1 / 2 : ℝ) * a 2) ^ 2 =
          (1 / 4 : ℝ) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by ring
      rw [h1, ← linkNorm_sq_eq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  · -- d = 2
    simp only [su2ExpTerm, taylorCoeff, SU2Quat.norm, SU2Quat.normSq]
    have hsq : (-(linkNorm a ^ 2 / 8)) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 =
        ((1 / 8 : ℝ) * linkNorm a ^ 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  · -- d = 3: `|sincHalf r - 1/2| ≤ r²/48`
    simp only [su2ExpTerm, taylorCoeff, SU2Quat.norm, SU2Quat.normSq]
    have hsq : 0 ^ 2 + ((sincHalf (linkNorm a) - 1 / 2) * a 0) ^ 2 +
        ((sincHalf (linkNorm a) - 1 / 2) * a 1) ^ 2 +
        ((sincHalf (linkNorm a) - 1 / 2) * a 2) ^ 2 =
        (|sincHalf (linkNorm a) - 1 / 2| * linkNorm a) ^ 2 := by
      have h1 : 0 ^ 2 + ((sincHalf (linkNorm a) - 1 / 2) * a 0) ^ 2 +
          ((sincHalf (linkNorm a) - 1 / 2) * a 1) ^ 2 +
          ((sincHalf (linkNorm a) - 1 / 2) * a 2) ^ 2 =
          (sincHalf (linkNorm a) - 1 / 2) ^ 2 * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by ring
      rw [h1, ← linkNorm_sq_eq, ← sq_abs (sincHalf (linkNorm a) - 1 / 2)]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    have hsinc : |sincHalf (linkNorm a) - 1 / 2| ≤ (1 / 48 : ℝ) * linkNorm a ^ 2 := by
      unfold sincHalf
      by_cases h0 : linkNorm a = 0
      · rw [if_pos h0, h0]; norm_num
      · rw [if_neg h0]
        have hrpos : 0 < linkNorm a := lt_of_le_of_ne hr (Ne.symm h0)
        have hup : Real.sin (linkNorm a / 2) / linkNorm a ≤ 1 / 2 := by
          rw [div_le_iff₀ hrpos]
          linarith [Real.sin_le (show 0 ≤ linkNorm a / 2 by linarith)]
        have hlo : 1 / 2 - (1 / 48 : ℝ) * linkNorm a ^ 2 ≤
            Real.sin (linkNorm a / 2) / linkNorm a := by
          rw [le_div_iff₀ hrpos]
          have hsub := sub_cube_div_six_le_sin (show 0 ≤ linkNorm a / 2 by linarith)
          linarith [show (1 / 2 - (1 / 48 : ℝ) * linkNorm a ^ 2) * linkNorm a =
            linkNorm a / 2 - (linkNorm a / 2) ^ 3 / 6 by ring]
        rw [abs_le]
        constructor <;> linarith
    calc |sincHalf (linkNorm a) - 1 / 2| * linkNorm a
        ≤ ((1 / 48 : ℝ) * linkNorm a ^ 2) * linkNorm a := mul_le_mul_of_nonneg_right hsinc hr
      _ = (1 / 48 : ℝ) * linkNorm a ^ 3 := by ring
  · -- d = 4: `0 ≤ cos(r/2) - 1 + r²/8 ≤ r⁴/384`
    simp only [su2ExpTerm, taylorCoeff, SU2Quat.norm, SU2Quat.normSq]
    have hsq : (Real.cos (linkNorm a / 2) - 1 + linkNorm a ^ 2 / 8) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 =
        (Real.cos (linkNorm a / 2) - 1 + linkNorm a ^ 2 / 8) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    have hlo := one_sub_sq_div_two_le_cos (show 0 ≤ linkNorm a / 2 by linarith)
    have hhi := cos_le_one_sub_sq_add_fourth (show 0 ≤ linkNorm a / 2 by linarith)
    rw [abs_le]
    constructor <;> linarith [show (linkNorm a / 2) ^ 2 / 2 = linkNorm a ^ 2 / 8 by ring,
      show (linkNorm a / 2) ^ 4 / 24 = (1 / 384 : ℝ) * linkNorm a ^ 4 by ring]

-- ============================================================================
-- Section 3: 4-Link Plaquette Remainder for Arbitrary Background `V ∈ SU(2)^4`
-- ============================================================================

/-- 4-link SU(2) Wilson plaquette with arbitrary background `V : Fin 4 → SU2Quat`
    and full-angle fluctuations `a : Fin 4 → Fin 3 → ℝ`:
      `U_p(V; a) = (V 0 * e(a 0)) * (V 1 * e(a 1)) * (V 2 * e(a 2))† * (V 3 * e(a 3))†`. -/
noncomputable def plaquetteQuat (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : SU2Quat :=
  (V 0 * su2Exp (a 0)) * (V 1 * su2Exp (a 1)) *
    SU2Quat.conj (V 2 * su2Exp (a 2)) * SU2Quat.conj (V 3 * su2Exp (a 3))

/-- Exact SU(2) Wilson plaquette action `S_p(V; a) = 1 - (1/2) Re Tr(U_p(V; a)) = 1 - (U_p).w`. -/
noncomputable def wilsonPlaquetteAction (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  1 - (plaquetteQuat V a).w

/-- Multi-index term `(d 0, d 1, d 2, d 3)` in the 4-factor expansion of `plaquetteQuat V a`. -/
noncomputable def plaquetteMultiTerm (V : Fin 4 → SU2Quat) (d : Fin 4 → Fin 5)
    (a : Fin 4 → Fin 3 → ℝ) : SU2Quat :=
  (V 0 * su2ExpTerm (d 0) (a 0)) *
  (V 1 * su2ExpTerm (d 1) (a 1)) *
  (SU2Quat.conj (su2ExpTerm (d 2) (a 2)) * SU2Quat.conj (V 2)) *
  (SU2Quat.conj (su2ExpTerm (d 3) (a 3)) * SU2Quat.conj (V 3))

/-- Total degree of a 4-link multi-index `d : Fin 4 → Fin 5`. -/
def multiDeg (d : Fin 4 → Fin 5) : ℕ :=
  (d 0).val + (d 1).val + (d 2).val + (d 3).val

/-- Exact multi-index expansion of `plaquetteQuat V a`. -/
theorem plaquetteQuat_eq_sum (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    plaquetteQuat V a = ∑ d : Fin 4 → Fin 5, plaquetteMultiTerm V d a := by
  unfold plaquetteQuat plaquetteMultiTerm
  rw [SU2Quat.conj_mul, SU2Quat.conj_mul]
  set F0 : Fin 5 → SU2Quat := fun d => V 0 * su2ExpTerm d (a 0)
  set F1 : Fin 5 → SU2Quat := fun d => V 1 * su2ExpTerm d (a 1)
  set F2 : Fin 5 → SU2Quat := fun d => SU2Quat.conj (su2ExpTerm d (a 2)) * SU2Quat.conj (V 2)
  set F3 : Fin 5 → SU2Quat := fun d => SU2Quat.conj (su2ExpTerm d (a 3)) * SU2Quat.conj (V 3)
  have hconj_sum : ∀ f : Fin 5 → SU2Quat,
      SU2Quat.conj (∑ k : Fin 5, f k) = ∑ k : Fin 5, SU2Quat.conj (f k) := by
    intro f; rw [Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [SU2Quat.conj_add]
  have hF0 : V 0 * su2Exp (a 0) = ∑ d : Fin 5, F0 d := by
    rw [su2Exp_eq_sum_terms, SU2Quat.mul_sum]
  have hF1 : V 1 * su2Exp (a 1) = ∑ d : Fin 5, F1 d := by
    rw [su2Exp_eq_sum_terms, SU2Quat.mul_sum]
  have hF2 : SU2Quat.conj (su2Exp (a 2)) * SU2Quat.conj (V 2) = ∑ d : Fin 5, F2 d := by
    rw [su2Exp_eq_sum_terms, hconj_sum, SU2Quat.sum_mul]
  have hF3 : SU2Quat.conj (su2Exp (a 3)) * SU2Quat.conj (V 3) = ∑ d : Fin 5, F3 d := by
    rw [su2Exp_eq_sum_terms, hconj_sum, SU2Quat.sum_mul]
  rw [hF0, hF1, hF2, hF3]
  have h12 : (∑ d0 : Fin 5, F0 d0) * (∑ d1 : Fin 5, F1 d1) =
      ∑ d0 : Fin 5, ∑ d1 : Fin 5, F0 d0 * F1 d1 := by
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d0 _ => SU2Quat.mul_sum _ _ _
  have h123 : (∑ d0 : Fin 5, ∑ d1 : Fin 5, F0 d0 * F1 d1) * (∑ d2 : Fin 5, F2 d2) =
      ∑ d0 : Fin 5, ∑ d1 : Fin 5, ∑ d2 : Fin 5, F0 d0 * F1 d1 * F2 d2 := by
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d1 _ => SU2Quat.mul_sum _ _ _
  have h1234 : (∑ d0 : Fin 5, ∑ d1 : Fin 5, ∑ d2 : Fin 5, F0 d0 * F1 d1 * F2 d2) *
      (∑ d3 : Fin 5, F3 d3) =
      ∑ d0 : Fin 5, ∑ d1 : Fin 5, ∑ d2 : Fin 5, ∑ d3 : Fin 5, F0 d0 * F1 d1 * F2 d2 * F3 d3 := by
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d0 _ => ?_
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [SU2Quat.sum_mul]
    refine Finset.sum_congr rfl fun d2 _ => SU2Quat.mul_sum _ _ _
  rw [h12, h123, h1234]
  let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
    { toFun := fun t i => match i with
        | ⟨0, _⟩ => t.1
        | ⟨1, _⟩ => t.2.1
        | ⟨2, _⟩ => t.2.2.1
        | ⟨3, _⟩ => t.2.2.2
      invFun := fun d => (d 0, d 1, d 2, d 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun d => by funext i; fin_cases i <;> rfl }
  have hreindex := Fintype.sum_equiv e
    (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 => F0 t.1 * F1 t.2.1 * F2 t.2.2.1 * F3 t.2.2.2)
    (fun d : Fin 4 → Fin 5 => F0 (d 0) * F1 (d 1) * F2 (d 2) * F3 (d 3))
    (fun ⟨_, _, _, _⟩ => rfl)
  rw [← hreindex]
  simp only [Fintype.sum_prod_type]

/-- Exact parity of each multi-index term under `a ↦ -a`. -/
theorem plaquetteMultiTerm_neg (V : Fin 4 → SU2Quat) (d : Fin 4 → Fin 5)
    (a : Fin 4 → Fin 3 → ℝ) :
    plaquetteMultiTerm V d (-a) = ((-1 : ℝ) ^ multiDeg d) • plaquetteMultiTerm V d a := by
  unfold plaquetteMultiTerm multiDeg
  simp only [Pi.neg_apply, su2ExpTerm_neg, SU2Quat.mul_smul, SU2Quat.smul_mul,
    SU2Quat.conj_smul, SU2Quat.smul_smul, ← pow_add]
  congr 1; ring

/-- Exact quadratic Taylor polynomial `T_{≤2} S_p(V; a)` of the Wilson plaquette action. -/
noncomputable def wilsonPlaquetteQuadTaylor (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  1 - (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => multiDeg d ≤ 2),
    plaquetteMultiTerm V d a).w

/-- Exact non-Gaussian Wilson plaquette remainder `R_p(V; a) = S_p(V; a) - T_{≤2} S_p(V; a)`. -/
noncomputable def wilsonPlaquetteRem (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  wilsonPlaquetteAction V a - wilsonPlaquetteQuadTaylor V a

/-- Odd part (`deg ≥ 3`, odd degree) of the Wilson plaquette remainder. -/
noncomputable def wilsonPlaquetteRemOdd (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  -(∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)),
    plaquetteMultiTerm V d a).w

/-- Even part (`deg ≥ 4`, even degree) of the Wilson plaquette remainder. -/
noncomputable def wilsonPlaquetteRemEven (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  -(∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d)),
    plaquetteMultiTerm V d a).w

/-- Exact parity splitting `R_p(V; a) = R_p^odd(V; a) + R_p^even(V; a)`. -/
theorem wilsonPlaquetteRem_eq_odd_add_even (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    wilsonPlaquetteRem V a = wilsonPlaquetteRemOdd V a + wilsonPlaquetteRemEven V a := by
  unfold wilsonPlaquetteRem wilsonPlaquetteAction wilsonPlaquetteQuadTaylor
    wilsonPlaquetteRemOdd wilsonPlaquetteRemEven
  rw [plaquetteQuat_eq_sum]
  simp only [SU2Quat.w_sum]
  set f : (Fin 4 → Fin 5) → ℝ := fun d => (plaquetteMultiTerm V d a).w
  have hsplit1 : ∑ d : Fin 4 → Fin 5, f d =
      (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => multiDeg d ≤ 2), f d) +
      (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => ¬ multiDeg d ≤ 2), f d) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => multiDeg d ≤ 2) f).symm
  have hge3 : Finset.univ.filter (fun d : Fin 4 → Fin 5 => ¬ multiDeg d ≤ 2) =
      Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)))
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d))) := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2
    exact (Nat.not_even_iff_odd.mpr h1.2) h2.2
  have hunion :
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d))) ∪
      (Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d))) =
      Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · intro h
      rcases Nat.even_or_odd (multiDeg d) with he | ho
      · right
        refine ⟨?_, he⟩
        rcases he with ⟨m, hm⟩
        omega
      · left; exact ⟨h, ho⟩
  have hsplit2 : ∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d), f d =
      (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)), f d) +
      (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 4 ≤ multiDeg d ∧ Even (multiDeg d)), f d) := by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hge3, hsplit2] at hsplit1
  linarith

/-- Exact oddness of `wilsonPlaquetteRemOdd`. -/
theorem wilsonPlaquetteRemOdd_neg (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    wilsonPlaquetteRemOdd V (-a) = -wilsonPlaquetteRemOdd V a := by
  unfold wilsonPlaquetteRemOdd
  simp only [SU2Quat.w_sum]
  rw [neg_neg]
  have h : (∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)),
      (plaquetteMultiTerm V d (-a)).w) =
      -(∑ d ∈ Finset.univ.filter (fun d : Fin 4 → Fin 5 => 3 ≤ multiDeg d ∧ Odd (multiDeg d)),
        (plaquetteMultiTerm V d a).w) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hodd : Odd (multiDeg d) := (Finset.mem_filter.mp hd).2.2
    rw [plaquetteMultiTerm_neg, SU2Quat.w_smul, Odd.neg_one_pow (α := ℝ) hodd]
    ring
  rw [h, neg_neg]

/-- Exact evenness of `wilsonPlaquetteRemEven`. -/
theorem wilsonPlaquetteRemEven_neg (V : Fin 4 → SU2Quat) (a : Fin 4 → Fin 3 → ℝ) :
    wilsonPlaquetteRemEven V (-a) = wilsonPlaquetteRemEven V a := by
  unfold wilsonPlaquetteRemEven
  simp only [SU2Quat.w_sum]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have heven : Even (multiDeg d) := (Finset.mem_filter.mp hd).2.2
  rw [plaquetteMultiTerm_neg, SU2Quat.w_smul, Even.neg_one_pow (α := ℝ) heven]
  ring

/-- Sum of all 4-factor Taylor coefficient products is `(211/128)^4 ≤ 8`. -/
theorem sum_prod_taylorCoeff_le_eight :
    (∑ d : Fin 4 → Fin 5,
      taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) ≤ 8 := by
  have hprod :
      (∑ d : Fin 4 → Fin 5,
        taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) =
      (∑ m : Fin 5, taylorCoeff m) ^ 4 := by
    let e : (Fin 5 × Fin 5 × Fin 5 × Fin 5) ≃ (Fin 4 → Fin 5) :=
      { toFun := fun t i => match i with
          | ⟨0, _⟩ => t.1
          | ⟨1, _⟩ => t.2.1
          | ⟨2, _⟩ => t.2.2.1
          | ⟨3, _⟩ => t.2.2.2
        invFun := fun d => (d 0, d 1, d 2, d 3)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun d => by funext i; fin_cases i <;> rfl }
    have hreindex := Fintype.sum_equiv e
      (fun t : Fin 5 × Fin 5 × Fin 5 × Fin 5 =>
        taylorCoeff t.1 * taylorCoeff t.2.1 * taylorCoeff t.2.2.1 * taylorCoeff t.2.2.2)
      (fun d : Fin 4 → Fin 5 =>
        taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3))
      (fun ⟨_, _, _, _⟩ => rfl)
    rw [← hreindex]
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hprod, sum_taylorCoeff_eq]
  norm_num

/-- **Uniform degree-`m` bound for any subset `S` of multi-indices with `m ≤ multiDeg d`:**
    for arbitrary unit-quaternion background `V_k ∈ SU(2)` and `‖a_k‖ ≤ 1`,
      `|(∑ d ∈ S, plaquetteMultiTerm V d a).w| ≤ 8 * (∑ k : Fin 4, linkNorm (a k) ^ m)`. -/
theorem abs_sum_plaquetteMultiTerm_w_le
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1)
    (S : Finset (Fin 4 → Fin 5)) (m : ℕ) (hdeg : ∀ d ∈ S, m ≤ multiDeg d) :
    |(∑ d ∈ S, plaquetteMultiTerm V d a).w| ≤ 8 * (∑ k : Fin 4, linkNorm (a k) ^ m) := by
  set M : ℝ := max (max (linkNorm (a 0)) (linkNorm (a 1))) (max (linkNorm (a 2)) (linkNorm (a 3)))
  have hM_nn : 0 ≤ M := le_trans (linkNorm_nonneg (a 0))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_le1 : M ≤ 1 := max_le (max_le (ha 0) (ha 1)) (max_le (ha 2) (ha 3))
  have hleM : ∀ k : Fin 4, linkNorm (a k) ≤ M := by
    intro k; fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hMm_le : M ^ m ≤ ∑ k : Fin 4, linkNorm (a k) ^ m := by
    rw [Fin.sum_univ_four]
    have hnn0 := pow_nonneg (linkNorm_nonneg (a 0)) m
    have hnn1 := pow_nonneg (linkNorm_nonneg (a 1)) m
    have hnn2 := pow_nonneg (linkNorm_nonneg (a 2)) m
    have hnn3 := pow_nonneg (linkNorm_nonneg (a 3)) m
    have hcases : M = linkNorm (a 0) ∨ M = linkNorm (a 1) ∨ M = linkNorm (a 2) ∨ M = linkNorm (a 3) := by
      dsimp only [M]
      rcases max_choice (max (linkNorm (a 0)) (linkNorm (a 1))) (max (linkNorm (a 2)) (linkNorm (a 3)))
        with h1 | h1
      · rcases max_choice (linkNorm (a 0)) (linkNorm (a 1)) with h2 | h2
        · left; rw [h1, h2]
        · right; left; rw [h1, h2]
      · rcases max_choice (linkNorm (a 2)) (linkNorm (a 3)) with h2 | h2
        · right; right; left; rw [h1, h2]
        · right; right; right; rw [h1, h2]
    rcases hcases with h | h | h | h <;> rw [h] <;> linarith
  have hterm : ∀ d ∈ S,
      (plaquetteMultiTerm V d a).norm ≤
        (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) * M ^ m := by
    intro d hd
    unfold plaquetteMultiTerm
    simp only [SU2Quat.norm_mul, SU2Quat.norm_conj,
      SU2Quat.norm_of_isUnit (hV 0), SU2Quat.norm_of_isUnit (hV 1),
      SU2Quat.norm_of_isUnit (hV 2), SU2Quat.norm_of_isUnit (hV 3),
      one_mul, mul_one]
    have h0 := norm_su2ExpTerm_le (d 0) (a 0)
    have h1 := norm_su2ExpTerm_le (d 1) (a 1)
    have h2 := norm_su2ExpTerm_le (d 2) (a 2)
    have h3 := norm_su2ExpTerm_le (d 3) (a 3)
    have hprod_le :
        (su2ExpTerm (d 0) (a 0)).norm * (su2ExpTerm (d 1) (a 1)).norm *
          (su2ExpTerm (d 2) (a 2)).norm * (su2ExpTerm (d 3) (a 3)).norm ≤
        (taylorCoeff (d 0) * linkNorm (a 0) ^ (d 0).val) *
          (taylorCoeff (d 1) * linkNorm (a 1) ^ (d 1).val) *
          (taylorCoeff (d 2) * linkNorm (a 2) ^ (d 2).val) *
          (taylorCoeff (d 3) * linkNorm (a 3) ^ (d 3).val) := by
      have hc0 := mul_nonneg (taylorCoeff_nonneg (d 0)) (pow_nonneg (linkNorm_nonneg (a 0)) (d 0).val)
      have hc1 := mul_nonneg (taylorCoeff_nonneg (d 1)) (pow_nonneg (linkNorm_nonneg (a 1)) (d 1).val)
      have hc2 := mul_nonneg (taylorCoeff_nonneg (d 2)) (pow_nonneg (linkNorm_nonneg (a 2)) (d 2).val)
      have p01 := mul_le_mul h0 h1 (SU2Quat.norm_nonneg _) hc0
      have p012 := mul_le_mul p01 h2 (SU2Quat.norm_nonneg _) (mul_nonneg hc0 hc1)
      exact mul_le_mul p012 h3 (SU2Quat.norm_nonneg _) (mul_nonneg (mul_nonneg hc0 hc1) hc2)
    have hr_le :
        linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
          linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val ≤ M ^ m := by
      have hp0 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 0) (d 0).val
      have hp1 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 1) (d 1).val
      have hp2 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 2) (d 2).val
      have hp3 := pow_le_pow_left₀ (linkNorm_nonneg _) (hleM 3) (d 3).val
      have q01 := mul_le_mul hp0 hp1 (pow_nonneg (linkNorm_nonneg _) _) (pow_nonneg hM_nn _)
      have q012 := mul_le_mul q01 hp2 (pow_nonneg (linkNorm_nonneg _) _)
        (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _))
      have q0123 := mul_le_mul q012 hp3 (pow_nonneg (linkNorm_nonneg _) _)
        (mul_nonneg (mul_nonneg (pow_nonneg hM_nn _) (pow_nonneg hM_nn _)) (pow_nonneg hM_nn _))
      have hpow_eq : M ^ (d 0).val * M ^ (d 1).val * M ^ (d 2).val * M ^ (d 3).val =
          M ^ multiDeg d := by
        unfold multiDeg; simp only [← pow_add]
      rw [hpow_eq] at q0123
      exact le_trans q0123 (pow_le_pow_of_le_one hM_nn hM_le1 (hdeg d hd))
    have hc_nn : 0 ≤ taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3) :=
      mul_nonneg (mul_nonneg (mul_nonneg (taylorCoeff_nonneg _) (taylorCoeff_nonneg _))
        (taylorCoeff_nonneg _)) (taylorCoeff_nonneg _)
    calc (su2ExpTerm (d 0) (a 0)).norm * (su2ExpTerm (d 1) (a 1)).norm *
          (su2ExpTerm (d 2) (a 2)).norm * (su2ExpTerm (d 3) (a 3)).norm
        ≤ (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) *
          (linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
            linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val) := by
          linarith [show (taylorCoeff (d 0) * linkNorm (a 0) ^ (d 0).val) *
            (taylorCoeff (d 1) * linkNorm (a 1) ^ (d 1).val) *
            (taylorCoeff (d 2) * linkNorm (a 2) ^ (d 2).val) *
            (taylorCoeff (d 3) * linkNorm (a 3) ^ (d 3).val) =
            (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) *
            (linkNorm (a 0) ^ (d 0).val * linkNorm (a 1) ^ (d 1).val *
              linkNorm (a 2) ^ (d 2).val * linkNorm (a 3) ^ (d 3).val) by ring]
      _ ≤ (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) * M ^ m :=
          mul_le_mul_of_nonneg_left hr_le hc_nn
  have hS_le :
      (∑ d ∈ S, taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) ≤ 8 :=
    le_trans (Finset.sum_le_univ_sum_of_nonneg fun d =>
      mul_nonneg (mul_nonneg (mul_nonneg (taylorCoeff_nonneg _) (taylorCoeff_nonneg _))
        (taylorCoeff_nonneg _)) (taylorCoeff_nonneg _))
      sum_prod_taylorCoeff_le_eight
  calc |(∑ d ∈ S, plaquetteMultiTerm V d a).w|
      ≤ (∑ d ∈ S, plaquetteMultiTerm V d a).norm := SU2Quat.abs_w_le_norm _
    _ ≤ ∑ d ∈ S, (plaquetteMultiTerm V d a).norm := SU2Quat.norm_sum_le S _
    _ ≤ ∑ d ∈ S, (taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) * M ^ m :=
        Finset.sum_le_sum hterm
    _ = (∑ d ∈ S, taylorCoeff (d 0) * taylorCoeff (d 1) * taylorCoeff (d 2) * taylorCoeff (d 3)) * M ^ m :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 8 * M ^ m := mul_le_mul_of_nonneg_right hS_le (pow_nonneg hM_nn m)
    _ ≤ 8 * (∑ k : Fin 4, linkNorm (a k) ^ m) := mul_le_mul_of_nonneg_left hMm_le (by norm_num)

/-- **Concrete single-plaquette odd remainder bound (`deg ≥ 3`):**
    `|wilsonPlaquetteRemOdd V a| ≤ 8 * ∑_{k : Fin 4} ‖a_k‖³` for all `‖a_k‖ ≤ 1`
    and arbitrary unit-quaternion background `V_k ∈ SU(2)`. -/
theorem abs_wilsonPlaquetteRemOdd_le
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1) :
    |wilsonPlaquetteRemOdd V a| ≤ 8 * (∑ k : Fin 4, linkNorm (a k) ^ 3) := by
  unfold wilsonPlaquetteRemOdd
  rw [abs_neg]
  exact abs_sum_plaquetteMultiTerm_w_le V hV a ha _ 3 (fun _ hd => (Finset.mem_filter.mp hd).2.1)

/-- **Concrete single-plaquette even remainder bound (`deg ≥ 4`):**
    `|wilsonPlaquetteRemEven V a| ≤ 8 * ∑_{k : Fin 4} ‖a_k‖⁴` for all `‖a_k‖ ≤ 1`
    and arbitrary unit-quaternion background `V_k ∈ SU(2)`. -/
theorem abs_wilsonPlaquetteRemEven_le
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1) :
    |wilsonPlaquetteRemEven V a| ≤ 8 * (∑ k : Fin 4, linkNorm (a k) ^ 4) := by
  unfold wilsonPlaquetteRemEven
  rw [abs_neg]
  exact abs_sum_plaquetteMultiTerm_w_le V hV a ha _ 4 (fun _ hd => (Finset.mem_filter.mp hd).2.1)

/-- **Concrete single-plaquette total remainder bound:**
    `|wilsonPlaquetteRem V a| ≤ 8 ∑ ‖a_k‖³ + 8 ∑ ‖a_k‖⁴`. -/
theorem abs_wilsonPlaquetteRem_le
    (V : Fin 4 → SU2Quat) (hV : ∀ k : Fin 4, (V k).IsUnit)
    (a : Fin 4 → Fin 3 → ℝ) (ha : ∀ k : Fin 4, linkNorm (a k) ≤ 1) :
    |wilsonPlaquetteRem V a| ≤
      8 * (∑ k : Fin 4, linkNorm (a k) ^ 3) + 8 * (∑ k : Fin 4, linkNorm (a k) ^ 4) := by
  rw [wilsonPlaquetteRem_eq_odd_add_even]
  exact le_trans (abs_add_le _ _)
    (add_le_add (abs_wilsonPlaquetteRemOdd_le V hV a ha) (abs_wilsonPlaquetteRemEven_le V hV a ha))

-- ============================================================================
-- Section 4: `2⁴` Cell Plaquette Sum (`k3 = 48, k4 = 48`) & End-to-End Discharge
-- ============================================================================

/-- Data of a finite collection of Wilson plaquettes on a `2⁴` block-spin cell
    (45 internal fluctuation links). Each plaquette edge `k : Fin 4` is either
    an internal fluctuation link (`some i`, `i : Fin 45`) or a fixed tree/coarse
    link (`none`, zero fluctuation), and every internal link has incidence `≤ 6`
    (the 4D hypercubic bound `2(d - 1) = 6`). -/
structure CellPlaquetteSystem (P : Type*) [Fintype P] where
  bg : P → Fin 4 → SU2Quat
  bg_isUnit : ∀ p k, (bg p k).IsUnit
  edge : P → Fin 4 → Option (Fin 45)
  incidence_le_six : ∀ i : Fin 45,
    (Finset.univ.filter fun pk : P × Fin 4 => edge pk.1 pk.2 = some i).card ≤ 6

/-- Extract the 4-link fluctuation tuple of plaquette `p` from `a : CellFluct`. -/
def cellPlaqFluct {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (a : CellFluct) : Fin 4 → Fin 3 → ℝ :=
  fun k => match S.edge p k with
    | some i => a i
    | none => 0

theorem cellPlaqFluct_neg {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) (a : CellFluct) :
    cellPlaqFluct S p (-a) = -(cellPlaqFluct S p a) := by
  funext k j
  unfold cellPlaqFluct
  cases h : S.edge p k <;> simp [h]

theorem linkNorm_cellPlaqFluct_le {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (p : P) {δ : ℝ} (hδ0 : 0 ≤ δ) {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) (k : Fin 4) :
    linkNorm (cellPlaqFluct S p a k) ≤ δ := by
  unfold cellPlaqFluct
  cases h : S.edge p k with
  | none =>
    have h0 : linkNorm (0 : Fin 3 → ℝ) = 0 := by unfold linkNorm; simp
    rw [h0]; exact hδ0
  | some i => exact ha i

/-- Concrete Wilson action remainder `R_act(a) = β ∑_{p ∈ P} R_p(V_p; a_p)` on a `2⁴` cell. -/
noncomputable def cellWilsonActionRem {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (a : CellFluct) : ℝ :=
  β * ∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)

/-- Concrete odd part `V_odd(a) = β ∑_{p ∈ P} R_p^odd(V_p; a_p)` of `cellTotalNonGauss`. -/
noncomputable def cellWilsonRemOdd {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (a : CellFluct) : ℝ :=
  β * ∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a)

/-- Concrete even part `V_even(a) = β ∑_{p ∈ P} R_p^even(V_p; a_p) - log J_Haar(a)`. -/
noncomputable def cellWilsonRemEven {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (β : ℝ) (a : CellFluct) : ℝ :=
  β * ∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a) -
    Real.log (cellHaarJacobian a)

/-- **Discharges `hSplit` unconditionally:** `V_tot = V_odd + V_even` everywhere on `CellFluct`. -/
theorem cellWilson_split {P : Type*} [Fintype P] (S : CellPlaquetteSystem P) (β : ℝ)
    (a : CellFluct) :
    cellTotalNonGauss (cellWilsonActionRem S β) a =
      cellWilsonRemOdd S β a + cellWilsonRemEven S β a := by
  unfold cellTotalNonGauss cellWilsonActionRem cellWilsonRemOdd cellWilsonRemEven
  have hsum : (∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)) =
      (∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a)) +
      (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => wilsonPlaquetteRem_eq_odd_add_even _ _
  rw [hsum]; ring

/-- **Discharges `hOdd` unconditionally:** `V_odd(-a) = -V_odd(a)` everywhere on `CellFluct`. -/
theorem cellWilsonRemOdd_neg {P : Type*} [Fintype P] (S : CellPlaquetteSystem P) (β : ℝ)
    (a : CellFluct) :
    cellWilsonRemOdd S β (-a) = -cellWilsonRemOdd S β a := by
  unfold cellWilsonRemOdd
  have hsum : (∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p (-a))) =
      -(∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cellPlaqFluct_neg, wilsonPlaquetteRemOdd_neg]
  rw [hsum]; ring

/-- Incidence sum bound: `∑ p, ∑ k, ‖a_{edge(p,k)}‖^m ≤ 6 * ∑ i : Fin 45, ‖a_i‖^m`. -/
theorem sum_plaq_linkNorm_pow_le {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    (m : ℕ) (hm : 1 ≤ m) (a : CellFluct) :
    (∑ p : P, ∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ m) ≤
      6 * (∑ i : Fin 45, linkNorm (a i) ^ m) := by
  have hprod : (∑ p : P, ∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ m) =
      ∑ pk : P × Fin 4, linkNorm (cellPlaqFluct S pk.1 a pk.2) ^ m :=
    (Fintype.sum_prod_type (fun pk : P × Fin 4 => linkNorm (cellPlaqFluct S pk.1 a pk.2) ^ m)).symm
  rw [hprod]
  have hterm : ∀ pk : P × Fin 4,
      linkNorm (cellPlaqFluct S pk.1 a pk.2) ^ m =
        ∑ i : Fin 45, if S.edge pk.1 pk.2 = some i then linkNorm (a i) ^ m else 0 := by
    intro pk
    unfold cellPlaqFluct
    cases h : S.edge pk.1 pk.2 with
    | none =>
      have h0 : linkNorm (0 : Fin 3 → ℝ) = 0 := by unfold linkNorm; simp
      rw [h0, zero_pow (by omega)]
      simp
    | some i₀ =>
      simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq Finset.univ i₀]
      simp
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun pk : P × Fin 4 => S.edge pk.1 pk.2 = some i).card : ℝ) ≤ 6 :=
    by exact_mod_cast S.incidence_le_six i
  exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (linkNorm_nonneg (a i)) m)

/-- **Discharges `hOddBound` unconditionally with `k3 = 48`:**
    `|cellWilsonRemOdd S β a| ≤ (48 * β) * ∑ i, ‖a_i‖³` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem cellWilsonRemOdd_bound {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemOdd S β a| ≤ (48 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) := by
  unfold cellWilsonRemOdd
  rw [abs_mul, abs_of_nonneg hβ]
  have h1 : |∑ p : P, wilsonPlaquetteRemOdd (S.bg p) (cellPlaqFluct S p a)| ≤
      ∑ p : P, 8 * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 3) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
      abs_wilsonPlaquetteRemOdd_le (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
        (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδ1))
  rw [← Finset.mul_sum] at h1
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 3 (by omega) a) (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- **Discharges `hPoly` unconditionally with `k3 = 48, k4 = 48`:**
    `|cellWilsonActionRem S β a| ≤ (48 * β) ∑ ‖a_i‖³ + (48 * β) ∑ ‖a_i‖⁴` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem cellWilsonActionRem_poly_bound {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonActionRem S β a| ≤
      (48 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 3) +
      (48 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
  unfold cellWilsonActionRem
  rw [abs_mul, abs_of_nonneg hβ]
  have h1 : |∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
      (∑ p : P, 8 * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 3)) +
      (∑ p : P, 8 * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 4)) := by
    rw [← Finset.sum_add_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
      abs_wilsonPlaquetteRem_le (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
        (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδ1))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 3 (by omega) a) (by norm_num : (0 : ℝ) ≤ 8)
  have h4 := mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 4 (by omega) a) (by norm_num : (0 : ℝ) ≤ 8)
  have hcomb : |∑ p : P, wilsonPlaquetteRem (S.bg p) (cellPlaqFluct S p a)| ≤
      48 * (∑ i : Fin 45, linkNorm (a i) ^ 3) + 48 * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hcomb hβ
  linarith

/-- **Discharges `hEvenBound` unconditionally with `k4 = 48`:**
    `|cellWilsonRemEven S β a| ≤ (48 * β) ∑ ‖a_i‖⁴ + (1/10) ∑ ‖a_i‖²` on `Ω_sf(δ)` (`0 ≤ δ ≤ 1`). -/
theorem cellWilsonRemEven_bound {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {a : CellFluct} (ha : a ∈ cellSmallFieldDomain δ) :
    |cellWilsonRemEven S β a| ≤
      (48 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) +
      (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
  unfold cellWilsonRemEven
  have htri : |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a)) -
      Real.log (cellHaarJacobian a)| ≤
      |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a))| +
        |Real.log (cellHaarJacobian a)| := abs_sub _ _
  -- Action even part ≤ 48 β ∑ ‖a_i‖⁴
  have hact : |β * (∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a))| ≤
      (48 * β) * (∑ i : Fin 45, linkNorm (a i) ^ 4) := by
    rw [abs_mul, abs_of_nonneg hβ]
    have h1 : |∑ p : P, wilsonPlaquetteRemEven (S.bg p) (cellPlaqFluct S p a)| ≤
        ∑ p : P, 8 * (∑ k : Fin 4, linkNorm (cellPlaqFluct S p a k) ^ 4) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ =>
        abs_wilsonPlaquetteRemEven_le (S.bg p) (S.bg_isUnit p) (cellPlaqFluct S p a)
          (fun k => le_trans (linkNorm_cellPlaqFluct_le S p hδ0 ha k) hδ1))
    rw [← Finset.mul_sum] at h1
    have h2 := le_trans h1 (mul_le_mul_of_nonneg_left (sum_plaq_linkNorm_pow_le S 4 (by omega) a) (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    linarith
  -- Haar Jacobian part ≤ (1/10) ∑ ‖a_i‖²
  have hlog_abs : |Real.log (cellHaarJacobian a)| ≤
      (1 / 10 : ℝ) * (∑ i : Fin 45, linkNorm (a i) ^ 2) := by
    have htriJ : |Real.log (cellHaarJacobian a)| ≤
        |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| +
          (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 := by
      have h1 : |Real.log (cellHaarJacobian a)| ≤
          |Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| +
            |(1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| := by
        calc |Real.log (cellHaarJacobian a)|
            = |(Real.log (cellHaarJacobian a) + (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2) +
                (-((1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2))| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have hnn : 0 ≤ (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      rwa [abs_of_nonneg hnn] at h1
    have hsum_err : |Real.log (cellHaarJacobian a) +
        (1 / 12 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2| ≤
        (1 / 100 : ℝ) * ∑ i : Fin 45, linkNorm (a i) ^ 2 := by
      unfold cellHaarJacobian
      have hpos : ∀ i : Fin 45, 0 < su2HaarJacobian (linkNorm (a i)) := by
        intro i
        have habs : |linkNorm (a i)| ≤ 1 := by
          rw [abs_of_nonneg (linkNorm_nonneg _)]; exact le_trans (ha i) hδ1
        have hlo := (su2HaarJacobian_two_sided_bounds habs).1
        have hsq : linkNorm (a i) ^ 2 ≤ 1 := by
          have := le_trans (ha i) hδ1; nlinarith [linkNorm_nonneg (a i)]
        linarith
      rw [Real.log_prod (fun i _ => (hpos i).ne'), Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      calc |∑ i : Fin 45, (Real.log (su2HaarJacobian (linkNorm (a i))) +
              (1 / 12 : ℝ) * linkNorm (a i) ^ 2)|
          ≤ ∑ i : Fin 45, |Real.log (su2HaarJacobian (linkNorm (a i))) +
              (1 / 12 : ℝ) * linkNorm (a i) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 45, (1 / 100 : ℝ) * linkNorm (a i) ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi_nn := linkNorm_nonneg (a i)
            have hi_le1 : linkNorm (a i) ≤ 1 := le_trans (ha i) hδ1
            have habs : |linkNorm (a i)| ≤ 1 := by rwa [abs_of_nonneg hi_nn]
            have htb := su2HaarJacobian_two_sided_bounds habs
            have hsq1 : linkNorm (a i) ^ 2 ≤ 1 := by nlinarith
            have h4_le_2 : linkNorm (a i) ^ 4 ≤ linkNorm (a i) ^ 2 := by
              nlinarith [sq_nonneg (linkNorm (a i))]
            have hhi : Real.log (su2HaarJacobian (linkNorm (a i))) ≤
                -(linkNorm (a i) ^ 2 / 12) + linkNorm (a i) ^ 2 / 100 := by
              have h1 := Real.log_le_sub_one_of_pos (hpos i)
              linarith [htb.2, sq_nonneg (linkNorm (a i))]
            have hlo : -(linkNorm (a i) ^ 2 / 12) - linkNorm (a i) ^ 2 / 100 ≤
                Real.log (su2HaarJacobian (linkNorm (a i))) := by
              have hJge : (11 / 12 : ℝ) ≤ su2HaarJacobian (linkNorm (a i)) := by linarith [htb.1]
              have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos i))
              rw [Real.log_inv] at hinv
              have h1mJ : 1 - su2HaarJacobian (linkNorm (a i)) ≤ linkNorm (a i) ^ 2 / 12 := by
                linarith [htb.1]
              have hdiv : (su2HaarJacobian (linkNorm (a i)))⁻¹ - 1 ≤
                  linkNorm (a i) ^ 2 / 11 := by
                have hJpos := hpos i
                have hrew : (su2HaarJacobian (linkNorm (a i)))⁻¹ - 1 =
                    (1 - su2HaarJacobian (linkNorm (a i))) / su2HaarJacobian (linkNorm (a i)) := by
                  field_simp
                rw [hrew, div_le_iff₀ hJpos]
                nlinarith [sq_nonneg (linkNorm (a i))]
              linarith [sq_nonneg (linkNorm (a i))]
            rw [abs_le]
            constructor <;> linarith
    have hsum_nn : 0 ≤ ∑ i : Fin 45, linkNorm (a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    linarith
  linarith

-- ============================================================================
-- Section 5: Concrete End-to-End Single-Cell Wilson Fluctuation Theorem
--            (NO Abstract `k3, k4` Parameters Remaining!)
-- ============================================================================

/-- **Headline Concrete SU(2) Wilson Plaquette Fluctuation Extraction (`k3 = 48, k4 = 48`):**
    For ANY `CellPlaquetteSystem P` (arbitrary unit-quaternion background `V_p ∈ SU(2)^4`,
    incidence `≤ 6`) and ANY symmetric fluctuation Hessian `H ≥ lam_min I` (`lam_min > 0`),
    discharges **`hEven`, `hRow`, `h_tail`, `h_cub`, `hCap`, `h_u2`, `hSmallZ`,
    `hSplit`, `hOdd`, `hPoly`, `hEvenBound`, AND `hOddBound`** unconditionally with
    concrete **`k3 = 48, k4 = 48`**! -/
theorem concreteWilsonCell_log_polymer_bound
    {P : Type*} [Fintype P] (S : CellPlaquetteSystem P)
    {H : Matrix (Fin 135) (Fin 135) ℝ} (hH : H.IsHermitian)
    {lam_min β M_cell : ℝ}
    (hlam : 0 < lam_min)
    (hSpec : ∀ x : Fin 135 → ℝ, lam_min * (∑ p : Fin 135, x p ^ 2) ≤
      ∑ p : Fin 135, x p * (H.mulVec x p))
    (hβ_lo : 324 ≤ β) (hβ_k : (180 * (48 + 48 : ℝ)) ^ 8 ≤ β)
    (hβ_smallZ :
      let C_op := 1 / Real.sqrt lam_min
      let C_2 := corrTwoLoopConst C_op 48 48
      let C_tail := 50960793600 * C_op ^ 12
      let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
      2 * (C_2 + (C_tail + C_cub / 3)) ≤ β)
    (hIntExp : IntegrableOn (fun a => Real.exp (-(cellTotalNonGauss (cellWilsonActionRem S β) a)))
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntOdd : IntegrableOn (cellWilsonRemOdd S β) (cellSmallFieldDomain (shrinkingCutoff β))
      (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntEven : IntegrableOn (cellWilsonRemEven S β) (cellSmallFieldDomain (shrinkingCutoff β))
      (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntSq : IntegrableOn (fun a => cellTotalNonGauss (cellWilsonActionRem S β) a ^ 2)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hIntCub : IntegrableOn (fun a => |cellTotalNonGauss (cellWilsonActionRem S β) a| ^ 3)
      (cellSmallFieldDomain (shrinkingCutoff β)) (correlatedCellGaussian (invSqrtHessian hH β)))
    (hM : let C_op := 1 / Real.sqrt lam_min
          let C_2 := corrTwoLoopConst C_op 48 48
          let C_tail := 50960793600 * C_op ^ 12
          let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
          let C_err := C_tail + C_cub / 3
          C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :
    |Real.log (cellRelFluctIntegral (correlatedCellGaussian (invSqrtHessian hH β))
        (shrinkingCutoff β) (cellWilsonActionRem S β)) -
        cellTwoLoopCumulant (correlatedCellGaussian (invSqrtHessian hH β))
          (shrinkingCutoff β) (cellWilsonActionRem S β) (cellWilsonRemEven S β)| ≤
      M_cell / β ^ (3 / 2 : ℝ) := by
  have hβ1 : 1 ≤ β := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hδ0 : 0 ≤ shrinkingCutoff β := (shrinkingCutoff_pos hβ1).le
  have hδ1 : shrinkingCutoff β ≤ 1 := shrinkingCutoff_le_one hβ1
  exact hessianFluctuation_log_polymer_bound hH hlam hSpec hβ_lo hβ_k
    (by norm_num : (0 : ℝ) ≤ 48) (by norm_num : (0 : ℝ) ≤ 48) hβ_smallZ
    (cellWilsonActionRem S β) (cellWilsonRemOdd S β) (cellWilsonRemEven S β)
    (fun a _ => cellWilson_split S β a)
    (cellWilsonRemOdd_neg S β)
    (fun a ha => cellWilsonActionRem_poly_bound S hβ0 hδ0 hδ1 ha)
    (fun a ha => cellWilsonRemEven_bound S hβ0 hδ0 hδ1 ha)
    (fun a ha => cellWilsonRemOdd_bound S hβ0 hδ0 hδ1 ha)
    hIntExp hIntOdd hIntEven hIntSq hIntCub hM

/-- **Concrete Non-Vacuity Witness at Session 1's Flat Coercivity Floor (`lam_min = 117/1000`, `k3 = k4 = 48`):**
    Exhibits explicit `β₀ ≥ 1` and `β`-independent `M_cell > 0` satisfying ALL side conditions
    of `concreteWilsonCell_log_polymer_bound` for every `β ≥ β₀`. -/
theorem concreteWilsonCell_nonvacuity_flat_floor :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * (48 + 48 : ℝ)) ^ 8 ≤ β ∧
        (let C_op := 1 / Real.sqrt (117 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op 48 48
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_op := 1 / Real.sqrt (117 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op 48 48
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :=
  hessianFluctuation_nonvacuity_large_beta (by norm_num : (0 : ℝ) < 117 / 1000)
    (by norm_num : (0 : ℝ) ≤ 48) (by norm_num : (0 : ℝ) ≤ 48)

/-- **Concrete Non-Vacuity Witness at Session 1's Perturbed Coercivity Floor (`lam_min = 67/1000`, `k3 = k4 = 48`):**
    Exhibits explicit `β₀ ≥ 1` and `β`-independent `M_cell > 0` satisfying ALL side conditions
    of `concreteWilsonCell_log_polymer_bound` for every `β ≥ β₀`. -/
theorem concreteWilsonCell_nonvacuity_perturbed_floor :
    ∃ (β₀ M_cell : ℝ), 1 ≤ β₀ ∧ 0 < M_cell ∧
      ∀ β : ℝ, β₀ ≤ β →
        324 ≤ β ∧
        (180 * (48 + 48 : ℝ)) ^ 8 ≤ β ∧
        (let C_op := 1 / Real.sqrt (67 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op 48 48
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         2 * (C_2 + (C_tail + C_cub / 3)) ≤ β) ∧
        (let C_op := 1 / Real.sqrt (67 / 1000 : ℝ)
         let C_2 := corrTwoLoopConst C_op 48 48
         let C_tail := 50960793600 * C_op ^ 12
         let C_cub := corrWilsonCubicConst * (48 + 48 : ℝ) ^ 3 * C_op ^ 9 + corrHaarCubicConst * C_op ^ 6
         let C_err := C_tail + C_cub / 3
         C_err + (C_2 + C_err) ^ 2 / Real.sqrt β ≤ M_cell) :=
  hessianFluctuation_nonvacuity_large_beta (by norm_num : (0 : ℝ) < 67 / 1000)
    (by norm_num : (0 : ℝ) ≤ 48) (by norm_num : (0 : ℝ) ≤ 48)

end MathIR.YM.BlockSpinWilsonPlaquetteRemainder
