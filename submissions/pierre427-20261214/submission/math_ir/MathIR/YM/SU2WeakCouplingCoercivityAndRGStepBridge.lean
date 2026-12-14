/-
  MathIR/YM/SU2WeakCouplingCoercivityAndRGStepBridge.lean
  -------------------------------------------------------
  Exact `su(2)` Lie-Algebra Small-Field Expansion, Quadratic Plaquette Curvature Coercivity,
  and `O(g²)` / `O(g⁴)` Weak-Coupling RG Error Bridge Directly from Unit-Quaternion Plaquette
  Multiplication on `SU2` (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses Priorities A & D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  deriving the exact `su(2) ≅ ℝ³` linearization, explicit non-Abelian commutator remainder,
  and two-sided quadratic curvature coercivity bounds directly from unit-quaternion plaquette
  multiplication `U_p = u₁ * u₂ * u₃⁻¹ * u₄⁻¹` on `SU2` (`MathIR.YM.SU2PhysicalWilsonMeasure`),
  and connecting the weak-coupling scaling `β = 4 / g²`, `r = c * g` to the 1-loop 4D `SU(2)`
  running coupling `g_k² = gSq (ymBeta0 2) g₀Sq k` in `BalabanSmallLargeFieldRGBridge`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact `su(2) ≅ ℝ³` Imaginary-Vector Geometry on the Northern Hemisphere of `SU2 ≅ S³`:**
     - `vec3 u := ![u.val.imI, u.val.imJ, u.val.imK]`, `vec3NormSq u`, `normSq3`, `dot3`, `cross3`.
     - `lagrange_identity_3d`: exact 3D Lagrange identity
       `normSq3 (cross3 x y) + (dot3 x y) ^ 2 = normSq3 x * normSq3 y`, yielding Cauchy–Schwarz,
       cross-product norm bound, and Euclidean triangle inequality on `Fin 3 → ℝ`.
     - `halfTr_sq_add_vec3NormSq`: `(halfTr u) ^ 2 + vec3NormSq u = 1`.
     - `one_sub_halfTr_eq_vec3NormSq_div`: on the northern hemisphere `0 ≤ halfTr u`,
       `1 - halfTr u = vec3NormSq u / (1 + halfTr u)`.
     - `one_sub_halfTr_quadratic_sandwich`: exact two-sided quadratic sandwich
       `(1 / 2) * vec3NormSq u ≤ 1 - halfTr u ∧ 1 - halfTr u ≤ vec3NormSq u`.
     - `vec3_inv`: exact inversion `vec3 u⁻¹ = -vec3 u` (with `halfTr u⁻¹ = halfTr u`).
     - `halfTr_mul_eq`, `vec3_mul_eq`, and `vec3_mul_sub_add`: exact quaternion multiplication
       identities `vec3 (u * v) = halfTr u • vec3 v + halfTr v • vec3 u + cross3 (vec3 u) (vec3 v)`
       and exact non-Abelian deviation
       `vec3 (u * v) - (vec3 u + vec3 v) = (halfTr u - 1) • vec3 v + (halfTr v - 1) • vec3 u + cross3 (vec3 u) (vec3 v)`.
     - `sqrt_vec3NormSq_mul_le`: exact northern-hemisphere subadditivity
       `√(vec3NormSq (u * v)) ≤ √(vec3NormSq u) + √(vec3NormSq v)` (via orthogonality
       `dot3 (a • y + b • x) (cross3 x y) = 0`).
     - `vec3_mul_sub_add_bound_general` and `vec3_mul_sub_add_bound`: exact quadratic remainder
       `√(normSq3 (vec3 (u * v) - (vec3 u + vec3 v))) ≤ (1 + 2 * r) * r ^ 2 ≤ 2 * r ^ 2`
       for `0 ≤ r ≤ 1 / 2`.
  2. **Exact 4-Link Plaquette Curvature Linearization & Two-Sided Quadratic Coercivity:**
     - `linCurv u₁ u₂ u₃ u₄ := vec3 u₁ + vec3 u₂ - vec3 u₃ - vec3 u₄` and
       `plaq4 u₁ u₂ u₃ u₄ := u₁ * u₂ * u₃⁻¹ * u₄⁻¹`.
     - `plaq_halfTr_ge_of_small_field` and `plaq_halfTr_nonneg_of_small_field`: for any 4
       small-field links with `0 ≤ halfTr u_i`, `vec3NormSq u_i ≤ r ^ 2`, and `0 ≤ r ≤ 1 / 4`,
       `1 - 8 * r ^ 2 ≤ halfTr (plaq4 u₁ u₂ u₃ u₄)` (hence `1 / 2 ≤ halfTr U_p` and `0 ≤ halfTr U_p`).
     - `plaq_vec3_sub_linCurv_le`: exact non-Abelian commutator remainder bound
       `√(normSq3 (vec3 (plaq4 u₁ u₂ u₃ u₄) - linCurv u₁ u₂ u₃ u₄)) ≤ 12 * r ^ 2`.
     - `su2_plaq_quadratic_coercivity`: exact two-sided quadratic coercivity directly on the
       actual `SU(2)` plaquette action `1 - halfTr (plaq4 u₁ u₂ u₃ u₄)`:
       `(1 / 4) * normSq3 (linCurv u₁ u₂ u₃ u₄) - 72 * r ^ 4 ≤ 1 - halfTr U_p` and
       `1 - halfTr U_p ≤ 2 * normSq3 (linCurv u₁ u₂ u₃ u₄) + 288 * r ^ 4`.
  3. **Exact `O(g²)` Weak-Coupling Scaling & RG-Scale `O(g_k⁴)` Summability Bridge:**
     - `linCurvRescaled g u₁ u₂ u₃ u₄ := (1 / g) • linCurv u₁ u₂ u₃ u₄`.
     - `su2_wilson_action_weak_coupling_coercivity`: under `β = 4 / g²`, `r = c * g` (`0 < g`,
       `0 ≤ c`, `c * g ≤ 1 / 4`),
       `normSq3 (linCurvRescaled g ...) - 288 * c ^ 4 * g ^ 2 ≤ (4 / g ^ 2) * (1 - halfTr U_p)`
       and
       `(4 / g ^ 2) * (1 - halfTr U_p) ≤ 8 * normSq3 (linCurvRescaled g ...) + 1152 * c ^ 4 * g ^ 2`.
     - `eventually_small_field_threshold_rg` and `su2_wilson_action_rg_scale_coercivity`:
       instantiation at UV dyadic RG scales `k ≥ k₀` where `c * √(g_k²) ≤ 1 / 4`.
     - `summable_su2_nonabelian_quartic_err` and `summable_su2_nonabelian_quartic_err_upper`:
       `Summable (fun k => (288 * c ^ 4) * (gSq (ymBeta0 2) g₀Sq k) ^ 2)` and
       `Summable (fun k => (1152 * c ^ 4) * (gSq (ymBeta0 2) g₀Sq k) ^ 2)`.

  `what_it_does_not_establish`:
  - Does NOT perform gauge fixing (axial or Landau/Coulomb gauge) on a 4D lattice, construct
    the Gaussian covariance / lattice Green's function for the quadratic form `∑_p normSq3 (linCurv_p)`,
    or prove that the full finite-volume Wilson measure concentrates on the small-field region
    `vec3NormSq (U e) ≤ (c * g) ^ 2` with exponentially small large-field probability `O(exp(-c' / g²))`.
  - Does NOT compute the 1-loop counterterm cancellation reducing the `O(g²)` single-plaquette
    coercivity remainder in the rescaled action to an `O(g_k⁴)` per-scale RG error, nor does it
    derive the running coupling `g_k² = gSq (ymBeta0 2) g₀Sq k` from the blocked Wilson measure
    `B_* μ_Wilson`.
  - Does NOT establish ultraviolet stability, the continuum limit, or a mass gap for 4D `SU(2)`
    Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2GaugeCovariantRGBlocking
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option maxHeartbeats 400000

open Filter Topology
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2GaugeCovariantRG
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU2WeakCouplingCoercivity

noncomputable section

-- ============================================================================
-- Section 1: Exact `su(2) ≅ ℝ³` Geometry & Quaternion Multiplication Expansion
-- ============================================================================

/-- Pure-imaginary `su(2) ≅ ℝ³` coordinate vector of a unit quaternion `u ∈ SU(2)`. -/
def vec3 (u : SU2) : Fin 3 → ℝ :=
  ![u.val.imI, u.val.imJ, u.val.imK]

/-- Squared Euclidean norm on `ℝ³` (`Fin 3 → ℝ`). -/
def normSq3 (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- Euclidean inner product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Standard 3D cross product on `ℝ³` (`Fin 3 → ℝ`), encoding the `su(2)` Lie bracket. -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Squared norm of the pure-imaginary `su(2)` component of `u ∈ SU(2)`. -/
def vec3NormSq (u : SU2) : ℝ :=
  (u.val.imI) ^ 2 + (u.val.imJ) ^ 2 + (u.val.imK) ^ 2

@[simp] lemma normSq3_vec3 (u : SU2) : normSq3 (vec3 u) = vec3NormSq u := rfl

lemma normSq3_nonneg (x : Fin 3 → ℝ) : 0 ≤ normSq3 x := by
  unfold normSq3
  positivity

lemma vec3NormSq_nonneg (u : SU2) : 0 ≤ vec3NormSq u :=
  normSq3_nonneg (vec3 u)

lemma normSq3_smul (c : ℝ) (x : Fin 3 → ℝ) :
    normSq3 (c • x) = c ^ 2 * normSq3 x := by
  unfold normSq3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma sqrt_normSq3_smul (c : ℝ) (x : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (c • x)) = |c| * Real.sqrt (normSq3 x) := by
  rw [normSq3_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma normSq3_neg (x : Fin 3 → ℝ) : normSq3 (-x) = normSq3 x := by
  unfold normSq3
  simp only [Pi.neg_apply]
  ring

/-- **Exact 3D Lagrange Identity:**
    `‖x × y‖² + (x · y)² = ‖x‖² ‖y‖²`. -/
theorem lagrange_identity_3d (x y : Fin 3 → ℝ) :
    normSq3 (cross3 x y) + (dot3 x y) ^ 2 = normSq3 x * normSq3 y := by
  unfold normSq3 cross3 dot3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Cross-product squared norm bound: `‖x × y‖² ≤ ‖x‖² ‖y‖²`. -/
lemma normSq3_cross3_le (x y : Fin 3 → ℝ) :
    normSq3 (cross3 x y) ≤ normSq3 x * normSq3 y := by
  have h := lagrange_identity_3d x y
  nlinarith [sq_nonneg (dot3 x y)]

/-- Cross-product Euclidean norm bound: `‖x × y‖ ≤ ‖x‖ ‖y‖`. -/
lemma sqrt_normSq3_cross3_le (x y : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (cross3 x y)) ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) := by
  rw [← Real.sqrt_mul (normSq3_nonneg x)]
  exact Real.sqrt_le_sqrt (normSq3_cross3_le x y)

/-- Cauchy–Schwarz inequality in `ℝ³`: `(x · y)² ≤ ‖x‖² ‖y‖²`. -/
lemma dot3_sq_le (x y : Fin 3 → ℝ) :
    (dot3 x y) ^ 2 ≤ normSq3 x * normSq3 y := by
  have h := lagrange_identity_3d x y
  nlinarith [normSq3_nonneg (cross3 x y)]

/-- Absolute Cauchy–Schwarz inequality in `ℝ³`: `|x · y| ≤ ‖x‖ ‖y‖`. -/
lemma abs_dot3_le (x y : Fin 3 → ℝ) :
    |dot3 x y| ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (normSq3_nonneg x)]
  exact Real.sqrt_le_sqrt (dot3_sq_le x y)

lemma dot3_le (x y : Fin 3 → ℝ) :
    dot3 x y ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) :=
  (le_abs_self _).trans (abs_dot3_le x y)

/-- Euclidean triangle inequality in `ℝ³`. -/
lemma sqrt_normSq3_add_le (x y : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (x + y)) ≤ Real.sqrt (normSq3 x) + Real.sqrt (normSq3 y) := by
  have hnonneg : 0 ≤ Real.sqrt (normSq3 x) + Real.sqrt (normSq3 y) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hexp : normSq3 (x + y) = normSq3 x + 2 * dot3 x y + normSq3 y := by
    unfold normSq3 dot3
    simp only [Pi.add_apply]
    ring
  have hdot : dot3 x y ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) := dot3_le x y
  have hsqx : Real.sqrt (normSq3 x) ^ 2 = normSq3 x := Real.sq_sqrt (normSq3_nonneg x)
  have hsqy : Real.sqrt (normSq3 y) ^ 2 = normSq3 y := Real.sq_sqrt (normSq3_nonneg y)
  nlinarith

/-- **Unit-Sphere Identity on `SU(2) ≅ S³`:**
    `(halfTr u)² + vec3NormSq u = 1`. -/
theorem halfTr_sq_add_vec3NormSq (u : SU2) :
    (halfTr u) ^ 2 + vec3NormSq u = 1 := by
  have h := u.normSq_eq_one
  rw [Quaternion.normSq_def'] at h
  unfold halfTr vec3NormSq
  nlinarith

/-- **Exact Northern-Hemisphere Identity:**
    On `0 ≤ halfTr u`, `1 - halfTr u = vec3NormSq u / (1 + halfTr u)`. -/
theorem one_sub_halfTr_eq_vec3NormSq_div (u : SU2) (hu : 0 ≤ halfTr u) :
    1 - halfTr u = vec3NormSq u / (1 + halfTr u) := by
  have hpos : (0 : ℝ) < 1 + halfTr u := by linarith
  rw [eq_div_iff (ne_of_gt hpos)]
  have hsq := halfTr_sq_add_vec3NormSq u
  nlinarith

/-- **Exact Two-Sided Quadratic Sandwich on the Northern Hemisphere of `SU(2)`:**
    If `0 ≤ halfTr u`, then `(1 / 2) * vec3NormSq u ≤ 1 - halfTr u ≤ vec3NormSq u`. -/
theorem one_sub_halfTr_quadratic_sandwich (u : SU2) (hu : 0 ≤ halfTr u) :
    (1 / 2) * vec3NormSq u ≤ 1 - halfTr u ∧ 1 - halfTr u ≤ vec3NormSq u := by
  have hle1 : halfTr u ≤ 1 := (halfTr_mem_Icc u).2
  have hpos : (0 : ℝ) < 1 + halfTr u := by linarith
  have hv : 0 ≤ vec3NormSq u := vec3NormSq_nonneg u
  rw [one_sub_halfTr_eq_vec3NormSq_div u hu]
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

/-- Exact inversion of `su(2)` coordinates: `vec3 (u⁻¹) = -vec3 u`. -/
theorem vec3_inv (u : SU2) : vec3 u⁻¹ = -vec3 u := by
  ext i
  fin_cases i <;> simp [vec3]

/-- Exact invariance of `vec3NormSq` under group inversion. -/
@[simp] lemma vec3NormSq_inv (u : SU2) : vec3NormSq u⁻¹ = vec3NormSq u := by
  rw [← normSq3_vec3, vec3_inv, normSq3_neg, normSq3_vec3]

/-- Exact real part of unit-quaternion multiplication:
    `halfTr (u * v) = halfTr u * halfTr v - dot3 (vec3 u) (vec3 v)`. -/
theorem halfTr_mul_eq (u v : SU2) :
    halfTr (u * v) = halfTr u * halfTr v - dot3 (vec3 u) (vec3 v) := by
  unfold halfTr dot3 vec3
  simp only [SU2.val_mul, Quaternion.re_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Exact imaginary vector of unit-quaternion multiplication:
    `vec3 (u * v) = halfTr u • vec3 v + halfTr v • vec3 u + cross3 (vec3 u) (vec3 v)`. -/
theorem vec3_mul_eq (u v : SU2) :
    vec3 (u * v) = halfTr u • vec3 v + halfTr v • vec3 u + cross3 (vec3 u) (vec3 v) := by
  ext i
  fin_cases i <;>
    simp [vec3, halfTr, cross3] <;>
    ring

/-- **Exact Quaternion Multiplication Linearization + Non-Abelian Deviation:**
    `vec3 (u * v) - (vec3 u + vec3 v) = (halfTr u - 1) • vec3 v + (halfTr v - 1) • vec3 u + cross3 (vec3 u) (vec3 v)`. -/
theorem vec3_mul_sub_add (u v : SU2) :
    vec3 (u * v) - (vec3 u + vec3 v) =
      (halfTr u - 1) • vec3 v + (halfTr v - 1) • vec3 u + cross3 (vec3 u) (vec3 v) := by
  rw [vec3_mul_eq]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact Northern-Hemisphere Subadditivity of `√(vec3NormSq ·)`:**
    For any `u v : SU2` with `0 ≤ halfTr u` and `0 ≤ halfTr v`,
    `√(vec3NormSq (u * v)) ≤ √(vec3NormSq u) + √(vec3NormSq v)`. -/
theorem sqrt_vec3NormSq_mul_le {u v : SU2} (hu : 0 ≤ halfTr u) (hv : 0 ≤ halfTr v) :
    Real.sqrt (vec3NormSq (u * v)) ≤ Real.sqrt (vec3NormSq u) + Real.sqrt (vec3NormSq v) := by
  have hnonneg : 0 ≤ Real.sqrt (vec3NormSq u) + Real.sqrt (vec3NormSq v) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hid : vec3NormSq (u * v) =
      vec3NormSq u + vec3NormSq v - vec3NormSq u * vec3NormSq v +
        2 * (halfTr u * halfTr v) * dot3 (vec3 u) (vec3 v) -
        (dot3 (vec3 u) (vec3 v)) ^ 2 := by
    have hu_sq : (halfTr u) ^ 2 = 1 - vec3NormSq u := by
      have := halfTr_sq_add_vec3NormSq u; linarith
    have hv_sq : (halfTr v) ^ 2 = 1 - vec3NormSq v := by
      have := halfTr_sq_add_vec3NormSq v; linarith
    have huv_sq : vec3NormSq (u * v) = 1 - (halfTr (u * v)) ^ 2 := by
      have := halfTr_sq_add_vec3NormSq (u * v); linarith
    rw [huv_sq, halfTr_mul_eq, sub_sq, mul_pow, hu_sq, hv_sq]
    ring
  have hu_le : halfTr u ≤ 1 := (halfTr_mem_Icc u).2
  have hv_le : halfTr v ≤ 1 := (halfTr_mem_Icc v).2
  have hab_nonneg : 0 ≤ halfTr u * halfTr v := mul_nonneg hu hv
  have hab_le : halfTr u * halfTr v ≤ 1 := by nlinarith
  have hdot : dot3 (vec3 u) (vec3 v) ≤
      Real.sqrt (vec3NormSq u) * Real.sqrt (vec3NormSq v) := by
    simpa [normSq3_vec3] using dot3_le (vec3 u) (vec3 v)
  have hdot_abs : |dot3 (vec3 u) (vec3 v)| ≤
      Real.sqrt (vec3NormSq u) * Real.sqrt (vec3NormSq v) := by
    simpa [normSq3_vec3] using abs_dot3_le (vec3 u) (vec3 v)
  have hterm : halfTr u * halfTr v * dot3 (vec3 u) (vec3 v) ≤
      Real.sqrt (vec3NormSq u) * Real.sqrt (vec3NormSq v) := by
    have h1 : halfTr u * halfTr v * dot3 (vec3 u) (vec3 v) ≤
        halfTr u * halfTr v * |dot3 (vec3 u) (vec3 v)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hab_nonneg
    have h2 : halfTr u * halfTr v * |dot3 (vec3 u) (vec3 v)| ≤
        1 * |dot3 (vec3 u) (vec3 v)| :=
      mul_le_mul_of_nonneg_right hab_le (abs_nonneg _)
    linarith
  have hsqu : Real.sqrt (vec3NormSq u) ^ 2 = vec3NormSq u := Real.sq_sqrt (vec3NormSq_nonneg u)
  have hsqv : Real.sqrt (vec3NormSq v) ^ 2 = vec3NormSq v := Real.sq_sqrt (vec3NormSq_nonneg v)
  have hprod_nonneg : 0 ≤ vec3NormSq u * vec3NormSq v :=
    mul_nonneg (vec3NormSq_nonneg u) (vec3NormSq_nonneg v)
  nlinarith [sq_nonneg (dot3 (vec3 u) (vec3 v))]

/-- **General Asymmetric Quadratic Product Remainder Bound:**
    If `0 ≤ halfTr u`, `0 ≤ halfTr v`, `vec3NormSq u ≤ r₁ ^ 2`, `vec3NormSq v ≤ r₂ ^ 2`
    (`0 ≤ r₁`, `0 ≤ r₂`), then
    `√(normSq3 (vec3 (u * v) - (vec3 u + vec3 v))) ≤ r₁ * r₂ * (1 + r₁ + r₂)`. -/
theorem vec3_mul_sub_add_bound_general {u v : SU2} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hu : 0 ≤ halfTr u) (hv : 0 ≤ halfTr v)
    (hru : vec3NormSq u ≤ r₁ ^ 2) (hrv : vec3NormSq v ≤ r₂ ^ 2) :
    Real.sqrt (normSq3 (vec3 (u * v) - (vec3 u + vec3 v))) ≤ r₁ * r₂ * (1 + r₁ + r₂) := by
  rw [vec3_mul_sub_add]
  have htri1 := sqrt_normSq3_add_le
    ((halfTr u - 1) • vec3 v + (halfTr v - 1) • vec3 u) (cross3 (vec3 u) (vec3 v))
  have htri2 := sqrt_normSq3_add_le
    ((halfTr u - 1) • vec3 v) ((halfTr v - 1) • vec3 u)
  have hsu : Real.sqrt (normSq3 (vec3 u)) ≤ r₁ := by
    rw [normSq3_vec3, ← Real.sqrt_sq hr₁]
    exact Real.sqrt_le_sqrt hru
  have hsv : Real.sqrt (normSq3 (vec3 v)) ≤ r₂ := by
    rw [normSq3_vec3, ← Real.sqrt_sq hr₂]
    exact Real.sqrt_le_sqrt hrv
  have hau : |halfTr u - 1| ≤ r₁ ^ 2 := by
    have hle1 : halfTr u ≤ 1 := (halfTr_mem_Icc u).2
    have hsw := (one_sub_halfTr_quadratic_sandwich u hu).2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hav : |halfTr v - 1| ≤ r₂ ^ 2 := by
    have hle1 : halfTr v ≤ 1 := (halfTr_mem_Icc v).2
    have hsw := (one_sub_halfTr_quadratic_sandwich v hv).2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have ht1 : Real.sqrt (normSq3 ((halfTr u - 1) • vec3 v)) ≤ r₁ ^ 2 * r₂ := by
    rw [sqrt_normSq3_smul]
    exact mul_le_mul hau hsv (Real.sqrt_nonneg _) (sq_nonneg r₁)
  have ht2 : Real.sqrt (normSq3 ((halfTr v - 1) • vec3 u)) ≤ r₂ ^ 2 * r₁ := by
    rw [sqrt_normSq3_smul]
    exact mul_le_mul hav hsu (Real.sqrt_nonneg _) (sq_nonneg r₂)
  have ht3 : Real.sqrt (normSq3 (cross3 (vec3 u) (vec3 v))) ≤ r₁ * r₂ := by
    calc
      Real.sqrt (normSq3 (cross3 (vec3 u) (vec3 v)))
          ≤ Real.sqrt (normSq3 (vec3 u)) * Real.sqrt (normSq3 (vec3 v)) :=
            sqrt_normSq3_cross3_le (vec3 u) (vec3 v)
      _ ≤ r₁ * r₂ := mul_le_mul hsu hsv (Real.sqrt_nonneg _) hr₁
  linarith

/-- **Symmetric Quadratic Product Remainder Bound:**
    If `0 ≤ halfTr u`, `0 ≤ halfTr v`, `vec3NormSq u ≤ r ^ 2`, `vec3NormSq v ≤ r ^ 2`,
    and `0 ≤ r ≤ 1 / 2`, then
    `√(normSq3 (vec3 (u * v) - (vec3 u + vec3 v))) ≤ 2 * r ^ 2`. -/
theorem vec3_mul_sub_add_bound {u v : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hu : 0 ≤ halfTr u) (hv : 0 ≤ halfTr v)
    (hru : vec3NormSq u ≤ r ^ 2) (hrv : vec3NormSq v ≤ r ^ 2) :
    Real.sqrt (normSq3 (vec3 (u * v) - (vec3 u + vec3 v))) ≤ 2 * r ^ 2 := by
  have h := vec3_mul_sub_add_bound_general hr0 hr0 hu hv hru hrv
  nlinarith [sq_nonneg r]

-- ============================================================================
-- Section 2: Exact 4-Link Plaquette Curvature Linearization & Quadratic Coercivity
-- ============================================================================

/-- Exact linearized Abelian lattice curvature of 4 links `u₁, u₂, u₃, u₄ ∈ SU(2)`. -/
def linCurv (u₁ u₂ u₃ u₄ : SU2) : Fin 3 → ℝ :=
  vec3 u₁ + vec3 u₂ - vec3 u₃ - vec3 u₄

/-- Actual non-Abelian `SU(2)` 4-link plaquette holonomy `U_p = u₁ * u₂ * u₃⁻¹ * u₄⁻¹`. -/
def plaq4 (u₁ u₂ u₃ u₄ : SU2) : SU2 :=
  u₁ * u₂ * u₃⁻¹ * u₄⁻¹

private lemma halfTr_mul_ge_one_sub_two_sq {u v : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hu : 0 ≤ halfTr u) (hv : 0 ≤ halfTr v)
    (hru : vec3NormSq u ≤ r ^ 2) (hrv : vec3NormSq v ≤ r ^ 2) :
    1 - 2 * r ^ 2 ≤ halfTr (u * v) := by
  have hu2 : 1 - r ^ 2 ≤ (halfTr u) ^ 2 := by
    have := halfTr_sq_add_vec3NormSq u; linarith
  have hv2 : 1 - r ^ 2 ≤ (halfTr v) ^ 2 := by
    have := halfTr_sq_add_vec3NormSq v; linarith
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hprod_sq : (1 - r ^ 2) ^ 2 ≤ (halfTr u * halfTr v) ^ 2 := by
    have : (1 - r ^ 2) * (1 - r ^ 2) ≤ (halfTr u) ^ 2 * (halfTr v) ^ 2 :=
      mul_le_mul hu2 hv2 h1r2 (sq_nonneg _)
    nlinarith
  have hprod : 1 - r ^ 2 ≤ halfTr u * halfTr v := by
    nlinarith [mul_nonneg hu hv]
  have hdot : dot3 (vec3 u) (vec3 v) ≤ r ^ 2 := by
    have hsu : Real.sqrt (normSq3 (vec3 u)) ≤ r := by
      rw [normSq3_vec3, ← Real.sqrt_sq hr0]
      exact Real.sqrt_le_sqrt hru
    have hsv : Real.sqrt (normSq3 (vec3 v)) ≤ r := by
      rw [normSq3_vec3, ← Real.sqrt_sq hr0]
      exact Real.sqrt_le_sqrt hrv
    calc
      dot3 (vec3 u) (vec3 v)
          ≤ Real.sqrt (normSq3 (vec3 u)) * Real.sqrt (normSq3 (vec3 v)) := dot3_le _ _
      _ ≤ r * r := mul_le_mul hsu hsv (Real.sqrt_nonneg _) hr0
      _ = r ^ 2 := by ring
  rw [halfTr_mul_eq]
  linarith

private lemma vec3NormSq_mul_le_four_sq {u v : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hu : 0 ≤ halfTr u) (hv : 0 ≤ halfTr v)
    (hru : vec3NormSq u ≤ r ^ 2) (hrv : vec3NormSq v ≤ r ^ 2) :
    vec3NormSq (u * v) ≤ (2 * r) ^ 2 := by
  have hsu : Real.sqrt (vec3NormSq u) ≤ r := by
    rw [← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hru
  have hsv : Real.sqrt (vec3NormSq v) ≤ r := by
    rw [← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hrv
  have hmul : Real.sqrt (vec3NormSq (u * v)) ≤ 2 * r := by
    have h := sqrt_vec3NormSq_mul_le hu hv
    linarith
  have hsq := Real.sq_sqrt (vec3NormSq_nonneg (u * v))
  nlinarith [Real.sqrt_nonneg (vec3NormSq (u * v))]

/-- **Sharp Northern-Hemisphere Lower Bound for the 4-Link Plaquette:**
    If 4 links satisfy `0 ≤ halfTr u_i`, `vec3NormSq u_i ≤ r ^ 2`, and `0 ≤ r ≤ 1 / 4`, then
    `1 - 8 * r ^ 2 ≤ halfTr (plaq4 u₁ u₂ u₃ u₄)` (in particular `1 / 2 ≤ halfTr U_p`). -/
theorem plaq_halfTr_ge_of_small_field {u₁ u₂ u₃ u₄ : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ r ^ 2) (hr2 : vec3NormSq u₂ ≤ r ^ 2)
    (hr3 : vec3NormSq u₃ ≤ r ^ 2) (hr4 : vec3NormSq u₄ ≤ r ^ 2) :
    1 - 8 * r ^ 2 ≤ halfTr (plaq4 u₁ u₂ u₃ u₄) := by
  have hr_half : r ≤ 1 / 2 := by linarith
  have h2r_half : 2 * r ≤ 1 / 2 := by linarith
  have h3' : 0 ≤ halfTr u₃⁻¹ := by simpa [halfTr_inv] using h3
  have h4' : 0 ≤ halfTr u₄⁻¹ := by simpa [halfTr_inv] using h4
  have hr3' : vec3NormSq u₃⁻¹ ≤ r ^ 2 := by simpa [vec3NormSq_inv] using hr3
  have hr4' : vec3NormSq u₄⁻¹ ≤ r ^ 2 := by simpa [vec3NormSq_inv] using hr4
  have hw1_ge : 1 - 2 * r ^ 2 ≤ halfTr (u₁ * u₂) :=
    halfTr_mul_ge_one_sub_two_sq hr0 hr_half h1 h2 hr1 hr2
  have hw2_ge : 1 - 2 * r ^ 2 ≤ halfTr (u₃⁻¹ * u₄⁻¹) :=
    halfTr_mul_ge_one_sub_two_sq hr0 hr_half h3' h4' hr3' hr4'
  have hw1_nonneg : 0 ≤ halfTr (u₁ * u₂) := by nlinarith
  have hw2_nonneg : 0 ≤ halfTr (u₃⁻¹ * u₄⁻¹) := by nlinarith
  have hw1_norm : vec3NormSq (u₁ * u₂) ≤ (2 * r) ^ 2 :=
    vec3NormSq_mul_le_four_sq hr0 h1 h2 hr1 hr2
  have hw2_norm : vec3NormSq (u₃⁻¹ * u₄⁻¹) ≤ (2 * r) ^ 2 :=
    vec3NormSq_mul_le_four_sq hr0 h3' h4' hr3' hr4'
  have hplaq : plaq4 u₁ u₂ u₃ u₄ = (u₁ * u₂) * (u₃⁻¹ * u₄⁻¹) := by
    simp [plaq4, mul_assoc]
  rw [hplaq]
  have h := halfTr_mul_ge_one_sub_two_sq (by linarith : 0 ≤ 2 * r) h2r_half
    hw1_nonneg hw2_nonneg hw1_norm hw2_norm
  linarith

/-- Nonnegativity of `halfTr (plaq4 u₁ u₂ u₃ u₄)` on the small-field region `r ≤ 1 / 4`. -/
theorem plaq_halfTr_nonneg_of_small_field {u₁ u₂ u₃ u₄ : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ r ^ 2) (hr2 : vec3NormSq u₂ ≤ r ^ 2)
    (hr3 : vec3NormSq u₃ ≤ r ^ 2) (hr4 : vec3NormSq u₄ ≤ r ^ 2) :
    0 ≤ halfTr (plaq4 u₁ u₂ u₃ u₄) := by
  have h := plaq_halfTr_ge_of_small_field hr0 hr h1 h2 h3 h4 hr1 hr2 hr3 hr4
  nlinarith

/-- **Exact Non-Abelian Plaquette Remainder Bound:**
    For any 4 small-field links with `0 ≤ halfTr u_i`, `vec3NormSq u_i ≤ r ^ 2`, and `0 ≤ r ≤ 1 / 4`,
    `√(normSq3 (vec3 (plaq4 u₁ u₂ u₃ u₄) - linCurv u₁ u₂ u₃ u₄)) ≤ 12 * r ^ 2`. -/
theorem plaq_vec3_sub_linCurv_le {u₁ u₂ u₃ u₄ : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ r ^ 2) (hr2 : vec3NormSq u₂ ≤ r ^ 2)
    (hr3 : vec3NormSq u₃ ≤ r ^ 2) (hr4 : vec3NormSq u₄ ≤ r ^ 2) :
    Real.sqrt (normSq3 (vec3 (plaq4 u₁ u₂ u₃ u₄) - linCurv u₁ u₂ u₃ u₄)) ≤ 12 * r ^ 2 := by
  have hr_half : r ≤ 1 / 2 := by linarith
  have h2r0 : 0 ≤ 2 * r := by linarith
  have h2r_half : 2 * r ≤ 1 / 2 := by linarith
  have h3' : 0 ≤ halfTr u₃⁻¹ := by simpa [halfTr_inv] using h3
  have h4' : 0 ≤ halfTr u₄⁻¹ := by simpa [halfTr_inv] using h4
  have hr3' : vec3NormSq u₃⁻¹ ≤ r ^ 2 := by simpa [vec3NormSq_inv] using hr3
  have hr4' : vec3NormSq u₄⁻¹ ≤ r ^ 2 := by simpa [vec3NormSq_inv] using hr4
  set w₁ : SU2 := u₁ * u₂
  set w₂ : SU2 := u₃⁻¹ * u₄⁻¹
  have hw1_ge : 1 - 2 * r ^ 2 ≤ halfTr w₁ :=
    halfTr_mul_ge_one_sub_two_sq hr0 hr_half h1 h2 hr1 hr2
  have hw2_ge : 1 - 2 * r ^ 2 ≤ halfTr w₂ :=
    halfTr_mul_ge_one_sub_two_sq hr0 hr_half h3' h4' hr3' hr4'
  have hw1_nonneg : 0 ≤ halfTr w₁ := by nlinarith
  have hw2_nonneg : 0 ≤ halfTr w₂ := by nlinarith
  have hw1_norm : vec3NormSq w₁ ≤ (2 * r) ^ 2 :=
    vec3NormSq_mul_le_four_sq hr0 h1 h2 hr1 hr2
  have hw2_norm : vec3NormSq w₂ ≤ (2 * r) ^ 2 :=
    vec3NormSq_mul_le_four_sq hr0 h3' h4' hr3' hr4'
  have hdecomp : vec3 (plaq4 u₁ u₂ u₃ u₄) - linCurv u₁ u₂ u₃ u₄ =
      (vec3 (w₁ * w₂) - (vec3 w₁ + vec3 w₂)) +
        ((vec3 w₁ - (vec3 u₁ + vec3 u₂)) + (vec3 w₂ - (vec3 u₃⁻¹ + vec3 u₄⁻¹))) := by
    have hplaq : plaq4 u₁ u₂ u₃ u₄ = w₁ * w₂ := by simp [plaq4, w₁, w₂, mul_assoc]
    rw [hplaq, vec3_inv u₃, vec3_inv u₄]
    unfold linCurv
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hdecomp]
  have htri1 := sqrt_normSq3_add_le
    (vec3 (w₁ * w₂) - (vec3 w₁ + vec3 w₂))
    ((vec3 w₁ - (vec3 u₁ + vec3 u₂)) + (vec3 w₂ - (vec3 u₃⁻¹ + vec3 u₄⁻¹)))
  have htri2 := sqrt_normSq3_add_le
    (vec3 w₁ - (vec3 u₁ + vec3 u₂))
    (vec3 w₂ - (vec3 u₃⁻¹ + vec3 u₄⁻¹))
  have hb1 : Real.sqrt (normSq3 (vec3 w₁ - (vec3 u₁ + vec3 u₂))) ≤ 2 * r ^ 2 :=
    vec3_mul_sub_add_bound hr0 hr_half h1 h2 hr1 hr2
  have hb2 : Real.sqrt (normSq3 (vec3 w₂ - (vec3 u₃⁻¹ + vec3 u₄⁻¹))) ≤ 2 * r ^ 2 :=
    vec3_mul_sub_add_bound hr0 hr_half h3' h4' hr3' hr4'
  have hb12 : Real.sqrt (normSq3 (vec3 (w₁ * w₂) - (vec3 w₁ + vec3 w₂))) ≤ 2 * (2 * r) ^ 2 :=
    vec3_mul_sub_add_bound h2r0 h2r_half hw1_nonneg hw2_nonneg hw1_norm hw2_norm
  linarith

/-- **Exact Two-Sided Small-Field Quadratic Coercivity on Physical `SU(2)`:**
    For any 4 small-field links with `0 ≤ halfTr u_i`, `vec3NormSq u_i ≤ r ^ 2`, and `0 ≤ r ≤ 1 / 4`,
    the actual `SU(2)` Wilson plaquette action `1 - halfTr (plaq4 u₁ u₂ u₃ u₄)` satisfies:
    - Lower bound: `(1 / 4) * normSq3 (linCurv u₁ u₂ u₃ u₄) - 72 * r ^ 4 ≤ 1 - halfTr U_p`
    - Upper bound: `1 - halfTr U_p ≤ 2 * normSq3 (linCurv u₁ u₂ u₃ u₄) + 288 * r ^ 4`. -/
theorem su2_plaq_quadratic_coercivity {u₁ u₂ u₃ u₄ : SU2} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ r ^ 2) (hr2 : vec3NormSq u₂ ≤ r ^ 2)
    (hr3 : vec3NormSq u₃ ≤ r ^ 2) (hr4 : vec3NormSq u₄ ≤ r ^ 2) :
    (1 / 4) * normSq3 (linCurv u₁ u₂ u₃ u₄) - 72 * r ^ 4 ≤
        1 - halfTr (plaq4 u₁ u₂ u₃ u₄) ∧
      1 - halfTr (plaq4 u₁ u₂ u₃ u₄) ≤
        2 * normSq3 (linCurv u₁ u₂ u₃ u₄) + 288 * r ^ 4 := by
  set U := plaq4 u₁ u₂ u₃ u₄
  set v := vec3 U
  set F := linCurv u₁ u₂ u₃ u₄
  have hU_nonneg : 0 ≤ halfTr U :=
    plaq_halfTr_nonneg_of_small_field hr0 hr h1 h2 h3 h4 hr1 hr2 hr3 hr4
  have hsw := one_sub_halfTr_quadratic_sandwich U hU_nonneg
  have hrem : Real.sqrt (normSq3 (v - F)) ≤ 12 * r ^ 2 :=
    plaq_vec3_sub_linCurv_le hr0 hr h1 h2 h3 h4 hr1 hr2 hr3 hr4
  have hrem_sq : normSq3 (v - F) ≤ 144 * r ^ 4 := by
    have hsq := Real.sq_sqrt (normSq3_nonneg (v - F))
    nlinarith [Real.sqrt_nonneg (normSq3 (v - F))]
  have hv_eq : v = F + (v - F) := by ext i; simp
  have hF_eq : F = v + -(v - F) := by ext i; simp
  have hv_le : Real.sqrt (normSq3 v) ≤ Real.sqrt (normSq3 F) + Real.sqrt (normSq3 (v - F)) := by
    conv_lhs => rw [hv_eq]
    exact sqrt_normSq3_add_le F (v - F)
  have hF_le : Real.sqrt (normSq3 F) ≤ Real.sqrt (normSq3 v) + Real.sqrt (normSq3 (v - F)) := by
    conv_lhs => rw [hF_eq]
    have h := sqrt_normSq3_add_le v (-(v - F))
    rwa [normSq3_neg] at h
  have hsqv : Real.sqrt (normSq3 v) ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)
  have hsqF : Real.sqrt (normSq3 F) ^ 2 = normSq3 F := Real.sq_sqrt (normSq3_nonneg F)
  have hsqd : Real.sqrt (normSq3 (v - F)) ^ 2 = normSq3 (v - F) :=
    Real.sq_sqrt (normSq3_nonneg (v - F))
  have hv_sq_le : normSq3 v ≤ 2 * normSq3 F + 2 * normSq3 (v - F) := by
    nlinarith [sq_nonneg (Real.sqrt (normSq3 F) - Real.sqrt (normSq3 (v - F))),
      Real.sqrt_nonneg (normSq3 v)]
  have hF_sq_le : normSq3 F ≤ 2 * normSq3 v + 2 * normSq3 (v - F) := by
    nlinarith [sq_nonneg (Real.sqrt (normSq3 v) - Real.sqrt (normSq3 (v - F))),
      Real.sqrt_nonneg (normSq3 F)]
  have hv_norm : vec3NormSq U = normSq3 v := rfl
  constructor
  · linarith [hsw.1]
  · linarith [hsw.2]

-- ============================================================================
-- Section 3: Exact `O(g²)` Weak-Coupling Scaling & RG-Scale `O(g_k⁴)` Summability
-- ============================================================================

/-- Rescaled linearized lattice field strength `(1 / g) • linCurv u₁ u₂ u₃ u₄`. -/
def linCurvRescaled (g : ℝ) (u₁ u₂ u₃ u₄ : SU2) : Fin 3 → ℝ :=
  (1 / g) • linCurv u₁ u₂ u₃ u₄

lemma normSq3_linCurvRescaled (g : ℝ) (u₁ u₂ u₃ u₄ : SU2) :
    normSq3 (linCurvRescaled g u₁ u₂ u₃ u₄) =
      (1 / g ^ 2) * normSq3 (linCurv u₁ u₂ u₃ u₄) := by
  unfold linCurvRescaled
  rw [normSq3_smul, one_div, inv_pow, one_div]

/-- **Exact `O(g²)` Weak-Coupling Scaling of the Physical `SU(2)` Wilson Plaquette Action:**
    Setting `β = 4 / g²` and `r = c * g` (`0 < g`, `0 ≤ c`, `c * g ≤ 1 / 4`), the rescaled
    Wilson plaquette action `(4 / g²) * (1 - halfTr (plaq4 u₁ u₂ u₃ u₄))` satisfies:
    - Lower bound: `normSq3 (linCurvRescaled g ...) - 288 * c ^ 4 * g ^ 2 ≤ (4 / g²) * (1 - halfTr U_p)`
    - Upper bound: `(4 / g²) * (1 - halfTr U_p) ≤ 8 * normSq3 (linCurvRescaled g ...) + 1152 * c ^ 4 * g ^ 2`.
    In particular, the non-Abelian commutator remainder scales strictly as `O(g²)`. -/
theorem su2_wilson_action_weak_coupling_coercivity {u₁ u₂ u₃ u₄ : SU2} {g c : ℝ}
    (hg : 0 < g) (hc : 0 ≤ c) (hcg : c * g ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ (c * g) ^ 2) (hr2 : vec3NormSq u₂ ≤ (c * g) ^ 2)
    (hr3 : vec3NormSq u₃ ≤ (c * g) ^ 2) (hr4 : vec3NormSq u₄ ≤ (c * g) ^ 2) :
    normSq3 (linCurvRescaled g u₁ u₂ u₃ u₄) - 288 * c ^ 4 * g ^ 2 ≤
        (4 / g ^ 2) * (1 - halfTr (plaq4 u₁ u₂ u₃ u₄)) ∧
      (4 / g ^ 2) * (1 - halfTr (plaq4 u₁ u₂ u₃ u₄)) ≤
        8 * normSq3 (linCurvRescaled g u₁ u₂ u₃ u₄) + 1152 * c ^ 4 * g ^ 2 := by
  have hcoerc := su2_plaq_quadratic_coercivity (mul_nonneg hc (le_of_lt hg)) hcg
    h1 h2 h3 h4 hr1 hr2 hr3 hr4
  have hbeta_pos : 0 < 4 / g ^ 2 := by positivity
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have hlo := mul_le_mul_of_nonneg_left hcoerc.1 (le_of_lt hbeta_pos)
  have hhi := mul_le_mul_of_nonneg_left hcoerc.2 (le_of_lt hbeta_pos)
  rw [normSq3_linCurvRescaled]
  constructor
  · have heq : (4 / g ^ 2) * ((1 / 4) * normSq3 (linCurv u₁ u₂ u₃ u₄) - 72 * (c * g) ^ 4) =
        (1 / g ^ 2) * normSq3 (linCurv u₁ u₂ u₃ u₄) - 288 * c ^ 4 * g ^ 2 := by
      field_simp [hg_ne]
      ring
    linarith
  · have heq : (4 / g ^ 2) * (2 * normSq3 (linCurv u₁ u₂ u₃ u₄) + 288 * (c * g) ^ 4) =
        8 * ((1 / g ^ 2) * normSq3 (linCurv u₁ u₂ u₃ u₄)) + 1152 * c ^ 4 * g ^ 2 := by
      field_simp [hg_ne]
      ring
    linarith

/-- **Eventual Small-Field Threshold Along the 4D `SU(2)` 1-Loop RG Trajectory:**
    Because `g_k² = gSq (ymBeta0 2) g₀Sq k → 0` (asymptotic freedom), for any fixed `c ≥ 0`
    there exists a UV scale `k₀` such that `c * √(g_k²) ≤ 1 / 4` for all `k ≥ k₀`. -/
theorem eventually_small_field_threshold_rg {g₀Sq c : ℝ} (hg₀ : 0 < g₀Sq) (hc : 0 ≤ c) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      c * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) ≤ 1 / 4 := by
  by_cases hc0 : c = 0
  · refine ⟨0, fun k _ => ?_⟩
    simp [hc0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hlim := gSq_tendsto_zero ymBeta0_two_pos hg₀
    have hpos : (0 : ℝ) < (1 / (4 * c)) ^ 2 := by positivity
    have hev : ∀ᶠ k in atTop, gSq (ymBeta0 2) g₀Sq k < (1 / (4 * c)) ^ 2 :=
      hlim.eventually (gt_mem_nhds hpos)
    rcases eventually_atTop.mp hev with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k hk => ?_⟩
    have hlt := le_of_lt (hk₀ k hk)
    have hsqrt : Real.sqrt (gSq (ymBeta0 2) g₀Sq k) ≤ 1 / (4 * c) := by
      calc
        Real.sqrt (gSq (ymBeta0 2) g₀Sq k)
            ≤ Real.sqrt ((1 / (4 * c)) ^ 2) := Real.sqrt_le_sqrt hlt
        _ = 1 / (4 * c) := Real.sqrt_sq (by positivity)
    calc
      c * Real.sqrt (gSq (ymBeta0 2) g₀Sq k)
          ≤ c * (1 / (4 * c)) := mul_le_mul_of_nonneg_left hsqrt hc
      _ = 1 / 4 := by field_simp [ne_of_gt hc_pos]

/-- **RG-Scale Weak-Coupling Coercivity:**
    Instantiation of `su2_wilson_action_weak_coupling_coercivity` at dyadic scale `k` with
    running coupling `g_k = √(gSq (ymBeta0 2) g₀Sq k)` and `β_k = 4 / g_k²`. -/
theorem su2_wilson_action_rg_scale_coercivity {u₁ u₂ u₃ u₄ : SU2} {g₀Sq c : ℝ} {k : ℕ}
    (hg₀ : 0 < g₀Sq) (hc : 0 ≤ c)
    (hcg : c * Real.sqrt (gSq (ymBeta0 2) g₀Sq k) ≤ 1 / 4)
    (h1 : 0 ≤ halfTr u₁) (h2 : 0 ≤ halfTr u₂)
    (h3 : 0 ≤ halfTr u₃) (h4 : 0 ≤ halfTr u₄)
    (hr1 : vec3NormSq u₁ ≤ c ^ 2 * gSq (ymBeta0 2) g₀Sq k)
    (hr2 : vec3NormSq u₂ ≤ c ^ 2 * gSq (ymBeta0 2) g₀Sq k)
    (hr3 : vec3NormSq u₃ ≤ c ^ 2 * gSq (ymBeta0 2) g₀Sq k)
    (hr4 : vec3NormSq u₄ ≤ c ^ 2 * gSq (ymBeta0 2) g₀Sq k) :
    normSq3 (linCurvRescaled (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) u₁ u₂ u₃ u₄) -
        288 * c ^ 4 * gSq (ymBeta0 2) g₀Sq k ≤
      (4 / gSq (ymBeta0 2) g₀Sq k) * (1 - halfTr (plaq4 u₁ u₂ u₃ u₄)) ∧
    (4 / gSq (ymBeta0 2) g₀Sq k) * (1 - halfTr (plaq4 u₁ u₂ u₃ u₄)) ≤
      8 * normSq3 (linCurvRescaled (Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) u₁ u₂ u₃ u₄) +
        1152 * c ^ 4 * gSq (ymBeta0 2) g₀Sq k := by
  have hgSq_pos : 0 < gSq (ymBeta0 2) g₀Sq k := gSq_pos ymBeta0_two_pos hg₀ k
  have hg_pos : 0 < Real.sqrt (gSq (ymBeta0 2) g₀Sq k) := Real.sqrt_pos.mpr hgSq_pos
  have hsq : Real.sqrt (gSq (ymBeta0 2) g₀Sq k) ^ 2 = gSq (ymBeta0 2) g₀Sq k :=
    Real.sq_sqrt (le_of_lt hgSq_pos)
  have hmul_sq : (c * Real.sqrt (gSq (ymBeta0 2) g₀Sq k)) ^ 2 =
      c ^ 2 * gSq (ymBeta0 2) g₀Sq k := by
    rw [mul_pow, hsq]
  have h := su2_wilson_action_weak_coupling_coercivity hg_pos hc hcg h1 h2 h3 h4
    (by rwa [hmul_sq]) (by rwa [hmul_sq]) (by rwa [hmul_sq]) (by rwa [hmul_sq])
  simpa [hsq] using h

/-- **Multiscale Summability of the Non-Abelian `O(g_k⁴)` Quartic Plaquette Error:**
    Across all dyadic 4D `SU(2)` RG scales `k : ℕ`, the quartic non-Abelian error
    `(288 * c ^ 4) * (g_k²)²` is summable. -/
theorem summable_su2_nonabelian_quartic_err {g₀Sq : ℝ} (hg₀ : 0 < g₀Sq) (c : ℝ) :
    Summable (fun k : ℕ => (288 * c ^ 4) * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
  (summable_gSq_sq ymBeta0_two_pos hg₀).mul_left (288 * c ^ 4)

/-- **Multiscale Summability of the Upper-Bound Non-Abelian `O(g_k⁴)` Quartic Error:**
    Across all dyadic 4D `SU(2)` RG scales `k : ℕ`, `(1152 * c ^ 4) * (g_k²)²` is summable. -/
theorem summable_su2_nonabelian_quartic_err_upper {g₀Sq : ℝ} (hg₀ : 0 < g₀Sq) (c : ℝ) :
    Summable (fun k : ℕ => (1152 * c ^ 4) * (gSq (ymBeta0 2) g₀Sq k) ^ 2) :=
  (summable_gSq_sq ymBeta0_two_pos hg₀).mul_left (1152 * c ^ 4)

end

end MathIR.YM.SU2WeakCouplingCoercivity
