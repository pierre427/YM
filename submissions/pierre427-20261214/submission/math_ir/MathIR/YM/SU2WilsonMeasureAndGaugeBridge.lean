/-
  MathIR/YM/SU2WilsonMeasureAndGaugeBridge.lean
  ---------------------------------------------
  Exact Compact Group `SU(2) ≅ S³`, Finite-Volume `SU(2)` Wilson Lattice Gauge
  Measure `μ_{β,Λ}`, Local Gauge Invariance, Single-Link Conditional Staple
  Factorization, and Free-Energy Convexity (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A & C):
  Establishes the actual finite-volume `SU(2)` Wilson lattice gauge measure
  directly in Lean/Mathlib without substituting `Q8`, independent staples, or
  synthetic moment functionals:

  1. **Exact Compact Group `SU(2) ≅ S³` and `M₂(ℂ)` Unitary Representation:**
     - `SU2` defined as unit quaternions `{a0 a1 a2 a3 : ℝ, norm_sq : a0² + a1² + a2² + a3² = 1}`
       with group multiplication `mul`, identity `one`, inverse `inv`, and half-trace `halfTr q := q.a0`.
     - Exact `2 × 2` complex matrix representation `toMat2 : SU2 → Matrix (Fin 2) (Fin 2) ℂ`
       sending `(a0, a1, a2, a3)` to `[[a0 + i a3, a2 + i a1], [-a2 + i a1, a0 - i a3]]`.
     - Proved: `toMat2_unitary` (`(toMat2 q)ᴴ * toMat2 q = 1`), `toMat2_det_one`
       (`Matrix.det (toMat2 q) = 1`), `toMat2_mul` (`toMat2 (mul p q) = toMat2 p * toMat2 q`),
       `toMat2_halfTr` (`((Matrix.trace (toMat2 q)).re) / 2 = halfTr q`), exact conjugation
       invariance `halfTr_conj`, Euclidean inner-product identity `halfTr_mul_inv`, and
       `|halfTr u| ≤ 1`.
  2. **Actual Finite-Volume `SU(2)` Wilson Lattice Gauge Measure `μ_{β,Λ}`:**
     - Finite oriented lattice (`FiniteLattice`, `OrientedLink`, closed 4-link plaquettes `Plaq`),
       plaquette holonomy `plaqHolonomy`, and Wilson action `wilsonAction P U = ∑ p ∈ P, halfTr (plaqHolonomy U p)`.
     - Exact local gauge invariance: `plaqHolonomy_gaugeTransform` and `wilsonAction_gaugeTransform`.
     - Given any base product probability measure `μ₀ : Measure (L → SU2)`, defines the Boltzmann
       weight `wilsonWeight β P U = exp(β * wilsonAction P U)`, partition function `wilsonZ μ₀ β P`,
       and normalized Wilson probability measure `wilsonMeasure μ₀ β P`.
     - Proved: `wilsonWeight_pos_and_bounded`, `wilsonZ_pos`, `wilsonZ_le`,
       `isProbabilityMeasure_wilsonMeasure`, `wilsonExpect_one`, and
       `|wilsonExpect μ₀ β P (fun U => halfTr (plaqHolonomy U p))| ≤ 1`.
  3. **Exact Single-Link Conditional Staple Factorization & Free-Energy Convexity:**
     - For any disjoint split `P = P_inc ∪ P_rest` where each `p ∈ P_inc` traverses link `l0` once,
       proves exact additive action splitting (`wilsonAction_staple_split`), multiplicative Boltzmann
       factorization (`wilsonWeight_staple_factorization`), and independence of `stapleSum` from `U l0`.
     - Connects the single-link staple exponent directly to `ContinuousS3IntegralBridge.s3Weight`:
       for any staple vector `H : Fin 4 → ℝ` with Euclidean norm `r > 0` and unit direction
       `H_hat = r⁻¹ • H`, `|inner4 u H_hat| ≤ 1` and
       `exp(β * inner4 u H) * √(1 - (inner4 u H_hat)²) = s3Weight (β * r) (inner4 u H_hat)`.
     - Proves exact Wilson action variance nonnegativity (`wilsonExpect_action_variance_nonneg`),
       positivity of average Wilson action for `β ≥ 0` under zero-mean base measure
       (`wilsonExpect_action_nonneg_of_zero_mean`), and exact midpoint log-convexity of the
       Wilson partition function (`wilsonZ_midpoint_sq_le`, `log_wilsonZ_midpoint_le`).

  `what_it_does_not_establish`:
  - Does not construct the normalized Haar measure on `SU(2) ≅ S³` itself or prove the Weyl
    integration formula reducing the product Haar integral over `L → SU2` to the `1D` `s3Weight`
    interval integral; it takes an arbitrary base probability measure `μ₀ : Measure (L → SU2)`.
  - Does not establish reflection positivity, uniform-in-volume decay of connected correlations,
    or the continuum limit of 4D `SU(2)` Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge

set_option maxHeartbeats 400000

open scoped BigOperators Matrix
open MeasureTheory
open MathIR.YM.ContinuousS3IntegralBridge

namespace MathIR.YM.SU2WilsonMeasureAndGauge

-- ============================================================================
-- Section 1: Exact Compact Group `SU(2) ≅ S³` and `M₂(ℂ)` Unitary Representation
-- ============================================================================

/-- Unit-quaternion realization of the compact Lie group `SU(2) ≅ S³`. -/
@[ext]
structure SU2 where
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  norm_sq : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1

namespace SU2

/-- Embedding `SU2 → (Fin 4 → ℝ)` sending `(a0, a1, a2, a3)` to the unit sphere `S³ ⊂ ℝ⁴`. -/
def toVec4 (q : SU2) : Fin 4 → ℝ := ![q.a0, q.a1, q.a2, q.a3]

/-- Induced Borel measurable space on `SU2` from the embedding into `Fin 4 → ℝ`. -/
instance : MeasurableSpace SU2 := MeasurableSpace.comap toVec4 inferInstance

lemma measurable_toVec4 : Measurable toVec4 :=
  measurable_iff_comap_le.mpr le_rfl

lemma measurable_a0 : Measurable SU2.a0 :=
  (measurable_pi_apply (0 : Fin 4)).comp measurable_toVec4

lemma measurable_a1 : Measurable SU2.a1 :=
  (measurable_pi_apply (1 : Fin 4)).comp measurable_toVec4

lemma measurable_a2 : Measurable SU2.a2 :=
  (measurable_pi_apply (2 : Fin 4)).comp measurable_toVec4

lemma measurable_a3 : Measurable SU2.a3 :=
  (measurable_pi_apply (3 : Fin 4)).comp measurable_toVec4

/-- Group identity `1 ∈ SU(2)`. -/
def one : SU2 := ⟨1, 0, 0, 0, by norm_num⟩

/-- Group inverse (quaternion conjugate) `q⁻¹ ∈ SU(2)`. -/
def inv (q : SU2) : SU2 :=
  ⟨q.a0, -q.a1, -q.a2, -q.a3, by
    have h := q.norm_sq
    linarith [neg_sq q.a1, neg_sq q.a2, neg_sq q.a3]⟩

/-- Group multiplication on `SU(2)` matching `M(p) * M(q)` under `toMat2`. -/
def mul (p q : SU2) : SU2 :=
  ⟨p.a0 * q.a0 - p.a1 * q.a1 - p.a2 * q.a2 - p.a3 * q.a3,
   p.a0 * q.a1 + p.a1 * q.a0 - p.a2 * q.a3 + p.a3 * q.a2,
   p.a0 * q.a2 + p.a2 * q.a0 - p.a3 * q.a1 + p.a1 * q.a3,
   p.a0 * q.a3 + p.a3 * q.a0 - p.a1 * q.a2 + p.a2 * q.a1,
   by
     have hp := p.norm_sq
     have hq := q.norm_sq
     have heuler :
         (p.a0 * q.a0 - p.a1 * q.a1 - p.a2 * q.a2 - p.a3 * q.a3) ^ 2 +
         (p.a0 * q.a1 + p.a1 * q.a0 - p.a2 * q.a3 + p.a3 * q.a2) ^ 2 +
         (p.a0 * q.a2 + p.a2 * q.a0 - p.a3 * q.a1 + p.a1 * q.a3) ^ 2 +
         (p.a0 * q.a3 + p.a3 * q.a0 - p.a1 * q.a2 + p.a2 * q.a1) ^ 2 =
         (p.a0 ^ 2 + p.a1 ^ 2 + p.a2 ^ 2 + p.a3 ^ 2) *
         (q.a0 ^ 2 + q.a1 ^ 2 + q.a2 ^ 2 + q.a3 ^ 2) := by ring
     rw [heuler, hp, hq, one_mul]⟩

/-- Half-trace `halfTr q = (1/2) Re Tr(toMat2 q) = q.a0`. -/
def halfTr (q : SU2) : ℝ := q.a0

/-- Euclidean inner product on `ℝ⁴` between `u ∈ SU(2) ⊂ ℝ⁴` and `H : Fin 4 → ℝ`. -/
def inner4 (u : SU2) (H : Fin 4 → ℝ) : ℝ :=
  u.a0 * H 0 + u.a1 * H 1 + u.a2 * H 2 + u.a3 * H 3

theorem mul_assoc (p q r : SU2) : mul (mul p q) r = mul p (mul q r) := by
  ext <;> simp [mul] <;> ring

theorem one_mul (q : SU2) : mul one q = q := by
  ext <;> simp [mul, one]

theorem mul_one (q : SU2) : mul q one = q := by
  ext <;> simp [mul, one]

theorem inv_mul_cancel (q : SU2) : mul (inv q) q = one := by
  ext
  · simp only [mul, inv, one]
    linear_combination q.norm_sq
  · simp [mul, inv, one]; ring
  · simp [mul, inv, one]; ring
  · simp [mul, inv, one]; ring

theorem mul_inv_cancel (q : SU2) : mul q (inv q) = one := by
  ext
  · simp only [mul, inv, one]
    linear_combination q.norm_sq
  · simp [mul, inv, one]; ring
  · simp [mul, inv, one]; ring
  · simp [mul, inv, one]; ring

theorem inv_inv (q : SU2) : inv (inv q) = q := by
  ext <;> simp [inv]

theorem inv_mul_rev (p q : SU2) : inv (mul p q) = mul (inv q) (inv p) := by
  ext <;> simp [mul, inv] <;> ring

lemma measurable_inv : Measurable inv := by
  have hcomp : toVec4 ∘ inv = fun q => ![q.a0, -q.a1, -q.a2, -q.a3] := by
    funext q; simp [toVec4, inv]
  have hmeas : Measurable (toVec4 ∘ inv) := by
    rw [hcomp]
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact measurable_a0
    · exact measurable_a1.neg
    · exact measurable_a2.neg
    · exact measurable_a3.neg
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap inv (MeasurableSpace.comap toVec4 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hmeas

lemma measurable_mul : Measurable (fun p : SU2 × SU2 => mul p.1 p.2) := by
  have hcomp : toVec4 ∘ (fun p : SU2 × SU2 => mul p.1 p.2) = fun p =>
      ![p.1.a0 * p.2.a0 - p.1.a1 * p.2.a1 - p.1.a2 * p.2.a2 - p.1.a3 * p.2.a3,
        p.1.a0 * p.2.a1 + p.1.a1 * p.2.a0 - p.1.a2 * p.2.a3 + p.1.a3 * p.2.a2,
        p.1.a0 * p.2.a2 + p.1.a2 * p.2.a0 - p.1.a3 * p.2.a1 + p.1.a1 * p.2.a3,
        p.1.a0 * p.2.a3 + p.1.a3 * p.2.a0 - p.1.a1 * p.2.a2 + p.1.a2 * p.2.a1] := by
    funext p; simp [toVec4, mul]
  have ha0₁ : Measurable (fun p : SU2 × SU2 => p.1.a0) := measurable_a0.comp measurable_fst
  have ha1₁ : Measurable (fun p : SU2 × SU2 => p.1.a1) := measurable_a1.comp measurable_fst
  have ha2₁ : Measurable (fun p : SU2 × SU2 => p.1.a2) := measurable_a2.comp measurable_fst
  have ha3₁ : Measurable (fun p : SU2 × SU2 => p.1.a3) := measurable_a3.comp measurable_fst
  have ha0₂ : Measurable (fun p : SU2 × SU2 => p.2.a0) := measurable_a0.comp measurable_snd
  have ha1₂ : Measurable (fun p : SU2 × SU2 => p.2.a1) := measurable_a1.comp measurable_snd
  have ha2₂ : Measurable (fun p : SU2 × SU2 => p.2.a2) := measurable_a2.comp measurable_snd
  have ha3₂ : Measurable (fun p : SU2 × SU2 => p.2.a3) := measurable_a3.comp measurable_snd
  have hmeas : Measurable (toVec4 ∘ (fun p : SU2 × SU2 => mul p.1 p.2)) := by
    rw [hcomp]
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact (((ha0₁.mul ha0₂).sub (ha1₁.mul ha1₂)).sub (ha2₁.mul ha2₂)).sub (ha3₁.mul ha3₂)
    · exact (((ha0₁.mul ha1₂).add (ha1₁.mul ha0₂)).sub (ha2₁.mul ha3₂)).add (ha3₁.mul ha2₂)
    · exact (((ha0₁.mul ha2₂).add (ha2₁.mul ha0₂)).sub (ha3₁.mul ha1₂)).add (ha1₁.mul ha3₂)
    · exact (((ha0₁.mul ha3₂).add (ha3₁.mul ha0₂)).sub (ha1₁.mul ha2₂)).add (ha2₁.mul ha1₂)
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun p : SU2 × SU2 => mul p.1 p.2)
    (MeasurableSpace.comap toVec4 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hmeas

lemma measurable_halfTr : Measurable halfTr := measurable_a0

/-- Exact `2 × 2` complex matrix representation of `SU(2)`:
    `toMat2 (a0, a1, a2, a3) = [[a0 + i a3, a2 + i a1], [-a2 + i a1, a0 - i a3]]`. -/
def toMat2 (q : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.a0 : ℂ) + Complex.I * (q.a3 : ℂ), (q.a2 : ℂ) + Complex.I * (q.a1 : ℂ);
     -(q.a2 : ℂ) + Complex.I * (q.a1 : ℂ), (q.a0 : ℂ) - Complex.I * (q.a3 : ℂ)]

/-- Exact unitarity: `(toMat2 q)ᴴ * toMat2 q = 1`. -/
theorem toMat2_unitary (q : SU2) : (toMat2 q)ᴴ * toMat2 q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [toMat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    linarith [q.norm_sq]

/-- Exact special-unitary determinant: `Matrix.det (toMat2 q) = 1`. -/
theorem toMat2_det_one (q : SU2) : Matrix.det (toMat2 q) = 1 := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [toMat2]
  · linear_combination q.norm_sq
  · ring

/-- Exact group homomorphism: `toMat2 (mul p q) = toMat2 p * toMat2 q`. -/
theorem toMat2_mul (p q : SU2) : toMat2 (mul p q) = toMat2 p * toMat2 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [toMat2, mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Exact half-trace identification: `((Matrix.trace (toMat2 q)).re) / 2 = halfTr q`. -/
theorem toMat2_halfTr (q : SU2) : ((Matrix.trace (toMat2 q)).re) / 2 = halfTr q := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, toMat2, halfTr]

/-- Cyclic commutativity of `halfTr`: `halfTr (mul u v) = halfTr (mul v u)`. -/
theorem halfTr_mul_comm (u v : SU2) : halfTr (mul u v) = halfTr (mul v u) := by
  simp [halfTr, mul]; ring

/-- Inversion invariance of `halfTr`: `halfTr (inv u) = halfTr u`. -/
theorem halfTr_inv (u : SU2) : halfTr (inv u) = halfTr u := rfl

/-- Exact conjugation invariance of `halfTr`: `halfTr (mul (mul g u) (inv g)) = halfTr u`. -/
theorem halfTr_conj (g u : SU2) : halfTr (mul (mul g u) (inv g)) = halfTr u := by
  rw [halfTr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact Euclidean inner-product identity on `ℝ⁴`:
    `halfTr (mul u (inv v)) = u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3`. -/
theorem halfTr_mul_inv (u v : SU2) :
    halfTr (mul u (inv v)) = u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3 := by
  simp [halfTr, mul, inv]

/-- Equivalent inner4 form of `halfTr (mul u (inv v))`. -/
theorem halfTr_mul_inv_eq_inner4 (u v : SU2) :
    halfTr (mul u (inv v)) = inner4 u (toVec4 v) := by
  simp [halfTr_mul_inv, inner4, toVec4]

/-- `halfTr (mul u w) = inner4 u (toVec4 (inv w))`. -/
theorem halfTr_mul_eq_inner4_inv (u w : SU2) :
    halfTr (mul u w) = inner4 u (toVec4 (inv w)) := by
  conv_lhs => rw [← inv_inv w]
  exact halfTr_mul_inv_eq_inner4 u (inv w)

/-- `halfTr (mul (inv u) w) = inner4 u (toVec4 w)`. -/
theorem halfTr_inv_mul_eq_inner4 (u w : SU2) :
    halfTr (mul (inv u) w) = inner4 u (toVec4 w) := by
  rw [← halfTr_inv, inv_mul_rev, inv_inv, halfTr_mul_comm, halfTr_mul_inv_eq_inner4]

/-- Uniform bound `|halfTr u| ≤ 1` for every `u ∈ SU(2)`. -/
theorem abs_halfTr_le_one (u : SU2) : |halfTr u| ≤ 1 := by
  have hsq : (halfTr u) ^ 2 ≤ 1 := by
    have h := u.norm_sq
    unfold halfTr
    nlinarith [sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end SU2

-- ============================================================================
-- Section 2: Actual Finite-Volume `SU(2)` Wilson Lattice Gauge Measure `μ_{β,Λ}`
-- ============================================================================

/-- An oriented lattice link: `dir = true` traverses `src → dst`, `dir = false` traverses `dst → src`. -/
structure OrientedLink {V L : Type*} (src dst : L → V) where
  link : L
  dir : Bool

namespace OrientedLink

variable {V L : Type*} {src dst : L → V}

/-- Starting vertex of an oriented link. -/
def startV (e : OrientedLink src dst) : V :=
  if e.dir then src e.link else dst e.link

/-- Ending vertex of an oriented link. -/
def endV (e : OrientedLink src dst) : V :=
  if e.dir then dst e.link else src e.link

/-- Group element assigned to an oriented link under gauge field `U : L → SU2`. -/
def eval (U : L → SU2) (e : OrientedLink src dst) : SU2 :=
  if e.dir then U e.link else SU2.inv (U e.link)

lemma measurable_eval (e : OrientedLink src dst) :
    Measurable (fun U : L → SU2 => e.eval U) := by
  unfold eval
  cases e.dir
  · exact SU2.measurable_inv.comp (measurable_pi_apply e.link)
  · exact measurable_pi_apply e.link

end OrientedLink

/-- A closed oriented 4-link plaquette on `(V, L, src, dst)`. -/
structure Plaq {V L : Type*} (src dst : L → V) where
  e1 : OrientedLink src dst
  e2 : OrientedLink src dst
  e3 : OrientedLink src dst
  e4 : OrientedLink src dst
  h12 : e1.endV = e2.startV
  h23 : e2.endV = e3.startV
  h34 : e3.endV = e4.startV
  h41 : e4.endV = e1.startV

/-- Base vertex of a plaquette `p`. -/
def Plaq.base {V L : Type*} {src dst : L → V} (p : Plaq src dst) : V :=
  p.e1.startV

/-- A finite oriented lattice `(V, L, src, dst, plaqs)` for Wilson lattice gauge theory. -/
structure FiniteLattice where
  V : Type
  L : Type
  [fintypeV : Fintype V]
  [fintypeL : Fintype L]
  [decEqV : DecidableEq V]
  [decEqL : DecidableEq L]
  src : L → V
  dst : L → V
  plaqs : Finset (Plaq src dst)

section WilsonMeasure

variable {V L : Type*} {src dst : L → V}

/-- Ordered product of the four oriented link variables around plaquette `p`. -/
def plaqHolonomy (U : L → SU2) (p : Plaq src dst) : SU2 :=
  SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))

/-- Local `SU(2)` gauge transformation `U_l ↦ g(src l) U_l g(dst l)⁻¹`. -/
def gaugeTransform (src dst : L → V) (g : V → SU2) (U : L → SU2) (l : L) : SU2 :=
  SU2.mul (g (src l)) (SU2.mul (U l) (SU2.inv (g (dst l))))

/-- Exact covariance of an oriented link under local gauge transformation. -/
lemma eval_gaugeTransform (g : V → SU2) (U : L → SU2) (e : OrientedLink src dst) :
    e.eval (gaugeTransform src dst g U) =
      SU2.mul (g e.startV) (SU2.mul (e.eval U) (SU2.inv (g e.endV))) := by
  unfold OrientedLink.eval OrientedLink.startV OrientedLink.endV gaugeTransform
  cases e.dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [SU2.inv_mul_rev, SU2.inv_mul_rev, SU2.inv_inv, SU2.mul_assoc]
  · simp only [↓reduceIte]

/-- **Exact Local Gauge Covariance of Plaquette Holonomy:**
    `U_p(g · U) = g(base p) U_p(U) g(base p)⁻¹`. -/
theorem plaqHolonomy_gaugeTransform (g : V → SU2) (U : L → SU2) (p : Plaq src dst) :
    plaqHolonomy (gaugeTransform src dst g U) p =
      SU2.mul (g p.base) (SU2.mul (plaqHolonomy U p) (SU2.inv (g p.base))) := by
  unfold plaqHolonomy Plaq.base
  rw [eval_gaugeTransform, eval_gaugeTransform, eval_gaugeTransform, eval_gaugeTransform,
    p.h12, p.h23, p.h34, p.h41]
  simp only [SU2.mul_assoc]
  have hc1 : ∀ x : SU2,
      SU2.mul (SU2.inv (g p.e2.startV)) (SU2.mul (g p.e2.startV) x) = x := fun x => by
    rw [← SU2.mul_assoc, SU2.inv_mul_cancel, SU2.one_mul]
  have hc2 : ∀ x : SU2,
      SU2.mul (SU2.inv (g p.e3.startV)) (SU2.mul (g p.e3.startV) x) = x := fun x => by
    rw [← SU2.mul_assoc, SU2.inv_mul_cancel, SU2.one_mul]
  have hc3 : ∀ x : SU2,
      SU2.mul (SU2.inv (g p.e4.startV)) (SU2.mul (g p.e4.startV) x) = x := fun x => by
    rw [← SU2.mul_assoc, SU2.inv_mul_cancel, SU2.one_mul]
  rw [hc1, hc2, hc3]

/-- Exact local gauge invariance of the plaquette half-trace `halfTr (U_p)`. -/
theorem halfTr_plaqHolonomy_gaugeTransform (g : V → SU2) (U : L → SU2) (p : Plaq src dst) :
    SU2.halfTr (plaqHolonomy (gaugeTransform src dst g U) p) = SU2.halfTr (plaqHolonomy U p) := by
  rw [plaqHolonomy_gaugeTransform, ← SU2.mul_assoc, SU2.halfTr_conj]

/-- Finite-volume `SU(2)` Wilson action `S_P(U) = ∑_{p ∈ P} (1/2) Re Tr(U_p)`. -/
def wilsonAction (P : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  ∑ p ∈ P, SU2.halfTr (plaqHolonomy U p)

/-- **Exact Local Gauge Invariance of the Wilson Action:**
    `wilsonAction P (gaugeTransform src dst g U) = wilsonAction P U`. -/
theorem wilsonAction_gaugeTransform (g : V → SU2) (P : Finset (Plaq src dst)) (U : L → SU2) :
    wilsonAction P (gaugeTransform src dst g U) = wilsonAction P U := by
  unfold wilsonAction
  refine Finset.sum_congr rfl fun p _ => halfTr_plaqHolonomy_gaugeTransform g U p

/-- Measurability of `plaqHolonomy · p`. -/
lemma measurable_plaqHolonomy (p : Plaq src dst) :
    Measurable (fun U : L → SU2 => plaqHolonomy U p) := by
  unfold plaqHolonomy
  have h1 := p.e1.measurable_eval
  have h2 := p.e2.measurable_eval
  have h3 := p.e3.measurable_eval
  have h4 := p.e4.measurable_eval
  have h34 : Measurable (fun U => SU2.mul (p.e3.eval U) (p.e4.eval U)) :=
    SU2.measurable_mul.comp (h3.prodMk h4)
  have h234 : Measurable (fun U => SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))) :=
    SU2.measurable_mul.comp (h2.prodMk h34)
  exact SU2.measurable_mul.comp (h1.prodMk h234)

/-- Measurability of `wilsonAction P`. -/
lemma measurable_wilsonAction (P : Finset (Plaq src dst)) :
    Measurable (wilsonAction P) := by
  unfold wilsonAction
  exact Finset.measurable_sum P fun p _ => SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)

/-- Uniform bound `|wilsonAction P U| ≤ P.card`. -/
theorem abs_wilsonAction_le (P : Finset (Plaq src dst)) (U : L → SU2) :
    |wilsonAction P U| ≤ (P.card : ℝ) := by
  unfold wilsonAction
  calc
    |∑ p ∈ P, SU2.halfTr (plaqHolonomy U p)|
      ≤ ∑ p ∈ P, |SU2.halfTr (plaqHolonomy U p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p _ => SU2.abs_halfTr_le_one _
    _ = (P.card : ℝ) := by simp

/-- Wilson Boltzmann weight `w_{β,P}(U) = exp(β * S_P(U))`. -/
noncomputable def wilsonWeight (β : ℝ) (P : Finset (Plaq src dst)) (U : L → SU2) : ℝ :=
  Real.exp (β * wilsonAction P U)

lemma measurable_wilsonWeight (β : ℝ) (P : Finset (Plaq src dst)) :
    Measurable (wilsonWeight β P) := by
  unfold wilsonWeight
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_wilsonAction P))

/-- Strict positivity and uniform two-sided bounds on `wilsonWeight β P U`:
    `exp(-|β| * |P|) ≤ wilsonWeight β P U ≤ exp(|β| * |P|)`. -/
theorem wilsonWeight_pos_and_bounded (β : ℝ) (P : Finset (Plaq src dst)) (U : L → SU2) :
    Real.exp (-|β| * (P.card : ℝ)) ≤ wilsonWeight β P U ∧
      wilsonWeight β P U ≤ Real.exp (|β| * (P.card : ℝ)) := by
  have habs : |β * wilsonAction P U| ≤ |β| * (P.card : ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_wilsonAction_le P U) (abs_nonneg β)
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  unfold wilsonWeight
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr hhi

lemma wilsonWeight_pos (β : ℝ) (P : Finset (Plaq src dst)) (U : L → SU2) :
    0 < wilsonWeight β P U :=
  Real.exp_pos _

/-- Finite-volume Wilson partition function `Z_{β,P}(μ₀) = ∫ exp(β S_P(U)) dμ₀(U)`. -/
noncomputable def wilsonZ (μ₀ : Measure (L → SU2)) (β : ℝ) (P : Finset (Plaq src dst)) : ℝ :=
  ∫ U, wilsonWeight β P U ∂μ₀

lemma integrable_wilsonWeight (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    Integrable (wilsonWeight β P) μ₀ := by
  refine Integrable.of_bound (measurable_wilsonWeight β P).aestronglyMeasurable
    (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wilsonWeight_pos β P U)]
  exact (wilsonWeight_pos_and_bounded β P U).2

/-- Strict positivity of the finite-volume Wilson partition function: `0 < wilsonZ μ₀ β P`. -/
theorem wilsonZ_pos (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    0 < wilsonZ μ₀ β P := by
  have hlo : Real.exp (-|β| * (P.card : ℝ)) ≤ wilsonZ μ₀ β P := by
    unfold wilsonZ
    have hconst : ∫ _U, Real.exp (-|β| * (P.card : ℝ)) ∂μ₀ = Real.exp (-|β| * (P.card : ℝ)) := by
      simp
    rw [← hconst]
    exact integral_mono (integrable_const _) (integrable_wilsonWeight μ₀ β P)
      (fun U => (wilsonWeight_pos_and_bounded β P U).1)
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- Uniform upper bound on the finite-volume Wilson partition function:
    `wilsonZ μ₀ β P ≤ exp(|β| * |P|)`. -/
theorem wilsonZ_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    wilsonZ μ₀ β P ≤ Real.exp (|β| * (P.card : ℝ)) := by
  unfold wilsonZ
  have hconst : ∫ _U, Real.exp (|β| * (P.card : ℝ)) ∂μ₀ = Real.exp (|β| * (P.card : ℝ)) := by
    simp
  rw [← hconst]
  exact integral_mono (integrable_wilsonWeight μ₀ β P) (integrable_const _)
    (fun U => (wilsonWeight_pos_and_bounded β P U).2)

/-- **Normalized Finite-Volume `SU(2)` Wilson Lattice Gauge Measure `μ_{β,P}`:**
    `dμ_{β,P}(U) = Z_{β,P}⁻¹ exp(β S_P(U)) dμ₀(U)`. -/
noncomputable def wilsonMeasure (μ₀ : Measure (L → SU2)) (β : ℝ) (P : Finset (Plaq src dst)) :
    Measure (L → SU2) :=
  (ENNReal.ofReal (wilsonZ μ₀ β P))⁻¹ •
    μ₀.withDensity (fun U => ENNReal.ofReal (wilsonWeight β P U))

/-- `wilsonMeasure μ₀ β P` is a genuine probability measure on `L → SU2`. -/
theorem isProbabilityMeasure_wilsonMeasure (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    IsProbabilityMeasure (wilsonMeasure μ₀ β P) := by
  refine ⟨?_⟩
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ U, ENNReal.ofReal (wilsonWeight β P U) ∂μ₀ = ENNReal.ofReal (wilsonZ μ₀ β P) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_wilsonWeight μ₀ β P)
      (Filter.Eventually.of_forall fun U => (wilsonWeight_pos β P U).le)]
    rfl
  rw [hlint]
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Exact Wilson expectation `⟨f⟩_{β,P} = Z_{β,P}⁻¹ ∫ f(U) exp(β S_P(U)) dμ₀(U)`. -/
noncomputable def wilsonExpect (μ₀ : Measure (L → SU2)) (β : ℝ) (P : Finset (Plaq src dst))
    (f : (L → SU2) → ℝ) : ℝ :=
  (wilsonZ μ₀ β P)⁻¹ * ∫ U, f U * wilsonWeight β P U ∂μ₀

/-- Normalization of the Wilson expectation: `⟨1⟩_{β,P} = 1`. -/
theorem wilsonExpect_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    wilsonExpect μ₀ β P (fun _ => 1) = 1 := by
  unfold wilsonExpect
  simp only [one_mul]
  exact inv_mul_cancel₀ (wilsonZ_pos μ₀ β P).ne'

/-- Uniform plaquette expectation bound: `|⟨(1/2) Re Tr(U_p)⟩_{β,P}| ≤ 1`. -/
theorem abs_wilsonExpect_plaq_le_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (p : Plaq src dst) :
    |wilsonExpect μ₀ β P (fun U => SU2.halfTr (plaqHolonomy U p))| ≤ 1 := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hint_prod : Integrable (fun U => SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U) μ₀ := by
    have hmeas : Measurable (fun U => SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U) :=
      (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).mul (measurable_wilsonWeight β P)
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    calc
      |SU2.halfTr (plaqHolonomy U p)| * wilsonWeight β P U
        ≤ 1 * wilsonWeight β P U :=
          mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le
      _ = wilsonWeight β P U := one_mul _
      _ ≤ Real.exp (|β| * (P.card : ℝ)) := (wilsonWeight_pos_and_bounded β P U).2
  have habs_int :
      |∫ U, SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U ∂μ₀| ≤ wilsonZ μ₀ β P := by
    calc
      |∫ U, SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U ∂μ₀|
        ≤ ∫ U, |SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U| ∂μ₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ U, wilsonWeight β P U ∂μ₀ := by
          refine integral_mono hint_prod.abs (integrable_wilsonWeight μ₀ β P) fun U => ?_
          rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
          calc
            |SU2.halfTr (plaqHolonomy U p)| * wilsonWeight β P U
              ≤ 1 * wilsonWeight β P U :=
                mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le
            _ = wilsonWeight β P U := one_mul _
      _ = wilsonZ μ₀ β P := rfl
  unfold wilsonExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
  calc
    (wilsonZ μ₀ β P)⁻¹ * |∫ U, SU2.halfTr (plaqHolonomy U p) * wilsonWeight β P U ∂μ₀|
      ≤ (wilsonZ μ₀ β P)⁻¹ * wilsonZ μ₀ β P :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hZpos).le
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

-- ============================================================================
-- Section 3: Exact Single-Link Conditional Staple Factorization & Convexity
-- ============================================================================

/-- Predicate asserting that link `l0` occurs in exactly one of the four edges of plaquette `p`. -/
def PlaqContainsOnce (l0 : L) (p : Plaq src dst) : Prop :=
  (p.e1.link = l0 ∧ p.e2.link ≠ l0 ∧ p.e3.link ≠ l0 ∧ p.e4.link ≠ l0) ∨
  (p.e1.link ≠ l0 ∧ p.e2.link = l0 ∧ p.e3.link ≠ l0 ∧ p.e4.link ≠ l0) ∨
  (p.e1.link ≠ l0 ∧ p.e2.link ≠ l0 ∧ p.e3.link = l0 ∧ p.e4.link ≠ l0) ∨
  (p.e1.link ≠ l0 ∧ p.e2.link ≠ l0 ∧ p.e3.link ≠ l0 ∧ p.e4.link = l0)

/-- Predicate asserting that link `l0` does not occur in any edge of plaquette `p`. -/
def PlaqDisjointLink (l0 : L) (p : Plaq src dst) : Prop :=
  p.e1.link ≠ l0 ∧ p.e2.link ≠ l0 ∧ p.e3.link ≠ l0 ∧ p.e4.link ≠ l0

/-- Oriented single-plaquette staple vector in `ℝ⁴` dual to link `l0`:
    satisfies `halfTr (plaqHolonomy U p) = inner4 (U l0) (plaqStapleVec l0 U p)` whenever
    `PlaqContainsOnce l0 p`. -/
def plaqStapleVec [DecidableEq L] (l0 : L) (U : L → SU2) (p : Plaq src dst) : Fin 4 → ℝ :=
  if p.e1.link = l0 then
    let rest := SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    if p.e1.dir then SU2.toVec4 (SU2.inv rest) else SU2.toVec4 rest
  else if p.e2.link = l0 then
    let rest := SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U))
    if p.e2.dir then SU2.toVec4 (SU2.inv rest) else SU2.toVec4 rest
  else if p.e3.link = l0 then
    let rest := SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U))
    if p.e3.dir then SU2.toVec4 (SU2.inv rest) else SU2.toVec4 rest
  else if p.e4.link = l0 then
    let rest := SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))
    if p.e4.dir then SU2.toVec4 (SU2.inv rest) else SU2.toVec4 rest
  else 0

/-- Exact single-plaquette inner-product representation for any plaquette traversing `l0` once. -/
theorem halfTr_plaqHolonomy_eq_inner4 [DecidableEq L]
    (l0 : L) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p) :
    SU2.halfTr (plaqHolonomy U p) = SU2.inner4 (U l0) (plaqStapleVec l0 U p) := by
  unfold plaqHolonomy plaqStapleVec
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]
    unfold OrientedLink.eval
    rw [h1]
    cases p.e1.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact SU2.halfTr_inv_mul_eq_inner4 _ _
    · simp only [↓reduceIte]
      exact SU2.halfTr_mul_eq_inner4_inv _ _
  · simp only [h1, h2, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U)))) := by
      rw [SU2.halfTr_mul_comm]
      simp only [SU2.mul_assoc]
    rw [hcyc]
    unfold OrientedLink.eval
    rw [h2]
    cases p.e2.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact SU2.halfTr_inv_mul_eq_inner4 _ _
    · simp only [↓reduceIte]
      exact SU2.halfTr_mul_eq_inner4_inv _ _
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U)))) := by
      rw [← SU2.mul_assoc, SU2.halfTr_mul_comm]
      simp only [SU2.mul_assoc]
    rw [hcyc]
    unfold OrientedLink.eval
    rw [h3]
    cases p.e3.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact SU2.halfTr_inv_mul_eq_inner4 _ _
    · simp only [↓reduceIte]
      exact SU2.halfTr_mul_eq_inner4_inv _ _
  · simp only [h1, h2, h3, h4, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U)))) := by
      rw [← SU2.mul_assoc, ← SU2.mul_assoc, SU2.halfTr_mul_comm]
      simp only [SU2.mul_assoc]
    rw [hcyc]
    unfold OrientedLink.eval
    rw [h4]
    cases p.e4.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact SU2.halfTr_inv_mul_eq_inner4 _ _
    · simp only [↓reduceIte]
      exact SU2.halfTr_mul_eq_inner4_inv _ _

/-- Updating `U` at link `l0` does not change `e.eval U` when `e.link ≠ l0`. -/
lemma eval_update_of_ne [DecidableEq L]
    (l0 : L) (u' : SU2) (U : L → SU2) (e : OrientedLink src dst) (hne : e.link ≠ l0) :
    e.eval (Function.update U l0 u') = e.eval U := by
  unfold OrientedLink.eval
  rw [Function.update_of_ne hne]

/-- The single-plaquette staple vector is independent of the variable `U l0`. -/
theorem plaqStapleVec_update_eq [DecidableEq L]
    (l0 : L) (u' : SU2) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l0 p) :
    plaqStapleVec l0 (Function.update U l0 u') p = plaqStapleVec l0 U p := by
  unfold plaqStapleVec
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte, eval_update_of_ne l0 u' U _ h2,
      eval_update_of_ne l0 u' U _ h3, eval_update_of_ne l0 u' U _ h4]
  · simp only [h1, h2, ↓reduceIte, eval_update_of_ne l0 u' U _ h1,
      eval_update_of_ne l0 u' U _ h3, eval_update_of_ne l0 u' U _ h4]
  · simp only [h1, h2, h3, ↓reduceIte, eval_update_of_ne l0 u' U _ h1,
      eval_update_of_ne l0 u' U _ h2, eval_update_of_ne l0 u' U _ h4]
  · simp only [h1, h2, h3, h4, ↓reduceIte, eval_update_of_ne l0 u' U _ h1,
      eval_update_of_ne l0 u' U _ h2, eval_update_of_ne l0 u' U _ h3]

/-- Sum of staple vectors over all plaquettes `P_inc` incident to link `l0`. -/
def stapleSum [DecidableEq L] (l0 : L) (P_inc : Finset (Plaq src dst)) (U : L → SU2) : Fin 4 → ℝ :=
  fun i => ∑ p ∈ P_inc, plaqStapleVec l0 U p i

/-- The total staple vector `stapleSum l0 P_inc U` is independent of `U l0`. -/
theorem stapleSum_update_eq [DecidableEq L]
    (l0 : L) (u' : SU2) (P_inc : Finset (Plaq src dst)) (U : L → SU2)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l0 p) :
    stapleSum l0 P_inc (Function.update U l0 u') = stapleSum l0 P_inc U := by
  funext i
  unfold stapleSum
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [plaqStapleVec_update_eq l0 u' U p (hinc p hp)]

/-- The complementary action `wilsonAction P_rest U` is independent of `U l0` when no
    plaquette in `P_rest` contains `l0`. -/
theorem wilsonAction_update_eq_of_disjoint [DecidableEq L]
    (l0 : L) (u' : SU2) (P_rest : Finset (Plaq src dst)) (U : L → SU2)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l0 p) :
    wilsonAction P_rest (Function.update U l0 u') = wilsonAction P_rest U := by
  unfold wilsonAction plaqHolonomy
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases hrest p hp with ⟨h1, h2, h3, h4⟩
  rw [eval_update_of_ne l0 u' U _ h1, eval_update_of_ne l0 u' U _ h2,
      eval_update_of_ne l0 u' U _ h3, eval_update_of_ne l0 u' U _ h4]

/-- **Exact Single-Link Action Splitting:**
    For `P = P_inc ∪ P_rest` disjoint with each `p ∈ P_inc` containing `l0` once,
    `wilsonAction (P_inc ∪ P_rest) U = inner4 (U l0) (stapleSum l0 P_inc U) + wilsonAction P_rest U`. -/
theorem wilsonAction_staple_split [DecidableEq L] [DecidableEq (Plaq src dst)]
    (l0 : L) (P_inc P_rest : Finset (Plaq src dst)) (U : L → SU2)
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l0 p) :
    wilsonAction (P_inc ∪ P_rest) U =
      SU2.inner4 (U l0) (stapleSum l0 P_inc U) + wilsonAction P_rest U := by
  unfold wilsonAction
  rw [Finset.sum_union hdisj]
  congr 1
  have hsum :
      ∑ p ∈ P_inc, SU2.halfTr (plaqHolonomy U p) =
        ∑ p ∈ P_inc, SU2.inner4 (U l0) (plaqStapleVec l0 U p) :=
    Finset.sum_congr rfl fun p hp => halfTr_plaqHolonomy_eq_inner4 l0 U p (hinc p hp)
  rw [hsum]
  unfold SU2.inner4 stapleSum
  simp only [Finset.mul_sum, Finset.sum_add_distrib]

/-- **Exact Single-Link Conditional Boltzmann Weight Factorization:**
    `wilsonWeight β (P_inc ∪ P_rest) U = exp(β * inner4 (U l0) (stapleSum l0 P_inc U)) * wilsonWeight β P_rest U`. -/
theorem wilsonWeight_staple_factorization [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β : ℝ) (l0 : L) (P_inc P_rest : Finset (Plaq src dst)) (U : L → SU2)
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l0 p) :
    wilsonWeight β (P_inc ∪ P_rest) U =
      Real.exp (β * SU2.inner4 (U l0) (stapleSum l0 P_inc U)) * wilsonWeight β P_rest U := by
  unfold wilsonWeight
  rw [wilsonAction_staple_split l0 P_inc P_rest U hdisj hinc, mul_add, Real.exp_add]

-- ============================================================================
-- Section 3B: Direct Bridge from Lattice Staple Exponent to `s3Weight`
-- ============================================================================

/-- Euclidean `ℝ⁴` norm of a staple vector `H : Fin 4 → ℝ`. -/
noncomputable def vec4Norm (H : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (H i) ^ 2)

/-- Normalized unit staple direction `H_hat = r⁻¹ • H` for `r = vec4Norm H`. -/
noncomputable def unitVec4 (H : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (vec4Norm H)⁻¹ * H i

/-- Exact rescaling of the staple exponent `β * inner4 u H = (β * r) * inner4 u H_hat`
    whenever `0 < vec4Norm H`. -/
theorem beta_mul_inner4_eq_scaled (β : ℝ) (u : SU2) (H : Fin 4 → ℝ) (hr : 0 < vec4Norm H) :
    β * SU2.inner4 u H = (β * vec4Norm H) * SU2.inner4 u (unitVec4 H) := by
  unfold SU2.inner4 unitVec4
  have hne : vec4Norm H ≠ 0 := hr.ne'
  field_simp [hne]

/-- Cauchy–Schwarz bound on `S³ ⊂ ℝ⁴`: `|inner4 u (unitVec4 H)| ≤ 1` whenever `0 < vec4Norm H`. -/
theorem abs_inner4_unitVec4_le_one (u : SU2) (H : Fin 4 → ℝ) (hr : 0 < vec4Norm H) :
    |SU2.inner4 u (unitVec4 H)| ≤ 1 := by
  have hHsum_pos : 0 < ∑ i : Fin 4, (H i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : vec4Norm H = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hnorm_sq : (vec4Norm H) ^ 2 = ∑ i : Fin 4, (H i) ^ 2 :=
    Real.sq_sqrt hHsum_pos.le
  have hcs :
      (SU2.inner4 u H) ^ 2 ≤
        (u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) *
          (H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 + H 3 ^ 2) := by
    unfold SU2.inner4
    have hlagrange :
        (u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) *
          (H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 + H 3 ^ 2) -
        (u.a0 * H 0 + u.a1 * H 1 + u.a2 * H 2 + u.a3 * H 3) ^ 2 =
        (u.a0 * H 1 - u.a1 * H 0) ^ 2 + (u.a0 * H 2 - u.a2 * H 0) ^ 2 +
        (u.a0 * H 3 - u.a3 * H 0) ^ 2 + (u.a1 * H 2 - u.a2 * H 1) ^ 2 +
        (u.a1 * H 3 - u.a3 * H 1) ^ 2 + (u.a2 * H 3 - u.a3 * H 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u.a0 * H 1 - u.a1 * H 0),
               sq_nonneg (u.a0 * H 2 - u.a2 * H 0),
               sq_nonneg (u.a0 * H 3 - u.a3 * H 0),
               sq_nonneg (u.a1 * H 2 - u.a2 * H 1),
               sq_nonneg (u.a1 * H 3 - u.a3 * H 1),
               sq_nonneg (u.a2 * H 3 - u.a3 * H 2)]
  rw [u.norm_sq, one_mul] at hcs
  have hsum4 : ∑ i : Fin 4, (H i) ^ 2 = H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 + H 3 ^ 2 := by
    simp [Fin.sum_univ_four]
  rw [← hsum4, ← hnorm_sq] at hcs
  have hunit_sq : (SU2.inner4 u (unitVec4 H)) ^ 2 ≤ 1 := by
    have hrew : SU2.inner4 u (unitVec4 H) = (vec4Norm H)⁻¹ * SU2.inner4 u H := by
      unfold SU2.inner4 unitVec4; ring
    rw [hrew, mul_pow, inv_pow]
    have hr2_pos : 0 < (vec4Norm H) ^ 2 := sq_pos_of_pos hr
    rw [← div_eq_inv_mul, div_le_one hr2_pos]
    exact hcs
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Direct Staple-to-`s3Weight` Identification:**
    For any staple vector `H : Fin 4 → ℝ` with norm `r = vec4Norm H > 0` and unit direction
    `H_hat = unitVec4 H`, the single-link Wilson Boltzmann factor times the `S³` Jacobian
    `√(1 - ⟨u, H_hat⟩²)` is identically `ContinuousS3IntegralBridge.s3Weight (β * r) (inner4 u H_hat)`. -/
theorem exp_staple_mul_sqrt_eq_s3Weight
    (β : ℝ) (u : SU2) (H : Fin 4 → ℝ) (hr : 0 < vec4Norm H) :
    Real.exp (β * SU2.inner4 u H) * Real.sqrt (1 - (SU2.inner4 u (unitVec4 H)) ^ 2) =
      s3Weight (β * vec4Norm H) (SU2.inner4 u (unitVec4 H)) := by
  unfold s3Weight
  rw [beta_mul_inner4_eq_scaled β u H hr]

-- ============================================================================
-- Section 3C: Exact Wilson Variance Nonnegativity, Action Positivity & Convexity
-- ============================================================================

/-- **Exact Wilson Action Variance Nonnegativity:**
    `0 ≤ ⟨(S_P - ⟨S_P⟩_{β,P})²⟩_{β,P}` for every coupling `β : ℝ`. -/
theorem wilsonExpect_action_variance_nonneg (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) :
    0 ≤ wilsonExpect μ₀ β P
      (fun U => (wilsonAction P U - wilsonExpect μ₀ β P (wilsonAction P)) ^ 2) := by
  unfold wilsonExpect
  apply mul_nonneg (inv_pos.mpr (wilsonZ_pos μ₀ β P)).le
  exact integral_nonneg fun U => mul_nonneg (sq_nonneg _) (wilsonWeight_pos β P U).le

/-- Elementary pointwise inequality: `0 ≤ x * (exp (β * x) - 1)` for all `x : ℝ` and `0 ≤ β`. -/
lemma mul_exp_sub_one_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ x * (Real.exp (β * x) - 1) := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ hx)))
  · have hle : Real.exp (β * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hx)
    exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr hle)

/-- **Positivity of Average Wilson Action (`β ≥ 0`):**
    Under any base probability measure `μ₀` with zero-mean action (`∫ S_P dμ₀ = 0`,
    as holds for product Haar measure), `0 ≤ wilsonExpect μ₀ β P (wilsonAction P)` for all `β ≥ 0`. -/
theorem wilsonExpect_action_nonneg_of_zero_mean (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaq src dst))
    (hmean : ∫ U, wilsonAction P U ∂μ₀ = 0) :
    0 ≤ wilsonExpect μ₀ β P (wilsonAction P) := by
  have hint_S : Integrable (wilsonAction P) μ₀ := by
    refine Integrable.of_bound (measurable_wilsonAction P).aestronglyMeasurable
      (P.card : ℝ) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs]
    exact abs_wilsonAction_le P U
  have hint_SW : Integrable (fun U => wilsonAction P U * wilsonWeight β P U) μ₀ := by
    refine Integrable.of_bound
      ((measurable_wilsonAction P).mul (measurable_wilsonWeight β P)).aestronglyMeasurable
      ((P.card : ℝ) * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
    exact mul_le_mul (abs_wilsonAction_le P U) (wilsonWeight_pos_and_bounded β P U).2
      (wilsonWeight_pos β P U).le (Nat.cast_nonneg _)
  have hint_diff : Integrable (fun U => wilsonAction P U * (wilsonWeight β P U - 1)) μ₀ := by
    have hfun : (fun U => wilsonAction P U * (wilsonWeight β P U - 1)) =
        fun U => wilsonAction P U * wilsonWeight β P U - wilsonAction P U := by
      funext U; ring
    rw [hfun]
    exact hint_SW.sub hint_S
  have hshift :
      ∫ U, wilsonAction P U * wilsonWeight β P U ∂μ₀ =
        ∫ U, wilsonAction P U * (wilsonWeight β P U - 1) ∂μ₀ := by
    have hfun : (fun U => wilsonAction P U * (wilsonWeight β P U - 1)) =
        fun U => wilsonAction P U * wilsonWeight β P U - wilsonAction P U := by
      funext U; ring
    rw [hfun, integral_sub hint_SW hint_S, hmean, sub_zero]
  unfold wilsonExpect
  apply mul_nonneg (inv_pos.mpr (wilsonZ_pos μ₀ β P)).le
  rw [hshift]
  exact integral_nonneg fun U => mul_exp_sub_one_nonneg hβ (wilsonAction P U)

/-- **Exact Midpoint Cauchy–Schwarz Inequality for the Wilson Partition Function:**
    `Z((β₁ + β₂) / 2)² ≤ Z(β₁) * Z(β₂)` for all `β₁, β₂ : ℝ`. -/
theorem wilsonZ_midpoint_sq_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β₁ β₂ : ℝ) (P : Finset (Plaq src dst)) :
    (wilsonZ μ₀ ((β₁ + β₂) / 2) P) ^ 2 ≤ wilsonZ μ₀ β₁ P * wilsonZ μ₀ β₂ P := by
  let Z1 := wilsonZ μ₀ β₁ P
  let Z2 := wilsonZ μ₀ β₂ P
  let Zm := wilsonZ μ₀ ((β₁ + β₂) / 2) P
  have hZ1_pos : 0 < Z1 := wilsonZ_pos μ₀ β₁ P
  let t : ℝ := Zm / Z1
  have hquad_nonneg :
      0 ≤ ∫ U, (t * Real.exp (β₁ * wilsonAction P U / 2) -
        Real.exp (β₂ * wilsonAction P U / 2)) ^ 2 ∂μ₀ :=
    integral_nonneg fun _ => sq_nonneg _
  have hexpand : ∀ U,
      (t * Real.exp (β₁ * wilsonAction P U / 2) -
        Real.exp (β₂ * wilsonAction P U / 2)) ^ 2 =
      t ^ 2 * wilsonWeight β₁ P U -
        2 * t * wilsonWeight ((β₁ + β₂) / 2) P U +
        wilsonWeight β₂ P U := by
    intro U
    unfold wilsonWeight
    have h1 : Real.exp (β₁ * wilsonAction P U / 2) ^ 2 = Real.exp (β₁ * wilsonAction P U) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (β₂ * wilsonAction P U / 2) ^ 2 = Real.exp (β₂ * wilsonAction P U) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hm : Real.exp (β₁ * wilsonAction P U / 2) * Real.exp (β₂ * wilsonAction P U / 2) =
        Real.exp (((β₁ + β₂) / 2) * wilsonAction P U) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (t * Real.exp (β₁ * wilsonAction P U / 2) - Real.exp (β₂ * wilsonAction P U / 2)) ^ 2
        = t ^ 2 * Real.exp (β₁ * wilsonAction P U / 2) ^ 2 -
          2 * t * (Real.exp (β₁ * wilsonAction P U / 2) * Real.exp (β₂ * wilsonAction P U / 2)) +
          Real.exp (β₂ * wilsonAction P U / 2) ^ 2 := by ring
      _ = t ^ 2 * Real.exp (β₁ * wilsonAction P U) -
          2 * t * Real.exp (((β₁ + β₂) / 2) * wilsonAction P U) +
          Real.exp (β₂ * wilsonAction P U) := by rw [h1, hm, h2]
  simp_rw [hexpand] at hquad_nonneg
  have hi1 : Integrable (fun U => t ^ 2 * wilsonWeight β₁ P U) μ₀ :=
    (integrable_wilsonWeight μ₀ β₁ P).const_mul (t ^ 2)
  have him : Integrable (fun U => 2 * t * wilsonWeight ((β₁ + β₂) / 2) P U) μ₀ :=
    (integrable_wilsonWeight μ₀ ((β₁ + β₂) / 2) P).const_mul (2 * t)
  have hi2 : Integrable (fun U => wilsonWeight β₂ P U) μ₀ :=
    integrable_wilsonWeight μ₀ β₂ P
  have hsub : Integrable (fun U => t ^ 2 * wilsonWeight β₁ P U -
      2 * t * wilsonWeight ((β₁ + β₂) / 2) P U) μ₀ := hi1.sub him
  rw [integral_add hsub hi2, integral_sub hi1 him,
      integral_const_mul, integral_const_mul] at hquad_nonneg
  change 0 ≤ t ^ 2 * Z1 - 2 * t * Zm + Z2 at hquad_nonneg
  have hclear : 0 ≤ Z1 * (t ^ 2 * Z1 - 2 * t * Zm + Z2) :=
    mul_nonneg hZ1_pos.le hquad_nonneg
  have hsimp : Z1 * (t ^ 2 * Z1 - 2 * t * Zm + Z2) = Z1 * Z2 - Zm ^ 2 := by
    dsimp only [t]
    field_simp [hZ1_pos.ne']
    ring
  rw [hsimp] at hclear
  linarith

/-- **Exact Midpoint Convexity of the Wilson Free Energy `F(β) = log Z_{β,P}`:**
    `log Z((β₁ + β₂) / 2) ≤ (log Z(β₁) + log Z(β₂)) / 2`. -/
theorem log_wilsonZ_midpoint_le (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β₁ β₂ : ℝ) (P : Finset (Plaq src dst)) :
    Real.log (wilsonZ μ₀ ((β₁ + β₂) / 2) P) ≤
      (Real.log (wilsonZ μ₀ β₁ P) + Real.log (wilsonZ μ₀ β₂ P)) / 2 := by
  have hZ1 := wilsonZ_pos μ₀ β₁ P
  have hZ2 := wilsonZ_pos μ₀ β₂ P
  have hZm := wilsonZ_pos μ₀ ((β₁ + β₂) / 2) P
  have hsq := wilsonZ_midpoint_sq_le μ₀ β₁ β₂ P
  have hlog : Real.log ((wilsonZ μ₀ ((β₁ + β₂) / 2) P) ^ 2) ≤
      Real.log (wilsonZ μ₀ β₁ P * wilsonZ μ₀ β₂ P) :=
    Real.log_le_log (sq_pos_of_pos hZm) hsq
  rw [Real.log_pow, Real.log_mul hZ1.ne' hZ2.ne'] at hlog
  push_cast at hlog
  linarith

end WilsonMeasure

end MathIR.YM.SU2WilsonMeasureAndGauge

#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.toMat2_unitary
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.toMat2_det_one
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.toMat2_mul
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.toMat2_halfTr
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr_conj
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr_mul_inv
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.SU2.abs_halfTr_le_one
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy_gaugeTransform
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction_gaugeTransform
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight_pos_and_bounded
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ_pos
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ_le
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.isProbabilityMeasure_wilsonMeasure
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect_one
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.abs_wilsonExpect_plaq_le_one
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction_staple_split
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight_staple_factorization
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.exp_staple_mul_sqrt_eq_s3Weight
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect_action_variance_nonneg
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect_action_nonneg_of_zero_mean
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ_midpoint_sq_le
#print axioms MathIR.YM.SU2WilsonMeasureAndGauge.log_wilsonZ_midpoint_le
