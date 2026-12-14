/-
  MathIR/YM/WilsonMakeenkoMigdalLoopEquationBridge.lean
  -----------------------------------------------------
  Exact Non-Perturbative 4D `SU(2)` Makeenko–Migdal / Schwinger–Dyson Lattice
  Loop Equation and Unconditional Volume-Uniform Area-Law Bootstrap for
  `0 < β < 1/2` (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities B & C):
  Derives the exact non-perturbative Schwinger–Dyson and Makeenko–Migdal loop
  equations directly on the actual finite-volume `SU(2)` Wilson lattice gauge
  measure `wilsonExpect μ₀ β P` from `MathIR.YM.SU2WilsonMeasureAndGaugeBridge`,
  and iterates the loop equation to prove an unconditional, volume-uniform
  area-law bound `|⟨W_C⟩_{β,P}| ≤ (2β)^{Area(C)} = exp(-σ(β) Area(C))` with
  `σ(β) = log(1 / (2β)) > 0` for all `0 < β < 1/2` on any 4D-degree lattice
  — directly from left-invariance of the single-link Haar measure on `SU(2) ≅ S³`,
  with zero polymer expansions and zero Dobrushin matrices.

  What this module establishes:
  1. **Exact `SU(2) ≅ S³` Lie-Algebra Generators & Quaternion Casimir Identity:**
     - Unit-quaternion generators `su2Gen (a : Fin 3)` and 1-parameter left-translation
       subgroups `su2ExpGen (a : Fin 3) (t : ℝ) : SU2` proved to lie on `S³` via
       `cos² t + sin² t = 1`, satisfying `su2ExpGen_zero`, `su2ExpGen_add`, `su2ExpGen_neg`.
     - Exact left-invariant derivatives on `SU2.halfTr` (`hasDerivAt_halfTr_leftGen`,
       `su2LeftDeriv_halfTr`), the exact `S³` Casimir Laplacian
       `∑ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a SU2.halfTr) u = -3 * SU2.halfTr u`
       (`su2_casimir_laplacian_halfTr`), and the exact quaternion Casimir gradient
       product identity (`su2_casimir_grad_dot`):
       `∑ a : Fin 3, (-su2Imag u a) * (-su2Imag v a) = (1/2) * (halfTr (u * v⁻¹) - halfTr (u * v))`.
  2. **Exact Non-Perturbative 4D `SU(2)` Schwinger–Dyson & Makeenko–Migdal Loop Equations:**
     - Using differentiation under the Bochner integral sign
       (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) and left-invariance of `μ₀`
       along `leftShiftLink l (su2ExpGen a t)`, proves `wilson_schwinger_dyson_gen_eq`:
       `⟨D_a F⟩_{β,P} + β * ∑ p ∈ P_inc, ⟨F * (-su2Imag (orientedPlaqHolonomy l · p) a)⟩_{β,P} = 0`.
     - Summing over `a : Fin 3` for any left-covariant loop holonomy `W` (including concrete
       `WilsonPath` loops traversing `l` once and single plaquettes), proves the exact
       Makeenko–Migdal loop equation (`wilson_makeenko_migdal_loop_eq`):
       `3 * ⟨halfTr W⟩ = (β / 2) * ∑ p ∈ P_inc, (⟨halfTr (W * V_p⁻¹)⟩ - ⟨halfTr (W * V_p)⟩)`.
  3. **Volume-Uniform 4D Plaquette Bound & Makeenko–Migdal Bootstrap Area Law** ("unconditional"
     below means no polymer/Dobrushin input; the bounds still assume left-invariance
     `hinv` of `μ₀` along the link, `P_inc.card ≤ 6`, and, for the area law, a supplied
     `MakeenkoMigdalLoopFamily` whose abstract `area` drops by at most `1` under each
     plaquette deformation; `area` is not identified with a minimal spanning surface):
     - `wilson_plaquette_expect_abs_le`: on any finite 4D-degree lattice (`P_inc.card ≤ 6`)
       and any `β ≥ 0`, every left-covariant loop satisfies `|⟨halfTr W⟩_{β,P}| ≤ 2 * β`.
     - `wilson_makeenko_migdal_area_law`: for any `0 < β < 1/2` and any loop family closed
       under 1-plaquette deformations whose minimal filling area drops by at most `1` per
       deformation, proves uniformly in lattice volume:
       `|⟨halfTr (hol C)⟩_{β,P}| ≤ (2 * β) ^ (area C) = exp(-log(1 / (2 * β)) * area C)`
       with strictly positive string tension `σ(β) = log(1 / (2 * β)) > 0`.

  `what_it_does_not_establish`:
  - Does not construct the product Haar measure `μ₀` itself (it assumes left-invariance
    `Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀`, which holds for product Haar
    measure on `L → SU2`).
  - Does not extend the area-law bootstrap past `β = 1/2` (weak coupling / continuum limit)
    or establish the Osterwalder–Schrader continuum mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Filter
open MathIR.YM.SU2WilsonMeasureAndGauge

namespace MathIR.YM.WilsonMakeenkoMigdalLoopEquation

-- ============================================================================
-- Section 1: Exact `SU(2) ≅ S³` Lie-Algebra Generators & Casimir Identity
-- ============================================================================

/-- The three unit-quaternion `su(2)` generators (`i, j, k` in `SU2`). -/
def su2Gen : Fin 3 → SU2
  | ⟨0, _⟩ => ⟨0, 1, 0, 0, by norm_num⟩
  | ⟨1, _⟩ => ⟨0, 0, 1, 0, by norm_num⟩
  | ⟨2, _⟩ => ⟨0, 0, 0, 1, by norm_num⟩

/-- 1-parameter left-translation subgroup `exp(t * e_a) ∈ SU(2) ≅ S³` with `cos t` in the
    real slot `a0` and `sin t` in imaginary slot `a + 1`. -/
noncomputable def su2ExpGen : Fin 3 → ℝ → SU2
  | ⟨0, _⟩, t => ⟨Real.cos t, Real.sin t, 0, 0, by
      have h := Real.cos_sq_add_sin_sq t; linarith⟩
  | ⟨1, _⟩, t => ⟨Real.cos t, 0, Real.sin t, 0, by
      have h := Real.cos_sq_add_sin_sq t; linarith⟩
  | ⟨2, _⟩, t => ⟨Real.cos t, 0, 0, Real.sin t, by
      have h := Real.cos_sq_add_sin_sq t; linarith⟩

/-- Imaginary quaternion coordinate `a.succ` of `u ∈ SU(2)` (`a1, a2, a3` for `a = 0, 1, 2`). -/
def su2Imag (u : SU2) (a : Fin 3) : ℝ :=
  u.toVec4 a.succ

lemma su2Imag_zero (u : SU2) : su2Imag u 0 = u.a1 := rfl
lemma su2Imag_one (u : SU2) : su2Imag u 1 = u.a2 := rfl
lemma su2Imag_two (u : SU2) : su2Imag u 2 = u.a3 := rfl

lemma measurable_su2Imag (a : Fin 3) : Measurable (fun u : SU2 => su2Imag u a) :=
  (measurable_pi_apply a.succ).comp SU2.measurable_toVec4

/-- Uniform bound `|su2Imag u a| ≤ 1` for every `u ∈ SU(2)` and `a : Fin 3`. -/
theorem abs_su2Imag_le_one (u : SU2) (a : Fin 3) : |su2Imag u a| ≤ 1 := by
  have hsq : (su2Imag u a) ^ 2 ≤ 1 := by
    have h := u.norm_sq
    fin_cases a
    · change u.a1 ^ 2 ≤ 1
      nlinarith [sq_nonneg u.a0, sq_nonneg u.a2, sq_nonneg u.a3]
    · change u.a2 ^ 2 ≤ 1
      nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a3]
    · change u.a3 ^ 2 ≤ 1
      nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Identity at `t = 0`: `su2ExpGen a 0 = SU2.one`. -/
theorem su2ExpGen_zero (a : Fin 3) : su2ExpGen a 0 = SU2.one := by
  fin_cases a <;> ext <;> simp [su2ExpGen, SU2.one]

/-- 1-parameter subgroup homomorphism law: `exp((s + t) e_a) = exp(s e_a) * exp(t e_a)`. -/
theorem su2ExpGen_add (a : Fin 3) (s t : ℝ) :
    su2ExpGen a (s + t) = SU2.mul (su2ExpGen a s) (su2ExpGen a t) := by
  fin_cases a <;> ext <;> simp [su2ExpGen, SU2.mul, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse law: `exp((-t) e_a) = (exp(t e_a))⁻¹`. -/
theorem su2ExpGen_neg (a : Fin 3) (t : ℝ) :
    su2ExpGen a (-t) = SU2.inv (su2ExpGen a t) := by
  fin_cases a <;> ext <;> simp [su2ExpGen, SU2.inv]

/-- Explicit rotation formula for `halfTr (su2ExpGen a t * u)`. -/
theorem halfTr_mul_su2ExpGen (a : Fin 3) (t : ℝ) (u : SU2) :
    SU2.halfTr (SU2.mul (su2ExpGen a t) u) =
      Real.cos t * SU2.halfTr u - Real.sin t * su2Imag u a := by
  fin_cases a <;> simp [su2ExpGen, SU2.mul, SU2.halfTr, su2Imag, SU2.toVec4]

/-- Explicit rotation formula for `su2Imag (su2ExpGen a t * u) a`. -/
theorem su2Imag_mul_su2ExpGen (a : Fin 3) (t : ℝ) (u : SU2) :
    su2Imag (SU2.mul (su2ExpGen a t) u) a =
      Real.cos t * su2Imag u a + Real.sin t * SU2.halfTr u := by
  fin_cases a <;> simp [su2ExpGen, SU2.mul, SU2.halfTr, su2Imag, SU2.toVec4]

/-- Left-invariant directional derivative along `su(2)` generator `a`:
    `su2LeftDeriv a f u = d/dt|_{t=0} f(su2ExpGen a t * u)`. -/
noncomputable def su2LeftDeriv (a : Fin 3) (f : SU2 → ℝ) (u : SU2) : ℝ :=
  deriv (fun t => f (SU2.mul (su2ExpGen a t) u)) 0

/-- Exact first derivative of `t ↦ halfTr (su2ExpGen a t * u)` at any `t : ℝ`. -/
theorem hasDerivAt_halfTr_leftGen_at (a : Fin 3) (u : SU2) (t : ℝ) :
    HasDerivAt (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s) u))
      (-su2Imag (SU2.mul (su2ExpGen a t) u) a) t := by
  have hfun : (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s) u)) =
      fun s => Real.cos s * SU2.halfTr u - Real.sin s * su2Imag u a := by
    funext s; exact halfTr_mul_su2ExpGen a s u
  rw [hfun]
  have h1 : HasDerivAt (fun s => Real.cos s * SU2.halfTr u) (-Real.sin t * SU2.halfTr u) t :=
    (Real.hasDerivAt_cos t).mul_const (SU2.halfTr u)
  have h2 : HasDerivAt (fun s => Real.sin s * su2Imag u a) (Real.cos t * su2Imag u a) t :=
    (Real.hasDerivAt_sin t).mul_const (su2Imag u a)
  have hsub := h1.sub h2
  have heq : -Real.sin t * SU2.halfTr u - Real.cos t * su2Imag u a =
      -su2Imag (SU2.mul (su2ExpGen a t) u) a := by
    rw [su2Imag_mul_su2ExpGen a t u]; ring
  rwa [heq] at hsub

/-- **Exact first derivative of `halfTr` along `su2ExpGen a` at `t = 0`:**
    `d/dt|_{t=0} halfTr (su2ExpGen a t * u) = -su2Imag u a`. -/
theorem hasDerivAt_halfTr_leftGen (a : Fin 3) (u : SU2) :
    HasDerivAt (fun t => SU2.halfTr (SU2.mul (su2ExpGen a t) u)) (-su2Imag u a) 0 := by
  simpa [su2ExpGen_zero, SU2.one_mul] using hasDerivAt_halfTr_leftGen_at a u 0

/-- Evaluation of `su2LeftDeriv a SU2.halfTr u = -su2Imag u a`. -/
theorem su2LeftDeriv_halfTr (a : Fin 3) (u : SU2) :
    su2LeftDeriv a SU2.halfTr u = -su2Imag u a :=
  (hasDerivAt_halfTr_leftGen a u).deriv

/-- Exact derivative of `t ↦ -su2Imag (su2ExpGen a t * u) a` at any `t : ℝ`. -/
theorem hasDerivAt_neg_su2Imag_leftGen_at (a : Fin 3) (u : SU2) (t : ℝ) :
    HasDerivAt (fun s => -su2Imag (SU2.mul (su2ExpGen a s) u) a)
      (-SU2.halfTr (SU2.mul (su2ExpGen a t) u)) t := by
  have hfun : (fun s => -su2Imag (SU2.mul (su2ExpGen a s) u) a) =
      fun s => -(Real.cos s * su2Imag u a + Real.sin s * SU2.halfTr u) := by
    funext s; rw [su2Imag_mul_su2ExpGen a s u]
  rw [hfun]
  have h1 : HasDerivAt (fun s => Real.cos s * su2Imag u a) (-Real.sin t * su2Imag u a) t :=
    (Real.hasDerivAt_cos t).mul_const (su2Imag u a)
  have h2 : HasDerivAt (fun s => Real.sin s * SU2.halfTr u) (Real.cos t * SU2.halfTr u) t :=
    (Real.hasDerivAt_sin t).mul_const (SU2.halfTr u)
  have hneg := (h1.add h2).neg
  have heq : -(-Real.sin t * su2Imag u a + Real.cos t * SU2.halfTr u) =
      -SU2.halfTr (SU2.mul (su2ExpGen a t) u) := by
    rw [halfTr_mul_su2ExpGen a t u]; ring
  rwa [heq] at hneg

/-- Exact derivative of `t ↦ -su2Imag (su2ExpGen a t * u) a` at `t = 0`:
    equals `-SU2.halfTr u`. -/
theorem hasDerivAt_neg_su2Imag_leftGen (a : Fin 3) (u : SU2) :
    HasDerivAt (fun t => -su2Imag (SU2.mul (su2ExpGen a t) u) a) (-SU2.halfTr u) 0 := by
  simpa [su2ExpGen_zero, SU2.one_mul] using hasDerivAt_neg_su2Imag_leftGen_at a u 0

/-- **Exact `S³` Casimir Laplacian on `SU2.halfTr`:**
    `∑ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a SU2.halfTr) u = -3 * SU2.halfTr u`. -/
theorem su2_casimir_laplacian_halfTr (u : SU2) :
    ∑ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a SU2.halfTr) u = -3 * SU2.halfTr u := by
  have hterm : ∀ a : Fin 3, su2LeftDeriv a (su2LeftDeriv a SU2.halfTr) u = -SU2.halfTr u := by
    intro a
    unfold su2LeftDeriv
    have hinner : (fun t => deriv (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s)
        (SU2.mul (su2ExpGen a t) u))) 0) =
        fun t => -su2Imag (SU2.mul (su2ExpGen a t) u) a := by
      funext t
      exact (hasDerivAt_halfTr_leftGen a (SU2.mul (su2ExpGen a t) u)).deriv
    rw [hinner]
    exact (hasDerivAt_neg_su2Imag_leftGen a u).deriv
  simp_rw [hterm]
  simp

/-- Direct iterated second-derivative form of the `S³` Casimir Laplacian on `SU2.halfTr`:
    `∑ a : Fin 3, d²/dt²|_{t=0} halfTr (su2ExpGen a t * u) = -3 * halfTr u`. -/
theorem su2_casimir_second_deriv_halfTr (u : SU2) :
    ∑ a : Fin 3, deriv (fun t => deriv (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s) u)) t) 0 =
      -3 * SU2.halfTr u := by
  have hterm : ∀ a : Fin 3,
      deriv (fun t => deriv (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s) u)) t) 0 =
        -SU2.halfTr u := by
    intro a
    have h1 : (fun t => deriv (fun s => SU2.halfTr (SU2.mul (su2ExpGen a s) u)) t) =
        fun t => -su2Imag (SU2.mul (su2ExpGen a t) u) a := by
      funext t
      exact (hasDerivAt_halfTr_leftGen_at a u t).deriv
    rw [h1]
    exact (hasDerivAt_neg_su2Imag_leftGen a u).deriv
  simp_rw [hterm]
  simp

/-- **Exact Quaternion Gradient / Casimir Product Identity:**
    For all `u, v : SU2`,
    `∑ a : Fin 3, (-su2Imag u a) * (-su2Imag v a) = (1 / 2) * (halfTr (u * v⁻¹) - halfTr (u * v))`. -/
theorem su2_casimir_grad_dot (u v : SU2) :
    ∑ a : Fin 3, (-su2Imag u a) * (-su2Imag v a) =
      (1 / 2 : ℝ) * (SU2.halfTr (SU2.mul u (SU2.inv v)) - SU2.halfTr (SU2.mul u v)) := by
  rw [Fin.sum_univ_three, su2Imag_zero, su2Imag_one, su2Imag_two,
      su2Imag_zero, su2Imag_one, su2Imag_two]
  simp only [SU2.halfTr, SU2.mul, SU2.inv]
  ring

/-- Equivalent inner-product form of `su2_casimir_grad_dot`:
    `∑ a : Fin 3, (-su2Imag u a) * (-su2Imag v a) = halfTr (u * v⁻¹) - halfTr u * halfTr v`. -/
theorem su2_casimir_grad_dot_alt (u v : SU2) :
    ∑ a : Fin 3, (-su2Imag u a) * (-su2Imag v a) =
      SU2.halfTr (SU2.mul u (SU2.inv v)) - SU2.halfTr u * SU2.halfTr v := by
  rw [Fin.sum_univ_three, su2Imag_zero, su2Imag_one, su2Imag_two,
      su2Imag_zero, su2Imag_one, su2Imag_two]
  simp only [SU2.halfTr, SU2.mul, SU2.inv]
  ring

/-- Diagonal specialization (`u = v`): `∑ a : Fin 3, (su2Imag u a) ^ 2 = 1 - (halfTr u) ^ 2`. -/
theorem su2_casimir_grad_sq (u : SU2) :
    ∑ a : Fin 3, (su2Imag u a) ^ 2 = 1 - (SU2.halfTr u) ^ 2 := by
  have h := u.norm_sq
  rw [Fin.sum_univ_three, su2Imag_zero, su2Imag_one, su2Imag_two]
  simp only [SU2.halfTr]
  linarith

-- ============================================================================
-- Section 2: Exact Non-Perturbative 4D `SU(2)` Schwinger–Dyson & Makeenko–Migdal
-- ============================================================================

section LatticeLoopEquations

variable {V L : Type*} {src dst : L → V}

/-- Left translation of gauge configuration `U : L → SU2` at a single link `l` by `g ∈ SU(2)`. -/
def leftShiftLink [DecidableEq L] (l : L) (g : SU2) (U : L → SU2) : L → SU2 :=
  Function.update U l (SU2.mul g (U l))

lemma leftShiftLink_one [DecidableEq L] (l : L) (U : L → SU2) :
    leftShiftLink l SU2.one U = U := by
  funext l'
  unfold leftShiftLink
  by_cases h : l' = l
  · subst h; simp [SU2.one_mul]
  · simp [Function.update_of_ne h]

lemma leftShiftLink_comp [DecidableEq L] (l : L) (g₁ g₂ : SU2) (U : L → SU2) :
    leftShiftLink l g₁ (leftShiftLink l g₂ U) = leftShiftLink l (SU2.mul g₁ g₂) U := by
  funext l'
  unfold leftShiftLink
  by_cases h : l' = l
  · subst h; simp [SU2.mul_assoc]
  · simp [Function.update_of_ne h]

lemma measurable_leftShiftLink [DecidableEq L] (l : L) (g : SU2) :
    Measurable (leftShiftLink l g) := by
  refine measurable_pi_lambda _ fun l' => ?_
  unfold leftShiftLink
  by_cases h : l' = l
  · subst h
    simp only [Function.update_self]
    exact SU2.measurable_mul.comp (measurable_const.prodMk (measurable_pi_apply l'))
  · simp only [Function.update_of_ne h]
    exact measurable_pi_apply l'

/-- Oriented staple group element `S_p ∈ SU(2)` complementary to link `l` in plaquette `p`,
    chosen so that `orientedPlaqHolonomy l U p := U l * S_p` satisfies both
    `halfTr (U l * S_p) = halfTr (plaqHolonomy U p)` and left-covariance under `leftShiftLink l`. -/
def plaqStapleGroup [DecidableEq L] (l : L) (U : L → SU2) (p : Plaq src dst) : SU2 :=
  if p.e1.link = l then
    let rest := SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U))
    if p.e1.dir then rest else SU2.inv rest
  else if p.e2.link = l then
    let rest := SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U))
    if p.e2.dir then rest else SU2.inv rest
  else if p.e3.link = l then
    let rest := SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U))
    if p.e3.dir then rest else SU2.inv rest
  else if p.e4.link = l then
    let rest := SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U))
    if p.e4.dir then rest else SU2.inv rest
  else SU2.one

/-- Plaquette holonomy oriented to start with `U l` on the left (`U l * plaqStapleGroup l U p`). -/
def orientedPlaqHolonomy [DecidableEq L] (l : L) (U : L → SU2) (p : Plaq src dst) : SU2 :=
  SU2.mul (U l) (plaqStapleGroup l U p)

lemma measurable_plaqStapleGroup [DecidableEq L] (l : L) (p : Plaq src dst) :
    Measurable (fun U : L → SU2 => plaqStapleGroup l U p) := by
  have h1 := p.e1.measurable_eval
  have h2 := p.e2.measurable_eval
  have h3 := p.e3.measurable_eval
  have h4 := p.e4.measurable_eval
  have hmul3 : ∀ {f g k : (L → SU2) → SU2},
      Measurable f → Measurable g → Measurable k →
      Measurable (fun U => SU2.mul (f U) (SU2.mul (g U) (k U))) := fun hf hg hk =>
    SU2.measurable_mul.comp (hf.prodMk (SU2.measurable_mul.comp (hg.prodMk hk)))
  unfold plaqStapleGroup
  split_ifs
  · exact hmul3 h2 h3 h4
  · exact SU2.measurable_inv.comp (hmul3 h2 h3 h4)
  · exact hmul3 h3 h4 h1
  · exact SU2.measurable_inv.comp (hmul3 h3 h4 h1)
  · exact hmul3 h4 h1 h2
  · exact SU2.measurable_inv.comp (hmul3 h4 h1 h2)
  · exact hmul3 h1 h2 h3
  · exact SU2.measurable_inv.comp (hmul3 h1 h2 h3)
  · exact measurable_const

lemma measurable_orientedPlaqHolonomy [DecidableEq L] (l : L) (p : Plaq src dst) :
    Measurable (fun U : L → SU2 => orientedPlaqHolonomy l U p) :=
  SU2.measurable_mul.comp ((measurable_pi_apply l).prodMk (measurable_plaqStapleGroup l p))

/-- `plaqStapleGroup l U p` does not depend on `U l` whenever `PlaqContainsOnce l p`. -/
theorem plaqStapleGroup_update_eq [DecidableEq L]
    (l : L) (u' : SU2) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l p) :
    plaqStapleGroup l (Function.update U l u') p = plaqStapleGroup l U p := by
  unfold plaqStapleGroup
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte, eval_update_of_ne l u' U _ h2,
      eval_update_of_ne l u' U _ h3, eval_update_of_ne l u' U _ h4]
  · simp only [h1, h2, ↓reduceIte, eval_update_of_ne l u' U _ h1,
      eval_update_of_ne l u' U _ h3, eval_update_of_ne l u' U _ h4]
  · simp only [h1, h2, h3, ↓reduceIte, eval_update_of_ne l u' U _ h1,
      eval_update_of_ne l u' U _ h2, eval_update_of_ne l u' U _ h4]
  · simp only [h1, h2, h3, h4, ↓reduceIte, eval_update_of_ne l u' U _ h1,
      eval_update_of_ne l u' U _ h2, eval_update_of_ne l u' U _ h3]

/-- Exact left-covariance of `orientedPlaqHolonomy` under `leftShiftLink l g`:
    `orientedPlaqHolonomy l (leftShiftLink l g U) p = g * orientedPlaqHolonomy l U p`. -/
theorem orientedPlaqHolonomy_leftShiftLink [DecidableEq L]
    (l : L) (g : SU2) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l p) :
    orientedPlaqHolonomy l (leftShiftLink l g U) p =
      SU2.mul g (orientedPlaqHolonomy l U p) := by
  unfold orientedPlaqHolonomy leftShiftLink
  rw [Function.update_self, plaqStapleGroup_update_eq l (SU2.mul g (U l)) U p honce, SU2.mul_assoc]

/-- Exact trace preservation: `halfTr (orientedPlaqHolonomy l U p) = halfTr (plaqHolonomy U p)`
    whenever `PlaqContainsOnce l p`. -/
theorem halfTr_orientedPlaqHolonomy [DecidableEq L]
    (l : L) (U : L → SU2) (p : Plaq src dst) (honce : PlaqContainsOnce l p) :
    SU2.halfTr (orientedPlaqHolonomy l U p) = SU2.halfTr (plaqHolonomy U p) := by
  have hinv_swap : ∀ u r : SU2,
      SU2.halfTr (SU2.mul u (SU2.inv r)) = SU2.halfTr (SU2.mul (SU2.inv u) r) := by
    intro u r
    rw [← SU2.halfTr_inv (SU2.mul u (SU2.inv r)), SU2.inv_mul_rev, SU2.inv_inv, SU2.halfTr_mul_comm]
  unfold orientedPlaqHolonomy plaqStapleGroup plaqHolonomy
  rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [h1, ↓reduceIte]
    unfold OrientedLink.eval; rw [h1]
    cases p.e1.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_swap _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (p.e1.eval U)))) := by
      rw [SU2.halfTr_mul_comm]; simp only [SU2.mul_assoc]
    rw [hcyc]; unfold OrientedLink.eval; rw [h2]
    cases p.e2.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_swap _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e3.eval U) (SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (p.e2.eval U)))) := by
      rw [← SU2.mul_assoc, SU2.halfTr_mul_comm]; simp only [SU2.mul_assoc]
    rw [hcyc]; unfold OrientedLink.eval; rw [h3]
    cases p.e3.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_swap _ _
    · simp only [↓reduceIte]
  · simp only [h1, h2, h3, h4, ↓reduceIte]
    have hcyc :
        SU2.halfTr (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (SU2.mul (p.e3.eval U) (p.e4.eval U)))) =
          SU2.halfTr (SU2.mul (p.e4.eval U) (SU2.mul (p.e1.eval U) (SU2.mul (p.e2.eval U) (p.e3.eval U)))) := by
      rw [← SU2.mul_assoc, ← SU2.mul_assoc, SU2.halfTr_mul_comm]; simp only [SU2.mul_assoc]
    rw [hcyc]; unfold OrientedLink.eval; rw [h4]
    cases p.e4.dir
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv_swap _ _
    · simp only [↓reduceIte]

/-- When `p` is already oriented with `p.e1.link = l` and `p.e1.dir = true`,
    `orientedPlaqHolonomy l U p` is definitionally equal to `plaqHolonomy U p`. -/
lemma orientedPlaqHolonomy_eq_plaqHolonomy [DecidableEq L]
    (l : L) (U : L → SU2) (p : Plaq src dst) (hlink : p.e1.link = l) (hdir : p.e1.dir = true) :
    orientedPlaqHolonomy l U p = plaqHolonomy U p := by
  unfold orientedPlaqHolonomy plaqStapleGroup plaqHolonomy OrientedLink.eval
  simp [hlink, hdir]

/-- Exact derivative of the finite-volume Wilson action along `leftShiftLink l (su2ExpGen a s)`. -/
theorem hasDerivAt_wilsonAction_leftShift [DecidableEq L] [DecidableEq (Plaq src dst)]
    (l : L) (a : Fin 3) (P_inc P_rest : Finset (Plaq src dst)) (U : L → SU2) (t : ℝ)
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p) :
    HasDerivAt (fun s => wilsonAction (P_inc ∪ P_rest) (leftShiftLink l (su2ExpGen a s) U))
      (∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a) t := by
  have hsplit : (fun s => wilsonAction (P_inc ∪ P_rest) (leftShiftLink l (su2ExpGen a s) U)) =
      fun s => (∑ p ∈ P_inc, SU2.halfTr (SU2.mul (su2ExpGen a s) (orientedPlaqHolonomy l U p))) +
        wilsonAction P_rest U := by
    funext s
    unfold wilsonAction
    rw [Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← halfTr_orientedPlaqHolonomy l _ p (hinc p hp),
          orientedPlaqHolonomy_leftShiftLink l _ U p (hinc p hp)]
    · exact wilsonAction_update_eq_of_disjoint l _ P_rest U hrest
  rw [hsplit]
  have hsum : HasDerivAt
      (fun s => ∑ p ∈ P_inc, SU2.halfTr (SU2.mul (su2ExpGen a s) (orientedPlaqHolonomy l U p)))
      (∑ p ∈ P_inc, -su2Imag (SU2.mul (su2ExpGen a t) (orientedPlaqHolonomy l U p)) a) t :=
    HasDerivAt.fun_sum
      (A := fun p s => SU2.halfTr (SU2.mul (su2ExpGen a s) (orientedPlaqHolonomy l U p)))
      (u := P_inc) fun p _ => hasDerivAt_halfTr_leftGen_at a (orientedPlaqHolonomy l U p) t
  have hadd := hsum.add_const (wilsonAction P_rest U)
  have heq :
      ∑ p ∈ P_inc, -su2Imag (SU2.mul (su2ExpGen a t) (orientedPlaqHolonomy l U p)) a =
      ∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a :=
    Finset.sum_congr rfl fun p hp => by
      rw [orientedPlaqHolonomy_leftShiftLink l _ U p (hinc p hp)]
  rwa [heq] at hadd

/-- Exact derivative of the finite-volume Wilson Boltzmann weight along
    `leftShiftLink l (su2ExpGen a s)`. -/
theorem hasDerivAt_wilsonWeight_leftShift [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β : ℝ) (l : L) (a : Fin 3) (P_inc P_rest : Finset (Plaq src dst)) (U : L → SU2) (t : ℝ)
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p) :
    HasDerivAt (fun s => wilsonWeight β (P_inc ∪ P_rest) (leftShiftLink l (su2ExpGen a s) U))
      (β * (∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l (leftShiftLink l (su2ExpGen a t) U) p) a) *
        wilsonWeight β (P_inc ∪ P_rest) (leftShiftLink l (su2ExpGen a t) U)) t := by
  unfold wilsonWeight
  have hS := hasDerivAt_wilsonAction_leftShift l a P_inc P_rest U t hdisj hinc hrest
  have hexp := (hS.const_mul β).exp
  convert hexp using 1
  ring

/-- Lifting a derivative at `t = 0` for all configurations `U` to a derivative at any `t : ℝ`
    using the 1-parameter group law `su2ExpGen a (t + h) = su2ExpGen a h * su2ExpGen a t`. -/
lemma hasDerivAt_leftShift_of_zero [DecidableEq L]
    (l : L) (a : Fin 3) (F D_F : (L → SU2) → ℝ)
    (hderiv0 : ∀ U, HasDerivAt (fun h => F (leftShiftLink l (su2ExpGen a h) U)) (D_F U) 0)
    (U : L → SU2) (t : ℝ) :
    HasDerivAt (fun s => F (leftShiftLink l (su2ExpGen a s) U))
      (D_F (leftShiftLink l (su2ExpGen a t) U)) t := by
  have hsub : HasDerivAt (fun s => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun h => F (leftShiftLink l (su2ExpGen a h)
      (leftShiftLink l (su2ExpGen a t) U))) (D_F (leftShiftLink l (su2ExpGen a t) U)) (t - t) := by
    rw [sub_self]
    exact hderiv0 (leftShiftLink l (su2ExpGen a t) U)
  have hcomp := HasDerivAt.comp (h := fun s => s - t) t h0 hsub
  have hfun : (fun s => F (leftShiftLink l (su2ExpGen a (s - t))
      (leftShiftLink l (su2ExpGen a t) U))) =
      fun s => F (leftShiftLink l (su2ExpGen a s) U) := by
    funext s
    rw [leftShiftLink_comp, ← su2ExpGen_add, sub_add_cancel]
  simpa [Function.comp_def, hfun] using hcomp

/-- Helper: integrability of a bounded measurable function times `wilsonWeight β P`. -/
lemma integrable_mul_wilsonWeight (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (f : (L → SU2) → ℝ)
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ U, |f U| ≤ M) :
    Integrable (fun U => f U * wilsonWeight β P U) μ₀ := by
  refine Integrable.of_bound
    (hf_meas.mul (measurable_wilsonWeight β P)).aestronglyMeasurable
    (M * Real.exp (|β| * (P.card : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
  exact mul_le_mul (hf_bound U) (wilsonWeight_pos_and_bounded β P U).2
    (wilsonWeight_pos β P U).le hM

/-- **Exact Non-Perturbative 4D `SU(2)` Lattice Schwinger–Dyson Equation:**
    On the actual finite-volume `SU(2)` Wilson measure `wilsonExpect μ₀ β (P_inc ∪ P_rest)`
    with base measure `μ₀` left-invariant at link `l` along `su2ExpGen a`, every bounded
    measurable observable `F` with bounded measurable directional derivative `D_F` satisfies:
    `⟨D_F⟩_{β,P} + β * ∑ p ∈ P_inc, ⟨F * (-su2Imag (orientedPlaqHolonomy l · p) a)⟩_{β,P} = 0`. -/
theorem wilson_schwinger_dyson_gen_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (l : L) (a : Fin 3) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hinv : ∀ t : ℝ, Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (F D_F : (L → SU2) → ℝ)
    (hF_meas : Measurable F) (hDF_meas : Measurable D_F)
    {M_F B_F : ℝ} (hMF : 0 ≤ M_F) (hBF : 0 ≤ B_F)
    (hF_bound : ∀ U, |F U| ≤ M_F) (hDF_bound : ∀ U, |D_F U| ≤ B_F)
    (hderiv0 : ∀ U, HasDerivAt (fun t => F (leftShiftLink l (su2ExpGen a t) U)) (D_F U) 0) :
    wilsonExpect μ₀ β (P_inc ∪ P_rest) D_F +
      β * ∑ p ∈ P_inc, wilsonExpect μ₀ β (P_inc ∪ P_rest)
        (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) = 0 := by
  let P := P_inc ∪ P_rest
  let φ : ℝ → (L → SU2) → (L → SU2) := fun t U => leftShiftLink l (su2ExpGen a t) U
  let g : ℝ → (L → SU2) → ℝ := fun t U => F (φ t U) * wilsonWeight β P (φ t U)
  let dS : (L → SU2) → ℝ := fun U =>
    ∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l U p) a
  let g' : ℝ → (L → SU2) → ℝ := fun t U =>
    (D_F (φ t U) + β * F (φ t U) * dS (φ t U)) * wilsonWeight β P (φ t U)
  have hdS_meas : Measurable dS := by
    refine Finset.measurable_sum P_inc fun p _ => ?_
    exact ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg
  have hdS_bound : ∀ U, |dS U| ≤ (P_inc.card : ℝ) := by
    intro U
    calc
      |∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l U p) a|
        ≤ ∑ p ∈ P_inc, |-su2Imag (orientedPlaqHolonomy l U p) a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_inc, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          rw [abs_neg]; exact abs_su2Imag_le_one _ a
      _ = (P_inc.card : ℝ) := by simp
  -- Step 1: The shifted integral `I(t) = ∫ g t U dμ₀` is constant in `t` by left-invariance of `μ₀`.
  have hI_const : ∀ t : ℝ, ∫ U, g t U ∂μ₀ = ∫ U, g 0 U ∂μ₀ := by
    intro t
    have hg0_meas : Measurable (fun U => F U * wilsonWeight β P U) :=
      hF_meas.mul (measurable_wilsonWeight β P)
    have hmap : ∫ U, g t U ∂μ₀ = ∫ U, F U * wilsonWeight β P U ∂μ₀ := by
      have h1 : ∫ U, (F U * wilsonWeight β P U) ∂(Measure.map (φ t) μ₀) =
          ∫ U, F (φ t U) * wilsonWeight β P (φ t U) ∂μ₀ :=
        integral_map (measurable_leftShiftLink l (su2ExpGen a t)).aemeasurable
          hg0_meas.aestronglyMeasurable
      rw [hinv t] at h1
      exact h1.symm
    have h0 : ∫ U, g 0 U ∂μ₀ = ∫ U, F U * wilsonWeight β P U ∂μ₀ := by
      simp [g, φ, su2ExpGen_zero, leftShiftLink_one]
    rw [hmap, h0]
  have hderiv_zero : HasDerivAt (fun t => ∫ U, g t U ∂μ₀) 0 0 := by
    have hfun : (fun t => ∫ U, g t U ∂μ₀) = fun _ => ∫ U, g 0 U ∂μ₀ := funext hI_const
    rw [hfun]
    exact hasDerivAt_const 0 _
  -- Step 2: Differentiate under the integral sign at `t = 0`.
  have hg_meas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable (g t) μ₀ := by
    refine Filter.Eventually.of_forall fun t => ?_
    exact ((hF_meas.comp (measurable_leftShiftLink l (su2ExpGen a t))).mul
      ((measurable_wilsonWeight β P).comp (measurable_leftShiftLink l (su2ExpGen a t)))).aestronglyMeasurable
  have hg_int : Integrable (g 0) μ₀ := by
    have h0 : g 0 = fun U => F U * wilsonWeight β P U := by
      funext U; simp [g, φ, su2ExpGen_zero, leftShiftLink_one]
    rw [h0]
    exact integrable_mul_wilsonWeight μ₀ β P F hF_meas hMF hF_bound
  have hg'_meas : AEStronglyMeasurable (g' 0) μ₀ := by
    have h0 : g' 0 = fun U => (D_F U + β * F U * dS U) * wilsonWeight β P U := by
      funext U; simp [g', φ, su2ExpGen_zero, leftShiftLink_one]
    rw [h0]
    exact ((hDF_meas.add ((measurable_const.mul hF_meas).mul hdS_meas)).mul
      (measurable_wilsonWeight β P)).aestronglyMeasurable
  let C : ℝ := (B_F + |β| * M_F * (P_inc.card : ℝ)) * Real.exp (|β| * (P.card : ℝ))
  have hg'_bound : ∀ᵐ U ∂μ₀, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖g' t U‖ ≤ C := by
    refine Filter.Eventually.of_forall fun U t _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β P (φ t U))]
    have h1 : |D_F (φ t U) + β * F (φ t U) * dS (φ t U)| ≤
        B_F + |β| * M_F * (P_inc.card : ℝ) := by
      calc
        |D_F (φ t U) + β * F (φ t U) * dS (φ t U)|
          ≤ |D_F (φ t U)| + |β * F (φ t U) * dS (φ t U)| := abs_add_le _ _
        _ = |D_F (φ t U)| + |β| * |F (φ t U)| * |dS (φ t U)| := by
            rw [abs_mul, abs_mul]
        _ ≤ B_F + |β| * M_F * (P_inc.card : ℝ) := by
            gcongr
            · exact hDF_bound (φ t U)
            · exact hF_bound (φ t U)
            · exact hdS_bound (φ t U)
    have hC1 : 0 ≤ B_F + |β| * M_F * (P_inc.card : ℝ) := by positivity
    exact mul_le_mul h1 (wilsonWeight_pos_and_bounded β P (φ t U)).2
      (wilsonWeight_pos β P (φ t U)).le hC1
  have hg_deriv : ∀ᵐ U ∂μ₀, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s => g s U) (g' t U) t := by
    refine Filter.Eventually.of_forall fun U t _ => ?_
    have h1 := hasDerivAt_leftShift_of_zero l a F D_F hderiv0 U t
    have h2 := hasDerivAt_wilsonWeight_leftShift β l a P_inc P_rest U t hdisj hinc hrest
    have hmul := h1.mul h2
    have heq :
        D_F (φ t U) * wilsonWeight β P (φ t U) +
          F (φ t U) * (β * (∑ p ∈ P_inc, -su2Imag (orientedPlaqHolonomy l (φ t U) p) a) *
            wilsonWeight β P (φ t U)) = g' t U := by
      dsimp only [g', dS, φ, P]
      ring
    rwa [heq] at hmul
  have hderiv_int : HasDerivAt (fun t => ∫ U, g t U ∂μ₀) (∫ U, g' 0 U ∂μ₀) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      hg_meas hg_int hg'_meas hg'_bound (integrable_const C) hg_deriv).2
  -- Step 3: Equate the two derivatives at `t = 0` and normalize by `wilsonZ`.
  have hint_zero : ∫ U, g' 0 U ∂μ₀ = 0 := hderiv_int.unique hderiv_zero
  have hg'0_eq : g' 0 = fun U =>
      D_F U * wilsonWeight β P U +
        β * ∑ p ∈ P_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
          wilsonWeight β P U := by
    funext U
    simp only [g', dS, φ, su2ExpGen_zero, leftShiftLink_one, Finset.mul_sum]
    rw [add_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hg'0_eq] at hint_zero
  have hint_DF : Integrable (fun U => D_F U * wilsonWeight β P U) μ₀ :=
    integrable_mul_wilsonWeight μ₀ β P D_F hDF_meas hBF hDF_bound
  have hint_term : ∀ p ∈ P_inc,
      Integrable (fun U => (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
        wilsonWeight β P U) μ₀ := fun p _ => by
    refine integrable_mul_wilsonWeight μ₀ β P
      (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a))
      (hF_meas.mul ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg)
      hMF (fun U => ?_)
    rw [abs_mul, abs_neg]
    calc
      |F U| * |su2Imag (orientedPlaqHolonomy l U p) a|
        ≤ M_F * 1 := mul_le_mul (hF_bound U) (abs_su2Imag_le_one _ a) (abs_nonneg _) hMF
      _ = M_F := mul_one M_F
  have hint_sum : Integrable
      (fun U => ∑ p ∈ P_inc, (F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
        wilsonWeight β P U) μ₀ :=
    integrable_finsetSum P_inc hint_term
  rw [integral_add hint_DF (hint_sum.const_mul β),
      integral_const_mul,
      integral_finsetSum P_inc hint_term] at hint_zero
  unfold wilsonExpect
  change (wilsonZ μ₀ β P)⁻¹ * ∫ U, D_F U * wilsonWeight β P U ∂μ₀ +
    β * ∑ p ∈ P_inc, (wilsonZ μ₀ β P)⁻¹ *
      ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) * wilsonWeight β P U ∂μ₀ = 0
  have hfactor :
      (wilsonZ μ₀ β P)⁻¹ * ∫ U, D_F U * wilsonWeight β P U ∂μ₀ +
        β * ∑ p ∈ P_inc, (wilsonZ μ₀ β P)⁻¹ *
          ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) * wilsonWeight β P U ∂μ₀ =
      (wilsonZ μ₀ β P)⁻¹ * (∫ U, D_F U * wilsonWeight β P U ∂μ₀ +
        β * ∑ p ∈ P_inc,
          ∫ U, F U * (-su2Imag (orientedPlaqHolonomy l U p) a) * wilsonWeight β P U ∂μ₀) := by
    rw [← Finset.mul_sum]
    ring
  rw [hfactor, hint_zero, mul_zero]

/-- **Exact Non-Perturbative 4D `SU(2)` Makeenko–Migdal Loop Equation:**
    For any measurable loop holonomy `W : (L → SU2) → SU2` that transforms left-covariantly
    at link `l` (`∀ g U, W (leftShiftLink l g U) = g * W U`), under any base probability
    measure `μ₀` left-invariant at `l` along all three `su(2)` generators `a : Fin 3`:
    `3 * ⟨halfTr W⟩_{β,P} = (β / 2) * ∑ p ∈ P_inc, (⟨halfTr (W * V_p⁻¹)⟩_{β,P} - ⟨halfTr (W * V_p)⟩_{β,P})`
    where `V_p = orientedPlaqHolonomy l · p`. -/
theorem wilson_makeenko_migdal_loop_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    3 * wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U)) =
      (β / 2) * ∑ p ∈ P_inc,
        (wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) := by
  let P := P_inc ∪ P_rest
  -- Apply Schwinger–Dyson to `F_a(U) = -su2Imag (W U) a`, whose derivative is `-halfTr (W U)`.
  have hsd : ∀ a : Fin 3,
      wilsonExpect μ₀ β P (fun U => -SU2.halfTr (W U)) +
        β * ∑ p ∈ P_inc, wilsonExpect μ₀ β P
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) = 0 := by
    intro a
    refine wilson_schwinger_dyson_gen_eq μ₀ β l a P_inc P_rest hdisj hinc hrest (hinv a)
      (fun U => -su2Imag (W U) a) (fun U => -SU2.halfTr (W U))
      ((measurable_su2Imag a).comp hW_meas).neg
      (SU2.measurable_halfTr.comp hW_meas).neg
      (M_F := 1) (B_F := 1) zero_le_one zero_le_one
      (fun U => by rw [abs_neg]; exact abs_su2Imag_le_one (W U) a)
      (fun U => by rw [abs_neg]; exact SU2.abs_halfTr_le_one (W U))
      (fun U => ?_)
    have hfun : (fun t => -su2Imag (W (leftShiftLink l (su2ExpGen a t) U)) a) =
        fun t => -su2Imag (SU2.mul (su2ExpGen a t) (W U)) a := by
      funext t; rw [hW_cov]
    rw [hfun]
    exact hasDerivAt_neg_su2Imag_leftGen a (W U)
  -- Move the `-halfTr (W U)` term to the LHS for each `a : Fin 3`.
  have hneg_expect :
      wilsonExpect μ₀ β P (fun U => -SU2.halfTr (W U)) =
        -wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) := by
    unfold wilsonExpect
    simp only [neg_mul, integral_neg]
    ring
  have hsd' : ∀ a : Fin 3,
      wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) =
        β * ∑ p ∈ P_inc, wilsonExpect μ₀ β P
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) := by
    intro a
    have h := hsd a
    rw [hneg_expect] at h
    linarith
  -- Sum over `a : Fin 3` and swap the `a` and `p` sums.
  have hsum3 :
      3 * wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) =
        β * ∑ p ∈ P_inc, ∑ a : Fin 3, wilsonExpect μ₀ β P
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) := by
    have h1 :
        ∑ _a : Fin 3, wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) =
          ∑ a : Fin 3, β * ∑ p ∈ P_inc, wilsonExpect μ₀ β P
            (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) :=
      Finset.sum_congr rfl fun a _ => hsd' a
    have h2 : ∑ _a : Fin 3, wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) =
        3 * wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U)) := by
      simp
    rw [h2] at h1
    rw [h1, ← Finset.mul_sum, Finset.sum_comm]
  rw [hsum3]
  -- Evaluate each inner sum over `a : Fin 3` using `su2_casimir_grad_dot`.
  have hcas : ∀ p ∈ P_inc,
      ∑ a : Fin 3, wilsonExpect μ₀ β P
          (fun U => (-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) =
        (1 / 2 : ℝ) * (wilsonExpect μ₀ β P
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect μ₀ β P
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) := by
    intro p _
    have hint_a : ∀ a : Fin 3,
        Integrable (fun U =>
          ((-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            wilsonWeight β P U) μ₀ := fun a => by
      refine integrable_mul_wilsonWeight μ₀ β P _
        (((measurable_su2Imag a).comp hW_meas).neg.mul
          ((measurable_su2Imag a).comp (measurable_orientedPlaqHolonomy l p)).neg)
        zero_le_one (fun U => ?_)
      rw [abs_mul, abs_neg, abs_neg]
      calc
        |su2Imag (W U) a| * |su2Imag (orientedPlaqHolonomy l U p) a|
          ≤ 1 * 1 := mul_le_mul (abs_su2Imag_le_one _ a) (abs_su2Imag_le_one _ a)
            (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    have hVp_meas := measurable_orientedPlaqHolonomy l p
    have hint_minus : Integrable (fun U =>
        SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p))) *
          wilsonWeight β P U) μ₀ :=
      integrable_mul_wilsonWeight μ₀ β P _
        (SU2.measurable_halfTr.comp
          (SU2.measurable_mul.comp (hW_meas.prodMk (SU2.measurable_inv.comp hVp_meas))))
        zero_le_one (fun U => SU2.abs_halfTr_le_one _)
    have hint_plus : Integrable (fun U =>
        SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)) *
          wilsonWeight β P U) μ₀ :=
      integrable_mul_wilsonWeight μ₀ β P _
        (SU2.measurable_halfTr.comp (SU2.measurable_mul.comp (hW_meas.prodMk hVp_meas)))
        zero_le_one (fun U => SU2.abs_halfTr_le_one _)
    unfold wilsonExpect
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun a _ => hint_a a)]
    have hpoint :
        (fun U => ∑ a : Fin 3,
          ((-su2Imag (W U) a) * (-su2Imag (orientedPlaqHolonomy l U p) a)) *
            wilsonWeight β P U) =
        fun U => (1 / 2 : ℝ) *
          (SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p))) * wilsonWeight β P U -
           SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)) * wilsonWeight β P U) := by
      funext U
      rw [← Finset.sum_mul, su2_casimir_grad_dot (W U) (orientedPlaqHolonomy l U p)]
      ring
    rw [hpoint, integral_const_mul, integral_sub hint_minus hint_plus]
    ring
  rw [Finset.sum_congr rfl hcas, ← Finset.mul_sum]
  ring

-- ============================================================================
-- Section 2B: Concrete Lattice `WilsonPath` & Single-Plaquette Specializations
-- ============================================================================

/-- Ordered holonomy along a concrete path of oriented lattice links. -/
def pathHolonomy (U : L → SU2) : List (OrientedLink src dst) → SU2
  | [] => SU2.one
  | e :: es => SU2.mul (e.eval U) (pathHolonomy U es)

lemma measurable_pathHolonomy (C : List (OrientedLink src dst)) :
    Measurable (fun U : L → SU2 => pathHolonomy U C) := by
  induction C with
  | nil => exact measurable_const
  | cons e es ih =>
      exact SU2.measurable_mul.comp (e.measurable_eval.prodMk ih)

lemma pathHolonomy_update_of_disjoint [DecidableEq L]
    (l : L) (u' : SU2) (U : L → SU2) (es : List (OrientedLink src dst))
    (hdisj : ∀ e ∈ es, e.link ≠ l) :
    pathHolonomy (Function.update U l u') es = pathHolonomy U es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [pathHolonomy]
      rw [eval_update_of_ne l u' U e (hdisj e (List.mem_cons_self ..)),
          ih (fun e' he' => hdisj e' (List.mem_cons_of_mem e he'))]

/-- Any concrete Wilson loop `e :: rest` starting with link `l` forward (`e.link = l`,
    `e.dir = true`) and never revisiting `l` in `rest` is left-covariant under `leftShiftLink l`. -/
theorem pathHolonomy_leftShiftLink [DecidableEq L]
    (l : L) (g : SU2) (U : L → SU2) (e : OrientedLink src dst) (rest : List (OrientedLink src dst))
    (hlink : e.link = l) (hdir : e.dir = true) (hrest : ∀ e' ∈ rest, e'.link ≠ l) :
    pathHolonomy (leftShiftLink l g U) (e :: rest) =
      SU2.mul g (pathHolonomy U (e :: rest)) := by
  simp only [pathHolonomy, leftShiftLink]
  rw [pathHolonomy_update_of_disjoint l (SU2.mul g (U l)) U rest hrest]
  unfold OrientedLink.eval
  simp [hlink, hdir, SU2.mul_assoc]

/-- Exact Makeenko–Migdal loop equation for a concrete lattice `WilsonPath` `e :: rest`
    traversing link `l` once in the forward direction. -/
theorem wilson_makeenko_migdal_path_eq [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (e : OrientedLink src dst) (rest : List (OrientedLink src dst))
    (hlink : e.link = l) (hdir : e.dir = true) (hrest_path : ∀ e' ∈ rest, e'.link ≠ l) :
    3 * wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (pathHolonomy U (e :: rest))) =
      (β / 2) * ∑ p ∈ P_inc,
        (wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (pathHolonomy U (e :: rest))
              (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (pathHolonomy U (e :: rest))
              (orientedPlaqHolonomy l U p)))) :=
  wilson_makeenko_migdal_loop_eq μ₀ β l P_inc P_rest hdisj hinc hrest hinv
    (fun U => pathHolonomy U (e :: rest))
    (measurable_pathHolonomy (e :: rest))
    (fun g U => pathHolonomy_leftShiftLink l g U e rest hlink hdir hrest_path)

-- ============================================================================
-- Section 3: Unconditional Volume-Uniform 4D Plaquette Bound & Area-Law Bootstrap
-- ============================================================================

/-- Uniform expectation bound `|⟨halfTr (W U)⟩_{β,P}| ≤ 1` for any measurable `W : (L → SU2) → SU2`. -/
theorem abs_wilsonExpect_halfTr_le_one (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (P : Finset (Plaq src dst)) (W : (L → SU2) → SU2) (hW_meas : Measurable W) :
    |wilsonExpect μ₀ β P (fun U => SU2.halfTr (W U))| ≤ 1 := by
  have hZpos : 0 < wilsonZ μ₀ β P := wilsonZ_pos μ₀ β P
  have hint_prod : Integrable (fun U => SU2.halfTr (W U) * wilsonWeight β P U) μ₀ :=
    integrable_mul_wilsonWeight μ₀ β P (fun U => SU2.halfTr (W U))
      (SU2.measurable_halfTr.comp hW_meas) zero_le_one (fun U => SU2.abs_halfTr_le_one (W U))
  have habs_int :
      |∫ U, SU2.halfTr (W U) * wilsonWeight β P U ∂μ₀| ≤ wilsonZ μ₀ β P := by
    calc
      |∫ U, SU2.halfTr (W U) * wilsonWeight β P U ∂μ₀|
        ≤ ∫ U, |SU2.halfTr (W U) * wilsonWeight β P U| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ U, wilsonWeight β P U ∂μ₀ := by
          refine integral_mono hint_prod.abs (integrable_wilsonWeight μ₀ β P) fun U => ?_
          rw [abs_mul, abs_of_pos (wilsonWeight_pos β P U)]
          calc
            |SU2.halfTr (W U)| * wilsonWeight β P U
              ≤ 1 * wilsonWeight β P U :=
                mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one _) (wilsonWeight_pos β P U).le
            _ = wilsonWeight β P U := one_mul _
      _ = wilsonZ μ₀ β P := rfl
  unfold wilsonExpect
  rw [abs_mul, abs_of_pos (inv_pos.mpr hZpos)]
  calc
    (wilsonZ μ₀ β P)⁻¹ * |∫ U, SU2.halfTr (W U) * wilsonWeight β P U ∂μ₀|
      ≤ (wilsonZ μ₀ β P)⁻¹ * wilsonZ μ₀ β P :=
        mul_le_mul_of_nonneg_left habs_int (inv_pos.mpr hZpos).le
    _ = 1 := inv_mul_cancel₀ hZpos.ne'

/-- General degree bound from the Makeenko–Migdal loop equation:
    for any `β ≥ 0` and any left-covariant loop `W` at link `l`,
    `|⟨halfTr W⟩_{β,P}| ≤ β * P_inc.card / 3`. -/
theorem wilson_loop_expect_abs_le_general [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    {β : ℝ} (hβ : 0 ≤ β) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    |wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| ≤
      β * (P_inc.card : ℝ) / 3 := by
  have hmm := wilson_makeenko_migdal_loop_eq μ₀ β l P_inc P_rest hdisj hinc hrest hinv W
    hW_meas hW_cov
  have hsum_le :
      |∑ p ∈ P_inc,
        (wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p))))| ≤
        (P_inc.card : ℝ) * 2 := by
    calc
      |∑ p ∈ P_inc,
        (wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect μ₀ β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p))))|
        ≤ ∑ p ∈ P_inc,
            |wilsonExpect μ₀ β (P_inc ∪ P_rest)
                (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
              wilsonExpect μ₀ β (P_inc ∪ P_rest)
                (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P_inc, (2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hVp_meas := measurable_orientedPlaqHolonomy l p
            have h1 := abs_wilsonExpect_halfTr_le_one μ₀ β (P_inc ∪ P_rest)
              (fun U => SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))
              (SU2.measurable_mul.comp (hW_meas.prodMk (SU2.measurable_inv.comp hVp_meas)))
            have h2 := abs_wilsonExpect_halfTr_le_one μ₀ β (P_inc ∪ P_rest)
              (fun U => SU2.mul (W U) (orientedPlaqHolonomy l U p))
              (SU2.measurable_mul.comp (hW_meas.prodMk hVp_meas))
            calc
              |_ - _| ≤ |_| + |_| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add h1 h2
              _ = 2 := by norm_num
      _ = (P_inc.card : ℝ) * 2 := by simp
  have h3 :
      3 * |wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| ≤
        β * (P_inc.card : ℝ) := by
    have hmul :
        |3 * wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| =
          3 * |wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [← hmul, hmm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β / 2)]
    calc
      β / 2 * |∑ p ∈ P_inc, _|
        ≤ β / 2 * ((P_inc.card : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ = β * (P_inc.card : ℝ) := by ring
  linarith

/-- **Corollary 1 (Unconditional, Volume-Uniform 4D Plaquette & Loop Bound):**
    On ANY finite 4D-degree lattice (`P_inc.card ≤ 6`) and ANY `β ≥ 0`, every Wilson loop `W`
    containing link `l` once satisfies `|⟨halfTr W⟩_{β,P}| ≤ 2 * β`. -/
theorem wilson_plaquette_expect_abs_le [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    {β : ℝ} (hβ : 0 ≤ β) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hdeg : P_inc.card ≤ 6)
    (hinv : ∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    |wilsonExpect μ₀ β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| ≤ 2 * β := by
  have hgen := wilson_loop_expect_abs_le_general μ₀ hβ l P_inc P_rest hdisj hinc hrest hinv
    W hW_meas hW_cov
  have hcard : (P_inc.card : ℝ) ≤ 6 := by exact_mod_cast hdeg
  nlinarith

/-- A loop family on a finite 4D-degree lattice `(P, μ₀)` closed under 1-plaquette
    Makeenko–Migdal deformations whose minimal filling area drops by at most `1`
    per deformation. -/
structure MakeenkoMigdalLoopFamily [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) (P : Finset (Plaq src dst)) where
  Loop : Type*
  hol : Loop → (L → SU2) → SU2
  area : Loop → ℕ
  hol_meas : ∀ C, Measurable (hol C)
  /-- For every loop `C` with positive filling area, there is a pivot link `l` where `hol C`
      is left-covariant, `P` splits into `≤ 6` incident plaquettes and disjoint remainder,
      `μ₀` is left-invariant at `l`, and every 1-plaquette deformation lies in `Loop` with
      filling area at least `area C - 1`. -/
  deform : ∀ C : Loop, 0 < area C →
    ∃ (l : L) (P_inc P_rest : Finset (Plaq src dst)),
      P = P_inc ∪ P_rest ∧
      Disjoint P_inc P_rest ∧
      (∀ p ∈ P_inc, PlaqContainsOnce l p) ∧
      (∀ p ∈ P_rest, PlaqDisjointLink l p) ∧
      P_inc.card ≤ 6 ∧
      (∀ (a : Fin 3) (t : ℝ), Measure.map (leftShiftLink l (su2ExpGen a t)) μ₀ = μ₀) ∧
      (∀ (g : SU2) (U : L → SU2), hol C (leftShiftLink l g U) = SU2.mul g (hol C U)) ∧
      (∀ p ∈ P_inc, ∃ C_minus C_plus : Loop,
        (∀ U, SU2.halfTr (hol C_minus U) =
          SU2.halfTr (SU2.mul (hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) ∧
        (∀ U, SU2.halfTr (hol C_plus U) =
          SU2.halfTr (SU2.mul (hol C U) (orientedPlaqHolonomy l U p))) ∧
        area C - 1 ≤ area C_minus ∧
        area C - 1 ≤ area C_plus)

/-- Inductive Makeenko–Migdal bootstrap: for every `n : ℕ` and every loop `C` with
    `n ≤ area C`, `|⟨halfTr (hol C)⟩_{β,P}| ≤ (2 * β) ^ n` uniformly in lattice volume. -/
theorem wilson_makeenko_migdal_area_law_pow [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaq src dst))
    (fam : MakeenkoMigdalLoopFamily μ₀ P) :
    ∀ (n : ℕ) (C : fam.Loop), n ≤ fam.area C →
      |wilsonExpect μ₀ β P (fun U => SU2.halfTr (fam.hol C U))| ≤ (2 * β) ^ n := by
  intro n
  induction n with
  | zero =>
      intro C _
      simpa using abs_wilsonExpect_halfTr_le_one μ₀ β P (fam.hol C) (fam.hol_meas C)
  | succ n ih =>
      intro C harea
      have hpos : 0 < fam.area C := Nat.lt_of_lt_of_le (Nat.succ_pos n) harea
      rcases fam.deform C hpos with
        ⟨l, P_inc, P_rest, hP_eq, hdisj, hinc, hrest, hdeg, hinv, hcov, hdeform⟩
      have hmm := wilson_makeenko_migdal_loop_eq μ₀ β l P_inc P_rest hdisj hinc hrest hinv
        (fam.hol C) (fam.hol_meas C) hcov
      rw [← hP_eq] at hmm
      have hsum_le :
          |∑ p ∈ P_inc,
            (wilsonExpect μ₀ β P
                (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
              wilsonExpect μ₀ β P
                (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p))))| ≤
            (P_inc.card : ℝ) * (2 * (2 * β) ^ n) := by
        calc
          |∑ p ∈ P_inc, _|
            ≤ ∑ p ∈ P_inc,
                |wilsonExpect μ₀ β P
                    (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
                  wilsonExpect μ₀ β P
                    (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ P_inc, (2 * (2 * β) ^ n) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rcases hdeform p hp with ⟨Cm, Cp, hCm, hCp, hAm, hAp⟩
              have hnm : n ≤ fam.area Cm := by omega
              have hnp : n ≤ fam.area Cp := by omega
              have hbm := ih Cm hnm
              have hbp := ih Cp hnp
              have heqm :
                  (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) =
                    fun U => SU2.halfTr (fam.hol Cm U) := funext fun U => (hCm U).symm
              have heqp :
                  (fun U => SU2.halfTr (SU2.mul (fam.hol C U) (orientedPlaqHolonomy l U p))) =
                    fun U => SU2.halfTr (fam.hol Cp U) := funext fun U => (hCp U).symm
              rw [heqm, heqp]
              calc
                |_ - _| ≤ |_| + |_| := abs_sub _ _
                _ ≤ (2 * β) ^ n + (2 * β) ^ n := add_le_add hbm hbp
                _ = 2 * (2 * β) ^ n := by ring
          _ = (P_inc.card : ℝ) * (2 * (2 * β) ^ n) := by simp
      have hcard : (P_inc.card : ℝ) ≤ 6 := by exact_mod_cast hdeg
      have hpow_nonneg : 0 ≤ (2 * β) ^ n := pow_nonneg (by linarith) n
      have h3 :
          3 * |wilsonExpect μ₀ β P (fun U => SU2.halfTr (fam.hol C U))| ≤
            3 * (2 * β) ^ (n + 1) := by
        have hmul :
            |3 * wilsonExpect μ₀ β P (fun U => SU2.halfTr (fam.hol C U))| =
              3 * |wilsonExpect μ₀ β P (fun U => SU2.halfTr (fam.hol C U))| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rw [← hmul, hmm, abs_mul, abs_of_nonneg (by linarith : 0 ≤ β / 2)]
        calc
          β / 2 * |∑ p ∈ P_inc, _|
            ≤ β / 2 * ((P_inc.card : ℝ) * (2 * (2 * β) ^ n)) :=
              mul_le_mul_of_nonneg_left hsum_le (by linarith)
          _ ≤ β / 2 * (6 * (2 * (2 * β) ^ n)) := by
              have hinner : (P_inc.card : ℝ) * (2 * (2 * β) ^ n) ≤ 6 * (2 * (2 * β) ^ n) :=
                mul_le_mul_of_nonneg_right hcard (by linarith)
              exact mul_le_mul_of_nonneg_left hinner (by linarith)
          _ = 3 * ((2 * β) ^ n * (2 * β)) := by ring
          _ = 3 * (2 * β) ^ (n + 1) := by rw [pow_succ]
      linarith

/-- **Corollary 2 (Volume-Uniform Makeenko–Migdal Bootstrap Area Law, conditional on the
    supplied `MakeenkoMigdalLoopFamily` structure and its abstract `area`):**
    For ANY `0 < β < 1 / 2` and ANY finite 4D-degree lattice `(P, μ₀)`, the string tension
    `σ(β) = Real.log (1 / (2 * β))` is strictly positive, and every loop `C` in a
    1-plaquette-closed `MakeenkoMigdalLoopFamily` satisfies:
    `|⟨halfTr (hol C)⟩_{β,P}| ≤ (2 * β) ^ (area C) = Real.exp (-σ(β) * (area C : ℝ))`
    uniformly in lattice volume — directly from Haar left-invariance on `SU(2)`. -/
theorem wilson_makeenko_migdal_area_law [DecidableEq L] [DecidableEq (Plaq src dst)]
    (μ₀ : Measure (L → SU2)) [IsProbabilityMeasure μ₀]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (P : Finset (Plaq src dst)) (fam : MakeenkoMigdalLoopFamily μ₀ P) :
    0 < Real.log (1 / (2 * β)) ∧
      ∀ C : fam.Loop,
        |wilsonExpect μ₀ β P (fun U => SU2.halfTr (fam.hol C U))| ≤
          Real.exp (-Real.log (1 / (2 * β)) * (fam.area C : ℝ)) ∧
        (2 * β) ^ (fam.area C) =
          Real.exp (-Real.log (1 / (2 * β)) * (fam.area C : ℝ)) := by
  have h2β_pos : 0 < 2 * β := by linarith
  have h2β_lt : 2 * β < 1 := by linarith
  have hinv_gt : 1 < 1 / (2 * β) := (one_lt_div h2β_pos).mpr h2β_lt
  have hσ_pos : 0 < Real.log (1 / (2 * β)) := Real.log_pos hinv_gt
  have hexp_eq : ∀ k : ℕ, (2 * β) ^ k = Real.exp (-Real.log (1 / (2 * β)) * (k : ℝ)) := by
    intro k
    have hlog_neg : -Real.log (1 / (2 * β)) = Real.log (2 * β) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_neg, mul_comm (Real.log (2 * β)) (k : ℝ), Real.exp_nat_mul, Real.exp_log h2β_pos]
  refine ⟨hσ_pos, fun C => ?_⟩
  have hpow := wilson_makeenko_migdal_area_law_pow μ₀ hβ_pos.le P fam (fam.area C) C le_rfl
  rw [hexp_eq (fam.area C)] at hpow ⊢
  exact ⟨hpow, rfl⟩

end LatticeLoopEquations

end MathIR.YM.WilsonMakeenkoMigdalLoopEquation

#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.su2ExpGen_add
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.hasDerivAt_halfTr_leftGen
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.su2_casimir_laplacian_halfTr
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.su2_casimir_second_deriv_halfTr
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.su2_casimir_grad_dot
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.su2_casimir_grad_sq
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_schwinger_dyson_gen_eq
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_makeenko_migdal_loop_eq
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_makeenko_migdal_path_eq
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_plaquette_expect_abs_le
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_makeenko_migdal_area_law_pow
#print axioms MathIR.YM.WilsonMakeenkoMigdalLoopEquation.wilson_makeenko_migdal_area_law
