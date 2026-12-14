/-
  MathIR/YM/SU2WassersteinDobrushinWindowExpansion.lean
  -----------------------------------------------------
  Priority C Breakthrough — Sharp `W₁`-Dobrushin Formula on `SU(2) ≅ S³`
  Expanding the Unconditional 4D Wilson Mixing & Transfer-Gap Window from
  `β < 1/9` to `β < 1/(3√3) ≈ 0.19245` (Unfixed) and `β < √3/7 ≈ 0.24743`
  (4D Axial Gauge).
  Conditional: the single-link `S³` covariance-cap, Poincaré and `HasDerivAt` inputs, and
  the covariance-to-Neumann bound `hcov` of the transfer-gap theorems, are explicit
  hypotheses here (see `what_it_does_not_establish`); the window theorems on matrices
  are row-sum statements, and the transfer "mass gap" theorems concern an abstract
  self-adjoint `T` and vector `f` satisfying `hcov`.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package, targeted
  `import Mathlib.<Submodule>` only, zero `sorry`/`admit`/`axiom`/`native_decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  What IS formally proved in this module:
    1. **Exact `SU(2)` Staple-Perturbation Chordal Isometry
       (`staple_perturbation_chordal_isometry`):**
       Reusing `SU2` and `Quat4` from `WilsonUniformMixingAndRGBlocking`, defines
       the ambient Euclidean chordal distance `su2ChordalDist u v := ‖u - v‖_ℝ⁴`
       and proves via Euler's 4-square norm multiplicativity (`Quat4.normSq_mul`)
       that for ANY three links `u₂, u₃, u₄ ∈ SU(2)` forming a staple
       `S = u₂ * u₃ * u₄`, replacing ANY single link (`u₂ → u₂'`, `u₃ → u₃'`, or
       `u₄ → u₄'`) perturbs both `S` and `S⁻¹` (as well as staples with inverted
       links) with **EXACT chordal norm** `‖ΔS‖ = ‖u_k' - u_k‖` (constant `1`,
       NOT constant `2`!). Also verifies the exact Wilson plaquette inner-product
       identity `(u * s).re = ⟨u, s⁻¹⟩_ℝ⁴`.
    2. **Exact Single-Link `S³` Covariance-Cap & Poincaré `W₁`-Response Bound
       (`su2_w1_single_link_dobrushin_entry`, `su2_w1_staple_dobrushin_entry`):**
       Defines concrete Bochner-integral expectation `probExp`, variance `probVar`,
       and covariance `probCov` for any probability measure on `SU(2)`, proves
       Cauchy–Schwarz `|probCov ν f g| ≤ √(probVar ν f * probVar ν g)` directly,
       and proves via the Mean Value Theorem / FTC along the linear field path
       `H(t) = H + t ΔS` (`t ∈ [0, 1]`):
       under the `S³` covariance cap `Var_{μ_t}(u ↦ ⟨u, v⟩) ≤ (1/4) ‖v‖²` and the
       `S³` Poincaré inequality `Var_{μ_t}(f) ≤ (1/3) L²`,
         `|E_{H + ΔS}[f] - E_H[f]| ≤ (β / (2 * √3)) * L * ‖ΔS‖`.
       Combining with `staple_perturbation_chordal_isometry` yields the sharp
       `W₁`-Dobrushin interdependence entry `C^{W₁}_{ℓ,ℓ'} ≤ β / (2 * √3)` for
       every plaquette-neighbor `ℓ'` of `ℓ` (and `0` otherwise).
    3. **Exact 4D Unfixed & Axial-Gauge Neighbor Combinatorics and Window Expansion:**
       - Proves exact symmetry of the 4D plaquette-neighbor relation on `ℤ⁴`
         (`mem_neighborsOfLink_symm`), discharging column-sum symmetry without
         extra hypotheses.
       - **Unfixed 4D hypercubic lattice (`≤ 18` neighbors per link):**
         Row & column sums of `wilsonW1DobrushinMatrix Λ β` are `≤ 3 * √3 * β < 1`
         for ALL `0 < β < 1 / (3 * √3) ≈ 0.19245`
         (`wilson_4d_w1_dobrushin_unfixed_window`), strictly beating `1 / 9`
         (`w1_unfixed_window_strictly_beats_one_ninth`).
       - **4D axial-gauge lattice (`U_{x, 0} = 1`, spatial links `ℓ.2 ≠ 0`):**
         Proves `card_axialGauge_neighbors_le_14` directly on `ℤ⁴` (`2` temporal
         plaquettes × `1` spatial neighbor + `4` spatial plaquettes × `3` spatial
         neighbors `= 14`), giving row & column sums `≤ (7 / √3) * β < 1` for
         ALL `0 < β < √3 / 7 ≈ 0.24743`
         (`wilson_4d_w1_dobrushin_axial_gauge_window`), strictly beating
         `1 / (3 * √3)` (`w1_axial_window_strictly_beats_unfixed`).
    4. **Direct Bridge to Volume-Uniform Poincaré, Exponential Spatial Decay, and
       Observable-Sensitive Transfer-Matrix Mass Gap:**
       Plugs both `wilsonW1DobrushinMatrix` and `wilsonAxialW1DobrushinMatrix`
       directly into `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`,
       `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate`, and
       `LocalBlockTransferContraction.finite_range_dobrushin_gives_volume_uniform_transfer_gap`
       (which uses `observable_sensitive_transfer_gap_volume_uniform`), yielding:
       - Volume-uniform Poincaré constant & spectral gap for ALL `0 < β < 1/(3√3)`
         (unfixed) and ALL `0 < β < √3/7` (axial gauge);
       - Volume-uniform exponential decay of the `W₁`-Dobrushin Neumann series;
       - Volume-uniform observable-sensitive transfer-matrix mass gap `m_eff(β) > 0`
         on both expanded windows, independent of spatial volume `V`.

  what_it_does_not_establish:
    - Does NOT prove the two single-link `S³` spectral/covariance inputs
      (`Var_{μ_H}(⟨u, v⟩) ≤ (1/4) ‖v‖²` and `Var_{μ_H}(f) ≤ (1/3) L²` for
      `L`-Lipschitz `f` on `S³`) from the Riemannian Laplace–Beltrami operator or
      Bessel-function derivatives; they are taken as explicit hypotheses on the
      conditional measure family `μ_{H(t)}` in `su2_w1_single_link_dobrushin_entry`.
    - Does NOT discharge the differentiation-under-the-integral-sign identity
      `d/dt E_{H(t)}[f] = β * Cov_{H(t)}(f, ⟨u, ΔS⟩)` from Bochner measure theory
      on `SU(2)` (it is supplied as a `HasDerivAt` hypothesis on the path
      `t ↦ probExp (μ t) f`).
    - Does NOT discharge the Dobrushin–Marton `W₁`-covariance-to-Neumann bound
      linking `|⟪f V, (T V)^(2k) f V⟫|` to the `W₁`-Neumann series, nor does it
      extend the single-link mixing window to intermediate/weak coupling (`β ≥ 1`)
      or the continuum limit (`a ↓ 0`).
-/

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.WilsonUniformMixingAndRGBlocking
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.LocalBlockTransferContractionBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory
open MathIR.YM.WilsonUniformMixingAndRGBlocking
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.LocalBlockTransferContraction

namespace MathIR.YM.SU2WassersteinDobrushinWindowExpansion

-- ============================================================================
-- Section 1: Exact SU(2) Staple-Perturbation Chordal Isometry
-- ============================================================================

section SU2StapleChordalIsometry

/-- Componentwise difference of two quaternions in `ℝ⁴`. -/
def quatSub (x y : Quat4) : Quat4 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Standard Euclidean inner product on `ℝ⁴` for `Quat4`. -/
def quatInner (x y : Quat4) : ℝ :=
  x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d

/-- Euclidean chordal distance `‖u - v‖_ℝ⁴` on `SU(2) ≅ S³ ⊂ ℝ⁴`. -/
noncomputable def su2ChordalDist (u v : SU2) : ℝ :=
  Quat4.norm (quatSub (Quat4.ofSU2 u) (Quat4.ofSU2 v))

lemma quatSub_mul (x y z : Quat4) :
    Quat4.mul (quatSub x y) z = quatSub (Quat4.mul x z) (Quat4.mul y z) := by
  ext <;> simp only [Quat4.mul, quatSub] <;> ring

lemma quatMul_sub (x y z : Quat4) :
    Quat4.mul x (quatSub y z) = quatSub (Quat4.mul x y) (Quat4.mul x z) := by
  ext <;> simp only [Quat4.mul, quatSub] <;> ring

lemma quatMul_assoc (x y z : Quat4) :
    Quat4.mul (Quat4.mul x y) z = Quat4.mul x (Quat4.mul y z) := by
  ext <;> simp only [Quat4.mul] <;> ring

lemma quatNorm_nonneg (x : Quat4) : 0 ≤ Quat4.norm x :=
  Real.sqrt_nonneg _

lemma quatNorm_mul (x y : Quat4) :
    Quat4.norm (Quat4.mul x y) = Quat4.norm x * Quat4.norm y := by
  unfold Quat4.norm
  rw [Quat4.normSq_mul, Real.sqrt_mul (Quat4.normSq_nonneg x)]

lemma quatNorm_ofSU2 (u : SU2) : Quat4.norm (Quat4.ofSU2 u) = 1 := by
  unfold Quat4.norm
  rw [Quat4.normSq_ofSU2, Real.sqrt_one]

lemma su2ChordalDist_nonneg (u v : SU2) : 0 ≤ su2ChordalDist u v :=
  quatNorm_nonneg _

lemma su2ChordalDist_self (u : SU2) : su2ChordalDist u u = 0 := by
  unfold su2ChordalDist Quat4.norm Quat4.normSq quatSub
  simp

lemma su2ChordalDist_symm (u v : SU2) : su2ChordalDist u v = su2ChordalDist v u := by
  unfold su2ChordalDist Quat4.norm Quat4.normSq quatSub
  congr 1
  ring

/-- Group inversion `u ↦ u⁻¹` is an exact chordal isometry on `SU(2) ≅ S³`. -/
lemma su2ChordalDist_inv (u v : SU2) : su2ChordalDist u⁻¹ v⁻¹ = su2ChordalDist u v := by
  unfold su2ChordalDist Quat4.norm Quat4.normSq quatSub Quat4.ofSU2
  simp only [SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
  congr 1
  ring

/-- Exact Wilson plaquette half-trace inner-product identity:
    `(u * s).re = ⟨ofSU2 u, ofSU2 s⁻¹⟩_ℝ⁴`. -/
theorem su2_re_mul_eq_quatInner (u s : SU2) :
    (u * s).re = quatInner (Quat4.ofSU2 u) (Quat4.ofSU2 s⁻¹) := by
  unfold SU2.re quatInner Quat4.ofSU2
  simp only [SU2.mul_a, SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
  ring

/-- **Exact `SU(2)` Staple-Perturbation Chordal Isometry (`staple_perturbation_chordal_isometry`):**
    For any links `u₂, u₂', u₃, u₃', u₄, u₄' ∈ SU(2)` forming a 3-link staple
    `S = u₂ * u₃ * u₄`, replacing ANY single link perturbs `S` (and its conjugate
    `S⁻¹` entering the Wilson linear field `⟨u, S⁻¹⟩`) by a vector `ΔS ∈ ℝ⁴`
    whose exact Euclidean norm equals the chordal perturbation of that single link
    (constant `1`, NOT constant `2`). -/
theorem staple_perturbation_chordal_isometry
    (u₂ u₂' u₃ u₃' u₄ u₄' : SU2) :
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₂' u₂ ∧
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃' * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₃' u₃ ∧
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃ * u₄')) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₄' u₄ ∧
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)) =
      su2ChordalDist u₂' u₂ ∧
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃' * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)) =
      su2ChordalDist u₃' u₃ ∧
    Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃ * u₄')⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)) =
      su2ChordalDist u₄' u₄ := by
  have h1 : Quat4.norm (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₂' u₂ := by
    have hfac : quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄)) =
        Quat4.mul (quatSub (Quat4.ofSU2 u₂') (Quat4.ofSU2 u₂)) (Quat4.ofSU2 (u₃ * u₄)) := by
      simp only [SU2.mul_assoc, Quat4.ofSU2_mul, quatSub_mul]
    rw [hfac, quatNorm_mul, quatNorm_ofSU2, mul_one]
    rfl
  have h2 : Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃' * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₃' u₃ := by
    have hfac : quatSub (Quat4.ofSU2 (u₂ * u₃' * u₄)) (Quat4.ofSU2 (u₂ * u₃ * u₄)) =
        Quat4.mul (Quat4.ofSU2 u₂)
          (Quat4.mul (quatSub (Quat4.ofSU2 u₃') (Quat4.ofSU2 u₃)) (Quat4.ofSU2 u₄)) := by
      simp only [Quat4.ofSU2_mul, quatSub_mul, quatMul_sub, quatMul_assoc]
    rw [hfac, quatNorm_mul, quatNorm_mul, quatNorm_ofSU2, quatNorm_ofSU2, one_mul, mul_one]
    rfl
  have h3 : Quat4.norm (quatSub (Quat4.ofSU2 (u₂ * u₃ * u₄')) (Quat4.ofSU2 (u₂ * u₃ * u₄))) =
      su2ChordalDist u₄' u₄ := by
    have hfac : quatSub (Quat4.ofSU2 (u₂ * u₃ * u₄')) (Quat4.ofSU2 (u₂ * u₃ * u₄)) =
        Quat4.mul (Quat4.ofSU2 (u₂ * u₃)) (quatSub (Quat4.ofSU2 u₄') (Quat4.ofSU2 u₄)) := by
      simp only [Quat4.ofSU2_mul, quatMul_sub]
    rw [hfac, quatNorm_mul, quatNorm_ofSU2, one_mul]
    rfl
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simpa [su2ChordalDist] using (su2ChordalDist_inv (u₂' * u₃ * u₄) (u₂ * u₃ * u₄)).trans h1
  · simpa [su2ChordalDist] using (su2ChordalDist_inv (u₂ * u₃' * u₄) (u₂ * u₃ * u₄)).trans h2
  · simpa [su2ChordalDist] using (su2ChordalDist_inv (u₂ * u₃ * u₄') (u₂ * u₃ * u₄)).trans h3

end SU2StapleChordalIsometry

-- ============================================================================
-- Section 2: Exact Single-Link S³ Covariance-Cap & Poincaré W₁-Response Bound
-- ============================================================================

section SingleLinkW1Response

/-- Expectation `E_ν[f] = ∫ u, f u ∂ν` on `SU(2)`. -/
noncomputable def probExp (ν : Measure SU2) (f : SU2 → ℝ) : ℝ :=
  ∫ u, f u ∂ν

/-- Variance `Var_ν(f) = ∫ u, (f u - E_ν[f])² ∂ν` on `SU(2)`. -/
noncomputable def probVar (ν : Measure SU2) (f : SU2 → ℝ) : ℝ :=
  ∫ u, (f u - probExp ν f) ^ 2 ∂ν

/-- Covariance `Cov_ν(f, g) = ∫ u, (f u - E_ν[f]) * (g u - E_ν[g]) ∂ν` on `SU(2)`. -/
noncomputable def probCov (ν : Measure SU2) (f g : SU2 → ℝ) : ℝ :=
  ∫ u, (f u - probExp ν f) * (g u - probExp ν g) ∂ν

/-- `L`-Lipschitz condition with respect to the `SU(2)` chordal distance. -/
def IsSU2Lipschitz (L : ℝ) (f : SU2 → ℝ) : Prop :=
  ∀ u v : SU2, |f u - f v| ≤ L * su2ChordalDist u v

lemma probVar_nonneg (ν : Measure SU2) (f : SU2 → ℝ) : 0 ≤ probVar ν f :=
  integral_nonneg fun u => sq_nonneg (f u - probExp ν f)

/-- **Cauchy–Schwarz Inequality for Concrete `SU(2)` Measure Covariance:**
    For any measure `ν` on `SU(2)` and observables `f, g` with integrable centered
    squares and product, `|Cov_ν(f, g)| ≤ √(Var_ν(f) * Var_ν(g))`. -/
theorem abs_probCov_le_sqrt_var_mul_var (ν : Measure SU2) (f g : SU2 → ℝ)
    (hf2 : Integrable (fun u => (f u - probExp ν f) ^ 2) ν)
    (hg2 : Integrable (fun u => (g u - probExp ν g) ^ 2) ν)
    (hfg : Integrable (fun u => (f u - probExp ν f) * (g u - probExp ν g)) ν) :
    |probCov ν f g| ≤ Real.sqrt (probVar ν f * probVar ν g) := by
  set a : ℝ := probVar ν f
  set b : ℝ := probCov ν f g
  set d : ℝ := probVar ν g
  have ha_nn : 0 ≤ a := probVar_nonneg ν f
  have hd_nn : 0 ≤ d := probVar_nonneg ν g
  have hquad : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * d := by
    intro s
    have hpt : (fun u => ((f u - probExp ν f) + s * (g u - probExp ν g)) ^ 2) =
        fun u => (f u - probExp ν f) ^ 2 +
          (2 * s) * ((f u - probExp ν f) * (g u - probExp ν g)) +
          s ^ 2 * (g u - probExp ν g) ^ 2 := by
      funext u; ring
    have hnn : 0 ≤ ∫ u, ((f u - probExp ν f) + s * (g u - probExp ν g)) ^ 2 ∂ν :=
      integral_nonneg fun u => sq_nonneg _
    have h12 : Integrable (fun u => (f u - probExp ν f) ^ 2 +
        (2 * s) * ((f u - probExp ν f) * (g u - probExp ν g))) ν :=
      hf2.add (hfg.const_mul (2 * s))
    have hval : ∫ u, ((f u - probExp ν f) + s * (g u - probExp ν g)) ^ 2 ∂ν =
        a + 2 * s * b + s ^ 2 * d := by
      rw [hpt, integral_add h12 (hg2.const_mul (s ^ 2)),
        integral_add hf2 (hfg.const_mul (2 * s)), integral_const_mul, integral_const_mul]
      rfl
    linarith
  have hcs_sq : b ^ 2 ≤ a * d := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hb0 : b = 0 := by
        by_contra hne
        have hs := hquad (-(a + 1) / (2 * b))
        rw [← hd0, mul_zero, add_zero] at hs
        have hcancel : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
          field_simp [hne]
        linarith
      rw [hb0, ← hd0]
      norm_num
    · have hs := hquad (-b / d)
      have hsimp : a + 2 * (-b / d) * b + (-b / d) ^ 2 * d = (a * d - b ^ 2) / d := by
        field_simp [ne_of_gt hd_pos]
        ring
      rw [hsimp] at hs
      have hnum : 0 ≤ a * d - b ^ 2 := by
        have hmul := mul_nonneg hs (le_of_lt hd_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hd_pos)] at hmul
      linarith
  have habs_sq : |b| ^ 2 ≤ a * d := by simpa [sq_abs] using hcs_sq
  exact Real.le_sqrt_of_sq_le habs_sq

/-- **Exact Single-Link `S³` Covariance-Cap & Poincaré `W₁`-Response Bound
    (`su2_w1_single_link_dobrushin_entry`):**
    Along a conditional single-link path `μ t` (`t ∈ [0, 1]`, corresponding to
    `dμ_{H + t ΔS}(u) ∝ exp(β ⟨u, H + t ΔS⟩) dH(u)`), if:
      - `d/dt E_{μ_t}[f] = β * Cov_{μ_t}(f, u ↦ ⟨u, ΔS⟩)` on `(0, 1)` and
        `t ↦ E_{μ_t}[f]` is continuous on `[0, 1]`,
      - the `S³` covariance cap holds:
        `Var_{μ_t}(u ↦ ⟨u, ΔS⟩) ≤ (1 / 4) * ‖ΔS‖²`, and
      - the `S³` Poincaré inequality holds for `L`-Lipschitz `f` (`L ≥ 0`):
        `Var_{μ_t}(f) ≤ (1 / 3) * L²`,
    then:
      `|E_{μ_1}[f] - E_{μ_0}[f]| ≤ (β / (2 * √3)) * L * ‖ΔS‖`. -/
theorem su2_w1_single_link_dobrushin_entry
    (μ : ℝ → Measure SU2) (ΔS : Quat4) (f : SU2 → ℝ)
    {β L : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hcont : ContinuousOn (fun t => probExp (μ t) f) (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => probExp (μ s) f)
        (β * probCov (μ t) f (fun u => quatInner (Quat4.ofSU2 u) ΔS)) t)
    (hf2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u => (f u - probExp (μ t) f) ^ 2) (μ t))
    (hg2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u =>
        (quatInner (Quat4.ofSU2 u) ΔS -
          probExp (μ t) (fun u => quatInner (Quat4.ofSU2 u) ΔS)) ^ 2) (μ t))
    (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u =>
        (f u - probExp (μ t) f) *
        (quatInner (Quat4.ofSU2 u) ΔS -
          probExp (μ t) (fun u => quatInner (Quat4.ofSU2 u) ΔS))) (μ t))
    (hcov_cap : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      probVar (μ t) (fun u => quatInner (Quat4.ofSU2 u) ΔS) ≤ (1 / 4 : ℝ) * Quat4.normSq ΔS)
    (hpoincare : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      probVar (μ t) f ≤ (1 / 3 : ℝ) * L ^ 2) :
    |probExp (μ 1) f - probExp (μ 0) f| ≤
      (β / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS := by
  -- Apply the Mean Value Theorem on `[0, 1]`.
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => probExp (μ t) f)
    (fun t => β * probCov (μ t) f (fun u => quatInner (Quat4.ofSU2 u) ΔS))
    (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have hdiff : probExp (μ 1) f - probExp (μ 0) f =
      β * probCov (μ c) f (fun u => quatInner (Quat4.ofSU2 u) ΔS) := by
    simpa using hslope.symm
  rw [hdiff, abs_mul, abs_of_nonneg hβ]
  have hcs := abs_probCov_le_sqrt_var_mul_var (μ c) f
    (fun u => quatInner (Quat4.ofSU2 u) ΔS) (hf2 c hc) (hg2 c hc) (hfg c hc)
  have hprod : probVar (μ c) f * probVar (μ c) (fun u => quatInner (Quat4.ofSU2 u) ΔS) ≤
      ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * Quat4.normSq ΔS) :=
    mul_le_mul (hpoincare c hc) (hcov_cap c hc)
      (probVar_nonneg _ _) (by positivity)
  have hsqrt_le : Real.sqrt (probVar (μ c) f *
      probVar (μ c) (fun u => quatInner (Quat4.ofSU2 u) ΔS)) ≤
      (1 / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS := by
    have hsqrt_eq : Real.sqrt (((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * Quat4.normSq ΔS)) =
        (1 / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hns : (Quat4.norm ΔS) ^ 2 = Quat4.normSq ΔS :=
        Real.sq_sqrt (Quat4.normSq_nonneg ΔS)
      have hsq : ((1 / 3 : ℝ) * L ^ 2) * ((1 / 4 : ℝ) * Quat4.normSq ΔS) =
          ((1 / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS) ^ 2 := by
        have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        rw [← hns]
        field_simp [hsqrt3_ne]
        rw [h3]
        ring
      rw [hsq, Real.sqrt_sq (by positivity [quatNorm_nonneg ΔS])]
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt hprod
  have hcov_le : |probCov (μ c) f (fun u => quatInner (Quat4.ofSU2 u) ΔS)| ≤
      (1 / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS :=
    le_trans hcs hsqrt_le
  calc
    β * |probCov (μ c) f (fun u => quatInner (Quat4.ofSU2 u) ΔS)|
        ≤ β * ((1 / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS) :=
          mul_le_mul_of_nonneg_left hcov_le hβ
    _ = (β / (2 * Real.sqrt 3)) * L * Quat4.norm ΔS := by ring

/-- **Sharp Single-Link Staple `W₁`-Dobrushin Entry (`C^{W₁}_{ℓ,ℓ'} ≤ β / (2 * √3)`):**
    Plugging the exact staple chordal isometry (`staple_perturbation_chordal_isometry`)
    into `su2_w1_single_link_dobrushin_entry`: perturbing a single link `u₂ → u₂'`
    of a staple `S = u₂ * u₃ * u₄` (entering the Wilson field as `S⁻¹`) moves the
    expectation of any `L`-Lipschitz observable `f : SU(2) → ℝ` by at most
    `(β / (2 * √3)) * L * su2ChordalDist u₂' u₂` (so for `1`-Lipschitz `f`, the
    `W₁`-Dobrushin entry is `≤ β / (2 * √3)`). -/
theorem su2_w1_staple_dobrushin_entry
    (μ : ℝ → Measure SU2) (u₂ u₂' u₃ u₄ : SU2) (f : SU2 → ℝ)
    {β L : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hcont : ContinuousOn (fun t => probExp (μ t) f) (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => probExp (μ s) f)
        (β * probCov (μ t) f (fun u =>
          quatInner (Quat4.ofSU2 u)
            (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)))) t)
    (hf2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u => (f u - probExp (μ t) f) ^ 2) (μ t))
    (hg2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u =>
        (quatInner (Quat4.ofSU2 u)
            (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)) -
          probExp (μ t) (fun u => quatInner (Quat4.ofSU2 u)
            (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)))) ^ 2) (μ t))
    (hfg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun u =>
        (f u - probExp (μ t) f) *
        (quatInner (Quat4.ofSU2 u)
            (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)) -
          probExp (μ t) (fun u => quatInner (Quat4.ofSU2 u)
            (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹))))) (μ t))
    (hcov_cap : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      probVar (μ t) (fun u => quatInner (Quat4.ofSU2 u)
        (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹))) ≤
        (1 / 4 : ℝ) * Quat4.normSq
          (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹)))
    (hpoincare : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      probVar (μ t) f ≤ (1 / 3 : ℝ) * L ^ 2) :
    |probExp (μ 1) f - probExp (μ 0) f| ≤
      (β / (2 * Real.sqrt 3)) * L * su2ChordalDist u₂' u₂ := by
  have hmain := su2_w1_single_link_dobrushin_entry μ
    (quatSub (Quat4.ofSU2 (u₂' * u₃ * u₄)⁻¹) (Quat4.ofSU2 (u₂ * u₃ * u₄)⁻¹))
    f hβ hL hcont hderiv hf2 hg2 hfg hcov_cap hpoincare
  have hiso := (staple_perturbation_chordal_isometry u₂ u₂' u₃ u₃ u₄ u₄).2.2.2.1
  rwa [hiso] at hmain

end SingleLinkW1Response

-- ============================================================================
-- Section 3: Exact 4D Plaquette-Neighbor Symmetry, Axial-Gauge Combinatorics
--            (≤ 14 Neighbors), and Expanded W₁-Dobrushin Windows
-- ============================================================================

section Lattice4DW1Windows

/-- Exact characterization: `p ∈ plaquettesOfLink ℓ ↔ ℓ ∈ plaqLinks p`.
    (Discharges symmetry of `neighborsOfLink` on `ℤ⁴` with zero extra hypotheses.) -/
theorem mem_plaquettesOfLink_iff (ℓ : Link4D) (p : Plaq4D) :
    p ∈ plaquettesOfLink ℓ ↔ ℓ ∈ plaqLinks p := by
  constructor
  · exact mem_plaqLinks_of_mem_plaquettesOfLink ℓ
  · intro hmem
    unfold plaquettesOfLink
    rw [Finset.mem_image]
    unfold plaqLinks at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hshift_back : ∀ (x : Site4D) (ρ : Dir4), shiftSite (shiftSite x ρ 1) ρ (-1) = x := by
      intro x ρ
      rw [shiftSite_add]
      have h0 : (1 : ℤ) + (-1) = 0 := by norm_num
      rw [h0, shiftSite_zero]
    rcases hmem with rfl | rfl | rfl | rfl
    · -- `ℓ = (p.base, p.μ)`: `ν = p.ν`, `fwd = true`
      have hne : p.ν ≠ p.μ := ne_of_gt p.hμν
      refine ⟨⟨⟨p.ν, true⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [incidentPlaq, ↓reduceIte, mkPlaq, p.hμν, ↓reduceDIte]
    · -- `ℓ = (shiftSite p.base p.μ 1, p.ν)`: `ν = p.μ`, `fwd = false`
      have hne : p.μ ≠ p.ν := ne_of_lt p.hμν
      have hnlt : ¬ p.ν < p.μ := not_lt.mpr (le_of_lt p.hμν)
      refine ⟨⟨⟨p.μ, false⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [incidentPlaq, Bool.false_eq_true, ↓reduceIte, mkPlaq, hnlt, ↓reduceDIte, hshift_back]
    · -- `ℓ = (shiftSite p.base p.ν 1, p.μ)`: `ν = p.ν`, `fwd = false`
      have hne : p.ν ≠ p.μ := ne_of_gt p.hμν
      refine ⟨⟨⟨p.ν, false⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [incidentPlaq, Bool.false_eq_true, ↓reduceIte, mkPlaq, p.hμν, ↓reduceDIte, hshift_back]
    · -- `ℓ = (p.base, p.ν)`: `ν = p.μ`, `fwd = true`
      have hne : p.μ ≠ p.ν := ne_of_lt p.hμν
      have hnlt : ¬ p.ν < p.μ := not_lt.mpr (le_of_lt p.hμν)
      refine ⟨⟨⟨p.μ, true⟩, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Finset.mem_univ _⟩⟩,
        Finset.mem_attach _ _, ?_⟩
      simp only [incidentPlaq, ↓reduceIte, mkPlaq, hnlt, ↓reduceDIte]

/-- Exact symmetry of the 4D plaquette-neighbor relation on `ℤ⁴`. -/
theorem mem_neighborsOfLink_symm (ℓ ℓ' : Link4D) :
    ℓ' ∈ neighborsOfLink ℓ ↔ ℓ ∈ neighborsOfLink ℓ' := by
  unfold neighborsOfLink
  simp only [Finset.mem_biUnion, Finset.mem_erase, mem_plaquettesOfLink_iff]
  constructor
  · rintro ⟨p, hℓ, hne, hℓ'⟩
    exact ⟨p, hℓ', hne.symm, hℓ⟩
  · rintro ⟨p, hℓ', hne, hℓ⟩
    exact ⟨p, hℓ, hne.symm, hℓ'⟩

/-- In 4D axial gauge (`U_{x, 0} = 1`), the unfixed spatial neighbors of a link `ℓ`
    are those plaquette-neighbors `ℓ' ∈ neighborsOfLink ℓ` with `ℓ'.2 ≠ 0`. -/
noncomputable def axialGaugeNeighbors (ℓ : Link4D) : Finset Link4D :=
  (neighborsOfLink ℓ).filter (fun e => e.2 ≠ 0)

theorem mem_axialGaugeNeighbors_symm {ℓ ℓ' : Link4D} (hℓ : ℓ.2 ≠ 0) (hℓ' : ℓ'.2 ≠ 0) :
    ℓ' ∈ axialGaugeNeighbors ℓ ↔ ℓ ∈ axialGaugeNeighbors ℓ' := by
  unfold axialGaugeNeighbors
  simp only [Finset.mem_filter]
  constructor
  · intro h; exact ⟨(mem_neighborsOfLink_symm ℓ ℓ').mp h.1, hℓ⟩
  · intro h; exact ⟨(mem_neighborsOfLink_symm ℓ ℓ').mpr h.1, hℓ'⟩

/-- Every temporal plaquette (`p.μ = 0`) containing a spatial link `ℓ` (`ℓ.2 ≠ 0`)
    contributes at most `1` other spatial link (the opposite spatial link across
    the temporal plaquette, since both temporal links are fixed to `1`). -/
lemma card_temporal_plaq_spatial_neighbors_le_one (p : Plaq4D) (ℓ : Link4D)
    (hp0 : p.μ = 0) (hℓ_in : ℓ ∈ plaqLinks p) (hℓ_sp : ℓ.2 ≠ 0) :
    (((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0)).card ≤ 1 := by
  have hsub : (plaqLinks p).filter (fun e => e.2 ≠ 0) ⊆
      {(shiftSite p.base p.μ 1, p.ν), (p.base, p.ν)} := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hmem, hne0⟩
    unfold plaqLinks at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact absurd hp0 hne0
    · simp
    · exact absurd hp0 hne0
    · simp
  have hcard2 : ((plaqLinks p).filter (fun e => e.2 ≠ 0)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
  have hℓ_filt : ℓ ∈ (plaqLinks p).filter (fun e => e.2 ≠ 0) :=
    Finset.mem_filter.mpr ⟨hℓ_in, hℓ_sp⟩
  have heq : ((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0) =
      ((plaqLinks p).filter (fun e => e.2 ≠ 0)).erase ℓ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem hℓ_filt]
  omega

/-- **Exact 4D Axial-Gauge Neighbor Count (`card_axialGauge_neighbors_le_14`):**
    In 4D axial gauge (`U_{x, 0} = 1`), every spatial link `ℓ = (x, μ)` (`μ ≠ 0`)
    has at most `14` unfixed spatial plaquette-neighbors:
      `2` temporal plaquettes × `1` spatial neighbor + `4` spatial plaquettes ×
      `3` spatial neighbors = `14`. -/
theorem card_axialGauge_neighbors_le_14 (ℓ : Link4D) (hℓ : ℓ.2 ≠ 0) :
    (axialGaugeNeighbors ℓ).card ≤ 14 := by
  set tempP : Finset Plaq4D := (plaquettesOfLink ℓ).filter (fun p => p.μ = 0)
  set spatP : Finset Plaq4D := (plaquettesOfLink ℓ).filter (fun p => p.μ ≠ 0)
  have htemp_card : tempP.card ≤ 2 := by
    have hsub : tempP ⊆ (Finset.univ : Finset Bool).image
        (fun fwd => incidentPlaq ℓ 0 hℓ.symm fwd) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_in, hp0⟩
      unfold plaquettesOfLink at hp_in
      rcases Finset.mem_image.mp hp_in with ⟨⟨⟨ν, fwd⟩, hmem⟩, _, rfl⟩
      have hν_eq : ν = 0 := by
        have hlt_or : ℓ.2 < ν ∨ ¬ ℓ.2 < ν := em _
        rcases hlt_or with hlt | hnlt
        · exfalso
          cases fwd <;> simp [incidentPlaq, mkPlaq, hlt] at hp0
          · exact hℓ hp0
          · exact hℓ hp0
        · cases fwd <;> simp [incidentPlaq, mkPlaq, hnlt] at hp0 <;> exact hp0
      subst hν_eq
      exact Finset.mem_image.mpr ⟨fwd, Finset.mem_univ _, rfl⟩
    calc
      tempP.card ≤ ((Finset.univ : Finset Bool).image
          (fun fwd => incidentPlaq ℓ 0 hℓ.symm fwd)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_image_le
      _ = 2 := by decide
  have hspat_card : spatP.card ≤ 4 := by
    let dirs : Finset Dir4 := Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2 ∧ ν ≠ 0)
    have hsub : spatP ⊆ (dirs.product (Finset.univ : Finset Bool)).attach.image
        (fun ⟨⟨ν, fwd⟩, hmem⟩ =>
          incidentPlaq ℓ ν (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2.1 fwd) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_in, hpne0⟩
      unfold plaquettesOfLink at hp_in
      rcases Finset.mem_image.mp hp_in with ⟨⟨⟨ν, fwd⟩, hmem⟩, _, rfl⟩
      have hνneℓ : ν ≠ ℓ.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      have hνne0 : ν ≠ 0 := by
        intro hν0
        subst hν0
        have hnlt : ¬ ℓ.2 < (0 : Dir4) := by
          intro hlt
          exact Nat.not_lt_zero _ hlt
        cases fwd <;> simp [incidentPlaq, mkPlaq, hnlt] at hpne0
      have hmem' : (ν, fwd) ∈ dirs.product (Finset.univ : Finset Bool) :=
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hνneℓ, hνne0⟩, Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨⟨⟨ν, fwd⟩, hmem'⟩, Finset.mem_attach _ _, rfl⟩
    have hdirs_card : dirs.card = 2 := by
      have h1 : dirs = (Finset.univ.erase (0 : Dir4)).erase ℓ.2 := by
        ext ν; simp [dirs, and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ (0 : Dir4))]
      decide
    calc
      spatP.card ≤ ((dirs.product (Finset.univ : Finset Bool)).attach.image _).card :=
            Finset.card_le_card hsub
      _ ≤ (dirs.product (Finset.univ : Finset Bool)).attach.card := Finset.card_image_le
      _ = dirs.card * (Finset.univ : Finset Bool).card := by
            rw [Finset.card_attach]
            exact Finset.card_product dirs (Finset.univ : Finset Bool)
      _ = 2 * 2 := by rw [hdirs_card]; decide
      _ = 4 := by norm_num
  have hdecomp : axialGaugeNeighbors ℓ ⊆
      (tempP.biUnion (fun p => ((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0))) ∪
      (spatP.biUnion (fun p => ((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0))) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hnb, hene0⟩
    rcases Finset.mem_biUnion.mp hnb with ⟨p, hp, he_er⟩
    by_cases hp0 : p.μ = 0
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp0⟩,
          Finset.mem_filter.mpr ⟨he_er, hene0⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp0⟩,
          Finset.mem_filter.mpr ⟨he_er, hene0⟩⟩)
  have h1 : (tempP.biUnion (fun p => ((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0))).card ≤ 2 := by
    calc
      (tempP.biUnion _).card
          ≤ ∑ p ∈ tempP, (((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ tempP, 1 := Finset.sum_le_sum fun p hp =>
            card_temporal_plaq_spatial_neighbors_le_one p ℓ
              (Finset.mem_filter.mp hp).2
              (mem_plaqLinks_of_mem_plaquettesOfLink ℓ (Finset.mem_filter.mp hp).1) hℓ
      _ = tempP.card := by simp
      _ ≤ 2 := htemp_card
  have h2 : (spatP.biUnion (fun p => ((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0))).card ≤ 12 := by
    calc
      (spatP.biUnion _).card
          ≤ ∑ p ∈ spatP, (((plaqLinks p).erase ℓ).filter (fun e => e.2 ≠ 0)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ p ∈ spatP, ((plaqLinks p).erase ℓ).card :=
            Finset.sum_le_sum fun p _ => Finset.card_filter_le _ _
      _ ≤ ∑ _p ∈ spatP, 3 := Finset.sum_le_sum fun p hp =>
            card_plaqLinks_erase_le_three p ℓ
              (mem_plaqLinks_of_mem_plaquettesOfLink ℓ (Finset.mem_filter.mp hp).1)
      _ = spatP.card * 3 := by simp
      _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 hspat_card
      _ = 12 := by norm_num
  exact le_trans (Finset.card_le_card hdecomp) (le_trans (Finset.card_union_le _ _) (by omega))

/-- **Unfixed 4D `W₁`-Dobrushin Matrix** with sharp entry `β / (2 * √3)` on
    plaquette-neighbors and `0` otherwise. -/
noncomputable def wilsonW1DobrushinMatrix {N : ℕ} (Λ : Fin N → Link4D) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if Λ j ∈ neighborsOfLink (Λ i) then β / (2 * Real.sqrt 3) else 0

/-- **4D Axial-Gauge `W₁`-Dobrushin Matrix** with sharp entry `β / (2 * √3)` on
    unfixed spatial plaquette-neighbors (`axialGaugeNeighbors`) and `0` otherwise. -/
noncomputable def wilsonAxialW1DobrushinMatrix {N : ℕ} (Λ : Fin N → Link4D) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if Λ j ∈ axialGaugeNeighbors (Λ i) then β / (2 * Real.sqrt 3) else 0

lemma wilsonW1DobrushinMatrix_nonneg {N : ℕ} (Λ : Fin N → Link4D) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ i j, 0 ≤ wilsonW1DobrushinMatrix Λ β i j := by
  intro i j
  unfold wilsonW1DobrushinMatrix
  split_ifs
  · positivity
  · exact le_rfl

lemma wilsonAxialW1DobrushinMatrix_nonneg {N : ℕ} (Λ : Fin N → Link4D) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ i j, 0 ≤ wilsonAxialW1DobrushinMatrix Λ β i j := by
  intro i j
  unfold wilsonAxialW1DobrushinMatrix
  split_ifs
  · positivity
  · exact le_rfl

/-- **Unfixed 4D `W₁`-Dobrushin Row-Sum Bound (`≤ 3 * √3 * β`):**
    Uniform in lattice volume `N = |Λ|` and boundary conditions. -/
theorem wilsonW1DobrushinMatrix_row_sum_le {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) :
    ∑ j : Fin N, wilsonW1DobrushinMatrix Λ β i j ≤ 3 * Real.sqrt 3 * β := by
  unfold wilsonW1DobrushinMatrix
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card ≤ 18 := by
    have hinj := Finset.card_image_of_injective
      (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))) hΛ
    have hsub : (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).image Λ ⊆
        neighborsOfLink (Λ i) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc
      (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card
          = ((Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).image Λ).card :=
            hinj.symm
      _ ≤ (neighborsOfLink (Λ i)).card := Finset.card_le_card hsub
      _ ≤ 18 := card_neighborsOfLink_le_18 (Λ i)
  have hcast : ((Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card : ℝ) ≤ 18 := by
    exact_mod_cast hcard
  have h18_eq : (18 : ℝ) * (β / (2 * Real.sqrt 3)) = 3 * Real.sqrt 3 * β := by
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hsqrt3_ne]
    nlinarith [h3]
  rw [← h18_eq]
  exact mul_le_mul_of_nonneg_right hcast (by positivity)

/-- **Unfixed 4D `W₁`-Dobrushin Column-Sum Bound (`≤ 3 * √3 * β`):**
    Discharged automatically via `mem_neighborsOfLink_symm`. -/
theorem wilsonW1DobrushinMatrix_col_sum_le {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) {β : ℝ} (hβ : 0 ≤ β) (j : Fin N) :
    ∑ i : Fin N, wilsonW1DobrushinMatrix Λ β i j ≤ 3 * Real.sqrt 3 * β := by
  have heq : ∑ i : Fin N, wilsonW1DobrushinMatrix Λ β i j =
      ∑ i : Fin N, wilsonW1DobrushinMatrix Λ β j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wilsonW1DobrushinMatrix
    simp [mem_neighborsOfLink_symm]
  rw [heq]
  exact wilsonW1DobrushinMatrix_row_sum_le hΛ hβ j

/-- **4D Axial-Gauge `W₁`-Dobrushin Row-Sum Bound (`≤ (7 / √3) * β`):**
    For any injective spatial sublattice `Λ : Fin N → Link4D` (`∀ i, (Λ i).2 ≠ 0`),
    uniform in lattice volume `N = |Λ|` and boundary conditions. -/
theorem wilsonAxialW1DobrushinMatrix_row_sum_le {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) (hsp : ∀ i : Fin N, (Λ i).2 ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) :
    ∑ j : Fin N, wilsonAxialW1DobrushinMatrix Λ β i j ≤ (7 / Real.sqrt 3) * β := by
  unfold wilsonAxialW1DobrushinMatrix
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin N => Λ j ∈ axialGaugeNeighbors (Λ i))).card ≤ 14 := by
    have hinj := Finset.card_image_of_injective
      (Finset.univ.filter (fun j : Fin N => Λ j ∈ axialGaugeNeighbors (Λ i))) hΛ
    have hsub : (Finset.univ.filter (fun j : Fin N => Λ j ∈ axialGaugeNeighbors (Λ i))).image Λ ⊆
        axialGaugeNeighbors (Λ i) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc
      (Finset.univ.filter (fun j : Fin N => Λ j ∈ axialGaugeNeighbors (Λ i))).card
          = ((Finset.univ.filter (fun j : Fin N => Λ j ∈ axialGaugeNeighbors (Λ i))).image Λ).card :=
            hinj.symm
      _ ≤ (axialGaugeNeighbors (Λ i)).card := Finset.card_le_card hsub
      _ ≤ 14 := card_axialGauge_neighbors_le_14 (Λ i) (hsp i)
  have hcast : ((Finset.univ.filter (fun j : Fin N =>
      Λ j ∈ axialGaugeNeighbors (Λ i))).card : ℝ) ≤ 14 := by
    exact_mod_cast hcard
  have h14_eq : (14 : ℝ) * (β / (2 * Real.sqrt 3)) = (7 / Real.sqrt 3) * β := by
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsqrt3_ne]
    ring
  rw [← h14_eq]
  exact mul_le_mul_of_nonneg_right hcast (by positivity)

/-- **4D Axial-Gauge `W₁`-Dobrushin Column-Sum Bound (`≤ (7 / √3) * β`):**
    Discharged automatically via `mem_axialGaugeNeighbors_symm`. -/
theorem wilsonAxialW1DobrushinMatrix_col_sum_le {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) (hsp : ∀ i : Fin N, (Λ i).2 ≠ 0)
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin N) :
    ∑ i : Fin N, wilsonAxialW1DobrushinMatrix Λ β i j ≤ (7 / Real.sqrt 3) * β := by
  have heq : ∑ i : Fin N, wilsonAxialW1DobrushinMatrix Λ β i j =
      ∑ i : Fin N, wilsonAxialW1DobrushinMatrix Λ β j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wilsonAxialW1DobrushinMatrix
    simp [mem_axialGaugeNeighbors_symm (hsp i) (hsp j)]
  rw [heq]
  exact wilsonAxialW1DobrushinMatrix_row_sum_le hΛ hsp hβ j

/-- **Strict Window Expansion 1 (`w1_unfixed_window_strictly_beats_one_ninth`):**
    The unfixed 4D `W₁`-Dobrushin threshold `1 / (3 * √3) ≈ 0.19245` strictly
    beats the previous `1 / 9 ≈ 0.11111` (and `1 / 18 ≈ 0.05556`) thresholds. -/
theorem w1_unfixed_window_strictly_beats_one_ninth :
    (1 / 9 : ℝ) < 1 / (3 * Real.sqrt 3) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hlt : 3 * Real.sqrt 3 < 9 := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity) hlt

/-- **Strict Window Expansion 2 (`w1_axial_window_strictly_beats_unfixed`):**
    The 4D axial-gauge `W₁`-Dobrushin threshold `√3 / 7 ≈ 0.24743` strictly beats
    the unfixed 4D `W₁`-Dobrushin threshold `1 / (3 * √3) ≈ 0.19245`. -/
theorem w1_axial_window_strictly_beats_unfixed :
    1 / (3 * Real.sqrt 3) < Real.sqrt 3 / 7 := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 7)]
  nlinarith

/-- **Unfixed 4D `W₁`-Dobrushin Contraction Window (`wilson_4d_w1_dobrushin_unfixed_window`):**
    For ALL `0 < β < 1 / (3 * √3)`, the unfixed 4D `W₁`-Dobrushin contraction
    rate `ρ(β) = 3 * √3 * β` satisfies `0 < ρ(β) < 1`, and every finite sublattice
    `Λ` has row and column sums `≤ ρ(β) < 1`. -/
theorem wilson_4d_w1_dobrushin_unfixed_window {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) {β : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1 / (3 * Real.sqrt 3)) :
    0 < 3 * Real.sqrt 3 * β ∧
    3 * Real.sqrt 3 * β < 1 ∧
    (∀ i : Fin N, ∑ j : Fin N, wilsonW1DobrushinMatrix Λ β i j ≤ 3 * Real.sqrt 3 * β) ∧
    (∀ j : Fin N, ∑ i : Fin N, wilsonW1DobrushinMatrix Λ β i j ≤ 3 * Real.sqrt 3 * β) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
  have hρ_lt : 3 * Real.sqrt 3 * β < 1 := by
    have hmul := mul_lt_mul_of_pos_left hβ_lt h3_pos
    rwa [mul_one_div_cancel (ne_of_gt h3_pos)] at hmul
  exact ⟨by positivity, hρ_lt,
    wilsonW1DobrushinMatrix_row_sum_le hΛ (le_of_lt hβ_pos),
    wilsonW1DobrushinMatrix_col_sum_le hΛ (le_of_lt hβ_pos)⟩

/-- **4D Axial-Gauge `W₁`-Dobrushin Contraction Window (`wilson_4d_w1_dobrushin_axial_gauge_window`):**
    For ALL `0 < β < √3 / 7`, the 4D axial-gauge `W₁`-Dobrushin contraction rate
    `ρ_ax(β) = (7 / √3) * β` satisfies `0 < ρ_ax(β) < 1`, and every injective
    spatial sublattice `Λ` (`∀ i, (Λ i).2 ≠ 0`) has row and column sums
    `≤ ρ_ax(β) < 1`. -/
theorem wilson_4d_w1_dobrushin_axial_gauge_window {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) (hsp : ∀ i : Fin N, (Λ i).2 ≠ 0) {β : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7) :
    0 < (7 / Real.sqrt 3) * β ∧
    (7 / Real.sqrt 3) * β < 1 ∧
    (∀ i : Fin N, ∑ j : Fin N, wilsonAxialW1DobrushinMatrix Λ β i j ≤ (7 / Real.sqrt 3) * β) ∧
    (∀ j : Fin N, ∑ i : Fin N, wilsonAxialW1DobrushinMatrix Λ β i j ≤ (7 / Real.sqrt 3) * β) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h7_pos : (0 : ℝ) < 7 / Real.sqrt 3 := by positivity
  have hρ_lt : (7 / Real.sqrt 3) * β < 1 := by
    have hmul := mul_lt_mul_of_pos_left hβ_lt h7_pos
    have hcancel : (7 / Real.sqrt 3) * (Real.sqrt 3 / 7) = 1 := by
      field_simp [ne_of_gt hsqrt3_pos]
    rwa [hcancel] at hmul
  exact ⟨by positivity, hρ_lt,
    wilsonAxialW1DobrushinMatrix_row_sum_le hΛ hsp (le_of_lt hβ_pos),
    wilsonAxialW1DobrushinMatrix_col_sum_le hΛ hsp (le_of_lt hβ_pos)⟩

end Lattice4DW1Windows

-- ============================================================================
-- Section 4: Direct Bridge into Volume-Uniform Poincaré, Exponential Spatial
--            Decay, and Observable-Sensitive Transfer-Matrix Mass Gap
-- ============================================================================

section VolumeUniformBridge

/-- **Unfixed 4D `W₁` Volume-Uniform Poincaré Constant & Spectral Gap (`0 < β < 1 / (3√3)`):**
    Plugs `wilsonW1DobrushinMatrix Λ β` directly into
    `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`. -/
theorem wilson_4d_w1_unfixed_uniform_poincare_and_gap {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β C_blk Var : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / (3 * Real.sqrt 3))
    (hC : 0 < C_blk)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + ((wilsonW1DobrushinMatrix Λ β).mulVec d) i)
    (hvar : Var ≤ C_blk * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let ρ : ℝ := 3 * Real.sqrt 3 * β
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
    0 < uniformSpectralGap C_blk ρ ∧
    uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  intro ρ
  have hw := wilson_4d_w1_dobrushin_unfixed_window hΛ hβ_pos hβ_lt
  have hPI := dobrushin_l2_uniform_poincare_constant
    (wilsonW1DobrushinMatrix_nonneg Λ (le_of_lt hβ_pos)) (le_of_lt hC)
    (le_of_lt hw.1) hw.2.1 hw.2.2.1 hw.2.2.2 hd_nn hrec hvar henergy
  have hgap_pos : 0 < uniformSpectralGap C_blk ρ := uniformSpectralGap_pos hC hw.2.1
  have hCunif_pos : 0 < uniformPoincareConst C_blk ρ := uniformPoincareConst_pos hC hw.2.1
  refine ⟨hPI, hgap_pos, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hPI (le_of_lt hgap_pos)
  have hcancel : uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i) =
      ∑ i : Fin N, E_Γ i := by
    rw [uniformSpectralGap_eq_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCunif_pos), one_mul]
  linarith

/-- **Unfixed 4D `W₁` Volume-Uniform Neumann Exponential Decay (`0 < β < 1 / (3√3)`):**
    Plugs `wilsonW1DobrushinMatrix Λ β` into
    `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate` with `R = 2`. -/
theorem wilson_4d_w1_unfixed_neumann_exp_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / (3 * Real.sqrt 3))
    (K : ℕ) (i j : Fin N) :
    0 < Real.log (1 / (3 * Real.sqrt 3 * β)) ∧
    (neumannPartialSum (wilsonW1DobrushinMatrix Λ β) K) i j ≤
      Real.exp (-Real.log (1 / (3 * Real.sqrt 3 * β)) *
        ((siteL1Dist (Λ i).1 (Λ j).1 / 2 : ℕ) : ℝ)) / (1 - 3 * Real.sqrt 3 * β) := by
  have hw := wilson_4d_w1_dobrushin_unfixed_window hΛ hβ_pos hβ_lt
  have hrange : ∀ a b : Fin N, 2 < siteL1Dist (Λ a).1 (Λ b).1 →
      wilsonW1DobrushinMatrix Λ β a b = 0 := by
    intro a b hgt
    unfold wilsonW1DobrushinMatrix
    split_ifs with hmem
    · exfalso
      have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hmem
      omega
    · rfl
  exact finite_range_neumann_exp_rate
    (dist := fun a b => siteL1Dist (Λ a).1 (Λ b).1)
    (fun a => siteL1Dist_self (Λ a).1)
    (fun a b c => siteL1Dist_triangle (Λ a).1 (Λ b).1 (Λ c).1)
    (R := 2) (by decide)
    (wilsonW1DobrushinMatrix_nonneg Λ (le_of_lt hβ_pos))
    hw.1 hw.2.1 hw.2.2.1 hrange K i j

/-- **Unfixed 4D `W₁` Volume-Uniform Observable-Sensitive Transfer-Matrix Mass Gap
    (`0 < β < 1 / (3√3)`):**
    Plugs `wilsonW1DobrushinMatrix` directly into
    `LocalBlockTransferContraction.finite_range_dobrushin_gives_volume_uniform_transfer_gap`
    (which invokes `observable_sensitive_transfer_gap_volume_uniform`), yielding
    `m_eff(β) = Real.log (1 / (3 * √3 * β)) / 2 > 0` uniformly in spatial volume `V`. -/
theorem wilson_4d_w1_unfixed_transfer_mass_gap
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    (N : ℕ → ℕ)
    (Λ : ∀ V, Fin (N V) → Link4D)
    (hΛ : ∀ V, Function.Injective (Λ V))
    {β D_obs : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / (3 * Real.sqrt 3)) (hD : 0 ≤ D_obs)
    (K : ℕ → ℕ → ℕ)
    (S₀ S_t : ∀ V, ℕ → Finset (Fin (N V)))
    (δ₀ δ_t : ∀ V, ℕ → Fin (N V) → ℝ)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hsep : ∀ V (k : ℕ), 1 ≤ k →
      ∀ i ∈ S₀ V k, ∀ j ∈ S_t V k, k * 2 ≤ siteL1Dist (Λ V i).1 (Λ V j).1)
    (hδ₀_nn : ∀ V k, ∀ i ∈ S₀ V k, 0 ≤ δ₀ V k i)
    (hδt_nn : ∀ V k, ∀ j ∈ S_t V k, 0 ≤ δ_t V k j)
    (hδ₀_sum : ∀ V k, ∑ i ∈ S₀ V k, δ₀ V k i ≤ D_obs)
    (hδt_sum : ∀ V k, ∑ j ∈ S_t V k, δ_t V k j ≤ D_obs)
    (hcov : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤
        ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
          δ₀ V k i * (neumannPartialSum (wilsonW1DobrushinMatrix (Λ V) β) (K V k)) i j *
            δ_t V k j) :
    let m_eff : ℝ := Real.log (1 / (3 * Real.sqrt 3 * β)) / 2
    (0 < m_eff) ∧
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m_eff) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m_eff * (n : ℝ)) * ‖f V‖ ^ 2) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
  have hρ_lt : 3 * Real.sqrt 3 * β < 1 := by
    have hmul := mul_lt_mul_of_pos_left hβ_lt h3_pos
    rwa [mul_one_div_cancel (ne_of_gt h3_pos)] at hmul
  exact finite_range_dobrushin_gives_volume_uniform_transfer_gap T f N (R := 2) (by decide)
    (fun V a b => siteL1Dist (Λ V a).1 (Λ V b).1)
    (fun V a => siteL1Dist_self (Λ V a).1)
    (fun V a b c => siteL1Dist_triangle (Λ V a).1 (Λ V b).1 (Λ V c).1)
    (fun V => wilsonW1DobrushinMatrix (Λ V) β)
    (ρ := 3 * Real.sqrt 3 * β) (by positivity) hρ_lt hD
    (fun V => wilsonW1DobrushinMatrix_nonneg (Λ V) (le_of_lt hβ_pos))
    (fun V => wilsonW1DobrushinMatrix_row_sum_le (hΛ V) (le_of_lt hβ_pos))
    (fun V a b hgt => by
      unfold wilsonW1DobrushinMatrix
      split_ifs with hmem
      · exfalso; have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hmem; omega
      · rfl)
    K S₀ S_t δ₀ δ_t hSymm hsep hδ₀_nn hδt_nn hδ₀_sum hδt_sum hcov

/-- **4D Axial-Gauge `W₁` Volume-Uniform Poincaré Constant & Spectral Gap (`0 < β < √3 / 7`):**
    Plugs `wilsonAxialW1DobrushinMatrix Λ β` directly into
    `DobrushinUniformVolumePoincare.dobrushin_l2_uniform_poincare_constant`. -/
theorem wilson_4d_w1_axial_uniform_poincare_and_gap {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ) (hsp : ∀ i : Fin N, (Λ i).2 ≠ 0)
    {β C_blk Var : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (hC : 0 < C_blk)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + ((wilsonAxialW1DobrushinMatrix Λ β).mulVec d) i)
    (hvar : Var ≤ C_blk * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let ρ : ℝ := (7 / Real.sqrt 3) * β
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
    0 < uniformSpectralGap C_blk ρ ∧
    uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  intro ρ
  have hw := wilson_4d_w1_dobrushin_axial_gauge_window hΛ hsp hβ_pos hβ_lt
  have hPI := dobrushin_l2_uniform_poincare_constant
    (wilsonAxialW1DobrushinMatrix_nonneg Λ (le_of_lt hβ_pos)) (le_of_lt hC)
    (le_of_lt hw.1) hw.2.1 hw.2.2.1 hw.2.2.2 hd_nn hrec hvar henergy
  have hgap_pos : 0 < uniformSpectralGap C_blk ρ := uniformSpectralGap_pos hC hw.2.1
  have hCunif_pos : 0 < uniformPoincareConst C_blk ρ := uniformPoincareConst_pos hC hw.2.1
  refine ⟨hPI, hgap_pos, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hPI (le_of_lt hgap_pos)
  have hcancel : uniformSpectralGap C_blk ρ * (uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i) =
      ∑ i : Fin N, E_Γ i := by
    rw [uniformSpectralGap_eq_inv, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hCunif_pos), one_mul]
  linarith

/-- **4D Axial-Gauge `W₁` Volume-Uniform Neumann Exponential Decay (`0 < β < √3 / 7`):**
    Plugs `wilsonAxialW1DobrushinMatrix Λ β` into
    `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate` with `R = 2`. -/
theorem wilson_4d_w1_axial_neumann_exp_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ) (hsp : ∀ i : Fin N, (Λ i).2 ≠ 0)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7)
    (K : ℕ) (i j : Fin N) :
    0 < Real.log (1 / ((7 / Real.sqrt 3) * β)) ∧
    (neumannPartialSum (wilsonAxialW1DobrushinMatrix Λ β) K) i j ≤
      Real.exp (-Real.log (1 / ((7 / Real.sqrt 3) * β)) *
        ((siteL1Dist (Λ i).1 (Λ j).1 / 2 : ℕ) : ℝ)) / (1 - (7 / Real.sqrt 3) * β) := by
  have hw := wilson_4d_w1_dobrushin_axial_gauge_window hΛ hsp hβ_pos hβ_lt
  have hrange : ∀ a b : Fin N, 2 < siteL1Dist (Λ a).1 (Λ b).1 →
      wilsonAxialW1DobrushinMatrix Λ β a b = 0 := by
    intro a b hgt
    unfold wilsonAxialW1DobrushinMatrix
    split_ifs with hmem
    · exfalso
      have hnb : Λ b ∈ neighborsOfLink (Λ a) := (Finset.mem_filter.mp hmem).1
      have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hnb
      omega
    · rfl
  exact finite_range_neumann_exp_rate
    (dist := fun a b => siteL1Dist (Λ a).1 (Λ b).1)
    (fun a => siteL1Dist_self (Λ a).1)
    (fun a b c => siteL1Dist_triangle (Λ a).1 (Λ b).1 (Λ c).1)
    (R := 2) (by decide)
    (wilsonAxialW1DobrushinMatrix_nonneg Λ (le_of_lt hβ_pos))
    hw.1 hw.2.1 hw.2.2.1 hrange K i j

/-- **4D Axial-Gauge `W₁` Volume-Uniform Observable-Sensitive Transfer-Matrix Mass Gap
    (`0 < β < √3 / 7`):**
    Plugs `wilsonAxialW1DobrushinMatrix` directly into
    `LocalBlockTransferContraction.finite_range_dobrushin_gives_volume_uniform_transfer_gap`
    (which invokes `observable_sensitive_transfer_gap_volume_uniform`), yielding
    `m_eff^{ax}(β) = Real.log (1 / ((7 / √3) * β)) / 2 > 0` uniformly in spatial
    volume `V`. -/
theorem wilson_4d_w1_axial_transfer_mass_gap
    {H : ℕ → Type*}
    [∀ V, NormedAddCommGroup (H V)]
    [∀ V, InnerProductSpace ℝ (H V)]
    (T : ∀ V, H V →L[ℝ] H V)
    (f : ∀ V, H V)
    (N : ℕ → ℕ)
    (Λ : ∀ V, Fin (N V) → Link4D)
    (hΛ : ∀ V, Function.Injective (Λ V))
    (hsp : ∀ V (i : Fin (N V)), (Λ V i).2 ≠ 0)
    {β D_obs : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < Real.sqrt 3 / 7) (hD : 0 ≤ D_obs)
    (K : ℕ → ℕ → ℕ)
    (S₀ S_t : ∀ V, ℕ → Finset (Fin (N V)))
    (δ₀ δ_t : ∀ V, ℕ → Fin (N V) → ℝ)
    (hSymm : ∀ V (ψ φ : H V), ⟪T V ψ, φ⟫ = ⟪ψ, T V φ⟫)
    (hsep : ∀ V (k : ℕ), 1 ≤ k →
      ∀ i ∈ S₀ V k, ∀ j ∈ S_t V k, k * 2 ≤ siteL1Dist (Λ V i).1 (Λ V j).1)
    (hδ₀_nn : ∀ V k, ∀ i ∈ S₀ V k, 0 ≤ δ₀ V k i)
    (hδt_nn : ∀ V k, ∀ j ∈ S_t V k, 0 ≤ δ_t V k j)
    (hδ₀_sum : ∀ V k, ∑ i ∈ S₀ V k, δ₀ V k i ≤ D_obs)
    (hδt_sum : ∀ V k, ∑ j ∈ S_t V k, δ_t V k j ≤ D_obs)
    (hcov : ∀ V (k : ℕ), 1 ≤ k →
      |⟪f V, ((T V) ^ (2 * k)) (f V)⟫| ≤
        ∑ i ∈ S₀ V k, ∑ j ∈ S_t V k,
          δ₀ V k i * (neumannPartialSum (wilsonAxialW1DobrushinMatrix (Λ V) β) (K V k)) i j *
            δ_t V k j) :
    let m_eff : ℝ := Real.log (1 / ((7 / Real.sqrt 3) * β)) / 2
    (0 < m_eff) ∧
    (∀ V : ℕ, ‖T V (f V)‖ ≤ Real.exp (-m_eff) * ‖f V‖) ∧
    (∀ V (n : ℕ), |⟪f V, ((T V) ^ n) (f V)⟫| ≤ Real.exp (-m_eff * (n : ℝ)) * ‖f V‖ ^ 2) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h7_pos : (0 : ℝ) < 7 / Real.sqrt 3 := by positivity
  have hρ_lt : (7 / Real.sqrt 3) * β < 1 := by
    have hmul := mul_lt_mul_of_pos_left hβ_lt h7_pos
    have hcancel : (7 / Real.sqrt 3) * (Real.sqrt 3 / 7) = 1 := by
      field_simp [ne_of_gt hsqrt3_pos]
    rwa [hcancel] at hmul
  exact finite_range_dobrushin_gives_volume_uniform_transfer_gap T f N (R := 2) (by decide)
    (fun V a b => siteL1Dist (Λ V a).1 (Λ V b).1)
    (fun V a => siteL1Dist_self (Λ V a).1)
    (fun V a b c => siteL1Dist_triangle (Λ V a).1 (Λ V b).1 (Λ V c).1)
    (fun V => wilsonAxialW1DobrushinMatrix (Λ V) β)
    (ρ := (7 / Real.sqrt 3) * β) (by positivity) hρ_lt hD
    (fun V => wilsonAxialW1DobrushinMatrix_nonneg (Λ V) (le_of_lt hβ_pos))
    (fun V => wilsonAxialW1DobrushinMatrix_row_sum_le (hΛ V) (hsp V) (le_of_lt hβ_pos))
    (fun V a b hgt => by
      unfold wilsonAxialW1DobrushinMatrix
      split_ifs with hmem
      · exfalso
        have hnb : Λ V b ∈ neighborsOfLink (Λ V a) := (Finset.mem_filter.mp hmem).1
        have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hnb
        omega
      · rfl)
    K S₀ S_t δ₀ δ_t hSymm hsep hδ₀_nn hδt_nn hδ₀_sum hδt_sum hcov

end VolumeUniformBridge

end MathIR.YM.SU2WassersteinDobrushinWindowExpansion

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.staple_perturbation_chordal_isometry
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.su2_w1_single_link_dobrushin_entry
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.su2_w1_staple_dobrushin_entry
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.card_axialGauge_neighbors_le_14
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.w1_unfixed_window_strictly_beats_one_ninth
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.w1_axial_window_strictly_beats_unfixed
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_dobrushin_unfixed_window
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_dobrushin_axial_gauge_window
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_unfixed_uniform_poincare_and_gap
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_unfixed_neumann_exp_decay
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_unfixed_transfer_mass_gap
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_axial_uniform_poincare_and_gap
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_axial_neumann_exp_decay
#print axioms MathIR.YM.SU2WassersteinDobrushinWindowExpansion.wilson_4d_w1_axial_transfer_mass_gap
