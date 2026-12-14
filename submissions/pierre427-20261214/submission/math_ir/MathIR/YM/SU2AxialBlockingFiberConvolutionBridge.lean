/-
  MathIR/YM/SU2AxialBlockingFiberConvolutionBridge.lean
  -----------------------------------------------------
  Exact One-Step Continuous `SU(2)` Axial-Path Block-Spin Fiber Integration,
  Character-Convolution Law, Reflection-Positivity Preservation, and Exact
  Quadratic Contraction of Irrelevant Higher-Spin Modes (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings).

  Addresses Priority D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  constructing the exact 2-to-1 axial-blocking fiber convolution on compact groups and on the
  actual continuous `SU(2)` Wilson plaquette weight (`SU2WeylCharacterBridge`,
  `SU2AllOrderCharacterDecayBridge`, `SU2PhysicalWilsonMeasure`, `OSHilbertAndPeterWeylBridge`),
  proving exact preservation of reflection positivity (positive-definiteness), exact quadratic
  contraction of all irrelevant higher-spin modes, all-order blocked generating-function
  convergence, and exact linear string-tension scaling under iterated blocking.

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. **Exact Compact-Group Haar Character Convolution Law (Peter–Weyl):**
       - `haarConv μ f₁ f₂ V := ∫ U, f₁ U * f₂ (U⁻¹ * V) ∂μ`.
       - `haarConv_char_inequiv`: for inequivalent finite-dimensional unitary irreps `ρ₁, ρ₂`,
         `haarConv μ (trace ∘ ρ₁) (trace ∘ ρ₂) V = 0`.
       - `haarConv_char_self`: for an irreducible `d`-dimensional unitary rep `ρ` (`d > 0`),
         `haarConv μ (trace ∘ ρ) (trace ∘ ρ) V = (1 / d) * trace (ρ V)`.
       - `haarConv_finite_char_expansion`: for finite class-function expansions
         `f₁(U) = ∑ a, d_a c₁(a) tr(ρ_a(U))` and `f₂(U) = ∑ b, d_b c₂(b) tr(ρ_b(U))`
         over pairwise inequivalent unitary irreps,
         `(f₁ * f₂)(V) = ∑ a, d_a (c₁(a) c₂(a)) tr(ρ_a(V))`.
       - `haarConv_self_finite_char_expansion`: self-convolution squares every spectral weight
         `c_a ↦ c_a^2` (exact 2-to-1 axial-blocking fiber integration).
       - `finite_char_expansion_posDef`: exact Bochner / Osterwalder–Seiler positive-definiteness
         (reflection positivity): whenever `0 ≤ c_a`, the kernel `K(g, h) = f(g⁻¹ h)` satisfies
         `0 ≤ (∑ i, ∑ j, star (z i) * z j * K (g i) (g j)).re` for every finite test family `(z, g)`.
    2. **Continuous `SU(2)` Weyl Class-Function Character Expansions & Fiber Convolution on `[0, π]`:**
       - `su2CharExpansion N c θ := ∑ n < N, (n + 1) * c n * su2Char n θ` and exact spectral
         coefficient extraction via `su2Char_orthogonality`.
       - `su2FiberConvFin N c₁ c₂ θ := su2CharExpansion N (fun n => c₁ n * c₂ n) θ` and exact
         Weyl spectral multiplication identity.
       - `su2CharSeries c θ := ∑' n, (n + 1) * c n * su2Char n θ` with unconditional absolute
         convergence when `Summable (fun n => (n + 1)^2 * |c n|)` and identity evaluation
         `su2CharSeries c 0 = ∑' n, (n + 1)^2 * c n`.
    3. **Unconditional Positivity of `wilsonCharRatio β 1` (`0 < β`):**
       - `besselCosInt_two_ge`: `β ^ 2 / 8 ≤ besselCosInt β 2` for all `0 ≤ β`.
       - `wilsonCharRatio_one_pos`: `0 < wilsonCharRatio β 1` for every `0 < β`.
    4. **Exact `k`-Scale Iterated Axial-Blocked Continuous `SU(2)` Wilson Weight:**
       - `blockedWilsonRatio β k n := (wilsonCharRatio β n) ^ (2 ^ k)`.
       - `blockedWilsonRatio_nonneg`, `blockedWilsonRatio_lt_one`, `blockedWilsonRatio_one_pos`,
         `blockedWilsonKernel_zero_ge_one`, `blockedWilsonKernel_pos` (for `0 < β < 6` with `blockedAllOrderRepSum β k < 1`), and
         `blockedWilsonKernel_pos_strong` (pointwise strict positivity everywhere on `ℝ` for
         `0 < β ≤ 1 / 2` and every scale `k : ℕ`).
       - `blockedWilsonRatio_succ_le_sq`:
         `u_{n+1}^{(k)}(β) ≤ (β / (2 * (n + 2))) ^ (2 ^ k) * u_n^{(k)}(β)`.
       - `blockedWilsonRatio_succ_le_div_six` & `blockedWilsonRatio_multiscale_decay`:
         `u_{n+1}^{(k)}(β) ≤ (β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)`.
       - Exact quadratic contraction of the relative irrelevant-to-fundamental ratio
         `relIrrelevantRatio β k n := u_{n+1}^{(k)}(β) / u_1^{(k)}(β)`:
         `relIrrelevantRatio_succ_scale : r_n^{(k+1)}(β) = (r_n^{(k)}(β)) ^ 2` and
         `relIrrelevantRatio_le : r_n^{(k)}(β) ≤ (β / 6) ^ (n * 2 ^ k)`.
       - Unconditional all-order blocked generating-function convergence (`0 < β < 6`, all `k : ℕ`):
         `summable_blockedAllOrderRepSum` and
         `blockedAllOrderRepSum_le : ∑' n, (n + 2)^2 * u_{n+1}^{(k)}(β) ≤ 4 * (β / 4)^(2^k) / (1 - (β / 6)^(2^k))^3`.
       - Scaling of the defined number `axialStringTension` under `k` steps of 2-to-1 axial
         blocking (`-log (u ^ (2 ^ k)) = 2 ^ k * (-log u)`, i.e. `Real.log_pow`; this is not a
         physical string tension or an area law for a Wilson-loop expectation):
         `axialStringTension β k := -Real.log (blockedWilsonRatio β k 1)` satisfies
         `axialStringTension_pos`, `axialStringTension_scaling : σ_k(β) = 2^k * σ_0(β)`,
         `axialStringTension_doubling`, and `axialStringTension_lower_bound`.
    5. **Direct Physical `SU(2)` Wilson Measure Bridge:**
       - `su2_physical_axial_blocking_contraction` ties any `μH : Measure SU2` satisfying
         `HasWeylSemicircleLaw μH` (including `s3HypersphericalMeasure`) directly to the exact
         blocked character contraction, generating-function envelope, and linear string-tension
         scaling.

  What this module does NOT establish (`what_it_does_not_establish`):
    - Does NOT construct the full 4D non-Abelian Balaban block-spin gauge-covariant parallel-transport
      averaging map with plaquette-sharing curvature interactions (where 2D/4D blocking couples
      adjacent plaquettes rather than factoring as pure 1D axial fiber convolutions).
    - Does NOT prove the Plancherel completeness theorem equating `su2CharSeries (wilsonCharRatio β)`
      pointwise with `exp (β * cos θ) / wilsonCharCoeff β 0` for all `θ ∈ [0, π]`.
    - Does NOT establish intermediate/weak-coupling decay (`β ≥ 6`), continuum scaling, or the
      4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.YM.SU2AllOrderCharacterDecayBridge
import MathIR.YM.AllOrderCharacterFactorialKPBridge
import MathIR.YM.SU2WilsonConnectedCorrelatorDecayBridge
import MathIR.YM.SU2WilsonInformationGeometryBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.Bridge.OSHilbertAndPeterWeylBridge

open scoped BigOperators Matrix
open MeasureTheory Set Filter Topology
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2AllOrderCharacterDecay
open MathIR.YM.SU2PhysicalWilson
open MathIR.Bridge.OSHilbertAndPeterWeyl

namespace MathIR.YM.SU2AxialBlockingFiberConvolution

noncomputable section

-- ============================================================================
-- Section 1: Exact Compact-Group Haar Character Convolution & Reflection Positivity
-- ============================================================================

section GroupAlg

variable {G : Type*} [Group G]

/-- For a unitary representation `ρ`, `ρ(U⁻¹) = (ρ U)ᴴ`. -/
lemma unitary_map_inv {d : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ) (U : G) :
    ρ U⁻¹ = star (ρ U) := by
  have hmul : ρ U⁻¹ * ρ U = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  calc
    ρ U⁻¹ = ρ U⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = ρ U⁻¹ * (ρ U * star (ρ U)) := by rw [(hunit U).1]
    _ = (ρ U⁻¹ * ρ U) * star (ρ U) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * star (ρ U) := by rw [hmul]
    _ = star (ρ U) := Matrix.one_mul _

/-- Expansion of `tr(ρ₁(U)) * tr(ρ₂(U⁻¹ V))` in matrix coefficients for unitary `ρ₂`. -/
private lemma trace_mul_trace_inv_mul {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂) (U V : G) :
    Matrix.trace (ρ₁ U) * Matrix.trace (ρ₂ (U⁻¹ * V)) =
      ∑ i : Fin d₁, ∑ k : Fin d₂, ∑ l : Fin d₂,
        ρ₂ V l k * (ρ₁ U i i * star (ρ₂ U l k)) := by
  rw [map_mul, unitary_map_inv hunit₂ U]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **Exact Positive-Definiteness of Any Unitary Character Kernel:**
    For any unitary representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ` and any finite
    family of coefficients `z : Fin m → ℂ` and group elements `g : Fin m → G`,
    `0 ≤ (∑ i, ∑ j, star (z i) * z j * tr(ρ(g i⁻¹ * g j))).re`. -/
theorem unitary_char_posDef {d m : ℕ} {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ) (z : Fin m → ℂ) (g : Fin m → G) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m,
      star (z i) * z j * Matrix.trace (ρ ((g i)⁻¹ * g j))).re := by
  have hrew :
      (∑ i : Fin m, ∑ j : Fin m,
        star (z i) * z j * Matrix.trace (ρ ((g i)⁻¹ * g j))) =
      ∑ r : Fin d, ∑ s : Fin d,
        star (∑ i : Fin m, z i * ρ (g i) s r) * (∑ j : Fin m, z j * ρ (g j) s r) := by
    have htr : ∀ i j : Fin m,
        star (z i) * z j * Matrix.trace (ρ ((g i)⁻¹ * g j)) =
          ∑ r : Fin d, ∑ s : Fin d,
            star (z i * ρ (g i) s r) * (z j * ρ (g j) s r) := by
      intro i j
      rw [map_mul, unitary_map_inv hunit (g i)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
        Finset.mul_sum, star_mul']
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    simp_rw [htr]
    calc
      (∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin d, ∑ s : Fin d,
          star (z i * ρ (g i) s r) * (z j * ρ (g j) s r))
        = ∑ i : Fin m, ∑ r : Fin d, ∑ j : Fin m, ∑ s : Fin d,
            star (z i * ρ (g i) s r) * (z j * ρ (g j) s r) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin d, ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin d,
            star (z i * ρ (g i) s r) * (z j * ρ (g j) s r) := Finset.sum_comm
      _ = ∑ r : Fin d, ∑ i : Fin m, ∑ s : Fin d, ∑ j : Fin m,
            star (z i * ρ (g i) s r) * (z j * ρ (g j) s r) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin d, ∑ s : Fin d, ∑ i : Fin m, ∑ j : Fin m,
            star (z i * ρ (g i) s r) * (z j * ρ (g j) s r) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin d, ∑ s : Fin d,
            star (∑ i : Fin m, z i * ρ (g i) s r) * (∑ j : Fin m, z j * ρ (g j) s r) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
  rw [hrew]
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
  set w : ℂ := ∑ i : Fin m, z i * ρ (g i) s r
  have hre : (star w * w).re = w.re * w.re + w.im * w.im := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hre]
  exact add_nonneg (mul_self_nonneg w.re) (mul_self_nonneg w.im)

end GroupAlg

section GroupConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

/-- Exact compact-group Haar convolution of two functions `f₁, f₂ : G → ℂ`:
    `(f₁ * f₂)(V) = ∫ U, f₁(U) * f₂(U⁻¹ * V) dμ(U)`. -/
def haarConv (f₁ f₂ : G → ℂ) (V : G) : ℂ :=
  ∫ U : G, f₁ U * f₂ (U⁻¹ * V) ∂μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Integrability of `U ↦ tr(ρ₁(U)) * tr(ρ₂(U⁻¹ V))` from `HaarMatrixIntegrable`. -/
lemma integrable_trace_mul_trace_inv_mul {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂) (V : G) :
    Integrable (fun U : G => Matrix.trace (ρ₁ U) * Matrix.trace (ρ₂ (U⁻¹ * V))) μ := by
  have hfun :
      (fun U : G => Matrix.trace (ρ₁ U) * Matrix.trace (ρ₂ (U⁻¹ * V))) =
        fun U : G =>
          ∑ i : Fin d₁, ∑ k : Fin d₂, ∑ l : Fin d₂,
            ρ₂ V l k * (ρ₁ U i i * star (ρ₂ U l k)) := by
    funext U
    exact trace_mul_trace_inv_mul hunit₂ U V
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ =>
        (hint i i l k).const_mul (ρ₂ V l k)

/-- **Exact Character Convolution Vanishing (Inequivalent Unitary Irreps):**
    If `ρ₁, ρ₂` admit no nonzero intertwiner and `ρ₂` is unitary, then
    `(χ_{ρ₁} * χ_{ρ₂})(V) = 0` for all `V : G`. -/
theorem haarConv_char_inequiv [μ.IsMulLeftInvariant] {d₁ d₂ : ℕ}
    {ρ₁ : G →* Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : G →* Matrix (Fin d₂) (Fin d₂) ℂ}
    (hunit₂ : IsUnitaryRep ρ₂)
    (hint : HaarMatrixIntegrable μ ρ₁ ρ₂)
    (hNoInt : ∀ T : Matrix (Fin d₁) (Fin d₂) ℂ, (∀ g : G, ρ₁ g * T = T * ρ₂ g) → T = 0)
    (V : G) :
    haarConv μ (fun U => Matrix.trace (ρ₁ U)) (fun U => Matrix.trace (ρ₂ U)) V = 0 := by
  unfold haarConv
  have hfun :
      (fun U : G => Matrix.trace (ρ₁ U) * Matrix.trace (ρ₂ (U⁻¹ * V))) =
        fun U : G =>
          ∑ i : Fin d₁, ∑ k : Fin d₂, ∑ l : Fin d₂,
            ρ₂ V l k * (ρ₁ U i i * star (ρ₂ U l k)) := by
    funext U
    exact trace_mul_trace_inv_mul hunit₂ U V
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [integral_const_mul,
          schur_matrix_coeff_orthogonality_inequiv μ hunit₂ hint hNoInt i i l k, mul_zero]
      · intro l _
        exact (hint i i l k).const_mul (ρ₂ V l k)
    · intro k _
      exact integrable_finsetSum Finset.univ fun l _ => (hint i i l k).const_mul (ρ₂ V l k)
  · intro i _
    exact integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => (hint i i l k).const_mul (ρ₂ V l k)

/-- **Exact Character Convolution Law (Self-Irrep, Peter–Weyl):**
    For an irreducible `d`-dimensional unitary representation `ρ` (`d > 0`),
    `(χ_ρ * χ_ρ)(V) = (1 / d) * χ_ρ(V)` for all `V : G`. -/
theorem haarConv_char_self [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    {ρ : G →* Matrix (Fin d) (Fin d) ℂ}
    (hunit : IsUnitaryRep ρ)
    (hint : HaarMatrixIntegrable μ ρ ρ)
    (hIrred : ∀ T : Matrix (Fin d) (Fin d) ℂ, (∀ g : G, ρ g * T = T * ρ g) → ∃ c : ℂ, T = c • 1)
    (V : G) :
    haarConv μ (fun U => Matrix.trace (ρ U)) (fun U => Matrix.trace (ρ U)) V =
      ((1 : ℂ) / (d : ℂ)) * Matrix.trace (ρ V) := by
  unfold haarConv
  have hfun :
      (fun U : G => Matrix.trace (ρ U) * Matrix.trace (ρ (U⁻¹ * V))) =
        fun U : G =>
          ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            ρ V l k * (ρ U i i * star (ρ U l k)) := by
    funext U
    exact trace_mul_trace_inv_mul hunit U V
  rw [hfun, integral_finsetSum]
  · have houter :
        (∑ i : Fin d,
          ∫ U : G, ∑ k : Fin d, ∑ l : Fin d, ρ V l k * (ρ U i i * star (ρ U l k)) ∂μ) =
          ∑ i : Fin d, ((1 : ℂ) / (d : ℂ)) * ρ V i i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum]
      · have hmid :
            (∑ k : Fin d, ∫ U : G, ∑ l : Fin d, ρ V l k * (ρ U i i * star (ρ U l k)) ∂μ) =
              ∑ k : Fin d, if i = k then ((1 : ℂ) / (d : ℂ)) * ρ V i i else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum]
          · have hinner :
                (∑ l : Fin d, ∫ U : G, ρ V l k * (ρ U i i * star (ρ U l k)) ∂μ) =
                  ∑ l : Fin d,
                    if i = l ∧ i = k then ρ V l k * ((1 : ℂ) / (d : ℂ)) else 0 := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [integral_const_mul,
                schur_matrix_coeff_orthogonality_self μ hd hunit hint hIrred i i l k]
              by_cases h : i = l ∧ i = k <;> simp [h]
            rw [hinner]
            by_cases hik : i = k
            · subst hik
              rw [Finset.sum_eq_single i]
              · simp [mul_comm]
              · intro l _ hli
                have hil : i ≠ l := Ne.symm hli
                simp [hil]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            · simp [hik]
          · intro l _
            exact (hint i i l k).const_mul (ρ V l k)
        rw [hmid]
        simp
      · intro k _
        exact integrable_finsetSum Finset.univ fun l _ => (hint i i l k).const_mul (ρ V l k)
    rw [houter, ← Finset.mul_sum]
    rfl
  · intro i _
    exact integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => (hint i i l k).const_mul (ρ V l k)

/-- A finite family of pairwise inequivalent irreducible finite-dimensional unitary
    representations of `G` with Haar-integrable matrix coefficients. -/
structure FiniteIrrepFamily (ι : Type*) [DecidableEq ι] (G : Type*) [Group G]
    [MeasurableSpace G] (μ : Measure G) where
  dim : ι → ℕ
  dim_pos : ∀ a : ι, 0 < dim a
  rep : ∀ a : ι, G →* Matrix (Fin (dim a)) (Fin (dim a)) ℂ
  unitary : ∀ a : ι, IsUnitaryRep (rep a)
  integrable : ∀ a b : ι, HaarMatrixIntegrable μ (rep a) (rep b)
  irred : ∀ (a : ι) (T : Matrix (Fin (dim a)) (Fin (dim a)) ℂ),
    (∀ g : G, rep a g * T = T * rep a g) → ∃ c : ℂ, T = c • 1
  inequiv : ∀ {a b : ι}, a ≠ b →
    ∀ T : Matrix (Fin (dim a)) (Fin (dim b)) ℂ,
      (∀ g : G, rep a g * T = T * rep b g) → T = 0

/-- Finite character expansion `∑ a ∈ S, d_a * c a * tr(ρ_a(g))` over a family of irreps. -/
def finiteCharExpansion {ι : Type*} [DecidableEq ι] {μ : Measure G} (F : FiniteIrrepFamily ι G μ)
    (S : Finset ι) (c : ι → ℂ) (g : G) : ℂ :=
  ∑ a ∈ S, (F.dim a : ℂ) * c a * Matrix.trace (F.rep a g)

/-- **Exact Group Haar Convolution of Finite Character Expansions:**
    For any finite family of pairwise inequivalent unitary irreps and any coefficient
    sequences `c₁, c₂ : ι → ℂ`,
    `(finiteCharExpansion F S c₁ * finiteCharExpansion F S c₂)(V) =
       finiteCharExpansion F S (fun a => c₁ a * c₂ a) V`. -/
theorem haarConv_finite_char_expansion [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] (F : FiniteIrrepFamily ι G μ)
    (S : Finset ι) (c₁ c₂ : ι → ℂ) (V : G) :
    haarConv μ (finiteCharExpansion F S c₁) (finiteCharExpansion F S c₂) V =
      finiteCharExpansion F S (fun a => c₁ a * c₂ a) V := by
  unfold haarConv finiteCharExpansion
  have hfun :
      (fun U : G =>
        (∑ a ∈ S, (F.dim a : ℂ) * c₁ a * Matrix.trace (F.rep a U)) *
        (∑ b ∈ S, (F.dim b : ℂ) * c₂ b * Matrix.trace (F.rep b (U⁻¹ * V)))) =
      fun U : G =>
        ∑ a ∈ S, ∑ b ∈ S,
          ((F.dim a : ℂ) * c₁ a * ((F.dim b : ℂ) * c₂ b)) *
            (Matrix.trace (F.rep a U) * Matrix.trace (F.rep b (U⁻¹ * V))) := by
    funext U
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_finsetSum]
    · have hinner :
          (∑ b ∈ S,
            ∫ U : G,
              ((F.dim a : ℂ) * c₁ a * ((F.dim b : ℂ) * c₂ b)) *
                (Matrix.trace (F.rep a U) * Matrix.trace (F.rep b (U⁻¹ * V))) ∂μ) =
          ∑ b ∈ S,
            if b = a then (F.dim a : ℂ) * (c₁ a * c₂ a) * Matrix.trace (F.rep a V) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul]
        by_cases hba : b = a
        · subst hba
          have hself := haarConv_char_self μ (F.dim_pos b) (F.unitary b)
            (F.integrable b b) (F.irred b) V
          unfold haarConv at hself
          rw [hself]
          have hd0 : (F.dim b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (F.dim_pos b))
          simp only [↓reduceIte]
          field_simp [hd0]
        · have hab : a ≠ b := Ne.symm hba
          have hineq := haarConv_char_inequiv μ (F.unitary b) (F.integrable a b) (F.inequiv hab) V
          unfold haarConv at hineq
          rw [hineq, mul_zero]
          simp [hba]
      rw [hinner, Finset.sum_ite_eq' S a]
      simp [ha]
    · intro b _
      exact (integrable_trace_mul_trace_inv_mul μ (F.unitary b) (F.integrable a b) V).const_mul _
  · intro a _
    exact integrable_finsetSum S fun b _ =>
      (integrable_trace_mul_trace_inv_mul μ (F.unitary b) (F.integrable a b) V).const_mul _

/-- **Exact 2-to-1 Axial-Blocking Self-Convolution Law:**
    Convolving a finite character expansion with itself squares every character weight:
    `(f * f)(V) = ∑ a ∈ S, d_a * (c a)^2 * tr(ρ_a(V))`. -/
theorem haarConv_self_finite_char_expansion [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] (F : FiniteIrrepFamily ι G μ)
    (S : Finset ι) (c : ι → ℂ) (V : G) :
    haarConv μ (finiteCharExpansion F S c) (finiteCharExpansion F S c) V =
      finiteCharExpansion F S (fun a => (c a) ^ 2) V := by
  simpa [sq] using haarConv_finite_char_expansion μ F S c c V

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- **Exact Reflection-Positivity (Bochner Positive-Definiteness) of Nonnegative Character
    Expansions:**
    For any real nonnegative character weights `0 ≤ c a`, the kernel
    `K(g, h) = finiteCharExpansion F S (fun a => (c a : ℂ)) (g⁻¹ * h)` is positive-definite.
    In particular, self-convolution `c_a ↦ c_a^2` (axial blocking) preserves reflection
    positivity unconditionally! -/
theorem finite_char_expansion_posDef
    {ι : Type*} [DecidableEq ι] {μ : Measure G} (F : FiniteIrrepFamily ι G μ)
    (S : Finset ι) (c : ι → ℝ) (hc : ∀ a ∈ S, 0 ≤ c a)
    {m : ℕ} (z : Fin m → ℂ) (g : Fin m → G) :
    0 ≤ (∑ i : Fin m, ∑ j : Fin m,
      star (z i) * z j *
        finiteCharExpansion F S (fun a => (c a : ℂ)) ((g i)⁻¹ * g j)).re := by
  unfold finiteCharExpansion
  have hrew :
      (∑ i : Fin m, ∑ j : Fin m,
        star (z i) * z j *
          ∑ a ∈ S, (F.dim a : ℂ) * (c a : ℂ) * Matrix.trace (F.rep a ((g i)⁻¹ * g j))) =
      ∑ a ∈ S,
        ((F.dim a : ℝ) * c a : ℂ) *
          (∑ i : Fin m, ∑ j : Fin m,
            star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))) := by
    have hinner : ∀ i j : Fin m,
        star (z i) * z j *
          ∑ a ∈ S, (F.dim a : ℂ) * (c a : ℂ) * Matrix.trace (F.rep a ((g i)⁻¹ * g j)) =
        ∑ a ∈ S, ((F.dim a : ℝ) * c a : ℂ) *
          (star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))) := by
      intro i j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    simp_rw [hinner]
    calc
      (∑ i : Fin m, ∑ j : Fin m, ∑ a ∈ S,
          ((F.dim a : ℝ) * c a : ℂ) *
            (star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))))
        = ∑ i : Fin m, ∑ a ∈ S, ∑ j : Fin m,
            ((F.dim a : ℝ) * c a : ℂ) *
              (star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a ∈ S, ∑ i : Fin m, ∑ j : Fin m,
            ((F.dim a : ℝ) * c a : ℂ) *
              (star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))) := Finset.sum_comm
      _ = ∑ a ∈ S, ((F.dim a : ℝ) * c a : ℂ) *
            ∑ i : Fin m, ∑ j : Fin m,
              star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum]
  rw [hrew, Complex.re_sum]
  refine Finset.sum_nonneg fun a ha => ?_
  have hmul :
      (((F.dim a : ℝ) * c a : ℂ) *
        ∑ i : Fin m, ∑ j : Fin m,
          star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))).re =
      ((F.dim a : ℝ) * c a) *
        (∑ i : Fin m, ∑ j : Fin m,
          star (z i) * z j * Matrix.trace (F.rep a ((g i)⁻¹ * g j))).re := by
    rw [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmul]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc a ha))
    (unitary_char_posDef (F.unitary a) z g)

end GroupConvolution

-- ============================================================================
-- Section 2: Continuous SU(2) Weyl Class-Function Expansions & Fiber Convolution
-- ============================================================================

/-- Finite-mode `SU(2)` class-function character expansion on `[0, π]`:
    `∑_{n < N} (n + 1) * c n * χ_n(θ)`. -/
def su2CharExpansion (N : ℕ) (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, (n + 1 : ℝ) * c n * su2Char n θ

/-- Exact finite-mode `SU(2)` fiber-convolved kernel:
    `(f₁ *_{SU(2)} f₂)(θ) = ∑_{n < N} (n + 1) * (c₁ n * c₂ n) * χ_n(θ)`. -/
def su2FiberConvFin (N : ℕ) (c₁ c₂ : ℕ → ℝ) (θ : ℝ) : ℝ :=
  su2CharExpansion N (fun n => c₁ n * c₂ n) θ

/-- Exact Weyl spectral coefficient extraction from a finite `SU(2)` character expansion
    via `su2Char_orthogonality`. -/
theorem su2WeylAvg_su2CharExpansion_mul (N : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    su2WeylAvg (fun θ => su2CharExpansion N c θ * su2Char m θ) =
      if m < N then (m + 1 : ℝ) * c m else 0 := by
  unfold su2CharExpansion su2WeylAvg
  have hfun :
      (fun θ : ℝ => (∑ n ∈ Finset.range N, (n + 1 : ℝ) * c n * su2Char n θ) *
          su2Char m θ * (Real.sin θ) ^ 2) =
      fun θ : ℝ =>
        ∑ n ∈ Finset.range N,
          ((n + 1 : ℝ) * c n) * ((su2Char n θ * su2Char m θ) * (Real.sin θ) ^ 2) := by
    funext θ
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hfun, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    have hterm :
        (∑ n ∈ Finset.range N,
          (2 / Real.pi) *
            ∫ θ in (0 : ℝ)..Real.pi,
              ((n + 1 : ℝ) * c n) * ((su2Char n θ * su2Char m θ) * (Real.sin θ) ^ 2)) =
        ∑ n ∈ Finset.range N, if n = m then (n + 1 : ℝ) * c n else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have horth := su2Char_orthogonality n m
      unfold su2WeylAvg at horth
      calc
        (2 / Real.pi) * (((n + 1 : ℝ) * c n) *
            ∫ θ in (0 : ℝ)..Real.pi, (su2Char n θ * su2Char m θ) * (Real.sin θ) ^ 2)
          = ((n + 1 : ℝ) * c n) * ((2 / Real.pi) *
              ∫ θ in (0 : ℝ)..Real.pi, (su2Char n θ * su2Char m θ) * (Real.sin θ) ^ 2) := by ring
        _ = ((n + 1 : ℝ) * c n) * (if n = m then 1 else 0) := by rw [horth]
        _ = if n = m then (n + 1 : ℝ) * c n else 0 := by split_ifs <;> ring
    rw [hterm, Finset.sum_ite_eq' (Finset.range N) m]
    simp [Finset.mem_range]
  · intro n _
    have hc : Continuous (fun θ : ℝ =>
        ((n + 1 : ℝ) * c n) * ((su2Char n θ * su2Char m θ) * (Real.sin θ) ^ 2)) :=
      continuous_const.mul
        (((continuous_su2Char n).mul (continuous_su2Char m)).mul (Real.continuous_sin.pow 2))
    exact hc.intervalIntegrable 0 Real.pi

/-- Exact spectral multiplication law for `su2FiberConvFin`:
    the `m`-th Weyl character projection of `f₁ *_{SU(2)} f₂` is `(m + 1) c₁(m) c₂(m)`. -/
theorem su2WeylAvg_su2FiberConvFin_mul (N : ℕ) (c₁ c₂ : ℕ → ℝ) (m : ℕ) :
    su2WeylAvg (fun θ => su2FiberConvFin N c₁ c₂ θ * su2Char m θ) =
      if m < N then (m + 1 : ℝ) * (c₁ m * c₂ m) else 0 :=
  su2WeylAvg_su2CharExpansion_mul N (fun n => c₁ n * c₂ n) m

/-- Infinite-mode `SU(2)` class-function character series:
    `∑' n, (n + 1) * c n * χ_n(θ)`. -/
def su2CharSeries (c : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑' n : ℕ, (n + 1 : ℝ) * c n * su2Char n θ

/-- Unconditional absolute summability of `su2CharSeries c θ` for every `θ : ℝ`
    whenever `Summable (fun n => (n + 1)^2 * |c n|)`. -/
theorem summable_su2CharSeries {c : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * |c n|)) (θ : ℝ) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * c n * su2Char n θ) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (n + 1 : ℝ) ^ 2 * |c n|) hsum ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]
  have hchar := abs_su2Char_le n θ
  calc
    (n + 1 : ℝ) * |c n| * |su2Char n θ|
      ≤ (n + 1 : ℝ) * |c n| * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hchar (mul_nonneg (by positivity) (abs_nonneg _))
    _ = (n + 1 : ℝ) ^ 2 * |c n| := by ring

/-- Exact identity-element evaluation of `su2CharSeries`:
    `su2CharSeries c 0 = ∑' n, (n + 1)^2 * c n`. -/
theorem su2CharSeries_zero (c : ℕ → ℝ) :
    su2CharSeries c 0 = ∑' n : ℕ, (n + 1 : ℝ) ^ 2 * c n := by
  unfold su2CharSeries
  congr 1
  funext n
  rw [su2Char_zero]
  ring

-- ============================================================================
-- Section 3: Unconditional Positivity of `wilsonCharRatio β 1` for `0 < β`
-- ============================================================================

/-- Elementary integral `∫_0^π (cos θ)^2 * cos (2 θ) dθ = π / 4`. -/
private lemma integral_cos_sq_mul_cos_two :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ 2 * Real.cos ((2 : ℕ) * θ) = Real.pi / 4 := by
  have hfun :
      (fun θ : ℝ => (Real.cos θ) ^ 2 * Real.cos ((2 : ℕ) * θ)) =
      fun θ : ℝ =>
        (1 / 4 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 : ℤ) : ℝ) * θ) +
          (1 / 4 : ℝ) * Real.cos (((4 : ℤ) : ℝ) * θ) := by
    funext θ
    have h2 : ((2 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
    have h2z : ((2 : ℤ) : ℝ) * θ = 2 * θ := by norm_num
    have h4z : ((4 : ℤ) : ℝ) * θ = 2 * (2 * θ) := by push_cast; ring
    rw [h2, h2z, h4z, Real.cos_two_mul (2 * θ), Real.cos_two_mul θ]
    ring
  rw [hfun]
  have hc1 : IntervalIntegrable (fun _ : ℝ => (1 / 4 : ℝ)) volume 0 Real.pi :=
    continuous_const.intervalIntegrable 0 Real.pi
  have hc2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos (((2 : ℤ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  have hc4 : IntervalIntegrable (fun θ : ℝ => (1 / 4 : ℝ) * Real.cos (((4 : ℤ) : ℝ) * θ))
      volume 0 Real.pi :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_add (hc1.add hc2) hc4,
    intervalIntegral.integral_add hc1 hc2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_zero_pi 2 (by omega), integral_cos_int_mul_zero_pi 4 (by omega)]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Uniform Taylor-tail bound for `Real.exp` (local helper for `besselCosInt_two_ge`). -/
private lemma abs_exp_sub_partialSum_le' {x β : ℝ} (hx : |x| ≤ β) (N : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range N, x ^ m / (Nat.factorial m : ℝ)| ≤
      Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ) := by
  have hsum_x : HasSum (fun m : ℕ => x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have hsum_β : HasSum (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ)) (Real.exp β) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp β
  have htail_x :
      HasSum (fun m : ℕ => x ^ (m + N) / (Nat.factorial (m + N) : ℝ))
        (Real.exp x - ∑ m ∈ Finset.range N, x ^ m / (Nat.factorial m : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum_x
  have htail_β :
      HasSum (fun m : ℕ => β ^ (m + N) / (Nat.factorial (m + N) : ℝ))
        (Real.exp β - ∑ m ∈ Finset.range N, β ^ m / (Nat.factorial m : ℝ)) :=
    (hasSum_nat_add_iff' N).mpr hsum_β
  rw [← htail_x.tsum_eq, ← htail_β.tsum_eq]
  have hterm : ∀ m : ℕ,
      ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ ≤
        β ^ (m + N) / (Nat.factorial (m + N) : ℝ) := by
    intro m
    have hfac_pos : (0 : ℝ) < (Nat.factorial (m + N) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + N))
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (m + N)) hfac_pos.le
  have hnorm_sum : Summable (fun m : ℕ => ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm htail_β.summable
  calc
    |∑' m : ℕ, x ^ (m + N) / (Nat.factorial (m + N) : ℝ)|
      = ‖∑' m : ℕ, x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖x ^ (m + N) / (Nat.factorial (m + N) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, β ^ (m + N) / (Nat.factorial (m + N) : ℝ) :=
        Summable.tsum_le_tsum hterm hnorm_sum htail_β.summable

/-- **Exact Quadratic Lower Bound on `I₂(β)`:**
    For every `0 ≤ β`, `β ^ 2 / 8 ≤ besselCosInt β 2`. -/
theorem besselCosInt_two_ge {β : ℝ} (hβ : 0 ≤ β) :
    β ^ 2 / 8 ≤ besselCosInt β 2 := by
  unfold besselCosInt
  have hpi : 0 < Real.pi := Real.pi_pos
  set I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) * Real.cos ((2 : ℕ) * θ)
  have hbound : ∀ N : ℕ,
      Real.pi * (β ^ 2 / 8) -
        Real.pi * (Real.exp β - ∑ m ∈ Finset.range (N + 3), β ^ m / (Nat.factorial m : ℝ)) ≤ I := by
    intro N
    set M := N + 3
    set S_M : ℝ → ℝ := fun θ =>
      ∑ m ∈ Finset.range M, (β * Real.cos θ) ^ m / (Nat.factorial m : ℝ)
    have hI_M_ge : Real.pi * (β ^ 2 / 8) ≤ ∫ θ in (0 : ℝ)..Real.pi, S_M θ * Real.cos ((2 : ℕ) * θ) := by
      have hrew :
          (fun θ : ℝ => S_M θ * Real.cos ((2 : ℕ) * θ)) =
            fun θ : ℝ =>
              ∑ m ∈ Finset.range M,
                (β ^ m / (Nat.factorial m : ℝ)) * ((Real.cos θ) ^ m * Real.cos ((2 : ℕ) * θ)) := by
        funext θ
        simp only [S_M, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow]
        ring
      rw [hrew, intervalIntegral.integral_finsetSum]
      · have h2mem : (2 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have hterm_ge := Finset.single_le_sum (f := fun m : ℕ =>
            ∫ θ in (0 : ℝ)..Real.pi,
              (β ^ m / (Nat.factorial m : ℝ)) * ((Real.cos θ) ^ m * Real.cos ((2 : ℕ) * θ)))
          (fun m _ => by
            rw [intervalIntegral.integral_const_mul]
            exact mul_nonneg (div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _))
              (integral_cos_pow_mul_cos_nonneg m 2))
          h2mem
        rw [intervalIntegral.integral_const_mul, integral_cos_sq_mul_cos_two] at hterm_ge
        have hval : (β ^ 2 / (Nat.factorial 2 : ℝ)) * (Real.pi / 4) = Real.pi * (β ^ 2 / 8) := by
          norm_num [Nat.factorial]
          ring
        linarith
      · intro m _
        have hc : Continuous (fun θ : ℝ =>
            (β ^ m / (Nat.factorial m : ℝ)) * ((Real.cos θ) ^ m * Real.cos ((2 : ℕ) * θ))) :=
          continuous_const.mul
            ((Real.continuous_cos.pow m).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        exact hc.intervalIntegrable 0 Real.pi
    have hcont_SM : Continuous (fun θ : ℝ => S_M θ * Real.cos ((2 : ℕ) * θ)) := by
      have hSM : Continuous S_M :=
        continuous_finsetSum _ fun m _ =>
          ((continuous_const.mul Real.continuous_cos).pow m).div_const _
      exact hSM.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hcont_exp : Continuous (fun θ : ℝ => Real.exp (β * Real.cos θ) * Real.cos ((2 : ℕ) * θ)) :=
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hdiff_le :
        (∫ θ in (0 : ℝ)..Real.pi, S_M θ * Real.cos ((2 : ℕ) * θ)) - I ≤
          Real.pi * (Real.exp β - ∑ m ∈ Finset.range M, β ^ m / (Nat.factorial m : ℝ)) := by
      rw [← intervalIntegral.integral_sub (hcont_SM.intervalIntegrable 0 Real.pi)
        (hcont_exp.intervalIntegrable 0 Real.pi)]
      calc
        ∫ θ in (0 : ℝ)..Real.pi,
            (S_M θ * Real.cos ((2 : ℕ) * θ) -
              Real.exp (β * Real.cos θ) * Real.cos ((2 : ℕ) * θ))
          ≤ ∫ _θ in (0 : ℝ)..Real.pi,
              (Real.exp β - ∑ m ∈ Finset.range M, β ^ m / (Nat.factorial m : ℝ)) := by
            refine intervalIntegral.integral_mono_on Real.pi_pos.le
              ((hcont_SM.sub hcont_exp).intervalIntegrable 0 Real.pi)
              (continuous_const.intervalIntegrable 0 Real.pi) fun θ _ => ?_
            have hfac : S_M θ * Real.cos ((2 : ℕ) * θ) -
                Real.exp (β * Real.cos θ) * Real.cos ((2 : ℕ) * θ) =
                -(Real.exp (β * Real.cos θ) - S_M θ) * Real.cos ((2 : ℕ) * θ) := by ring
            rw [hfac]
            have hcos_abs : |β * Real.cos θ| ≤ β := by
              rw [abs_mul, abs_of_nonneg hβ]
              nlinarith [Real.abs_cos_le_one θ]
            have habs_tail : |Real.exp (β * Real.cos θ) - S_M θ| ≤
                Real.exp β - ∑ m ∈ Finset.range M, β ^ m / (Nat.factorial m : ℝ) :=
              abs_exp_sub_partialSum_le' hcos_abs M
            have hle_abs : -(Real.exp (β * Real.cos θ) - S_M θ) * Real.cos ((2 : ℕ) * θ) ≤
                |-(Real.exp (β * Real.cos θ) - S_M θ) * Real.cos ((2 : ℕ) * θ)| := le_abs_self _
            have hprod_le : |-(Real.exp (β * Real.cos θ) - S_M θ) * Real.cos ((2 : ℕ) * θ)| ≤
                |Real.exp (β * Real.cos θ) - S_M θ| := by
              rw [abs_mul, abs_neg]
              nlinarith [Real.abs_cos_le_one (((2 : ℕ) : ℝ) * θ),
                abs_nonneg (Real.exp (β * Real.cos θ) - S_M θ)]
            exact le_trans (le_trans hle_abs hprod_le) habs_tail
        _ = Real.pi * (Real.exp β - ∑ m ∈ Finset.range M, β ^ m / (Nat.factorial m : ℝ)) := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  have hsum_β : HasSum (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ)) (Real.exp β) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp β
  have htend_part : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 3), β ^ m / (Nat.factorial m : ℝ))
      atTop (𝓝 (Real.exp β)) :=
    hsum_β.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)
  have htend_lhs : Tendsto (fun N : ℕ =>
      Real.pi * (β ^ 2 / 8) -
        Real.pi * (Real.exp β - ∑ m ∈ Finset.range (N + 3), β ^ m / (Nat.factorial m : ℝ)))
      atTop (𝓝 (Real.pi * (β ^ 2 / 8))) := by
    have h1 := ((tendsto_const_nhds (x := Real.exp β)).sub htend_part).const_mul Real.pi
    have h2 := (tendsto_const_nhds (x := Real.pi * (β ^ 2 / 8))).sub h1
    simpa using h2
  have hI_ge : Real.pi * (β ^ 2 / 8) ≤ I :=
    le_of_tendsto_of_tendsto' htend_lhs tendsto_const_nhds hbound
  have hmul : (1 / Real.pi) * (Real.pi * (β ^ 2 / 8)) ≤ (1 / Real.pi) * I :=
    mul_le_mul_of_nonneg_left hI_ge (by positivity)
  have hsimp : (1 / Real.pi) * (Real.pi * (β ^ 2 / 8)) = β ^ 2 / 8 := by
    field_simp [hpi.ne']
  have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  simpa [I, hsimp, hcast] using hmul

/-- **Strict Positivity of the Fundamental `SU(2)` Wilson Character Ratio:**
    For EVERY `0 < β`, `0 < wilsonCharRatio β 1`. -/
theorem wilsonCharRatio_one_pos {β : ℝ} (hβ : 0 < β) :
    0 < wilsonCharRatio β 1 := by
  rw [wilsonCharRatio_eq_besselCosInt_div hβ.ne' 1]
  have hb2 : 0 < besselCosInt β 2 := lt_of_lt_of_le (by positivity) (besselCosInt_two_ge hβ.le)
  exact div_pos hb2 (besselCosInt_one_pos hβ)

-- ============================================================================
-- Section 4: k-Scale Iterated Axial-Blocked Continuous SU(2) Wilson Weight
-- ============================================================================

/-- Exact `k`-scale iterated 2-to-1 axial-blocked `SU(2)` Wilson character ratio:
    `u_n^{(k)}(β) := (u_n(β)) ^ (2 ^ k)`. -/
def blockedWilsonRatio (β : ℝ) (k n : ℕ) : ℝ :=
  (wilsonCharRatio β n) ^ (2 ^ k)

/-- Scale-0 identity: `u_n^{(0)}(β) = u_n(β)`. -/
theorem blockedWilsonRatio_zero_scale (β : ℝ) (n : ℕ) :
    blockedWilsonRatio β 0 n = wilsonCharRatio β n := by
  simp [blockedWilsonRatio]

/-- Exact one-step RG squaring law: `u_n^{(k+1)}(β) = (u_n^{(k)}(β)) ^ 2`. -/
theorem blockedWilsonRatio_succ_scale (β : ℝ) (k n : ℕ) :
    blockedWilsonRatio β (k + 1) n = (blockedWilsonRatio β k n) ^ 2 := by
  unfold blockedWilsonRatio
  rw [pow_succ, pow_mul]

/-- Exact trivial-irrep normalization at every blocking scale: `u_0^{(k)}(β) = 1`. -/
theorem blockedWilsonRatio_trivial (β : ℝ) (k : ℕ) :
    blockedWilsonRatio β k 0 = 1 := by
  simp [blockedWilsonRatio, wilsonCharRatio_zero]

/-- **Exact Nonnegativity Preservation Across All Blocking Scales:**
    For all `0 ≤ β`, `k : ℕ`, `n : ℕ`, `0 ≤ blockedWilsonRatio β k n`.
    Combined with `finite_char_expansion_posDef`, this guarantees reflection positivity
    of the blocked transfer kernel at every scale `k`. -/
theorem blockedWilsonRatio_nonneg {β : ℝ} (hβ : 0 ≤ β) (k n : ℕ) :
    0 ≤ blockedWilsonRatio β k n :=
  pow_nonneg (wilsonCharRatio_nonneg hβ n) (2 ^ k)

/-- Strict upper bound `blockedWilsonRatio β k n < 1` for all `0 ≤ β`, `k : ℕ`, `n ≥ 1`. -/
theorem blockedWilsonRatio_lt_one {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    blockedWilsonRatio β k n < 1 := by
  unfold blockedWilsonRatio
  have hnn : 0 ≤ wilsonCharRatio β n := wilsonCharRatio_nonneg hβ n
  have hlt : wilsonCharRatio β n < 1 := by
    have habs := abs_wilsonCharRatio_lt_one β hn
    rwa [abs_of_nonneg hnn] at habs
  have hpow_ne : 2 ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact pow_lt_one₀ hnn hlt hpow_ne

/-- Strict positivity of the blocked fundamental mode `0 < u_1^{(k)}(β)` for all `0 < β, k`. -/
theorem blockedWilsonRatio_one_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 < blockedWilsonRatio β k 1 :=
  pow_pos (wilsonCharRatio_one_pos hβ) (2 ^ k)

/-- **Exact `n`-Dependent Multiscale Step Contraction:**
    For all `0 < β`, `k : ℕ`, `n : ℕ`,
    `u_{n+1}^{(k)}(β) ≤ (β / (2 * (n + 2))) ^ (2 ^ k) * u_n^{(k)}(β)`. -/
theorem blockedWilsonRatio_succ_le_sq {β : ℝ} (hβ : 0 < β) (k n : ℕ) :
    blockedWilsonRatio β k (n + 1) ≤
      (β / (2 * (n + 2 : ℝ))) ^ (2 ^ k) * blockedWilsonRatio β k n := by
  unfold blockedWilsonRatio
  rw [← mul_pow]
  exact pow_le_pow_left₀ (wilsonCharRatio_nonneg hβ.le (n + 1))
    (wilsonCharRatio_succ_le hβ n) (2 ^ k)

/-- **Uniform Higher-Spin Step Contraction (`n ≥ 1`):**
    For all `0 < β`, `k : ℕ`, `1 ≤ n`,
    `u_{n+1}^{(k)}(β) ≤ (β / 6) ^ (2 ^ k) * u_n^{(k)}(β)`. -/
theorem blockedWilsonRatio_succ_le_div_six {β : ℝ} (hβ : 0 < β) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    blockedWilsonRatio β k (n + 1) ≤
      (β / 6) ^ (2 ^ k) * blockedWilsonRatio β k n := by
  unfold blockedWilsonRatio
  rw [← mul_pow]
  exact pow_le_pow_left₀ (wilsonCharRatio_nonneg hβ.le (n + 1))
    (wilsonCharRatio_succ_le_div_six hβ hn) (2 ^ k)

/-- **Fundamental-Mode Blocked Decay:**
    For all `0 < β`, `k : ℕ`, `u_1^{(k)}(β) ≤ (β / 4) ^ (2 ^ k)`. -/
theorem blockedWilsonRatio_one_le {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    blockedWilsonRatio β k 1 ≤ (β / 4) ^ (2 ^ k) :=
  pow_le_pow_left₀ (wilsonCharRatio_nonneg hβ.le 1) (wilsonCharRatio_one_le hβ) (2 ^ k)

/-- **Exact All-Order Multiscale Decay of Blocked Character Ratios:**
    For all `0 < β`, `k : ℕ`, `n : ℕ`,
    `u_{n+1}^{(k)}(β) ≤ (β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)`. -/
theorem blockedWilsonRatio_multiscale_decay {β : ℝ} (hβ : 0 < β) (k n : ℕ) :
    blockedWilsonRatio β k (n + 1) ≤
      (β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k) := by
  unfold blockedWilsonRatio
  have hgeom := wilsonCharRatio_geometric_bound hβ n
  have hpow := pow_le_pow_left₀ (wilsonCharRatio_nonneg hβ.le (n + 1)) hgeom (2 ^ k)
  rw [mul_pow, ← pow_mul] at hpow
  exact hpow

/-- Relative irrelevant-to-fundamental ratio at blocking scale `k`:
    `r_n^{(k)}(β) := u_{n+1}^{(k)}(β) / u_1^{(k)}(β)`. -/
def relIrrelevantRatio (β : ℝ) (k n : ℕ) : ℝ :=
  blockedWilsonRatio β k (n + 1) / blockedWilsonRatio β k 1

/-- **Exact Quadratic Contraction of Relative Irrelevant Modes Across RG Scales:**
    `r_n^{(k+1)}(β) = (r_n^{(k)}(β)) ^ 2`. -/
theorem relIrrelevantRatio_succ_scale (β : ℝ) (k n : ℕ) :
    relIrrelevantRatio β (k + 1) n = (relIrrelevantRatio β k n) ^ 2 := by
  unfold relIrrelevantRatio
  rw [blockedWilsonRatio_succ_scale, blockedWilsonRatio_succ_scale, div_pow]

/-- Exact scale-`k` power identity: `r_n^{(k)}(β) = (r_n^{(0)}(β)) ^ (2 ^ k)`. -/
theorem relIrrelevantRatio_eq_pow (β : ℝ) (k n : ℕ) :
    relIrrelevantRatio β k n = (relIrrelevantRatio β 0 n) ^ (2 ^ k) := by
  unfold relIrrelevantRatio blockedWilsonRatio
  simp only [pow_zero, pow_one, div_pow]

/-- **Double-Exponential Suppression of All Higher-Spin Irrelevant Modes:**
    For every `0 < β`, every blocking scale `k : ℕ`, and every `n : ℕ`:
    `r_n^{(k)}(β) ≤ (β / 6) ^ (n * 2 ^ k)`. -/
theorem relIrrelevantRatio_le {β : ℝ} (hβ : 0 < β) (k n : ℕ) :
    relIrrelevantRatio β k n ≤ (β / 6) ^ (n * 2 ^ k) := by
  have hbase : ∀ m : ℕ, blockedWilsonRatio β k (m + 1) ≤
      (β / 6) ^ (m * 2 ^ k) * blockedWilsonRatio β k 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m' ih =>
      have hstep := blockedWilsonRatio_succ_le_div_six hβ k (n := m' + 1) (by omega)
      have hmul : (β / 6) ^ (2 ^ k) * blockedWilsonRatio β k (m' + 1) ≤
          (β / 6) ^ (2 ^ k) * ((β / 6) ^ (m' * 2 ^ k) * blockedWilsonRatio β k 1) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      calc
        blockedWilsonRatio β k (m' + 2)
          ≤ (β / 6) ^ (2 ^ k) * blockedWilsonRatio β k (m' + 1) := hstep
        _ ≤ (β / 6) ^ (2 ^ k) * ((β / 6) ^ (m' * 2 ^ k) * blockedWilsonRatio β k 1) := hmul
        _ = (β / 6) ^ ((m' + 1) * 2 ^ k) * blockedWilsonRatio β k 1 := by
            rw [Nat.add_mul, one_mul, pow_add]
            ring
  unfold relIrrelevantRatio
  rw [div_le_iff₀ (blockedWilsonRatio_one_pos hβ k)]
  exact hbase n

-- ============================================================================
-- Section 5: All-Order Blocked Generating-Function Convergence & Kernel Positivity
-- ============================================================================

/-- Telescoping identity `HasSum (fun n => (n + 1) * r^n) (1 / (1 - r)^2)` for `0 ≤ r < 1`. -/
private lemma hasSum_nat_succ_mul_pow' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htele : ∀ N : ℕ,
      (1 - r) * ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n =
        (∑ n ∈ Finset.range N, r ^ n) - (N : ℝ) * r ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hg : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ n) atTop (𝓝 (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).tendsto_sum_nat
  have htail : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have hpart :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n)
        atTop (𝓝 (1 / (1 - r) ^ 2)) := by
    have hfun : (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) =
        fun N : ℕ => ((∑ n ∈ Finset.range N, r ^ n) - (N : ℝ) * r ^ N) / (1 - r) := by
      funext N
      rw [← htele N, mul_div_cancel_left₀ _ h1r]
    rw [hfun]
    have hlim := (hg.sub htail).div_const (1 - r)
    have hval : ((1 - r)⁻¹ - 0) / (1 - r) = 1 / (1 - r) ^ 2 := by
      field_simp [h1r]; ring
    rwa [hval] at hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr hpart

/-- Telescoping identity `HasSum (fun n => ((n+1)*(n+2)/2) * r^n) (1 / (1 - r)^3)` for `0 ≤ r < 1`. -/
private lemma hasSum_triangular_mul_pow' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n) (1 / (1 - r) ^ 3) := by
  have h1r : 1 - r ≠ 0 := by linarith
  have htele : ∀ N : ℕ,
      (1 - r) * ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n =
        (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) -
          (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n)
      atTop (𝓝 (1 / (1 - r) ^ 2)) :=
    (hasSum_nat_succ_mul_pow' hr0 hr1).tendsto_sum_nat
  have htail1 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0 hr1
  have htail2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  have htail : Tendsto (fun N : ℕ => (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) atTop (𝓝 0) := by
    have hfun : (fun N : ℕ => (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) =
        fun N : ℕ => ((N : ℝ) ^ 2 * r ^ N + (N : ℝ) * r ^ N) / 2 := by
      funext N; ring
    rw [hfun]
    simpa using (htail2.add htail1).div_const 2
  have hpart :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n)
        atTop (𝓝 (1 / (1 - r) ^ 3)) := by
    have hfun :
        (fun N : ℕ => ∑ n ∈ Finset.range N, (((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * r ^ n) =
          fun N : ℕ =>
            ((∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * r ^ n) -
              (((N : ℝ) * ((N : ℝ) + 1)) / 2) * r ^ N) / (1 - r) := by
      funext N
      rw [← htele N, mul_div_cancel_left₀ _ h1r]
    rw [hfun]
    have hlim := (h2.sub htail).div_const (1 - r)
    have hval : (1 / (1 - r) ^ 2 - 0) / (1 - r) = 1 / (1 - r) ^ 3 := by
      field_simp [h1r]; ring
    rwa [hval] at hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr hpart

/-- All-order blocked `SU(2)` representation generating function at scale `k`:
    `∑' n, (n + 2)^2 * u_{n+1}^{(k)}(β)`. -/
def blockedAllOrderRepSum (β : ℝ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1)

/-- Pointwise termwise majorant for the blocked all-order representation sum. -/
private lemma blockedAllOrderRepTerm_le {β : ℝ} (hβ : 0 < β) (k n : ℕ) :
    ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1) ≤
      (4 * (β / 4) ^ (2 ^ k)) *
        ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * ((β / 6) ^ (2 ^ k)) ^ n) := by
  have hdec := blockedWilsonRatio_multiscale_decay hβ k n
  have h1 : ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1) ≤
      ((n + 2 : ℝ) ^ 2) * ((β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)) :=
    mul_le_mul_of_nonneg_left hdec (by positivity)
  have h2 : (n + 2 : ℝ) ^ 2 ≤ 2 * (n + 1 : ℝ) * (n + 2 : ℝ) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have h3 : ((n + 2 : ℝ) ^ 2) * ((β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)) ≤
      (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) * ((β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have hpow : (β / 6) ^ (n * 2 ^ k) = ((β / 6) ^ (2 ^ k)) ^ n := by
    rw [mul_comm, pow_mul]
  calc
    ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1)
      ≤ (2 * (n + 1 : ℝ) * (n + 2 : ℝ)) * ((β / 4) ^ (2 ^ k) * (β / 6) ^ (n * 2 ^ k)) :=
        le_trans h1 h3
    _ = (4 * (β / 4) ^ (2 ^ k)) *
          ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * ((β / 6) ^ (2 ^ k)) ^ n) := by
        rw [hpow]; ring

/-- **Unconditional All-Order Blocked Generating-Function Convergence:**
    For every `0 < β < 6` and every blocking scale `k : ℕ`, the blocked representation
    generating function `∑' n, (n + 2)^2 * u_{n+1}^{(k)}(β)` is unconditionally summable. -/
theorem summable_blockedAllOrderRepSum {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) :
    Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1)) := by
  have hr0 : 0 ≤ (β / 6) ^ (2 ^ k) := by positivity
  have hr1 : (β / 6) ^ (2 ^ k) < 1 :=
    pow_lt_one₀ (by positivity) (by linarith) (pow_ne_zero k (by norm_num))
  have hmaj :
      Summable (fun n : ℕ =>
        (4 * (β / 4) ^ (2 ^ k)) *
          ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * ((β / 6) ^ (2 ^ k)) ^ n)) :=
    (hasSum_triangular_mul_pow' hr0 hr1).summable.mul_left (4 * (β / 4) ^ (2 ^ k))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => blockedAllOrderRepTerm_le hβ0 k n) hmaj
  exact mul_nonneg (by positivity) (blockedWilsonRatio_nonneg hβ0.le k (n + 1))

/-- **Closed-Form Multiscale Envelope of the Blocked Generating Function:**
    For every `0 < β < 6` and every blocking scale `k : ℕ`,
    `∑' n, (n + 2)^2 * u_{n+1}^{(k)}(β) ≤ 4 * (β / 4)^(2^k) / (1 - (β / 6)^(2^k))^3`. -/
theorem blockedAllOrderRepSum_le {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) :
    blockedAllOrderRepSum β k ≤
      4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3 := by
  unfold blockedAllOrderRepSum
  have hr0 : 0 ≤ (β / 6) ^ (2 ^ k) := by positivity
  have hr1 : (β / 6) ^ (2 ^ k) < 1 :=
    pow_lt_one₀ (by positivity) (by linarith) (pow_ne_zero k (by norm_num))
  have htri := hasSum_triangular_mul_pow' hr0 hr1
  have hmaj := htri.mul_left (4 * (β / 4) ^ (2 ^ k))
  have hsum := summable_blockedAllOrderRepSum hβ0 hβ6 k
  calc
    ∑' n : ℕ, ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1)
      ≤ ∑' n : ℕ,
          (4 * (β / 4) ^ (2 ^ k)) *
            ((((n + 1 : ℝ) * (n + 2 : ℝ)) / 2) * ((β / 6) ^ (2 ^ k)) ^ n) :=
        Summable.tsum_le_tsum (fun n => blockedAllOrderRepTerm_le hβ0 k n) hsum hmaj.summable
    _ = (4 * (β / 4) ^ (2 ^ k)) * (1 / (1 - (β / 6) ^ (2 ^ k)) ^ 3) := hmaj.tsum_eq
    _ = 4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3 := by ring

/-- Exact `k`-scale axial-blocked `SU(2)` Wilson class-function kernel on `[0, π]`:
    `w_β^{(k)}(θ) = ∑' n, (n + 1) * u_n^{(k)}(β) * χ_n(θ)`. -/
def blockedWilsonKernel (β : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  su2CharSeries (blockedWilsonRatio β k) θ

/-- Unconditional summability of the full `k`-scale blocked Wilson kernel series
    for every `0 < β < 6`, `k : ℕ`, `θ : ℝ`. -/
theorem summable_blockedWilsonKernel {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) (θ : ℝ) :
    Summable (fun n : ℕ => (n + 1 : ℝ) * blockedWilsonRatio β k n * su2Char n θ) := by
  apply summable_su2CharSeries
  have hshift :
      Summable (fun n : ℕ => ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * |blockedWilsonRatio β k (n + 1)|) := by
    have hsum := summable_blockedAllOrderRepSum hβ0 hβ6 k
    convert hsum using 1
    funext n
    rw [abs_of_nonneg (blockedWilsonRatio_nonneg hβ0.le k (n + 1))]
    push_cast
    ring
  exact (summable_nat_add_iff 1).mp hshift

/-- Exact decomposition `w_β^{(k)}(θ) = 1 + ∑' n, (n + 2) * u_{n+1}^{(k)}(β) * χ_{n+1}(θ)`. -/
theorem blockedWilsonKernel_eq_one_add {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) (θ : ℝ) :
    blockedWilsonKernel β k θ =
      1 + ∑' n : ℕ, (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ := by
  unfold blockedWilsonKernel su2CharSeries
  rw [(summable_blockedWilsonKernel hβ0 hβ6 k θ).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_mul, blockedWilsonRatio_trivial, su2Char]
  congr 1
  congr 1
  funext n
  push_cast
  ring

/-- **Strict Positivity at the Identity:** `1 ≤ blockedWilsonKernel β k 0` (hence `> 0`)
    for every `0 < β < 6` and every blocking scale `k : ℕ`. -/
theorem blockedWilsonKernel_zero_ge_one {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) :
    1 ≤ blockedWilsonKernel β k 0 := by
  rw [blockedWilsonKernel_eq_one_add hβ0 hβ6 k 0]
  have hnn : 0 ≤ ∑' n : ℕ, (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) 0 := by
    refine tsum_nonneg fun n => ?_
    rw [su2Char_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (blockedWilsonRatio_nonneg hβ0.le k (n + 1)))
      (by positivity)
  linarith

/-- **Pointwise Strict Positivity of the Blocked Wilson Kernel:**
    Whenever `blockedAllOrderRepSum β k < 1`, `0 < blockedWilsonKernel β k θ` for EVERY `θ : ℝ`. -/
theorem blockedWilsonKernel_pos {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ)
    (hlt : blockedAllOrderRepSum β k < 1) (θ : ℝ) :
    0 < blockedWilsonKernel β k θ := by
  rw [blockedWilsonKernel_eq_one_add hβ0 hβ6 k θ]
  have hsum_maj := summable_blockedAllOrderRepSum hβ0 hβ6 k
  have hterm : ∀ n : ℕ,
      -((n + 2 : ℝ) ^ 2 * blockedWilsonRatio β k (n + 1)) ≤
        (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ := by
    intro n
    have hchar := (abs_le.mp (abs_su2Char_le (n + 1) θ)).1
    have hnn : 0 ≤ (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) :=
      mul_nonneg (by positivity) (blockedWilsonRatio_nonneg hβ0.le k (n + 1))
    have hcast : -((n + 1 : ℕ) + 1 : ℝ) = -(n + 2 : ℝ) := by push_cast; ring
    rw [hcast] at hchar
    nlinarith
  have hsum_tail :
      Summable (fun n : ℕ => (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ) := by
    have h0 := (summable_nat_add_iff 1).mpr (summable_blockedWilsonKernel hβ0 hβ6 k θ)
    have heq : (fun n : ℕ => ((n + 1 : ℕ) + 1 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ) =
        fun n : ℕ => (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ := by
      funext n; push_cast; ring
    rwa [heq] at h0
  have hle :
      -blockedAllOrderRepSum β k ≤
        ∑' n : ℕ, (n + 2 : ℝ) * blockedWilsonRatio β k (n + 1) * su2Char (n + 1) θ := by
    unfold blockedAllOrderRepSum
    rw [← tsum_neg]
    exact Summable.tsum_le_tsum hterm hsum_maj.neg hsum_tail
  linarith

/-- **Explicit Strong-Coupling Window for Everywhere-Positive Blocked Wilson Kernel:**
    For EVERY `0 < β ≤ 1 / 2` and EVERY blocking scale `k : ℕ`, `0 < blockedWilsonKernel β k θ`
    for all `θ : ℝ`. -/
theorem blockedWilsonKernel_pos_strong {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (k : ℕ) (θ : ℝ) :
    0 < blockedWilsonKernel β k θ := by
  have hβ6 : β < 6 := by linarith
  apply blockedWilsonKernel_pos hβ0 hβ6 k _ θ
  have henv := blockedAllOrderRepSum_le hβ0 hβ6 k
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hβ4_le : (β / 4) ^ (2 ^ k) ≤ β / 4 :=
    pow_le_of_le_one (by positivity) (by linarith) (by omega)
  have hβ6_le : (β / 6) ^ (2 ^ k) ≤ β / 6 :=
    pow_le_of_le_one (by positivity) (by linarith) (by omega)
  have h1m : (11 / 12 : ℝ) ≤ 1 - (β / 6) ^ (2 ^ k) := by linarith
  have hden : (11 / 12 : ℝ) ^ 3 ≤ (1 - (β / 6) ^ (2 ^ k)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1m 3
  have hnum : 4 * (β / 4) ^ (2 ^ k) ≤ 1 / 2 := by linarith
  have hden_pos : (0 : ℝ) < (1 - (β / 6) ^ (2 ^ k)) ^ 3 := by positivity
  have hfrac : 4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3 ≤
      (1 / 2 : ℝ) / (11 / 12 : ℝ) ^ 3 := by
    calc
      4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3
        ≤ (1 / 2 : ℝ) / (1 - (β / 6) ^ (2 ^ k)) ^ 3 :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ ≤ (1 / 2 : ℝ) / (11 / 12 : ℝ) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hlt1 : (1 / 2 : ℝ) / (11 / 12 : ℝ) ^ 3 < 1 := by norm_num
  linarith

-- ============================================================================
-- Section 6: Scaling of the defined number `axialStringTension` under blocking
--            (an identity for `-log` of a power; no Wilson-loop expectation)
-- ============================================================================

/-- Effective fundamental axial string tension / coupling at blocking scale `k`:
    `σ_k(β) := -ln (u_1^{(k)}(β))`. -/
def axialStringTension (β : ℝ) (k : ℕ) : ℝ :=
  -Real.log (blockedWilsonRatio β k 1)

/-- Strict positivity of the effective axial string tension `σ_k(β) > 0` for all `0 < β, k`. -/
theorem axialStringTension_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    0 < axialStringTension β k := by
  unfold axialStringTension
  have hpos := blockedWilsonRatio_one_pos hβ k
  have hlt := blockedWilsonRatio_lt_one hβ.le k (n := 1) (by omega)
  have hlog : Real.log (blockedWilsonRatio β k 1) < 0 := Real.log_neg hpos hlt
  linarith

/-- **Exact Linear String-Tension Scaling With Coarse Path Length `2 ^ k`:**
    For every `β : ℝ` and every blocking scale `k : ℕ`,
    `-ln u_1^{(k)}(β) = 2^k * (-ln u_1(β))`. -/
theorem axialStringTension_scaling (β : ℝ) (k : ℕ) :
    axialStringTension β k = (2 ^ k : ℝ) * axialStringTension β 0 := by
  unfold axialStringTension blockedWilsonRatio
  rw [pow_zero, pow_one, Real.log_pow]
  push_cast
  ring

/-- **Exact One-Step String-Tension Doubling:**
    `σ_{k+1}(β) = 2 * σ_k(β)` for every `β : ℝ` and `k : ℕ`. -/
theorem axialStringTension_doubling (β : ℝ) (k : ℕ) :
    axialStringTension β (k + 1) = 2 * axialStringTension β k := by
  rw [axialStringTension_scaling β (k + 1), axialStringTension_scaling β k, pow_succ]
  ring

/-- **Explicit Strong-Coupling String-Tension Lower Bound:**
    For every `0 < β` and `k : ℕ`, `2^k * (-ln (β / 4)) ≤ σ_k(β)`. -/
theorem axialStringTension_lower_bound {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    (2 ^ k : ℝ) * (-Real.log (β / 4)) ≤ axialStringTension β k := by
  rw [axialStringTension_scaling β k]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold axialStringTension
  rw [blockedWilsonRatio_zero_scale]
  have hlog : Real.log (wilsonCharRatio β 1) ≤ Real.log (β / 4) :=
    Real.log_le_log (wilsonCharRatio_one_pos hβ) (wilsonCharRatio_one_le hβ)
  linarith

-- ============================================================================
-- Section 7: Direct Bridge to Physical `SU(2)` Haar / Wilson Measure
-- ============================================================================

/-- **Physical `SU(2)` Axial-Blocking Contraction & Scaling Theorem:**
    For any probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    (in particular `s3HypersphericalMeasure`), any `0 < β < 6`, and any blocking scale `k : ℕ`:
    1. `∫ u, exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0`,
    2. `0 < blockedWilsonRatio β k 1` and `∀ n, 0 ≤ blockedWilsonRatio β k n`,
    3. every higher-spin irrelevant mode contracts double-exponentially:
       `∀ n, relIrrelevantRatio β k n ≤ (β / 6) ^ (n * 2 ^ k)`,
    4. the blocked all-order representation sum converges with closed-form envelope
       `blockedAllOrderRepSum β k ≤ 4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3`,
    5. the effective axial string tension scales linearly with coarse path length `2 ^ k`:
       `axialStringTension β k = (2 ^ k : ℝ) * axialStringTension β 0`. -/
theorem su2_physical_axial_blocking_contraction
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    {β : ℝ} (hβ0 : 0 < β) (hβ6 : β < 6) (k : ℕ) :
    (∫ u, Real.exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0) ∧
    (0 < blockedWilsonRatio β k 1 ∧ ∀ n : ℕ, 0 ≤ blockedWilsonRatio β k n) ∧
    (∀ n : ℕ, relIrrelevantRatio β k n ≤ (β / 6) ^ (n * 2 ^ k)) ∧
    (Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * blockedWilsonRatio β k (n + 1)) ∧
      blockedAllOrderRepSum β k ≤
        4 * (β / 4) ^ (2 ^ k) / (1 - (β / 6) ^ (2 ^ k)) ^ 3) ∧
    axialStringTension β k = (2 ^ k : ℝ) * axialStringTension β 0 :=
  ⟨su2_boltzmann_integral_eq_wilsonCharCoeff_zero μH hLaw β,
   ⟨blockedWilsonRatio_one_pos hβ0 k, fun n => blockedWilsonRatio_nonneg hβ0.le k n⟩,
   fun n => relIrrelevantRatio_le hβ0 k n,
   ⟨summable_blockedAllOrderRepSum hβ0 hβ6 k, blockedAllOrderRepSum_le hβ0 hβ6 k⟩,
   axialStringTension_scaling β k⟩

end

open MathIR.YM.SU2WilsonConnectedCorrelatorDecay
  (su2CharRatio su2CharRatio_strictAnti su2CharRatio_one_eq_u1)
open MathIR.YM.SU2WilsonInformationGeometryBridge
open MathIR.YM.WilsonChessboardAndClusterGap (u1 u1_nonneg u1_lt_one)
open MathIR.YM.AllOrderCharacterFactorialKP

private theorem wilsonRatio_eq_correlatorRatio {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    wilsonCharRatio β n = su2CharRatio β n := by
  rw [wilsonCharRatio_eq_besselCosInt_div hβ.ne']
  unfold besselCosInt su2CharRatio
    MathIR.YM.SU2WilsonConnectedCorrelatorDecay.besselCosInt
  simp_rw [mul_comm (Real.exp (_ * Real.cos _))]
  rw [mul_div_mul_left _ _ (by positivity : (1 / Real.pi : ℝ) ≠ 0)]

/-- A quantitative all-spin damping rate for the literal normalized Wilson
plaquette coefficients, valid even outside the strong-coupling window. -/
theorem wilsonCharRatio_le_weakCouplingFactor {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : 1 ≤ n) :
    wilsonCharRatio β n ≤ β/(β+3/2) := by
  have hm : Antitone (su2CharRatio β) :=
    (strictAnti_nat_of_succ_lt fun n => su2CharRatio_strictAnti hβ n).antitone
  rw [wilsonRatio_eq_correlatorRatio hβ]
  apply (hm hn).trans
  rw [su2CharRatio_one_eq_u1 hβ]
  have hv := s3_variance_pos β
  rw [s3_var_eq_sd_closed_form hβ.ne'] at hv
  change 0 < 1 - (3 / β) * u1 β - (u1 β)^2 at hv
  have h0 := u1_nonneg hβ.le
  have h1 := (u1_lt_one hβ).le
  have hb : 0 < β + 3/2 := by positivity
  have hq : (u1 β)^2 + 1 ≥ 2 * u1 β := by nlinarith only [sq_nonneg (1-u1 β)]
  have hs : (3/β) * u1 β ≤ 2 * (1-u1 β) := by linarith only [hv,hq]
  have ht := mul_le_mul_of_nonneg_left hs hβ.le
  rw [← mul_assoc, mul_div_cancel₀ _ hβ.ne'] at ht
  rw [le_div_iff₀ hb]
  nlinarith only [ht]

/-- Iterated exact axial convolution enters a small coefficient regime
with a controlled all-order tail at every positive bare coupling. -/
theorem blockedAllOrderRepSum_le_weakCouplingFactor {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    blockedAllOrderRepSum β k ≤
      (β/(β+3/2))^(2^k-1) * su2AllOrderRepSum β := by
  let q : ℝ := β/(β+3/2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hel : 1 ≤ (2 : ℕ)^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hsum := summable_su2AllOrderRepSum_all_beta hβ.le
  let f := fun n : ℕ => ((n + 2 : ℝ)^2) * blockedWilsonRatio β k (n+1)
  let g := fun n : ℕ => q^(2^k-1) * (((n+2 : ℝ)^2) * wilsonCharRatio β (n+1))
  have hg : Summable g := hsum.mul_left _
  have hnn (n : ℕ) : 0 ≤ f n := by
    dsimp [f,blockedWilsonRatio]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (wilsonCharRatio_nonneg hβ.le _) _)
  have hle (n : ℕ) : f n ≤ g n := by
    let u := wilsonCharRatio β (n+1)
    have hu := wilsonCharRatio_nonneg hβ.le (n+1)
    have hbound : u ≤ q := wilsonCharRatio_le_weakCouplingFactor hβ (by omega)
    have hp := pow_le_pow_left₀ hu hbound (2^k-1)
    have he : 2^k = (2^k-1)+1 := by omega
    dsimp [f,g,blockedWilsonRatio]
    change ((n+2 : ℝ)^2)*u^(2^k) ≤ q^(2^k-1)*(((n+2 : ℝ)^2)*u)
    calc
      _ = ((n+2 : ℝ)^2) * (u^(2^k-1)*u) := by
        congr 1
        exact (congrArg (fun e : ℕ => u^e) he).trans (pow_succ _ _)
      _ ≤ ((n+2 : ℝ)^2) * (q^(2^k-1)*u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hu) (sq_nonneg _)
      _ = _ := by ring
  have hfs := Summable.of_nonneg_of_le hnn hle hg
  change ∑' n, f n ≤ q^(2^k-1)*su2AllOrderRepSum β
  unfold su2AllOrderRepSum
  rw [← tsum_mul_left]
  exact hfs.tsum_le_tsum hle hg

/-- Explicit dyadic scale for the unweighted norm of the exact axial
convolution component. The required power of two is quadratic in beta
for a fixed target radius. -/
theorem blockedAllOrderRepSum_le_exp_neg_of_axial_scale {β η : ℝ}
    (hβ : 0 < β) {k : ℕ}
    (hscale : β + η ≤ (((2 : ℕ)^k-1 : ℕ) : ℝ) * ((3/2 : ℝ)/(β+3/2))) :
    blockedAllOrderRepSum β k ≤ Real.exp (-η) := by
  let d : ℝ := (3/2 : ℝ)/(β+3/2)
  let m : ℕ := 2^k-1
  let q : ℝ := β/(β+3/2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcoef : q = 1 + (-d) := by
    dsimp [q,d]
    field_simp
    ring
  have hqe : q ≤ Real.exp (-d) := hcoef.le.trans (by simpa only [add_comm] using Real.add_one_le_exp (-d))
  have hpow : q^m ≤ Real.exp (-(m : ℝ)*d) := by
    have hh := pow_le_pow_left₀ hq hqe m
    rw [← Real.exp_nat_mul, mul_neg] at hh
    simpa only [neg_mul] using hh
  have hrep : su2AllOrderRepSum β ≤ Real.exp β := by
    have hh := su2AllOrderRepSum_le_factorial hβ.le
    have h1 : 1+β/2 ≤ Real.exp (β/2) := by simpa only [add_comm] using Real.add_one_le_exp (β/2)
    calc
      _ ≤ (1 + β/2) * Real.exp (β/2) - 1 := hh
      _ ≤ Real.exp (β/2) * Real.exp (β/2) :=
        (sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _))
      _ = _ := by rw [← Real.exp_add, add_halves]
  calc
    _ ≤ q^m * su2AllOrderRepSum β := blockedAllOrderRepSum_le_weakCouplingFactor hβ k
    _ ≤ Real.exp (-(m : ℝ)*d) * Real.exp β :=
      mul_le_mul hpow hrep (tsum_nonneg (fun n =>
        mul_nonneg (sq_nonneg _) (wilsonCharRatio_nonneg hβ.le (n+1)))) (Real.exp_nonneg _)
    _ = Real.exp (-(m : ℝ)*d+β) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by change β+η ≤ (m : ℝ)*d at hscale; linarith only [hscale])

/-- The exact axial Wilson kernel is uniformly within its all-order
character budget of Haar density one, at every bare coupling. -/
theorem abs_blockedWilsonKernel_sub_one_le_all_beta {β : ℝ} (hβ : 0 < β)
    (k : ℕ) (θ : ℝ) :
    |blockedWilsonKernel β k θ - 1| ≤ blockedAllOrderRepSum β k := by
  let f := fun n : ℕ => ((n+2 : ℝ)^2) * blockedWilsonRatio β k (n+1)
  let g := fun n : ℕ => (n+2 : ℝ) * blockedWilsonRatio β k (n+1) * su2Char (n+1) θ
  have hb (n : ℕ) := blockedWilsonRatio_nonneg hβ.le k (n+1)
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hb n)) ?_
      (summable_su2AllOrderRepSum_all_beta hβ.le)
    intro n
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold blockedWilsonRatio
    have hu := wilsonCharRatio_nonneg hβ.le (n+1)
    have h1 : wilsonCharRatio β (n+1) ≤ 1 :=
      (le_abs_self _).trans (abs_wilsonCharRatio_lt_one β (by omega : 1 ≤ n+1)).le
    simpa only [pow_one] using pow_le_pow_of_le_one hu h1
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)))
  have hg_le (n : ℕ) : ‖g n‖ ≤ f n := by
    simp only [g, f, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb n),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ n+2)]
    have hchar : |su2Char (n+1) θ| ≤ (n+2 : ℝ) := by
      convert abs_su2Char_le (n+1) θ using 1
      push_cast
      ring
    calc
      _ ≤ ((n+2 : ℝ) * blockedWilsonRatio β k (n+1)) * (n+2) :=
        mul_le_mul_of_nonneg_left hchar (mul_nonneg (by positivity) (hb n))
      _ = _ := by ring
  have hg := Summable.of_norm_bounded hf hg_le
  have hsplit : blockedWilsonKernel β k θ = 1 + ∑' n, g n := by
    unfold blockedWilsonKernel su2CharSeries
    let q := fun n : ℕ => ((n+1 : ℕ) + 1 : ℝ) * blockedWilsonRatio β k (n+1) *
      su2Char (n+1) θ
    have hfun : q = g := by
      funext n
      dsimp [q,g]
      push_cast
      ring
    have hshift : Summable q := hfun ▸ hg
    have hwhole : Summable (fun n : ℕ => (n+1 : ℝ) * blockedWilsonRatio β k n * su2Char n θ) :=
      (summable_nat_add_iff 1).mp hshift
    rw [hwhole.tsum_eq_zero_add]
    have hz : ((0 : ℕ) + 1 : ℝ) * blockedWilsonRatio β k 0 * su2Char 0 θ = 1 := by
      simp only [Nat.cast_zero, zero_add, one_mul, blockedWilsonRatio_trivial, su2Char]
    rw [hz]
    change (1 : ℝ) + ∑' n, q n = 1 + ∑' n, g n
    rw [hfun]
  rw [hsplit, add_sub_cancel_left]
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hg_le hf
  change ‖∑' n, g n‖ ≤ ∑' n, f n
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hg_le hf)

#print axioms abs_blockedWilsonKernel_sub_one_le_all_beta

#print axioms blockedAllOrderRepSum_le_exp_neg_of_axial_scale

#print axioms wilsonCharRatio_le_weakCouplingFactor
#print axioms blockedAllOrderRepSum_le_weakCouplingFactor

end MathIR.YM.SU2AxialBlockingFiberConvolution

#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.haarConv_char_self
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.haarConv_finite_char_expansion
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.finite_char_expansion_posDef
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.su2WeylAvg_su2FiberConvFin_mul
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.wilsonCharRatio_one_pos
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.blockedWilsonRatio_succ_le_sq
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.relIrrelevantRatio_succ_scale
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.relIrrelevantRatio_le
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.summable_blockedAllOrderRepSum
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.blockedAllOrderRepSum_le
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.blockedWilsonKernel_pos_strong
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.axialStringTension_scaling
#print axioms MathIR.YM.SU2AxialBlockingFiberConvolution.su2_physical_axial_blocking_contraction
