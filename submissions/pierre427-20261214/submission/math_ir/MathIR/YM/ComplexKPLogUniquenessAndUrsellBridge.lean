/-
  MathIR/YM/ComplexKPLogUniquenessAndUrsellBridge.lean

  S1 Canonical Normalized Holomorphic Logarithm Uniqueness & Exact Taylor-to-Ursell
  Coefficient Identity (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings,
  standard axioms `[propext, Classical.choice, Quot.sound]`).

  Proves the two analytic-combinatorial prerequisites between `ComplexKPCauchyTailBridge`
  and `SU2PeriodicUrsellFamilyLiftBridge`:
  1. **S1 (Uniqueness & Canonical Derivative Determination of Normalized `log Z`):**
     - `holomorphic_log_unique_on_ball`: any two holomorphic functions `g₁, g₂` on
       `ball 0 r` (`r > 0`) with `Complex.exp (g₁ z) = Complex.exp (g₂ z)` and `g₁ 0 = g₂ 0`
       agree identically on `ball 0 r`.
     - `taylorCoeff_eq_canonicalLogCoeff`: for every holomorphic `g` on `ball 0 r` with
       `Complex.exp (g z) = Z z` and `g 0 = 0`, `taylorCoeff g n = canonicalLogCoeff Z n`,
       where `canonicalLogCoeff Z 0 = 0` and
       `canonicalLogCoeff Z (n + 1) = ((n + 1)! : ℂ)⁻¹ * iteratedDeriv n (deriv Z / Z) 0`.
  2. **Graph-Dependent Ursell Weight & Disconnected Vanishing:**
     - `ursellWeight G`: defined for any graph `G : Fin k → Fin k → Prop` via ordered
       `G`-independent partitions of `Fin k`:
         `∑ m ∈ Finset.Icc 1 k, ((-1)^(m-1) / m) * (orderedIndepPartitions G m).card`.
     - `ursellWeight_eq_zero_of_not_connected`: for symmetric `G`, if `¬ IndexGraphConnected G`,
       then `ursellWeight G = 0` (proved via finite polarization on `Finset (Fin k)` and
       factorization of the independent-set polynomial `indepPoly G T`).
  3. **Exact Taylor-to-Ursell Coefficient Identity for `complexPolymerZ`:**
     - `canonicalLogCoeff_complexPolymerZ_eq_ursell_sum`: for every finite polymer system
       `(incompat, w, sz, Λ)` with `incompat` symmetric, reflexive on `Λ`, and `1 ≤ sz γ`
       on `Λ`, and every `n ≥ 1`:
         `canonicalLogCoeff (complexPolymerZ incompat w sz Λ) n`
         `= ∑ k ∈ Finset.Icc 1 n, ((k! : ℂ)⁻¹) *`
         `    ∑ Γ ∈ (Finset.univ : Finset (Fin k → Λ)).filter (fun Γ =>`
         `      (∑ i, sz (Γ i).1) = n ∧ IndexGraphConnected (fun i j => incompat (Γ i).1 (Γ j).1)),`
         `    (ursellWeight (fun i j => incompat (Γ i).1 (Γ j).1) : ℂ) * ∏ i, w (Γ i).1`.

  Explicit scope boundary:
  - This module proves canonical log uniqueness, `ursellWeight` disconnected vanishing,
    and the exact Taylor-to-Ursell identity for arbitrary finite polymer systems.
  - Matching the periodic `T_R` and cylinder `S × ℤ` Taylor coefficients for `n ≤ R - 2`
    by combining this identity with `SU2PeriodicUrsellFamilyLiftBridge` is a separate
    downstream step.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathIR.YM.ComplexKPCauchyTailBridge
import MathIR.YM.SU2PeriodicUrsellFamilyLiftBridge

noncomputable section

namespace MathIR.YM.ComplexKPLogUniquenessAndUrsell

open scoped BigOperators
open Metric
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2PeriodicPolymerPartition
open MathIR.YM.ComplexKPCauchyTail
open MathIR.YM.SU2PeriodicUrsellFamilyLift

-- ============================================================================
-- Section 1: S1 — Uniqueness & Canonical Derivative Formula for `log Z`
-- ============================================================================

/-- **S1 (Uniqueness of Normalized Holomorphic Logarithm on `ball 0 r`):**
If `g₁, g₂ : ℂ → ℂ` are holomorphic on `ball 0 r` (`r > 0`) with
`∀ z ∈ ball 0 r, Complex.exp (g₁ z) = Complex.exp (g₂ z)` and `g₁ 0 = g₂ 0`,
then `∀ z ∈ ball 0 r, g₁ z = g₂ z`. -/
theorem holomorphic_log_unique_on_ball {g₁ g₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg₁ : DifferentiableOn ℂ g₁ (ball 0 r))
    (hg₂ : DifferentiableOn ℂ g₂ (ball 0 r))
    (hexp : ∀ z ∈ ball 0 r, Complex.exp (g₁ z) = Complex.exp (g₂ z))
    (h0 : g₁ 0 = g₂ 0) :
    ∀ z ∈ ball 0 r, g₁ z = g₂ z := by
  have hderiv_eq : ∀ z ∈ ball 0 r, deriv (fun w => g₁ w - g₂ w) z = 0 := by
    intro z hz
    have h1 : DifferentiableAt ℂ g₁ z := hg₁.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ g₂ z := hg₂.differentiableAt (isOpen_ball.mem_nhds hz)
    have hcomp_eq : (fun w => Complex.exp (g₁ w)) =ᶠ[nhds z] (fun w => Complex.exp (g₂ w)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hexp w hw
    have hd := hcomp_eq.deriv_eq
    have hd1 : HasDerivAt (fun w => Complex.exp (g₁ w)) (Complex.exp (g₁ z) * deriv g₁ z) z :=
      (Complex.hasDerivAt_exp (g₁ z)).comp z h1.hasDerivAt
    have hd2 : HasDerivAt (fun w => Complex.exp (g₂ w)) (Complex.exp (g₂ z) * deriv g₂ z) z :=
      (Complex.hasDerivAt_exp (g₂ z)).comp z h2.hasDerivAt
    rw [hd1.deriv, hd2.deriv, hexp z hz] at hd
    have hdg : deriv g₁ z = deriv g₂ z :=
      mul_left_cancel₀ (Complex.exp_ne_zero (g₂ z)) hd
    have hsub : HasDerivAt (fun w => g₁ w - g₂ w) (deriv g₁ z - deriv g₂ z) z :=
      h1.hasDerivAt.sub h2.hasDerivAt
    rw [hsub.deriv, hdg, sub_self]
  intro z hz
  have h0_mem : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hcz := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (hg₁.sub hg₂) hderiv_eq hz h0_mem
  change g₁ z - g₂ z = g₁ 0 - g₂ 0 at hcz
  rw [h0, sub_self] at hcz
  exact sub_eq_zero.mp hcz

/-- Any two normalized holomorphic logarithms of the same function have identical Taylor coefficients. -/
theorem taylorCoeff_eq_of_exp_eq {g₁ g₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg₁ : DifferentiableOn ℂ g₁ (ball 0 r))
    (hg₂ : DifferentiableOn ℂ g₂ (ball 0 r))
    (hexp : ∀ z ∈ ball 0 r, Complex.exp (g₁ z) = Complex.exp (g₂ z))
    (h0 : g₁ 0 = g₂ 0) (n : ℕ) :
    taylorCoeff g₁ n = taylorCoeff g₂ n := by
  have heq : Set.EqOn g₁ g₂ (ball 0 r) := holomorphic_log_unique_on_ball hr hg₁ hg₂ hexp h0
  unfold taylorCoeff
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball n (mem_ball_self hr)]

/-- On `ball 0 r`, `deriv g z = deriv Z z / Z z` whenever `Complex.exp (g z) = Z z`. -/
theorem deriv_eq_logDeriv_of_exp_eq {g Z : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 r))
    (hexp : ∀ z ∈ ball 0 r, Complex.exp (g z) = Z z) :
    ∀ z ∈ ball 0 r, deriv g z = deriv Z z / Z z := by
  intro z hz
  have h1 : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have hcomp_eq : (fun w => Complex.exp (g w)) =ᶠ[nhds z] Z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hexp w hw
  have hd : deriv (fun w => Complex.exp (g w)) z = deriv Z z := hcomp_eq.deriv_eq
  have hd1 : HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z :=
    (Complex.hasDerivAt_exp (g z)).comp z h1.hasDerivAt
  rw [hd1.deriv, hexp z hz] at hd
  have hZ_ne : Z z ≠ 0 := by rw [← hexp z hz]; exact Complex.exp_ne_zero _
  field_simp [hZ_ne]
  rw [mul_comm]
  exact hd

/-- **Canonical `n`-th Taylor Coefficient of `log Z` at `0` (independent of any witness `g`):**
- `n = 0`: `0`
- `n + 1`: `((n + 1)! : ℂ)⁻¹ * iteratedDeriv n (fun z => deriv Z z / Z z) 0`. -/
def canonicalLogCoeff (Z : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((Nat.factorial (n + 1) : ℂ)⁻¹) * iteratedDeriv n (fun z => deriv Z z / Z z) 0

/-- **S1 (Canonical Coefficient Determination):**
For EVERY holomorphic branch `g` of `log Z` on `ball 0 r` (`r > 0`) with `g 0 = 0`,
`taylorCoeff g n = canonicalLogCoeff Z n` for every `n : ℕ`. -/
theorem taylorCoeff_eq_canonicalLogCoeff {g Z : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r))
    (hexp : ∀ z ∈ ball 0 r, Complex.exp (g z) = Z z)
    (h0 : g 0 = 0) (n : ℕ) :
    taylorCoeff g n = canonicalLogCoeff Z n := by
  cases n with
  | zero =>
    unfold taylorCoeff canonicalLogCoeff
    simp [h0]
  | succ m =>
    unfold taylorCoeff canonicalLogCoeff
    congr 1
    rw [iteratedDeriv_succ']
    have heq : Set.EqOn (deriv g) (fun z => deriv Z z / Z z) (ball 0 r) :=
      deriv_eq_logDeriv_of_exp_eq hg hexp
    exact heq.iteratedDeriv_of_isOpen isOpen_ball m (mem_ball_self hr)

/-- Additivity of `canonicalLogCoeff` under multiplication of nonvanishing holomorphic functions:
if `Z₁ 0 = 1` and `Z₂ 0 = 1` and both are holomorphic near `0`, then
`canonicalLogCoeff (fun z => Z₁ z * Z₂ z) n = canonicalLogCoeff Z₁ n + canonicalLogCoeff Z₂ n`. -/
theorem canonicalLogCoeff_mul {Z₁ Z₂ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hZ₁ : DifferentiableOn ℂ Z₁ (ball 0 r))
    (hZ₂ : DifferentiableOn ℂ Z₂ (ball 0 r))
    (h10 : Z₁ 0 = 1) (h20 : Z₂ 0 = 1) (n : ℕ) :
    canonicalLogCoeff (fun z => Z₁ z * Z₂ z) n =
      canonicalLogCoeff Z₁ n + canonicalLogCoeff Z₂ n := by
  -- Choose `ρ ∈ (0, r]` small enough that `‖Z₁ z - 1‖ ≤ 1/2` and `‖Z₂ z - 1‖ ≤ 1/2` on `ball 0 ρ`
  have hc₁ : ContinuousAt Z₁ 0 := (hZ₁.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  have hc₂ : ContinuousAt Z₂ 0 := (hZ₂.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt
  have hnb₁ : {z : ℂ | ‖Z₁ z - 1‖ < 1 / 2} ∈ nhds (0 : ℂ) := by
    have : ContinuousAt (fun z => ‖Z₁ z - 1‖) 0 := (hc₁.sub continuousAt_const).norm
    exact this.preimage_mem_nhds (Iio_mem_nhds (by simp [h10]))
  have hnb₂ : {z : ℂ | ‖Z₂ z - 1‖ < 1 / 2} ∈ nhds (0 : ℂ) := by
    have : ContinuousAt (fun z => ‖Z₂ z - 1‖) 0 := (hc₂.sub continuousAt_const).norm
    exact this.preimage_mem_nhds (Iio_mem_nhds (by simp [h20]))
  have hnb : (ball (0 : ℂ) r ∩ {z | ‖Z₁ z - 1‖ < 1 / 2} ∩ {z | ‖Z₂ z - 1‖ < 1 / 2}) ∈ nhds (0 : ℂ) :=
    Filter.inter_mem (Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hnb₁) hnb₂
  rcases Metric.mem_nhds_iff.mp hnb with ⟨ρ, hρ, hsub⟩
  let g₁ : ℂ → ℂ := fun z => Complex.log (Z₁ z)
  let g₂ : ℂ → ℂ := fun z => Complex.log (Z₂ z)
  have hslit₁ : ∀ z ∈ ball 0 ρ, Z₁ z ∈ Complex.slitPlane := fun z hz => by
    have hlt := (hsub hz).1.2
    have heq : Z₁ z = 1 + (Z₁ z - 1) := by ring
    rw [heq]; exact one_add_mem_slitPlane_of_norm_le_half hlt.le
  have hslit₂ : ∀ z ∈ ball 0 ρ, Z₂ z ∈ Complex.slitPlane := fun z hz => by
    have hlt := (hsub hz).2
    have heq : Z₂ z = 1 + (Z₂ z - 1) := by ring
    rw [heq]; exact one_add_mem_slitPlane_of_norm_le_half hlt.le
  have hg₁ : DifferentiableOn ℂ g₁ (ball 0 ρ) := fun z hz =>
    (Complex.differentiableAt_log (hslit₁ z hz)).comp_differentiableWithinAt z
      ((hZ₁.mono (fun w hw => (hsub hw).1.1)) z hz)
  have hg₂ : DifferentiableOn ℂ g₂ (ball 0 ρ) := fun z hz =>
    (Complex.differentiableAt_log (hslit₂ z hz)).comp_differentiableWithinAt z
      ((hZ₂.mono (fun w hw => (hsub hw).1.1)) z hz)
  have hexp₁ : ∀ z ∈ ball 0 ρ, Complex.exp (g₁ z) = Z₁ z := fun z hz =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit₁ z hz))
  have hexp₂ : ∀ z ∈ ball 0 ρ, Complex.exp (g₂ z) = Z₂ z := fun z hz =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit₂ z hz))
  have hexp₁₂ : ∀ z ∈ ball 0 ρ, Complex.exp (g₁ z + g₂ z) = Z₁ z * Z₂ z := fun z hz => by
    rw [Complex.exp_add, hexp₁ z hz, hexp₂ z hz]
  have hg₁0 : g₁ 0 = 0 := by simp [g₁, h10]
  have hg₂0 : g₂ 0 = 0 := by simp [g₂, h20]
  rw [← taylorCoeff_eq_canonicalLogCoeff hρ (hg₁.add hg₂) hexp₁₂ (by simp [hg₁0, hg₂0]) n,
    ← taylorCoeff_eq_canonicalLogCoeff hρ hg₁ hexp₁ hg₁0 n,
    ← taylorCoeff_eq_canonicalLogCoeff hρ hg₂ hexp₂ hg₂0 n]
  unfold taylorCoeff
  have hc1 : ContDiffAt ℂ n g₁ 0 := (hg₁.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hc2 : ContDiffAt ℂ n g₂ 0 := (hg₂.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
  rw [iteratedDeriv_add hc1 hc2, mul_add]

-- ============================================================================
-- Section 2: Polynomial `taylorCoeff` & `logTaylor` Truncation
-- ============================================================================

lemma taylorCoeff_const_mul_pow (c : ℂ) (d n : ℕ) :
    taylorCoeff (fun z : ℂ => c * z ^ d) n = if n = d then c else 0 := by
  unfold taylorCoeff
  have h1 : iteratedDeriv n (fun z : ℂ => c * z ^ d) 0 = c * iteratedDeriv n (fun z : ℂ => z ^ d) 0 :=
    iteratedDeriv_const_mul_field c (f := fun z : ℂ => z ^ d)
  rw [h1, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
  · simp

lemma taylorCoeff_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ I, Differentiable ℂ (f i)) (n : ℕ) :
    taylorCoeff (fun z => ∑ i ∈ I, f i z) n = ∑ i ∈ I, taylorCoeff (f i) n := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [taylorCoeff]
  | @insert a I' ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : ContDiffAt ℂ n (f a) 0 :=
      ((hf a (Finset.mem_insert_self a I')).differentiableOn.contDiffOn isOpen_univ).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ 0))
    have hfI : Differentiable ℂ (fun z => ∑ i ∈ I', f i z) :=
      Differentiable.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfcI : ContDiffAt ℂ n (fun z => ∑ i ∈ I', f i z) 0 :=
      (hfI.differentiableOn.contDiffOn isOpen_univ).contDiffAt
        (isOpen_univ.mem_nhds (Set.mem_univ 0))
    have hadd : taylorCoeff (fun z => f a z + ∑ i ∈ I', f i z) n =
        taylorCoeff (f a) n + taylorCoeff (fun z => ∑ i ∈ I', f i z) n := by
      unfold taylorCoeff
      rw [iteratedDeriv_fun_add hfa hfcI, mul_add]
    rw [hadd, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **Exact `logTaylor` Truncation Theorem:**
If `u : ℂ → ℂ` is entire with `u 0 = 0`, then for every `n : ℕ`,
`canonicalLogCoeff (fun z => 1 + u z) n = taylorCoeff (fun z => Complex.logTaylor (n + 1) (u z)) n`. -/
theorem canonicalLogCoeff_one_add_eq_logTaylor {u : ℂ → ℂ}
    (hu_diff : Differentiable ℂ u) (hu0 : u 0 = 0) (n : ℕ) :
    canonicalLogCoeff (fun z => 1 + u z) n =
      taylorCoeff (fun z => Complex.logTaylor (n + 1) (u z)) n := by
  -- Since `u` is entire and `u 0 = 0`, choose `ρ > 0` with `‖u z‖ ≤ 1/2` on `closedBall 0 ρ`
  -- and a Lipschitz constant `C ≥ 1` with `‖u z‖ ≤ C * ‖z‖` on `closedBall 0 ρ`.
  have hc : ContinuousAt u 0 := hu_diff.continuous.continuousAt
  have hnb : {z : ℂ | ‖u z‖ < 1 / 2} ∈ nhds (0 : ℂ) := by
    have : ContinuousAt (fun z => ‖u z‖) 0 := hc.norm
    exact this.preimage_mem_nhds (Iio_mem_nhds (by simp [hu0]))
  rcases Metric.mem_nhds_iff.mp hnb with ⟨ρ₀, hρ₀, hsub₀⟩
  let ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := half_pos hρ₀
  have hρ_sub : closedBall (0 : ℂ) ρ ⊆ ball 0 ρ₀ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ρ] at hz
    linarith
  have hu_half : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖u z‖ ≤ 1 / 2 := fun z hz =>
    (hsub₀ (hρ_sub hz)).le
  -- Bound `‖u z‖ ≤ C * ‖z‖` on `closedBall 0 ρ` via Cauchy's bound on `u`
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall (0 : ℂ) ρ, ‖deriv u z‖ ≤ M := by
    have hcont : ContinuousOn (fun z => ‖deriv u z‖) (closedBall 0 ρ) :=
      ((hu_diff.differentiableOn.contDiffOn isOpen_univ).continuousOn_deriv_of_isOpen isOpen_univ
        le_top).norm.mono (Set.subset_univ _)
    rcases (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn hcont with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun z hz => by
      have h1 := hM z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1 (le_max_left _ _)⟩
  rcases hM_exists with ⟨C, hC0, hC_deriv⟩
  have hu_lip : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖u z‖ ≤ C * ‖z‖ := by
    intro z hz
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (fun w _ => hu_diff.differentiableAt) (fun w hw => hC_deriv w hw)
      (convex_closedBall 0 ρ) (mem_closedBall_self hρ.le) hz
    simpa [hu0] using hmv
  -- Define `g(z) = Complex.log (1 + u z)` and `R(z) = g(z) - logTaylor (n + 1) (u z)`
  let g : ℂ → ℂ := fun z => Complex.log (1 + u z)
  let P : ℂ → ℂ := fun z => Complex.logTaylor (n + 1) (u z)
  let R : ℂ → ℂ := fun z => g z - P z
  have hg_diff : DifferentiableOn ℂ g (closedBall 0 ρ) := fun z hz => by
    have h1u : DifferentiableWithinAt ℂ (fun w => 1 + u w) (closedBall 0 ρ) z :=
      (differentiableWithinAt_const 1).add hu_diff.differentiableAt.differentiableWithinAt
    exact (Complex.differentiableAt_log
      (one_add_mem_slitPlane_of_norm_le_half (hu_half z hz))).comp_differentiableWithinAt z h1u
  have hP_diff : Differentiable ℂ P := by
    unfold P Complex.logTaylor
    refine Differentiable.fun_sum fun j _ => ?_
    exact ((differentiable_const _).mul (hu_diff.pow j)).div_const _
  have hR_diff : DifferentiableOn ℂ R (closedBall 0 ρ) := hg_diff.sub hP_diff.differentiableOn
  have hg_exp : ∀ z ∈ ball (0 : ℂ) ρ, Complex.exp (g z) = 1 + u z := fun z hz =>
    Complex.exp_log (Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_norm_le_half
      (hu_half z (ball_subset_closedBall hz))))
  have hg0 : g 0 = 0 := by simp [g, hu0]
  rw [← taylorCoeff_eq_canonicalLogCoeff hρ (hg_diff.mono ball_subset_closedBall) hg_exp hg0 n]
  -- Show `taylorCoeff R n = 0` using `norm_taylorCoeff_le` on `closedBall 0 s` as `s → 0⁺`
  have hR_zero : taylorCoeff R n = 0 := by
    by_contra hne
    have hpos : 0 < ‖taylorCoeff R n‖ := norm_pos_iff.mpr hne
    let K : ℝ := 2 * C ^ (n + 1)
    have hK0 : 0 ≤ K := mul_nonneg (by norm_num) (pow_nonneg hC0 _)
    let s : ℝ := min ρ (‖taylorCoeff R n‖ / (2 * K + 1))
    have hs_pos : 0 < s := lt_min hρ (div_pos hpos (by linarith))
    have hs_le_ρ : s ≤ ρ := min_le_left _ _
    have hs_sub : closedBall (0 : ℂ) s ⊆ closedBall 0 ρ := closedBall_subset_closedBall hs_le_ρ
    have hR_bound : ∀ z ∈ closedBall (0 : ℂ) s, ‖R z‖ ≤ K * s ^ (n + 1) := by
      intro z hz
      have hz_norm : ‖z‖ ≤ s := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hu_lt : ‖u z‖ < 1 := lt_of_le_of_lt (hu_half z (hs_sub hz)) (by norm_num)
      have h1 := Complex.norm_log_sub_logTaylor_le n hu_lt
      have h1_rw : ‖u z‖ ^ (n + 1) * (1 - ‖u z‖)⁻¹ / ((n : ℝ) + 1) =
          ‖u z‖ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - ‖u z‖)) := by
        have hpos1 : (0 : ℝ) < 1 - ‖u z‖ := sub_pos.mpr hu_lt
        have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hpos1.ne', hpos2.ne']
      rw [h1_rw] at h1
      have hden : (1 / 2 : ℝ) ≤ (1 - ‖u z‖) := by linarith [hu_half z (hs_sub hz)]
      have hnat : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hdenom_ge : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 - ‖u z‖) := by nlinarith
      have hu_pow : ‖u z‖ ^ (n + 1) ≤ (C * s) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (le_trans (hu_lip z (hs_sub hz))
          (mul_le_mul_of_nonneg_left hz_norm hC0)) _
      have h2 : ‖u z‖ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * (1 - ‖u z‖)) ≤ 2 * (C * s) ^ (n + 1) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [pow_nonneg (mul_nonneg hC0 hs_pos.le) (n + 1)]
      have h3 : 2 * (C * s) ^ (n + 1) = K * s ^ (n + 1) := by
        dsimp only [K]; rw [mul_pow]; ring
      exact le_trans h1 (h3 ▸ h2)
    have htc := norm_taylorCoeff_le hs_pos (hR_diff.mono hs_sub) hR_bound n
    have hsimp : K * s ^ (n + 1) / s ^ n = K * s := by
      rw [pow_succ]; field_simp [hs_pos.ne']
    rw [hsimp] at htc
    have hs_le2 : s ≤ ‖taylorCoeff R n‖ / (2 * K + 1) := min_le_right _ _
    have hcontra : K * s < ‖taylorCoeff R n‖ := by
      have h1 : K * s ≤ K * (‖taylorCoeff R n‖ / (2 * K + 1)) :=
        mul_le_mul_of_nonneg_left hs_le2 hK0
      have h2 : K * (‖taylorCoeff R n‖ / (2 * K + 1)) < ‖taylorCoeff R n‖ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith
  have hcg : ContDiffAt ℂ n g 0 :=
    ((hg_diff.mono ball_subset_closedBall).contDiffOn isOpen_ball).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hρ))
  have hcP : ContDiffAt ℂ n P 0 :=
    (hP_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt
      (isOpen_univ.mem_nhds (Set.mem_univ 0))
  have hsub : taylorCoeff R n = taylorCoeff g n - taylorCoeff P n := by
    unfold taylorCoeff R
    rw [iteratedDeriv_fun_sub hcg hcP, mul_sub]
  rw [hsub] at hR_zero
  exact sub_eq_zero.mp hR_zero

-- ============================================================================
-- Section 3: Graph-Dependent Ursell Weight & Disconnected Vanishing
-- ============================================================================

/-- An ordered `m`-partition of `Fin k` into nonempty pairwise disjoint `G`-independent blocks. -/
def IsOrderedIndepPartition {k : ℕ} (G : Fin k → Fin k → Prop) (m : ℕ)
    (B : Fin m → Finset (Fin k)) : Prop :=
  (∀ a : Fin m, (B a).Nonempty) ∧
  (∀ a : Fin m, IsCompatibleSet G (B a)) ∧
  (∀ a b : Fin m, a ≠ b → Disjoint (B a) (B b)) ∧
  Finset.univ.biUnion B = Finset.univ

/-- The finite set of all ordered `m`-partitions of `Fin k` into nonempty `G`-independent blocks. -/
def orderedIndepPartitions {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G] (m : ℕ) :
    Finset (Fin m → Finset (Fin k)) := by
  classical
  exact Finset.univ.filter (IsOrderedIndepPartition G m)

/-- **Graph-Dependent Combinatorial Ursell Weight:**
Depends ONLY on the incompatibility graph `G : Fin k → Fin k → Prop` on `Fin k`:
  `ursellWeight G = ∑ m ∈ Finset.Icc 1 k, ((-1)^(m - 1) / m) * (orderedIndepPartitions G m).card`. -/
def ursellWeight {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G] : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * ((orderedIndepPartitions G m).card : ℝ)

/-- The ordered-partition weight sees only the undirected off-diagonal graph.
This matches the information retained by the tree-graph incompatibility graph. -/
theorem ursellWeight_eq_of_same_offdiag {k : ℕ} {G H : Fin k → Fin k → Prop}
    [DecidableRel G] [DecidableRel H]
    (h : ∀ i j, i ≠ j → (G i j ∨ G j i ↔ H i j ∨ H j i)) :
    ursellWeight G = ursellWeight H := by
  have hcompat (B : Finset (Fin k)) :
      IsCompatibleSet G B ↔ IsCompatibleSet H B := by
    constructor
    · intro hg x hx y hy hne hxy
      exact ((h x y hne).mpr (Or.inl hxy)).elim
        (hg x hx y hy hne) (hg y hy x hx hne.symm)
    · intro hh x hx y hy hne hxy
      exact ((h x y hne).mp (Or.inl hxy)).elim
        (hh x hx y hy hne) (hh y hy x hx hne.symm)
  have hparts (m : ℕ) : orderedIndepPartitions G m = orderedIndepPartitions H m := by
    ext B
    simp only [orderedIndepPartitions, Finset.mem_filter, IsOrderedIndepPartition, hcompat]
  unfold ursellWeight
  simp only [hparts]

/-- Independent-set polynomial of `G` restricted to `T : Finset (Fin k)`. -/
def indepPoly {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G]
    (T : Finset (Fin k)) (z : ℂ) : ℂ :=
  ∑ S ∈ T.powerset.filter (IsCompatibleSet G), z ^ S.card

lemma indepPoly_zero {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G] (T : Finset (Fin k)) :
    indepPoly G T 0 = 1 := by
  unfold indepPoly
  have hempty : (∅ : Finset (Fin k)) ∈ T.powerset.filter (IsCompatibleSet G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset T),
      isCompatibleSet_empty G⟩
  rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
  · simp
  · intro S _ hSne
    have hpos : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
    exact zero_pow hpos
  · intro h; exact absurd hempty h

lemma differentiable_indepPoly {k : ℕ} (G : Fin k → Fin k → Prop) [DecidableRel G]
    (T : Finset (Fin k)) : Differentiable ℂ (indepPoly G T) :=
  Differentiable.fun_sum fun S _ => differentiable_id.pow S.card

/-- Alternating polarization sum vanishes for any function independent of a distinguished element `i₀`. -/
lemma alternating_sum_eq_zero_of_indep {k : ℕ} (i₀ : Fin k) (f : Finset (Fin k) → ℂ)
    (hindep : ∀ T : Finset (Fin k), f (insert i₀ T) = f T) :
    ∑ T : Finset (Fin k), ((-1 : ℂ) ^ (k - T.card)) * f T = 0 := by
  classical
  let F₀ := (Finset.univ : Finset (Finset (Fin k))).filter (fun T => i₀ ∉ T)
  let F₁ := (Finset.univ : Finset (Finset (Fin k))).filter (fun T => i₀ ∈ T)
  have hsplit :
      (∑ T : Finset (Fin k), ((-1 : ℂ) ^ (k - T.card)) * f T) =
      (∑ T ∈ F₀, ((-1 : ℂ) ^ (k - T.card)) * f T) +
      (∑ T ∈ F₁, ((-1 : ℂ) ^ (k - T.card)) * f T) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => i₀ ∈ T) _).symm
  have hF₁_eq :
      (∑ T ∈ F₁, ((-1 : ℂ) ^ (k - T.card)) * f T) =
      -(∑ T ∈ F₀, ((-1 : ℂ) ^ (k - T.card)) * f T) := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_nbij (fun T => insert i₀ T) ?_ ?_ ?_ ?_
    · intro T _; simp [F₁]
    · intro T₁ hT₁ T₂ hT₂ h
      dsimp only at h
      have h1 : i₀ ∉ T₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).2
      have h2 : i₀ ∉ T₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
      ext x
      have hx : x ∈ insert i₀ T₁ ↔ x ∈ insert i₀ T₂ := by rw [h]
      simp only [Finset.mem_insert] at hx
      by_cases hxeq : x = i₀
      · subst hxeq; exact ⟨fun hm => absurd hm h1, fun hm => absurd hm h2⟩
      · simpa [hxeq] using hx
    · intro T hT
      have hi₀ : i₀ ∈ T := (Finset.mem_filter.mp (Finset.mem_coe.mp hT)).2
      exact ⟨T.erase i₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.notMem_erase i₀ T⟩), Finset.insert_erase hi₀⟩
    · intro T hT
      have hi₀ : i₀ ∉ T := (Finset.mem_filter.mp hT).2
      have hlt : T.card < k := by
        have hsub : insert i₀ T ⊆ Finset.univ := Finset.subset_univ _
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hi₀, Finset.card_univ, Fintype.card_fin] at hc
        omega
      rw [Finset.card_insert_of_notMem hi₀, hindep T]
      have hexp : k - T.card = (k - (T.card + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
  rw [hsplit, hF₁_eq, add_neg_cancel]

/-- **Polarization Identity:**
The alternating polarization sum of `canonicalLogCoeff (indepPoly G T) k` over `T ⊆ Fin k`
equals `(ursellWeight G : ℂ)`. -/
theorem sum_polarization_indepPoly_eq_ursellWeight {k : ℕ} (_hk : 1 ≤ k)
    (G : Fin k → Fin k → Prop) [DecidableRel G] :
    ∑ T : Finset (Fin k), ((-1 : ℂ) ^ (k - T.card)) * canonicalLogCoeff (indepPoly G T) k =
      (ursellWeight G : ℂ) := by
  classical
  -- Step 1: Express `canonicalLogCoeff (indepPoly G T) k` via `logTaylor (k + 1)`
  have hlogT : ∀ T : Finset (Fin k),
      canonicalLogCoeff (indepPoly G T) k =
        ∑ m ∈ Finset.Icc 1 k, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
          ((Finset.univ.filter fun B : Fin m → Finset (Fin k) =>
            (∀ a, B a ⊆ T ∧ (B a).Nonempty ∧ IsCompatibleSet G (B a)) ∧
            (∑ a, (B a).card) = k).card : ℂ) := by
    intro T
    let u : ℂ → ℂ := fun z => indepPoly G T z - 1
    have hu_diff : Differentiable ℂ u := (differentiable_indepPoly G T).sub (differentiable_const 1)
    have hu0 : u 0 = 0 := by simp [u, indepPoly_zero]
    have h1u : (fun z => 1 + u z) = indepPoly G T := by funext z; simp [u]
    rw [← h1u, canonicalLogCoeff_one_add_eq_logTaylor hu_diff hu0 k]
    -- Rewrite `u z = ∑ S ∈ nonempty compat subsets of T, z ^ S.card`
    let Cne := (T.powerset.filter (IsCompatibleSet G)).filter Finset.Nonempty
    have hu_eq : ∀ z, u z = ∑ S ∈ Cne, z ^ S.card := by
      intro z
      dsimp only [u, indepPoly]
      have hempty : (∅ : Finset (Fin k)) ∈ T.powerset.filter (IsCompatibleSet G) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset T),
          isCompatibleSet_empty G⟩
      have hsplit := Finset.add_sum_erase (T.powerset.filter (IsCompatibleSet G))
        (fun S => z ^ S.card) hempty
      have hCne_eq : (T.powerset.filter (IsCompatibleSet G)).erase ∅ = Cne := by
        ext S
        simp only [Cne, Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
        tauto
      rw [hCne_eq] at hsplit
      simp only [Finset.card_empty, pow_zero] at hsplit
      linear_combination -hsplit
    -- Expand `logTaylor (k + 1) (u z)` over `m ∈ Icc 1 k`
    have hlt_eq : (fun z => Complex.logTaylor (k + 1) (u z)) =
        fun z => ∑ m ∈ Finset.Icc 1 k, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (u z) ^ m := by
      funext z
      unfold Complex.logTaylor
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, div_zero, add_zero]
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; dsimp only at h; omega
      · intro m hm; rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro j _
        rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega, pow_add]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    rw [hlt_eq, taylorCoeff_finset_sum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      -- Expand `(u z) ^ m = ∑ B : Fin m → Cne, z ^ (∑ a, (B a).card)`
      have hpow_eq : (fun z => ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (u z) ^ m) =
          fun z => ∑ B ∈ (Finset.univ : Finset (Fin m → Finset (Fin k))).filter
            (fun B => ∀ a, B a ∈ Cne),
            ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * z ^ (∑ a, (B a).card) := by
        funext z
        rw [← Finset.mul_sum]
        congr 1
        rw [hu_eq z]
        calc
          (∑ S ∈ Cne, z ^ S.card) ^ m
            = ∏ _a : Fin m, ∑ S ∈ Cne, z ^ S.card := by simp
          _ = ∑ B ∈ Fintype.piFinset (fun _ : Fin m => Cne), ∏ a : Fin m, z ^ (B a).card :=
              Finset.prod_univ_sum (t := fun _ : Fin m => Cne) (f := fun _ S => z ^ S.card)
          _ = ∑ B ∈ (Finset.univ : Finset (Fin m → Finset (Fin k))).filter
                (fun B => ∀ a, B a ∈ Cne), z ^ (∑ a, (B a).card) := by
              refine Finset.sum_congr ?_ fun B _ => by rw [Finset.prod_pow_eq_pow_sum]
              ext B; simp [Fintype.mem_piFinset]
      rw [hpow_eq, taylorCoeff_finset_sum]
      · simp_rw [taylorCoeff_const_mul_pow]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        refine congrArg Nat.cast (congrArg Finset.card ?_)
        ext B
        simp only [Cne, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨fun a => ⟨(h1 a).1.1, (h1 a).2, (h1 a).1.2⟩, h2.symm⟩
        · rintro ⟨h1, h2⟩; exact ⟨fun a => ⟨⟨(h1 a).1, (h1 a).2.2⟩, (h1 a).2.1⟩, h2.symm⟩
      · intro B _
        exact (differentiable_const _).mul (differentiable_id.pow _)
    · intro m _
      exact (differentiable_const _).mul (hu_diff.pow m)
  -- Step 2: Swap `∑ T` and `∑ m`, then evaluate the inner polarization sum for each `B`
  simp_rw [hlogT, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold ursellWeight
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpull : ∀ T : Finset (Fin k),
      (-1 : ℂ) ^ (k - T.card) *
        (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
          ((Finset.univ.filter fun B : Fin m → Finset (Fin k) =>
            (∀ a, B a ⊆ T ∧ (B a).Nonempty ∧ IsCompatibleSet G (B a)) ∧
            (∑ a, (B a).card) = k).card : ℂ)) =
      ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
        ∑ B ∈ (Finset.univ.filter fun B : Fin m → Finset (Fin k) =>
          (∀ a, (B a).Nonempty ∧ IsCompatibleSet G (B a)) ∧ (∑ a, (B a).card) = k),
          if Finset.univ.biUnion B ⊆ T then (-1 : ℂ) ^ (k - T.card) else 0 := by
    intro T
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset :
        ((Finset.univ.filter fun B : Fin m → Finset (Fin k) =>
          (∀ a, (B a).Nonempty ∧ IsCompatibleSet G (B a)) ∧ (∑ a, (B a).card) = k).filter
            fun B => Finset.univ.biUnion B ⊆ T) =
        (Finset.univ.filter fun B : Fin m → Finset (Fin k) =>
          (∀ a, B a ⊆ T ∧ (B a).Nonempty ∧ IsCompatibleSet G (B a)) ∧ (∑ a, (B a).card) = k) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.biUnion_subset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun a => ⟨h3 a trivial, (h1 a).1, (h1 a).2⟩, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun a => ⟨(h1 a).2.1, (h1 a).2.2⟩, h2⟩, fun a _ => (h1 a).1⟩
    rw [hset]
    ring
  simp_rw [hpull]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  -- For each `B` with `∑ a, (B a).card = k`, `∑_T (if ⋃ B ⊆ T then (-1)^(k - |T|) else 0)`
  -- equals `1` if `⋃ B = univ` (which forces pairwise disjointness!) and `0` otherwise!
  have hinner : ∀ B : Fin m → Finset (Fin k),
      (∑ T : Finset (Fin k), if Finset.univ.biUnion B ⊆ T then (-1 : ℂ) ^ (k - T.card) else 0) =
      if Finset.univ.biUnion B = Finset.univ then 1 else 0 := by
    intro B
    by_cases hU : Finset.univ.biUnion B = Finset.univ
    · rw [hU, if_pos rfl]
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
      · simp
      · intro T _ hTne
        have hnot : ¬ (Finset.univ ⊆ T) := fun hsub =>
          hTne (Finset.Subset.antisymm (Finset.subset_univ T) hsub)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hU]
      have hne_sdiff : (Finset.univ \ Finset.univ.biUnion B).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hU (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
      rcases hne_sdiff with ⟨i₀, hi₀⟩
      have hi₀_not : i₀ ∉ Finset.univ.biUnion B := (Finset.mem_sdiff.mp hi₀).2
      have hindep : ∀ T : Finset (Fin k),
          (if Finset.univ.biUnion B ⊆ insert i₀ T then (1 : ℂ) else 0) =
          (if Finset.univ.biUnion B ⊆ T then (1 : ℂ) else 0) := by
        intro T
        have hiff : Finset.univ.biUnion B ⊆ insert i₀ T ↔ Finset.univ.biUnion B ⊆ T := by
          constructor
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hxT
            · exact absurd hx hi₀_not
            · exact hxT
          · exact fun h => Finset.Subset.trans h (Finset.subset_insert i₀ T)
        simp [hiff]
      have h0 := alternating_sum_eq_zero_of_indep i₀
        (fun T => if Finset.univ.biUnion B ⊆ T then (1 : ℂ) else 0) hindep
      simpa using h0
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext B
  simp only [orderedIndepPartitions, IsOrderedIndepPartition, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, hsum⟩, hU⟩
    refine ⟨fun a => (h1 a).1, fun a => (h1 a).2, ?_, hU⟩
    -- Since `(⋃ B).card = k = ∑ a, (B a).card`, the blocks `B a` are pairwise disjoint!
    have hcard_eq : (Finset.univ.biUnion B).card = ∑ a : Fin m, (B a).card := by
      rw [hU, Finset.card_univ, Fintype.card_fin, hsum]
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B := by
      -- Standard finset lemma: `card (s.biUnion t) = ∑ x ∈ s, (t x).card ↔ PairwiseDisjoint`
      by_contra hnot
      simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.coe_univ, Set.mem_univ, true_implies,
        not_forall, Function.onFun] at hnot
      rcases hnot with ⟨a, b, hab, hnd⟩
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxa, hxb⟩
      have hlt : (B a ∪ B b).card < (B a).card + (B b).card := by
        have h1 := Finset.card_union_add_card_inter (B a) (B b)
        have hpos : 0 < (B a ∩ B b).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
        omega
      let S2 : Finset (Fin m) := {a, b}
      have hS2_sub : S2 ⊆ Finset.univ := Finset.subset_univ _
      have hbiU_split : Finset.univ.biUnion B = (B a ∪ B b) ∪ (Finset.univ \ S2).biUnion B := by
        ext y
        simp only [S2, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨c, hyc⟩
          by_cases hca : c = a
          · subst hca; exact Or.inl (Or.inl hyc)
          · by_cases hcb : c = b
            · subst hcb; exact Or.inl (Or.inr hyc)
            · exact Or.inr ⟨c, by tauto, hyc⟩
        · rintro ((hya | hyb) | ⟨c, _, hyc⟩)
          · exact ⟨a, hya⟩
          · exact ⟨b, hyb⟩
          · exact ⟨c, hyc⟩
      have hsum_split : ∑ c : Fin m, (B c).card =
          ((B a).card + (B b).card) + ∑ c ∈ Finset.univ \ S2, (B c).card := by
        rw [← Finset.sum_sdiff hS2_sub, add_comm]
        congr 1
        simp [S2, hab]
      have hle1 : (Finset.univ.biUnion B).card ≤ (B a ∪ B b).card + ((Finset.univ \ S2).biUnion B).card := by
        rw [hbiU_split]; exact Finset.card_union_le _ _
      have hle2 : ((Finset.univ \ S2).biUnion B).card ≤ ∑ c ∈ Finset.univ \ S2, (B c).card :=
        Finset.card_biUnion_le
      omega
    intro a b hab
    exact hpd (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  · rintro ⟨hne, hcomp, hdisj, hU⟩
    refine ⟨⟨fun a => ⟨hne a, hcomp a⟩, ?_⟩, hU⟩
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B :=
      fun a _ b _ hab => hdisj a b hab
    rw [← Finset.card_biUnion hpd, hU, Finset.card_univ, Fintype.card_fin]

/-- **MAIN THEOREM 2 (Disconnected Vanishing of `ursellWeight`):**
If `G : Fin k → Fin k → Prop` (`k ≥ 1`) is symmetric and NOT connected (`¬ IndexGraphConnected G`),
then `ursellWeight G = 0`. -/
theorem ursellWeight_eq_zero_of_not_connected {k : ℕ} (hk : 1 ≤ k)
    {G : Fin k → Fin k → Prop} [DecidableRel G]
    (hsymm : ∀ i j, G i j → G j i)
    (hnot : ¬ IndexGraphConnected G) :
    ursellWeight G = 0 := by
  classical
  -- Extract a nontrivial cut `A ⊂ Fin k` with no `G`-edges from `A` to `Finset.univ \ A`
  unfold IndexGraphConnected at hnot
  push Not at hnot
  rcases hnot with ⟨A, hAne, hBne, hno_edge⟩
  -- For every `T : Finset (Fin k)`, `indepPoly G T z = indepPoly G (T ∩ A) z * indepPoly G (T \ A) z`
  have hfact : ∀ T : Finset (Fin k), ∀ z : ℂ,
      indepPoly G T z = indepPoly G (T ∩ A) z * indepPoly G (T \ A) z := by
    intro T z
    unfold indepPoly
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun p : Finset (Fin k) × Finset (Fin k) => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · rintro ⟨S₁, S₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨h1sub, h1comp⟩
      rcases Finset.mem_filter.mp h2 with ⟨h2sub, h2comp⟩
      rw [Finset.mem_powerset] at h1sub h2sub
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.union_subset
          (Finset.Subset.trans h1sub Finset.inter_subset_left)
          (Finset.Subset.trans h2sub Finset.sdiff_subset)
      · intro i hi j hj hij hinc
        rcases Finset.mem_union.mp hi with hi1 | hi2 <;>
        rcases Finset.mem_union.mp hj with hj1 | hj2
        · exact h1comp i hi1 j hj1 hij hinc
        · have hiA : i ∈ A := (Finset.mem_inter.mp (h1sub hi1)).2
          have hjB : j ∈ Finset.univ \ A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, (Finset.mem_sdiff.mp (h2sub hj2)).2⟩
          exact hno_edge i hiA j hjB hinc
        · have hiB : i ∈ Finset.univ \ A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp (h2sub hi2)).2⟩
          have hjA : j ∈ A := (Finset.mem_inter.mp (h1sub hj1)).2
          exact hno_edge j hjA i hiB (hsymm i j hinc)
        · exact h2comp i hi2 j hj2 hij hinc
    · rintro ⟨S₁, S₂⟩ hp₁ ⟨S₁', S₂'⟩ hp₂ h
      dsimp only at h
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨h1, h2⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨h1', h2'⟩
      have h1s : S₁ ⊆ T ∩ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have h2s : S₂ ⊆ T \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have h1's : S₁' ⊆ T ∩ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h1').1
      have h2's : S₂' ⊆ T \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h2').1
      have heq1 : S₁ = S₁' := by
        ext x
        have hx : x ∈ S₁ ∪ S₂ ↔ x ∈ S₁' ∪ S₂' := by rw [h]
        constructor
        · intro hx1
          have hxA : x ∈ A := (Finset.mem_inter.mp (h1s hx1)).2
          rcases Finset.mem_union.mp (hx.mp (Finset.mem_union_left S₂ hx1)) with h' | h'
          · exact h'
          · exact absurd hxA (Finset.mem_sdiff.mp (h2's h')).2
        · intro hx1'
          have hxA : x ∈ A := (Finset.mem_inter.mp (h1's hx1')).2
          rcases Finset.mem_union.mp (hx.mpr (Finset.mem_union_left S₂' hx1')) with h' | h'
          · exact h'
          · exact absurd hxA (Finset.mem_sdiff.mp (h2s h')).2
      have heq2 : S₂ = S₂' := by
        ext x
        have hx : x ∈ S₁ ∪ S₂ ↔ x ∈ S₁' ∪ S₂' := by rw [h]
        constructor
        · intro hx2
          have hxNotA : x ∉ A := (Finset.mem_sdiff.mp (h2s hx2)).2
          rcases Finset.mem_union.mp (hx.mp (Finset.mem_union_right S₁ hx2)) with h' | h'
          · exact absurd (Finset.mem_inter.mp (h1's h')).2 hxNotA
          · exact h'
        · intro hx2'
          have hxNotA : x ∉ A := (Finset.mem_sdiff.mp (h2's hx2')).2
          rcases Finset.mem_union.mp (hx.mpr (Finset.mem_union_right S₁' hx2')) with h' | h'
          · exact absurd (Finset.mem_inter.mp (h1s h')).2 hxNotA
          · exact h'
      exact Prod.ext heq1 heq2
    · intro S hS
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hS) with ⟨hSsub, hScomp⟩
      rw [Finset.mem_powerset] at hSsub
      refine ⟨(S ∩ A, S \ A), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩), ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.inter_subset_inter_right hSsub),
          isCompatibleSet_subset hScomp Finset.inter_subset_left⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSsub (Finset.Subset.refl A)),
          isCompatibleSet_subset hScomp Finset.sdiff_subset⟩
      · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rintro ⟨S₁, S₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1s : S₁ ⊆ T ∩ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have h2s : S₂ ⊆ T \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp (h2s hx2)).2 (Finset.mem_inter.mp (h1s hx1)).2
      rw [Finset.card_union_of_disjoint hdisj, pow_add]
  -- Apply `canonicalLogCoeff_mul` and the alternating polarization sum!
  have hlog_add : ∀ T : Finset (Fin k),
      canonicalLogCoeff (indepPoly G T) k =
        canonicalLogCoeff (indepPoly G (T ∩ A)) k + canonicalLogCoeff (indepPoly G (T \ A)) k := by
    intro T
    have hfun : indepPoly G T = fun z => indepPoly G (T ∩ A) z * indepPoly G (T \ A) z :=
      funext (hfact T)
    rw [hfun]
    exact canonicalLogCoeff_mul (r := 1) one_pos
      (differentiable_indepPoly G (T ∩ A)).differentiableOn
      (differentiable_indepPoly G (T \ A)).differentiableOn
      (indepPoly_zero G (T ∩ A)) (indepPoly_zero G (T \ A)) k
  have hpol := sum_polarization_indepPoly_eq_ursellWeight hk G
  rw [Finset.sum_congr rfl (fun T _ => by rw [hlog_add T, mul_add]), Finset.sum_add_distrib] at hpol
  rcases hAne with ⟨a₀, ha₀⟩
  rcases hBne with ⟨b₀, hb₀⟩
  have hb₀_notA : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
  have hsum1 : ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - T.card) *
      canonicalLogCoeff (indepPoly G (T ∩ A)) k = 0 := by
    refine alternating_sum_eq_zero_of_indep b₀ (fun T => canonicalLogCoeff (indepPoly G (T ∩ A)) k) ?_
    intro T
    have heq : insert b₀ T ∩ A = T ∩ A := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxA⟩ => ⟨hx.elim (fun h => absurd (h ▸ hxA) hb₀_notA) id, hxA⟩,
        fun ⟨hx, hxA⟩ => ⟨Or.inr hx, hxA⟩⟩
    rw [heq]
  have hsum2 : ∑ T : Finset (Fin k), (-1 : ℂ) ^ (k - T.card) *
      canonicalLogCoeff (indepPoly G (T \ A)) k = 0 := by
    refine alternating_sum_eq_zero_of_indep a₀ (fun T => canonicalLogCoeff (indepPoly G (T \ A)) k) ?_
    intro T
    have heq : insert a₀ T \ A = T \ A := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxNotA⟩ => ⟨hx.elim (fun h => absurd (h ▸ ha₀) hxNotA) id, hxNotA⟩,
        fun ⟨hx, hxNotA⟩ => ⟨Or.inr hx, hxNotA⟩⟩
    rw [heq]
  rw [hsum1, hsum2, add_zero] at hpol
  exact_mod_cast hpol.symm

-- ============================================================================
-- Section 4: Exact Taylor-to-Ursell Coefficient Identity for `complexPolymerZ`
-- ============================================================================

/-- Finite set of labelled lifts `(Γ, B)` of an `m`-tuple `S` of compatible polymer subsets. -/
def labelledLifts {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) (Λ : Finset P) {m k : ℕ} (S : Fin m → Finset P) :
    Finset ((Fin k → {γ // γ ∈ Λ}) × (Fin m → Finset (Fin k))) := by
  classical
  exact (Finset.univ : Finset ((Fin k → {γ // γ ∈ Λ}) × (Fin m → Finset (Fin k)))).filter
    fun p =>
      IsOrderedIndepPartition (fun i j => incompat (p.1 i).1 (p.1 j).1) m p.2 ∧
      ∀ a : Fin m, (p.2 a).image (fun i => (p.1 i).1) = S a

/-- Combinatorial `k!`-counting lemma: for any `m`-tuple `S` of nonempty compatible subsets
of `Λ` with `∑ a, (S a).card = k`, the number of labelled pairs `(Γ : Fin k → Λ, B)`
where `B` is an ordered `incompat ∘ Γ`-independent `m`-partition of `Fin k` with
`(B a).image (Γ ·).1 = S a` for all `a` is EXACTLY `k.factorial`. -/
lemma card_labelled_lifts_eq_factorial {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    {Λ : Finset P} (hrefl : ∀ γ ∈ Λ, incompat γ γ)
    {m k : ℕ} (S : Fin m → Finset P)
    (hS : ∀ a : Fin m, S a ⊆ Λ ∧ (S a).Nonempty ∧ IsCompatibleSet incompat (S a))
    (hsum : ∑ a : Fin m, (S a).card = k) :
    (labelledLifts incompat Λ (k := k) S).card = k.factorial := by
  classical
  -- Construct one canonical `(Γ₀, B₀)` via `e : (Σ a : Fin m, {x // x ∈ S a}) ≃ Fin k`
  have hcard_sigma : Fintype.card (Σ a : Fin m, {x // x ∈ S a}) = k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe, hsum]
  let e : (Σ a : Fin m, {x // x ∈ S a}) ≃ Fin k := Fintype.equivFinOfCardEq hcard_sigma
  let Γ₀ : Fin k → {γ // γ ∈ Λ} := fun i =>
    ⟨(e.symm i).2.1, (hS (e.symm i).1).1 (e.symm i).2.2⟩
  let B₀ : Fin m → Finset (Fin k) := fun a =>
    Finset.univ.image fun x : {y // y ∈ S a} => e ⟨a, x⟩
  have hΓ₀_apply : ∀ (a : Fin m) (x : {y // y ∈ S a}), (Γ₀ (e ⟨a, x⟩)).1 = x.1 := fun a x => by
    dsimp only [Γ₀]
    rw [e.symm_apply_apply]
  have hΓ₀_inj_on_B₀ : ∀ a : Fin m, ∀ i ∈ B₀ a, ∀ j ∈ B₀ a, (Γ₀ i).1 = (Γ₀ j).1 → i = j := by
    intro a i hi j hj hval
    rcases Finset.mem_image.mp hi with ⟨xi, _, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨xj, _, rfl⟩
    rw [hΓ₀_apply a xi, hΓ₀_apply a xj] at hval
    have : xi = xj := Subtype.ext hval
    subst this; rfl
  -- Bijection `φ : Equiv.Perm (Fin k) → labelledLifts` via `σ ↦ (Γ₀ ∘ σ, fun a => (B₀ a).image σ.symm)`
  let φ : Equiv.Perm (Fin k) → (Fin k → {γ // γ ∈ Λ}) × (Fin m → Finset (Fin k)) :=
    fun σ => (fun i => Γ₀ (σ i), fun a => (B₀ a).image σ.symm)
  have hcard_eq : (labelledLifts incompat Λ (k := k) S).card =
      (Finset.univ : Finset (Equiv.Perm (Fin k))).card := by
    symm
    refine Finset.card_bij (fun σ _ => φ σ) ?_ ?_ ?_
    · intro σ _
      unfold labelledLifts
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro a
        rcases (hS a).2.1 with ⟨y, hy⟩
        exact ⟨σ.symm (e ⟨a, ⟨y, hy⟩⟩), Finset.mem_image.mpr
          ⟨e ⟨a, ⟨y, hy⟩⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩, rfl⟩⟩
      · intro a i hi j hj hij hinc
        rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
        rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
        rcases Finset.mem_image.mp hi' with ⟨xi, _, rfl⟩
        rcases Finset.mem_image.mp hj' with ⟨xj, _, rfl⟩
        have hne_x : xi.1 ≠ xj.1 := fun heq => hij (by
          have : xi = xj := Subtype.ext heq; subst this; rfl)
        have hgi : (Γ₀ (σ (σ.symm (e ⟨a, xi⟩)))).1 = xi.1 := by
          rw [σ.apply_symm_apply, hΓ₀_apply]
        have hgj : (Γ₀ (σ (σ.symm (e ⟨a, xj⟩)))).1 = xj.1 := by
          rw [σ.apply_symm_apply, hΓ₀_apply]
        dsimp only [φ] at hinc
        rw [hgi, hgj] at hinc
        exact (hS a).2.2 xi.1 xi.2 xj.1 xj.2 hne_x hinc
      · intro a b hab
        rw [Finset.disjoint_left]
        intro i hi hj
        rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
        rcases Finset.mem_image.mp hj with ⟨j', hj', hjeq⟩
        have heq' : j' = i' := σ.symm.injective hjeq
        subst heq'
        rcases Finset.mem_image.mp hi' with ⟨xi, _, rfl⟩
        rcases Finset.mem_image.mp hj' with ⟨xj, _, heq⟩
        have hsig := e.injective heq
        exact hab (congrArg Sigma.fst hsig).symm
      · ext i
        dsimp only [φ]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Finset.mem_image]
        let p := e.symm (σ i)
        refine ⟨p.1, e p, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩, ?_⟩
        dsimp only [p]
        rw [e.apply_symm_apply, σ.symm_apply_apply]
      · intro a
        ext y
        dsimp only [φ]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨i, ⟨i', hi', rfl⟩, rfl⟩
          rcases Finset.mem_image.mp hi' with ⟨x, _, rfl⟩
          have : (Γ₀ (σ (σ.symm (e ⟨a, x⟩)))).1 = x.1 := by
            rw [σ.apply_symm_apply, hΓ₀_apply]
          exact this ▸ x.2
        · intro hy
          refine ⟨σ.symm (e ⟨a, ⟨y, hy⟩⟩),
            ⟨e ⟨a, ⟨y, hy⟩⟩, Finset.mem_image.mpr ⟨(⟨y, hy⟩ : {z // z ∈ S a}), Finset.mem_univ _, rfl⟩, rfl⟩, ?_⟩
          rw [σ.apply_symm_apply, hΓ₀_apply]
    · intro σ₁ _ σ₂ _ h
      have h1 : (fun i => Γ₀ (σ₁ i)) = (fun i => Γ₀ (σ₂ i)) := congrArg Prod.fst h
      have h2 : (fun a => (B₀ a).image σ₁.symm) = (fun a => (B₀ a).image σ₂.symm) :=
        congrArg Prod.snd h
      apply Equiv.ext
      intro i
      let a := (e.symm (σ₁ i)).1
      have hσ₁_mem : σ₁ i ∈ B₀ a := by
        refine Finset.mem_image.mpr ⟨(e.symm (σ₁ i)).2, Finset.mem_univ _, ?_⟩
        simp [a]
      have hi_mem1 : i ∈ (B₀ a).image σ₁.symm :=
        Finset.mem_image.mpr ⟨σ₁ i, hσ₁_mem, σ₁.symm_apply_apply i⟩
      have hi_mem2 : i ∈ (B₀ a).image σ₂.symm := by
        rw [← congrFun h2 a]; exact hi_mem1
      rcases Finset.mem_image.mp hi_mem2 with ⟨j, hjB, hj_eq⟩
      have hσ₂_mem : σ₂ i ∈ B₀ a := by
        have : σ₂ i = j := by rw [← hj_eq, σ₂.apply_symm_apply]
        rwa [this]
      have hval : (Γ₀ (σ₁ i)).1 = (Γ₀ (σ₂ i)).1 := congrArg Subtype.val (congrFun h1 i)
      exact hΓ₀_inj_on_B₀ a (σ₁ i) hσ₁_mem (σ₂ i) hσ₂_mem hval
    · rintro ⟨Γ, B⟩ hmem
      unfold labelledLifts at hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨⟨hBne, hBcomp, hBdisj, hBunion⟩, hBimg⟩
      have hex_blk : ∀ i : Fin k, ∃ a : Fin m, i ∈ B a := fun i => by
        have : i ∈ Finset.univ.biUnion B := hBunion ▸ Finset.mem_univ i
        rcases Finset.mem_biUnion.mp this with ⟨a, _, ha⟩
        exact ⟨a, ha⟩
      let blk : Fin k → Fin m := fun i => Classical.choose (hex_blk i)
      have hblk_mem : ∀ i : Fin k, i ∈ B (blk i) := fun i => Classical.choose_spec (hex_blk i)
      have hblk_uniq : ∀ (a : Fin m) (i : Fin k), i ∈ B a → blk i = a := fun a i hi => by
        by_contra hne
        exact Finset.disjoint_left.mp (hBdisj (blk i) a hne) (hblk_mem i) hi
      have hΓ_inj : ∀ a : Fin m, ∀ i ∈ B a, ∀ j ∈ B a, (Γ i).1 = (Γ j).1 → i = j := by
        intro a i hi j hj hval
        by_contra hne
        exact hBcomp a i hi j hj hne (by
          show incompat (Γ i).1 (Γ j).1
          rw [hval]; exact hrefl (Γ j).1 (Γ j).2)
      have hΓ_in_S : ∀ i : Fin k, (Γ i).1 ∈ S (blk i) := fun i => by
        rw [← hBimg (blk i)]
        exact Finset.mem_image.mpr ⟨i, hblk_mem i, rfl⟩
      let f : Fin k → Fin k := fun i => e ⟨blk i, ⟨(Γ i).1, hΓ_in_S i⟩⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hsig := e.injective hij
        have hblk_eq : blk i = blk j := congrArg Sigma.fst hsig
        have hval : (Γ i).1 = (Γ j).1 := by
          have h2 := congrArg (fun p : (Σ a : Fin m, {x // x ∈ S a}) => p.2.1) hsig
          simpa using h2
        exact hΓ_inj (blk j) i (hblk_eq ▸ hblk_mem i) j (hblk_mem j) hval
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · funext i
        apply Subtype.ext
        change (Γ₀ (f i)).1 = (Γ i).1
        dsimp only [f]
        rw [hΓ₀_apply]
      · funext a
        ext i
        dsimp only [φ]
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨j, hjB₀, rfl⟩
          rcases Finset.mem_image.mp hjB₀ with ⟨x, _, rfl⟩
          have hσi : f (σ.symm (e ⟨a, x⟩)) = e ⟨a, x⟩ := σ.apply_symm_apply _
          have hsig := e.injective hσi
          have ha_eq : blk (σ.symm (e ⟨a, x⟩)) = a := congrArg Sigma.fst hsig
          have hm := hblk_mem (σ.symm (e ⟨a, x⟩))
          rwa [ha_eq] at hm
        · intro hiB
          have hba : blk i = a := hblk_uniq a i hiB
          refine ⟨f i, ?_, σ.symm_apply_apply i⟩
          refine Finset.mem_image.mpr ⟨(⟨(Γ i).1, hba ▸ hΓ_in_S i⟩ : {y // y ∈ S a}), Finset.mem_univ _, ?_⟩
          dsimp only [f]
          congr 1
          exact Sigma.ext hba.symm (by cases hba; rfl)
  rw [hcard_eq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Finite set of connected labelled polymer tuples `Γ : Fin k → Λ` with total size `n`. -/
def connectedUrsellTuples {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) (sz : P → ℕ) (Λ : Finset P) (k n : ℕ) :
    Finset (Fin k → {γ // γ ∈ Λ}) := by
  classical
  exact (Finset.univ : Finset (Fin k → {γ // γ ∈ Λ})).filter fun Γ =>
    (∑ i, sz (Γ i).1) = n ∧ IndexGraphConnected (fun i j => incompat (Γ i).1 (Γ j).1)

/-- Double-counting slice lemma: for fixed `m ≤ k` and `n`, rewriting the sum over `m`-tuples
of nonempty compatible subsets `S` with `∑ |S a| = k` and `∑ sz = n` into a `(k!)⁻¹`-weighted
sum over labelled tuples `Γ : Fin k → Λ` and `orderedIndepPartitions`. -/
lemma sum_compat_tuples_eq_sum_ursell_slice {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (Λ : Finset P)
    (hrefl : ∀ γ ∈ Λ, incompat γ γ)
    (m k n : ℕ) :
    let Cne := (Λ.powerset.filter (IsCompatibleSet incompat)).filter Finset.Nonempty
    let Smk := ((Fintype.piFinset (fun _ : Fin m => Cne)).filter
      (fun S => (∑ a, ∑ γ ∈ S a, sz γ) = n)).filter (fun S => (∑ a, (S a).card) = k)
    ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (∑ S ∈ Smk, ∏ a, ∏ γ ∈ S a, w γ) =
      ((Nat.factorial k : ℂ)⁻¹) *
        ∑ Γ ∈ (Finset.univ : Finset (Fin k → {γ // γ ∈ Λ})).filter
          (fun Γ => (∑ i, sz (Γ i).1) = n),
          (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
            ((orderedIndepPartitions (fun i j => incompat (Γ i).1 (Γ j).1) m).card : ℂ)) *
            ∏ i, w (Γ i).1 := by
  classical
  intro Cne Smk
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let Γset := (Finset.univ : Finset (Fin k → {γ // γ ∈ Λ})).filter (fun Γ => (∑ i, sz (Γ i).1) = n)
  let PairsL := Smk.sigma (fun S => labelledLifts incompat Λ (k := k) S)
  let PairsR := Γset.sigma (fun Γ => orderedIndepPartitions (fun i j => incompat (Γ i).1 (Γ j).1) m)
  -- Step A: Rewrite LHS as `(k!)⁻¹ * ∑ x ∈ PairsL, ((-1)^(m-1)/m) * ∏ i, w (x.2.1 i).1`
  have hlhs :
      ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (∑ S ∈ Smk, ∏ a, ∏ γ ∈ S a, w γ) =
      ((Nat.factorial k : ℂ)⁻¹) *
        ∑ x ∈ PairsL, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ i, w (x.2.1 i).1 := by
    rw [Finset.sum_sigma, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hSmem => ?_
    rcases Finset.mem_filter.mp hSmem with ⟨hSm, hSsum⟩
    rcases Finset.mem_filter.mp hSm with ⟨hSpi, _⟩
    have hSCne : ∀ a : Fin m, S a ∈ Cne := Fintype.mem_piFinset.mp hSpi
    have hSprop : ∀ a : Fin m, S a ⊆ Λ ∧ (S a).Nonempty ∧ IsCompatibleSet incompat (S a) := by
      intro a
      have h1 := Finset.mem_filter.mp (hSCne a)
      have h2 := Finset.mem_filter.mp h1.1
      exact ⟨Finset.mem_powerset.mp h2.1, h1.2, h2.2⟩
    have hconst : ∀ p ∈ labelledLifts incompat Λ (k := k) S,
        ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ i, w (p.1 i).1 =
        ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ a, ∏ γ ∈ S a, w γ := by
      rintro ⟨Γ, B⟩ hp
      unfold labelledLifts at hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨⟨_, hBcomp, hBdisj, hBunion⟩, himg⟩
      have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B :=
        fun a _ b _ hab => hBdisj a b hab
      have hΓ_inj : ∀ a : Fin m, ∀ i ∈ B a, ∀ j ∈ B a, (Γ i).1 = (Γ j).1 → i = j := by
        intro a i hi j hj hval
        by_contra hne
        exact hBcomp a i hi j hj hne (by show incompat (Γ i).1 (Γ j).1; rw [hval]; exact hrefl (Γ j).1 (Γ j).2)
      congr 1
      calc
        ∏ i : Fin k, w (Γ i).1 = ∏ i ∈ Finset.univ.biUnion B, w (Γ i).1 := by rw [hBunion]
        _ = ∏ a : Fin m, ∏ i ∈ B a, w (Γ i).1 := Finset.prod_biUnion hpd
        _ = ∏ a : Fin m, ∏ γ ∈ (B a).image (fun i => (Γ i).1), w γ :=
            Finset.prod_congr rfl fun a _ =>
              (Finset.prod_image fun i hi j hj h => hΓ_inj a i hi j hj h).symm
        _ = ∏ a : Fin m, ∏ γ ∈ S a, w γ :=
            Finset.prod_congr rfl fun a _ => by rw [himg a]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_labelled_lifts_eq_factorial hrefl S hSprop hSsum]
    field_simp [hfac_ne]
  -- Step B: Rewrite RHS as `(k!)⁻¹ * ∑ y ∈ PairsR, ((-1)^(m-1)/m) * ∏ i, w (y.1 i).1`
  have hrhs :
      ((Nat.factorial k : ℂ)⁻¹) *
        ∑ Γ ∈ Γset,
          (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
            ((orderedIndepPartitions (fun i j => incompat (Γ i).1 (Γ j).1) m).card : ℂ)) *
            ∏ i, w (Γ i).1 =
      ((Nat.factorial k : ℂ)⁻¹) *
        ∑ y ∈ PairsR, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ i, w (y.1 i).1 := by
    congr 1
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  -- Step C: Exact bijection `PairsL ↔ PairsR` via `⟨S, (Γ, B)⟩ ↦ ⟨Γ, B⟩`!
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_nbij (fun x => (⟨x.2.1, x.2.2⟩ : Σ _ : Fin k → {γ // γ ∈ Λ}, Fin m → Finset (Fin k)))
    ?_ ?_ ?_ ?_
  · rintro ⟨S, ⟨Γ, B⟩⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hSmem, hp⟩
    unfold labelledLifts at hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hpart, himg⟩
    rcases Finset.mem_filter.mp hSmem with ⟨hSm, _⟩
    have hSsz : ∑ a, ∑ γ ∈ S a, sz γ = n := (Finset.mem_filter.mp hSm).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpart⟩⟩
    rcases hpart with ⟨_, hBcomp, hBdisj, hBunion⟩
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B :=
      fun a _ b _ hab => hBdisj a b hab
    have hΓ_inj : ∀ a : Fin m, ∀ i ∈ B a, ∀ j ∈ B a, (Γ i).1 = (Γ j).1 → i = j := by
      intro a i hi j hj hval
      by_contra hne
      exact hBcomp a i hi j hj hne (by show incompat (Γ i).1 (Γ j).1; rw [hval]; exact hrefl (Γ j).1 (Γ j).2)
    calc
      ∑ i : Fin k, sz (Γ i).1 = ∑ i ∈ Finset.univ.biUnion B, sz (Γ i).1 := by rw [hBunion]
      _ = ∑ a : Fin m, ∑ i ∈ B a, sz (Γ i).1 := Finset.sum_biUnion hpd
      _ = ∑ a : Fin m, ∑ γ ∈ (B a).image (fun i => (Γ i).1), sz γ :=
          Finset.sum_congr rfl fun a _ =>
            (Finset.sum_image fun i hi j hj h => hΓ_inj a i hi j hj h).symm
      _ = ∑ a : Fin m, ∑ γ ∈ S a, sz γ :=
          Finset.sum_congr rfl fun a _ => by rw [himg a]
      _ = n := hSsz
  · rintro ⟨S₁, ⟨Γ₁, B₁⟩⟩ h₁ ⟨S₂, ⟨Γ₂, B₂⟩⟩ h₂ heq
    have hΓeq : Γ₁ = Γ₂ := congrArg Sigma.fst heq
    have hBeq : B₁ = B₂ := eq_of_heq (Sigma.mk.inj heq).2
    subst hΓeq; subst hBeq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₁) with ⟨_, hp₁⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp h₂) with ⟨_, hp₂⟩
    unfold labelledLifts at hp₁ hp₂
    have hS : S₁ = S₂ := funext fun a =>
      ((Finset.mem_filter.mp hp₁).2.2 a).symm.trans ((Finset.mem_filter.mp hp₂).2.2 a)
    subst hS; rfl
  · rintro ⟨Γ, B⟩ hy
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨hΓmem, hBmem⟩
    have hszΓ : ∑ i : Fin k, sz (Γ i).1 = n := (Finset.mem_filter.mp hΓmem).2
    have hpart : IsOrderedIndepPartition (fun i j => incompat (Γ i).1 (Γ j).1) m B :=
      (Finset.mem_filter.mp hBmem).2
    rcases hpart with ⟨hBne, hBcomp, hBdisj, hBunion⟩
    have hpd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) B :=
      fun a _ b _ hab => hBdisj a b hab
    have hΓ_inj : ∀ a : Fin m, ∀ i ∈ B a, ∀ j ∈ B a, (Γ i).1 = (Γ j).1 → i = j := by
      intro a i hi j hj hval
      by_contra hne
      exact hBcomp a i hi j hj hne (by show incompat (Γ i).1 (Γ j).1; rw [hval]; exact hrefl (Γ j).1 (Γ j).2)
    let S : Fin m → Finset P := fun a => (B a).image (fun i => (Γ i).1)
    refine ⟨⟨S, (Γ, B)⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨?_, ?_⟩), rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩, ?_⟩
      · intro a
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          (hBne a).image _⟩
        · intro γ hγ; rcases Finset.mem_image.mp hγ with ⟨i, _, rfl⟩; exact (Γ i).2
        · intro γ₁ hγ₁ γ₂ hγ₂ hne hinc
          rcases Finset.mem_image.mp hγ₁ with ⟨i, hi, rfl⟩
          rcases Finset.mem_image.mp hγ₂ with ⟨j, hj, rfl⟩
          exact hBcomp a i hi j hj (fun h => hne (h ▸ rfl)) hinc
      · calc
          ∑ a : Fin m, ∑ γ ∈ S a, sz γ
            = ∑ a : Fin m, ∑ i ∈ B a, sz (Γ i).1 :=
                Finset.sum_congr rfl fun a _ =>
                  Finset.sum_image fun i hi j hj h => hΓ_inj a i hi j hj h
          _ = ∑ i ∈ Finset.univ.biUnion B, sz (Γ i).1 := (Finset.sum_biUnion hpd).symm
          _ = ∑ i : Fin k, sz (Γ i).1 := by rw [hBunion]
          _ = n := hszΓ
      · calc
          ∑ a : Fin m, (S a).card = ∑ a : Fin m, (B a).card :=
              Finset.sum_congr rfl fun a _ =>
                Finset.card_image_of_injOn fun i hi j hj h => hΓ_inj a i hi j hj h
          _ = (Finset.univ.biUnion B).card := (Finset.card_biUnion hpd).symm
          _ = k := by rw [hBunion, Finset.card_univ, Fintype.card_fin]
    · unfold labelledLifts
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hBne, hBcomp, hBdisj, hBunion⟩, fun _ => rfl⟩
  · intro x _; rfl

/-- **MAIN THEOREM 3 (Exact Taylor-to-Ursell Coefficient Identity for `complexPolymerZ`):**
For EVERY finite polymer system `(incompat, w, sz, Λ)` with `incompat` symmetric,
reflexive on `Λ`, and `1 ≤ sz γ` for all `γ ∈ Λ`, and EVERY `n ≥ 1`:
  `canonicalLogCoeff (complexPolymerZ incompat w sz Λ) n`
  `= ∑ k ∈ Finset.Icc 1 n, ((k! : ℂ)⁻¹) *`
  `    ∑ Γ ∈ connectedUrsellTuples incompat sz Λ k n,`
  `    (ursellWeight (fun i j => incompat (Γ i).1 (Γ j).1) : ℂ) * ∏ i, w (Γ i).1`. -/
theorem canonicalLogCoeff_complexPolymerZ_eq_ursell_sum {P : Type*} [DecidableEq P]
    {incompat : P → P → Prop} [DecidableRel incompat]
    (h_symm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : P → ℂ) (sz : P → ℕ) (Λ : Finset P)
    (hrefl : ∀ γ ∈ Λ, incompat γ γ)
    (hsz : ∀ γ ∈ Λ, 1 ≤ sz γ)
    {n : ℕ} (_hn : 1 ≤ n) :
    canonicalLogCoeff (complexPolymerZ incompat w sz Λ) n =
      ∑ k ∈ Finset.Icc 1 n, ((Nat.factorial k : ℂ)⁻¹) *
        ∑ Γ ∈ connectedUrsellTuples incompat sz Λ k n,
          (ursellWeight (fun i j => incompat (Γ i).1 (Γ j).1) : ℂ) * ∏ i, w (Γ i).1 := by
  classical
  -- Step 1: Express `canonicalLogCoeff (complexPolymerZ ...) n` via `logTaylor (n + 1)`
  let u : ℂ → ℂ := fun z => complexPolymerZ incompat w sz Λ z - 1
  have hu_diff : Differentiable ℂ u :=
    (differentiable_complexPolymerZ incompat w sz Λ).sub (differentiable_const 1)
  have hu0 : u 0 = 0 := by simp [u, complexPolymerZ_zero incompat w sz Λ hsz]
  have h1u : (fun z => 1 + u z) = complexPolymerZ incompat w sz Λ := by funext z; simp [u]
  rw [← h1u, canonicalLogCoeff_one_add_eq_logTaylor hu_diff hu0 n]
  let Cne := (Λ.powerset.filter (IsCompatibleSet incompat)).filter Finset.Nonempty
  have hu_eq : ∀ z, u z = ∑ S ∈ Cne, (∏ γ ∈ S, w γ) * z ^ (∑ γ ∈ S, sz γ) := by
    intro z
    dsimp only [u, complexPolymerZ]
    have hempty : (∅ : Finset P) ∈ Λ.powerset.filter (IsCompatibleSet incompat) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Λ),
        isCompatibleSet_empty incompat⟩
    have hsplit := Finset.add_sum_erase (Λ.powerset.filter (IsCompatibleSet incompat))
      (fun S => ∏ γ ∈ S, (z ^ sz γ * w γ)) hempty
    have hCne_eq : (Λ.powerset.filter (IsCompatibleSet incompat)).erase ∅ = Cne := by
      ext S
      simp only [Cne, Finset.mem_erase, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
      tauto
    rw [hCne_eq] at hsplit
    simp only [Finset.prod_empty] at hsplit
    have hterm : ∀ S ∈ Cne, ∏ γ ∈ S, (z ^ sz γ * w γ) = (∏ γ ∈ S, w γ) * z ^ (∑ γ ∈ S, sz γ) := by
      intro S _
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
    rw [Finset.sum_congr rfl hterm] at hsplit
    linear_combination -hsplit
  have hlt_eq : (fun z => Complex.logTaylor (n + 1) (u z)) =
      fun z => ∑ m ∈ Finset.Icc 1 n, ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (u z) ^ m := by
    funext z
    unfold Complex.logTaylor
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro m hm; rw [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro j _
      rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega, pow_add]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  rw [hlt_eq, taylorCoeff_finset_sum]
  swap
  · intro m _; exact (differentiable_const _).mul (hu_diff.pow m)
  -- Step 2: Expand `(u z) ^ m` and extract the `z^n` coefficient
  have hstep2 : ∀ m ∈ Finset.Icc 1 n,
      taylorCoeff (fun z => ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (u z) ^ m) n =
      ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
        ∑ S ∈ (Fintype.piFinset (fun _ : Fin m => Cne)).filter
          (fun S => (∑ a, ∑ γ ∈ S a, sz γ) = n),
          ∏ a, ∏ γ ∈ S a, w γ := by
    intro m _
    have hpow_eq : (fun z => ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (u z) ^ m) =
        fun z => ∑ S ∈ Fintype.piFinset (fun _ : Fin m => Cne),
          (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ a, ∏ γ ∈ S a, w γ) *
            z ^ (∑ a, ∑ γ ∈ S a, sz γ) := by
      funext z
      rw [hu_eq z]
      calc
        ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * (∑ S ∈ Cne, (∏ γ ∈ S, w γ) * z ^ (∑ γ ∈ S, sz γ)) ^ m
          = ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
              ∏ _a : Fin m, ∑ S ∈ Cne, (∏ γ ∈ S, w γ) * z ^ (∑ γ ∈ S, sz γ) := by simp
        _ = ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
              ∑ S ∈ Fintype.piFinset (fun _ : Fin m => Cne),
                ∏ a : Fin m, ((∏ γ ∈ S a, w γ) * z ^ (∑ γ ∈ S a, sz γ)) := by
              rw [Finset.prod_univ_sum]
        _ = ∑ S ∈ Fintype.piFinset (fun _ : Fin m => Cne),
              (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) * ∏ a, ∏ γ ∈ S a, w γ) *
                z ^ (∑ a, ∑ γ ∈ S a, sz γ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    rw [hpow_eq, taylorCoeff_finset_sum]
    · simp_rw [taylorCoeff_const_mul_pow]
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter]; tauto
    · intro S _; exact (differentiable_const _).mul (differentiable_id.pow _)
  rw [Finset.sum_congr rfl hstep2]
  -- Step 3: Partition by `k = ∑ a, (S a).card` and apply `sum_compat_tuples_eq_sum_ursell_slice`
  have hstep3 : ∀ m ∈ Finset.Icc 1 n,
      ((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
        (∑ S ∈ (Fintype.piFinset (fun _ : Fin m => Cne)).filter
          (fun S => (∑ a, ∑ γ ∈ S a, sz γ) = n),
          ∏ a, ∏ γ ∈ S a, w γ) =
      ∑ k ∈ Finset.Icc 1 n,
        if m ≤ k then
          ((Nat.factorial k : ℂ)⁻¹) *
            ∑ Γ ∈ (Finset.univ : Finset (Fin k → {γ // γ ∈ Λ})).filter
              (fun Γ => (∑ i, sz (Γ i).1) = n),
              (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
                ((orderedIndepPartitions (fun i j => incompat (Γ i).1 (Γ j).1) m).card : ℂ)) *
                ∏ i, w (Γ i).1
        else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    let Sm := (Fintype.piFinset (fun _ : Fin m => Cne)).filter
      (fun S => (∑ a, ∑ γ ∈ S a, sz γ) = n)
    have hSm_eq : Sm = (Finset.Icc 1 n).biUnion (fun k => Sm.filter (fun S => (∑ a, (S a).card) = k)) := by
      ext S
      simp only [Sm, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hC, hsz_eq⟩
        have hge_m : m ≤ ∑ a : Fin m, (S a).card := by
          have : ∑ _a : Fin m, 1 ≤ ∑ a : Fin m, (S a).card :=
            Finset.sum_le_sum fun a _ => Finset.one_le_card.mpr (Finset.mem_filter.mp (hC a)).2
          simpa using this
        have hle_n : ∑ a : Fin m, (S a).card ≤ n := by
          rw [← hsz_eq]
          refine Finset.sum_le_sum fun a _ => ?_
          have hsub : S a ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hC a)).1).1
          have : ∑ _γ ∈ S a, 1 ≤ ∑ γ ∈ S a, sz γ := Finset.sum_le_sum fun γ hγ => hsz γ (hsub hγ)
          simpa using this
        exact ⟨∑ a, (S a).card, ⟨by omega, hle_n⟩, ⟨hC, hsz_eq⟩, rfl⟩
      · rintro ⟨k, _, h, _⟩; exact h
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ)
        (fun k => Sm.filter (fun S => (∑ a, (S a).card) = k)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [show ((Fintype.piFinset (fun _ : Fin m => Cne)).filter _) = Sm from rfl,
      hSm_eq, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hmk : m ≤ k
    · rw [if_pos hmk]
      exact sum_compat_tuples_eq_sum_ursell_slice w sz Λ hrefl m k n
    · rw [if_neg hmk]
      have hempty : Sm.filter (fun S => (∑ a, (S a).card) = k) = ∅ := by
        ext S
        simp only [Sm, Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hC, _⟩, hsum⟩
        have hge : m ≤ ∑ a : Fin m, (S a).card := by
          have : ∑ _a : Fin m, 1 ≤ ∑ a : Fin m, (S a).card :=
            Finset.sum_le_sum fun a _ => Finset.one_le_card.mpr (Finset.mem_filter.mp (hC a)).2
          simpa using this
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
  -- Step 4: Swap `∑ m` and `∑ k`, assemble `ursellWeight`, and drop disconnected `Γ`!
  rw [Finset.sum_congr rfl hstep3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  rw [← Finset.sum_filter]
  have hIcc : (Finset.Icc 1 n).filter (fun m => m ≤ k) = Finset.Icc 1 k := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hIcc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  have hassemble : ∀ Γ ∈ (Finset.univ : Finset (Fin k → {γ // γ ∈ Λ})).filter
      (fun Γ => (∑ i, sz (Γ i).1) = n),
      (∑ m ∈ Finset.Icc 1 k,
        (((-1 : ℂ) ^ (m - 1) / (m : ℂ)) *
          ((orderedIndepPartitions (fun i j => incompat (Γ i).1 (Γ j).1) m).card : ℂ)) *
          ∏ i, w (Γ i).1) =
      (ursellWeight (fun i j => incompat (Γ i).1 (Γ j).1) : ℂ) * ∏ i, w (Γ i).1 := by
    intro Γ _
    rw [← Finset.sum_mul]
    congr 1
    unfold ursellWeight
    push_cast
    rfl
  rw [Finset.sum_congr rfl hassemble]
  -- Drop disconnected `Γ` via `ursellWeight_eq_zero_of_not_connected`!
  unfold connectedUrsellTuples
  symm
  refine Finset.sum_subset ?_ ?_
  · intro Γ hΓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ ⊢
    exact hΓ.1
  · intro Γ hΓ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΓ hnot
    have hdisc : ¬ IndexGraphConnected (fun i j => incompat (Γ i).1 (Γ j).1) :=
      fun hc => hnot ⟨hΓ, hc⟩
    have h0 := ursellWeight_eq_zero_of_not_connected hk1
      (fun i j h => h_symm _ _ h) hdisc
    simp [h0]

end MathIR.YM.ComplexKPLogUniquenessAndUrsell

#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.holomorphic_log_unique_on_ball
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.taylorCoeff_eq_of_exp_eq
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.taylorCoeff_eq_canonicalLogCoeff
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.canonicalLogCoeff_mul
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.canonicalLogCoeff_one_add_eq_logTaylor
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.sum_polarization_indepPoly_eq_ursellWeight
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.ursellWeight_eq_zero_of_not_connected
#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.canonicalLogCoeff_complexPolymerZ_eq_ursell_sum

#print axioms MathIR.YM.ComplexKPLogUniquenessAndUrsell.ursellWeight_eq_of_same_offdiag
