/-
  MathIR/YM/OSSpectralMeasureAndGeneratorBridge.lean
  --------------------------------------------------
  Yang–Mills Wall 6 Extension — Laplace-Transform Resolvent, First Resolvent
  Identity, Infinitesimal Hamiltonian Generator with Spectral Gap, and
  Stieltjes Spectral-Measure Coupling:

    1. Strongly continuous `OSSemigroup H` & Laplace-transform resolvent:
         `osResolvent S lam ψ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S.T t ψ`
       - `osResolvent_integrable` (for `lam > 0`) and `osResolvent_integrable_of_exp_decay`
         (for `lam > -m` under exponential decay `‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`).
       - `osResolvent_norm_le`: `‖osResolvent S lam ψ‖ ≤ (1 / lam) * ‖ψ‖` for `lam > 0`.
       - `osResolventCLM`: bounded linear operator `H →L[ℝ] H` with `‖osResolventCLM‖ ≤ 1 / lam`.
       - `osResolvent_selfAdjoint`: `⟪osResolvent S lam ψ, φ⟫ = ⟪ψ, osResolvent S lam φ⟫`.
       - `osResolvent_norm_le_of_mass_gap`: if `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`,
         then for ALL `lam > -m` (including `lam = 0` when `m > 0`),
         `‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖`.
    2. First Resolvent Identity (`osResolvent_first_identity`):
         `(mu - lam) • osResolvent S lam (osResolvent S mu ψ) = osResolvent S lam ψ - osResolvent S mu ψ`
       for all `0 < lam`, `0 < mu`, proved via real Fubini, FTC, and `ext_inner_left ℝ`.
    3. Infinitesimal Hamiltonian Generator (`HasOSGenerator S ψ v`):
       - `HasOSGenerator.unique`, `HasOSGenerator.zero`, `HasOSGenerator.add`, `HasOSGenerator.smul`.
       - `osGenerator_symm`: symmetry `⟪v, φ⟫ = ⟪ψ, w⟫`.
       - `osGenerator_nonneg`: positivity `0 ≤ ⟪ψ, v⟫` (positive Hamiltonian `H ≥ 0`).
       - `osGenerator_spectral_gap_lower_bound`: if `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`,
         then `m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`.
       - `osGenerator_spectral_gap_vacOrtho`: specialization to `ψ ∈ vacOrtho Ω`.
    4. Stieltjes Spectral-Measure Resolvent Coupling (`laplace_to_stieltjes_resolvent`):
       If `ν : Measure ℝ` is a finite Borel measure supported on `[0, ∞)` and
       `∀ t ≥ 0, ⟪ψ, S.T t ψ⟫ = laplaceCorr ν t`, then for every `lam > 0`,
       `⟪ψ, osResolvent S lam ψ⟫ = ∫ E, (lam + E)⁻¹ ∂ν`.

  What IS formally proved in this module (Lean 4.32.0 + Mathlib, zero `sorryAx`,
  zero custom axioms, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
    All theorems listed in sections 1–4 above, on any complete real inner-product space `H`
    (in particular `OSHilbert F` from `MathIR.YM.OSHilbertCompletionBridge`).

  `what_it_does_not_establish`:
    - Does NOT prove the spectral theorem for unbounded self-adjoint operators (i.e., does not
      construct the spectral measure `ν_ψ` directly from `OSSemigroup H` via Bochner/Bernstein
      or functional calculus; `laplace_to_stieltjes_resolvent` takes the Laplace representation
      `∀ t ≥ 0, ⟪ψ, S.T t ψ⟫ = laplaceCorr ν t` as an explicit hypothesis).
    - Does NOT prove essential self-adjointness of `H_gen` or dense domain `D(H_gen)` via
      the full Hille–Yosida theorem (though `HasOSGenerator` proves symmetry, positivity, and
      the exact spectral-gap lower bound on every vector in the generator domain).
    - Does NOT construct continuum 4D `SU(N)` Yang–Mills Schwinger functions or establish
      a physical mass gap `m > 0` for any lattice or continuum gauge theory.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge

open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness

namespace MathIR.YM.OSSpectralMeasureAndGenerator

-- ============================================================================
-- Helper Lemmas: Improper Exponential Integrals & Shifting `Ioi`
-- ============================================================================

section Helpers

lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) volume :=
  integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  simpa [mul_zero, Real.exp_zero, neg_neg, one_div] using h

lemma setIntegral_Ioi_add_left {f : ℝ → ℝ} (s : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), f (s + t) = ∫ u in Set.Ioi s, f u := by
  have h1 : (fun t : ℝ => (Set.Ioi s).indicator f (s + t)) =
      (Set.Ioi (0 : ℝ)).indicator (fun t => f (s + t)) := by
    ext t
    by_cases ht : 0 < t
    · have hst : s < s + t := by linarith
      simp [Set.indicator_of_mem, ht, hst]
    · have hst : ¬ (s < s + t) := by linarith
      simp [Set.indicator_of_notMem, ht, hst]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← h1]
  exact integral_add_left_eq_self (fun u => (Set.Ioi s).indicator f u) s

end Helpers

-- ============================================================================
-- 1. Laplace-Transform Resolvent `R_λ` & Mass-Gap Bound
-- ============================================================================

section OSResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Laplace-transform resolvent `R_λ ψ := ∫_{t > 0} exp(-λ t) • T(t) ψ dt` of an
    Osterwalder–Schrader semigroup `S : OSSemigroup H`. -/
noncomputable def osResolvent (S : OSSemigroup H) (lam : ℝ) (ψ : H) : H :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S.T t ψ

/-- General Bochner integrability of `t ↦ exp(-lam * t) • T(t) ψ` on `(0, ∞)` under an
    exponential decay bound `‖T(t) ψ‖ ≤ exp(-m * t) * ‖ψ‖` and `0 < lam + m`. -/
theorem osResolvent_integrable_of_exp_decay (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {m lam : ℝ} (hlam : 0 < lam + m) {ψ : H}
    (hDecay : ∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S.T t ψ) (Set.Ioi 0) volume := by
  have hcont_Ioi : ContinuousOn (fun t : ℝ => Real.exp (-lam * t) • S.T t ψ) (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.exp (-lam * t)) (Set.Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h2 : ContinuousOn (fun t : ℝ => S.T t ψ) (Set.Ioi 0) :=
      (hCont ψ).mono Set.Ioi_subset_Ici_self
    exact h1.smul h2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.exp (-lam * t) • S.T t ψ)
      (volume.restrict (Set.Ioi 0)) :=
    hcont_Ioi.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(lam + m) * t) * ‖ψ‖) (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi hlam).mul_const ‖ψ‖
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖Real.exp (-lam * t) • S.T t ψ‖ ≤ Real.exp (-(lam + m) * t) * ‖ψ‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-lam * t) * ‖S.T t ψ‖
          ≤ Real.exp (-lam * t) * (Real.exp (-m * t) * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (hDecay t ht0) (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-lam * t) * Real.exp (-m * t)) * ‖ψ‖ := by ring
      _ = Real.exp (-(lam + m) * t) * ‖ψ‖ := by
            rw [← Real.exp_add]
            congr 2
            ring
  exact hdom.mono' hmeas hbound

/-- Bochner integrability of the Laplace-transform resolvent integrand for all `lam > 0`. -/
theorem osResolvent_integrable (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (ψ : H) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) • S.T t ψ) (Set.Ioi 0) volume := by
  refine osResolvent_integrable_of_exp_decay S hCont (m := 0) (by linarith) ?_
  intro t ht
  simpa using S.T_contraction t ht ψ

/-- **Resolvent-to-Mass-Gap Bound (`osResolvent_norm_le_of_mass_gap`):**
    If `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`, then for ALL `lam > -m`
    (in particular `lam = 0` when `m > 0`), `‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖`. -/
theorem osResolvent_norm_le_of_mass_gap [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {m lam : ℝ} (hlam : -m < lam) {ψ : H}
    (hDecay : ∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) :
    ‖osResolvent S lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖ := by
  have hpos : 0 < lam + m := by linarith
  have hint := osResolvent_integrable_of_exp_decay S hCont hpos hDecay
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(lam + m) * t) * ‖ψ‖) (Set.Ioi 0) volume :=
    (integrableOn_exp_neg_mul_Ioi hpos).mul_const ‖ψ‖
  have hle : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      ‖Real.exp (-lam * t) • S.T t ψ‖ ≤ Real.exp (-(lam + m) * t) * ‖ψ‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-lam * t) * ‖S.T t ψ‖
          ≤ Real.exp (-lam * t) * (Real.exp (-m * t) * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (hDecay t (le_of_lt ht)) (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (-lam * t) * Real.exp (-m * t)) * ‖ψ‖ := by ring
      _ = Real.exp (-(lam + m) * t) * ‖ψ‖ := by
            rw [← Real.exp_add]; congr 2; ring
  calc
    ‖osResolvent S lam ψ‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Real.exp (-lam * t) • S.T t ψ‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam + m) * t) * ‖ψ‖ :=
          integral_mono_ae hint.norm hdom hle
    _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam + m) * t)) * ‖ψ‖ :=
          integral_mul_const _ _
    _ = (lam + m)⁻¹ * ‖ψ‖ := by rw [integral_exp_neg_mul_Ioi hpos]
    _ = (1 / (lam + m)) * ‖ψ‖ := by rw [one_div]

/-- Standard resolvent norm bound `‖osResolvent S lam ψ‖ ≤ (1 / lam) * ‖ψ‖` for all `lam > 0`. -/
theorem osResolvent_norm_le [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (ψ : H) :
    ‖osResolvent S lam ψ‖ ≤ (1 / lam) * ‖ψ‖ := by
  have h := osResolvent_norm_le_of_mass_gap S hCont (m := 0) (by linarith) (ψ := ψ)
    (fun t ht => by simpa using S.T_contraction t ht ψ)
  simpa using h

/-- Additivity of `osResolvent S lam` in `ψ` for `lam > 0`. -/
theorem osResolvent_add [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (ψ φ : H) :
    osResolvent S lam (ψ + φ) = osResolvent S lam ψ + osResolvent S lam φ := by
  unfold osResolvent
  have hfun : (fun t : ℝ => Real.exp (-lam * t) • S.T t (ψ + φ)) =
      (fun t : ℝ => Real.exp (-lam * t) • S.T t ψ + Real.exp (-lam * t) • S.T t φ) := by
    ext t
    rw [map_add, smul_add]
  rw [hfun, integral_add (osResolvent_integrable S hCont hlam ψ)
    (osResolvent_integrable S hCont hlam φ)]

/-- Scalar homogeneity of `osResolvent S lam` in `ψ`. -/
theorem osResolvent_smul (S : OSSemigroup H)
    {lam : ℝ} (c : ℝ) (ψ : H) :
    osResolvent S lam (c • ψ) = c • osResolvent S lam ψ := by
  unfold osResolvent
  have hfun : (fun t : ℝ => Real.exp (-lam * t) • S.T t (c • ψ)) =
      (fun t : ℝ => c • (Real.exp (-lam * t) • S.T t ψ)) := by
    ext t
    rw [map_smul, smul_comm]
  rw [hfun, integral_smul]

/-- The Laplace-transform resolvent as a bounded linear operator `H →L[ℝ] H`. -/
noncomputable def osResolventCLM [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := osResolvent S lam
      map_add' := osResolvent_add S hCont hlam
      map_smul' := fun c ψ => by simpa using osResolvent_smul S c ψ }
    (1 / lam)
    (osResolvent_norm_le S hCont hlam)

@[simp]
lemma osResolventCLM_apply [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (ψ : H) :
    osResolventCLM S hCont hlam ψ = osResolvent S lam ψ :=
  rfl

/-- Operator-norm bound `‖osResolventCLM S hCont hlam‖ ≤ 1 / lam`. -/
theorem osResolventCLM_norm_le [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) :
    ‖osResolventCLM S hCont hlam‖ ≤ 1 / lam :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Scalar inner product of a vector with the resolvent as a real integral. -/
lemma inner_osResolvent_right [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (φ ψ : H) :
    ⟪φ, osResolvent S lam ψ⟫ =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * ⟪φ, S.T t ψ⟫ := by
  unfold osResolvent
  have h := (innerSL ℝ φ).integral_comp_comm (osResolvent_integrable S hCont hlam ψ)
  change ((innerSL ℝ φ) (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) • S.T t ψ)) = _
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [innerSL_apply_apply]

/-- **Self-Adjointness of the Resolvent (`osResolvent_selfAdjoint`):**
    `⟪osResolvent S lam ψ, φ⟫ = ⟪ψ, osResolvent S lam φ⟫` for all `lam > 0`. -/
theorem osResolvent_selfAdjoint [CompleteSpace H] (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam : ℝ} (hlam : 0 < lam) (ψ φ : H) :
    ⟪osResolvent S lam ψ, φ⟫ = ⟪ψ, osResolvent S lam φ⟫ := by
  rw [real_inner_comm, inner_osResolvent_right S hCont hlam φ ψ,
    inner_osResolvent_right S hCont hlam ψ φ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [real_inner_comm (S.T t ψ) φ, S.T_selfAdjoint t (le_of_lt ht)]

end OSResolvent

-- ============================================================================
-- 2. First Resolvent Identity
-- ============================================================================

section FirstResolventIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Elementary FTC evaluation:
    `(mu - lam) * ∫ s in Ioo 0 u, exp((mu - lam) * s) = exp((mu - lam) * u) - 1` for `u > 0`. -/
lemma mul_integral_Ioo_exp (lam mu : ℝ) {u : ℝ} (hu : 0 < u) :
    (mu - lam) * (∫ s in Set.Ioo (0 : ℝ) u, Real.exp ((mu - lam) * s)) =
      Real.exp ((mu - lam) * u) - 1 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hu),
    ← intervalIntegral.integral_const_mul]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ => Real.exp ((mu - lam) * x))
        ((mu - lam) * Real.exp ((mu - lam) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => (mu - lam) * x) (mu - lam) s := by
      simpa using (hasDerivAt_id s).const_mul (mu - lam)
    simpa [mul_comm] using h1.exp
  have hint : IntervalIntegrable (fun s : ℝ => (mu - lam) * Real.exp ((mu - lam) * s))
      volume 0 u :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- **First Resolvent Identity (`osResolvent_first_identity`):**
    For all `0 < lam`, `0 < mu`, and `ψ : H`,
    `(mu - lam) • R_λ (R_μ ψ) = R_λ ψ - R_μ ψ`. -/
theorem osResolvent_first_identity (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ψ : H) :
    (mu - lam) • osResolvent S lam (osResolvent S mu ψ) =
      osResolvent S lam ψ - osResolvent S mu ψ := by
  apply ext_inner_left ℝ
  intro φ
  rw [real_inner_smul_right, inner_sub_right,
    inner_osResolvent_right S hCont hlam φ (osResolvent S mu ψ),
    inner_osResolvent_right S hCont hlam φ ψ,
    inner_osResolvent_right S hCont hmu φ ψ]
  -- Define the triangular kernel `g (s, u)` on `Ioi 0 × Ioi 0`.
  let ν0 : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let fBase : ℝ × ℝ → ℝ :=
    fun p => Real.exp (-lam * p.1) * Real.exp (-mu * (p.2 - p.1)) * ⟪φ, S.T p.2 ψ⟫
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let g : ℝ × ℝ → ℝ := U.indicator fBase
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_fst continuous_snd).measurableSet
  -- Step 1: Express `⟪φ, R_λ (R_μ ψ)⟫` as the iterated integral `∫ s, ∫ u, g (s, u) ∂ν0 ∂ν0`.
  have hLHS_eq :
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-lam * s) * ⟪φ, S.T s (osResolvent S mu ψ)⟫) =
        ∫ s, (∫ u, g (s, u) ∂ν0) ∂ν0 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [← S.T_selfAdjoint s hs0, inner_osResolvent_right S hCont hmu (S.T s φ) ψ,
      ← integral_const_mul]
    have hinner :
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * s) * (Real.exp (-mu * t) * ⟪S.T s φ, S.T t ψ⟫)) =
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-lam * s) * Real.exp (-mu * ((s + t) - s)) * ⟪φ, S.T (s + t) ψ⟫ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [S.T_selfAdjoint s hs0, ← S.T_add_apply hs0 ht0]
      simp [add_sub_cancel_left, mul_assoc]
    rw [hinner, setIntegral_Ioi_add_left (f := fun u =>
      Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * ⟪φ, S.T u ψ⟫) s]
    have hsub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (le_of_lt hs)
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    by_cases hsu : s < u
    · simp [g, U, fBase, Set.indicator_of_mem, hsu]
    · simp [g, U, Set.indicator_of_notMem, hsu]
  -- Step 2: Prove `Integrable g (ν0.prod ν0)` via Tonelli (`integrable_prod_iff`).
  have hfBase_cont : ContinuousOn fBase (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-lam * p.1))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-mu * (p.2 - p.1)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst))).continuousOn
    have h3 : ContinuousOn (fun p : ℝ × ℝ => ⟪φ, S.T p.2 ψ⟫)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      have hc : ContinuousOn (fun u : ℝ => ⟪φ, S.T u ψ⟫) (Set.Ioi (0 : ℝ)) :=
        continuousOn_const.inner ((hCont ψ).mono Set.Ioi_subset_Ici_self)
      exact hc.comp continuousOn_snd (fun p hp => hp.2)
    exact (h1.mul h2).mul h3
  have hg_meas : AEStronglyMeasurable g (ν0.prod ν0) := by
    have hprod_eq : ν0.prod ν0 = (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
    rw [hprod_eq]
    exact (hfBase_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)).indicator hU_meas
  have hdom_int_of : ∀ s : ℝ, Integrable
      ((Set.Ioi s).indicator (fun u => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖))) ν0 := by
    intro s
    have hfun : (fun u : ℝ => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖)) =
        (fun u : ℝ => (Real.exp ((mu - lam) * s) * (‖φ‖ * ‖ψ‖)) * Real.exp (-mu * u)) := by
      ext u
      have hexp : Real.exp (-lam * s) * Real.exp (-mu * (u - s)) =
          Real.exp ((mu - lam) * s) * Real.exp (-mu * u) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hIoi_s : IntegrableOn
        (fun u : ℝ => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖))
        (Set.Ioi s) volume := by
      rw [hfun]
      exact (integrableOn_exp_mul_Ioi (a := -mu) (by linarith) s).const_mul _
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hIoi_s).mono_measure Measure.restrict_le_self
  have hslice_int : ∀ s : ℝ, 0 < s → Integrable (fun u => g (s, u)) ν0 := by
    intro s hs
    have hmeas_s : AEStronglyMeasurable (fun u => g (s, u)) ν0 := by
      have hc : ContinuousOn (fun u => fBase (s, u)) (Set.Ioi (0 : ℝ)) :=
        hfBase_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hs, hu⟩)
      have hmeas_base : AEStronglyMeasurable (fun u => fBase (s, u)) ν0 :=
        hc.aestronglyMeasurable measurableSet_Ioi
      have hfun : (fun u => g (s, u)) = (Set.Ioi s).indicator (fun u => fBase (s, u)) := by
        ext u
        by_cases hsu : s < u <;> simp [g, U, Set.indicator, hsu]
      rw [hfun]
      exact hmeas_base.indicator measurableSet_Ioi
    refine (hdom_int_of s).mono' hmeas_s ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    by_cases hsu : s < u
    · simp only [g, U, Set.indicator_of_mem, Set.mem_setOf_eq, Set.mem_Ioi, hsu, fBase]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have hcs : |⟪φ, S.T u ψ⟫| ≤ ‖φ‖ * ‖ψ‖ := by
        calc
          |⟪φ, S.T u ψ⟫| ≤ ‖φ‖ * ‖S.T u ψ‖ := abs_real_inner_le_norm φ (S.T u ψ)
          _ ≤ ‖φ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left (S.T_contraction u (le_of_lt hu) ψ) (norm_nonneg φ)
      exact mul_le_mul_of_nonneg_left hcs (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
    · simp [g, U, Set.indicator_of_notMem, hsu]
  have hg_int : Integrable g (ν0.prod ν0) := by
    rw [integrable_prod_iff hg_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hslice_int s hs
    · have hbound_dom : Integrable (fun s : ℝ => Real.exp (-lam * s) * (mu⁻¹ * (‖φ‖ * ‖ψ‖))) ν0 :=
        (integrableOn_exp_neg_mul_Ioi hlam).mul_const _
      have hmeas_norm : AEStronglyMeasurable (fun s => ∫ u, ‖g (s, u)‖ ∂ν0) ν0 :=
        hg_meas.norm.integral_prod_right'
      refine hbound_dom.mono' hmeas_norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => norm_nonneg _)]
      let dom : ℝ → ℝ := (Set.Ioi s).indicator
        (fun u => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖))
      have hle_u : ∀ᵐ u ∂ν0, ‖g (s, u)‖ ≤ dom u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        by_cases hsu : s < u
        · simp only [g, U, dom, Set.indicator_of_mem, Set.mem_setOf_eq, Set.mem_Ioi, hsu, fBase]
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hcs : |⟪φ, S.T u ψ⟫| ≤ ‖φ‖ * ‖ψ‖ :=
            le_trans (abs_real_inner_le_norm _ _)
              (mul_le_mul_of_nonneg_left (S.T_contraction u (le_of_lt hu) ψ) (norm_nonneg φ))
          exact mul_le_mul_of_nonneg_left hcs (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
        · simp [g, U, dom, Set.indicator_of_notMem, hsu]
      have hdom_val : ∫ u, dom u ∂ν0 = Real.exp (-lam * s) * (mu⁻¹ * (‖φ‖ * ‖ψ‖)) := by
        have hsub : Set.Ioi s ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (le_of_lt hs)
        change ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi s).indicator
          (fun u => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖)) u = _
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub,
          ← setIntegral_Ioi_add_left (f := fun u => Real.exp (-lam * s) * Real.exp (-mu * (u - s)) * (‖φ‖ * ‖ψ‖)) s]
        have hfun : (fun t : ℝ => Real.exp (-lam * s) * Real.exp (-mu * ((s + t) - s)) * (‖φ‖ * ‖ψ‖)) =
            (fun t : ℝ => (Real.exp (-lam * s) * (‖φ‖ * ‖ψ‖)) * Real.exp (-mu * t)) := by
          ext t; simp [add_sub_cancel_left]; ring
        rw [hfun, integral_const_mul, integral_exp_neg_mul_Ioi hmu]
        ring
      calc
        ∫ u, ‖g (s, u)‖ ∂ν0 ≤ ∫ u, dom u ∂ν0 := integral_mono_ae (hslice_int s hs).norm (hdom_int_of s) hle_u
        _ = Real.exp (-lam * s) * (mu⁻¹ * (‖φ‖ * ‖ψ‖)) := hdom_val
  -- Step 3: Swap integrals by Fubini and evaluate the inner `s`-integral via FTC!
  rw [hLHS_eq, integral_integral_swap (f := fun s u => g (s, u)) hg_int, ← integral_const_mul]
  have hint_lam : IntegrableOn (fun u : ℝ => Real.exp (-lam * u) * ⟪φ, S.T u ψ⟫) (Set.Ioi 0) volume := by
    have h := (innerSL ℝ φ).integrable_comp (osResolvent_integrable S hCont hlam ψ)
    exact h.congr (by
      filter_upwards with u
      simp [innerSL_apply_apply])
  have hint_mu : IntegrableOn (fun u : ℝ => Real.exp (-mu * u) * ⟪φ, S.T u ψ⟫) (Set.Ioi 0) volume := by
    have h := (innerSL ℝ φ).integrable_comp (osResolvent_integrable S hCont hmu ψ)
    exact h.congr (by
      filter_upwards with u
      simp [innerSL_apply_apply])
  rw [← integral_sub hint_lam hint_mu]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hinner_u :
      (∫ s, g (s, u) ∂ν0) =
        (∫ s in Set.Ioo (0 : ℝ) u, Real.exp ((mu - lam) * s)) *
          (Real.exp (-mu * u) * ⟪φ, S.T u ψ⟫) := by
    have hsub : Set.Ioo (0 : ℝ) u ⊆ Set.Ioi (0 : ℝ) := fun s hs => hs.1
    rw [← integral_mul_const, ← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    by_cases hsu : s < u
    · have hmem : s ∈ Set.Ioo (0 : ℝ) u := ⟨hs, hsu⟩
      simp only [g, U, fBase, Set.indicator_of_mem, Set.mem_setOf_eq, hsu, hmem]
      have hexp : Real.exp (-lam * s) * Real.exp (-mu * (u - s)) =
          Real.exp ((mu - lam) * s) * Real.exp (-mu * u) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    · have hnot : s ∉ Set.Ioo (0 : ℝ) u := fun h => hsu h.2
      simp [g, U, Set.indicator_of_notMem, hsu, hnot]
  rw [hinner_u, ← mul_assoc, mul_integral_Ioo_exp lam mu hu]
  have hexp_mul : (Real.exp ((mu - lam) * u) - 1) * Real.exp (-mu * u) =
      Real.exp (-lam * u) - Real.exp (-mu * u) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    ring
  calc
    (Real.exp ((mu - lam) * u) - 1) * (Real.exp (-mu * u) * ⟪φ, S.T u ψ⟫)
        = ((Real.exp ((mu - lam) * u) - 1) * Real.exp (-mu * u)) * ⟪φ, S.T u ψ⟫ := by ring
    _ = (Real.exp (-lam * u) - Real.exp (-mu * u)) * ⟪φ, S.T u ψ⟫ := by rw [hexp_mul]
    _ = Real.exp (-lam * u) * ⟪φ, S.T u ψ⟫ - Real.exp (-mu * u) * ⟪φ, S.T u ψ⟫ := by ring

end FirstResolventIdentity

-- ============================================================================
-- 3. Infinitesimal Hamiltonian Generator `H_gen` — Symmetry, Positivity, Gap
-- ============================================================================

section OSGenerator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Infinitesimal generator relation `H_gen ψ = v` for an Osterwalder–Schrader semigroup
    `S : OSSemigroup H`: `lim_{t → 0⁺} t⁻¹ • (ψ - T(t) ψ) = v`. -/
def HasOSGenerator (S : OSSemigroup H) (ψ v : H) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (ψ - S.T t ψ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds v)

/-- Uniqueness of the infinitesimal generator value `H_gen ψ`. -/
theorem HasOSGenerator.unique {S : OSSemigroup H} {ψ v₁ v₂ : H}
    (h₁ : HasOSGenerator S ψ v₁) (h₂ : HasOSGenerator S ψ v₂) :
    v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `H_gen 0 = 0`. -/
theorem HasOSGenerator.zero (S : OSSemigroup H) :
    HasOSGenerator S 0 0 := by
  unfold HasOSGenerator
  have hfun : (fun t : ℝ => t⁻¹ • ((0 : H) - S.T t 0)) = fun _ => (0 : H) := by
    ext t
    simp
  rw [hfun]
  exact tendsto_const_nhds

/-- Linearity (additivity) of `HasOSGenerator`. -/
theorem HasOSGenerator.add {S : OSSemigroup H} {ψ₁ ψ₂ v₁ v₂ : H}
    (h₁ : HasOSGenerator S ψ₁ v₁) (h₂ : HasOSGenerator S ψ₂ v₂) :
    HasOSGenerator S (ψ₁ + ψ₂) (v₁ + v₂) := by
  unfold HasOSGenerator at *
  have hfun : (fun t : ℝ => t⁻¹ • ((ψ₁ + ψ₂) - S.T t (ψ₁ + ψ₂))) =
      (fun t : ℝ => t⁻¹ • (ψ₁ - S.T t ψ₁) + t⁻¹ • (ψ₂ - S.T t ψ₂)) := by
    ext t
    rw [map_add, ← smul_add]
    congr 1
    abel
  rw [hfun]
  exact h₁.add h₂

/-- Linearity (scalar multiplication) of `HasOSGenerator`. -/
theorem HasOSGenerator.smul {S : OSSemigroup H} {ψ v : H} (c : ℝ)
    (h : HasOSGenerator S ψ v) :
    HasOSGenerator S (c • ψ) (c • v) := by
  unfold HasOSGenerator at *
  have hfun : (fun t : ℝ => t⁻¹ • (c • ψ - S.T t (c • ψ))) =
      (fun t : ℝ => c • (t⁻¹ • (ψ - S.T t ψ))) := by
    ext t
    rw [map_smul, ← smul_sub, smul_comm]
  rw [hfun]
  exact h.const_smul c

/-- **Symmetry of the Hamiltonian Generator (`osGenerator_symm`):**
    If `H_gen ψ = v` and `H_gen φ = w`, then `⟪v, φ⟫ = ⟪ψ, w⟫`. -/
theorem osGenerator_symm {S : OSSemigroup H} {ψ v φ w : H}
    (hψ : HasOSGenerator S ψ v) (hφ : HasOSGenerator S φ w) :
    ⟪v, φ⟫ = ⟪ψ, w⟫ := by
  have h1 : Tendsto (fun t : ℝ => ⟪t⁻¹ • (ψ - S.T t ψ), φ⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪v, φ⟫) :=
    hψ.inner tendsto_const_nhds
  have h2 : Tendsto (fun t : ℝ => ⟪ψ, t⁻¹ • (φ - S.T t φ)⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪ψ, w⟫) :=
    tendsto_const_nhds.inner hφ
  have heq : (fun t : ℝ => ⟪t⁻¹ • (ψ - S.T t ψ), φ⟫) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ => ⟪ψ, t⁻¹ • (φ - S.T t φ)⟫) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      S.T_selfAdjoint t ht0]
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- **Positivity of the Hamiltonian Generator (`osGenerator_nonneg`):**
    If `H_gen ψ = v`, then `0 ≤ ⟪ψ, v⟫` (positive Hamiltonian `H ≥ 0`). -/
theorem osGenerator_nonneg {S : OSSemigroup H} {ψ v : H}
    (hψ : HasOSGenerator S ψ v) :
    0 ≤ ⟪ψ, v⟫ := by
  have hlim : Tendsto (fun t : ℝ => ⟪ψ, t⁻¹ • (ψ - S.T t ψ)⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪ψ, v⟫) :=
    tendsto_const_nhds.inner hψ
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪ψ, S.T t ψ⟫ ≤ ‖ψ‖ ^ 2 := by
    calc
      ⟪ψ, S.T t ψ⟫ ≤ ‖ψ‖ * ‖S.T t ψ‖ := real_inner_le_norm ψ (S.T t ψ)
      _ ≤ ‖ψ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left (S.T_contraction t (le_of_lt ht_pos) ψ) (norm_nonneg ψ)
      _ = ‖ψ‖ ^ 2 := by ring
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht_pos)) (sub_nonneg.mpr hcs)

/-- Right-hand derivative limit `lim_{t → 0⁺} t⁻¹ * (1 - exp(-m * t)) = m`. -/
lemma tendsto_one_sub_exp_neg_mul_div (m : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (1 - Real.exp (-m * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds m) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - Real.exp (-m * t)) m 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -m * t) (-m) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-m)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-m * t)) (-m) 0 := by
      simpa using h1.exp
    simpa using h2.const_sub 1
  have hslope := hderiv.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [smul_eq_mul]

/-- **Exact Spectral Gap Lower Bound (`osGenerator_spectral_gap_lower_bound`):**
    If `H_gen ψ = v` and `∀ t ≥ 0, ‖S.T t ψ‖ ≤ exp(-m * t) * ‖ψ‖`, then
    `m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`. -/
theorem osGenerator_spectral_gap_lower_bound {S : OSSemigroup H} {m : ℝ} {ψ v : H}
    (hψ : HasOSGenerator S ψ v)
    (hDecay : ∀ t : ℝ, 0 ≤ t → ‖S.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) :
    m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫ := by
  have hlim_rhs : Tendsto (fun t : ℝ => ⟪ψ, t⁻¹ • (ψ - S.T t ψ)⟫)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⟪ψ, v⟫) :=
    tendsto_const_nhds.inner hψ
  have hlim_lhs : Tendsto (fun t : ℝ => (t⁻¹ * (1 - Real.exp (-m * t))) * ‖ψ‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m * ‖ψ‖ ^ 2)) :=
    (tendsto_one_sub_exp_neg_mul_div m).mul_const (‖ψ‖ ^ 2)
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : 0 < t := ht
  rw [real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪ψ, S.T t ψ⟫ ≤ Real.exp (-m * t) * ‖ψ‖ ^ 2 := by
    calc
      ⟪ψ, S.T t ψ⟫ ≤ ‖ψ‖ * ‖S.T t ψ‖ := real_inner_le_norm ψ (S.T t ψ)
      _ ≤ ‖ψ‖ * (Real.exp (-m * t) * ‖ψ‖) :=
            mul_le_mul_of_nonneg_left (hDecay t (le_of_lt ht_pos)) (norm_nonneg ψ)
      _ = Real.exp (-m * t) * ‖ψ‖ ^ 2 := by ring
  have hsub : (1 - Real.exp (-m * t)) * ‖ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫ := by
    linarith
  calc
    t⁻¹ * (1 - Real.exp (-m * t)) * ‖ψ‖ ^ 2
        = t⁻¹ * ((1 - Real.exp (-m * t)) * ‖ψ‖ ^ 2) := by ring
    _ ≤ t⁻¹ * (‖ψ‖ ^ 2 - ⟪ψ, S.T t ψ⟫) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (le_of_lt ht_pos))

/-- **Spectral Gap on `Ω⊥` (`osGenerator_spectral_gap_vacOrtho`):**
    If `‖T(t) φ‖ ≤ exp(-m * t) * ‖φ‖` for all `t ≥ 0` and `φ ∈ vacOrtho Ω`, then
    for every `ψ ∈ vacOrtho Ω` with `HasOSGenerator S ψ v`, `m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`. -/
theorem osGenerator_spectral_gap_vacOrtho {S : OSSemigroup H} {Ω : H} {m : ℝ} {ψ v : H}
    (hGap : ∀ t : ℝ, 0 ≤ t → ∀ φ ∈ vacOrtho Ω, ‖S.T t φ‖ ≤ Real.exp (-m * t) * ‖φ‖)
    (hψ_mem : ψ ∈ vacOrtho Ω) (hψ : HasOSGenerator S ψ v) :
    m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫ :=
  osGenerator_spectral_gap_lower_bound hψ (fun t ht => hGap t ht ψ hψ_mem)

end OSGenerator

-- ============================================================================
-- 4. Stieltjes Spectral-Measure Resolvent Coupling
-- ============================================================================

section StieltjesCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Stieltjes Spectral-Measure Resolvent Coupling (`laplace_to_stieltjes_resolvent`):**
    If `ν : Measure ℝ` is a finite Borel measure supported on `[0, ∞)` and
    `∀ t ≥ 0, ⟪ψ, S.T t ψ⟫ = laplaceCorr ν t`, then for every `lam > 0`,
    `⟪ψ, osResolvent S lam ψ⟫ = ∫ E, (lam + E)⁻¹ ∂ν`. -/
theorem laplace_to_stieltjes_resolvent (S : OSSemigroup H)
    (hCont : ∀ ψ : H, ContinuousOn (fun t => S.T t ψ) (Set.Ici 0))
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {ψ : H} (hRep : ∀ t : ℝ, 0 ≤ t → ⟪ψ, S.T t ψ⟫ = laplaceCorr ν t)
    {lam : ℝ} (hlam : 0 < lam) :
    ⟪ψ, osResolvent S lam ψ⟫ = ∫ E, (lam + E)⁻¹ ∂ν := by
  rw [inner_osResolvent_right S hCont hlam ψ ψ]
  let ν0 : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (-(lam + p.2) * p.1)
  -- Step 1: Rewrite the LHS as the iterated integral `∫ t, ∫ E, F (t, E) ∂ν ∂ν0`.
  have hLHS : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * ⟪ψ, S.T t ψ⟫) =
      ∫ t, (∫ E, F (t, E) ∂ν) ∂ν0 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hRep t (le_of_lt ht)]
    unfold laplaceCorr
    rw [← integral_const_mul]
    congr 1
    ext E
    dsimp [F]
    rw [← Real.exp_add]
    congr 1
    ring
  -- Step 2: Prove `Integrable F (ν0.prod ν)` via Tonelli (`integrable_prod_iff`).
  have hF_meas : AEStronglyMeasurable F (ν0.prod ν) := by
    have hcont : Continuous F :=
      Real.continuous_exp.comp ((continuous_const.add continuous_snd).neg.mul continuous_fst)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable F (ν0.prod ν) := by
    rw [integrable_prod_iff hF_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hmeas_t : AEStronglyMeasurable (fun E : ℝ => F (t, E)) ν :=
        (Real.continuous_exp.comp
          ((continuous_const.add continuous_id).neg.mul continuous_const)).aestronglyMeasurable
      refine (integrable_const (Real.exp (-lam * t))).mono' hmeas_t ?_
      filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
      have ht0 : 0 < t := ht
      dsimp [F]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · have hdom : Integrable (fun t : ℝ => Real.exp (-lam * t) * (ν Set.univ).toReal) ν0 :=
        (integrableOn_exp_neg_mul_Ioi hlam).mul_const _
      have hmeas_norm : AEStronglyMeasurable (fun t : ℝ => ∫ E, ‖F (t, E)‖ ∂ν) ν0 :=
        hF_meas.norm.integral_prod_right'
      refine hdom.mono' hmeas_norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun E => norm_nonneg _)]
      have hle_E : ∀ᵐ E ∂ν, ‖F (t, E)‖ ≤ Real.exp (-lam * t) := by
        filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
        dsimp [F]
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hint_t : Integrable (fun E : ℝ => ‖F (t, E)‖) ν := by
        have hmeas_t : AEStronglyMeasurable (fun E : ℝ => F (t, E)) ν :=
          (Real.continuous_exp.comp
            ((continuous_const.add continuous_id).neg.mul continuous_const)).aestronglyMeasurable
        exact ((integrable_const (Real.exp (-lam * t))).mono' hmeas_t hle_E).norm
      calc
        ∫ E, ‖F (t, E)‖ ∂ν ≤ ∫ _E, Real.exp (-lam * t) ∂ν :=
          integral_mono_ae hint_t (integrable_const _) hle_E
        _ = Real.exp (-lam * t) * (ν Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, Measure.real_def, mul_comm]
  -- Step 3: Swap integrals by Fubini and evaluate `∫ t in Ioi 0, exp(-(lam + E) * t) = (lam + E)⁻¹`.
  rw [hLHS, integral_integral_swap (f := fun t E => F (t, E)) hF_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_support_nonneg hsupp] with E hE
  exact integral_exp_neg_mul_Ioi (by linarith : 0 < lam + E)

end StieltjesCoupling

end MathIR.YM.OSSpectralMeasureAndGenerator
