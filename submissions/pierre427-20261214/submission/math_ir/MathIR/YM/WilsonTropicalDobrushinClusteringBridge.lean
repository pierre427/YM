/-
  MathIR/YM/WilsonTropicalDobrushinClusteringBridge.lean
  ------------------------------------------------------
  Direct 4D SU(2) Wilson Single-Link Boltzmann Perturbation, Explicit
  Volume-Uniform Dobrushin Uniqueness Window, Finite-Range Exponential Spatial
  Clustering, and OS Transfer-Operator Spectral Gap (`leanprover/lean4:v4.32.0`,
  zero `sorry`, zero `axiom`, standard Lean axioms only).

  Mathematical scope (`scope: "exploratory_research"` — Constructive 4D SU(2)
  Yang–Mills, Category C quantitative volume-uniform estimates):
    Derives quantitative, volume-uniform mixing and clustering constants
    directly from the 4D SU(2) Wilson lattice gauge action
      `S_W(U) = (β / 2) ∑_{p ⊂ Λ} ReTr(U_p) = β ∑_{p ⊂ Λ} halfTr(U_p)`
    with `halfTr(U_p) ∈ [-1, 1]`, without synthetic `Q8` or independent-staple
    substitutions:

    1. **Exact Single-Link Conditional Boltzmann Perturbation & TV Bound:**
       For ANY probability measure `μ₀` (e.g. normalized Haar measure on
       `S³ ≅ SU(2)`) and any two bounded measurable potentials `V₁, V₂` with
       `∀ u, |V₁ u - V₂ u| ≤ Δ` (`0 ≤ Δ`):
       - `gibbsDensity_ratio_bounds`: exact pointwise Radon–Nikodym ratio
         `exp (-2 * Δ) ≤ ρ₁ u / ρ₂ u ≤ exp (2 * Δ)`.
       - `wilson_single_link_expect_osc_bound`: for any bounded observable
         `a ≤ f u ≤ b`,
         `|E_{V₁}[f] - E_{V₂}[f]| ≤ (b - a) * (1 - exp (-2 * Δ))`.
       - `wilson_single_link_tv_bound`: for any bounded observable `|f u| ≤ M`,
         `|E_{V₁}[f] - E_{V₂}[f]| ≤ 2 * M * (1 - exp (-2 * Δ))`, and the
         total-variation distance `(1 / 2) * ∫ |ρ₁ - ρ₂| ∂μ₀` is bounded by
         `1 - exp (-2 * Δ) ≤ 2 * Δ`.

    2. **Exact 4D Hypercubic Link–Plaquette Combinatorics & Wilson Action:**
       - `hypercubic4d_neighbor_injective` & `hypercubic4d_neighbor_ne_self`:
         On `ℤ⁴`, every oriented link `(x, μ)` lies in `6` plaquettes, each
         containing `3` other links, and all `6 × 3 = 18` neighboring links are
         pairwise distinct and distinct from `(x, μ)`. Consequently, modifying a
         single neighboring link `ℓ'` perturbs at most `1` plaquette term in the
         single-link conditional Wilson potential `V_{β,ℓ}`.
       - `wilson_single_link_neighbor_potential_diff`: changing a single
         plaquette staple perturbs the single-link Wilson potential by at most
         `2 * |β|`, yielding the explicit Dobrushin interaction entry
         `wilsonSingleLinkDobrushin β := 1 - exp (-4 * |β|)`.

    3. **Explicit Volume-Uniform 4D Wilson Dobrushin Uniqueness Window:**
       - `wilson4DDobrushinRowSum β := 18 * (1 - exp (-4 * |β|))`.
       - `wilson4DDobrushinThreshold := Real.log (18 / 17) / 4 > 1 / 72 > 0`.
       - `wilson_4d_dobrushin_window`: for every `|β| < wilson4DDobrushinThreshold`
         (and in particular `|β| ≤ 1 / 72`), `0 ≤ wilson4DDobrushinRowSum β < 1`
         and every finite-volume 4D Wilson Dobrushin matrix `A : Matrix (Fin N) (Fin N) ℝ`
         has row sums `≤ wilson4DDobrushinRowSum β < 1`, **uniformly in lattice
         volume `N = |Λ|`**.
       - `wilson4DLatticeMass β := -Real.log (wilson4DDobrushinRowSum β) > 0`
         for `0 < |β| < wilson4DDobrushinThreshold`.

    4. **Finite-Range Graph Distance → Exponential Spatial Clustering → OS Mass Gap:**
       - `wilson_4d_neumann_exp_clustering`: plugs the derived 4D Wilson
         Dobrushin matrix (`R = 1` on the 4D link-plaquette adjacency graph)
         directly into `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate`,
         yielding the volume- and truncation-independent exponential decay
         `(∑ k < K, A ^ k) i j ≤ exp (-m_lat(β) * dist i j) / (1 - ρ_4D(β))`.
       - `wilson_4d_dobrushin_uniform_poincare_gap`: plugs into
         `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap`
         to yield a volume-uniform Poincaré constant and spectral gap.
       - `wilson_4d_dobrushin_os_mass_gap` &
         `wilson_4d_dobrushin_osHilbert_connected_decay`: plugs into
         `YMMasterSynthesis.vacOrtho_mass_gap_iff_correlator_exp_decay` and
         `osHilbert_correlator_decay_implies_connected_exp_decay` to certify an
         explicit excited-sector OS spectral gap `≥ m_lat(β) > 0` for any
         self-adjoint OS transfer operator whose temporal correlators obey the
         derived volume-uniform decay rate.

  Alignment note (2026-12-03): the single-link TV bound is proved for an abstract
  probability space `Ω` and abstract plaquette functions `halfTrPlaq : Fin 6 → Ω → ℝ`
  with values in `[-1, 1]`; the `ℤ⁴` neighbor geometry (`hypercubic4d_neighbor_*`) is
  proved separately, and the Dobrushin matrix `A` enters the clustering/gap theorems
  through the hypothesis `hA_le` on an abstract degree-`≤ 18` graph `adj`. The
  threshold `log (18 / 17) / 4` is the threshold of THIS entry bound
  (`1 - exp (-4 |β|)`), not the exact Dobrushin threshold of the Wilson specification
  (`WilsonUniformMixingAndRGBlocking` derives the sharper entry `tanh β` and window
  `18 tanh β < 1`, i.e. `β < artanh (1 / 18) ≈ 0.0556`). The OS gap theorems take the
  temporal-correlator decay `hClust` as a hypothesis for an abstract operator `T`.

  `what_it_does_not_establish`:
    - Does NOT formalize the Dobrushin comparison theorem converting the Neumann
      influence matrix `(∑ k < K, A ^ k) i j` into connected covariances
      `|Cov_{β,Λ}(F, G)|` of gauge-invariant observables on `(S³)^{|E|}`.
    - Does NOT construct the infinite-volume 4D `SU(2)` Wilson Gibbs measure or
      its concrete Osterwalder–Schrader transfer operator `T` from the lattice
      measure.
    - Does NOT extend beyond the strong-coupling Dobrushin uniqueness window
      `|β| < (1 / 4) * log (18 / 17) ≈ 0.01429` to intermediate or weak coupling
      (`β → ∞`), nor does it establish the continuum limit `a → 0` with
      `m_lat(β(a)) / a → M_phys > 0`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
      runtime code.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.YMMasterSynthesisBridge

open scoped BigOperators RealInnerProductSpace
open MeasureTheory
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.YMMasterSynthesis

namespace MathIR.YM.WilsonTropicalDobrushinClustering

-- ============================================================================
-- Section 1: Exact Single-Link Conditional Boltzmann Perturbation & TV Bound
-- ============================================================================

section SingleLinkBoltzmannPerturbation

variable {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]

/-- Normalized Gibbs density `ρ_V(u) = exp (-V u) / Z_V` with respect to `μ₀`. -/
noncomputable def gibbsDensity (V : Ω → ℝ) (u : Ω) : ℝ :=
  Real.exp (-V u) / gibbsZ μ₀ V

/-- Pointwise positivity of the Gibbs density for a bounded measurable potential. -/
lemma gibbsDensity_pos {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ₀)
    (hV_lo : ∀ u, m ≤ V u) (hV_hi : ∀ u, V u ≤ M) (u : Ω) :
    0 < gibbsDensity μ₀ V u :=
  div_pos (Real.exp_pos (-V u)) (gibbsZ_pos μ₀ hV_meas hV_lo hV_hi)

/-- Integrability of the normalized Gibbs density. -/
lemma integrable_gibbsDensity {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ₀)
    (hV_lo : ∀ u, m ≤ V u) (hV_hi : ∀ u, V u ≤ M) :
    Integrable (gibbsDensity μ₀ V) μ₀ :=
  (integrable_gibbsWeight μ₀ hV_meas hV_lo hV_hi).div_const (gibbsZ μ₀ V)

/-- Normalization of the Gibbs density: `∫ ρ_V ∂μ₀ = 1`. -/
lemma integral_gibbsDensity {V : Ω → ℝ} {m M : ℝ}
    (hV_meas : AEStronglyMeasurable V μ₀)
    (hV_lo : ∀ u, m ≤ V u) (hV_hi : ∀ u, V u ≤ M) :
    ∫ u, gibbsDensity μ₀ V u ∂μ₀ = 1 := by
  unfold gibbsDensity
  rw [integral_div]
  exact div_self (ne_of_gt (gibbsZ_pos μ₀ hV_meas hV_lo hV_hi))

omit [IsProbabilityMeasure μ₀] in
/-- Representation of `gibbsExpect` as an integral against `gibbsDensity`. -/
lemma gibbsExpect_eq_integral_density (V f : Ω → ℝ) :
    gibbsExpect μ₀ V f = ∫ u, f u * gibbsDensity μ₀ V u ∂μ₀ := by
  unfold gibbsExpect gibbsDensity
  have hrew : (fun u => f u * (Real.exp (-V u) / gibbsZ μ₀ V)) =
      fun u => (f u * Real.exp (-V u)) / gibbsZ μ₀ V := by
    funext u; ring
  rw [hrew, integral_div]

omit [MeasurableSpace Ω] in
/-- Pointwise Boltzmann weight comparison under `|V₁ u - V₂ u| ≤ Δ`. -/
lemma gibbsWeight_ratio_le {V₁ V₂ : Ω → ℝ} {Δ : ℝ}
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ) (u : Ω) :
    Real.exp (-Δ) * Real.exp (-V₂ u) ≤ Real.exp (-V₁ u) ∧
    Real.exp (-V₁ u) ≤ Real.exp Δ * Real.exp (-V₂ u) := by
  have h := abs_le.mp (hdiff u)
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Partition function comparison under `|V₁ u - V₂ u| ≤ Δ`. -/
lemma gibbsZ_ratio_le {V₁ V₂ : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ) :
    Real.exp (-Δ) * gibbsZ μ₀ V₂ ≤ gibbsZ μ₀ V₁ ∧
    gibbsZ μ₀ V₁ ≤ Real.exp Δ * gibbsZ μ₀ V₂ := by
  have h1 := integrable_gibbsWeight μ₀ hV₁_meas hV₁_lo hV₁_hi
  have h2 := integrable_gibbsWeight μ₀ hV₂_meas hV₂_lo hV₂_hi
  unfold gibbsZ
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (h2.const_mul (Real.exp (-Δ))) h1
      (fun u => (gibbsWeight_ratio_le hdiff u).1)
  · rw [← integral_const_mul]
    exact integral_mono h1 (h2.const_mul (Real.exp Δ))
      (fun u => (gibbsWeight_ratio_le hdiff u).2)

/-- **Exact Single-Link Conditional Gibbs Density Ratio Bound:**
    If `|V₁ u - V₂ u| ≤ Δ` everywhere, then for every `u : Ω`:
      `exp (-2 * Δ) ≤ ρ₁ u / ρ₂ u ≤ exp (2 * Δ)`. -/
theorem gibbsDensity_ratio_bounds {V₁ V₂ : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ) (u : Ω) :
    Real.exp (-2 * Δ) ≤ gibbsDensity μ₀ V₁ u / gibbsDensity μ₀ V₂ u ∧
    gibbsDensity μ₀ V₁ u / gibbsDensity μ₀ V₂ u ≤ Real.exp (2 * Δ) := by
  have hZ₁_pos : 0 < gibbsZ μ₀ V₁ := gibbsZ_pos μ₀ hV₁_meas hV₁_lo hV₁_hi
  have hZ₂_pos : 0 < gibbsZ μ₀ V₂ := gibbsZ_pos μ₀ hV₂_meas hV₂_lo hV₂_hi
  have hw := gibbsWeight_ratio_le hdiff u
  have hZ := gibbsZ_ratio_le μ₀ hV₁_meas hV₁_lo hV₁_hi hV₂_meas hV₂_lo hV₂_hi hdiff
  have hρ₂_pos : 0 < gibbsDensity μ₀ V₂ u := gibbsDensity_pos μ₀ hV₂_meas hV₂_lo hV₂_hi u
  have hratio : gibbsDensity μ₀ V₁ u / gibbsDensity μ₀ V₂ u =
      (Real.exp (-V₁ u) / Real.exp (-V₂ u)) * (gibbsZ μ₀ V₂ / gibbsZ μ₀ V₁) := by
    unfold gibbsDensity
    field_simp [ne_of_gt hZ₁_pos, ne_of_gt hZ₂_pos, ne_of_gt (Real.exp_pos (-V₂ u))]
  rw [hratio]
  have hw_lo : Real.exp (-Δ) ≤ Real.exp (-V₁ u) / Real.exp (-V₂ u) :=
    (le_div_iff₀ (Real.exp_pos (-V₂ u))).mpr hw.1
  have hw_hi : Real.exp (-V₁ u) / Real.exp (-V₂ u) ≤ Real.exp Δ :=
    (div_le_iff₀ (Real.exp_pos (-V₂ u))).mpr hw.2
  have hZ_lo : Real.exp (-Δ) ≤ gibbsZ μ₀ V₂ / gibbsZ μ₀ V₁ := by
    rw [le_div_iff₀ hZ₁_pos]
    have hmul := mul_le_mul_of_nonneg_left hZ.2 (le_of_lt (Real.exp_pos (-Δ)))
    have hcancel : Real.exp (-Δ) * (Real.exp Δ * gibbsZ μ₀ V₂) = gibbsZ μ₀ V₂ := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hZ_hi : gibbsZ μ₀ V₂ / gibbsZ μ₀ V₁ ≤ Real.exp Δ := by
    rw [div_le_iff₀ hZ₁_pos]
    have hmul := mul_le_mul_of_nonneg_left hZ.1 (le_of_lt (Real.exp_pos Δ))
    have hcancel : Real.exp Δ * (Real.exp (-Δ) * gibbsZ μ₀ V₂) = gibbsZ μ₀ V₂ := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  constructor
  · calc
      Real.exp (-2 * Δ) = Real.exp (-Δ) * Real.exp (-Δ) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ (Real.exp (-V₁ u) / Real.exp (-V₂ u)) * (gibbsZ μ₀ V₂ / gibbsZ μ₀ V₁) :=
        mul_le_mul hw_lo hZ_lo (le_of_lt (Real.exp_pos (-Δ)))
          (le_of_lt (div_pos (Real.exp_pos _) (Real.exp_pos _)))
  · calc
      (Real.exp (-V₁ u) / Real.exp (-V₂ u)) * (gibbsZ μ₀ V₂ / gibbsZ μ₀ V₁)
          ≤ Real.exp Δ * Real.exp Δ :=
        mul_le_mul hw_hi hZ_hi (le_of_lt (div_pos hZ₂_pos hZ₁_pos))
          (le_of_lt (Real.exp_pos Δ))
      _ = Real.exp (2 * Δ) := by rw [← Real.exp_add]; congr 1; ring

/-- Pointwise density difference upper bound:
    `ρ₁ u - ρ₂ u ≤ (1 - exp (-2 * Δ)) * ρ₁ u`. -/
lemma gibbsDensity_sub_le {V₁ V₂ : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ) (u : Ω) :
    gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u ≤
      (1 - Real.exp (-2 * Δ)) * gibbsDensity μ₀ V₁ u := by
  have hsym : ∀ x, |V₂ x - V₁ x| ≤ Δ := fun x => by rw [abs_sub_comm]; exact hdiff x
  have hlo := (gibbsDensity_ratio_bounds μ₀ hV₂_meas hV₂_lo hV₂_hi
    hV₁_meas hV₁_lo hV₁_hi hsym u).1
  have hρ₁_pos : 0 < gibbsDensity μ₀ V₁ u := gibbsDensity_pos μ₀ hV₁_meas hV₁_lo hV₁_hi u
  have hmul : Real.exp (-2 * Δ) * gibbsDensity μ₀ V₁ u ≤ gibbsDensity μ₀ V₂ u :=
    (le_div_iff₀ hρ₁_pos).mp hlo
  linarith

/-- One-sided expectation perturbation bound for observables in `[a, b]`. -/
lemma gibbsExpect_sub_le_of_Icc {V₁ V₂ f : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ a b : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hΔ : 0 ≤ Δ)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ)
    (hf_int : Integrable f μ₀)
    (hf_lo : ∀ u, a ≤ f u) (hf_hi : ∀ u, f u ≤ b) :
    gibbsExpect μ₀ V₁ f - gibbsExpect μ₀ V₂ f ≤ (b - a) * (1 - Real.exp (-2 * Δ)) := by
  have hρ₁_int : Integrable (gibbsDensity μ₀ V₁) μ₀ :=
    integrable_gibbsDensity μ₀ hV₁_meas hV₁_lo hV₁_hi
  have hρ₂_int : Integrable (gibbsDensity μ₀ V₂) μ₀ :=
    integrable_gibbsDensity μ₀ hV₂_meas hV₂_lo hV₂_hi
  have h1 : Integrable (fun u => f u * gibbsDensity μ₀ V₁ u) μ₀ := by
    have h := (integrable_mul_gibbsWeight μ₀ hV₁_meas hV₁_lo hV₁_hi hf_int).div_const (gibbsZ μ₀ V₁)
    simpa [gibbsDensity, mul_div_assoc] using h
  have h2 : Integrable (fun u => f u * gibbsDensity μ₀ V₂ u) μ₀ := by
    have h := (integrable_mul_gibbsWeight μ₀ hV₂_meas hV₂_lo hV₂_hi hf_int).div_const (gibbsZ μ₀ V₂)
    simpa [gibbsDensity, mul_div_assoc] using h
  have hshift : gibbsExpect μ₀ V₁ f - gibbsExpect μ₀ V₂ f =
      ∫ u, (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u) ∂μ₀ := by
    rw [gibbsExpect_eq_integral_density, gibbsExpect_eq_integral_density]
    have ha1 : ∫ u, a * gibbsDensity μ₀ V₁ u ∂μ₀ = a := by
      rw [integral_const_mul, integral_gibbsDensity μ₀ hV₁_meas hV₁_lo hV₁_hi, mul_one]
    have ha2 : ∫ u, a * gibbsDensity μ₀ V₂ u ∂μ₀ = a := by
      rw [integral_const_mul, integral_gibbsDensity μ₀ hV₂_meas hV₂_lo hV₂_hi, mul_one]
    have hsub1 : Integrable (fun u => (f u - a) * gibbsDensity μ₀ V₁ u) μ₀ := by
      have heq : (fun u => (f u - a) * gibbsDensity μ₀ V₁ u) =
          fun u => f u * gibbsDensity μ₀ V₁ u - a * gibbsDensity μ₀ V₁ u := by
        funext u; ring
      rw [heq]
      exact h1.sub (hρ₁_int.const_mul a)
    have hsub2 : Integrable (fun u => (f u - a) * gibbsDensity μ₀ V₂ u) μ₀ := by
      have heq : (fun u => (f u - a) * gibbsDensity μ₀ V₂ u) =
          fun u => f u * gibbsDensity μ₀ V₂ u - a * gibbsDensity μ₀ V₂ u := by
        funext u; ring
      rw [heq]
      exact h2.sub (hρ₂_int.const_mul a)
    have hrew : (fun u => (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u)) =
        fun u => (f u - a) * gibbsDensity μ₀ V₁ u - (f u - a) * gibbsDensity μ₀ V₂ u := by
      funext u; ring
    rw [hrew, integral_sub hsub1 hsub2]
    have hL : ∫ u, (f u - a) * gibbsDensity μ₀ V₁ u ∂μ₀ =
        (∫ u, f u * gibbsDensity μ₀ V₁ u ∂μ₀) - a := by
      have heq : (fun u => (f u - a) * gibbsDensity μ₀ V₁ u) =
          fun u => f u * gibbsDensity μ₀ V₁ u - a * gibbsDensity μ₀ V₁ u := by
        funext u; ring
      rw [heq, integral_sub h1 (hρ₁_int.const_mul a), ha1]
    have hR : ∫ u, (f u - a) * gibbsDensity μ₀ V₂ u ∂μ₀ =
        (∫ u, f u * gibbsDensity μ₀ V₂ u ∂μ₀) - a := by
      have heq : (fun u => (f u - a) * gibbsDensity μ₀ V₂ u) =
          fun u => f u * gibbsDensity μ₀ V₂ u - a * gibbsDensity μ₀ V₂ u := by
        funext u; ring
      rw [heq, integral_sub h2 (hρ₂_int.const_mul a), ha2]
    rw [hL, hR]
    ring
  rw [hshift]
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * Δ) := by
    have hexp : Real.exp (-2 * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hpt : ∀ u, (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u) ≤
      ((b - a) * (1 - Real.exp (-2 * Δ))) * gibbsDensity μ₀ V₁ u := by
    intro u
    have hfa_nn : 0 ≤ f u - a := sub_nonneg.mpr (hf_lo u)
    have hfa_le : f u - a ≤ b - a := sub_le_sub_right (hf_hi u) a
    have hρ₁_nn : 0 ≤ gibbsDensity μ₀ V₁ u :=
      le_of_lt (gibbsDensity_pos μ₀ hV₁_meas hV₁_lo hV₁_hi u)
    have hsub := gibbsDensity_sub_le μ₀ hV₁_meas hV₁_lo hV₁_hi hV₂_meas hV₂_lo hV₂_hi hdiff u
    calc
      (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u)
          ≤ (f u - a) * ((1 - Real.exp (-2 * Δ)) * gibbsDensity μ₀ V₁ u) :=
        mul_le_mul_of_nonneg_left hsub hfa_nn
      _ ≤ (b - a) * ((1 - Real.exp (-2 * Δ)) * gibbsDensity μ₀ V₁ u) :=
        mul_le_mul_of_nonneg_right hfa_le (mul_nonneg h1m_nn hρ₁_nn)
      _ = ((b - a) * (1 - Real.exp (-2 * Δ))) * gibbsDensity μ₀ V₁ u := by ring
  have hint_lhs : Integrable
      (fun u => (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u)) μ₀ := by
    have hrew : (fun u => (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u)) =
        fun u => (f u * gibbsDensity μ₀ V₁ u - a * gibbsDensity μ₀ V₁ u) -
          (f u * gibbsDensity μ₀ V₂ u - a * gibbsDensity μ₀ V₂ u) := by
      funext u; ring
    rw [hrew]
    exact (h1.sub (hρ₁_int.const_mul a)).sub (h2.sub (hρ₂_int.const_mul a))
  calc
    ∫ u, (f u - a) * (gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u) ∂μ₀
        ≤ ∫ u, ((b - a) * (1 - Real.exp (-2 * Δ))) * gibbsDensity μ₀ V₁ u ∂μ₀ :=
      integral_mono hint_lhs (hρ₁_int.const_mul _) hpt
    _ = ((b - a) * (1 - Real.exp (-2 * Δ))) * ∫ u, gibbsDensity μ₀ V₁ u ∂μ₀ :=
      integral_const_mul _ _
    _ = (b - a) * (1 - Real.exp (-2 * Δ)) := by
      rw [integral_gibbsDensity μ₀ hV₁_meas hV₁_lo hV₁_hi, mul_one]

/-- **Exact Single-Link Conditional Boltzmann Oscillation Bound:**
    For any probability measure `μ₀`, bounded measurable potentials `V₁, V₂` with
    `∀ u, |V₁ u - V₂ u| ≤ Δ` (`0 ≤ Δ`), and any integrable observable `f` with
    `a ≤ f u ≤ b`:
      `|E_{V₁}[f] - E_{V₂}[f]| ≤ (b - a) * (1 - exp (-2 * Δ))`. -/
theorem wilson_single_link_expect_osc_bound {V₁ V₂ f : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ a b : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hΔ : 0 ≤ Δ)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ)
    (hf_int : Integrable f μ₀)
    (hf_lo : ∀ u, a ≤ f u) (hf_hi : ∀ u, f u ≤ b) :
    |gibbsExpect μ₀ V₁ f - gibbsExpect μ₀ V₂ f| ≤ (b - a) * (1 - Real.exp (-2 * Δ)) := by
  have h1 := gibbsExpect_sub_le_of_Icc μ₀ hV₁_meas hV₁_lo hV₁_hi hV₂_meas hV₂_lo hV₂_hi
    hΔ hdiff hf_int hf_lo hf_hi
  have hsym : ∀ u, |V₂ u - V₁ u| ≤ Δ := fun u => by rw [abs_sub_comm]; exact hdiff u
  have h2 := gibbsExpect_sub_le_of_Icc μ₀ hV₂_meas hV₂_lo hV₂_hi hV₁_meas hV₁_lo hV₁_hi
    hΔ hsym hf_int hf_lo hf_hi
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Exact Single-Link Conditional Boltzmann Total-Variation & Expectation Bound:**
    Under `|V₁ u - V₂ u| ≤ Δ` (`0 ≤ Δ`):
    1. Total-variation distance `(1 / 2) * ∫ |ρ₁ - ρ₂| ∂μ₀ ≤ 1 - exp (-2 * Δ) ≤ 2 * Δ`;
    2. For any integrable observable with `|f u| ≤ M`,
       `|E_{V₁}[f] - E_{V₂}[f]| ≤ 2 * M * (1 - exp (-2 * Δ))`. -/
theorem wilson_single_link_tv_bound {V₁ V₂ : Ω → ℝ} {m₁ M₁ m₂ M₂ Δ : ℝ}
    (hV₁_meas : AEStronglyMeasurable V₁ μ₀)
    (hV₁_lo : ∀ u, m₁ ≤ V₁ u) (hV₁_hi : ∀ u, V₁ u ≤ M₁)
    (hV₂_meas : AEStronglyMeasurable V₂ μ₀)
    (hV₂_lo : ∀ u, m₂ ≤ V₂ u) (hV₂_hi : ∀ u, V₂ u ≤ M₂)
    (hΔ : 0 ≤ Δ)
    (hdiff : ∀ u, |V₁ u - V₂ u| ≤ Δ) :
    (1 / 2 : ℝ) * ∫ u, |gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u| ∂μ₀ ≤
      1 - Real.exp (-2 * Δ) ∧
    1 - Real.exp (-2 * Δ) ≤ 2 * Δ ∧
    (∀ {f : Ω → ℝ} {M : ℝ}, Integrable f μ₀ → (∀ u, |f u| ≤ M) →
      |gibbsExpect μ₀ V₁ f - gibbsExpect μ₀ V₂ f| ≤ 2 * M * (1 - Real.exp (-2 * Δ))) := by
  have hρ₁_int : Integrable (gibbsDensity μ₀ V₁) μ₀ :=
    integrable_gibbsDensity μ₀ hV₁_meas hV₁_lo hV₁_hi
  have hρ₂_int : Integrable (gibbsDensity μ₀ V₂) μ₀ :=
    integrable_gibbsDensity μ₀ hV₂_meas hV₂_lo hV₂_hi
  have h1m_nn : 0 ≤ 1 - Real.exp (-2 * Δ) := by
    have hexp : Real.exp (-2 * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hlin : 1 - Real.exp (-2 * Δ) ≤ 2 * Δ := by
    have h := Real.add_one_le_exp (-2 * Δ)
    linarith
  have htv : (1 / 2 : ℝ) * ∫ u, |gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u| ∂μ₀ ≤
      1 - Real.exp (-2 * Δ) := by
    have hsym : ∀ u, |V₂ u - V₁ u| ≤ Δ := fun u => by rw [abs_sub_comm]; exact hdiff u
    have hpt : ∀ u, |gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u| ≤
        (1 - Real.exp (-2 * Δ)) * (gibbsDensity μ₀ V₁ u + gibbsDensity μ₀ V₂ u) := by
      intro u
      have h1 := gibbsDensity_sub_le μ₀ hV₁_meas hV₁_lo hV₁_hi hV₂_meas hV₂_lo hV₂_hi hdiff u
      have h2 := gibbsDensity_sub_le μ₀ hV₂_meas hV₂_lo hV₂_hi hV₁_meas hV₁_lo hV₁_hi hsym u
      have hρ₁_nn : 0 ≤ gibbsDensity μ₀ V₁ u :=
        le_of_lt (gibbsDensity_pos μ₀ hV₁_meas hV₁_lo hV₁_hi u)
      have hρ₂_nn : 0 ≤ gibbsDensity μ₀ V₂ u :=
        le_of_lt (gibbsDensity_pos μ₀ hV₂_meas hV₂_lo hV₂_hi u)
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith
      · nlinarith
    have hint_abs : Integrable (fun u => |gibbsDensity μ₀ V₁ u - gibbsDensity μ₀ V₂ u|) μ₀ :=
      (hρ₁_int.sub hρ₂_int).abs
    have hint_rhs : Integrable
        (fun u => (1 - Real.exp (-2 * Δ)) * (gibbsDensity μ₀ V₁ u + gibbsDensity μ₀ V₂ u)) μ₀ :=
      (hρ₁_int.add hρ₂_int).const_mul _
    have hint_le := integral_mono hint_abs hint_rhs hpt
    rw [integral_const_mul, integral_add hρ₁_int hρ₂_int,
      integral_gibbsDensity μ₀ hV₁_meas hV₁_lo hV₁_hi,
      integral_gibbsDensity μ₀ hV₂_meas hV₂_lo hV₂_hi] at hint_le
    linarith
  refine ⟨htv, hlin, ?_⟩
  intro f M hf_int hf_bdd
  have hlo : ∀ u, -M ≤ f u := fun u => (abs_le.mp (hf_bdd u)).1
  have hhi : ∀ u, f u ≤ M := fun u => (abs_le.mp (hf_bdd u)).2
  have hosc := wilson_single_link_expect_osc_bound μ₀ hV₁_meas hV₁_lo hV₁_hi
    hV₂_meas hV₂_lo hV₂_hi hΔ hdiff hf_int hlo hhi
  have heq : M - -M = 2 * M := by ring
  rwa [heq] at hosc

end SingleLinkBoltzmannPerturbation

-- ============================================================================
-- Section 2: 4D Hypercubic Lattice Link–Plaquette Geometry & Wilson Potential
-- ============================================================================

section Hypercubic4DWilsonGeometry

/-- An oriented link on the 4D hypercubic lattice `ℤ⁴`, specified by its base
    site `x : Fin 4 → ℤ` and positive direction `μ : Fin 4`. -/
abbrev Link4D := (Fin 4 → ℤ) × Fin 4

/-- Shift a 4D lattice site `x` by `s ∈ ℤ` along coordinate axis `ν : Fin 4`. -/
def shiftSite4D (x : Fin 4 → ℤ) (ν : Fin 4) (s : ℤ) : Fin 4 → ℤ :=
  Function.update x ν (x ν + s)

/-- The `3` other links of the plaquette containing `(x, μ)` in the orthogonal
    direction `ν ≠ μ` with orientation `pos : Bool` (`+1` if `true`, `-1` if `false`).
    - `slot = 0`: parallel opposite link `(x ± e_ν, μ)`
    - `slot = 1`: transverse link at base `x` along `ν`
    - `slot = 2`: transverse link at tip `x + e_μ` along `ν`
    All transverse links are canonically oriented in the positive `+ν` direction. -/
def plaquetteNeighborLink4D (ℓ : Link4D) (ν : {ν : Fin 4 // ν ≠ ℓ.2})
    (pos : Bool) (slot : Fin 3) : Link4D :=
  let x := ℓ.1
  let μ := ℓ.2
  let s : ℤ := if pos then 1 else -1
  match slot with
  | ⟨0, _⟩ => (shiftSite4D x ν.1 s, μ)
  | ⟨1, _⟩ => (if pos then x else shiftSite4D x ν.1 (-1), ν.1)
  | ⟨2, _⟩ => (if pos then shiftSite4D x μ 1 else shiftSite4D (shiftSite4D x μ 1) ν.1 (-1), ν.1)

/-- None of the `18` plaquette-adjacent links equals the base link `ℓ` itself. -/
theorem hypercubic4d_neighbor_ne_self (ℓ : Link4D) (ν : {ν : Fin 4 // ν ≠ ℓ.2})
    (pos : Bool) (slot : Fin 3) :
    plaquetteNeighborLink4D ℓ ν pos slot ≠ ℓ := by
  rcases ℓ with ⟨x, μ⟩
  fin_cases slot
  · -- slot 0: shifted by ±1 along ν
    intro h
    have hx := congrArg (fun p : Link4D => p.1 ν.1) h
    cases pos <;> simp [plaquetteNeighborLink4D, shiftSite4D] at hx
  · -- slot 1: direction is ν ≠ μ
    intro h
    have hdir := congrArg Prod.snd h
    exact ν.2 hdir
  · -- slot 2: direction is ν ≠ μ
    intro h
    have hdir := congrArg Prod.snd h
    exact ν.2 hdir

/-- **4D Hypercubic Plaquette-Neighbor Injectivity (18 Distinct Neighbors, ≤ 1 Shared Plaquette):**
    For any link `ℓ = (x, μ)` in `ℤ⁴`, the `6 × 3 = 18` plaquette-neighbor slots
    `(ν, pos, slot)` map injectively into `Link4D`. In particular:
    - Every link in `ℤ⁴` has `18` distinct plaquette-adjacent neighbor links;
    - Any two distinct plaquettes containing `ℓ` share NO other link, so changing
      a single neighbor link `ℓ'` perturbs at most `1` of the `6` plaquettes
      containing `ℓ`. -/
theorem hypercubic4d_neighbor_injective (ℓ : Link4D) :
    Function.Injective (fun idx : {ν : Fin 4 // ν ≠ ℓ.2} × Bool × Fin 3 =>
      plaquetteNeighborLink4D ℓ idx.1 idx.2.1 idx.2.2) := by
  rcases ℓ with ⟨x, μ⟩
  rintro ⟨ν₁, pos₁, s₁⟩ ⟨ν₂, pos₂, s₂⟩ heq
  have hdir := congrArg Prod.snd heq
  have hsite := congrArg Prod.fst heq
  fin_cases s₁ <;> fin_cases s₂
  · -- (0, 0): both have direction μ, shifted by ±e_{ν₁} and ±e_{ν₂}
    have hν : ν₁ = ν₂ := by
      by_contra hne
      have hne_val : ν₁.1 ≠ ν₂.1 := fun hv => hne (Subtype.ext hv)
      have hcoord := congrFun hsite ν₁.1
      cases pos₁ <;> cases pos₂ <;>
        simp [plaquetteNeighborLink4D, shiftSite4D, Function.update, hne_val] at hcoord
    subst hν
    have hpos : pos₁ = pos₂ := by
      have hcoord := congrFun hsite ν₁.1
      cases pos₁ <;> cases pos₂ <;>
        simp [plaquetteNeighborLink4D, shiftSite4D] at hcoord <;> rfl
    subst hpos
    rfl
  · -- (0, 1): directions μ vs ν₂ ≠ μ
    exact absurd hdir.symm ν₂.2
  · -- (0, 2): directions μ vs ν₂ ≠ μ
    exact absurd hdir.symm ν₂.2
  · -- (1, 0): directions ν₁ ≠ μ vs μ
    exact absurd hdir ν₁.2
  · -- (1, 1): both have direction ν₁ = ν₂, compare ν₁-coordinate
    have hν : ν₁ = ν₂ := Subtype.ext hdir
    subst hν
    have hpos : pos₁ = pos₂ := by
      have hcoord := congrFun hsite ν₁.1
      cases pos₁ <;> cases pos₂ <;>
        simp [plaquetteNeighborLink4D, shiftSite4D] at hcoord <;> rfl
    subst hpos
    rfl
  · -- (1, 2): μ-coordinate is x μ vs x μ + 1
    have hν : ν₁ = ν₂ := Subtype.ext hdir
    subst hν
    have hcoord := congrFun hsite μ
    have hne : μ ≠ ν₁.1 := ν₁.2.symm
    cases pos₁ <;> cases pos₂ <;>
      simp [plaquetteNeighborLink4D, shiftSite4D, Function.update, hne] at hcoord
  · -- (2, 0): directions ν₁ ≠ μ vs μ
    exact absurd hdir ν₁.2
  · -- (2, 1): μ-coordinate is x μ + 1 vs x μ
    have hν : ν₁ = ν₂ := Subtype.ext hdir
    subst hν
    have hcoord := congrFun hsite μ
    have hne : μ ≠ ν₁.1 := ν₁.2.symm
    cases pos₁ <;> cases pos₂ <;>
      simp [plaquetteNeighborLink4D, shiftSite4D, Function.update, hne] at hcoord
  · -- (2, 2): both at x + e_μ, compare ν₁-coordinate
    have hν : ν₁ = ν₂ := Subtype.ext hdir
    subst hν
    have hpos : pos₁ = pos₂ := by
      have hcoord := congrFun hsite ν₁.1
      have hne : ν₁.1 ≠ μ := ν₁.2
      cases pos₁ <;> cases pos₂ <;>
        simp [plaquetteNeighborLink4D, shiftSite4D, Function.update, hne] at hcoord <;> rfl
    subst hpos
    rfl

/-- Exact count of the `18` plaquette-adjacent neighbors of any link in `ℤ⁴`. -/
theorem hypercubic4d_neighbor_card (μ : Fin 4) :
    Fintype.card ({ν : Fin 4 // ν ≠ μ} × Bool × Fin 3) = 18 := by
  simp [Fintype.card_prod, Fintype.card_subtype_compl]

/-- Single-link conditional 4D SU(2) Wilson potential:
    `V_{β}(u) = -β * ∑ p : Fin 6, halfTr(u · S_p)`
    where `halfTr(U_p) = (1 / 2) ReTr(U_p) ∈ [-1, 1]` for each of the `6`
    plaquettes containing the link. -/
def wilsonLinkPotential {Ω : Type*} (β : ℝ) (halfTrPlaq : Fin 6 → Ω → ℝ) (u : Ω) : ℝ :=
  -β * ∑ p : Fin 6, halfTrPlaq p u

/-- Boundedness of the single-link 4D Wilson potential:
    `-6 * |β| ≤ V_β(u) ≤ 6 * |β|`. -/
theorem wilsonLinkPotential_bounds {Ω : Type*} (β : ℝ) (halfTrPlaq : Fin 6 → Ω → ℝ)
    (hbound : ∀ p u, -1 ≤ halfTrPlaq p u ∧ halfTrPlaq p u ≤ 1) (u : Ω) :
    -(6 * |β|) ≤ wilsonLinkPotential β halfTrPlaq u ∧
    wilsonLinkPotential β halfTrPlaq u ≤ 6 * |β| := by
  unfold wilsonLinkPotential
  have hsum_abs : |∑ p : Fin 6, halfTrPlaq p u| ≤ 6 := by
    calc
      |∑ p : Fin 6, halfTrPlaq p u|
          ≤ ∑ p : Fin 6, |halfTrPlaq p u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin 6, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => abs_le.mpr (hbound p u)
      _ = 6 := by norm_num
  have hprod : |-β * ∑ p : Fin 6, halfTrPlaq p u| ≤ 6 * |β| := by
    rw [abs_mul, abs_neg]
    calc
      |β| * |∑ p : Fin 6, halfTrPlaq p u| ≤ |β| * 6 :=
        mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
      _ = 6 * |β| := by ring
  exact abs_le.mp hprod

/-- **Single-Neighbor Wilson Potential Perturbation Bound (`2 * |β|`):**
    If two external boundary configurations agree on `5` of the `6` plaquettes
    containing link `ℓ` and differ only on a single plaquette `p₀ : Fin 6`
    (as guaranteed by `hypercubic4d_neighbor_injective` when a single neighbor
    link `ℓ'` is modified), then:
      `∀ u, |V_β(u | η) - V_β(u | η')| ≤ 2 * |β|`. -/
theorem wilson_single_link_neighbor_potential_diff {Ω : Type*} (β : ℝ)
    (halfTr₁ halfTr₂ : Fin 6 → Ω → ℝ)
    (h1 : ∀ p u, -1 ≤ halfTr₁ p u ∧ halfTr₁ p u ≤ 1)
    (h2 : ∀ p u, -1 ≤ halfTr₂ p u ∧ halfTr₂ p u ≤ 1)
    (p₀ : Fin 6)
    (hagree : ∀ p : Fin 6, p ≠ p₀ → ∀ u, halfTr₁ p u = halfTr₂ p u) (u : Ω) :
    |wilsonLinkPotential β halfTr₁ u - wilsonLinkPotential β halfTr₂ u| ≤ 2 * |β| := by
  unfold wilsonLinkPotential
  have hdiff : -β * (∑ p : Fin 6, halfTr₁ p u) - -β * (∑ p : Fin 6, halfTr₂ p u) =
      -β * ∑ p : Fin 6, (halfTr₁ p u - halfTr₂ p u) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have hsum_single : ∑ p : Fin 6, (halfTr₁ p u - halfTr₂ p u) =
      halfTr₁ p₀ u - halfTr₂ p₀ u := by
    refine Finset.sum_eq_single p₀ ?_ ?_
    · intro p _ hne
      rw [hagree p hne u, sub_self]
    · intro hnot
      exact absurd (Finset.mem_univ p₀) hnot
  rw [hsum_single, abs_mul, abs_neg]
  have hterm : |halfTr₁ p₀ u - halfTr₂ p₀ u| ≤ 2 := by
    have ha := h1 p₀ u
    have hb := h2 p₀ u
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |β| * |halfTr₁ p₀ u - halfTr₂ p₀ u| ≤ |β| * 2 :=
      mul_le_mul_of_nonneg_left hterm (abs_nonneg β)
    _ = 2 * |β| := by ring

/-- **Direct 4D SU(2) Wilson Single-Link Dobrushin Interaction Coefficient:**
    `C_{ℓ, ℓ'}(β) ≤ 1 - exp (-4 * |β|)` whenever `ℓ'` shares at most one
    plaquette `p₀` with `ℓ`. -/
noncomputable def wilsonSingleLinkDobrushin (β : ℝ) : ℝ :=
  1 - Real.exp (-4 * |β|)

lemma wilsonSingleLinkDobrushin_nonneg (β : ℝ) :
    0 ≤ wilsonSingleLinkDobrushin β := by
  unfold wilsonSingleLinkDobrushin
  have h : Real.exp (-4 * |β|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg β])
  linarith

lemma wilsonSingleLinkDobrushin_pos {β : ℝ} (hβ : β ≠ 0) :
    0 < wilsonSingleLinkDobrushin β := by
  unfold wilsonSingleLinkDobrushin
  have habs : 0 < |β| := abs_pos.mpr hβ
  have h : Real.exp (-4 * |β|) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma wilsonSingleLinkDobrushin_le_linear (β : ℝ) :
    wilsonSingleLinkDobrushin β ≤ 4 * |β| := by
  unfold wilsonSingleLinkDobrushin
  have h := Real.add_one_le_exp (-4 * |β|)
  linarith

/-- **Direct 4D Wilson Single-Link Conditional TV Bound:**
    Combining `wilson_single_link_neighbor_potential_diff` with
    `wilson_single_link_tv_bound`, changing a single neighboring link in 4D
    changes the single-link conditional Wilson Gibbs measure in total variation
    by at most `wilsonSingleLinkDobrushin β = 1 - exp (-4 * |β|)`. -/
theorem wilson_4d_single_link_conditional_tv_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ₀ : Measure Ω) [IsProbabilityMeasure μ₀]
    (β : ℝ) (halfTr₁ halfTr₂ : Fin 6 → Ω → ℝ)
    (h1_meas : AEStronglyMeasurable (wilsonLinkPotential β halfTr₁) μ₀)
    (h2_meas : AEStronglyMeasurable (wilsonLinkPotential β halfTr₂) μ₀)
    (h1 : ∀ p u, -1 ≤ halfTr₁ p u ∧ halfTr₁ p u ≤ 1)
    (h2 : ∀ p u, -1 ≤ halfTr₂ p u ∧ halfTr₂ p u ≤ 1)
    (p₀ : Fin 6)
    (hagree : ∀ p : Fin 6, p ≠ p₀ → ∀ u, halfTr₁ p u = halfTr₂ p u) :
    (1 / 2 : ℝ) * ∫ u,
      |gibbsDensity μ₀ (wilsonLinkPotential β halfTr₁) u -
       gibbsDensity μ₀ (wilsonLinkPotential β halfTr₂) u| ∂μ₀ ≤
      wilsonSingleLinkDobrushin β := by
  have hΔ : 0 ≤ 2 * |β| := by positivity
  have hdiff := wilson_single_link_neighbor_potential_diff β halfTr₁ halfTr₂ h1 h2 p₀ hagree
  have hb1 := fun u => wilsonLinkPotential_bounds β halfTr₁ h1 u
  have hb2 := fun u => wilsonLinkPotential_bounds β halfTr₂ h2 u
  have htv := (wilson_single_link_tv_bound μ₀ h1_meas (fun u => (hb1 u).1) (fun u => (hb1 u).2)
    h2_meas (fun u => (hb2 u).1) (fun u => (hb2 u).2) hΔ hdiff).1
  unfold wilsonSingleLinkDobrushin
  have heq : -2 * (2 * |β|) = -4 * |β| := by ring
  rwa [heq] at htv

end Hypercubic4DWilsonGeometry

-- ============================================================================
-- Section 3: Explicit Volume-Uniform 4D Wilson Dobrushin Uniqueness Window
-- ============================================================================

section Wilson4DDobrushinWindow

/-- Explicit 4D Wilson Dobrushin row-sum contraction constant:
    `ρ_4D(β) = 18 * (1 - exp (-4 * |β|))` (uniform in lattice volume `|Λ|`). -/
noncomputable def wilson4DDobrushinRowSum (β : ℝ) : ℝ :=
  18 * wilsonSingleLinkDobrushin β

/-- 4D Wilson Dobrushin uniqueness threshold for the entry bound `1 - exp (-4 |β|)`
    (exact for that bound, not the sharp Dobrushin threshold of the specification):
    `β_Dob = (1 / 4) * log (18 / 17) ≈ 0.01429`. -/
noncomputable def wilson4DDobrushinThreshold : ℝ :=
  Real.log (18 / 17) / 4

/-- Explicit volume-uniform 4D Wilson lattice mass:
    `m_lat(β) = -log (ρ_4D(β)) = log (1 / ρ_4D(β))`. -/
noncomputable def wilson4DLatticeMass (β : ℝ) : ℝ :=
  -Real.log (wilson4DDobrushinRowSum β)

/-- `1 / 72 < wilson4DDobrushinThreshold` (and hence `0 < wilson4DDobrushinThreshold`). -/
theorem one_div_72_lt_wilson4DDobrushinThreshold :
    (1 : ℝ) / 72 < wilson4DDobrushinThreshold := by
  unfold wilson4DDobrushinThreshold
  have hstep : (1 : ℝ) / 18 < Real.log (18 / 17) := by
    have hlt : (17 : ℝ) / 18 < Real.exp (-(1 / 18 : ℝ)) := by
      have h := Real.add_one_lt_exp (show (-(1 / 18 : ℝ)) ≠ 0 by norm_num)
      linarith
    have hexp_lt : Real.exp (1 / 18 : ℝ) < 18 / 17 := by
      rw [Real.exp_neg] at hlt
      have h1 : (17 : ℝ) / 18 * Real.exp (1 / 18 : ℝ) < 1 := by
        have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (1 / 18 : ℝ))
        rwa [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos (1 / 18 : ℝ)))] at hmul
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 18 : ℝ)) hexp_lt
    rwa [Real.log_exp] at hlog
  linarith

theorem wilson4DDobrushinThreshold_pos : 0 < wilson4DDobrushinThreshold :=
  lt_trans (by norm_num) one_div_72_lt_wilson4DDobrushinThreshold

lemma wilson4DDobrushinRowSum_nonneg (β : ℝ) :
    0 ≤ wilson4DDobrushinRowSum β :=
  mul_nonneg (by norm_num) (wilsonSingleLinkDobrushin_nonneg β)

lemma wilson4DDobrushinRowSum_pos {β : ℝ} (hβ : β ≠ 0) :
    0 < wilson4DDobrushinRowSum β :=
  mul_pos (by norm_num) (wilsonSingleLinkDobrushin_pos hβ)

/-- **Explicit Volume-Uniform 4D Wilson Dobrushin Uniqueness Window (`wilson_4d_dobrushin_window`):**
    For every coupling `β : ℝ` with `|β| < wilson4DDobrushinThreshold` (and in
    particular for `|β| ≤ 1 / 72`):
    1. `0 ≤ wilson4DDobrushinRowSum β < 1` (strictly contractive, independent of volume);
    2. For ANY finite lattice volume `N : ℕ`, any link-adjacency relation `adj`
       with degree `≤ 18`, and any nonnegative Dobrushin matrix `A : Matrix (Fin N) (Fin N) ℝ`
       with `A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0`,
       every row sum satisfies `∑ j, A i j ≤ wilson4DDobrushinRowSum β < 1`. -/
theorem wilson_4d_dobrushin_window {β : ℝ} (hβ : |β| < wilson4DDobrushinThreshold) :
    0 ≤ wilson4DDobrushinRowSum β ∧
    wilson4DDobrushinRowSum β < 1 ∧
    (∀ {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
      (_hdeg : ∀ i : Fin N, (Finset.univ.filter (fun j => adj i j)).card ≤ 18)
      (A : Matrix (Fin N) (Fin N) ℝ)
      (_hA_le : ∀ i j, A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0),
      ∀ i : Fin N, ∑ j : Fin N, A i j ≤ wilson4DDobrushinRowSum β) := by
  have hlt1 : wilson4DDobrushinRowSum β < 1 := by
    unfold wilson4DDobrushinRowSum wilsonSingleLinkDobrushin
    unfold wilson4DDobrushinThreshold at hβ
    have h4β : 4 * |β| < Real.log (18 / 17) := by linarith
    have hexp_lt : Real.exp (4 * |β|) < 18 / 17 := by
      have h := Real.exp_lt_exp.mpr h4β
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 18 / 17)] at h
    have hinv : (17 : ℝ) / 18 < Real.exp (-4 * |β|) := by
      have hneg : -4 * |β| = -(4 * |β|) := by ring
      rw [hneg, Real.exp_neg, ← one_div]
      have hpos : 0 < Real.exp (4 * |β|) := Real.exp_pos (4 * |β|)
      exact (lt_div_iff₀ hpos).mpr (by linarith)
    linarith
  refine ⟨wilson4DDobrushinRowSum_nonneg β, hlt1, ?_⟩
  intro N adj _ hdeg A hA_le i
  have hcoeff_nn : 0 ≤ wilsonSingleLinkDobrushin β := wilsonSingleLinkDobrushin_nonneg β
  calc
    ∑ j : Fin N, A i j
        ≤ ∑ j : Fin N, (if adj i j then wilsonSingleLinkDobrushin β else 0) :=
      Finset.sum_le_sum fun j _ => hA_le i j
    _ = ∑ _j ∈ Finset.univ.filter (fun j => adj i j), wilsonSingleLinkDobrushin β := by
      rw [Finset.sum_filter]
    _ = ((Finset.univ.filter (fun j => adj i j)).card : ℝ) * wilsonSingleLinkDobrushin β := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 18 * wilsonSingleLinkDobrushin β := by
      have hcard : ((Finset.univ.filter (fun j => adj i j)).card : ℝ) ≤ 18 := by
        exact_mod_cast hdeg i
      exact mul_le_mul_of_nonneg_right hcard hcoeff_nn
    _ = wilson4DDobrushinRowSum β := rfl

/-- Rational-threshold specialization: `|β| ≤ 1 / 72` lies strictly inside the
    4D Wilson Dobrushin uniqueness window. -/
theorem wilson_4d_dobrushin_window_of_le_one_div_72 {β : ℝ} (hβ : |β| ≤ 1 / 72) :
    0 ≤ wilson4DDobrushinRowSum β ∧ wilson4DDobrushinRowSum β < 1 := by
  have h := wilson_4d_dobrushin_window (lt_of_le_of_lt hβ one_div_72_lt_wilson4DDobrushinThreshold)
  exact ⟨h.1, h.2.1⟩

/-- Identity `wilson4DLatticeMass β = Real.log (1 / wilson4DDobrushinRowSum β)`. -/
lemma wilson4DLatticeMass_eq_log_inv (β : ℝ) :
    wilson4DLatticeMass β = Real.log (1 / wilson4DDobrushinRowSum β) := by
  unfold wilson4DLatticeMass
  rw [one_div, Real.log_inv]

/-- Strict positivity of the derived volume-uniform 4D Wilson lattice mass
    `m_lat(β) = -log (18 * (1 - exp (-4 * |β|))) > 0` for `0 < |β| < β_Dob`. -/
theorem wilson4DLatticeMass_pos {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : |β| < wilson4DDobrushinThreshold) :
    0 < wilson4DLatticeMass β := by
  rw [wilson4DLatticeMass_eq_log_inv]
  have hpos := wilson4DDobrushinRowSum_pos hβ0
  have hlt1 := (wilson_4d_dobrushin_window hβ).2.1
  exact Real.log_pos ((one_lt_div hpos).mpr hlt1)

end Wilson4DDobrushinWindow

-- ============================================================================
-- Section 4: Finite-Range Clustering → Uniform Poincaré → OS Spectral Gap
-- ============================================================================

section ClusteringAndOSMassGapBridge

/-- **Volume-Uniform Exponential Spatial Clustering for the 4D Wilson Dobrushin Matrix:**
    Plugs the derived 4D Wilson Dobrushin matrix (`R = 1` on the link-plaquette
    adjacency graph, degree `≤ 18`, entry bound `1 - exp (-4 * |β|)`) directly
    into `DobrushinUniformVolumePoincare.finite_range_neumann_exp_rate`.
    For ALL lattice volumes `N : ℕ`, ALL Neumann truncations `K : ℕ`, and ALL
    links `i, j : Fin N`:
      `0 < wilson4DLatticeMass β` and
      `(∑ k < K, A ^ k) i j ≤ exp (-wilson4DLatticeMass β * dist i j) / (1 - ρ_4D(β))`. -/
theorem wilson_4d_neumann_exp_clustering {N : ℕ}
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (hdeg : ∀ i : Fin N, (Finset.univ.filter (fun j => adj i j)).card ≤ 18)
    (hrange_adj : ∀ i j, adj i j → dist i j ≤ 1)
    {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_le : ∀ i j, A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0)
    (K : ℕ) (i j : Fin N) :
    0 < wilson4DLatticeMass β ∧
    (neumannPartialSum A K) i j ≤
      Real.exp (-wilson4DLatticeMass β * (dist i j : ℝ)) /
        (1 - wilson4DDobrushinRowSum β) := by
  have hwin := wilson_4d_dobrushin_window hβ
  have hρ_pos : 0 < wilson4DDobrushinRowSum β := wilson4DDobrushinRowSum_pos hβ0
  have hρ_lt1 : wilson4DDobrushinRowSum β < 1 := hwin.2.1
  have hrow : ∀ m : Fin N, ∑ n : Fin N, A m n ≤ wilson4DDobrushinRowSum β :=
    hwin.2.2 adj hdeg A hA_le
  have hrange : ∀ m n : Fin N, 1 < dist m n → A m n = 0 := by
    intro m n hgt
    have hnot : ¬ adj m n := fun hadj => by
      have hle := hrange_adj m n hadj
      omega
    have hle0 : A m n ≤ 0 := by
      have h := hA_le m n
      simpa [hnot] using h
    exact le_antisymm hle0 (hA_nn m n)
  have hrate := finite_range_neumann_exp_rate dist hdist_self hdist_tri
    (R := 1) (by norm_num) hA_nn hρ_pos hρ_lt1 hrow hrange K i j
  rw [wilson4DLatticeMass_eq_log_inv β]
  simpa [Nat.div_one] using hrate

/-- **Volume-Uniform 4D Wilson Poincaré Inequality & Spectral Gap:**
    When the 4D link-plaquette adjacency is symmetric, both row and column sums
    of `A` are bounded uniformly in `N` by `wilson4DDobrushinRowSum β < 1`, so
    `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap` yields
    a strictly positive, `N`-independent spectral gap. -/
theorem wilson_4d_dobrushin_uniform_poincare_gap {N P : ℕ}
    (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (hadj_symm : ∀ i j, adj i j → adj j i)
    (hdeg : ∀ i : Fin N, (Finset.univ.filter (fun j => adj i j)).card ≤ 18)
    {β C₀ Var : ℝ} (hC₀ : 0 < C₀) (hβ : |β| < wilson4DDobrushinThreshold)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_le : ∀ i j, A i j ≤ if adj i j then wilsonSingleLinkDobrushin β else 0)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (P : ℝ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (P : ℝ))
    let ρ : ℝ := wilson4DDobrushinRowSum β
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk ρ ∧
      uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  have hwin := wilson_4d_dobrushin_window hβ
  have hrow : ∀ i : Fin N, ∑ j : Fin N, A i j ≤ wilson4DDobrushinRowSum β :=
    hwin.2.2 adj hdeg A hA_le
  have hcol : ∀ j : Fin N, ∑ i : Fin N, A i j ≤ wilson4DDobrushinRowSum β := by
    intro j
    have hT_le : ∀ m n, A.transpose m n ≤ if adj m n then wilsonSingleLinkDobrushin β else 0 := by
      intro m n
      change A n m ≤ if adj m n then wilsonSingleLinkDobrushin β else 0
      have hiff : adj n m ↔ adj m n := ⟨hadj_symm n m, hadj_symm m n⟩
      simpa [hiff] using hA_le n m
    simpa [Matrix.transpose_apply] using hwin.2.2 adj hdeg A.transpose hT_le j
  exact wilson_uniform_volume_poincare_and_gap hA_nn hC₀ hwin.1 hwin.2.1
    hrow hcol hd_nn hrec hvar henergy

/-- **4D Wilson Dobrushin Clustering → OS Transfer-Operator Spectral Gap:**
    Plugs the derived volume-uniform 4D Wilson lattice mass
    `m_lat(β) = -log (18 * (1 - exp (-4 * |β|))) > 0` directly into
    `YMMasterSynthesis.vacOrtho_mass_gap_iff_correlator_exp_decay`.
    Any bounded self-adjoint OS transfer operator `T : H →L[ℝ] H` fixing a
    vacuum `Ω` whose excited-sector Euclidean temporal correlators obey the
    derived 4D Wilson Dobrushin decay rate (with any state-dependent prefactor,
    including the Neumann factor `1 / (1 - ρ_4D(β))`) has an explicit
    excited-sector OS spectral gap `≥ wilson4DLatticeMass β > 0`. -/
theorem wilson_4d_dobrushin_os_mass_gap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω : H}
    {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold)
    (hSymm : ∀ ψ φ : H, ⟪T ψ, φ⟫ = ⟪ψ, T φ⟫)
    (hVac : T Ω = Ω)
    (hClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, (T ^ k) ψ⟫| ≤
        C * (Real.exp (-wilson4DLatticeMass β * (k : ℝ)) /
          (1 - wilson4DDobrushinRowSum β))) :
    0 < wilson4DLatticeMass β ∧
    ∀ ψ ∈ vacOrtho Ω, ‖T ψ‖ ≤ Real.exp (-wilson4DLatticeMass β) * ‖ψ‖ := by
  have hm_pos : 0 < wilson4DLatticeMass β := wilson4DLatticeMass_pos hβ0 hβ
  have h1ρ_pos : 0 < 1 - wilson4DDobrushinRowSum β :=
    sub_pos.mpr (wilson_4d_dobrushin_window hβ).2.1
  refine ⟨hm_pos, ?_⟩
  refine (vacOrtho_mass_gap_iff_correlator_exp_decay hSymm hVac).mpr ?_
  intro ψ hψ
  rcases hClust ψ hψ with ⟨C, hC, hCorr⟩
  refine ⟨C / (1 - wilson4DDobrushinRowSum β), div_nonneg hC (le_of_lt h1ρ_pos), ?_⟩
  intro k
  have hk := hCorr k
  have hrew : C * (Real.exp (-wilson4DLatticeMass β * (k : ℝ)) /
      (1 - wilson4DDobrushinRowSum β)) =
      (C / (1 - wilson4DDobrushinRowSum β)) *
        Real.exp (-wilson4DLatticeMass β * (k : ℝ)) := by
    ring
  rwa [← hrew]

/-- **End-to-End OS Hilbert Completion Upgrade with Derived 4D Wilson Mass:**
    Specializes `wilson_4d_dobrushin_os_mass_gap` to `OSHilbert F` via
    `YMMasterSynthesis.osHilbert_correlator_decay_implies_connected_exp_decay`,
    yielding both the uniform excited-sector gap `≥ wilson4DLatticeMass β > 0`
    and uniform off-diagonal connected correlator decay with prefactor `1`. -/
theorem wilson_4d_dobrushin_osHilbert_connected_decay
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : OSForm E) (S : E →ₗ[ℝ] E) {c β : ℝ} (hc : 0 ≤ c)
    (hβ0 : β ≠ 0) (hβ : |β| < wilson4DDobrushinThreshold)
    (hSymm : ∀ x y : E, F.B (S x) y = F.B x (S y))
    (hContr : ∀ x : E, F.B (S x) (S x) ≤ c ^ 2 * F.B x x)
    {Ω : OSHilbert F} (hΩ : ‖Ω‖ = 1)
    (hVac : osOpHilbert F S hc hContr Ω = Ω)
    (hClust : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, ((osOpHilbert F S hc hContr) ^ k) ψ⟫| ≤
        C * (Real.exp (-wilson4DLatticeMass β * (k : ℝ)) /
          (1 - wilson4DDobrushinRowSum β))) :
    0 < wilson4DLatticeMass β ∧
    (∀ ψ ∈ vacOrtho Ω,
      ‖osOpHilbert F S hc hContr ψ‖ ≤ Real.exp (-wilson4DLatticeMass β) * ‖ψ‖) ∧
    (∀ (n : ℕ) (ψ φ : OSHilbert F),
      |⟪ψ, ((osOpHilbert F S hc hContr) ^ n) φ⟫ - ⟪Ω, ψ⟫ * ⟪Ω, φ⟫| ≤
        Real.exp (-wilson4DLatticeMass β * (n : ℝ)) *
          ‖vacSubtract Ω ψ‖ * ‖vacSubtract Ω φ‖) := by
  have hm_pos : 0 < wilson4DLatticeMass β := wilson4DLatticeMass_pos hβ0 hβ
  have h1ρ_pos : 0 < 1 - wilson4DDobrushinRowSum β :=
    sub_pos.mpr (wilson_4d_dobrushin_window hβ).2.1
  have hClust' : ∀ ψ ∈ vacOrtho Ω, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |⟪ψ, ((osOpHilbert F S hc hContr) ^ k) ψ⟫| ≤
        C * Real.exp (-wilson4DLatticeMass β * (k : ℝ)) := by
    intro ψ hψ
    rcases hClust ψ hψ with ⟨C, hC, hCorr⟩
    refine ⟨C / (1 - wilson4DDobrushinRowSum β), div_nonneg hC (le_of_lt h1ρ_pos), ?_⟩
    intro k
    have hk := hCorr k
    have hrew : C * (Real.exp (-wilson4DLatticeMass β * (k : ℝ)) /
        (1 - wilson4DDobrushinRowSum β)) =
        (C / (1 - wilson4DDobrushinRowSum β)) *
          Real.exp (-wilson4DLatticeMass β * (k : ℝ)) := by
      ring
    rwa [← hrew]
  have hres := osHilbert_correlator_decay_implies_connected_exp_decay
    F S hc hm_pos hSymm hContr hΩ hVac hClust'
  exact ⟨hm_pos, hres.1, hres.2⟩

end ClusteringAndOSMassGapBridge

end MathIR.YM.WilsonTropicalDobrushinClustering

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.gibbsDensity_ratio_bounds
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_single_link_expect_osc_bound
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_single_link_tv_bound
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.hypercubic4d_neighbor_injective
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.hypercubic4d_neighbor_card
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_single_link_neighbor_potential_diff
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_single_link_conditional_tv_bound
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.one_div_72_lt_wilson4DDobrushinThreshold
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_dobrushin_window
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson4DLatticeMass_pos
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_neumann_exp_clustering
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_dobrushin_uniform_poincare_gap
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_dobrushin_os_mass_gap
#print axioms MathIR.YM.WilsonTropicalDobrushinClustering.wilson_4d_dobrushin_osHilbert_connected_decay
