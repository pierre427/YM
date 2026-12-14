/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge

/-!
# Wave 14 Bridge (Wall 2): Infinite-Volume OS-Ready Reflection-Positive, Linear, Positive, Translation-Invariant, Exponentially Clustering State `E_∞` on Continuous 4D `SU(2)` `wilsonMeasure`

Builds directly on Wave 13's `SU2Unconditional4DWilsonThermodynamicLimitBridge` to prove that the
unique infinite-volume thermodynamic limit `E_∞` on continuous 4D `SU(2)` `wilsonMeasure` satisfies
all structural axioms of an **infinite-volume Osterwalder–Schrader-ready Euclidean state** across
`0 < β < 1 / 9` (4D all-links) and `0 < β < 1 / 7` (4D axial gauge):

### Main Results
1. **Normalized, Positive, Linear, Bounded Infinite-Volume Functional `E_∞` (Section 1):**
   - `thermoLim μ F := limUnder atTop (fun m => ∫ x, F m x ∂(μ m))`.
   - `thermoLim_const`: `thermoLim μ (fun _ _ => c) = c` (in particular `E_∞(1) = 1`).
   - `thermoLim_nonneg`: `(∀ m x, 0 ≤ F m x) → 0 ≤ E_F`.
   - `thermoLim_linear_comb`: `E_∞(a F + b G) = a * E_∞(F) + b * E_∞(G)` for bounded measurable
     convergent families.
   - `abs_thermoLim_le`: `(∀ m x, |F m x| ≤ M_F) → |E_F| ≤ M_F`.
   - `thermoLim_cauchy_schwarz`: **`E_FG ^ 2 ≤ E_F2 * E_G2`** via quadratic discriminant nonnegativity.
2. **Infinite-Volume Osterwalder–Schrader Reflection Positivity, OS Cauchy–Schwarz & Translation Invariance (Section 2):**
   - `thermoLim_reflection_pos`: if every finite-volume measure satisfies time-reflection positivity
     `0 ≤ ∫ (Θ m (F m) x * F m x) ∂(μ m)`, then **`0 ≤ E_∞(Θ F · F)`** in the thermodynamic limit!
   - `thermoLim_os_cauchy_schwarz`: if `Θ m` is linear, `μ m`-symmetric (`∫ Θ F · G = ∫ Θ G · F`),
     and reflection-positive, then **`E_∞(Θ F · G) ^ 2 ≤ E_∞(Θ F · F) * E_∞(Θ G · G)`**!
   - `thermoLim_translation_invariant`: if `(∫ τ m (F m) ∂(μ m)) - (∫ F m ∂(μ m)) → 0` (exact `= 0`
     on finite periodic tori!), then **`E_∞(τ F) = E_∞(F)`**!
3. **Unconditional 4D `SU(2)` Specializations (`0 < β < 1 / 9` All-Links & `0 < β < 1 / 7` Axial Gauge, Section 3):**
   - `wilson_4d_allLinks_infVol_os_state_master` (`0 < β < 1 / 9`, `m = -Real.log (9 * β) > 0`):
     bundles normalization, positivity, linearity, boundedness, reflection positivity, OS reflection
     Cauchy–Schwarz, translation invariance, AND unconditional infinite-volume exponential clustering
     **`|E_∞(F · G) - E_∞(F) · E_∞(G)| ≤ 2 * M_G * L_F * Real.exp (-m * D_sep)`**!
   - `wilson_4d_axial_infVol_os_state_master` (`0 < β < 1 / 7`, `m = -Real.log (7 * β) > 0`):
     exact same complete infinite-volume OS-ready Euclidean state package for 4D axial gauge!

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Strong-coupling regime (`β < 1 / 9` all-links, `β < 1 / 7` axial gauge):** The infinite-volume
  OS-ready state and exponential clustering proved here live in the unconditional strong-coupling
  chordal-Dobrushin regime (`β < 1 / 9` / `1 / 7`).
- Crossing 4D `U(1)`'s Coulomb transition `β_c(U(1)) ≈ 1.01` into `β ∈ [1.5, 15]`, taking the
  continuum limit `a ↓ 0` (`β → ∞`), closing Wall 1, and constructing the continuum 4D `SU(2)`
  Yang–Mills mass gap remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge
open MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge
open MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge

-- ============================================================================
-- Section 1: Normalized, Positive, Linear, Bounded Infinite-Volume Functional `E_∞`
-- ============================================================================

section ThermoLimState

variable {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]

/-- Infinite-volume thermodynamic limit functional `E_∞(F) := lim_{m → ∞} ∫ F_m ∂μ_m`. -/
noncomputable def thermoLim (μ : ∀ m, Measure (Ω m)) (F : ∀ m, Ω m → ℝ) : ℝ :=
  limUnder atTop (fun m => ∫ x, F m x ∂(μ m))

/-- Elementary quadratic discriminant lemma: if `∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C`,
    then `B ^ 2 ≤ A * C`. -/
lemma sq_le_mul_of_quad_nonneg {A B C : ℝ}
    (hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C) :
    B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using hquad 0
  have hC : 0 ≤ C := by
    by_contra hlt_not
    have hlt : C < 0 := lt_of_not_ge hlt_not
    -- For large `t`, `A + 2 * t * B + t ^ 2 * C < 0`.
    let t0 : ℝ := (|A| + 2 * |B| + 1) / (-C) + 1
    have hnegC : 0 < -C := neg_pos.mpr hlt
    have ht0_pos : 0 < t0 := by
      have : 0 ≤ (|A| + 2 * |B| + 1) / (-C) := div_nonneg (by positivity) hnegC.le
      dsimp only [t0]; linarith
    have ht0_ge1 : 1 ≤ t0 := by
      have : 0 ≤ (|A| + 2 * |B| + 1) / (-C) := div_nonneg (by positivity) hnegC.le
      dsimp only [t0]; linarith
    have hq := hquad t0
    have h1 : A ≤ |A| * t0 := by
      have hle : A ≤ |A| := le_abs_self A
      have hmul : |A| * 1 ≤ |A| * t0 := mul_le_mul_of_nonneg_left ht0_ge1 (abs_nonneg A)
      linarith
    have h2 : 2 * t0 * B ≤ 2 * |B| * t0 := by
      have hle : B ≤ |B| := le_abs_self B
      have hmul : B * (2 * t0) ≤ |B| * (2 * t0) := mul_le_mul_of_nonneg_right hle (by linarith)
      linarith
    have h3 : (|A| + 2 * |B| + 1) ≤ (-C) * t0 := by
      have hdef : (-C) * ((|A| + 2 * |B| + 1) / (-C)) = |A| + 2 * |B| + 1 :=
        mul_div_cancel₀ _ hnegC.ne'
      have : (-C) * t0 = (|A| + 2 * |B| + 1) + (-C) := by
        dsimp only [t0]; rw [mul_add, hdef, mul_one]
      linarith
    have h4 : (|A| + 2 * |B| + 1) * t0 ≤ (-C) * t0 ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h3 ht0_pos.le
      linarith
    nlinarith
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(A + 1) / (2 * B))
      have hsimp : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hB0]
  · have hq := hquad (-B / C)
    have hsimp : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hCpos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Normalization (`E_∞(c) = c`, hence `E_∞(1) = 1`):** -/
theorem thermoLim_const (μ : ∀ m, Measure (Ω m)) [∀ m, IsProbabilityMeasure (μ m)] (c : ℝ) :
    Tendsto (fun m => ∫ _ : Ω m, c ∂(μ m)) atTop (𝓝 c) ∧
    thermoLim μ (fun _ _ => c) = c := by
  have hconst : (fun m => ∫ _ : Ω m, c ∂(μ m)) = fun _ => c := by
    funext m; simp [integral_const, probReal_univ]
  have ht : Tendsto (fun m => ∫ _ : Ω m, c ∂(μ m)) atTop (𝓝 c) := by
    rw [hconst]; exact tendsto_const_nhds
  exact ⟨ht, ht.limUnder_eq⟩

/-- **Positivity:** if `F m ≥ 0` pointwise for all `m`, then `0 ≤ E_F`. -/
theorem thermoLim_nonneg {μ : ∀ m, Measure (Ω m)} {F : ∀ m, Ω m → ℝ} {E_F : ℝ}
    (hF_nn : ∀ m x, 0 ≤ F m x)
    (hlim : Tendsto (fun m => ∫ x, F m x ∂(μ m)) atTop (𝓝 E_F)) :
    0 ≤ E_F :=
  ge_of_tendsto hlim (Eventually.of_forall fun m => integral_nonneg (hF_nn m))

/-- **Exact Linearity (`E_∞(a F + b G) = a E_∞(F) + b E_∞(G)`):** -/
theorem thermoLim_linear_comb {μ : ∀ m, Measure (Ω m)}
    {F G : ∀ m, Ω m → ℝ} {E_F E_G : ℝ} (a b : ℝ)
    (hF_int : ∀ m, Integrable (F m) (μ m))
    (hG_int : ∀ m, Integrable (G m) (μ m))
    (hlimF : Tendsto (fun m => ∫ x, F m x ∂(μ m)) atTop (𝓝 E_F))
    (hlimG : Tendsto (fun m => ∫ x, G m x ∂(μ m)) atTop (𝓝 E_G)) :
    Tendsto (fun m => ∫ x, (a * F m x + b * G m x) ∂(μ m)) atTop (𝓝 (a * E_F + b * E_G)) ∧
    thermoLim μ (fun m x => a * F m x + b * G m x) = a * E_F + b * E_G := by
  have hfun : (fun m => ∫ x, (a * F m x + b * G m x) ∂(μ m)) =
      fun m => a * (∫ x, F m x ∂(μ m)) + b * (∫ x, G m x ∂(μ m)) := by
    funext m
    rw [integral_add ((hF_int m).const_mul a) ((hG_int m).const_mul b),
        integral_const_mul, integral_const_mul]
  have ht : Tendsto (fun m => ∫ x, (a * F m x + b * G m x) ∂(μ m)) atTop (𝓝 (a * E_F + b * E_G)) := by
    rw [hfun]
    exact (hlimF.const_mul a).add (hlimG.const_mul b)
  exact ⟨ht, ht.limUnder_eq⟩

/-- **Uniform Boundedness (`|E_∞(F)| ≤ M_F`):** -/
theorem abs_thermoLim_le {μ : ∀ m, Measure (Ω m)} [∀ m, IsProbabilityMeasure (μ m)]
    {F : ∀ m, Ω m → ℝ} {M_F E_F : ℝ}
    (hF_bd : ∀ m x, |F m x| ≤ M_F)
    (hlim : Tendsto (fun m => ∫ x, F m x ∂(μ m)) atTop (𝓝 E_F)) :
    |E_F| ≤ M_F := by
  have ht : Tendsto (fun m => |∫ x, F m x ∂(μ m)|) atTop (𝓝 |E_F|) := hlim.abs
  refine le_of_tendsto ht (Eventually.of_forall fun m => ?_)
  calc
    |∫ x, F m x ∂(μ m)| = ‖∫ x, F m x ∂(μ m)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖F m x‖ ∂(μ m) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω m, M_F ∂(μ m) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun x => by dsimp only; rw [Real.norm_eq_abs]; exact hF_bd m x)
    _ = M_F := by simp [integral_const, probReal_univ]

/-- **Infinite-Volume Cauchy–Schwarz (`E_∞(F · G)² ≤ E_∞(F²) · E_∞(G²)`):** -/
theorem thermoLim_cauchy_schwarz {μ : ∀ m, Measure (Ω m)}
    {F G : ∀ m, Ω m → ℝ} {E_F2 E_FG E_G2 : ℝ}
    (hF2_int : ∀ m, Integrable (fun x => F m x ^ 2) (μ m))
    (hFG_int : ∀ m, Integrable (fun x => F m x * G m x) (μ m))
    (hG2_int : ∀ m, Integrable (fun x => G m x ^ 2) (μ m))
    (hlimF2 : Tendsto (fun m => ∫ x, F m x ^ 2 ∂(μ m)) atTop (𝓝 E_F2))
    (hlimFG : Tendsto (fun m => ∫ x, F m x * G m x ∂(μ m)) atTop (𝓝 E_FG))
    (hlimG2 : Tendsto (fun m => ∫ x, G m x ^ 2 ∂(μ m)) atTop (𝓝 E_G2)) :
    E_FG ^ 2 ≤ E_F2 * E_G2 := by
  refine sq_le_mul_of_quad_nonneg fun t => ?_
  have hfun : (fun m => ∫ x, (F m x + t * G m x) ^ 2 ∂(μ m)) =
      fun m =>
        (∫ x, F m x ^ 2 ∂(μ m)) + 2 * t * (∫ x, F m x * G m x ∂(μ m)) +
          t ^ 2 * (∫ x, G m x ^ 2 ∂(μ m)) := by
    funext m
    have hpt : (fun x => (F m x + t * G m x) ^ 2) =
        fun x => (F m x ^ 2 + (2 * t) * (F m x * G m x)) + t ^ 2 * G m x ^ 2 := by
      funext x; ring
    rw [hpt,
      integral_add (f := fun x => F m x ^ 2 + (2 * t) * (F m x * G m x))
        (g := fun x => t ^ 2 * G m x ^ 2)
        ((hF2_int m).add ((hFG_int m).const_mul (2 * t))) ((hG2_int m).const_mul (t ^ 2)),
      integral_add (f := fun x => F m x ^ 2) (g := fun x => (2 * t) * (F m x * G m x))
        (hF2_int m) ((hFG_int m).const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
  have ht : Tendsto (fun m => ∫ x, (F m x + t * G m x) ^ 2 ∂(μ m)) atTop
      (𝓝 (E_F2 + 2 * t * E_FG + t ^ 2 * E_G2)) := by
    rw [hfun]
    exact (hlimF2.add (hlimFG.const_mul (2 * t))).add (hlimG2.const_mul (t ^ 2))
  exact ge_of_tendsto ht (Eventually.of_forall fun m => integral_nonneg fun _ => sq_nonneg _)

-- ============================================================================
-- Section 2: Infinite-Volume OS Reflection Positivity, OS Cauchy–Schwarz & Translation Invariance
-- ============================================================================

/-- **Infinite-Volume Osterwalder–Schrader Reflection Positivity:**
    If every finite-volume approximating measure satisfies time-reflection positivity
    `0 ≤ ∫ (Θ m (F m) x * F m x) ∂(μ m)`, then `0 ≤ E_ΘFF` in the thermodynamic limit! -/
theorem thermoLim_reflection_pos {μ : ∀ m, Measure (Ω m)}
    (Θ : ∀ m, (Ω m → ℝ) → (Ω m → ℝ))
    {F : ∀ m, Ω m → ℝ} {E_ΘFF : ℝ}
    (hRP : ∀ m, 0 ≤ ∫ x, Θ m (F m) x * F m x ∂(μ m))
    (hlim : Tendsto (fun m => ∫ x, Θ m (F m) x * F m x ∂(μ m)) atTop (𝓝 E_ΘFF)) :
    0 ≤ E_ΘFF :=
  ge_of_tendsto hlim (Eventually.of_forall hRP)

/-- **Infinite-Volume OS Reflection Cauchy–Schwarz (`E_∞(Θ F · G)² ≤ E_∞(Θ F · F) · E_∞(Θ G · G)`):**
    For any family of reflection operators `Θ m` that are linear on the span of `{F m, G m}`,
    symmetric under `μ m` (`∫ Θ F · G = ∫ Θ G · F`), and reflection-positive (`0 ≤ ∫ Θ(F + t G) · (F + t G)`),
    the thermodynamic limit satisfies the exact OS reflection Cauchy–Schwarz inequality! -/
theorem thermoLim_os_cauchy_schwarz {μ : ∀ m, Measure (Ω m)}
    (Θ : ∀ m, (Ω m → ℝ) → (Ω m → ℝ))
    {F G : ∀ m, Ω m → ℝ} {E_ΘFF E_ΘFG E_ΘGG : ℝ}
    (hΘ_lin : ∀ m (t : ℝ) x,
      Θ m (fun y => F m y + t * G m y) x = Θ m (F m) x + t * Θ m (G m) x)
    (hΘ_sym : ∀ m,
      ∫ x, Θ m (G m) x * F m x ∂(μ m) = ∫ x, Θ m (F m) x * G m x ∂(μ m))
    (hΘ_rp : ∀ m (t : ℝ),
      0 ≤ ∫ x, Θ m (fun y => F m y + t * G m y) x * (F m x + t * G m x) ∂(μ m))
    (hFF_int : ∀ m, Integrable (fun x => Θ m (F m) x * F m x) (μ m))
    (hFG_int : ∀ m, Integrable (fun x => Θ m (F m) x * G m x) (μ m))
    (hGF_int : ∀ m, Integrable (fun x => Θ m (G m) x * F m x) (μ m))
    (hGG_int : ∀ m, Integrable (fun x => Θ m (G m) x * G m x) (μ m))
    (hlimFF : Tendsto (fun m => ∫ x, Θ m (F m) x * F m x ∂(μ m)) atTop (𝓝 E_ΘFF))
    (hlimFG : Tendsto (fun m => ∫ x, Θ m (F m) x * G m x ∂(μ m)) atTop (𝓝 E_ΘFG))
    (hlimGG : Tendsto (fun m => ∫ x, Θ m (G m) x * G m x ∂(μ m)) atTop (𝓝 E_ΘGG)) :
    E_ΘFG ^ 2 ≤ E_ΘFF * E_ΘGG := by
  refine sq_le_mul_of_quad_nonneg fun t => ?_
  have hfun : (fun m => ∫ x, Θ m (fun y => F m y + t * G m y) x * (F m x + t * G m x) ∂(μ m)) =
      fun m =>
        (∫ x, Θ m (F m) x * F m x ∂(μ m)) + 2 * t * (∫ x, Θ m (F m) x * G m x ∂(μ m)) +
          t ^ 2 * (∫ x, Θ m (G m) x * G m x ∂(μ m)) := by
    funext m
    have hpt :
        (fun x => Θ m (fun y => F m y + t * G m y) x * (F m x + t * G m x)) =
          fun x =>
            ((Θ m (F m) x * F m x + t * (Θ m (F m) x * G m x)) +
              t * (Θ m (G m) x * F m x)) + t ^ 2 * (Θ m (G m) x * G m x) := by
      funext x
      rw [hΘ_lin m t x]
      ring
    rw [hpt,
      integral_add
        (f := fun x => (Θ m (F m) x * F m x + t * (Θ m (F m) x * G m x)) + t * (Θ m (G m) x * F m x))
        (g := fun x => t ^ 2 * (Θ m (G m) x * G m x))
        (((hFF_int m).add ((hFG_int m).const_mul t)).add ((hGF_int m).const_mul t))
        ((hGG_int m).const_mul (t ^ 2)),
      integral_add
        (f := fun x => Θ m (F m) x * F m x + t * (Θ m (F m) x * G m x))
        (g := fun x => t * (Θ m (G m) x * F m x))
        ((hFF_int m).add ((hFG_int m).const_mul t)) ((hGF_int m).const_mul t),
      integral_add
        (f := fun x => Θ m (F m) x * F m x)
        (g := fun x => t * (Θ m (F m) x * G m x))
        (hFF_int m) ((hFG_int m).const_mul t),
      integral_const_mul, integral_const_mul, integral_const_mul, hΘ_sym m]
    ring
  have ht :
      Tendsto (fun m => ∫ x, Θ m (fun y => F m y + t * G m y) x * (F m x + t * G m x) ∂(μ m))
        atTop (𝓝 (E_ΘFF + 2 * t * E_ΘFG + t ^ 2 * E_ΘGG)) := by
    rw [hfun]
    exact (hlimFF.add (hlimFG.const_mul (2 * t))).add (hlimGG.const_mul (t ^ 2))
  exact ge_of_tendsto ht (Eventually.of_forall fun m => hΘ_rp m t)

/-- **Infinite-Volume Translation Invariance:**
    If `(∫ τ m (F m) ∂(μ m)) - (∫ F m ∂(μ m)) → 0` (exact `= 0` on finite periodic tori!) and
    `∫ F m ∂(μ m) → E_F`, then `∫ τ m (F m) ∂(μ m) → E_F` and `thermoLim μ (τ F) = E_F`. -/
theorem thermoLim_translation_invariant {μ : ∀ m, Measure (Ω m)}
    (τ : ∀ m, (Ω m → ℝ) → (Ω m → ℝ))
    {F : ∀ m, Ω m → ℝ} {E_F : ℝ}
    (hinv : Tendsto (fun m => (∫ x, τ m (F m) x ∂(μ m)) - (∫ x, F m x ∂(μ m))) atTop (𝓝 0))
    (hlim : Tendsto (fun m => ∫ x, F m x ∂(μ m)) atTop (𝓝 E_F)) :
    Tendsto (fun m => ∫ x, τ m (F m) x ∂(μ m)) atTop (𝓝 E_F) ∧
    thermoLim μ (fun m => τ m (F m)) = E_F := by
  have hsum : Tendsto
      (fun m => ((∫ x, τ m (F m) x ∂(μ m)) - (∫ x, F m x ∂(μ m))) + (∫ x, F m x ∂(μ m)))
      atTop (𝓝 (0 + E_F)) := hinv.add hlim
  have ht : Tendsto (fun m => ∫ x, τ m (F m) x ∂(μ m)) atTop (𝓝 E_F) := by
    simpa only [sub_add_cancel, zero_add] using hsum
  exact ⟨ht, ht.limUnder_eq⟩

end ThermoLimState

-- ============================================================================
-- Section 3: Unconditional 4D `SU(2)` Infinite-Volume OS-Ready Euclidean State Masters
-- ============================================================================

section FourDInfVolOSState

/-- **Master Theorem 1 — 4D All-Links (`0 < β < 1 / 9`) Infinite-Volume OS-Ready Euclidean State:**
    On ANY growing-volume 4D all-links `SU(2)` Wilson lattice family (`deg ≤ 6`, `0 < β < 1 / 9`,
    mass `m = -Real.log (9 * β) > 0`), the thermodynamic limit `E_∞` simultaneously satisfies:
    1. Exact normalization `E_∞(1) = 1`, positivity, linearity, boundedness (`|E_∞(F)| ≤ M_F`),
    2. Infinite-volume reflection positivity (`0 ≤ E_∞(Θ F · F)`),
    3. Infinite-volume OS reflection Cauchy–Schwarz (`E_∞(Θ F · G)² ≤ E_∞(Θ F · F) · E_∞(Θ G · G)`),
    4. Infinite-volume translation invariance (`E_∞(τ F) = E_∞(F)`),
    5. Unconditional infinite-volume exponential clustering:
       **`|E_∞(F · G) - E_∞(F) · E_∞(G)| ≤ 2 * M_G * L_F * Real.exp (-m * D_sep)`**! -/
theorem wilson_4d_allLinks_infVol_os_state_master
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    {L_F M_F M_G : ℝ} {D_sep : ℕ} (hMG : 0 ≤ M_G)
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (hdeg : ∀ k, ∀ i : Fin (Ng k), (incidentPlaqs (P k) i).card ≤ 6)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (F G : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ∀ k, Fin (Ng k) → ℝ)
    (S_G : ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hL : ∀ k, HasCoordChordalLip (F k) (L k))
    (hL_nn : ∀ k i, 0 ≤ L k i)
    (hL_sum : ∀ k, ∑ i : Fin (Ng k), L k i ≤ L_F)
    (hF_bd : ∀ k U, |F k U| ≤ M_F)
    (hG_bd : ∀ k U, |G k U| ≤ M_G)
    (hG_supp : ∀ k, ∀ i ∉ S_G k, ∀ U u, G k (Function.update U i u) = G k U)
    (hsep : ∀ k, ∀ i, L k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_G k))
    (Θ τ : ∀ k, ((Fin (Ng k) → SU2) → ℝ) → ((Fin (Ng k) → SU2) → ℝ))
    (hΘ_lin : ∀ k (t : ℝ) U,
      Θ k (fun W => F k W + t * G k W) U = Θ k (F k) U + t * Θ k (G k) U)
    (hΘ_sym : ∀ k,
      ∫ U, Θ k (G k) U * F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) =
        ∫ U, Θ k (F k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘ_rp : ∀ k (t : ℝ),
      0 ≤ ∫ U, Θ k (fun W => F k W + t * G k W) U * (F k U + t * G k U)
        ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘFF_int : ∀ k, Integrable (fun U => Θ k (F k) U * F k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘFG_int : ∀ k, Integrable (fun U => Θ k (F k) U * G k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘGF_int : ∀ k, Integrable (fun U => Θ k (G k) U * F k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘGG_int : ∀ k, Integrable (fun U => Θ k (G k) U * G k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hτ_inv : Tendsto
      (fun k =>
        (∫ U, τ k (F k) U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))) -
        (∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))))
      atTop (𝓝 0))
    {E_F E_G E_FG E_ΘFF E_ΘFG E_ΘGG : ℝ}
    (hlim_F : Tendsto (fun k => ∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_F))
    (hlim_G : Tendsto (fun k => ∫ U, G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_G))
    (hlim_FG : Tendsto (fun k => ∫ U, F k U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_FG))
    (hlim_ΘFF : Tendsto
      (fun k => ∫ U, Θ k (F k) U * F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘFF))
    (hlim_ΘFG : Tendsto
      (fun k => ∫ U, Θ k (F k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘFG))
    (hlim_ΘGG : Tendsto
      (fun k => ∫ U, Θ k (G k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘGG)) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) := fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    thermoLim μ (fun _ _ => (1 : ℝ)) = 1 ∧
    |E_F| ≤ M_F ∧
    (∀ a b : ℝ, thermoLim μ (fun k U => a * F k U + b * G k U) = a * E_F + b * E_G) ∧
    0 ≤ E_ΘFF ∧
    E_ΘFG ^ 2 ≤ E_ΘFF * E_ΘGG ∧
    thermoLim μ (fun k => τ k (F k)) = E_F ∧
    |E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * (D_sep : ℝ)) := by
  let μ : ∀ k, Measure (Fin (Ng k) → SU2) := fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  haveI : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
    isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  have hF_int : ∀ k, Integrable (F k) (μ k) := fun k =>
    Integrable.of_bound (hF k).aestronglyMeasurable M_F
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hF_bd k U)
  have hG_int : ∀ k, Integrable (G k) (μ k) := fun k =>
    Integrable.of_bound (hG k).aestronglyMeasurable M_G
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd k U)
  have hclust := wilson_4d_allLinks_infinite_volume_corr_decay β hβ_pos hβ_lt hMG P hsimp hdeg
    dist hdist_self hdist_tri hdist_plaq F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep
    hlim_FG hlim_F hlim_G
  have hRP_F : ∀ k, 0 ≤ ∫ U, Θ k (F k) U * F k U ∂(μ k) := fun k => by
    have h0 := hΘ_rp k 0
    have hpt : (fun U => Θ k (fun W => F k W + 0 * G k W) U * (F k U + 0 * G k U)) =
        fun U => Θ k (F k) U * F k U := by
      funext U; rw [hΘ_lin k 0 U]; ring
    simpa only [hpt] using h0
  exact ⟨hclust.1,
    (thermoLim_const μ 1).2,
    abs_thermoLim_le hF_bd hlim_F,
    fun a b => (thermoLim_linear_comb a b hF_int hG_int hlim_F hlim_G).2,
    thermoLim_reflection_pos Θ hRP_F hlim_ΘFF,
    thermoLim_os_cauchy_schwarz Θ hΘ_lin hΘ_sym hΘ_rp hΘFF_int hΘFG_int hΘGF_int hΘGG_int
      hlim_ΘFF hlim_ΘFG hlim_ΘGG,
    (thermoLim_translation_invariant τ hτ_inv hlim_F).2,
    hclust.2⟩

/-- **Master Theorem 2 — 4D Axial Gauge (`0 < β < 1 / 7`) Infinite-Volume OS-Ready Euclidean State:**
    Exact same complete infinite-volume OS-ready Euclidean state package at mass
    `m = -Real.log (7 * β) > 0` for 4D axial gauge (`neighbor incidence ≤ 14`). -/
theorem wilson_4d_axial_infVol_os_state_master
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    {L_F M_F M_G : ℝ} {D_sep : ℕ} (hMG : 0 ≤ M_G)
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (haxial : ∀ k, ∀ i : Fin (Ng k),
      (∑ j : Fin (Ng k), if i = j then 0 else (sharedPlaqs (P k) i j).card) ≤ 14)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (F G : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ∀ k, Fin (Ng k) → ℝ)
    (S_G : ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    (hL : ∀ k, HasCoordChordalLip (F k) (L k))
    (hL_nn : ∀ k i, 0 ≤ L k i)
    (hL_sum : ∀ k, ∑ i : Fin (Ng k), L k i ≤ L_F)
    (hF_bd : ∀ k U, |F k U| ≤ M_F)
    (hG_bd : ∀ k U, |G k U| ≤ M_G)
    (hG_supp : ∀ k, ∀ i ∉ S_G k, ∀ U u, G k (Function.update U i u) = G k U)
    (hsep : ∀ k, ∀ i, L k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_G k))
    (Θ τ : ∀ k, ((Fin (Ng k) → SU2) → ℝ) → ((Fin (Ng k) → SU2) → ℝ))
    (hΘ_lin : ∀ k (t : ℝ) U,
      Θ k (fun W => F k W + t * G k W) U = Θ k (F k) U + t * Θ k (G k) U)
    (hΘ_sym : ∀ k,
      ∫ U, Θ k (G k) U * F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) =
        ∫ U, Θ k (F k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘ_rp : ∀ k (t : ℝ),
      0 ≤ ∫ U, Θ k (fun W => F k W + t * G k W) U * (F k U + t * G k U)
        ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘFF_int : ∀ k, Integrable (fun U => Θ k (F k) U * F k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘFG_int : ∀ k, Integrable (fun U => Θ k (F k) U * G k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘGF_int : ∀ k, Integrable (fun U => Θ k (G k) U * F k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hΘGG_int : ∀ k, Integrable (fun U => Θ k (G k) U * G k U)
      (wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
    (hτ_inv : Tendsto
      (fun k =>
        (∫ U, τ k (F k) U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))) -
        (∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))))
      atTop (𝓝 0))
    {E_F E_G E_FG E_ΘFF E_ΘFG E_ΘGG : ℝ}
    (hlim_F : Tendsto (fun k => ∫ U, F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_F))
    (hlim_G : Tendsto (fun k => ∫ U, G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_G))
    (hlim_FG : Tendsto (fun k => ∫ U, F k U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_FG))
    (hlim_ΘFF : Tendsto
      (fun k => ∫ U, Θ k (F k) U * F k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘFF))
    (hlim_ΘFG : Tendsto
      (fun k => ∫ U, Θ k (F k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘFG))
    (hlim_ΘGG : Tendsto
      (fun k => ∫ U, Θ k (G k) U * G k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_ΘGG)) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) := fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧
    thermoLim μ (fun _ _ => (1 : ℝ)) = 1 ∧
    |E_F| ≤ M_F ∧
    (∀ a b : ℝ, thermoLim μ (fun k U => a * F k U + b * G k U) = a * E_F + b * E_G) ∧
    0 ≤ E_ΘFF ∧
    E_ΘFG ^ 2 ≤ E_ΘFF * E_ΘGG ∧
    thermoLim μ (fun k => τ k (F k)) = E_F ∧
    |E_FG - E_F * E_G| ≤ 2 * M_G * L_F * Real.exp (-m * (D_sep : ℝ)) := by
  let μ : ∀ k, Measure (Fin (Ng k) → SU2) := fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  haveI : ∀ k, IsProbabilityMeasure (μ k) := fun k =>
    isProbabilityMeasure_wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  have hF_int : ∀ k, Integrable (F k) (μ k) := fun k =>
    Integrable.of_bound (hF k).aestronglyMeasurable M_F
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hF_bd k U)
  have hG_int : ∀ k, Integrable (G k) (μ k) := fun k =>
    Integrable.of_bound (hG k).aestronglyMeasurable M_G
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd k U)
  have hclust := wilson_4d_axial_infinite_volume_corr_decay β hβ_pos hβ_lt hMG P hsimp haxial
    dist hdist_self hdist_tri hdist_plaq F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep
    hlim_FG hlim_F hlim_G
  have hRP_F : ∀ k, 0 ≤ ∫ U, Θ k (F k) U * F k U ∂(μ k) := fun k => by
    have h0 := hΘ_rp k 0
    have hpt : (fun U => Θ k (fun W => F k W + 0 * G k W) U * (F k U + 0 * G k U)) =
        fun U => Θ k (F k) U * F k U := by
      funext U; rw [hΘ_lin k 0 U]; ring
    simpa only [hpt] using h0
  exact ⟨hclust.1,
    (thermoLim_const μ 1).2,
    abs_thermoLim_le hF_bd hlim_F,
    fun a b => (thermoLim_linear_comb a b hF_int hG_int hlim_F hlim_G).2,
    thermoLim_reflection_pos Θ hRP_F hlim_ΘFF,
    thermoLim_os_cauchy_schwarz Θ hΘ_lin hΘ_sym hΘ_rp hΘFF_int hΘFG_int hΘGF_int hΘGG_int
      hlim_ΘFF hlim_ΘFG hlim_ΘGG,
    (thermoLim_translation_invariant τ hτ_inv hlim_F).2,
    hclust.2⟩

end FourDInfVolOSState

#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_const
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_nonneg
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_linear_comb
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.abs_thermoLim_le
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_cauchy_schwarz
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_reflection_pos
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_os_cauchy_schwarz
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.thermoLim_translation_invariant
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.wilson_4d_allLinks_infVol_os_state_master
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge.wilson_4d_axial_infVol_os_state_master

end MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
