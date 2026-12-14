/-
  MathIR/YM/SU2GaugeFixedFreeEnergyAndChessboardBridge.lean
  ---------------------------------------------------------
  Sharp `8 r²` Chord-Radius Weak-Coupling Free-Energy Lower Bound, Maximal-Tree
  Gauge-Fixed Entropy Reduction (`6 log β` → `(9/2) log β` per site on 4D lattices),
  and Weak-Coupling Discharge of the Chessboard Free-Energy Hypothesis `κ(β)`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Addresses Priorities A, B, C, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D):
  - Sharpens the weak-coupling `smallFieldZ` lower bound from `SU2SmallFieldHaarVolumeBridge`
    in chord-radius parametrization `‖u - 1‖ ≤ r`, obtaining the exact `8 r²` plaquette
    defect bound and `(1 / (8 π √2)) r³` Haar volume lower bound.
  - Combines the `8 r²` ball bound with exact maximal-tree gauge fixing
    (`SU2MaximalTreeAndExact2DWilson.wilsonZ_maximalTree_reduction`) to eliminate `V - 1`
    pure-gauge tree links on a 4D periodic lattice, reducing the logarithmic entropy density
    from `6 log β` per site down to `(9/2 + 3/(2V)) log β` per site (strictly beating the
    unfixed coefficient by `(3/2)(1 - 1/V) log β` for every `V ≥ 2, β > 1`).
  - Discharges the weak-coupling free-energy density hypothesis `κ(β)` of
    `WilsonChessboardLargeFieldBridge`: proves constructively (with an explicit closed-form
    `β₀ ≥ 1`) that linear defect energy `β * ε * c_p` strictly dominates the gauge-fixed
    logarithmic entropy `κ_gf(β)` for all `β ≥ β₀` (both with sharp `V`-dependent `β₀`
    and with a volume-uniform `β₀` independent of `V`).

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact `8 r²` Plaquette Bound & Unfixed Weak-Coupling Free-Energy Density Bound:**
     - `su2Ball r := su2Cap (r ^ 2 / 2)`, with `mem_su2Ball_iff_norm_le` (`u ∈ su2Ball r ↔ ‖u.val - 1‖ ≤ r`
       for `0 ≤ r`) and `one_mem_su2Ball`.
     - `plaqHolonomy_defect_le_eight_mul_r_sq`: if `∀ e, U e ∈ su2Ball r`, then
       `∀ p, 1 - halfTr (plaqHolonomy L U p) ≤ 8 * r ^ 2`.
     - `su2Ball_measure_ge`: for `0 < r ≤ 1`,
       `(1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3 ≤ (μH (su2Ball r)).toReal`.
     - `smallFieldZ_unfixed_ball_lower_bound`: for `0 ≤ β`, `0 < r ≤ 1`,
       `exp(-8 * β * L.P * r²) * ((1 / (8 π √2)) * r³) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`.
     - `neg_log_smallFieldZ_unfixed_le`: choosing `r = 1 / (2 √β)` for `β ≥ 1`,
       `-log (smallFieldZ β L ...) ≤ (3/2) * L.E * log β + 2 * L.P + L.E * log (64 π √2)`.
     - `neg_log_smallFieldZ_4d_unfixed_per_site`: on a 4D lattice (`L.E = 4 V`, `L.P = 6 V`, `V > 0`),
       `-(1/V) * log (smallFieldZ β L ...) ≤ 6 * log β + 12 + 4 * log (64 π √2)`.
  2. **Maximal-Tree Gauge-Fixed Entropy Reduction (`6 log β` → `(9/2) log β` per site):**
     - `smallFieldZ_maximalTree_reduction`: exact reduction of `smallFieldZ β L` to the
       non-tree integral over `{e // ¬ isTree e}` via `wilsonZ_maximalTree_reduction`.
     - `smallFieldZ_gaugeFixed_lower_bound` (for any `TreeGaugeFixing` and any `RootedForest`):
       reduces the Haar volume exponent from `L.E` to `E_phys := (Finset.univ.filter (fun e => ¬ isTree e)).card`.
     - `neg_log_smallFieldZ_gaugeFixed_le`: for `β ≥ 1`,
       `-log (smallFieldZ β L ...) ≤ (3/2) * E_phys * log β + 2 * L.P + E_phys * log (64 π √2)`.
     - `neg_log_smallFieldZ_4d_gaugeFixed_per_site`: on a 4D lattice (`L.E = 4 V`, `L.P = 6 V`,
       spanning tree with `V - 1` edges so `E_phys = 3 V + 1`),
       `-(1/V) * log (smallFieldZ β L ...) ≤ (9/2 + 3/(2V)) * log β + 12 + (3 + 1/V) * log (64 π √2)`.
     - `gaugeFixed_beats_unfixed_entropy_coeff`: exact identity showing a strict per-site
       improvement of `(3/2) * (1 - 1/V) * log β > 0` for all `V ≥ 2, β > 1`.
  3. **Weak-Coupling Discharge of the Chessboard Free-Energy Hypothesis `κ(β)`:**
     - `linear_beta_beats_log_entropy`: elementary closed-form threshold
       `betaThreshold A B C := max 1 ((4 / A) * (B * log (4 * B / A) + C))`
       such that `B * log β + C ≤ (A / 2) * β` and `(A / 2) * β ≤ A * β - (B * log β + C)`
       for all `β ≥ betaThreshold A B C`.
     - `chessboard_weak_coupling_kappa_discharged`: for any `ε > 0`, `c_p > 0`, and `V ≥ 1`,
       produces an explicit `β₀ ≥ 1` such that for all `β ≥ β₀`:
       (a) `1 / smallFieldZ β L ≤ exp (kappaGaugeFixed4D V β * V)`, and
       (b) `0 < (1/2) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β`.
     - `chessboard_weak_coupling_kappa_discharged_uniform`: same discharge with a
       **volume-independent** threshold `β₀ ≥ 1` valid simultaneously for all `V ≥ 1`.

  `what_it_does_not_establish`:
  - Does NOT prove `HasWeylSemicircleLaw canonicalHaarSU2` inside this module; the
    gauge-fixed theorems take a bi-invariant probability measure `μH` satisfying
    `HasWeylSemicircleLaw μH` as explicit hypotheses (the identification of `canonicalHaarSU2`
    with `s3HypersphericalMeasure` is tracked separately in `SU2HaarWeylPushforwardBridge` /
    `SU2HopfHaarWeylFormulaBridge`).
  - Does NOT construct an explicit 4D periodic torus `RootedForest` with `V - 1` edges inside
    this file; it takes any `RootedForest L isTree` satisfying `(Finset.univ.filter isTree).card = V - 1`
    on any lattice with `L.E = 4 * V, L.P = 6 * V`.
  - Does NOT optimize the `O(1)` additive constant `12 + (3 + 1/V) * log (64 π √2)` to the
    exact 3D Gaussian determinant `(2π/β)^(3/2)` or prove the existence of the infinite-volume
    free-energy limit `lim_{V → ∞} (1/V) log Z_{β,V}`.
  - Does NOT establish the 4D continuum limit (`a ↓ 0`) or the 4D Yang–Mills mass gap
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2SmallFieldHaarVolumeBridge
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set Filter
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2SmallFieldHaarVolume
open MathIR.YM.SU2MaximalTreeAndExact2DWilson

namespace MathIR.YM.SU2GaugeFixedFreeEnergy

noncomputable section

-- ============================================================================
-- Section 1: Exact `8 r²` Plaquette Bound in Chord-Radius Parametrization
--            & Unfixed Weak-Coupling Free-Energy Density Bound
-- ============================================================================

/-- Chord-radius `r`-ball around `1 ∈ SU(2)`:
    `su2Ball r = su2Cap (r ^ 2 / 2) = { u : SU2 | 1 - halfTr u ≤ r ^ 2 / 2 }`.
    Since `‖u.val - 1‖² = 2 * (1 - halfTr u)`, for `r ≥ 0` this is identically
    `{ u : SU2 | ‖u.val - 1‖ ≤ r }`. -/
def su2Ball (r : ℝ) : Set SU2 :=
  su2Cap (r ^ 2 / 2)

lemma measurableSet_su2Ball (r : ℝ) : MeasurableSet (su2Ball r) :=
  measurableSet_su2Cap (r ^ 2 / 2)

lemma mem_su2Ball_iff (r : ℝ) (u : SU2) :
    u ∈ su2Ball r ↔ 1 - halfTr u ≤ r ^ 2 / 2 :=
  Iff.rfl

/-- Exact equivalence `u ∈ su2Ball r ↔ ‖u.val - 1‖ ≤ r` for `0 ≤ r`. -/
lemma mem_su2Ball_iff_norm_le {r : ℝ} (hr : 0 ≤ r) (u : SU2) :
    u ∈ su2Ball r ↔ ‖u.val - 1‖ ≤ r := by
  rw [mem_su2Ball_iff]
  have hsq : ‖u.val - 1‖ ^ 2 = 2 * (1 - halfTr u) := su2_norm_sub_one_sq u
  constructor
  · intro h
    have h2 : ‖u.val - 1‖ ^ 2 ≤ r ^ 2 := by linarith
    nlinarith [norm_nonneg (u.val - 1)]
  · intro h
    have h2 : ‖u.val - 1‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith

/-- The identity element `1 : SU2` lies in `su2Ball r` for every `r : ℝ`. -/
lemma one_mem_su2Ball (r : ℝ) : (1 : SU2) ∈ su2Ball r := by
  rw [mem_su2Ball_iff, halfTr_one, sub_self]
  positivity

/-- **Exact `8 r²` Plaquette Defect Bound in Chord-Radius Parametrization:**
    If every link satisfies `U e ∈ su2Ball r` (i.e. `‖(U e).val - 1‖ ≤ r`), then every
    4-link plaquette holonomy satisfies `1 - halfTr (plaqHolonomy L U p) ≤ 8 * r ^ 2`. -/
theorem plaqHolonomy_defect_le_eight_mul_r_sq (L : FiniteLattice) (U : GaugeConfig L.E)
    (r : ℝ) (hU : ∀ e : Fin L.E, U e ∈ su2Ball r) (p : Fin L.P) :
    1 - halfTr (plaqHolonomy L U p) ≤ 8 * r ^ 2 := by
  have h16 := plaqHolonomy_defect_le_sixteen_mul L U (r := r ^ 2 / 2) (by positivity) hU p
  linarith

/-- **Exact `r³` Haar Volume Lower Bound for `su2Ball r`:**
    For any probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    and any `0 < r ≤ 1`,
    `(1 / (8 * π * √2)) * r ^ 3 ≤ (μH (su2Ball r)).toReal`. -/
theorem su2Ball_measure_ge (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLaw : HasWeylSemicircleLaw μH) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3 ≤ (μH (su2Ball r)).toReal := by
  have hδ0 : 0 < r ^ 2 / 2 := by positivity
  have hδ1 : r ^ 2 / 2 ≤ 1 := by nlinarith
  have hcap := su2Cap_measure_ge μH hLaw hδ0 hδ1
  have hEq :
      (1 / (4 * Real.pi)) * ((r ^ 2 / 2) * Real.sqrt (r ^ 2 / 2)) =
        (1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3 := by
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0.le]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hpi_ne, hsq2_ne]
    ring
  rw [hEq] at hcap
  exact hcap

/-- **Sharp `8 r²` Unfixed Lower Bound on `smallFieldZ`:**
    For `0 ≤ β` and `0 < r ≤ 1`,
    `exp(-8 * β * L.P * r²) * ((1 / (8 * π * √2)) * r³) ^ L.E ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`. -/
theorem smallFieldZ_unfixed_ball_lower_bound {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ L.E ≤
      smallFieldZ β L (prodHaarMeasure L.E μH) := by
  have hsub :
      Set.pi Set.univ (fun _ : Fin L.E => su2Ball r) ⊆
        { U : GaugeConfig L.E | wilsonDefect L U ≤ 8 * (L.P : ℝ) * r ^ 2 } := by
    intro U hU
    change wilsonDefect L U ≤ 8 * (L.P : ℝ) * r ^ 2
    unfold wilsonDefect
    calc
      ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L U p))
          ≤ ∑ _p : Fin L.P, (8 * r ^ 2) :=
            Finset.sum_le_sum fun p _ =>
              plaqHolonomy_defect_le_eight_mul_r_sq L U r (fun e => hU e (Set.mem_univ e)) p
      _ = 8 * (L.P : ℝ) * r ^ 2 := by simp; ring
  have hmono :
      (prodHaarMeasure L.E μH (Set.pi Set.univ (fun _ : Fin L.E => su2Ball r))).toReal ≤
        (prodHaarMeasure L.E μH { U | wilsonDefect L U ≤ 8 * (L.P : ℝ) * r ^ 2 }).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hpi :
      (prodHaarMeasure L.E μH (Set.pi Set.univ (fun _ : Fin L.E => su2Ball r))).toReal =
        ((μH (su2Ball r)).toReal) ^ L.E := by
    unfold prodHaarMeasure
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [hpi] at hmono
  have hpow :
      ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ L.E ≤ ((μH (su2Ball r)).toReal) ^ L.E :=
    pow_le_pow_left₀ (by positivity) (su2Ball_measure_ge μH hLaw hr0 hr1) L.E
  have hvol :
      ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ L.E ≤
        (prodHaarMeasure L.E μH { U | wilsonDefect L U ≤ 8 * (L.P : ℝ) * r ^ 2 }).toReal :=
    le_trans hpow hmono
  have hball := smallFieldZ_ge_exp_mul_ball_vol hβ L (prodHaarMeasure L.E μH) (8 * (L.P : ℝ) * r ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hvol (Real.exp_pos (-β * (8 * (L.P : ℝ) * r ^ 2))).le
  have hexp_eq : -β * (8 * (L.P : ℝ) * r ^ 2) = -8 * β * (L.P : ℝ) * r ^ 2 := by ring
  rw [hexp_eq] at hmul hball
  exact le_trans hmul hball

/-- Shared logarithm helper converting the `8 r²` ball lower bound at `r = 1 / (2 √β)`
    into the explicit `-log Z` free-energy upper bound for any link count `N : ℕ`. -/
private lemma neg_log_le_of_ball_bound {β Z : ℝ} (hβ : 1 ≤ β) (P N : ℕ)
    (hbound :
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        Real.exp (-8 * β * (P : ℝ) * r ^ 2) *
          ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^ N ≤ Z) :
    -Real.log Z ≤
      (3 / 2 : ℝ) * (N : ℝ) * Real.log β + 2 * (P : ℝ) +
        (N : ℝ) * Real.log (64 * Real.pi * Real.sqrt 2) := by
  have hβ0 : 0 < β := by linarith
  have hsqβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqβ_ge1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / (2 * Real.sqrt β)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hZ_ge := hbound r hr0 hr1
  have hexp_eval : -8 * β * (P : ℝ) * r ^ 2 = -2 * (P : ℝ) := by
    simp only [r, div_pow, one_pow, mul_pow, Real.sq_sqrt hβ0.le]
    have hβ_ne : β ≠ 0 := hβ0.ne'
    field_simp [hβ_ne]
    ring
  have hfac_eval :
      (1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3 =
        (64 * Real.pi * Real.sqrt 2 * (β * Real.sqrt β))⁻¹ := by
    have hr3 : r ^ 3 = 1 / (8 * (β * Real.sqrt β)) := by
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
      simp only [r, div_pow, one_pow]
      have hcube : (2 * Real.sqrt β) ^ 3 = 8 * (β * Real.sqrt β) := by
        calc
          (2 * Real.sqrt β) ^ 3 = 8 * (Real.sqrt β ^ 2 * Real.sqrt β) := by ring
          _ = 8 * (β * Real.sqrt β) := by rw [hsq]
      rw [hcube]
    rw [hr3]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hβ_ne : β ≠ 0 := hβ0.ne'
    have hsqβ_ne : Real.sqrt β ≠ 0 := hsqβ_pos.ne'
    field_simp [hpi_ne, hsq2_ne, hβ_ne, hsqβ_ne]
    ring
  rw [hexp_eval, hfac_eval] at hZ_ge
  set C₀ : ℝ := 64 * Real.pi * Real.sqrt 2
  have hC0_pos : 0 < C₀ := by positivity
  have hbase_pos : 0 < (C₀ * (β * Real.sqrt β))⁻¹ := by positivity
  have hlhs_pos : 0 < Real.exp (-2 * (P : ℝ)) * ((C₀ * (β * Real.sqrt β))⁻¹) ^ N := by positivity
  have hlog_mono :
      Real.log (Real.exp (-2 * (P : ℝ)) * ((C₀ * (β * Real.sqrt β))⁻¹) ^ N) ≤ Real.log Z :=
    Real.log_le_log hlhs_pos hZ_ge
  have hlog_lhs :
      Real.log (Real.exp (-2 * (P : ℝ)) * ((C₀ * (β * Real.sqrt β))⁻¹) ^ N) =
        -2 * (P : ℝ) - (N : ℝ) * (Real.log C₀ + (3 / 2 : ℝ) * Real.log β) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hbase_pos N).ne',
      Real.log_exp, Real.log_pow, Real.log_inv,
      Real.log_mul hC0_pos.ne' (mul_pos hβ0 hsqβ_pos).ne',
      Real.log_mul hβ0.ne' hsqβ_pos.ne', Real.log_sqrt hβ0.le]
    ring
  rw [hlog_lhs] at hlog_mono
  linarith

/-- **Unfixed Weak-Coupling Free-Energy Density Bound (`r = 1 / (2 √β)`):**
    For `1 ≤ β`, any finite lattice `L`, and any probability measure `μH` satisfying
    `HasWeylSemicircleLaw μH`:
    `-log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
      (3 / 2) * L.E * log β + 2 * L.P + L.E * log (64 * π * √2)`. -/
theorem neg_log_smallFieldZ_unfixed_le {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
      (3 / 2 : ℝ) * (L.E : ℝ) * Real.log β + 2 * (L.P : ℝ) +
        (L.E : ℝ) * Real.log (64 * Real.pi * Real.sqrt 2) :=
  neg_log_le_of_ball_bound hβ L.P L.E fun _ hr0 hr1 =>
    smallFieldZ_unfixed_ball_lower_bound (by linarith) L μH hLaw hr0 hr1

/-- **Unfixed 4D Periodic Lattice Per-Site Free-Energy Bound (`6 log β` per site):**
    On any 4D periodic lattice (`L.E = 4 * V`, `L.P = 6 * V`, `0 < V`), for `1 ≤ β`:
    `-(1 / V) * log (smallFieldZ β L ...) ≤ 6 * log β + 12 + 4 * log (64 * π * √2)`. -/
theorem neg_log_smallFieldZ_4d_unfixed_per_site {β : ℝ} (hβ : 1 ≤ β)
    (L : FiniteLattice) {V : ℕ} (hV : 0 < V) (hE : L.E = 4 * V) (hP : L.P = 6 * V)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
      6 * Real.log β + 12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2) := by
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
  have h := neg_log_smallFieldZ_unfixed_le hβ L μH hLaw
  have hE_cast : (L.E : ℝ) = 4 * (V : ℝ) := by exact_mod_cast hE
  have hP_cast : (L.P : ℝ) = 6 * (V : ℝ) := by exact_mod_cast hP
  rw [hE_cast, hP_cast] at h
  have hdiv := div_le_div_of_nonneg_right h hV_pos.le
  have hlhs :
      -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) / (V : ℝ) =
        -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) := by
    ring
  have hrhs :
      ((3 / 2 : ℝ) * (4 * (V : ℝ)) * Real.log β + 2 * (6 * (V : ℝ)) +
          4 * (V : ℝ) * Real.log (64 * Real.pi * Real.sqrt 2)) / (V : ℝ) =
        6 * Real.log β + 12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2) := by
    have hV_ne : (V : ℝ) ≠ 0 := hV_pos.ne'
    field_simp [hV_ne]
    ring
  rwa [hlhs, hrhs] at hdiv

/-- Unconditional instantiation of `neg_log_smallFieldZ_4d_unfixed_per_site` on
    `s3HypersphericalMeasure`. -/
theorem neg_log_smallFieldZ_4d_unfixed_s3Hyperspherical {β : ℝ} (hβ : 1 ≤ β)
    (L : FiniteLattice) {V : ℕ} (hV : 0 < V) (hE : L.E = 4 * V) (hP : L.P = 6 * V) :
    -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E s3HypersphericalMeasure)) ≤
      6 * Real.log β + 12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2) :=
  neg_log_smallFieldZ_4d_unfixed_per_site hβ L hV hE hP s3HypersphericalMeasure
    hasWeylSemicircleLaw_s3HypersphericalMeasure

-- ============================================================================
-- Section 2: Maximal-Tree Gauge-Fixed Entropy Reduction
--            (`6 log β` → `(9/2) log β` per site!)
-- ============================================================================

/-- **Exact Maximal-Tree Reduction of `smallFieldZ`:**
    Integrating `exp(-β * wilsonDefect L U)` against `prodHaarMeasure L.E μH` reduces
    identically to integrating over the remaining non-tree links `{e // ¬ isTree e}`
    with every tree link fixed to `1 : SU2`. -/
theorem smallFieldZ_maximalTree_reduction
    (β : ℝ) (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree) :
    smallFieldZ β L (prodHaarMeasure L.E μH) =
      ∫ V : {e : Fin L.E // ¬ isTree e} → SU2,
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V))
        ∂(Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH) := by
  rw [smallFieldZ_eq_exp_mul_wilsonZ, wilsonZ_maximalTree_reduction β L μH isTree T,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only [wilsonBoltzmann]
  rw [wilsonAction_eq_sub_defect, ← Real.exp_add]
  congr 1
  ring

/-- **Maximal-Tree Gauge-Fixed Lower Bound on `smallFieldZ`:**
    Restricting ONLY the `E_phys := (Finset.univ.filter (fun e => ¬ isTree e)).card`
    non-tree links to `su2Ball r` (while every tree link is fixed to `1 ∈ su2Ball r`)
    preserves the `8 r²` bound on every plaquette while reducing the Haar volume exponent
    from `L.E` down to `E_phys`:
    `exp(-8 * β * L.P * r²) * ((1 / (8 * π * √2)) * r³) ^ E_phys ≤ smallFieldZ β L (prodHaarMeasure L.E μH)`. -/
theorem smallFieldZ_gaugeFixed_lower_bound {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
        ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^
          (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card ≤
      smallFieldZ β L (prodHaarMeasure L.E μH) := by
  rw [smallFieldZ_maximalTree_reduction β L μH isTree T]
  let μC : Measure ({e : Fin L.E // ¬ isTree e} → SU2) := Measure.pi (fun _ => μH)
  haveI : IsProbabilityMeasure μC := by unfold μC; infer_instance
  let B_C : Set ({e : Fin L.E // ¬ isTree e} → SU2) :=
    Set.pi Set.univ (fun _ => su2Ball r)
  have hBC_meas : MeasurableSet B_C :=
    MeasurableSet.univ_pi fun _ => measurableSet_su2Ball r
  have hcomb_cont : Continuous (fun V : {e : Fin L.E // ¬ isTree e} → SU2 =>
      combineTreeNonTree isTree (fun _ => 1) V) := by
    rw [continuous_pi_iff]
    intro e
    by_cases h : isTree e
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact continuous_const
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact continuous_apply (⟨e, h⟩ : {e : Fin L.E // ¬ isTree e})
  have hf_cont : Continuous (fun V : {e : Fin L.E // ¬ isTree e} → SU2 =>
      Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_wilsonDefect L).comp hcomb_cont))
  have hf_int : Integrable (fun V : {e : Fin L.E // ¬ isTree e} → SU2 =>
      Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V))) μC :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ V ∈ B_C,
      Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) ≤
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V)) := by
    intro V hV
    have hall : ∀ e : Fin L.E, combineTreeNonTree isTree (fun _ => 1) V e ∈ su2Ball r := by
      intro e
      by_cases h : isTree e
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact one_mem_su2Ball r
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact hV ⟨e, h⟩ (Set.mem_univ _)
    have hdef :
        wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V) ≤ 8 * (L.P : ℝ) * r ^ 2 := by
      unfold wilsonDefect
      calc
        ∑ p : Fin L.P, (1 - halfTr (plaqHolonomy L (combineTreeNonTree isTree (fun _ => 1) V) p))
            ≤ ∑ _p : Fin L.P, (8 * r ^ 2) :=
              Finset.sum_le_sum fun p _ =>
                plaqHolonomy_defect_le_eight_mul_r_sq L _ r hall p
        _ = 8 * (L.P : ℝ) * r ^ 2 := by simp; ring
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hdef hβ
    linarith
  have h1 :
      Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * (μC B_C).toReal ≤
        ∫ V in B_C,
          Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V)) ∂μC := by
    have hconst :
        ∫ _V in B_C, Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) ∂μC =
          Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * (μC B_C).toReal := by
      simp [Measure.real, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on integrableOn_const hf_int.integrableOn hBC_meas hpt
  have h2 :
      ∫ V in B_C,
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V)) ∂μC ≤
      ∫ V,
        Real.exp (-β * wilsonDefect L (combineTreeNonTree isTree (fun _ => 1) V)) ∂μC :=
    setIntegral_le_integral hf_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hvol_eq :
      (μC B_C).toReal =
        ((μH (su2Ball r)).toReal) ^
          (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card := by
    dsimp only [μC, B_C]
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_subtype,
      ENNReal.toReal_pow]
  have hpow :
      ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^
          (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card ≤
        (μC B_C).toReal := by
    rw [hvol_eq]
    exact pow_le_pow_left₀ (by positivity) (su2Ball_measure_ge μH hLaw hr0 hr1) _
  have hmul :
      Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
          ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^
            (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card ≤
        Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) * (μC B_C).toReal :=
    mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  exact le_trans hmul (le_trans h1 h2)

/-- Corollary for any `RootedForest L isTree` via `F.toTreeGaugeFixing`. -/
theorem smallFieldZ_rootedForest_lower_bound {β : ℝ} (hβ : 0 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (F : RootedForest L isTree)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.exp (-8 * β * (L.P : ℝ) * r ^ 2) *
        ((1 / (8 * Real.pi * Real.sqrt 2)) * r ^ 3) ^
          (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card ≤
      smallFieldZ β L (prodHaarMeasure L.E μH) :=
  smallFieldZ_gaugeFixed_lower_bound hβ L μH hLaw isTree F.toTreeGaugeFixing hr0 hr1

/-- **Maximal-Tree Gauge-Fixed Weak-Coupling Free-Energy Bound (`r = 1 / (2 √β)`):**
    For `1 ≤ β` and any `TreeGaugeFixing L isTree` with
    `E_phys := (Finset.univ.filter (fun e => ¬ isTree e)).card`:
    `-log (smallFieldZ β L ...) ≤ (3 / 2) * E_phys * log β + 2 * L.P + E_phys * log (64 * π * √2)`. -/
theorem neg_log_smallFieldZ_gaugeFixed_le {β : ℝ} (hβ : 1 ≤ β) (L : FiniteLattice)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree) :
    -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
      (3 / 2 : ℝ) * ((Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card : ℝ) * Real.log β +
        2 * (L.P : ℝ) +
        ((Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card : ℝ) *
          Real.log (64 * Real.pi * Real.sqrt 2) :=
  neg_log_le_of_ball_bound hβ L.P
    (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card fun _ hr0 hr1 =>
      smallFieldZ_gaugeFixed_lower_bound (by linarith) L μH hLaw isTree T hr0 hr1

/-- Non-tree edge count on a 4D periodic lattice (`L.E = 4 * V`, `1 ≤ V`) with a spanning
    tree of `V - 1` edges: `E_phys = 3 * V + 1`. -/
lemma nonTree_card_4d_spanningTree {L : FiniteLattice} {V : ℕ} (hV : 1 ≤ V) (hE : L.E = 4 * V)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (hTree : (Finset.univ.filter isTree).card = V - 1) :
    (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card = 3 * V + 1 := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L.E)))
    (p := isTree)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Gauge-fixed 4D per-site weak-coupling free-energy density upper bound `κ_gf(β)`:
    `κ_gf(V, β) = (9/2 + 3/(2V)) * log β + 12 + (3 + 1/V) * log (64 * π * √2)`. -/
def kappaGaugeFixed4D (V : ℕ) (β : ℝ) : ℝ :=
  (9 / 2 + 3 / (2 * (V : ℝ))) * Real.log β + 12 +
    (3 + 1 / (V : ℝ)) * Real.log (64 * Real.pi * Real.sqrt 2)

/-- **4D Periodic Lattice Gauge-Fixed Per-Site Free-Energy Bound (`(9/2) log β` per site!):**
    On any 4D periodic lattice (`L.E = 4 * V`, `L.P = 6 * V`, `1 ≤ V`) with a `RootedForest`
    spanning tree of `V - 1` edges (`E_phys = 3 * V + 1`), for all `1 ≤ β`:
    `-(1 / V) * log (smallFieldZ β L ...) ≤ (9/2 + 3/(2V)) * log β + 12 + (3 + 1/V) * log (64 * π * √2)`. -/
theorem neg_log_smallFieldZ_4d_gaugeFixed_per_site {β : ℝ} (hβ : 1 ≤ β)
    (L : FiniteLattice) {V : ℕ} (hV : 1 ≤ V) (hE : L.E = 4 * V) (hP : L.P = 6 * V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (F : RootedForest L isTree)
    (hTree : (Finset.univ.filter isTree).card = V - 1) :
    -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
      kappaGaugeFixed4D V β := by
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_ne : (V : ℝ) ≠ 0 := hV_pos.ne'
  have hEphys : (Finset.univ.filter (fun e : Fin L.E => ¬ isTree e)).card = 3 * V + 1 :=
    nonTree_card_4d_spanningTree hV hE isTree hTree
  have h := neg_log_smallFieldZ_gaugeFixed_le hβ L μH hLaw isTree F.toTreeGaugeFixing
  rw [hEphys, hP] at h
  push_cast at h
  have hdiv := div_le_div_of_nonneg_right h hV_pos.le
  have hlhs :
      -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) / (V : ℝ) =
        -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) := by
    ring
  have hrhs :
      ((3 / 2 : ℝ) * (3 * (V : ℝ) + 1) * Real.log β + 2 * (6 * (V : ℝ)) +
          (3 * (V : ℝ) + 1) * Real.log (64 * Real.pi * Real.sqrt 2)) / (V : ℝ) =
        kappaGaugeFixed4D V β := by
    unfold kappaGaugeFixed4D
    field_simp [hV_ne]
    ring
  rwa [hlhs, hrhs] at hdiv

/-- **Exact Quantitative Improvement over the Unfixed `6 log β` Entropy Coefficient:**
    For every `V ≥ 2` and `β > 1`, maximal-tree gauge fixing strictly reduces the
    per-site logarithmic entropy coefficient from `6 * log β` to `(9/2 + 3/(2V)) * log β`,
    saving `(3/2) * (1 - 1/V) * log β > 0` per site. -/
theorem gaugeFixed_beats_unfixed_entropy_coeff {V : ℕ} (hV : 2 ≤ V) {β : ℝ} (hβ : 1 < β) :
    (9 / 2 + 3 / (2 * (V : ℝ))) * Real.log β +
        (3 / 2) * (1 - 1 / (V : ℝ)) * Real.log β = 6 * Real.log β ∧
      (9 / 2 + 3 / (2 * (V : ℝ))) * Real.log β < 6 * Real.log β := by
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_ge2 : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hV_ne : (V : ℝ) ≠ 0 := hV_pos.ne'
  have hEq :
      (9 / 2 + 3 / (2 * (V : ℝ))) * Real.log β +
          (3 / 2) * (1 - 1 / (V : ℝ)) * Real.log β = 6 * Real.log β := by
    field_simp [hV_ne]
    ring
  refine ⟨hEq, ?_⟩
  have hlog_pos : 0 < Real.log β := Real.log_pos hβ
  have h1m : 0 < 1 - 1 / (V : ℝ) := by
    have : 1 / (V : ℝ) < 1 := by
      rw [div_lt_one hV_pos]
      linarith
    linarith
  have hdiff_pos : 0 < (3 / 2) * (1 - 1 / (V : ℝ)) * Real.log β := by positivity
  linarith

-- ============================================================================
-- Section 3: Weak-Coupling Discharge of the Chessboard Free-Energy Hypothesis
--            `κ(β)` (`linear_beta_beats_log_entropy`)
-- ============================================================================

/-- Explicit closed-form weak-coupling threshold `β₀(A, B, C) ≥ 1` above which
    `B * log β + C ≤ (A / 2) * β`. -/
def betaThreshold (A B C : ℝ) : ℝ :=
  max 1 ((4 / A) * (B * Real.log (4 * B / A) + C))

lemma one_le_betaThreshold (A B C : ℝ) : 1 ≤ betaThreshold A B C :=
  le_max_left _ _

/-- **Elementary Linear-Beats-Logarithmic Entropy Lemma:**
    For ANY `A > 0`, `B > 0`, `C : ℝ`, and ALL `β ≥ betaThreshold A B C`:
    1. `B * log β + C ≤ (A / 2) * β`, and
    2. `0 < (A / 2) * β ∧ (A / 2) * β ≤ A * β - (B * log β + C)`.
    Uses only `Real.log x ≤ x - 1` applied at `x = β / (4 B / A)` (zero calculus!). -/
theorem linear_beta_beats_log_entropy {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (C : ℝ)
    {β : ℝ} (hβ : betaThreshold A B C ≤ β) :
    B * Real.log β + C ≤ (A / 2) * β ∧
      0 < (A / 2) * β ∧
      (A / 2) * β ≤ A * β - (B * Real.log β + C) := by
  have hβ1 : 1 ≤ β := le_trans (one_le_betaThreshold A B C) hβ
  have hβ0 : 0 < β := by linarith
  have hβ_ge : (4 / A) * (B * Real.log (4 * B / A) + C) ≤ β :=
    le_trans (le_max_right _ _) hβ
  set M : ℝ := 4 * B / A
  have hM_pos : 0 < M := by positivity
  have hlog_step : Real.log (β / M) ≤ β / M - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hβ0 hM_pos)
  rw [Real.log_div hβ0.ne' hM_pos.ne'] at hlog_step
  have hlog_β : Real.log β ≤ β / M + Real.log M := by linarith
  have hBlog : B * Real.log β ≤ (A / 4) * β + B * Real.log M := by
    have hmul := mul_le_mul_of_nonneg_left hlog_β hB.le
    have hBM : B * (β / M) = (A / 4) * β := by
      simp only [M]
      field_simp [hA.ne', hB.ne']
    linarith
  have hconst_le : B * Real.log M + C ≤ (A / 4) * β := by
    have hmul := mul_le_mul_of_nonneg_left hβ_ge (by positivity : 0 ≤ A / 4)
    have hlhs : (A / 4) * ((4 / A) * (B * Real.log M + C)) = B * Real.log M + C := by
      field_simp [hA.ne']
    linarith
  have hmain : B * Real.log β + C ≤ (A / 2) * β := by linarith
  exact ⟨hmain, by positivity, by linarith⟩

/-- **Headline Discharge of the Chessboard Free-Energy Hypothesis `κ(β)` at Weak Coupling:**
    For ANY defect threshold `ε > 0`, plaquette density `c_p > 0` (e.g. `c_p = 6` in 4D),
    and 4D periodic lattice of volume `V ≥ 1` (`L.E = 4 * V`, `L.P = 6 * V`) with a
    `RootedForest` spanning tree of `V - 1` edges, there exists an explicit closed-form
    `β₀ ≥ 1` such that for ALL `β ≥ β₀`:
    (a) `1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤ exp (kappaGaugeFixed4D V β * V)`
        (discharging the free-energy hypothesis `Z_free / Z_norm(β) ≤ exp (κ * V)`), AND
    (b) `0 < (1 / 2) * β * ε * c_p ∧ (1 / 2) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β`
        (so the chessboard defect exponent `-(β * ε * c_p - κ_gf(β)) * |S|` is strictly
        negative and grows linearly to `-∞` as `β → ∞`). -/
theorem chessboard_weak_coupling_kappa_discharged
    (L : FiniteLattice) {V : ℕ} (hV : 1 ≤ V) (hE : L.E = 4 * V) (hP : L.P = 6 * V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (F : RootedForest L isTree)
    (hTree : (Finset.univ.filter isTree).card = V - 1)
    {ε c_p : ℝ} (hε : 0 < ε) (hcp : 0 < c_p) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
          Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) ∧
        0 < (1 / 2 : ℝ) * β * ε * c_p ∧
        (1 / 2 : ℝ) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β := by
  let A : ℝ := ε * c_p
  let B : ℝ := 9 / 2 + 3 / (2 * (V : ℝ))
  let C : ℝ := 12 + (3 + 1 / (V : ℝ)) * Real.log (64 * Real.pi * Real.sqrt 2)
  have hA : 0 < A := mul_pos hε hcp
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 < B := by positivity
  refine ⟨betaThreshold A B C, one_le_betaThreshold A B C, fun β hβ => ?_⟩
  have hβ1 : 1 ≤ β := le_trans (one_le_betaThreshold A B C) hβ
  have hfe := neg_log_smallFieldZ_4d_gaugeFixed_per_site hβ1 L hV hE hP μH hLaw isTree F hTree
  have hZpos : 0 < smallFieldZ β L (prodHaarMeasure L.E μH) :=
    smallFieldZ_pos β L (prodHaarMeasure L.E μH)
  have hneg_log :
      -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
        kappaGaugeFixed4D V β * (V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfe hV_pos.le
    have hlhs :
        -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) * (V : ℝ) =
          -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) := by
      have hV_ne : (V : ℝ) ≠ 0 := hV_pos.ne'
      field_simp [hV_ne]
    rwa [hlhs] at hmul
  have hexp_bound :
      1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
        Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) := by
    have hexp := Real.exp_le_exp.mpr hneg_log
    rw [Real.exp_neg, Real.exp_log hZpos, ← one_div] at hexp
    exact hexp
  have hlin := linear_beta_beats_log_entropy hA hB C hβ
  have hkap_eq : kappaGaugeFixed4D V β = B * Real.log β + C := by
    unfold kappaGaugeFixed4D
    dsimp only [B, C]
    ring
  have hA_eq : A * β = β * ε * c_p := by dsimp only [A]; ring
  have hA2_eq : (A / 2) * β = (1 / 2 : ℝ) * β * ε * c_p := by dsimp only [A]; ring
  refine ⟨hexp_bound, ?_, ?_⟩
  · linarith [hlin.2.1]
  · linarith [hlin.2.2]

/-- **Volume-Uniform Weak-Coupling Discharge of `κ(β)` (Threshold `β₀` Independent of `V`):**
    Because `kappaGaugeFixed4D V β ≤ 6 * log β + 12 + 4 * log (64 * π * √2)` for all `V ≥ 1`
    and `β ≥ 1`, there exists a single explicit threshold `β₀(ε, c_p) ≥ 1`, **completely
    independent of the lattice volume `V`**, such that for EVERY `V ≥ 1`, EVERY 4D periodic
    lattice with `L.E = 4 * V, L.P = 6 * V` and spanning tree of `V - 1` edges, and EVERY
    `β ≥ β₀`:
    (a) `1 / smallFieldZ β L ≤ exp (kappaGaugeFixed4D V β * V)`, and
    (b) `0 < (1 / 2) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β`. -/
theorem chessboard_weak_coupling_kappa_discharged_uniform
    {ε c_p : ℝ} (hε : 0 < ε) (hcp : 0 < c_p) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (L : FiniteLattice) (V : ℕ) (_hV : 1 ≤ V) (_hE : L.E = 4 * V) (_hP : L.P = 6 * V)
        (μH : Measure SU2) [IsProbabilityMeasure μH]
        [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
        (_hLaw : HasWeylSemicircleLaw μH)
        (isTree : Fin L.E → Prop) [DecidablePred isTree]
        (_F : RootedForest L isTree)
        (_hTree : (Finset.univ.filter isTree).card = V - 1)
        (β : ℝ), β₀ ≤ β →
        1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
            Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) ∧
          0 < (1 / 2 : ℝ) * β * ε * c_p ∧
          (1 / 2 : ℝ) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β := by
  let A : ℝ := ε * c_p
  let B₀ : ℝ := 6
  let C₀ : ℝ := 12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2)
  have hA : 0 < A := mul_pos hε hcp
  have hB0 : 0 < B₀ := by norm_num
  refine ⟨betaThreshold A B₀ C₀, one_le_betaThreshold A B₀ C₀, ?_⟩
  intro L V hV hE hP μH _ _ _ hLaw isTree _ F hTree β hβ
  have hβ1 : 1 ≤ β := le_trans (one_le_betaThreshold A B₀ C₀) hβ
  have hV_pos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hfe := neg_log_smallFieldZ_4d_gaugeFixed_per_site hβ1 L hV hE hP μH hLaw isTree F hTree
  have hZpos : 0 < smallFieldZ β L (prodHaarMeasure L.E μH) :=
    smallFieldZ_pos β L (prodHaarMeasure L.E μH)
  have hneg_log :
      -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
        kappaGaugeFixed4D V β * (V : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfe hV_pos.le
    have hlhs :
        -(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) * (V : ℝ) =
          -Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) := by
      have hV_ne : (V : ℝ) ≠ 0 := hV_pos.ne'
      field_simp [hV_ne]
    rwa [hlhs] at hmul
  have hexp_bound :
      1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
        Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) := by
    have hexp := Real.exp_le_exp.mpr hneg_log
    rw [Real.exp_neg, Real.exp_log hZpos, ← one_div] at hexp
    exact hexp
  have hinvV_le1 : 1 / (V : ℝ) ≤ 1 := (div_le_one hV_pos).mpr hV_ge1
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlogC_nn : 0 ≤ Real.log (64 * Real.pi * Real.sqrt 2) := by
    refine Real.log_nonneg ?_
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hsq2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hkap_le : kappaGaugeFixed4D V β ≤ B₀ * Real.log β + C₀ := by
    unfold kappaGaugeFixed4D
    dsimp only [B₀, C₀]
    have h1 : 3 / (2 * (V : ℝ)) ≤ 3 / 2 := by
      have h2 : (3 / 2 : ℝ) * (1 / (V : ℝ)) ≤ (3 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hinvV_le1 (by norm_num)
      linarith [show 3 / (2 * (V : ℝ)) = (3 / 2 : ℝ) * (1 / (V : ℝ)) by ring]
    have h2 : (9 / 2 + 3 / (2 * (V : ℝ))) * Real.log β ≤ 6 * Real.log β :=
      mul_le_mul_of_nonneg_right (by linarith) hlogβ_nn
    have h3 : (3 + 1 / (V : ℝ)) * Real.log (64 * Real.pi * Real.sqrt 2) ≤
        4 * Real.log (64 * Real.pi * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogC_nn
    linarith
  have hlin := linear_beta_beats_log_entropy hA hB0 C₀ hβ
  have hA_eq : A * β = β * ε * c_p := by dsimp only [A]; ring
  have hA2_eq : (A / 2) * β = (1 / 2 : ℝ) * β * ε * c_p := by dsimp only [A]; ring
  exact ⟨hexp_bound, by linarith [hlin.2.1], by linarith [hlin.2.2]⟩

end

end MathIR.YM.SU2GaugeFixedFreeEnergy

#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.plaqHolonomy_defect_le_eight_mul_r_sq
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.su2Ball_measure_ge
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.smallFieldZ_unfixed_ball_lower_bound
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.neg_log_smallFieldZ_unfixed_le
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.neg_log_smallFieldZ_4d_unfixed_per_site
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.smallFieldZ_maximalTree_reduction
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.smallFieldZ_gaugeFixed_lower_bound
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.smallFieldZ_rootedForest_lower_bound
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.neg_log_smallFieldZ_gaugeFixed_le
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.neg_log_smallFieldZ_4d_gaugeFixed_per_site
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.gaugeFixed_beats_unfixed_entropy_coeff
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.linear_beta_beats_log_entropy
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.chessboard_weak_coupling_kappa_discharged
#print axioms MathIR.YM.SU2GaugeFixedFreeEnergy.chessboard_weak_coupling_kappa_discharged_uniform
