/-
  MathIR/YM/WilsonContinuumScalingAndNontrivialityBridge.lean
  -----------------------------------------------------------
  Continuum Physical-Time Scaling, Uniform UV Tightness & Finite-Window Spectral
  Non-Escape `[M_phys, E_max]`, and Non-Triviality (Non-Gaussian 4-Point Ursell
  Cumulant Survival) on top of Tychonoff Continuum OS Reconstruction
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities E & F of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Directly reuses:
    - `MathIR.YM.WilsonContinuumLimitOSReconstruction`
      (`exists_limiting_schwinger_of_uniform_bound`, `limit_kernel_reflection_positive`,
       `limit_exp_clustering`, `limitOSForm`, `limitOSSemigroup`, `limit_kernel_symm`)
    - `MathIR.YM.OSContinuousSemigroupAndTightnessBridge`
      (`OSSemigroup`, `laplaceCorr`, `uvTailMass`, `uvTailMass_le_correlator_drop`,
       `uniform_uv_tight_iff_uniform_correlator_drop_vanishing`)
    - `MathIR.YM.OSHilbertCompletionBridge`
      (`OSForm`, `OSHilbert`, `vacSubtract`, `vacOrtho`)

  What IS formally proved in this module:
    1. **Physical-Time Rescaling Along a Continuum Trajectory `a_k → 0+`
       (Discharging Fixed Lattice Spacing):**
       - For any lattice spacing sequence `a : ℕ → ℝ` with `∀ k, 0 < a k` and
         `Tendsto a atTop (nhds 0)`, and any physical Euclidean time `t ≥ 0`, the discrete
         step count `n_k := Nat.floor (t / a k)` satisfies
         `t - a k < (n_k : ℝ) * a k ≤ t` and
         `Tendsto (fun k => (n_k : ℝ) * a k) atTop (nhds t)`
         (`tendsto_floor_div_mul_spacing`).
       - Under the physical scaling lower bound `∀ k, M_phys * a k ≤ m_lat k` (`M_phys > 0`),
         proves the step-by-step exponential comparison
         `Real.exp (-m_lat k * (n_k : ℝ)) ≤ Real.exp (-M_phys * ((n_k : ℝ) * a k))`
         (`exp_neg_latticeGap_le_exp_neg_physMass`).
       - Proves the **Continuum Physical-Time Exponential Decay Transfer**: if finite-volume
         connected correlators at lattice separation `n_k` satisfy
         `|C_k(n_k)| ≤ B * Real.exp (-m_lat k * (n_k : ℝ))` and converge along a strictly
         increasing subsequence `φ` to `C_lim(t)`, then
         `|C_lim(t)| ≤ B * Real.exp (-M_phys * t)` for all physical times `t ≥ 0`
         (`continuum_physical_time_exp_decay_transfer`).
       - Combines this with Tychonoff compactness (`exists_limiting_schwinger_of_uniform_bound`)
         to unconditionally extract a physical-time limiting correlator on any countable
         set of physical times `t : ι → ℝ` (`exists_continuum_physical_time_correlator_with_gap`).
    2. **Uniform UV Tightness & Non-Escape of Spectral Weight into `[M_phys, E_max]`:**
       - For any family of finite nonnegative Borel spectral measures `ν_k` supported on
         `[0, ∞)` with uniform mass bounds `0 < c₀ ≤ (ν_k Set.univ).toReal ≤ C_max` and a
         uniform small-time Lipschitz correlator-drop bound
         `∀ k, ∀ t ≥ 0, laplaceCorr (ν_k) 0 - laplaceCorr (ν_k) t ≤ L * t` (`0 ≤ L`):
         (a) Proves **uniform UV tightness** by applying
             `uniform_uv_tight_iff_uniform_correlator_drop_vanishing`
             (`uniform_uv_tight_of_lipschitz_correlator_drop`), together with the explicit
             quantitative `O(1 / E_cut)` tail bound
             `uvTailMass (ν_k) E_cut ≤ L / ((1 - exp(-1)) * E_cut)`
             (`uvTailMass_le_of_lipschitz_correlator_drop`).
         (b) Constructs an explicit finite physical energy cutoff `E_max > 0` such that
             every `ν_k` retains strictly positive spectral weight
             `(ν_k (Set.Icc 0 E_max)).toReal ≥ c₀ / 2 > 0`
             (`spectral_weight_retained_in_Icc_zero`), and under the mass-gap exclusion
             `ν_k (Set.Iio M_phys) = 0`, retains strictly positive spectral weight
             `(ν_k (Set.Icc M_phys E_max)).toReal ≥ c₀ / 2 > 0` inside the finite physical
             window `[M_phys, E_max]` (`spectral_weight_retained_in_physical_window`),
             simultaneously ruling out vacuum collapse, gapless modes, and UV escape to `∞`
             for this family (given the assumed `c₀`, `C_max`, `L` and gap-exclusion inputs).
    3. **Continuum Non-Triviality (Survival of Non-Gaussian 4-Point Ursell Cumulant):**
       - Defines `ursell4 S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 := S4 - (S2_12 * S2_34 + S2_13 * S2_24 + S2_14 * S2_23)`.
       - Proves convergence `ursell4_tendsto` and preservation of any uniform lower bound
         `u₀ ≤ |ursell4_k|` (`u₀ > 0`) to `u₀ ≤ |ursell4_lim|` and `ursell4_lim ≠ 0`
         (`ursell4_abs_ge_of_tendsto`, `ursell4_ne_zero_of_uniform_lower_bound`).
       - Proves joint Tychonoff extraction of `(S2_lim, S4_lim)` on a common subsequence `φ`
         preserving OS reflection positivity (constructing `OSHilbert (limitOSForm ...)`),
         physical-time exponential decay, and strict non-Gaussianity of `ursell4`
         (`exists_nontrivial_continuum_schwinger_and_os_hilbert`); the non-Gaussianity is
         the assumed uniform lower bound `u₀ ≤ |ursell4_k|` passed to the limit, and the
         decay is the assumed scaling bound `M_phys * a_k ≤ m_lat_k`.

  `what_it_does_not_establish`:
    - Does NOT prove from first principles that the 4D `SU(2)` Wilson lattice gauge measure
      satisfies the continuum scaling bound `M_phys * a_k ≤ m_lat_k`, the uniform small-time
      correlator-drop bound `L * t`, or the uniform non-Gaussian Ursell lower bound `u₀ > 0`
      along a weak-coupling trajectory `β(a_k) → ∞` (those remain explicit analytical
      hypotheses of the transfer and non-triviality theorems).
    - Does NOT prove Euclidean `SO(4)` rotational invariance, uniqueness of the subsequential
      limit across subsequences `φ`, or analytic continuation to Minkowski Wightman
      distributions.
    - Does NOT prove Stone / Hille–Yosida spectral representation linking `limitOSSemigroup`
      directly to the Borel spectral measures `ν_k` (the spectral measures are supplied as
      explicit finite Borel measures representing `laplaceCorr (ν_k)`).
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.OSHilbertCompletionBridge
import MathIR.YM.OSContinuousSemigroupAndTightnessBridge
import MathIR.YM.WilsonContinuumLimitOSReconstruction

open scoped BigOperators RealInnerProductSpace ENNReal
open Filter Topology MeasureTheory
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.WilsonContinuumLimitOSReconstruction

namespace MathIR.YM.WilsonContinuumScalingAndNontriviality

-- ============================================================================
-- Section 1: Physical-Time Rescaling Along a Continuum Trajectory `a_k → 0+`
--            (Discharging Fixed Lattice Spacing)
-- ============================================================================

section PhysicalTimeRescaling

/-- Discrete lattice step count `n_k(t) := ⌊t / a⌋` realizing physical Euclidean time `t ≥ 0`
    at lattice spacing `a > 0`. -/
noncomputable def latticeStepCount (a t : ℝ) : ℕ :=
  Nat.floor (t / a)

/-- Two-sided lattice discretization enclosure: for `t ≥ 0` and `a > 0`,
    `t - a < ⌊t / a⌋ * a ≤ t`. -/
lemma latticeStepCount_mul_bounds {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    t - a < (latticeStepCount a t : ℝ) * a ∧ (latticeStepCount a t : ℝ) * a ≤ t := by
  have hdiv_nonneg : 0 ≤ t / a := div_nonneg ht ha.le
  have hle : (latticeStepCount a t : ℝ) ≤ t / a := Nat.floor_le hdiv_nonneg
  have hlt : t / a < (latticeStepCount a t : ℝ) + 1 := Nat.lt_floor_add_one (t / a)
  have hupper : (latticeStepCount a t : ℝ) * a ≤ t := (le_div_iff₀ ha).mp hle
  have hlower_mul : t < ((latticeStepCount a t : ℝ) + 1) * a := (div_lt_iff₀ ha).mp hlt
  constructor
  · linarith
  · exact hupper

/-- **Convergence of Rescaled Lattice Time to Physical Time:**
    Along any continuum trajectory `a_k → 0+` (`∀ k, 0 < a k`), for every physical Euclidean
    time `t ≥ 0`, `(⌊t / a_k⌋ : ℝ) * a_k → t` as `k → ∞`. -/
theorem tendsto_floor_div_mul_spacing {a : ℕ → ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => (Nat.floor (t / a k) : ℝ) * a k) atTop (nhds t) := by
  have hlow : Tendsto (fun k => t - a k) atTop (nhds t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ha_zero
  have hhigh : Tendsto (fun _ : ℕ => t) atTop (nhds t) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh ?_ ?_
  · intro k
    exact (latticeStepCount_mul_bounds (ha_pos k) ht).1.le
  · intro k
    exact (latticeStepCount_mul_bounds (ha_pos k) ht).2

/-- **Step-by-Step Physical Mass-Gap Comparison:**
    If the lattice mass gap satisfies the physical scaling lower bound `M_phys * a_k ≤ m_lat k`,
    then for every discrete step count `n : ℕ`,
    `exp(-m_lat k * n) ≤ exp(-M_phys * (n * a_k))`. -/
theorem exp_neg_latticeGap_le_exp_neg_physMass {a m_lat : ℕ → ℝ} {M_phys : ℝ}
    (hscale : ∀ k, M_phys * a k ≤ m_lat k) (k n : ℕ) :
    Real.exp (-m_lat k * (n : ℝ)) ≤ Real.exp (-M_phys * ((n : ℝ) * a k)) := by
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (M_phys * a k) * (n : ℝ) ≤ m_lat k * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (hscale k) hn
  linarith

/-- Specialization of `exp_neg_latticeGap_le_exp_neg_physMass` to `n_k = Nat.floor (t / a k)`. -/
theorem exp_neg_latticeGap_floor_le {a m_lat : ℕ → ℝ} {M_phys : ℝ}
    (hscale : ∀ k, M_phys * a k ≤ m_lat k) (k : ℕ) (t : ℝ) :
    Real.exp (-m_lat k * (Nat.floor (t / a k) : ℝ)) ≤
      Real.exp (-M_phys * ((Nat.floor (t / a k) : ℝ) * a k)) :=
  exp_neg_latticeGap_le_exp_neg_physMass hscale k (Nat.floor (t / a k))

/-- **Continuum Physical-Time Exponential Decay Transfer (Discharging Fixed Lattice Spacing):**
    Suppose `a_k → 0+`, `M_phys * a_k ≤ m_lat k` (`M_phys > 0`), and finite-volume connected
    correlators `C k n` satisfy `|C k (⌊t / a_k⌋)| ≤ B * exp(-m_lat k * ⌊t / a_k⌋)` (`B ≥ 0`).
    If `C (φ j) ⌊t / a (φ j)⌋ → C_lim t` along a strictly increasing subsequence `φ : ℕ → ℕ`,
    then the continuum correlator obeys the exact physical-time mass-gap decay
    `|C_lim t| ≤ B * exp(-M_phys * t)` for all physical times `t ≥ 0`. -/
theorem continuum_physical_time_exp_decay_transfer
    {a m_lat : ℕ → ℝ} {M_phys B : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (_hM_pos : 0 < M_phys) (hB_nonneg : 0 ≤ B)
    (hscale : ∀ k, M_phys * a k ≤ m_lat k)
    {C : ℕ → ℕ → ℝ} {C_lim : ℝ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hdecay : ∀ k, ∀ t : ℝ, 0 ≤ t →
      |C k (Nat.floor (t / a k))| ≤ B * Real.exp (-m_lat k * (Nat.floor (t / a k) : ℝ)))
    (hlim : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun j => C (φ j) (Nat.floor (t / a (φ j)))) atTop (nhds (C_lim t))) :
    ∀ t : ℝ, 0 ≤ t → |C_lim t| ≤ B * Real.exp (-M_phys * t) := by
  intro t ht
  have htime : Tendsto (fun j => (Nat.floor (t / a (φ j)) : ℝ) * a (φ j)) atTop (nhds t) :=
    (tendsto_floor_div_mul_spacing ha_pos ha_zero ht).comp hφ.tendsto_atTop
  have hrhs :
      Tendsto (fun j => B * Real.exp (-M_phys * ((Nat.floor (t / a (φ j)) : ℝ) * a (φ j))))
        atTop (nhds (B * Real.exp (-M_phys * t))) :=
    ((Real.continuous_exp.tendsto _).comp (htime.const_mul (-M_phys))).const_mul B
  have hlhs :
      Tendsto (fun j => |C (φ j) (Nat.floor (t / a (φ j)))|) atTop (nhds |C_lim t|) :=
    (continuous_abs.tendsto _).comp (hlim t ht)
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun j => ?_
  calc
    |C (φ j) (Nat.floor (t / a (φ j)))|
      ≤ B * Real.exp (-m_lat (φ j) * (Nat.floor (t / a (φ j)) : ℝ)) :=
        hdecay (φ j) t ht
    _ ≤ B * Real.exp (-M_phys * ((Nat.floor (t / a (φ j)) : ℝ) * a (φ j))) :=
        mul_le_mul_of_nonneg_left (exp_neg_latticeGap_floor_le hscale (φ j) t) hB_nonneg

/-- **Unconditional Tychonoff Extraction of a Continuum Physical-Time Correlator with Mass Gap:**
    Given any countable family of physical Euclidean times `t : ι → ℝ` (`∀ i, 0 ≤ t i`),
    lattice spacings `a_k → 0+`, physical scaling bound `M_phys * a_k ≤ m_lat k` (`M_phys > 0`),
    and finite-volume connected correlators `|C k ⌊t i / a_k⌋| ≤ B * exp(-m_lat k * ⌊t i / a_k⌋)`,
    Tychonoff compactness (`exists_limiting_schwinger_of_uniform_bound`) unconditionally extracts
    a strictly increasing subsequence `φ : ℕ → ℕ` and limiting physical-time correlator
    `C_lim : ι → ℝ` obeying `|C_lim i| ≤ B * exp(-M_phys * t i)` for every `i : ι`. -/
theorem exists_continuum_physical_time_correlator_with_gap
    {ι : Type*} [Countable ι]
    {a m_lat : ℕ → ℝ} {M_phys B : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hM_pos : 0 < M_phys) (hB_nonneg : 0 ≤ B)
    (hscale : ∀ k, M_phys * a k ≤ m_lat k)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (C : ℕ → ℕ → ℝ)
    (hdecay : ∀ k i,
      |C k (Nat.floor (t i / a k))| ≤ B * Real.exp (-m_lat k * (Nat.floor (t i / a k) : ℝ))) :
    ∃ (φ : ℕ → ℕ) (C_lim : ι → ℝ),
      StrictMono φ ∧
      (∀ i, Tendsto (fun j => C (φ j) (Nat.floor (t i / a (φ j)))) atTop (nhds (C_lim i))) ∧
      (∀ i, |C_lim i| ≤ B * Real.exp (-M_phys * t i)) := by
  have hbound : ∀ k i, |C k (Nat.floor (t i / a k))| ≤ B := by
    intro k i
    have hm_nonneg : 0 ≤ m_lat k := le_trans (mul_pos hM_pos (ha_pos k)).le (hscale k)
    have hexp_le : Real.exp (-m_lat k * (Nat.floor (t i / a k) : ℝ)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hn : (0 : ℝ) ≤ (Nat.floor (t i / a k) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc
      |C k (Nat.floor (t i / a k))|
        ≤ B * Real.exp (-m_lat k * (Nat.floor (t i / a k) : ℝ)) := hdecay k i
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hexp_le hB_nonneg
      _ = B := mul_one B
  obtain ⟨φ, C_lim, hφ_mono, _, hC_lim⟩ :=
    exists_limiting_schwinger_of_uniform_bound (fun _ : ι => B)
      (fun k i => C k (Nat.floor (t i / a k))) hbound
  refine ⟨φ, C_lim, hφ_mono, hC_lim, ?_⟩
  intro i
  have htime : Tendsto (fun j => (Nat.floor (t i / a (φ j)) : ℝ) * a (φ j)) atTop (nhds (t i)) :=
    (tendsto_floor_div_mul_spacing ha_pos ha_zero (ht i)).comp hφ_mono.tendsto_atTop
  have hrhs :
      Tendsto (fun j => B * Real.exp (-M_phys * ((Nat.floor (t i / a (φ j)) : ℝ) * a (φ j))))
        atTop (nhds (B * Real.exp (-M_phys * t i))) :=
    ((Real.continuous_exp.tendsto _).comp (htime.const_mul (-M_phys))).const_mul B
  have hlhs :
      Tendsto (fun j => |C (φ j) (Nat.floor (t i / a (φ j)))|) atTop (nhds |C_lim i|) :=
    (continuous_abs.tendsto _).comp (hC_lim i)
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun j => ?_
  calc
    |C (φ j) (Nat.floor (t i / a (φ j)))|
      ≤ B * Real.exp (-m_lat (φ j) * (Nat.floor (t i / a (φ j)) : ℝ)) := hdecay (φ j) i
    _ ≤ B * Real.exp (-M_phys * ((Nat.floor (t i / a (φ j)) : ℝ) * a (φ j))) :=
        mul_le_mul_of_nonneg_left (exp_neg_latticeGap_floor_le hscale (φ j) (t i)) hB_nonneg

end PhysicalTimeRescaling

-- ============================================================================
-- Section 2: Uniform UV Tightness & Non-Escape of Spectral Weight into a
--            Finite Physical Energy Window `[M_phys, E_max]`
-- ============================================================================

section SpectralNonEscapeAndUVTightness

/-- Auxiliary positive constant `1 - exp(-1) > 0` appearing in the Markov UV tail bound
    at `t = 1 / E_cut`. -/
private lemma one_sub_exp_neg_one_pos : (0 : ℝ) < 1 - Real.exp (-1) := by
  have h : Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at h
  linarith

/-- **Quantitative `O(1 / E_cut)` UV Tail Bound from Small-Time Correlator-Drop Control:**
    If a finite Borel measure `ν` supported on `[0, ∞)` satisfies
    `laplaceCorr ν 0 - laplaceCorr ν t ≤ L * t` for all `t ≥ 0`, then for every `E_cut > 0`,
    `uvTailMass ν E_cut ≤ L / ((1 - exp(-1)) * E_cut)`. -/
theorem uvTailMass_le_of_lipschitz_correlator_drop
    {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iio 0) = 0) {L : ℝ}
    (hLip : ∀ t : ℝ, 0 ≤ t → laplaceCorr ν 0 - laplaceCorr ν t ≤ L * t)
    {E_cut : ℝ} (hE_pos : 0 < E_cut) :
    uvTailMass ν E_cut ≤ L / ((1 - Real.exp (-1)) * E_cut) := by
  have ht_pos : 0 < 1 / E_cut := by positivity
  have hmarkov := uvTailMass_le_correlator_drop hsupp ht_pos hE_pos
  have hprod : -(1 / E_cut) * E_cut = -1 := by field_simp [hE_pos.ne']
  rw [hprod] at hmarkov
  have hdrop := hLip (1 / E_cut) ht_pos.le
  have hcomb : (1 - Real.exp (-1)) * uvTailMass ν E_cut ≤ L * (1 / E_cut) :=
    le_trans hmarkov hdrop
  have hden_pos : 0 < (1 - Real.exp (-1)) * E_cut :=
    mul_pos one_sub_exp_neg_one_pos hE_pos
  rw [le_div_iff₀ hden_pos]
  have hmul : uvTailMass ν E_cut * ((1 - Real.exp (-1)) * E_cut) ≤
      (L * (1 / E_cut)) * E_cut := by
    have h1 := mul_le_mul_of_nonneg_right hcomb hE_pos.le
    linarith
  have hcancel : (L * (1 / E_cut)) * E_cut = L := by field_simp [hE_pos.ne']
  linarith

/-- **(a) Uniform UV Tightness from Uniform Small-Time Correlator-Drop Bound:**
    Proved directly by applying `uniform_uv_tight_iff_uniform_correlator_drop_vanishing`
    from `OSContinuousSemigroupAndTightnessBridge`. -/
theorem uniform_uv_tight_of_lipschitz_correlator_drop {ι : Type*}
    (ν : ι → Measure ℝ) [∀ k, IsFiniteMeasure (ν k)]
    (hsupp : ∀ k, ν k (Set.Iio 0) = 0)
    {C_max L : ℝ} (hC_pos : 0 < C_max) (hC_max : ∀ k, (ν k Set.univ).toReal ≤ C_max)
    (hL_nonneg : 0 ≤ L)
    (hLip : ∀ k, ∀ t : ℝ, 0 ≤ t → laplaceCorr (ν k) 0 - laplaceCorr (ν k) t ≤ L * t) :
    ∀ ε > 0, ∃ E_cut > 0, ∀ k, uvTailMass (ν k) E_cut ≤ ε := by
  have hequiv := uniform_uv_tight_iff_uniform_correlator_drop_vanishing ν hsupp
    ⟨C_max, hC_pos, hC_max⟩
  refine hequiv.mpr ?_
  intro ε hε
  refine ⟨ε / (L + 1), by positivity, ?_⟩
  intro t ht_pos ht_le k
  have hdrop := hLip k t ht_pos.le
  have hL1_pos : 0 < L + 1 := by linarith
  have h1 : L * t ≤ (L + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
  have h2 : (L + 1) * t ≤ (L + 1) * (ε / (L + 1)) :=
    mul_le_mul_of_nonneg_left ht_le hL1_pos.le
  have h3 : (L + 1) * (ε / (L + 1)) = ε := by field_simp [hL1_pos.ne']
  linarith

/-- Measure lower bound for a finite spectral window `[a, b]` when `ν((-∞, a)) = 0`:
    `(ν Set.univ).toReal - uvTailMass ν b ≤ (ν (Set.Icc a b)).toReal`. -/
lemma measure_Icc_ge_total_sub_uvTailMass
    {ν : Measure ℝ} [IsFiniteMeasure ν] {a b : ℝ}
    (hlow : ν (Set.Iio a) = 0) :
    (ν Set.univ).toReal - uvTailMass ν b ≤ (ν (Set.Icc a b)).toReal := by
  have hcov : (Set.univ : Set ℝ) ⊆ Set.Iio a ∪ (Set.Icc a b ∪ Set.Ici b) := by
    intro x _
    by_cases hxa : x < a
    · exact Or.inl hxa
    · have hax : a ≤ x := not_lt.mp hxa
      by_cases hxb : x ≤ b
      · exact Or.inr (Or.inl ⟨hax, hxb⟩)
      · exact Or.inr (Or.inr (le_of_not_ge hxb))
  have hle : ν Set.univ ≤ ν (Set.Icc a b) + ν (Set.Ici b) := by
    calc
      ν Set.univ ≤ ν (Set.Iio a ∪ (Set.Icc a b ∪ Set.Ici b)) := measure_mono hcov
      _ ≤ ν (Set.Iio a) + ν (Set.Icc a b ∪ Set.Ici b) := measure_union_le _ _
      _ ≤ ν (Set.Iio a) + (ν (Set.Icc a b) + ν (Set.Ici b)) :=
          add_le_add le_rfl (measure_union_le _ _)
      _ = ν (Set.Icc a b) + ν (Set.Ici b) := by rw [hlow, zero_add]
  have hfin_sum : ν (Set.Icc a b) + ν (Set.Ici b) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have htoReal := ENNReal.toReal_mono hfin_sum hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
  unfold uvTailMass
  linarith

/-- Explicit finite energy cutoff `E_max > 0` guaranteeing `uvTailMass ν E_max ≤ c₀ / 2`. -/
noncomputable def explicitUVCutoff (L c₀ : ℝ) : ℝ :=
  (2 * L + 1) / ((1 - Real.exp (-1)) * c₀)

lemma explicitUVCutoff_pos {L c₀ : ℝ} (hL : 0 ≤ L) (hc₀ : 0 < c₀) :
    0 < explicitUVCutoff L c₀ := by
  unfold explicitUVCutoff
  have hc := one_sub_exp_neg_one_pos
  positivity

/-- **(b1) Non-Escape of Spectral Weight into `[0, E_max]`:**
    Under uniform lower mass bound `0 < c₀ ≤ (ν_k Set.univ).toReal` and uniform small-time
    correlator-drop bound `L * t` (`0 ≤ L`), EVERY measure `ν_k` retains strictly positive
    spectral weight `(ν_k (Set.Icc 0 E_max)).toReal ≥ c₀ / 2 > 0` at `E_max = explicitUVCutoff L c₀`. -/
theorem spectral_weight_retained_in_Icc_zero {ι : Type*}
    (ν : ι → Measure ℝ) [∀ k, IsFiniteMeasure (ν k)]
    (hsupp : ∀ k, ν k (Set.Iio 0) = 0)
    {c₀ L : ℝ} (hc₀ : 0 < c₀) (hL : 0 ≤ L)
    (hmass_lo : ∀ k, c₀ ≤ (ν k Set.univ).toReal)
    (hLip : ∀ k, ∀ t : ℝ, 0 ≤ t → laplaceCorr (ν k) 0 - laplaceCorr (ν k) t ≤ L * t) :
    let E_max := explicitUVCutoff L c₀
    0 < E_max ∧
    (∀ k, uvTailMass (ν k) E_max ≤ c₀ / 2) ∧
    (∀ k, c₀ / 2 ≤ (ν k (Set.Icc 0 E_max)).toReal) := by
  dsimp only
  have hE_pos : 0 < explicitUVCutoff L c₀ := explicitUVCutoff_pos hL hc₀
  have htail : ∀ k, uvTailMass (ν k) (explicitUVCutoff L c₀) ≤ c₀ / 2 := by
    intro k
    have h1 := uvTailMass_le_of_lipschitz_correlator_drop (hsupp k) (hLip k) hE_pos
    have hce := one_sub_exp_neg_one_pos
    have h2 : L / ((1 - Real.exp (-1)) * explicitUVCutoff L c₀) ≤ c₀ / 2 := by
      unfold explicitUVCutoff
      have hden : (1 - Real.exp (-1)) * ((2 * L + 1) / ((1 - Real.exp (-1)) * c₀)) =
          (2 * L + 1) / c₀ := by
        field_simp [hce.ne', hc₀.ne']
      rw [hden, div_div_eq_mul_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * L + 1)
        (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact le_trans h1 h2
  refine ⟨hE_pos, htail, fun k => ?_⟩
  have hwin := measure_Icc_ge_total_sub_uvTailMass (a := 0) (b := explicitUVCutoff L c₀) (hsupp k)
  linarith [hmass_lo k, htail k]

/-- **(b2) Full Spectral Persistence in the Finite Physical Window `[M_phys, E_max]`:**
    Combines uniform UV tightness, mass-gap exclusion `ν_k((-∞, M_phys)) = 0` (`M_phys > 0`),
    uniform mass bounds `0 < c₀ ≤ (ν_k Set.univ).toReal ≤ C_max`, and uniform small-time
    correlator-drop control `L * t` (`0 ≤ L`) to prove BOTH:
      1. Uniform UV tightness of `{ν_k}` (via `uniform_uv_tight_iff_uniform_correlator_drop_vanishing`);
      2. Explicit finite energy cutoff `E_max > M_phys > 0` such that EVERY measure `ν_k`
         retains strictly positive spectral weight `(ν_k (Set.Icc M_phys E_max)).toReal ≥ c₀ / 2 > 0`
         inside the finite physical window `[M_phys, E_max]`, simultaneously ruling out vacuum
         collapse, gapless excitations, and UV escape to `E = ∞`. -/
theorem spectral_weight_retained_in_physical_window {ι : Type*}
    (ν : ι → Measure ℝ) [∀ k, IsFiniteMeasure (ν k)]
    {M_phys c₀ C_max L : ℝ}
    (hM_pos : 0 < M_phys) (hc₀ : 0 < c₀) (hC_pos : 0 < C_max) (hL : 0 ≤ L)
    (hgap : ∀ k, ν k (Set.Iio M_phys) = 0)
    (hmass_lo : ∀ k, c₀ ≤ (ν k Set.univ).toReal)
    (hmass_hi : ∀ k, (ν k Set.univ).toReal ≤ C_max)
    (hLip : ∀ k, ∀ t : ℝ, 0 ≤ t → laplaceCorr (ν k) 0 - laplaceCorr (ν k) t ≤ L * t) :
    let E_max := M_phys + explicitUVCutoff L c₀
    (∀ ε > 0, ∃ E_cut > 0, ∀ k, uvTailMass (ν k) E_cut ≤ ε) ∧
    M_phys < E_max ∧
    (∀ k, uvTailMass (ν k) E_max ≤ c₀ / 2) ∧
    (∀ k, c₀ / 2 ≤ (ν k (Set.Icc M_phys E_max)).toReal) := by
  dsimp only
  have hsupp : ∀ k, ν k (Set.Iio 0) = 0 := fun k =>
    measure_mono_null (Set.Iio_subset_Iio hM_pos.le) (hgap k)
  have htight := uniform_uv_tight_of_lipschitz_correlator_drop ν hsupp hC_pos hmass_hi hL hLip
  have hE0_pos : 0 < explicitUVCutoff L c₀ := explicitUVCutoff_pos hL hc₀
  have hE_gt : M_phys < M_phys + explicitUVCutoff L c₀ := by linarith
  have htail : ∀ k, uvTailMass (ν k) (M_phys + explicitUVCutoff L c₀) ≤ c₀ / 2 := by
    intro k
    have hmono : uvTailMass (ν k) (M_phys + explicitUVCutoff L c₀) ≤
        uvTailMass (ν k) (explicitUVCutoff L c₀) := by
      unfold uvTailMass
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Set.Ici_subset_Ici.mpr (by linarith)))
    have h1 := (spectral_weight_retained_in_Icc_zero ν hsupp hc₀ hL hmass_lo hLip).2.1 k
    exact le_trans hmono h1
  refine ⟨htight, hE_gt, htail, fun k => ?_⟩
  have hwin := measure_Icc_ge_total_sub_uvTailMass (a := M_phys)
    (b := M_phys + explicitUVCutoff L c₀) (hgap k)
  linarith [hmass_lo k, htail k]

end SpectralNonEscapeAndUVTightness

-- ============================================================================
-- Section 3: Continuum Non-Triviality (Survival of Non-Gaussian 4-Point
--            Connected Ursell Cumulant)
-- ============================================================================

section NonGaussianUrsellCumulant

/-- The connected 4-point Ursell cumulant measuring deviation from Gaussian (Wick) factorization:
    `U_4(1,2,3,4) := S_4(1,2,3,4) - (S_2(1,2) S_2(3,4) + S_2(1,3) S_2(2,4) + S_2(1,4) S_2(2,3))`.
    For any centered Gaussian free field, `ursell4 = 0` identically by Wick's theorem. -/
def ursell4 (S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 : ℝ) : ℝ :=
  S4 - (S2_12 * S2_34 + S2_13 * S2_24 + S2_14 * S2_23)

/-- **Continuum Convergence of the 4-Point Ursell Cumulant:**
    Along any convergent sequence of 2-point and 4-point Schwinger functions,
    the connected 4-point Ursell cumulant converges to the limiting Ursell cumulant. -/
theorem ursell4_tendsto
    {S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 : ℕ → ℝ}
    {S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim : ℝ}
    (h4 : Tendsto S4 atTop (nhds S4_lim))
    (h12 : Tendsto S2_12 atTop (nhds S2_12_lim))
    (h34 : Tendsto S2_34 atTop (nhds S2_34_lim))
    (h13 : Tendsto S2_13 atTop (nhds S2_13_lim))
    (h24 : Tendsto S2_24 atTop (nhds S2_24_lim))
    (h14 : Tendsto S2_14 atTop (nhds S2_14_lim))
    (h23 : Tendsto S2_23 atTop (nhds S2_23_lim)) :
    Tendsto
      (fun n => ursell4 (S4 n) (S2_12 n) (S2_34 n) (S2_13 n) (S2_24 n) (S2_14 n) (S2_23 n))
      atTop
      (nhds (ursell4 S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim)) := by
  unfold ursell4
  exact h4.sub (((h12.mul h34).add (h13.mul h24)).add (h14.mul h23))

/-- **Preservation of Uniform Non-Gaussian Lower Bound on the 4-Point Ursell Cumulant:**
    If `u₀ ≤ |ursell4_n|` for all `n` along a convergent sequence of Schwinger functions,
    then `u₀ ≤ |ursell4_lim|`. -/
theorem ursell4_abs_ge_of_tendsto
    {S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 : ℕ → ℝ}
    {S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim u₀ : ℝ}
    (h4 : Tendsto S4 atTop (nhds S4_lim))
    (h12 : Tendsto S2_12 atTop (nhds S2_12_lim))
    (h34 : Tendsto S2_34 atTop (nhds S2_34_lim))
    (h13 : Tendsto S2_13 atTop (nhds S2_13_lim))
    (h24 : Tendsto S2_24 atTop (nhds S2_24_lim))
    (h14 : Tendsto S2_14 atTop (nhds S2_14_lim))
    (h23 : Tendsto S2_23 atTop (nhds S2_23_lim))
    (hlb : ∀ n, u₀ ≤ |ursell4 (S4 n) (S2_12 n) (S2_34 n) (S2_13 n) (S2_24 n) (S2_14 n) (S2_23 n)|) :
    u₀ ≤ |ursell4 S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim| := by
  have hconv := ursell4_tendsto h4 h12 h34 h13 h24 h14 h23
  exact ge_of_tendsto' ((continuous_abs.tendsto _).comp hconv) hlb

/-- **Strict Non-Gaussianity (Non-Triviality) of the Continuum Limit:**
    When `u₀ > 0`, `ursell4_lim ≠ 0`, proving the limiting Schwinger functions violate Wick's
    theorem and cannot represent a Gaussian free field. -/
theorem ursell4_ne_zero_of_uniform_lower_bound
    {S4 S2_12 S2_34 S2_13 S2_24 S2_14 S2_23 : ℕ → ℝ}
    {S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim u₀ : ℝ}
    (hu₀ : 0 < u₀)
    (h4 : Tendsto S4 atTop (nhds S4_lim))
    (h12 : Tendsto S2_12 atTop (nhds S2_12_lim))
    (h34 : Tendsto S2_34 atTop (nhds S2_34_lim))
    (h13 : Tendsto S2_13 atTop (nhds S2_13_lim))
    (h24 : Tendsto S2_24 atTop (nhds S2_24_lim))
    (h14 : Tendsto S2_14 atTop (nhds S2_14_lim))
    (h23 : Tendsto S2_23 atTop (nhds S2_23_lim))
    (hlb : ∀ n, u₀ ≤ |ursell4 (S4 n) (S2_12 n) (S2_34 n) (S2_13 n) (S2_24 n) (S2_14 n) (S2_23 n)|) :
    ursell4 S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim ≠ 0 := by
  have hge := ursell4_abs_ge_of_tendsto h4 h12 h34 h13 h24 h14 h23 hlb
  have hpos : 0 < |ursell4 S4_lim S2_12_lim S2_34_lim S2_13_lim S2_24_lim S2_14_lim S2_23_lim| :=
    lt_of_lt_of_le hu₀ hge
  exact abs_pos.mp hpos

/-- **Joint Tychonoff Extraction of Non-Trivial Limiting `(S2_lim, S4_lim)` and OS Hilbert Space:**
    For any countable observable index set `α` and uniformly bounded finite-volume 2-point and
    4-point Schwinger functions `(S2 k, S4 k)` where each `S2 k` is symmetric and reflection
    positive, Tychonoff compactness (`exists_limiting_schwinger_of_uniform_bound`) extracts a
    single common strictly increasing subsequence `φ : ℕ → ℕ` and limiting Schwinger functions
    `(S2_lim, S4_lim)` such that:
      1. `S2 (φ n) → S2_lim` and `S4 (φ n) → S4_lim` pointwise;
      2. `S2_lim` is symmetric and reflection positive (`limit_kernel_symm`,
         `limit_kernel_reflection_positive`), constructing the actual complete limiting OS
         Hilbert space `OSHilbert (limitOSForm S2_lim hSymm_lim hRP_lim)`;
      3. At any 4-tuple `(i₁, i₂, i₃, i₄)` with uniform non-Gaussian lower bound `u₀ > 0`,
         the limiting 4-point Ursell cumulant satisfies `u₀ ≤ |ursell4_lim|` and is strictly
         nonzero. -/
theorem exists_nontrivial_continuum_schwinger_and_os_hilbert
    {α : Type*} [Countable α]
    (B2 : α → α → ℝ) (B4 : α → α → α → α → ℝ)
    (S2 : ℕ → α → α → ℝ) (S4 : ℕ → α → α → α → α → ℝ)
    (hB2 : ∀ k i j, |S2 k i j| ≤ B2 i j)
    (hB4 : ∀ k i₁ i₂ i₃ i₄, |S4 k i₁ i₂ i₃ i₄| ≤ B4 i₁ i₂ i₃ i₄)
    (hSymm : ∀ k i j, S2 k i j = S2 k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (S2 k) c c)
    (i₁ i₂ i₃ i₄ : α) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hUrsell : ∀ k,
      u₀ ≤ |ursell4 (S4 k i₁ i₂ i₃ i₄) (S2 k i₁ i₂) (S2 k i₃ i₄)
        (S2 k i₁ i₃) (S2 k i₂ i₄) (S2 k i₁ i₄) (S2 k i₂ i₃)|) :
    ∃ (φ : ℕ → ℕ) (S2_lim : α → α → ℝ) (S4_lim : α → α → α → α → ℝ)
      (hSymm_lim : ∀ i j, S2_lim i j = S2_lim j i)
      (hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin S2_lim c c),
      StrictMono φ ∧
      (∀ i j, Tendsto (fun n => S2 (φ n) i j) atTop (nhds (S2_lim i j))) ∧
      (∀ a b c d, Tendsto (fun n => S4 (φ n) a b c d) atTop (nhds (S4_lim a b c d))) ∧
      Nonempty (OSHilbert (limitOSForm S2_lim hSymm_lim hRP_lim)) ∧
      u₀ ≤ |ursell4 (S4_lim i₁ i₂ i₃ i₄) (S2_lim i₁ i₂) (S2_lim i₃ i₄)
        (S2_lim i₁ i₃) (S2_lim i₂ i₄) (S2_lim i₁ i₄) (S2_lim i₂ i₃)| ∧
      ursell4 (S4_lim i₁ i₂ i₃ i₄) (S2_lim i₁ i₂) (S2_lim i₃ i₄)
        (S2_lim i₁ i₃) (S2_lim i₂ i₄) (S2_lim i₁ i₄) (S2_lim i₂ i₃) ≠ 0 := by
  let B : Sum (α × α) (α × α × α × α) → ℝ :=
    Sum.elim (fun p => B2 p.1 p.2) (fun q => B4 q.1 q.2.1 q.2.2.1 q.2.2.2)
  let S : ℕ → Sum (α × α) (α × α × α × α) → ℝ := fun k =>
    Sum.elim (fun p => S2 k p.1 p.2) (fun q => S4 k q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hB : ∀ k x, |S k x| ≤ B x := by
    intro k x
    cases x with
    | inl p => exact hB2 k p.1 p.2
    | inr q => exact hB4 k q.1 q.2.1 q.2.2.1 q.2.2.2
  obtain ⟨φ, S_lim, hφ_mono, _, hS_lim⟩ :=
    exists_limiting_schwinger_of_uniform_bound B S hB
  let S2_lim : α → α → ℝ := fun i j => S_lim (Sum.inl (i, j))
  let S4_lim : α → α → α → α → ℝ := fun a b c d => S_lim (Sum.inr (a, b, c, d))
  have hS2_lim : ∀ i j, Tendsto (fun n => S2 (φ n) i j) atTop (nhds (S2_lim i j)) :=
    fun i j => hS_lim (Sum.inl (i, j))
  have hS4_lim : ∀ a b c d, Tendsto (fun n => S4 (φ n) a b c d) atTop (nhds (S4_lim a b c d)) :=
    fun a b c d => hS_lim (Sum.inr (a, b, c, d))
  have hSymm_lim : ∀ i j, S2_lim i j = S2_lim j i :=
    limit_kernel_symm hSymm hS2_lim
  have hRP_lim : ∀ c : α →₀ ℝ, 0 ≤ kernelBilin S2_lim c c :=
    limit_kernel_reflection_positive hRP hS2_lim
  have hU_ge :=
    ursell4_abs_ge_of_tendsto (hS4_lim i₁ i₂ i₃ i₄) (hS2_lim i₁ i₂) (hS2_lim i₃ i₄)
      (hS2_lim i₁ i₃) (hS2_lim i₂ i₄) (hS2_lim i₁ i₄) (hS2_lim i₂ i₃) (fun n => hUrsell (φ n))
  have hU_ne :=
    ursell4_ne_zero_of_uniform_lower_bound hu₀ (hS4_lim i₁ i₂ i₃ i₄) (hS2_lim i₁ i₂)
      (hS2_lim i₃ i₄) (hS2_lim i₁ i₃) (hS2_lim i₂ i₄) (hS2_lim i₁ i₄) (hS2_lim i₂ i₃)
      (fun n => hUrsell (φ n))
  exact ⟨φ, S2_lim, S4_lim, hSymm_lim, hRP_lim, hφ_mono, hS2_lim, hS4_lim, ⟨0⟩, hU_ge, hU_ne⟩

end NonGaussianUrsellCumulant

-- ============================================================================
-- Section 4: Axiom Audit
-- ============================================================================

#print axioms tendsto_floor_div_mul_spacing
#print axioms exp_neg_latticeGap_le_exp_neg_physMass
#print axioms continuum_physical_time_exp_decay_transfer
#print axioms exists_continuum_physical_time_correlator_with_gap
#print axioms uvTailMass_le_of_lipschitz_correlator_drop
#print axioms uniform_uv_tight_of_lipschitz_correlator_drop
#print axioms spectral_weight_retained_in_Icc_zero
#print axioms spectral_weight_retained_in_physical_window
#print axioms ursell4_tendsto
#print axioms ursell4_abs_ge_of_tendsto
#print axioms ursell4_ne_zero_of_uniform_lower_bound
#print axioms exists_nontrivial_continuum_schwinger_and_os_hilbert

end MathIR.YM.WilsonContinuumScalingAndNontriviality
