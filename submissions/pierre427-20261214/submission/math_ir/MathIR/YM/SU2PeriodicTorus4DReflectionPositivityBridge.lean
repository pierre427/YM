/-
  MathIR/YM/SU2PeriodicTorus4DReflectionPositivityBridge.lean
  -----------------------------------------------------------
  Unconditional First-Principles Proof of Exact 4-Axis Site-Reflection Positivity
  (`Is4DReflectionPositive`) on the Concrete 4D Periodic Hypercubic Torus
  `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` under the Physical `SU(2)` Wilson
  Measure with `canonicalHaarSU2`, and 100% Assumption-Free Volume-Uniform Weak-Coupling
  Large-Field & Staple-Cancellation Exponential Suppression (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priorities A, B, C, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D):
  - **ELIMINATES** the remaining `Is4DReflectionPositive` hypothesis from
    `SU2PhysicalChessboardMatchingBridge` and `SU2WeakCouplingFullChainClosureBridge`
    on every concrete dyadic 4D periodic torus `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)`
    (`1 ≤ k₀, k₁, k₂, k₃`).
  - **ELIMINATES** all `HasWeylSemicircleLaw`, free-energy `κ`, `RootedForest`, and
    abstract matching hypotheses simultaneously by composing:
    (1) First-principles 4-axis site-reflection factorization & Cauchy–Schwarz on
        `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` with `canonicalHaarSU2`,
    (2) `SU2PhysicalChessboard.chessboard_subset_4d`,
    (3) `SU2PeriodicTorus4DConstructionBridge` (`periodicTorus4D`, `torusSpanningTree`,
        `wilsonExpect_comp_shiftEdge`),
    (4) `SU2CanonicalHaarWeylUnification.hasWeylSemicircleLaw_canonicalHaarSU2`,
    (5) `SU2GaugeFixedFreeEnergy.chessboard_weak_coupling_kappa_discharged_uniform`, and
    (6) `SU2NoStapleCancellation.prob_staple_cancellation_le`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Inversion-Invariance of `canonicalHaarSU2`:**
     - `measurePreserving_inv_canonicalHaarSU2 : MeasurePreserving Inv.inv canonicalHaarSU2 canonicalHaarSU2`.
  2. **Exact Site-Reflection Along Every Axis `μ : Fin 4` (Zero Straddling Plaquettes):**
     - Site reflection `siteReflFin t = (n - t) % n` and cell reflection `cellReflFin t = n - 1 - t`,
       with exact involution and `incFin (cellReflFin t) = siteReflFin t`.
     - Exact 3-way partition of all `4 V` edges (`EdgeSide`: `bdy | pos | neg`) and all `6 V`
       plaquettes (`PlaqSide`: `bdy | pos | neg`), with zero straddling plaquettes:
       every `bdy` plaquette uses only `bdy` edges; every `pos` plaquette uses only `bdy ∪ pos`
       edges; `reflEdge μ` fixes `bdy` and swaps `pos ↔ neg`; `reflPlaq μ` fixes `bdy` and swaps
       `pos ↔ neg`; and `halfTr (plaqHolonomy L (reflConfig μ U) p) = halfTr (plaqHolonomy L U (reflPlaq μ p))`.
     - Exact Boltzmann factorization `wilsonBoltzmann β L U = W_bdy * W_pos * W_pos(Θ U)` and
       measure-preserving Fubini splitting `reconstructConfig μ` of `prodHaarMeasure L.E canonicalHaarSU2`
       into `μ_bdy ⊗ (μ_pos ⊗ μ_pos)`.
     - `periodicTorus4D_axis_rp_cauchy_schwarz`: exact reflection-positivity Cauchy–Schwarz
       `(wilsonExpect (F · G∘Θ))² ≤ wilsonExpect (F · F∘Θ) * wilsonExpect (G · G∘Θ)` for any
       bounded measurable observables `F, G` supported on `bdy ∪ pos`.
  3. **Exact 4-Cube Cell `cubePlaqs` & Unconditional `Is4DReflectionPositive`:**
     - `cubePlaqs x : Finset (Fin L.P)`: the 24 boundary plaquettes of the unit 4-cube `Q(x)`
       at `x : Torus4D k₀ k₁ k₂ k₃`, containing `(x, π)` for all `π : Fin 6`, with exact
       `4`-fold incidence `∑ x, ∑ p ∈ cubePlaqs x, d p ≤ 4 * ∑ p, d p`, support inside `bdy ∪ pos`
       whenever `coordAxis x μ < 2^k_μ / 2`, and exact reflection covariance
       `reflPlaq μ '' cubePlaqs x = cubePlaqs (cellReflVert μ x)` on ALL 4 axes simultaneously.
     - `cubeAnyDefectInd ε x U`: indicator of `{∃ p ∈ cubePlaqs x, ε ≤ 1 - halfTr (plaqHolonomy L U p)}`.
     - `physicalCubeExpect_is4DReflectionPositive`: **100% UNCONDITIONAL** proof of
       `Is4DReflectionPositive (physicalCubeExpect k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β ε)`.
  4. **Headline Zero-Hypothesis 4D Weak-Coupling Suppression Theorems:**
     - `su2_4d_periodic_torus_unconditional_weak_coupling_suppression`: for ANY `ε > 0`, there
       exists a single volume-independent `β₀(ε) ≥ 1` such that on EVERY concrete 4D periodic
       torus `L := periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` (`1 ≤ k_μ`) with
       `canonicalHaarSU2` and EVERY `β ≥ β₀`:
       (a) `Is4DReflectionPositive (physicalCubeExpect ... β ε)` holds unconditionally,
       (b) Multi-cube exponential suppression for every subset `S`:
           `∫ U, (∏ x ∈ S, cubeAnyDefectInd ... ε x U) ∂μ_W ≤ Real.exp (-(1 / 8) * β * ε * S.card)`,
       (c) Volume-uniform single-plaquette exponential suppression for EVERY plaquette `p : Fin L.P`:
           `(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2) {U | ε ≤ 1 - halfTr (plaqHolonomy L U p)}).toReal ≤ Real.exp (-(1 / 8) * β * ε)`.
     - `su2_4d_periodic_torus_unconditional_staple_cancellation_suppression`: zero-hypothesis
       specialization at `ε = 1 / 12` proving volume-uniform exponential suppression of 6-staple
       cancellation `≤ 6 * Real.exp (-(1 / 96) * β)` for every link on `periodicTorus4D`.

  `what_it_does_not_establish`:
  - Establishes exact 4-axis site-reflection positivity and volume-uniform weak-coupling
    localized large-field / single-plaquette / staple-cancellation exponential suppression on
    every finite 4D periodic torus `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` (`1 ≤ k_μ`),
    but does NOT establish:
    * the infinite-volume (thermodynamic) limit `k_μ → ∞`,
    * uniform-in-volume 4D weak-coupling Dobrushin/Poincaré contraction or exponential decay
      of connected 2-point correlations (mass gap at weak coupling),
    * the continuum limit `a ↓ 0` or the 4D `SU(2)` Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge
import MathIR.YM.SU2PeriodicTorus4DConstructionBridge
import MathIR.YM.SU2PhysicalChessboardMatchingBridge
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2NoStapleCancellationBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2PhysicalChessboard
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2NoStapleCancellation

namespace MathIR.YM.SU2PeriodicTorus4DReflectionPositivity

noncomputable section

-- ============================================================================
-- Section 1: Inversion-Invariance of `canonicalHaarSU2` & Elementary Helpers
-- ============================================================================

/-- **Inversion-Invariance of `canonicalHaarSU2`:**
    Because `canonicalHaarSU2` is a bi-invariant probability Haar measure on compact `SU(2)`,
    the group inversion map `u ↦ u⁻¹` preserves `canonicalHaarSU2`. -/
theorem measurePreserving_inv_canonicalHaarSU2 :
    MeasurePreserving (Inv.inv : SU2 → SU2) canonicalHaarSU2 canonicalHaarSU2 := by
  have hmeas_inv : Measurable (Inv.inv : SU2 → SU2) := continuous_inv.measurable
  refine ⟨hmeas_inv, ?_⟩
  set ν : Measure SU2 := Measure.map (Inv.inv : SU2 → SU2) canonicalHaarSU2
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas_inv.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro g
    have hmeas_l : Measurable (fun u : SU2 => g * u) := (continuous_const_mul g).measurable
    have hmeas_r : Measurable (fun u : SU2 => u * g⁻¹) := (continuous_mul_const g⁻¹).measurable
    change Measure.map (fun u : SU2 => g * u) (Measure.map Inv.inv canonicalHaarSU2) =
      Measure.map Inv.inv canonicalHaarSU2
    rw [Measure.map_map hmeas_l hmeas_inv]
    have hcomp : (fun u : SU2 => g * u) ∘ Inv.inv = Inv.inv ∘ (fun u : SU2 => u * g⁻¹) := by
      funext u
      simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map hmeas_inv hmeas_r,
      (measurePreserving_mul_right canonicalHaarSU2 g⁻¹).map_eq]
  have hEq : canonicalHaarSU2 = ν :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv ν).mpr
      (by simp [su2PositiveCompactUniv])
  exact hEq.symm

/-- Elementary quadratic discriminant inequality: if `a + 2 * t * b + t^2 * c ≥ 0` for all
    `t : ℝ`, then `b^2 ≤ a * c`. -/
private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ}
    (hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases hc : c = 0
  · subst hc
    have hb : b = 0 := by
      by_contra hne
      have h := hq (-(a + 1) / (2 * b))
      have hmul : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
        field_simp [hne]
      linarith
    rw [hb]
    norm_num
  · have hc_nn : 0 ≤ c := by
      by_contra hlt
      push Not at hlt
      have h := hq (|a| + 2 * |b| + 1)
      have ht_ge1 : (1 : ℝ) ≤ |a| + 2 * |b| + 1 := by
        linarith [abs_nonneg a, abs_nonneg b]
      have hpos : 0 < (|a| + 2 * |b| + 1) ^ 2 := by positivity
      -- Choose large enough t: use t = (|a| + 2*|b| + 1) / (-c)
      have hnegc : 0 < -c := by linarith
      set T : ℝ := (|a| + 2 * |b| + 1) / (-c) + 1
      have hT_pos : 0 < T := by positivity
      have hqT := hq T
      have hT_c : T * (-c) ≥ |a| + 2 * |b| + 1 := by
        dsimp only [T]
        have h1 : ((|a| + 2 * |b| + 1) / (-c) + 1) * (-c) = |a| + 2 * |b| + 1 + (-c) := by
          field_simp [hnegc.ne']
          ring
        linarith
      have h1 : a ≤ |a| := le_abs_self a
      have h2 : 2 * T * b ≤ 2 * T * |b| := by
        nlinarith [le_abs_self b, hT_pos]
      have h3 : T ^ 2 * c = -(T * (T * (-c))) := by ring
      have h4 : T * (T * (-c)) ≥ T * (|a| + 2 * |b| + 1) := by
        nlinarith [hT_pos, hT_c]
      have h5 : T ≥ 1 := by
        dsimp only [T]
        have : 0 ≤ (|a| + 2 * |b| + 1) / (-c) := by positivity
        linarith
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc)
    have h := hq (-b / c)
    have hsimp : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hc_pos.ne']
      ring
    rw [hsimp] at h
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg h hc_pos.le
      rwa [div_mul_cancel₀ _ hc_pos.ne'] at this
    linarith

lemma two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

lemma two_mul_half_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * (2 ^ k / 2) = 2 ^ k := by
  have h : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  omega

lemma half_two_pow_pos {k : ℕ} (hk : 1 ≤ k) : 0 < 2 ^ k / 2 := by
  have h := two_le_two_pow hk
  omega

/-- Reducible volume abbreviation `2^k₀ * 2^k₁ * 2^k₂ * 2^k₃` (definitionally equal to
    `torus4DVol k₀ k₁ k₂ k₃` and `(periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃) ...).V`). -/
abbrev dyadicVol (k₀ k₁ k₂ k₃ : ℕ) : ℕ :=
  2 ^ k₀ * 2 ^ k₁ * 2 ^ k₂ * 2 ^ k₃

/-- Concrete dyadic 4D periodic hypercubic torus `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)`. -/
abbrev dyadicTorus4D (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) : FiniteLattice :=
  periodicTorus4D (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
    (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃)

-- ============================================================================
-- Section 2: Exact Site-Reflection & 3-Way Partition on `periodicTorus4D`
--            (Zero Straddling Plaquettes!)
-- ============================================================================

/-- Site reflection `t ↦ (n - t) % n` on `Fin n` (fixes `0` and `n / 2` for even `n`). -/
def siteReflFin {n : ℕ} (t : Fin n) : Fin n :=
  ⟨(n - t.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩

/-- Cell reflection `t ↦ n - 1 - t` on `Fin n` (fixed-point-free swap of halves for even `n`). -/
def cellReflFin {n : ℕ} (t : Fin n) : Fin n :=
  ⟨n - 1 - t.val, by omega⟩

lemma siteReflFin_invol {n : ℕ} (t : Fin n) : siteReflFin (siteReflFin t) = t := by
  ext
  simp only [siteReflFin]
  by_cases ht : t.val = 0
  · simp [ht]
  · have h1 : (n - t.val) % n = n - t.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - (n - t.val) = t.val := by omega
    rw [h2, Nat.mod_eq_of_lt t.isLt]

lemma cellReflFin_invol {n : ℕ} (t : Fin n) : cellReflFin (cellReflFin t) = t := by
  ext
  simp only [cellReflFin]
  omega

/-- Key geometric identity: `siteReflFin (incFin t) = cellReflFin t`. -/
lemma siteReflFin_incFin {n : ℕ} (t : Fin n) : siteReflFin (incFin t) = cellReflFin t := by
  ext
  simp only [siteReflFin, incFin, cellReflFin]
  by_cases ht : t.val + 1 < n
  · rw [Nat.mod_eq_of_lt ht]
    have h1 : n - (t.val + 1) = n - 1 - t.val := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  · have heq : t.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    omega

/-- Dual key geometric identity: `incFin (cellReflFin t) = siteReflFin t`. -/
lemma incFin_cellReflFin {n : ℕ} (t : Fin n) : incFin (cellReflFin t) = siteReflFin t := by
  ext
  simp only [incFin, cellReflFin, siteReflFin]
  by_cases ht : t.val = 0
  · have h1 : n - 1 + 1 = n := by omega
    simp [ht, h1]
  · have h1 : n - 1 - t.val + 1 = n - t.val := by omega
    rw [h1]

/-- Extract the `μ`-th natural-number coordinate of a 4D torus vertex. -/
def coordAxis {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) : Fin 4 → ℕ
  | ⟨0, _⟩ => x.1.val
  | ⟨1, _⟩ => x.2.1.val
  | ⟨2, _⟩ => x.2.2.1.val
  | ⟨3, _⟩ => x.2.2.2.val

/-- Side length along axis `μ` on `dyadicTorus4D k₀ k₁ k₂ k₃`. -/
def axisLen (k₀ k₁ k₂ k₃ : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => 2 ^ k₀
  | ⟨1, _⟩ => 2 ^ k₁
  | ⟨2, _⟩ => 2 ^ k₂
  | ⟨3, _⟩ => 2 ^ k₃

/-- Half-side length `2 ^ k_μ / 2` along axis `μ`. -/
def axisHalfLen (k₀ k₁ k₂ k₃ : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => 2 ^ k₀ / 2
  | ⟨1, _⟩ => 2 ^ k₁ / 2
  | ⟨2, _⟩ => 2 ^ k₂ / 2
  | ⟨3, _⟩ => 2 ^ k₃ / 2

lemma coordAxis_lt {k₀ k₁ k₂ k₃ : ℕ} (x : Torus4D k₀ k₁ k₂ k₃) (μ : Fin 4) :
    coordAxis x μ < axisLen k₀ k₁ k₂ k₃ μ := by
  fin_cases μ
  · exact x.1.isLt
  · exact x.2.1.isLt
  · exact x.2.2.1.isLt
  · exact x.2.2.2.isLt

lemma two_mul_axisHalfLen {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4) :
    2 * axisHalfLen k₀ k₁ k₂ k₃ μ = axisLen k₀ k₁ k₂ k₃ μ := by
  fin_cases μ
  · exact two_mul_half_two_pow hk₀
  · exact two_mul_half_two_pow hk₁
  · exact two_mul_half_two_pow hk₂
  · exact two_mul_half_two_pow hk₃

lemma axisHalfLen_pos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4) :
    0 < axisHalfLen k₀ k₁ k₂ k₃ μ := by
  fin_cases μ
  · exact half_two_pow_pos hk₀
  · exact half_two_pow_pos hk₁
  · exact half_two_pow_pos hk₂
  · exact half_two_pow_pos hk₃

/-- Site-reflection of a 4D torus vertex across `x_μ = 0` and `x_μ = m_μ`. -/
def siteReflVert {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    TorusVert L₀ L₁ L₂ L₃ :=
  match μ with
  | ⟨0, _⟩ => (siteReflFin x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, siteReflFin x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, siteReflFin x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, siteReflFin x.2.2.2)

/-- Cell-reflection of a 4D torus vertex along axis `μ` (`x_μ ↦ L_μ - 1 - x_μ`). -/
def cellReflVert {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    TorusVert L₀ L₁ L₂ L₃ :=
  match μ with
  | ⟨0, _⟩ => (cellReflFin x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, cellReflFin x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, cellReflFin x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, cellReflFin x.2.2.2)

lemma siteReflVert_invol {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    siteReflVert μ (siteReflVert μ x) = x := by
  fin_cases μ <;> simp [siteReflVert, siteReflFin_invol]

lemma cellReflVert_invol {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    cellReflVert μ (cellReflVert μ x) = x := by
  fin_cases μ <;> simp [cellReflVert, cellReflFin_invol]

lemma siteReflVert_shiftAxis_self {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    siteReflVert μ (shiftAxis x μ) = cellReflVert μ x := by
  fin_cases μ <;> simp [siteReflVert, shiftAxis, cellReflVert, siteReflFin_incFin]

lemma shiftAxis_cellReflVert_self {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (x : TorusVert L₀ L₁ L₂ L₃) :
    shiftAxis (cellReflVert μ x) μ = siteReflVert μ x := by
  fin_cases μ <;> simp [siteReflVert, shiftAxis, cellReflVert, incFin_cellReflFin]

lemma siteReflVert_shiftAxis_ne {L₀ L₁ L₂ L₃ : ℕ} {μ ν : Fin 4} (hne : ν ≠ μ)
    (x : TorusVert L₀ L₁ L₂ L₃) :
    siteReflVert μ (shiftAxis x ν) = shiftAxis (siteReflVert μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> simp_all [siteReflVert, shiftAxis]

lemma cellReflVert_shiftAxis_ne {L₀ L₁ L₂ L₃ : ℕ} {μ ν : Fin 4} (hne : ν ≠ μ)
    (x : TorusVert L₀ L₁ L₂ L₃) :
    cellReflVert μ (shiftAxis x ν) = shiftAxis (cellReflVert μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> simp_all [cellReflVert, shiftAxis]

lemma coordAxis_shiftAxis_ne {L₀ L₁ L₂ L₃ : ℕ} {μ ν : Fin 4} (hne : ν ≠ μ)
    (x : TorusVert L₀ L₁ L₂ L₃) :
    coordAxis (shiftAxis x ν) μ = coordAxis x μ := by
  fin_cases μ <;> fin_cases ν <;> simp_all [coordAxis, shiftAxis]

lemma coordAxis_shiftAxis_self {k₀ k₁ k₂ k₃ : ℕ} (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃) :
    coordAxis (shiftAxis x μ) μ = (coordAxis x μ + 1) % axisLen k₀ k₁ k₂ k₃ μ := by
  fin_cases μ <;> rfl

lemma coordAxis_siteReflVert_self {k₀ k₁ k₂ k₃ : ℕ} (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃) :
    coordAxis (siteReflVert μ x) μ =
      (axisLen k₀ k₁ k₂ k₃ μ - coordAxis x μ) % axisLen k₀ k₁ k₂ k₃ μ := by
  fin_cases μ <;> rfl

lemma coordAxis_cellReflVert_self {k₀ k₁ k₂ k₃ : ℕ} (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃) :
    coordAxis (cellReflVert μ x) μ = axisLen k₀ k₁ k₂ k₃ μ - 1 - coordAxis x μ := by
  fin_cases μ <;> rfl

lemma siteReflVert_eq_self_of_bdy {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃)
    (hbdy : coordAxis x μ = 0 ∨ coordAxis x μ = axisHalfLen k₀ k₁ k₂ k₃ μ) :
    siteReflVert μ x = x := by
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hm := axisHalfLen_pos hk₀ hk₁ hk₂ hk₃ μ
  fin_cases μ <;>
    (simp only [coordAxis, axisHalfLen, axisLen] at hbdy h2m hm;
     rcases hbdy with h0 | hm_eq)
  · refine Prod.ext (Fin.ext ?_) rfl
    simp [siteReflVert, siteReflFin, h0]
  · refine Prod.ext (Fin.ext ?_) rfl
    simp only [siteReflVert, siteReflFin, hm_eq]
    have : 2 ^ k₀ - 2 ^ k₀ / 2 = 2 ^ k₀ / 2 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    simp [siteReflVert, siteReflFin, h0]
  · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    simp only [siteReflVert, siteReflFin, hm_eq]
    have : 2 ^ k₁ - 2 ^ k₁ / 2 = 2 ^ k₁ / 2 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
    simp [siteReflVert, siteReflFin, h0]
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
    simp only [siteReflVert, siteReflFin, hm_eq]
    have : 2 ^ k₂ - 2 ^ k₂ / 2 = 2 ^ k₂ / 2 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    simp [siteReflVert, siteReflFin, h0]
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    simp only [siteReflVert, siteReflFin, hm_eq]
    have : 2 ^ k₃ - 2 ^ k₃ / 2 = 2 ^ k₃ / 2 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]

-- Edge reflection, orientation flip, and configuration reflection

/-- Edge reflection on `TorusEdge`: reverses normal edges (`ν = μ`) at `cellReflVert μ x`
    and reflects parallel edges (`ν ≠ μ`) via `siteReflVert μ x`. -/
def reflEdgeAux {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (em : TorusEdge L₀ L₁ L₂ L₃) :
    TorusEdge L₀ L₁ L₂ L₃ :=
  if em.2 = μ then (cellReflVert μ em.1, em.2) else (siteReflVert μ em.1, em.2)

/-- Orientation flip indicator for edge reflection: `true` iff the edge is normal to the
    reflection hyperplane (`em.2 = μ`). -/
def reflFlipAux {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (em : TorusEdge L₀ L₁ L₂ L₃) : Bool :=
  decide (em.2 = μ)

lemma reflEdgeAux_invol {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (em : TorusEdge L₀ L₁ L₂ L₃) :
    reflEdgeAux μ (reflEdgeAux μ em) = em := by
  unfold reflEdgeAux
  split_ifs with h
  · simp [cellReflVert_invol]
  · simp [siteReflVert_invol]

lemma reflFlipAux_reflEdgeAux {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (em : TorusEdge L₀ L₁ L₂ L₃) :
    reflFlipAux μ (reflEdgeAux μ em) = reflFlipAux μ em := by
  unfold reflFlipAux reflEdgeAux
  split_ifs <;> rfl

/-- Edge reflection as an involutive equivalence on `Fin (4 * V)`. -/
def reflEdge (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) :
    Fin (4 * (L₀ * L₁ * L₂ * L₃)) ≃ Fin (4 * (L₀ * L₁ * L₂ * L₃)) where
  toFun e := torusEdgeEquiv L₀ L₁ L₂ L₃ (reflEdgeAux μ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e))
  invFun e := torusEdgeEquiv L₀ L₁ L₂ L₃ (reflEdgeAux μ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e))
  left_inv e := by simp [reflEdgeAux_invol]
  right_inv e := by simp [reflEdgeAux_invol]

/-- Orientation flip indicator on `Fin (4 * V)`. -/
def reflFlip (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) : Bool :=
  reflFlipAux μ ((torusEdgeEquiv L₀ L₁ L₂ L₃).symm e)

lemma reflEdge_invol (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) :
    reflEdge L₀ L₁ L₂ L₃ μ (reflEdge L₀ L₁ L₂ L₃ μ e) = e :=
  (reflEdge L₀ L₁ L₂ L₃ μ).left_inv e

lemma reflFlip_reflEdge (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) :
    reflFlip L₀ L₁ L₂ L₃ μ (reflEdge L₀ L₁ L₂ L₃ μ e) = reflFlip L₀ L₁ L₂ L₃ μ e := by
  simp [reflFlip, reflEdge, reflFlipAux_reflEdgeAux]

/-- Site-reflection involution `Θ_μ` on gauge configurations `GaugeConfig (4 * V)`. -/
def reflConfig (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4)
    (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃))) :
    GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃)) :=
  fun e =>
    if reflFlip L₀ L₁ L₂ L₃ μ e then (U (reflEdge L₀ L₁ L₂ L₃ μ e))⁻¹
    else U (reflEdge L₀ L₁ L₂ L₃ μ e)

lemma reflConfig_invol (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4)
    (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃))) :
    reflConfig L₀ L₁ L₂ L₃ μ (reflConfig L₀ L₁ L₂ L₃ μ U) = U := by
  funext e
  simp only [reflConfig, reflFlip_reflEdge, reflEdge_invol]
  cases reflFlip L₀ L₁ L₂ L₃ μ e <;> simp

-- Plaquette reflection and exact `halfTr (plaqHolonomy)` covariance

/-- Plaquette reflection on `TorusPlaq`: uses `cellReflVert μ` for perpendicular plaquettes
    and `siteReflVert μ` for parallel plaquettes. -/
def reflPlaqAux {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (q : TorusPlaq L₀ L₁ L₂ L₃) :
    TorusPlaq L₀ L₁ L₂ L₃ :=
  if μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2 then
    (cellReflVert μ q.1, q.2)
  else
    (siteReflVert μ q.1, q.2)

lemma reflPlaqAux_invol {L₀ L₁ L₂ L₃ : ℕ} (μ : Fin 4) (q : TorusPlaq L₀ L₁ L₂ L₃) :
    reflPlaqAux μ (reflPlaqAux μ q) = q := by
  unfold reflPlaqAux
  split_ifs with h
  · simp [cellReflVert_invol]
  · simp [siteReflVert_invol]

/-- Plaquette reflection as an involutive equivalence on `Fin (6 * V)`. -/
def reflPlaq (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) :
    Fin (6 * (L₀ * L₁ * L₂ * L₃)) ≃ Fin (6 * (L₀ * L₁ * L₂ * L₃)) where
  toFun p := torusPlaqEquiv L₀ L₁ L₂ L₃ (reflPlaqAux μ ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p))
  invFun p := torusPlaqEquiv L₀ L₁ L₂ L₃ (reflPlaqAux μ ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p))
  left_inv p := by simp [reflPlaqAux_invol]
  right_inv p := by simp [reflPlaqAux_invol]

lemma reflPlaq_invol (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) :
    reflPlaq L₀ L₁ L₂ L₃ μ (reflPlaq L₀ L₁ L₂ L₃ μ p) = p :=
  (reflPlaq L₀ L₁ L₂ L₃ μ).left_inv p

private lemma halfTr_plaq_case_alpha (a b c d : SU2) :
    halfTr (a⁻¹ * d * c * b⁻¹) = halfTr (a * b * c⁻¹ * d⁻¹) := by
  have hinv : (b * c⁻¹ * d⁻¹ * a)⁻¹ = a⁻¹ * d * c * b⁻¹ := by
    simp [mul_inv_rev, mul_assoc]
  rw [← hinv, halfTr_inv, halfTr_mul_comm (b * c⁻¹ * d⁻¹) a]
  simp only [mul_assoc]

private lemma plaqAxes_ne (π : Fin 6) : (plaqAxes π).1 ≠ (plaqAxes π).2 := by
  fin_cases π <;> decide

private lemma halfTr_plaq_case_beta (a b c d : SU2) :
    halfTr (c * b⁻¹ * a⁻¹ * d) = halfTr (a * b * c⁻¹ * d⁻¹) := by
  have hinv : (d⁻¹ * (a * b * c⁻¹))⁻¹ = c * b⁻¹ * a⁻¹ * d := by
    simp [mul_inv_rev, mul_assoc]
  rw [← hinv, halfTr_inv, halfTr_mul_comm d⁻¹ (a * b * c⁻¹)]

/-- **Exact Plaquette Trace Covariance Under Site-Reflection:**
    For every axis `μ : Fin 4`, every gauge configuration `U`, and every plaquette `p`,
    `halfTr (plaqHolonomy L (reflConfig μ U) p) = halfTr (plaqHolonomy L U (reflPlaq μ p))`. -/
theorem halfTr_plaqHolonomy_reflConfig (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (μ : Fin 4) (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃)))
    (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) :
    halfTr (plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (reflConfig L₀ L₁ L₂ L₃ μ U) p) =
      halfTr (plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        U (reflPlaq L₀ L₁ L₂ L₃ μ p)) := by
  set q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
  set x := q.1
  set π := q.2
  set α := (plaqAxes π).1
  set β := (plaqAxes π).2
  have hαβ : α ≠ β := plaqAxes_ne π
  have hL :
      plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (reflConfig L₀ L₁ L₂ L₃ μ U) p =
      reflConfig L₀ L₁ L₂ L₃ μ U (torusEdgeEquiv L₀ L₁ L₂ L₃ (x, α)) *
      reflConfig L₀ L₁ L₂ L₃ μ U (torusEdgeEquiv L₀ L₁ L₂ L₃ (shiftAxis x α, β)) *
      (reflConfig L₀ L₁ L₂ L₃ μ U (torusEdgeEquiv L₀ L₁ L₂ L₃ (shiftAxis x β, α)))⁻¹ *
      (reflConfig L₀ L₁ L₂ L₃ μ U (torusEdgeEquiv L₀ L₁ L₂ L₃ (x, β)))⁻¹ := by
    simp [plaqHolonomy, orientedLink, periodicTorus4D, torusPlaqEdge, torusPlaqSign, q, x, π, α, β]
  have hR_eq : ∀ y : TorusVert L₀ L₁ L₂ L₃,
      plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U
        (torusPlaqEquiv L₀ L₁ L₂ L₃ (y, π)) =
      U (torusEdgeEquiv L₀ L₁ L₂ L₃ (y, α)) *
      U (torusEdgeEquiv L₀ L₁ L₂ L₃ (shiftAxis y α, β)) *
      (U (torusEdgeEquiv L₀ L₁ L₂ L₃ (shiftAxis y β, α)))⁻¹ *
      (U (torusEdgeEquiv L₀ L₁ L₂ L₃ (y, β)))⁻¹ := by
    intro y
    simp [plaqHolonomy, orientedLink, periodicTorus4D, torusPlaqEdge, torusPlaqSign, α, β]
  have hrc_eq : ∀ (y : TorusVert L₀ L₁ L₂ L₃) (ν : Fin 4),
      reflConfig L₀ L₁ L₂ L₃ μ U (torusEdgeEquiv L₀ L₁ L₂ L₃ (y, ν)) =
        if ν = μ then (U (torusEdgeEquiv L₀ L₁ L₂ L₃ (cellReflVert μ y, ν)))⁻¹
        else U (torusEdgeEquiv L₀ L₁ L₂ L₃ (siteReflVert μ y, ν)) := by
    intro y ν
    simp only [reflConfig, reflFlip, reflEdge, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
      reflFlipAux, reflEdgeAux]
    by_cases hν : ν = μ <;> simp [hν]
  rw [hL]
  by_cases hμα : μ = α
  · -- Case: μ = α (so μ ≠ β)
    have hμβ : β ≠ μ := by intro h; exact hαβ (hμα.symm.trans h.symm)
    have hrp : reflPlaq L₀ L₁ L₂ L₃ μ p =
        torusPlaqEquiv L₀ L₁ L₂ L₃ (cellReflVert μ x, π) := by
      simp [reflPlaq, reflPlaqAux, q, x, π, α, hμα]
    rw [hrp, hR_eq (cellReflVert μ x)]
    rw [hrc_eq x α, hrc_eq (shiftAxis x α) β, hrc_eq (shiftAxis x β) α, hrc_eq x β]
    simp only [hμα.symm, hμβ, ↓reduceIte, inv_inv]
    rw [siteReflVert_shiftAxis_self μ x, cellReflVert_shiftAxis_ne hμβ x,
      ← shiftAxis_cellReflVert_self μ x]
    exact halfTr_plaq_case_alpha _ _ _ _
  · by_cases hμβ : μ = β
    · -- Case: μ = β (so α ≠ μ)
      have hαμ : α ≠ μ := Ne.symm hμα
      have hrp : reflPlaq L₀ L₁ L₂ L₃ μ p =
          torusPlaqEquiv L₀ L₁ L₂ L₃ (cellReflVert μ x, π) := by
        simp [reflPlaq, reflPlaqAux, q, x, π, β, hμβ]
      rw [hrp, hR_eq (cellReflVert μ x)]
      rw [hrc_eq x α, hrc_eq (shiftAxis x α) β, hrc_eq (shiftAxis x β) α, hrc_eq x β]
      simp only [hαμ, hμβ.symm, ↓reduceIte, inv_inv]
      rw [cellReflVert_shiftAxis_ne hαμ x, siteReflVert_shiftAxis_self μ x,
        ← shiftAxis_cellReflVert_self μ x]
      exact halfTr_plaq_case_beta _ _ _ _
    · -- Case: μ ≠ α and μ ≠ β (parallel plaquette)
      have hαμ : α ≠ μ := Ne.symm hμα
      have hβμ : β ≠ μ := Ne.symm hμβ
      have hrp : reflPlaq L₀ L₁ L₂ L₃ μ p =
          torusPlaqEquiv L₀ L₁ L₂ L₃ (siteReflVert μ x, π) := by
        simp [reflPlaq, reflPlaqAux, q, x, π, α, β, hμα, hμβ]
      rw [hrp, hR_eq (siteReflVert μ x)]
      rw [hrc_eq x α, hrc_eq (shiftAxis x α) β, hrc_eq (shiftAxis x β) α, hrc_eq x β]
      simp only [hαμ, hβμ, ↓reduceIte]
      rw [siteReflVert_shiftAxis_ne hαμ x, siteReflVert_shiftAxis_ne hβμ x]

-- Exact 3-way partition of edges and plaquettes

/-- Three-way partition of edges/plaquettes relative to the reflection hyperplanes
    `x_μ = 0` and `x_μ = m_μ`. -/
inductive HalfSide where
  | bdy
  | pos
  | neg
  deriving DecidableEq

/-- Exact 3-way classification of edges along axis `μ` on `dyadicTorus4D k₀ k₁ k₂ k₃`. -/
def edgeSide {k₀ k₁ k₂ k₃ : ℕ} (μ : Fin 4)
    (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃)) : HalfSide :=
  let em := (torusEdgeEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).symm e
  let t := coordAxis em.1 μ
  let m := axisHalfLen k₀ k₁ k₂ k₃ μ
  if em.2 = μ then
    if t < m then .pos else .neg
  else
    if t = 0 ∨ t = m then .bdy
    else if t < m then .pos
    else .neg

/-- Exact 3-way classification of plaquettes along axis `μ` on `dyadicTorus4D k₀ k₁ k₂ k₃`. -/
def plaqSide {k₀ k₁ k₂ k₃ : ℕ} (μ : Fin 4)
    (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) : HalfSide :=
  let q := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).symm p
  let t := coordAxis q.1 μ
  let m := axisHalfLen k₀ k₁ k₂ k₃ μ
  if μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2 then
    if t < m then .pos else .neg
  else
    if t = 0 ∨ t = m then .bdy
    else if t < m then .pos
    else .neg

lemma reflEdge_bdy_eq_self {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃))
    (hb : edgeSide μ e = .bdy) :
    reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e = e ∧
      reflFlip (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e = false := by
  obtain ⟨em, rfl⟩ := (torusEdgeEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective e
  simp only [edgeSide, Equiv.symm_apply_apply] at hb
  have hne : em.2 ≠ μ := by
    intro heq
    rw [if_pos heq] at hb
    split_ifs at hb
  rw [if_neg hne] at hb
  have hbdy : coordAxis em.1 μ = 0 ∨ coordAxis em.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ := by
    by_contra hnot
    rw [if_neg hnot] at hb
    split_ifs at hb
  have hsite := siteReflVert_eq_self_of_bdy hk₀ hk₁ hk₂ hk₃ μ em.1 hbdy
  constructor
  · simp [reflEdge, reflEdgeAux, hne, hsite]
  · simp [reflFlip, reflFlipAux, hne]

lemma edgeSide_reflEdge_pos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃))
    (hp : edgeSide μ e = .pos) :
    edgeSide μ (reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e) = .neg := by
  obtain ⟨em, rfl⟩ := (torusEdgeEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective e
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hm := axisHalfLen_pos hk₀ hk₁ hk₂ hk₃ μ
  have hlt := coordAxis_lt em.1 μ
  simp only [edgeSide, reflEdge, Equiv.coe_fn_mk, Equiv.symm_apply_apply, reflEdgeAux] at hp ⊢
  by_cases hdir : em.2 = μ
  · simp only [hdir, ↓reduceIte] at hp ⊢
    have ht : coordAxis em.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    rw [coordAxis_cellReflVert_self, if_neg (by omega)]
  · simp only [hdir, ↓reduceIte] at hp ⊢
    have hnot_bdy : ¬ (coordAxis em.1 μ = 0 ∨ coordAxis em.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ) := by
      intro h; rw [if_pos h] at hp; cases hp
    rw [if_neg hnot_bdy] at hp
    have ht : coordAxis em.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    rw [coordAxis_siteReflVert_self]
    have hmod : (axisLen k₀ k₁ k₂ k₃ μ - coordAxis em.1 μ) % axisLen k₀ k₁ k₂ k₃ μ =
        axisLen k₀ k₁ k₂ k₃ μ - coordAxis em.1 μ := Nat.mod_eq_of_lt (by omega)
    rw [hmod, if_neg (by omega), if_neg (by omega)]

lemma edgeSide_reflEdge_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃))
    (hn : edgeSide μ e = .neg) :
    edgeSide μ (reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e) = .pos := by
  obtain ⟨em, rfl⟩ := (torusEdgeEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective e
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hm := axisHalfLen_pos hk₀ hk₁ hk₂ hk₃ μ
  have hlt := coordAxis_lt em.1 μ
  simp only [edgeSide, reflEdge, Equiv.coe_fn_mk, Equiv.symm_apply_apply, reflEdgeAux] at hn ⊢
  by_cases hdir : em.2 = μ
  · simp only [hdir, ↓reduceIte] at hn ⊢
    have ht : ¬ coordAxis em.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hn with h; exact h
    rw [coordAxis_cellReflVert_self, if_pos (by omega)]
  · simp only [hdir, ↓reduceIte] at hn ⊢
    have hnot_bdy : ¬ (coordAxis em.1 μ = 0 ∨ coordAxis em.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ) := by
      intro h; rw [if_pos h] at hn; cases hn
    rw [if_neg hnot_bdy] at hn
    have ht : ¬ coordAxis em.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hn with h; exact h
    rw [coordAxis_siteReflVert_self]
    have hmod : (axisLen k₀ k₁ k₂ k₃ μ - coordAxis em.1 μ) % axisLen k₀ k₁ k₂ k₃ μ =
        axisLen k₀ k₁ k₂ k₃ μ - coordAxis em.1 μ := Nat.mod_eq_of_lt (by omega)
    rw [hmod, if_neg (by omega), if_pos (by omega)]

lemma plaqSide_reflPlaq_pos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃))
    (hp : plaqSide μ p = .pos) :
    plaqSide μ (reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p) = .neg := by
  obtain ⟨q, rfl⟩ := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective p
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hm := axisHalfLen_pos hk₀ hk₁ hk₂ hk₃ μ
  have hlt := coordAxis_lt q.1 μ
  simp only [plaqSide, reflPlaq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, reflPlaqAux] at hp ⊢
  by_cases hperp : μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2
  · simp only [hperp, ↓reduceIte] at hp ⊢
    have ht : coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    rw [coordAxis_cellReflVert_self, if_neg (by omega)]
  · simp only [hperp, ↓reduceIte] at hp ⊢
    have hnot_bdy : ¬ (coordAxis q.1 μ = 0 ∨ coordAxis q.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ) := by
      intro h; rw [if_pos h] at hp; cases hp
    rw [if_neg hnot_bdy] at hp
    have ht : coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    rw [coordAxis_siteReflVert_self]
    have hmod : (axisLen k₀ k₁ k₂ k₃ μ - coordAxis q.1 μ) % axisLen k₀ k₁ k₂ k₃ μ =
        axisLen k₀ k₁ k₂ k₃ μ - coordAxis q.1 μ := Nat.mod_eq_of_lt (by omega)
    rw [hmod, if_neg (by omega), if_neg (by omega)]

lemma plaqSide_reflPlaq_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃))
    (hn : plaqSide μ p = .neg) :
    plaqSide μ (reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p) = .pos := by
  obtain ⟨q, rfl⟩ := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective p
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hm := axisHalfLen_pos hk₀ hk₁ hk₂ hk₃ μ
  have hlt := coordAxis_lt q.1 μ
  simp only [plaqSide, reflPlaq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, reflPlaqAux] at hn ⊢
  by_cases hperp : μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2
  · simp only [hperp, ↓reduceIte] at hn ⊢
    have ht : ¬ coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hn with h; exact h
    rw [coordAxis_cellReflVert_self, if_pos (by omega)]
  · simp only [hperp, ↓reduceIte] at hn ⊢
    have hnot_bdy : ¬ (coordAxis q.1 μ = 0 ∨ coordAxis q.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ) := by
      intro h; rw [if_pos h] at hn; cases hn
    rw [if_neg hnot_bdy] at hn
    have ht : ¬ coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hn with h; exact h
    rw [coordAxis_siteReflVert_self]
    have hmod : (axisLen k₀ k₁ k₂ k₃ μ - coordAxis q.1 μ) % axisLen k₀ k₁ k₂ k₃ μ =
        axisLen k₀ k₁ k₂ k₃ μ - coordAxis q.1 μ := Nat.mod_eq_of_lt (by omega)
    rw [hmod, if_neg (by omega), if_pos (by omega)]

/-- Every `bdy` plaquette uses ONLY `bdy` edges. -/
lemma plaq_bdy_edges_bdy {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃))
    (hb : plaqSide μ p = .bdy) (k : Fin 4) :
    edgeSide μ ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) = .bdy := by
  obtain ⟨q, rfl⟩ := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective p
  simp only [plaqSide, Equiv.symm_apply_apply] at hb
  have hnot_perp : ¬ (μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2) := by
    intro h; rw [if_pos h] at hb; split_ifs at hb
  rw [if_neg hnot_perp] at hb
  have hbdy : coordAxis q.1 μ = 0 ∨ coordAxis q.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ := by
    by_contra hnot; rw [if_neg hnot] at hb; split_ifs at hb
  have h1 : (plaqAxes q.2).1 ≠ μ := fun h => hnot_perp (Or.inl h.symm)
  have h2 : (plaqAxes q.2).2 ≠ μ := fun h => hnot_perp (Or.inr h.symm)
  simp only [edgeSide, dyadicTorus4D, periodicTorus4D, Equiv.symm_apply_apply]
  fin_cases k <;>
    simp only [torusPlaqEdge, h1, h2, ↓reduceIte,
      coordAxis_shiftAxis_ne h1, coordAxis_shiftAxis_ne h2, hbdy]

/-- **ZERO STRADDLING PLAQUETTES:** Every `pos` plaquette uses ONLY `bdy ∪ pos` edges
    (NEVER a `neg` edge!). -/
lemma plaq_pos_edges_not_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃))
    (hp : plaqSide μ p = .pos) (k : Fin 4) :
    edgeSide μ ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) ≠ .neg := by
  obtain ⟨q, rfl⟩ := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).surjective p
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  have hαβ : (plaqAxes q.2).1 ≠ (plaqAxes q.2).2 := plaqAxes_ne q.2
  simp only [plaqSide, Equiv.symm_apply_apply] at hp
  simp only [edgeSide, dyadicTorus4D, periodicTorus4D, Equiv.symm_apply_apply]
  by_cases hperp : μ = (plaqAxes q.2).1 ∨ μ = (plaqAxes q.2).2
  · rw [if_pos hperp] at hp
    have ht : coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    have hinc : coordAxis (shiftAxis q.1 μ) μ = coordAxis q.1 μ + 1 := by
      rw [coordAxis_shiftAxis_self, Nat.mod_eq_of_lt (by omega)]
    rcases hperp with hμα | hμβ
    · have hβμ : (plaqAxes q.2).2 ≠ μ := fun h => hαβ (hμα.symm.trans h.symm)
      fin_cases k
      · simp only [torusPlaqEdge, hμα.symm, ↓reduceIte, ht]; decide
      · simp only [torusPlaqEdge, hβμ, ↓reduceIte, ← hμα, hinc]
        split_ifs <;> first | decide | omega
      · simp only [torusPlaqEdge, hμα.symm, ↓reduceIte, coordAxis_shiftAxis_ne hβμ, ht]; decide
      · simp only [torusPlaqEdge, hβμ, ↓reduceIte]
        split_ifs <;> decide
    · have hαμ : (plaqAxes q.2).1 ≠ μ := fun h => hαβ (h.trans hμβ)
      fin_cases k
      · simp only [torusPlaqEdge, hαμ, ↓reduceIte]
        split_ifs <;> decide
      · simp only [torusPlaqEdge, hμβ.symm, ↓reduceIte, coordAxis_shiftAxis_ne hαμ, ht]; decide
      · simp only [torusPlaqEdge, hαμ, ↓reduceIte, ← hμβ, hinc]
        split_ifs <;> first | decide | omega
      · simp only [torusPlaqEdge, hμβ.symm, ↓reduceIte, ht]; decide
  · rw [if_neg hperp] at hp
    have hnot_bdy : ¬ (coordAxis q.1 μ = 0 ∨ coordAxis q.1 μ = axisHalfLen k₀ k₁ k₂ k₃ μ) := by
      intro h; rw [if_pos h] at hp; cases hp
    rw [if_neg hnot_bdy] at hp
    have ht : coordAxis q.1 μ < axisHalfLen k₀ k₁ k₂ k₃ μ := by
      split_ifs at hp with h; exact h
    have h1 : (plaqAxes q.2).1 ≠ μ := fun h => hperp (Or.inl h.symm)
    have h2 : (plaqAxes q.2).2 ≠ μ := fun h => hperp (Or.inr h.symm)
    fin_cases k <;>
      simp only [torusPlaqEdge, h1, h2, ↓reduceIte,
        coordAxis_shiftAxis_ne h1, coordAxis_shiftAxis_ne h2, hnot_bdy, ht] <;> decide

-- ============================================================================
-- Section 3: Exact Fubini Splitting of `prodHaarMeasure` & Axis-`μ` RP-CS
-- ============================================================================

/-- Subtypes of boundary, positive-half, and negative-half edges along axis `μ`. -/
abbrev BdyEdge (k₀ k₁ k₂ k₃ : ℕ) (μ : Fin 4) :=
  { e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃) // edgeSide μ e = .bdy }

abbrev PosEdge (k₀ k₁ k₂ k₃ : ℕ) (μ : Fin 4) :=
  { e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃) // edgeSide μ e = .pos }

abbrev NegEdge (k₀ k₁ k₂ k₃ : ℕ) (μ : Fin 4) :=
  { e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃) // edgeSide μ e = .neg }

/-- Explicit bijection `PosEdge μ ≃ NegEdge μ` given by `reflEdge μ`. -/
def posToNegEdge (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4) :
    PosEdge k₀ k₁ k₂ k₃ μ ≃ NegEdge k₀ k₁ k₂ k₃ μ where
  toFun p := ⟨reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p.1,
    edgeSide_reflEdge_pos hk₀ hk₁ hk₂ hk₃ μ p.1 p.2⟩
  invFun n := ⟨reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ n.1,
    edgeSide_reflEdge_neg hk₀ hk₁ hk₂ hk₃ μ n.1 n.2⟩
  left_inv p := Subtype.ext (reflEdge_invol _ _ _ _ μ p.1)
  right_inv n := Subtype.ext (reflEdge_invol _ _ _ _ μ n.1)

/-- Explicit 3-way edge index equivalence `(BdyEdge ⊕ (PosEdge ⊕ PosEdge)) ≃ Fin (4 * V)`. -/
def edgeSplitEquiv (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4) :
    (BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ)) ≃
      Fin (4 * dyadicVol k₀ k₁ k₂ k₃) where
  toFun
    | Sum.inl b => b.1
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr p) => (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).1
  invFun e :=
    match h : edgeSide μ e with
    | .bdy => Sum.inl ⟨e, h⟩
    | .pos => Sum.inr (Sum.inl ⟨e, h⟩)
    | .neg => Sum.inr (Sum.inr ((posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm ⟨e, h⟩))
  left_inv s := by
    rcases s with b | (p | p)
    · dsimp only; split
      · rfl
      · rename_i h; rw [b.2] at h; cases h
      · rename_i h; rw [b.2] at h; cases h
    · dsimp only; split
      · rename_i h; rw [p.2] at h; cases h
      · rfl
      · rename_i h; rw [p.2] at h; cases h
    · dsimp only; split
      · rename_i h; rw [(posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).2] at h; cases h
      · rename_i h; rw [(posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).2] at h; cases h
      · simp
  right_inv e := by
    dsimp only
    split
    · rename_i heq; split at heq <;> simp_all
      subst heq; rfl
    · rename_i heq; split at heq <;> simp_all
      subst heq; rfl
    · rename_i heq; split at heq <;> simp_all [posToNegEdge]
      subst heq; exact reflEdge_invol _ _ _ _ μ e

/-- Reconstruct a full gauge configuration `U : GaugeConfig (4 * V)` from
    `(U_bdy, U_pos, U_neg')`, applying orientation inversion on flipped negative-half links
    so that `reflConfig μ (reconstructConfig (U_bdy, U_pos, U_neg')) = reconstructConfig (U_bdy, U_neg', U_pos)`. -/
def reconstructConfig (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4)
    (q : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) ×
      ((PosEdge k₀ k₁ k₂ k₃ μ → SU2) × (PosEdge k₀ k₁ k₂ k₃ μ → SU2))) :
    GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) :=
  fun e =>
    match h : edgeSide μ e with
    | .bdy => q.1 ⟨e, h⟩
    | .pos => q.2.1 ⟨e, h⟩
    | .neg =>
      let p := (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm ⟨e, h⟩
      if reflFlip (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e then (q.2.2 p)⁻¹ else q.2.2 p

lemma reconstructConfig_bdy {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_neg' : PosEdge k₀ k₁ k₂ k₃ μ → SU2)
    (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃)) (he : edgeSide μ e = .bdy) :
    reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_neg') e = U_bdy ⟨e, he⟩ := by
  unfold reconstructConfig
  split
  · rfl
  · rename_i h; rw [he] at h; cases h
  · rename_i h; rw [he] at h; cases h

lemma reconstructConfig_pos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_neg' : PosEdge k₀ k₁ k₂ k₃ μ → SU2)
    (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃)) (he : edgeSide μ e = .pos) :
    reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_neg') e = U_pos ⟨e, he⟩ := by
  unfold reconstructConfig
  split
  · rename_i h; rw [he] at h; cases h
  · rfl
  · rename_i h; rw [he] at h; cases h

lemma reconstructConfig_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_neg' : PosEdge k₀ k₁ k₂ k₃ μ → SU2)
    (e : Fin (4 * dyadicVol k₀ k₁ k₂ k₃)) (he : edgeSide μ e = .neg) :
    reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_neg') e =
      if reflFlip (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e
      then (U_neg' ((posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm ⟨e, he⟩))⁻¹
      else U_neg' ((posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm ⟨e, he⟩) := by
  unfold reconstructConfig
  split
  · rename_i h; rw [he] at h; cases h
  · rename_i h; rw [he] at h; cases h
  · rfl

/-- **Exact Swap Identity:** `reflConfig μ` acts on `reconstructConfig μ` simply by
    swapping the two independent positive-half configurations `(U_pos, U_neg') ↦ (U_neg', U_pos)`. -/
lemma reflConfig_reconstructConfig (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_neg' : PosEdge k₀ k₁ k₂ k₃ μ → SU2) :
    reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_neg')) =
      reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_neg', U_pos) := by
  funext e
  cases he : edgeSide μ e with
  | bdy =>
    rcases reflEdge_bdy_eq_self hk₀ hk₁ hk₂ hk₃ μ e he with ⟨hrefl, hflip⟩
    rw [reconstructConfig_bdy hk₀ hk₁ hk₂ hk₃ μ U_bdy U_neg' U_pos e he]
    simp only [reflConfig, hrefl, hflip, Bool.false_eq_true, ↓reduceIte]
    exact reconstructConfig_bdy hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg' e he
  | pos =>
    have hneg : edgeSide μ (reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e) = .neg :=
      edgeSide_reflEdge_pos hk₀ hk₁ hk₂ hk₃ μ e he
    have hp_eq : (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm
        ⟨reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e, hneg⟩ = ⟨e, he⟩ := by
      apply Subtype.ext; simp [posToNegEdge, reflEdge_invol]
    rw [reconstructConfig_pos hk₀ hk₁ hk₂ hk₃ μ U_bdy U_neg' U_pos e he]
    unfold reflConfig
    rw [reconstructConfig_neg hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg' _ hneg,
      reflFlip_reflEdge, hp_eq]
    cases reflFlip (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e <;> simp
  | neg =>
    have hpos : edgeSide μ (reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e) = .pos :=
      edgeSide_reflEdge_neg hk₀ hk₁ hk₂ hk₃ μ e he
    have hp_eq : (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm ⟨e, he⟩ =
        ⟨reflEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ e, hpos⟩ := by
      apply Subtype.ext; rfl
    rw [reconstructConfig_neg hk₀ hk₁ hk₂ hk₃ μ U_bdy U_neg' U_pos e he, hp_eq]
    unfold reflConfig
    rw [reconstructConfig_pos hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg' _ hpos]

/-- **Measure-Preserving Fubini Splitting of `prodHaarMeasure` Along Axis `μ`:**
    `reconstructConfig μ` pushes `μ_bdy ⊗ (μ_pos ⊗ μ_pos)` forward identically to
    `prodHaarMeasure (4 * V) canonicalHaarSU2`. -/
theorem measurePreserving_reconstructConfig (k₀ k₁ k₂ k₃ : ℕ)
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃) (μ : Fin 4) :
    MeasurePreserving (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ)
      ((Measure.pi fun _ : BdyEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2).prod
        ((Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2).prod
          (Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2)))
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2) := by
  let μB := Measure.pi fun _ : BdyEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2
  let μP := Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2
  -- Step 1: coordinatewise inversion on the third factor
  let flipOne : PosEdge k₀ k₁ k₂ k₃ μ → SU2 → SU2 := fun p =>
    if reflFlip (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ
      (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).1
    then Inv.inv else id
  let flipNeg : (PosEdge k₀ k₁ k₂ k₃ μ → SU2) → (PosEdge k₀ k₁ k₂ k₃ μ → SU2) :=
    fun U p => flipOne p (U p)
  have hmp_flip : MeasurePreserving flipNeg μP μP := by
    refine MeasureTheory.measurePreserving_pi
      (fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2)
      (fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2)
      fun p => ?_
    dsimp only [flipOne]
    split_ifs
    · exact measurePreserving_inv_canonicalHaarSU2
    · exact MeasurePreserving.id _
  have hmp1 : MeasurePreserving
      (fun q : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) ×
          ((PosEdge k₀ k₁ k₂ k₃ μ → SU2) × (PosEdge k₀ k₁ k₂ k₃ μ → SU2)) =>
        (q.1, (q.2.1, flipNeg q.2.2)))
      (μB.prod (μP.prod μP)) (μB.prod (μP.prod μP)) :=
    (MeasurePreserving.id μB).prod ((MeasurePreserving.id μP).prod hmp_flip)
  -- Step 2: combine `PosEdge × PosEdge → (PosEdge ⊕ PosEdge → SU2)`
  let ePP := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ => SU2)).symm
  have hmp_PP : MeasurePreserving ePP (μP.prod μP)
      (Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2)).symm
  -- Step 3: combine `BdyEdge × (PosEdge ⊕ PosEdge) → (BdyEdge ⊕ (PosEdge ⊕ PosEdge) → SU2)`
  let eBPP := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ) => SU2)).symm
  have hmp_BPP : MeasurePreserving eBPP
      (μB.prod (Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2))
      (Measure.pi fun _ : BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ) =>
        canonicalHaarSU2) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ) =>
        canonicalHaarSU2)).symm
  -- Step 4: reindex along `edgeSplitEquiv μ`
  let eFin := MeasurableEquiv.piCongrLeft (fun _ : Fin (4 * dyadicVol k₀ k₁ k₂ k₃) => SU2)
    (edgeSplitEquiv k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ)
  have hmp_Fin : MeasurePreserving eFin
      (Measure.pi fun _ : BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ) =>
        canonicalHaarSU2)
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2) := by
    unfold prodHaarMeasure
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (4 * dyadicVol k₀ k₁ k₂ k₃) => canonicalHaarSU2)
      (edgeSplitEquiv k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ)
  have hcomp := (hmp_Fin.comp (hmp_BPP.comp ((MeasurePreserving.id μB).prod hmp_PP))).comp hmp1
  convert hcomp using 1
  funext ⟨U_bdy, U_pos, U_neg'⟩ e
  obtain ⟨s, rfl⟩ := (edgeSplitEquiv k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).surjective e
  have hpi : ∀ (g : (BdyEdge k₀ k₁ k₂ k₃ μ ⊕ (PosEdge k₀ k₁ k₂ k₃ μ ⊕ PosEdge k₀ k₁ k₂ k₃ μ)) → SU2),
      eFin g (edgeSplitEquiv k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ s) = g s := by
    intro g
    simp [eFin, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
  dsimp only [Function.comp_apply, Prod.map]
  rw [hpi]
  rcases s with b | (p | p)
  · simp only [edgeSplitEquiv, Equiv.coe_fn_mk]
    rw [reconstructConfig_bdy hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg' b.1 b.2]
    rfl
  · simp only [edgeSplitEquiv, Equiv.coe_fn_mk]
    rw [reconstructConfig_pos hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg' p.1 p.2]
    rfl
  · simp only [edgeSplitEquiv, Equiv.coe_fn_mk]
    rw [reconstructConfig_neg hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg'
      (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).1
      (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).2]
    have hp_id : (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm
        ⟨(posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).1,
         (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ p).2⟩ = p :=
      (posToNegEdge k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ).symm_apply_apply p
    have he_rhs : eBPP (id U_bdy, ePP (U_pos, flipNeg U_neg')) (Sum.inr (Sum.inr p)) =
        flipOne p (U_neg' p) := rfl
    rw [hp_id, he_rhs]
    dsimp only [flipOne]
    split_ifs <;> rfl

-- Exact Boltzmann factorization along axis `μ`

/-- Boundary Boltzmann weight `W_bdy(U) = exp (β * ∑_{p ∈ bdy} halfTr U_p)`. -/
def wilsonBoltzmannBdy {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .bdy),
    halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U p))

/-- Positive-half Boltzmann weight `W_pos(U) = exp (β * ∑_{p ∈ pos} halfTr U_p)`. -/
def wilsonBoltzmannPos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) : ℝ :=
  Real.exp (β * ∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .pos),
    halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U p))

lemma wilsonBoltzmannBdy_pos {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    0 < wilsonBoltzmannBdy hk₀ hk₁ hk₂ hk₃ β μ U :=
  Real.exp_pos _

lemma wilsonBoltzmannBdy_indep {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_p₁ U_n₁ U_p₂ U_n₂ : PosEdge k₀ k₁ k₂ k₃ μ → SU2) :
    wilsonBoltzmannBdy hk₀ hk₁ hk₂ hk₃ β μ
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_p₁, U_n₁)) =
      wilsonBoltzmannBdy hk₀ hk₁ hk₂ hk₃ β μ
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_p₂, U_n₂)) := by
  unfold wilsonBoltzmannBdy
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb : plaqSide μ p = .bdy := (Finset.mem_filter.mp hp).2
  congr 1
  unfold plaqHolonomy orientedLink
  have hedge : ∀ k : Fin 4,
      reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_p₁, U_n₁)
          ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) =
        reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_p₂, U_n₂)
          ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) := by
    intro k
    have he := plaq_bdy_edges_bdy hk₀ hk₁ hk₂ hk₃ μ p hb k
    unfold reconstructConfig
    split
    · rfl
    · rename_i h; rw [he] at h; cases h
    · rename_i h; rw [he] at h; cases h
  simp only [hedge]

lemma wilsonBoltzmannPos_indep_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_n₁ U_n₂ : PosEdge k₀ k₁ k₂ k₃ μ → SU2) :
    wilsonBoltzmannPos hk₀ hk₁ hk₂ hk₃ β μ
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      wilsonBoltzmannPos hk₀ hk₁ hk₂ hk₃ β μ
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) := by
  unfold wilsonBoltzmannPos
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpos : plaqSide μ p = .pos := (Finset.mem_filter.mp hp).2
  congr 1
  unfold plaqHolonomy orientedLink
  have hedge : ∀ k : Fin 4,
      reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)
          ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) =
        reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)
          ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) := by
    intro k
    have hne := plaq_pos_edges_not_neg hk₀ hk₁ hk₂ hk₃ μ p hpos k
    unfold reconstructConfig
    split
    · rfl
    · rfl
    · rename_i h; exact absurd h hne
  simp only [hedge]

/-- **Exact Site-Reflection Factorization of the 4D Physical `SU(2)` Wilson Boltzmann Weight:**
    `wilsonBoltzmann β L U = W_bdy(U) * W_pos(U) * W_pos(reflConfig μ U)`. -/
theorem wilsonBoltzmann_siteRefl_factor {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    wilsonBoltzmann β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U =
      wilsonBoltzmannBdy hk₀ hk₁ hk₂ hk₃ β μ U *
        wilsonBoltzmannPos hk₀ hk₁ hk₂ hk₃ β μ U *
        wilsonBoltzmannPos hk₀ hk₁ hk₂ hk₃ β μ
          (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) := by
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let f : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) → ℝ :=
    fun p => halfTr (plaqHolonomy L U p)
  have hneg_sum :
      ∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .neg), f p =
        ∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .pos),
          halfTr (plaqHolonomy L (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) p) := by
    refine Finset.sum_bij (fun p _ => reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact plaqSide_reflPlaq_neg hk₀ hk₁ hk₂ hk₃ μ p hp
    · intro p₁ _ p₂ _ hEq
      exact (reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ).injective hEq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact plaqSide_reflPlaq_pos hk₀ hk₁ hk₂ hk₃ μ q hq
      · exact (reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ).left_inv q
    · intro p _
      rw [halfTr_plaqHolonomy_reflConfig]
      simp only [f, L, dyadicTorus4D, reflPlaq, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
        reflPlaqAux_invol, Equiv.apply_symm_apply]
  have hsplit :
      (∑ p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃), f p) =
        (∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .bdy), f p) +
        (∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .pos), f p) +
        (∑ p ∈ Finset.univ.filter (fun p => plaqSide μ p = .neg), f p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) => plaqSide μ p = .bdy) f).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) => ¬ plaqSide μ p = .bdy))
      (fun p => plaqSide μ p = .pos) f).symm
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have hpos_f : Finset.univ.filter (fun p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) =>
        ¬ plaqSide μ p = .bdy ∧ plaqSide μ p = .pos) =
        Finset.univ.filter (fun p => plaqSide μ p = .pos) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases plaqSide μ p <;> simp
    have hneg_f : Finset.univ.filter (fun p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) =>
        ¬ plaqSide μ p = .bdy ∧ ¬ plaqSide μ p = .pos) =
        Finset.univ.filter (fun p => plaqSide μ p = .neg) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases plaqSide μ p <;> simp
    rw [hpos_f, hneg_f] at h2
    linarith
  unfold wilsonBoltzmann wilsonAction wilsonBoltzmannBdy wilsonBoltzmannPos
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  change β * ∑ p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃), f p = _
  rw [hsplit, hneg_sum]
  ring

/-- **HEADLINE AXIS-`μ` SITE-REFLECTION POSITIVITY CAUCHY–SCHWARZ ON `periodicTorus4D`:**
    For ANY axis `μ : Fin 4`, ANY coupling `β : ℝ`, and ANY two bounded measurable
    observables `F, G : GaugeConfig (4 * V) → ℝ` supported on `bdy ∪ pos` (independent of
    negative-half edges), the physical `SU(2)` Wilson expectation satisfies:
    `(wilsonExpect (F · G∘Θ_μ))² ≤ wilsonExpect (F · F∘Θ_μ) * wilsonExpect (G · G∘Θ_μ)`. -/
theorem periodicTorus4D_axis_rp_cauchy_schwarz {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β : ℝ) (μ : Fin 4)
    (F G : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ)
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C) (hG_bdd : ∃ C : ℝ, ∀ U, |G U| ≤ C)
    (hF_pos : ∀ U_bdy U_pos U_n₁ U_n₂,
      F (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      F (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)))
    (hG_pos : ∀ U_bdy U_pos U_n₁ U_n₂,
      G (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      G (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂))) :
    (wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
        (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
        (fun U => F U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U))) ^ 2 ≤
      wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
        (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
        (fun U => F U * F (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) *
      wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
        (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
        (fun U => G U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) := by
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  let μB := Measure.pi fun _ : BdyEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2
  let μP := Measure.pi fun _ : PosEdge k₀ k₁ k₂ k₃ μ => canonicalHaarSU2
  let rc := reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ
  let Θ := reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ
  have hmp : MeasurePreserving rc (μB.prod (μP.prod μP)) μ0 :=
    measurePreserving_reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ
  -- Reduce to unnormalized numerator inequality via `wilsonZ_pos`
  have hZpos : 0 < wilsonZ β L μ0 := wilsonZ_pos β L μ0
  change ((wilsonZ β L μ0)⁻¹ * ∫ U, F U * G (Θ U) * wilsonBoltzmann β L U ∂μ0) ^ 2 ≤
    ((wilsonZ β L μ0)⁻¹ * ∫ U, F U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) *
    ((wilsonZ β L μ0)⁻¹ * ∫ U, G U * G (Θ U) * wilsonBoltzmann β L U ∂μ0)
  rw [mul_pow, show (wilsonZ β L μ0)⁻¹ * (∫ U, F U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) *
      ((wilsonZ β L μ0)⁻¹ * (∫ U, G U * G (Θ U) * wilsonBoltzmann β L U ∂μ0)) =
      ((wilsonZ β L μ0)⁻¹) ^ 2 *
        ((∫ U, F U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) *
         (∫ U, G U * G (Θ U) * wilsonBoltzmann β L U ∂μ0)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  -- Define canonical half-space functions on `(U_bdy, U_pos)`
  let Wb : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy => wilsonBoltzmannBdy hk₀ hk₁ hk₂ hk₃ β μ (rc (U_bdy, fun _ => 1, fun _ => 1))
  let Wp : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → (PosEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy U_pos => wilsonBoltzmannPos hk₀ hk₁ hk₂ hk₃ β μ (rc (U_bdy, U_pos, fun _ => 1))
  let f : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → (PosEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy U_pos => F (rc (U_bdy, U_pos, fun _ => 1))
  let g : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → (PosEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy U_pos => G (rc (U_bdy, U_pos, fun _ => 1))
  let IF : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy => ∫ U_pos, f U_bdy U_pos * Wp U_bdy U_pos ∂μP
  let IG : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) → ℝ :=
    fun U_bdy => ∫ U_pos, g U_bdy U_pos * Wp U_bdy U_pos ∂μP
  -- Helper: Fubini factorization for any pair `(A, B)` of bounded measurable `bdy ∪ pos` observables
  have hmeas_Θ : Measurable Θ := by
    refine measurable_pi_lambda _ fun e => ?_
    dsimp only [Θ, reflConfig]
    split_ifs
    · exact continuous_inv.measurable.comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  have hFubini :
      ∀ (A B : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ)
        (hA_m : Measurable A) (hB_m : Measurable B)
        (hA_b : ∃ C, ∀ U, |A U| ≤ C) (hB_b : ∃ C, ∀ U, |B U| ≤ C)
        (hA_p : ∀ U_bdy U_pos U_n₁ U_n₂, A (rc (U_bdy, U_pos, U_n₁)) = A (rc (U_bdy, U_pos, U_n₂)))
        (hB_p : ∀ U_bdy U_pos U_n₁ U_n₂, B (rc (U_bdy, U_pos, U_n₁)) = B (rc (U_bdy, U_pos, U_n₂))),
        ∫ U, A U * B (Θ U) * wilsonBoltzmann β L U ∂μ0 =
          ∫ U_bdy, Wb U_bdy *
            (∫ U_pos, A (rc (U_bdy, U_pos, fun _ => 1)) * Wp U_bdy U_pos ∂μP) *
            (∫ U_neg', B (rc (U_bdy, U_neg', fun _ => 1)) * Wp U_bdy U_neg' ∂μP) ∂μB := by
    intro A B hA_m hB_m hA_b hB_b hA_p hB_p
    rcases hA_b with ⟨CA, hCA⟩
    rcases hB_b with ⟨CB, hCB⟩
    have hmeas_ABW : Measurable (fun U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) =>
        A U * B (Θ U) * wilsonBoltzmann β L U) :=
      (hA_m.mul (hB_m.comp hmeas_Θ)).mul (continuous_wilsonBoltzmann β L).measurable
    change ∫ U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃),
      A U * B (Θ U) * wilsonBoltzmann β L U ∂μ0 = _
    have hmap :=
      integral_map (μ := μB.prod (μP.prod μP)) (φ := rc)
        (f := fun U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) =>
          A U * B (Θ U) * wilsonBoltzmann β L U)
        hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hmeas_ABW.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    refine hmap.trans ?_
    have hpt :
        (fun q : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) ×
            ((PosEdge k₀ k₁ k₂ k₃ μ → SU2) × (PosEdge k₀ k₁ k₂ k₃ μ → SU2)) =>
          A (rc q) * B (Θ (rc q)) * wilsonBoltzmann β L (rc q)) =
        fun q =>
          Wb q.1 * (A (rc (q.1, q.2.1, fun _ => 1)) * Wp q.1 q.2.1) *
            (B (rc (q.1, q.2.2, fun _ => 1)) * Wp q.1 q.2.2) := by
      funext ⟨U_bdy, U_pos, U_neg'⟩
      have hA_eq := hA_p U_bdy U_pos U_neg' (fun _ => 1)
      have hΘ_eq := reflConfig_reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ U_bdy U_pos U_neg'
      have hB_eq : B (Θ (rc (U_bdy, U_pos, U_neg'))) = B (rc (U_bdy, U_neg', fun _ => 1)) := by
        dsimp only [Θ, rc]; rw [hΘ_eq]; exact hB_p U_bdy U_neg' U_pos (fun _ => 1)
      have hW_eq : wilsonBoltzmann β L (rc (U_bdy, U_pos, U_neg')) =
          Wb U_bdy * Wp U_bdy U_pos * Wp U_bdy U_neg' := by
        rw [wilsonBoltzmann_siteRefl_factor hk₀ hk₁ hk₂ hk₃ β μ (rc (U_bdy, U_pos, U_neg'))]
        dsimp only [Wb, Wp, rc]
        rw [wilsonBoltzmannBdy_indep hk₀ hk₁ hk₂ hk₃ β μ U_bdy U_pos U_neg' (fun _ => 1) (fun _ => 1)]
        rw [wilsonBoltzmannPos_indep_neg hk₀ hk₁ hk₂ hk₃ β μ U_bdy U_pos U_neg' (fun _ => 1)]
        rw [hΘ_eq, wilsonBoltzmannPos_indep_neg hk₀ hk₁ hk₂ hk₃ β μ U_bdy U_neg' U_pos (fun _ => 1)]
      rw [hA_eq, hB_eq, hW_eq]
      ring
    have hint_all :
        Integrable
          (fun q : (BdyEdge k₀ k₁ k₂ k₃ μ → SU2) ×
              ((PosEdge k₀ k₁ k₂ k₃ μ → SU2) × (PosEdge k₀ k₁ k₂ k₃ μ → SU2)) =>
            A (rc q) * B (Θ (rc q)) * wilsonBoltzmann β L (rc q))
          (μB.prod (μP.prod μP)) := by
      refine Integrable.of_bound
        (hmeas_ABW.comp hmp.measurable).aestronglyMeasurable
        (|CA| * |CB| * Real.exp (|β| * (L.P : ℝ)))
        (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L (rc q))]
      have h1 : |A (rc q)| ≤ |CA| := le_trans (hCA _) (le_abs_self _)
      have h2 : |B (Θ (rc q))| ≤ |CB| := le_trans (hCB _) (le_abs_self _)
      have h3 : wilsonBoltzmann β L (rc q) ≤ Real.exp (|β| * (L.P : ℝ)) :=
        (wilsonBoltzmann_bounds β L (rc q)).2
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) h3
        (wilsonBoltzmann_pos β L _).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [integral_prod _ hint_all]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U_bdy => ?_)
    have hpt_bdy :
        (fun p : (PosEdge k₀ k₁ k₂ k₃ μ → SU2) × (PosEdge k₀ k₁ k₂ k₃ μ → SU2) =>
          A (rc (U_bdy, p)) * B (Θ (rc (U_bdy, p))) * wilsonBoltzmann β L (rc (U_bdy, p))) =
        fun p =>
          Wb U_bdy * ((A (rc (U_bdy, p.1, fun _ => 1)) * Wp U_bdy p.1) *
            (B (rc (U_bdy, p.2, fun _ => 1)) * Wp U_bdy p.2)) := by
      funext ⟨U_pos, U_neg'⟩
      have h := congrFun hpt (U_bdy, U_pos, U_neg')
      dsimp only at h
      linarith
    dsimp only
    refine (congrArg (fun g => ∫ p, g p ∂(μP.prod μP)) hpt_bdy).trans ?_
    rw [integral_const_mul,
      integral_prod_mul (f := fun U_pos => A (rc (U_bdy, U_pos, fun _ => 1)) * Wp U_bdy U_pos)
        (g := fun U_neg' => B (rc (U_bdy, U_neg', fun _ => 1)) * Wp U_bdy U_neg'),
      mul_assoc]
  -- Apply Fubini to (F, G), (F, F), (G, G), and (F + t*G, F + t*G)
  have hFG := hFubini F G hF_meas hG_meas hF_bdd hG_bdd hF_pos hG_pos
  have hFF := hFubini F F hF_meas hF_meas hF_bdd hF_bdd hF_pos hF_pos
  have hGG := hFubini G G hG_meas hG_meas hG_bdd hG_bdd hG_pos hG_pos
  rw [hFG, hFF, hGG]
  -- Quadratic discriminant trick: `0 ≤ ∫ U_bdy, Wb U_bdy * (IF U_bdy + t * IG U_bdy)^2 ∂μB`
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ U_bdy, Wb U_bdy * IF U_bdy * IF U_bdy ∂μB) +
          2 * t * (∫ U_bdy, Wb U_bdy * IF U_bdy * IG U_bdy ∂μB) +
          t ^ 2 * (∫ U_bdy, Wb U_bdy * IG U_bdy * IG U_bdy ∂μB) := by
    intro t
    let H : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ := fun U => F U + t * G U
    have hH_meas : Measurable H := hF_meas.add (measurable_const.mul hG_meas)
    have hH_bdd : ∃ C, ∀ U, |H U| ≤ C := by
      rcases hF_bdd with ⟨CF, hCF⟩
      rcases hG_bdd with ⟨CG, hCG⟩
      refine ⟨CF + |t| * CG, fun U => ?_⟩
      dsimp only [H]
      calc |F U + t * G U| ≤ |F U| + |t * G U| := abs_add_le _ _
        _ = |F U| + |t| * |G U| := by rw [abs_mul]
        _ ≤ CF + |t| * CG := by
            gcongr
            · exact hCF U
            · exact hCG U
    have hH_pos : ∀ U_bdy U_pos U_n₁ U_n₂,
        H (rc (U_bdy, U_pos, U_n₁)) = H (rc (U_bdy, U_pos, U_n₂)) := by
      intro U_bdy U_pos U_n₁ U_n₂
      dsimp only [H]
      rw [hF_pos U_bdy U_pos U_n₁ U_n₂, hG_pos U_bdy U_pos U_n₁ U_n₂]
    have hHH := hFubini H H hH_meas hH_meas hH_bdd hH_bdd hH_pos hH_pos
    have hHH_nn : 0 ≤ ∫ U, H U * H (Θ U) * wilsonBoltzmann β L U ∂μ0 := by
      rw [hHH]
      refine integral_nonneg fun U_bdy => ?_
      have hWb_pos : 0 ≤ Wb U_bdy := (wilsonBoltzmannBdy_pos hk₀ hk₁ hk₂ hk₃ β μ _).le
      rw [mul_assoc]
      exact mul_nonneg hWb_pos (mul_self_nonneg _)
    -- Expand `H U * H (Θ U) * W = F*F∘Θ*W + t*F*G∘Θ*W + t*G*F∘Θ*W + t^2*G*G∘Θ*W`
    have hint_pair : ∀ (A B : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ),
        Measurable A → Measurable B → (∃ C, ∀ U, |A U| ≤ C) → (∃ C, ∀ U, |B U| ≤ C) →
        Integrable (fun U : GaugeConfig L.E =>
          A U * B (Θ U) * wilsonBoltzmann β L U) μ0 := by
      intro A B hAm hBm ⟨CA, hCA⟩ ⟨CB, hCB⟩
      have hmeas_ABW : Measurable (fun U : GaugeConfig L.E =>
          A U * B (Θ U) * wilsonBoltzmann β L U) :=
        (hAm.mul (hBm.comp hmeas_Θ)).mul (continuous_wilsonBoltzmann β L).measurable
      refine Integrable.of_bound hmeas_ABW.aestronglyMeasurable
        (|CA| * |CB| * Real.exp (|β| * (L.P : ℝ)))
        (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (wilsonBoltzmann_pos β L U)]
      exact mul_le_mul
        (mul_le_mul (le_trans (hCA U) (le_abs_self _)) (le_trans (hCB _) (le_abs_self _))
          (abs_nonneg _) (abs_nonneg _))
        (wilsonBoltzmann_bounds β L U).2 (wilsonBoltzmann_pos β L U).le
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hGF := hFubini G F hG_meas hF_meas hG_bdd hF_bdd hG_pos hF_pos
    have hGF_eq_FG :
        (∫ U : GaugeConfig L.E, G U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) =
          ∫ U : GaugeConfig L.E, F U * G (Θ U) * wilsonBoltzmann β L U ∂μ0 := by
      rw [hGF, hFG]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U_bdy => by ring)
    have hexpand :
        (fun U : GaugeConfig L.E => H U * H (Θ U) * wilsonBoltzmann β L U) =
          fun U : GaugeConfig L.E =>
            (F U * F (Θ U) * wilsonBoltzmann β L U +
              t * (F U * G (Θ U) * wilsonBoltzmann β L U)) +
            (t * (G U * F (Θ U) * wilsonBoltzmann β L U) +
              t ^ 2 * (G U * G (Θ U) * wilsonBoltzmann β L U)) := by
      funext U; dsimp only [H]; ring
    rw [hexpand] at hHH_nn
    have iFF := hint_pair F F hF_meas hF_meas hF_bdd hF_bdd
    have iFG := hint_pair F G hF_meas hG_meas hF_bdd hG_bdd
    have iGF := hint_pair G F hG_meas hF_meas hG_bdd hF_bdd
    have iGG := hint_pair G G hG_meas hG_meas hG_bdd hG_bdd
    have hsplit_int :
        (∫ U : GaugeConfig L.E,
            ((F U * F (Θ U) * wilsonBoltzmann β L U +
                t * (F U * G (Θ U) * wilsonBoltzmann β L U)) +
              (t * (G U * F (Θ U) * wilsonBoltzmann β L U) +
                t ^ 2 * (G U * G (Θ U) * wilsonBoltzmann β L U))) ∂μ0) =
          (∫ U : GaugeConfig L.E, F U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) +
          t * (∫ U : GaugeConfig L.E, F U * G (Θ U) * wilsonBoltzmann β L U ∂μ0) +
          (t * (∫ U : GaugeConfig L.E, G U * F (Θ U) * wilsonBoltzmann β L U ∂μ0) +
          t ^ 2 * (∫ U : GaugeConfig L.E, G U * G (Θ U) * wilsonBoltzmann β L U ∂μ0)) := by
      have h1 := integral_add (iFF.add (iFG.const_mul t)) ((iGF.const_mul t).add (iGG.const_mul (t ^ 2)))
      simp only [Pi.add_apply] at h1
      have h2 := integral_add iFF (iFG.const_mul t)
      have h3 := integral_add (iGF.const_mul t) (iGG.const_mul (t ^ 2))
      have h4 := integral_const_mul (μ := μ0) t (fun U : GaugeConfig L.E => F U * G (Θ U) * wilsonBoltzmann β L U)
      have h5 := integral_const_mul (μ := μ0) t (fun U : GaugeConfig L.E => G U * F (Θ U) * wilsonBoltzmann β L U)
      have h6 := integral_const_mul (μ := μ0) (t ^ 2) (fun U : GaugeConfig L.E => G U * G (Θ U) * wilsonBoltzmann β L U)
      linarith
    rw [hsplit_int, hGF_eq_FG, hFF, hFG, hGG] at hHH_nn
    dsimp only [IF, IG, f, g]
    linarith
  exact sq_le_mul_of_quad_nonneg hquad

-- ============================================================================
-- Section 4: 4D Unit Hypercube Cell `cubePlaqs` & Unconditional
--            `Is4DReflectionPositive (physicalCubeExpect ...)`
-- ============================================================================

/-- The 2 normal coordinate axes `(γ₁, γ₂)` (`γ₁ < γ₂`) orthogonal to plane `π : Fin 6`. -/
def plaqNormalAxes : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (2, 3)
  | ⟨1, _⟩ => (1, 3)
  | ⟨2, _⟩ => (1, 2)
  | ⟨3, _⟩ => (0, 3)
  | ⟨4, _⟩ => (0, 2)
  | ⟨5, _⟩ => (0, 1)

/-- The `(π, b₁, b₂)` boundary face of the unit 4-cube `Q(x) = [x₀, x₀+1] × ... × [x₃, x₃+1]`. -/
def cubeFace {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃)
    (π : Fin 6) (b₁ b₂ : Bool) : TorusPlaq L₀ L₁ L₂ L₃ :=
  let γ := plaqNormalAxes π
  let x1 := if b₁ then shiftAxis x γ.1 else x
  let x2 := if b₂ then shiftAxis x1 γ.2 else x1
  (x2, π)

/-- The `Finset` of (up to 24) boundary plaquettes of the unit 4-cube `Q(x)` at
    `x : Torus4D k₀ k₁ k₂ k₃`. -/
def cubePlaqs {k₀ k₁ k₂ k₃ : ℕ} (x : Torus4D k₀ k₁ k₂ k₃) :
    Finset (Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) :=
  Finset.univ.image fun key : Fin 6 × Bool × Bool =>
    torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (cubeFace x key.1 key.2.1 key.2.2)

lemma base_plaq_mem_cubePlaqs {k₀ k₁ k₂ k₃ : ℕ}
    (x : Torus4D k₀ k₁ k₂ k₃) (π : Fin 6) :
    torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (x, π) ∈ cubePlaqs x := by
  unfold cubePlaqs
  exact Finset.mem_image.mpr ⟨(π, false, false), Finset.mem_univ _, rfl⟩

lemma cubeFace_shiftAxis {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃)
    (μ : Fin 4) (π : Fin 6) (b₁ b₂ : Bool) :
    cubeFace (shiftAxis x μ) π b₁ b₂ = (shiftAxis (cubeFace x π b₁ b₂).1 μ, π) := by
  unfold cubeFace
  cases b₁ <;> cases b₂ <;> simp [shiftAxis_comm]

lemma mem_cubePlaqs_iff {k₀ k₁ k₂ k₃ : ℕ} (x : Torus4D k₀ k₁ k₂ k₃)
    (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) :
    p ∈ cubePlaqs x ↔ ∃ (π : Fin 6) (b₁ b₂ : Bool),
      torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (cubeFace x π b₁ b₂) = p := by
  unfold cubePlaqs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨π, b₁, b₂⟩, _, hp⟩; exact ⟨π, b₁, b₂, hp⟩
  · rintro ⟨π, b₁, b₂, hp⟩; exact ⟨(π, b₁, b₂), Finset.mem_univ _, hp⟩

private lemma shiftAxis_shiftAxis_cellReflVert {L₀ L₁ L₂ L₃ : ℕ} {μ ν : Fin 4}
    (y : TorusVert L₀ L₁ L₂ L₃) :
    shiftAxis (shiftAxis (cellReflVert μ y) ν) μ = shiftAxis (siteReflVert μ y) ν := by
  rw [shiftAxis_comm, shiftAxis_cellReflVert_self]

lemma shiftPlaq_mem_cubePlaqs_iff {k₀ k₁ k₂ k₃ : ℕ}
    (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) :
    p ∈ cubePlaqs (shiftAxis x μ) ↔
      (shiftPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ).symm p ∈ cubePlaqs x := by
  rw [mem_cubePlaqs_iff, mem_cubePlaqs_iff]
  constructor
  · rintro ⟨π, b₁, b₂, hp⟩
    refine ⟨π, b₁, b₂, ?_⟩
    rw [← hp, cubeFace_shiftAxis]
    simp [shiftPlaq, shiftVert, shiftAxisInv_shiftAxis]
    rfl
  · rintro ⟨π, b₁, b₂, hp⟩
    refine ⟨π, b₁, b₂, ?_⟩
    have h1 := congrArg (shiftPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ) hp
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, cubeFace_shiftAxis]
    simp [shiftPlaq, shiftVert]
    rfl

/-- Exact reflection covariance of `cubePlaqs` under `reflPlaq μ` on ALL 4 axes simultaneously:
    `p ∈ cubePlaqs (cellReflVert μ x) ↔ reflPlaq μ p ∈ cubePlaqs x`. -/
lemma reflPlaq_mem_cubePlaqs_iff {k₀ k₁ k₂ k₃ : ℕ}
    (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃) (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) :
    p ∈ cubePlaqs (cellReflVert μ x) ↔
      reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p ∈ cubePlaqs x := by
  have hface : ∀ (y : Torus4D k₀ k₁ k₂ k₃) (π : Fin 6) (b₁ b₂ : Bool),
      reflPlaqAux μ (cubeFace y π b₁ b₂) =
        cubeFace (cellReflVert μ y) π
          (if μ = (plaqNormalAxes π).1 then !b₁ else b₁)
          (if μ = (plaqNormalAxes π).2 then !b₂ else b₂) := by
    intro y π b₁ b₂
    fin_cases μ <;> fin_cases π <;> cases b₁ <;> cases b₂ <;>
      simp [reflPlaqAux, cubeFace, plaqAxes, plaqNormalAxes,
        cellReflVert_shiftAxis_ne, siteReflVert_shiftAxis_ne,
        siteReflVert_shiftAxis_self, shiftAxis_cellReflVert_self,
        shiftAxis_shiftAxis_cellReflVert]
  rw [mem_cubePlaqs_iff, mem_cubePlaqs_iff]
  constructor
  · rintro ⟨π, b₁, b₂, hp⟩
    have hf := hface (cellReflVert μ x) π b₁ b₂
    rw [cellReflVert_invol] at hf
    refine ⟨π, if μ = (plaqNormalAxes π).1 then !b₁ else b₁,
      if μ = (plaqNormalAxes π).2 then !b₂ else b₂, ?_⟩
    rw [← hp]
    simp only [reflPlaq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hf]
  · rintro ⟨π, b₁, b₂, hp⟩
    have hf := hface x π b₁ b₂
    refine ⟨π, if μ = (plaqNormalAxes π).1 then !b₁ else b₁,
      if μ = (plaqNormalAxes π).2 then !b₂ else b₂, ?_⟩
    have h1 := congrArg (reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ) hp
    rw [reflPlaq_invol] at h1
    rw [← h1]
    simp only [reflPlaq, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hf]

/-- **Support in Positive Half-Slab:** Whenever `coordAxis x μ < 2^k_μ / 2`, EVERY plaquette
    in `cubePlaqs x` is `bdy` or `pos` (NEVER `neg`), hence all of its edges lie in `bdy ∪ pos`. -/
lemma cubePlaqs_not_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃)
    (hx : coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ)
    (p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃)) (hp : p ∈ cubePlaqs x) :
    plaqSide μ p ≠ .neg := by
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  rw [mem_cubePlaqs_iff] at hp
  rcases hp with ⟨π, b₁, b₂, rfl⟩
  unfold plaqSide
  simp only [Equiv.symm_apply_apply]
  have hcoord :
      coordAxis (cubeFace x π b₁ b₂).1 μ = coordAxis x μ ∨
        (¬ (μ = (plaqAxes π).1 ∨ μ = (plaqAxes π).2) ∧
          coordAxis (cubeFace x π b₁ b₂).1 μ = coordAxis x μ + 1) := by
    fin_cases μ
    · change coordAxis x 0 < axisHalfLen k₀ k₁ k₂ k₃ 0 at hx
      change 2 * axisHalfLen k₀ k₁ k₂ k₃ 0 = axisLen k₀ k₁ k₂ k₃ 0 at h2m
      have hmod : (coordAxis x 0 + 1) % axisLen k₀ k₁ k₂ k₃ 0 = coordAxis x 0 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      fin_cases π <;> cases b₁ <;> cases b₂ <;>
        simp [cubeFace, plaqAxes, plaqNormalAxes, coordAxis_shiftAxis_ne,
          coordAxis_shiftAxis_self, hmod]
    · change coordAxis x 1 < axisHalfLen k₀ k₁ k₂ k₃ 1 at hx
      change 2 * axisHalfLen k₀ k₁ k₂ k₃ 1 = axisLen k₀ k₁ k₂ k₃ 1 at h2m
      have hmod : (coordAxis x 1 + 1) % axisLen k₀ k₁ k₂ k₃ 1 = coordAxis x 1 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      fin_cases π <;> cases b₁ <;> cases b₂ <;>
        simp [cubeFace, plaqAxes, plaqNormalAxes, coordAxis_shiftAxis_ne,
          coordAxis_shiftAxis_self, hmod]
    · change coordAxis x 2 < axisHalfLen k₀ k₁ k₂ k₃ 2 at hx
      change 2 * axisHalfLen k₀ k₁ k₂ k₃ 2 = axisLen k₀ k₁ k₂ k₃ 2 at h2m
      have hmod : (coordAxis x 2 + 1) % axisLen k₀ k₁ k₂ k₃ 2 = coordAxis x 2 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      fin_cases π <;> cases b₁ <;> cases b₂ <;>
        simp [cubeFace, plaqAxes, plaqNormalAxes, coordAxis_shiftAxis_ne,
          coordAxis_shiftAxis_self, hmod]
    · change coordAxis x 3 < axisHalfLen k₀ k₁ k₂ k₃ 3 at hx
      change 2 * axisHalfLen k₀ k₁ k₂ k₃ 3 = axisLen k₀ k₁ k₂ k₃ 3 at h2m
      have hmod : (coordAxis x 3 + 1) % axisLen k₀ k₁ k₂ k₃ 3 = coordAxis x 3 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      fin_cases π <;> cases b₁ <;> cases b₂ <;>
        simp [cubeFace, plaqAxes, plaqNormalAxes, coordAxis_shiftAxis_ne,
          coordAxis_shiftAxis_self, hmod]
  have h2_eq : (cubeFace x π b₁ b₂).2 = π := rfl
  rw [h2_eq]
  rcases hcoord with heq | ⟨hnot, hplus⟩
  · rw [heq]
    split_ifs <;> decide
  · rw [if_neg hnot, hplus]
    split_ifs <;> first | decide | omega

/-- **Exact 4-Fold Incidence Bound (Double-Counting):**
    For any nonnegative function `d : Fin (6 * V) → ℝ`,
    `∑ x : Torus4D, ∑ p ∈ cubePlaqs x, d p ≤ 4 * ∑ p : Fin (6 * V), d p`. -/
theorem sum_cubePlaqs_le_four_mul {k₀ k₁ k₂ k₃ : ℕ}
    (d : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) → ℝ) (hd : ∀ p, 0 ≤ d p) :
    ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p ≤
      4 * ∑ p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃), d p := by
  have hstep1 : ∀ x : Torus4D k₀ k₁ k₂ k₃,
      ∑ p ∈ cubePlaqs x, d p ≤
        ∑ key : Fin 6 × Bool × Bool,
          d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
            (cubeFace x key.1 key.2.1 key.2.2)) := by
    intro x
    unfold cubePlaqs
    exact Finset.sum_image_le_of_nonneg fun key _ => hd _
  have hsum_le :
      ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p ≤
        ∑ key : Fin 6 × Bool × Bool, ∑ x : Torus4D k₀ k₁ k₂ k₃,
          d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
            (cubeFace x key.1 key.2.1 key.2.2)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => hstep1 x
  have hkey_eq : ∀ (π : Fin 6) (b₁ b₂ : Bool),
      ∑ x : Torus4D k₀ k₁ k₂ k₃,
          d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (cubeFace x π b₁ b₂)) =
        ∑ x : Torus4D k₀ k₁ k₂ k₃,
          d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (x, π)) := by
    intro π b₁ b₂
    let γ := plaqNormalAxes π
    let s1 : Torus4D k₀ k₁ k₂ k₃ ≃ Torus4D k₀ k₁ k₂ k₃ :=
      if b₁ then shiftVert (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) γ.1 else Equiv.refl _
    let s2 : Torus4D k₀ k₁ k₂ k₃ ≃ Torus4D k₀ k₁ k₂ k₃ :=
      if b₂ then shiftVert (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) γ.2 else Equiv.refl _
    have hcf : ∀ x, cubeFace x π b₁ b₂ = ((s1.trans s2) x, π) := by
      intro x
      unfold cubeFace
      dsimp only [s1, s2, γ]
      cases b₁ <;> cases b₂ <;> rfl
    simp_rw [hcf]
    exact Equiv.sum_comp (s1.trans s2)
      (fun y => d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (y, π)))
  have htotal :
      ∑ key : Fin 6 × Bool × Bool, ∑ x : Torus4D k₀ k₁ k₂ k₃,
          d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
            (cubeFace x key.1 key.2.1 key.2.2)) =
        4 * ∑ p : Fin (6 * dyadicVol k₀ k₁ k₂ k₃), d p := by
    rw [Fintype.sum_prod_type]
    have hstep :
        ∑ π : Fin 6, ∑ b : Bool × Bool, ∑ x : Torus4D k₀ k₁ k₂ k₃,
            d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
              (cubeFace x π b.1 b.2)) =
        ∑ π : Fin 6, 4 * ∑ x : Torus4D k₀ k₁ k₂ k₃,
            d (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) (x, π)) := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [hkey_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Equiv.sum_comp (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)) d
  exact htotal ▸ hsum_le

-- Cube-defect event, indicator, and physical cube expectation functional

/-- 4-cube large-field defect event: at least one boundary plaquette of `Q(x)` has defect `≥ ε`. -/
def cubeAnyDefectEvent {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) :
    Set (GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :=
  {U | ∃ p ∈ cubePlaqs x,
    ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U p)}

/-- Indicator of `cubeAnyDefectEvent`: equals `1` iff at least one face of `Q(x)` has defect `≥ ε`. -/
def cubeAnyDefectInd {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃)
    (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) : ℝ :=
  if ∃ p ∈ cubePlaqs x,
      ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U p)
  then 1 else 0

private lemma measurableSet_anyDefectEvent (L : FiniteLattice) (ε : ℝ) (S : Finset (Fin L.P)) :
    MeasurableSet {U : GaugeConfig L.E | ∃ p ∈ S, ε ≤ 1 - halfTr (plaqHolonomy L U p)} := by
  have hEq : {U : GaugeConfig L.E | ∃ p ∈ S, ε ≤ 1 - halfTr (plaqHolonomy L U p)} =
      ⋃ p ∈ S, {U : GaugeConfig L.E | ε ≤ 1 - halfTr (plaqHolonomy L U p)} := by
    ext U; simp
  rw [hEq]
  refine Finset.measurableSet_biUnion S fun p _ => ?_
  have hcont : Continuous (fun U : GaugeConfig L.E => 1 - halfTr (plaqHolonomy L U p)) :=
    continuous_const.sub (continuous_halfTr.comp (continuous_plaqHolonomy L p))
  exact (isClosed_Ici.preimage hcont).measurableSet

lemma measurableSet_cubeAnyDefectEvent {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) :
    MeasurableSet (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x) :=
  measurableSet_anyDefectEvent (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) ε (cubePlaqs x)

lemma cubeAnyDefectInd_eq_indicator {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) :
    cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x =
      (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x).indicator (fun _ => (1 : ℝ)) := by
  funext U; simp [cubeAnyDefectInd, cubeAnyDefectEvent, Set.indicator]

lemma measurable_cubeAnyDefectInd {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) :
    Measurable (cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x) := by
  rw [cubeAnyDefectInd_eq_indicator]
  exact measurable_const.indicator (measurableSet_cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x)

lemma cubeAnyDefectInd_nonneg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    0 ≤ cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U := by
  unfold cubeAnyDefectInd; split_ifs <;> norm_num

lemma cubeAnyDefectInd_le_one {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (x : Torus4D k₀ k₁ k₂ k₃) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U ≤ 1 := by
  unfold cubeAnyDefectInd; split_ifs <;> norm_num

lemma cubeAnyDefectInd_comp_shiftEdge {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃)
    (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
        (U ∘ shiftEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ) =
      cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (shiftAxis x μ) U := by
  unfold cubeAnyDefectInd
  have hiff :
      (∃ p ∈ cubePlaqs x,
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (U ∘ shiftEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ) p)) ↔
      (∃ q ∈ cubePlaqs (shiftAxis x μ),
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U q)) := by
    constructor
    · rintro ⟨p, hp, hε⟩
      refine ⟨shiftPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p, ?_, ?_⟩
      · rw [shiftPlaq_mem_cubePlaqs_iff, Equiv.symm_apply_apply]; exact hp
      · rwa [plaqHolonomy_comp_shiftEdge] at hε
    · rintro ⟨q, hq, hε⟩
      refine ⟨(shiftPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ).symm q,
        (shiftPlaq_mem_cubePlaqs_iff μ x q).mp hq, ?_⟩
      rw [plaqHolonomy_comp_shiftEdge, Equiv.apply_symm_apply]
      exact hε
  exact if_congr hiff rfl rfl

lemma cubeAnyDefectInd_comp_reflConfig {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃)
    (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)) :
    cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
        (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) =
      cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (cellReflVert μ x) U := by
  unfold cubeAnyDefectInd
  have hiff :
      (∃ p ∈ cubePlaqs x,
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) p)) ↔
      (∃ q ∈ cubePlaqs (cellReflVert μ x),
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃) U q)) := by
    constructor
    · rintro ⟨p, hp, hε⟩
      refine ⟨reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ p, ?_, ?_⟩
      · rw [reflPlaq_mem_cubePlaqs_iff, reflPlaq_invol]
        exact hp
      · rwa [halfTr_plaqHolonomy_reflConfig] at hε
    · rintro ⟨q, hq, hε⟩
      refine ⟨reflPlaq (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ q,
        (reflPlaq_mem_cubePlaqs_iff μ x q).mp hq, ?_⟩
      rw [halfTr_plaqHolonomy_reflConfig, reflPlaq_invol]
      exact hε
  exact if_congr hiff rfl rfl

lemma cubeAnyDefectInd_indep_neg {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (ε : ℝ) (μ : Fin 4) (x : Torus4D k₀ k₁ k₂ k₃)
    (hx : coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ)
    (U_bdy : BdyEdge k₀ k₁ k₂ k₃ μ → SU2)
    (U_pos U_n₁ U_n₂ : PosEdge k₀ k₁ k₂ k₃ μ → SU2) :
    cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
        (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) := by
  unfold cubeAnyDefectInd
  have hhol : ∀ p ∈ cubePlaqs x,
      plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) p =
        plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) p := by
    intro p hp
    have hnot_neg := cubePlaqs_not_neg hk₀ hk₁ hk₂ hk₃ μ x hx p hp
    unfold plaqHolonomy orientedLink
    have hedge : ∀ k : Fin 4,
        reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)
            ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) =
          reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)
            ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) := by
      intro k
      have he_not_neg :
          edgeSide μ ((dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃).plaqEdges p k) ≠ .neg := by
        cases hps : plaqSide μ p with
        | bdy =>
          rw [plaq_bdy_edges_bdy hk₀ hk₁ hk₂ hk₃ μ p hps k]; decide
        | pos =>
          exact plaq_pos_edges_not_neg hk₀ hk₁ hk₂ hk₃ μ p hps k
        | neg => exact absurd hps hnot_neg
      unfold reconstructConfig
      split
      · rfl
      · rfl
      · rename_i h; exact absurd h he_not_neg
    simp only [hedge]
  have hiff :
      (∃ p ∈ cubePlaqs x,
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) p)) ↔
      (∃ p ∈ cubePlaqs x,
        ε ≤ 1 - halfTr (plaqHolonomy (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) p)) := by
    constructor <;> (rintro ⟨p, hp, hε⟩; refine ⟨p, hp, ?_⟩)
    · rwa [← hhol p hp]
    · rwa [hhol p hp]
  simp only [hiff]

/-- Physical 4-cube cell-product expectation functional on `dyadicTorus4D k₀ k₁ k₂ k₃`
    under `canonicalHaarSU2`. -/
def physicalCubeExpect {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β ε : ℝ) (σ : Torus4D k₀ k₁ k₂ k₃ → Bool) : ℝ :=
  wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
    (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
    (fun U => ∏ x : Torus4D k₀ k₁ k₂ k₃,
      if σ x then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1)

private lemma physicalCubeExpect_shift_one {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β ε : ℝ) (μ : Fin 4) (σ : Torus4D k₀ k₁ k₂ k₃ → Bool) :
    physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε (fun x => σ (shiftAxis x μ)) =
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε σ := by
  let G : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ :=
    fun U => ∏ x : Torus4D k₀ k₁ k₂ k₃,
      if σ (shiftAxis x μ) then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod _ fun x _ => ?_
    cases σ (shiftAxis x μ)
    · exact measurable_const
    · exact measurable_cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
  have hcomp :
      (fun U => G (U ∘ shiftEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ)) =
      fun U => ∏ y : Torus4D k₀ k₁ k₂ k₃,
        if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1 := by
    funext U
    dsimp only [G]
    have h1 :
        (∏ x : Torus4D k₀ k₁ k₂ k₃,
          if σ (shiftAxis x μ) then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
            (U ∘ shiftEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ) else 1) =
        ∏ x : Torus4D k₀ k₁ k₂ k₃,
          if σ (shiftAxis x μ) then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (shiftAxis x μ) U else 1 := by
      refine Finset.prod_congr rfl fun x _ => ?_
      split_ifs
      · exact cubeAnyDefectInd_comp_shiftEdge hk₀ hk₁ hk₂ hk₃ ε μ x U
      · rfl
    rw [h1]
    exact Equiv.prod_comp (shiftVert (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ)
      (fun y => if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1)
  have hinv := wilsonExpect_comp_shiftEdge (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
    (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃)
    β canonicalHaarSU2 μ G hG_meas.aestronglyMeasurable
  exact hinv.symm.trans (congrArg
    (wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)) hcomp)

private lemma physicalCubeExpect_rp_axis {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β ε : ℝ) (μ : Fin 4) (σ : Torus4D k₀ k₁ k₂ k₃ → Bool) :
    (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε σ) ^ 2 ≤
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
        (fun x => if coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ then σ x else σ (cellReflVert μ x)) *
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
        (fun x => if coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ then σ (cellReflVert μ x) else σ x) := by
  let m := axisHalfLen k₀ k₁ k₂ k₃ μ
  have h2m := two_mul_axisHalfLen hk₀ hk₁ hk₂ hk₃ μ
  let Lset : Finset (Torus4D k₀ k₁ k₂ k₃) := Finset.univ.filter (fun x => coordAxis x μ < m)
  let Rset : Finset (Torus4D k₀ k₁ k₂ k₃) := Finset.univ.filter (fun x => ¬ coordAxis x μ < m)
  let F : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ :=
    fun U => ∏ x ∈ Lset, if σ x then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1
  let G : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃) → ℝ :=
    fun U => ∏ x ∈ Lset, if σ (cellReflVert μ x) then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod _ fun x _ => ?_
    cases σ x <;> [exact measurable_const; exact measurable_cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x]
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod _ fun x _ => ?_
    cases σ (cellReflVert μ x) <;>
      [exact measurable_const; exact measurable_cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x]
  have hprod_bdd : ∀ (τ : Torus4D k₀ k₁ k₂ k₃ → Bool) (U : GaugeConfig (4 * dyadicVol k₀ k₁ k₂ k₃)),
      |∏ x ∈ Lset, if τ x then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1| ≤ 1 := by
    intro τ U
    have hnn : 0 ≤ ∏ x ∈ Lset, if τ x then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1 := by
      refine Finset.prod_nonneg fun x _ => ?_
      split_ifs <;> [exact cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U; norm_num]
    rw [abs_of_nonneg hnn]
    exact Finset.prod_le_one
      (fun x _ => by split_ifs <;> [exact cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U; norm_num])
      (fun x _ => by split_ifs <;> [exact cubeAnyDefectInd_le_one hk₀ hk₁ hk₂ hk₃ ε x U; norm_num])
  have hF_bdd : ∃ C, ∀ U, |F U| ≤ C := ⟨1, hprod_bdd σ⟩
  have hG_bdd : ∃ C, ∀ U, |G U| ≤ C := ⟨1, hprod_bdd (fun x => σ (cellReflVert μ x))⟩
  have hF_pos : ∀ U_bdy U_pos U_n₁ U_n₂,
      F (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      F (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) := by
    intro U_bdy U_pos U_n₁ U_n₂
    refine Finset.prod_congr rfl fun x hx => ?_
    have hlt : coordAxis x μ < m := (Finset.mem_filter.mp hx).2
    split_ifs
    · exact cubeAnyDefectInd_indep_neg hk₀ hk₁ hk₂ hk₃ ε μ x hlt U_bdy U_pos U_n₁ U_n₂
    · rfl
  have hG_pos : ∀ U_bdy U_pos U_n₁ U_n₂,
      G (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₁)) =
      G (reconstructConfig k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ μ (U_bdy, U_pos, U_n₂)) := by
    intro U_bdy U_pos U_n₁ U_n₂
    refine Finset.prod_congr rfl fun x hx => ?_
    have hlt : coordAxis x μ < m := (Finset.mem_filter.mp hx).2
    split_ifs
    · exact cubeAnyDefectInd_indep_neg hk₀ hk₁ hk₂ hk₃ ε μ x hlt U_bdy U_pos U_n₁ U_n₂
    · rfl
  -- Helper: reindexing `∏ x ∈ Lset, f (cellReflVert μ x)` onto `Rset`
  have hbij_LR : ∀ (f : Torus4D k₀ k₁ k₂ k₃ → ℝ),
      (∏ x ∈ Lset, f (cellReflVert μ x)) = ∏ y ∈ Rset, f y := by
    intro f
    refine Finset.prod_bij (fun x _ => cellReflVert μ x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [coordAxis_cellReflVert_self]
      have hlt := coordAxis_lt x μ
      omega
    · intro x₁ _ x₂ _ hEq
      have h := congrArg (cellReflVert μ) hEq
      rwa [cellReflVert_invol, cellReflVert_invol] at h
    · intro y hy
      simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨cellReflVert μ y, ?_, cellReflVert_invol μ y⟩
      rw [coordAxis_cellReflVert_self]
      have hlt := coordAxis_lt y μ
      omega
    · intro x _; rfl
  have hFG_eq :
      (fun U => F U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      fun U => ∏ x : Torus4D k₀ k₁ k₂ k₃,
        if σ x then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1 := by
    funext U
    dsimp only [F, G]
    have hG_refl :
        (∏ x ∈ Lset, if σ (cellReflVert μ x) then
          cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
            (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
        ∏ y ∈ Rset, if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1 := by
      have h1 :
          (∏ x ∈ Lset, if σ (cellReflVert μ x) then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
              (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
          ∏ x ∈ Lset, if σ (cellReflVert μ x) then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (cellReflVert μ x) U else 1 := by
        refine Finset.prod_congr rfl fun x _ => ?_
        split_ifs <;> [exact cubeAnyDefectInd_comp_reflConfig hk₀ hk₁ hk₂ hk₃ ε μ x U; rfl]
      rw [h1]
      exact hbij_LR (fun y => if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1)
    rw [hG_refl]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => coordAxis x μ < m) _
  have hFF_eq :
      (fun U => F U * F (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      fun U => ∏ x : Torus4D k₀ k₁ k₂ k₃,
        if (if coordAxis x μ < m then σ x else σ (cellReflVert μ x))
        then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1 := by
    funext U
    dsimp only [F]
    have hF_refl :
        (∏ x ∈ Lset, if σ x then
          cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
            (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
        ∏ y ∈ Rset, if σ (cellReflVert μ y) then
          cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1 := by
      have h1 :
          (∏ x ∈ Lset, if σ x then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
              (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
          ∏ x ∈ Lset, if σ (cellReflVert μ (cellReflVert μ x)) then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (cellReflVert μ x) U else 1 := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [cellReflVert_invol]
        split_ifs <;> [exact cubeAnyDefectInd_comp_reflConfig hk₀ hk₁ hk₂ hk₃ ε μ x U; rfl]
      rw [h1]
      exact hbij_LR (fun y => if σ (cellReflVert μ y) then
        cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1)
    rw [hF_refl]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => coordAxis x μ < m)]
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hlt : coordAxis x μ < m := (Finset.mem_filter.mp hx).2
      simp [hlt]
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hge : ¬ coordAxis x μ < m := (Finset.mem_filter.mp hx).2
      simp [hge]
  have hGG_eq :
      (fun U => G U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      fun U => ∏ x : Torus4D k₀ k₁ k₂ k₃,
        if (if coordAxis x μ < m then σ (cellReflVert μ x) else σ x)
        then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1 := by
    funext U
    dsimp only [G]
    have hG_refl :
        (∏ x ∈ Lset, if σ (cellReflVert μ x) then
          cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
            (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
        ∏ y ∈ Rset, if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1 := by
      have h1 :
          (∏ x ∈ Lset, if σ (cellReflVert μ x) then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x
              (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U) else 1) =
          ∏ x ∈ Lset, if σ (cellReflVert μ x) then
            cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε (cellReflVert μ x) U else 1 := by
        refine Finset.prod_congr rfl fun x _ => ?_
        split_ifs <;> [exact cubeAnyDefectInd_comp_reflConfig hk₀ hk₁ hk₂ hk₃ ε μ x U; rfl]
      rw [h1]
      exact hbij_LR (fun y => if σ y then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε y U else 1)
    rw [hG_refl]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => coordAxis x μ < m)]
    congr 1
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hlt : coordAxis x μ < m := (Finset.mem_filter.mp hx).2
      simp [hlt]
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hge : ¬ coordAxis x μ < m := (Finset.mem_filter.mp hx).2
      simp [hge]
  have hcs := periodicTorus4D_axis_rp_cauchy_schwarz hk₀ hk₁ hk₂ hk₃ β μ F G
    hF_meas hG_meas hF_bdd hG_bdd hF_pos hG_pos
  have hE_FG : wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
      (fun U => F U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε σ :=
    congrArg _ hFG_eq
  have hE_FF : wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
      (fun U => F U * F (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
        (fun x => if coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ then σ x else σ (cellReflVert μ x)) :=
    congrArg _ hFF_eq
  have hE_GG : wilsonExpect β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
      (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)
      (fun U => G U * G (reflConfig (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃) μ U)) =
      physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε
        (fun x => if coordAxis x μ < axisHalfLen k₀ k₁ k₂ k₃ μ then σ (cellReflVert μ x) else σ x) :=
    congrArg _ hGG_eq
  rwa [hE_FG, hE_FF, hE_GG] at hcs

/-- **HEADLINE UNCONDITIONAL 4-AXIS REFLECTION POSITIVITY (`physicalCubeExpect_is4DReflectionPositive`):**
    On EVERY concrete dyadic 4D periodic hypercubic torus `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)`
    (`1 ≤ k₀, k₁, k₂, k₃`), the physical 4-cube defect expectation functional `physicalCubeExpect`
    under `wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)` satisfies ALL 9 axioms of
    `SU2PhysicalChessboard.Is4DReflectionPositive` **UNCONDITIONALLY** from first principles. -/
theorem physicalCubeExpect_is4DReflectionPositive {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    (β ε : ℝ) :
    Is4DReflectionPositive (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε) where
  shift0 s F := by
    induction s generalizing F with
    | zero =>
      have h : shiftAxis0 0 F = F := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis0, add_zero, Nat.mod_eq_of_lt x0.isLt]
      rw [h]
    | succ s ih =>
      have h : shiftAxis0 (s + 1) F = shiftAxis0 s (fun x => F (shiftAxis x 0)) := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis0, shiftAxis, incFin]
        congr 1
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_comm s 1]
      rw [h, ih, physicalCubeExpect_shift_one hk₀ hk₁ hk₂ hk₃ β ε 0 F]
  shift1 s F := by
    induction s generalizing F with
    | zero =>
      have h : shiftAxis1 0 F = F := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis1, add_zero, Nat.mod_eq_of_lt x1.isLt]
      rw [h]
    | succ s ih =>
      have h : shiftAxis1 (s + 1) F = shiftAxis1 s (fun x => F (shiftAxis x 1)) := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis1, shiftAxis, incFin]
        congr 1
        refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_comm s 1]
      rw [h, ih, physicalCubeExpect_shift_one hk₀ hk₁ hk₂ hk₃ β ε 1 F]
  shift2 s F := by
    induction s generalizing F with
    | zero =>
      have h : shiftAxis2 0 F = F := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis2, add_zero, Nat.mod_eq_of_lt x2.isLt]
      rw [h]
    | succ s ih =>
      have h : shiftAxis2 (s + 1) F = shiftAxis2 s (fun x => F (shiftAxis x 2)) := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis2, shiftAxis, incFin]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl))
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_comm s 1]
      rw [h, ih, physicalCubeExpect_shift_one hk₀ hk₁ hk₂ hk₃ β ε 2 F]
  shift3 s F := by
    induction s generalizing F with
    | zero =>
      have h : shiftAxis3 0 F = F := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis3, add_zero, Nat.mod_eq_of_lt x3.isLt]
      rw [h]
    | succ s ih =>
      have h : shiftAxis3 (s + 1) F = shiftAxis3 s (fun x => F (shiftAxis x 3)) := by
        funext ⟨x0, x1, x2, x3⟩
        simp only [shiftAxis3, shiftAxis, incFin]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
        dsimp only
        rw [Nat.mod_add_mod, add_assoc, Nat.add_comm s 1]
      rw [h, ih, physicalCubeExpect_shift_one hk₀ hk₁ hk₂ hk₃ β ε 3 F]
  rp0 F := by
    have h := physicalCubeExpect_rp_axis hk₀ hk₁ hk₂ hk₃ β ε 0 F
    have hL : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 0 < axisHalfLen k₀ k₁ k₂ k₃ 0 then F x else F (cellReflVert 0 x)) =
        reflectLeftAxis0 F := by
      funext x; unfold reflectLeftAxis0 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    have hR : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 0 < axisHalfLen k₀ k₁ k₂ k₃ 0 then F (cellReflVert 0 x) else F x) =
        reflectRightAxis0 F := by
      funext x; unfold reflectRightAxis0 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    rwa [hL, hR] at h
  rp1 F := by
    have h := physicalCubeExpect_rp_axis hk₀ hk₁ hk₂ hk₃ β ε 1 F
    have hL : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 1 < axisHalfLen k₀ k₁ k₂ k₃ 1 then F x else F (cellReflVert 1 x)) =
        reflectLeftAxis1 F := by
      funext x; unfold reflectLeftAxis1 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    have hR : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 1 < axisHalfLen k₀ k₁ k₂ k₃ 1 then F (cellReflVert 1 x) else F x) =
        reflectRightAxis1 F := by
      funext x; unfold reflectRightAxis1 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    rwa [hL, hR] at h
  rp2 F := by
    have h := physicalCubeExpect_rp_axis hk₀ hk₁ hk₂ hk₃ β ε 2 F
    have hL : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 2 < axisHalfLen k₀ k₁ k₂ k₃ 2 then F x else F (cellReflVert 2 x)) =
        reflectLeftAxis2 F := by
      funext x; unfold reflectLeftAxis2 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    have hR : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 2 < axisHalfLen k₀ k₁ k₂ k₃ 2 then F (cellReflVert 2 x) else F x) =
        reflectRightAxis2 F := by
      funext x; unfold reflectRightAxis2 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    rwa [hL, hR] at h
  rp3 F := by
    have h := physicalCubeExpect_rp_axis hk₀ hk₁ hk₂ hk₃ β ε 3 F
    have hL : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 3 < axisHalfLen k₀ k₁ k₂ k₃ 3 then F x else F (cellReflVert 3 x)) =
        reflectLeftAxis3 F := by
      funext x; unfold reflectLeftAxis3 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    have hR : (fun x : Torus4D k₀ k₁ k₂ k₃ =>
        if coordAxis x 3 < axisHalfLen k₀ k₁ k₂ k₃ 3 then F (cellReflVert 3 x) else F x) =
        reflectRightAxis3 F := by
      funext x; unfold reflectRightAxis3 coordAxis axisHalfLen cellReflVert cellReflFin
      split_ifs <;> rfl
    rwa [hL, hR] at h
  nonneg_const a := by
    unfold physicalCubeExpect
    let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
    let μ0 := prodHaarMeasure L.E canonicalHaarSU2
    haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
    change 0 ≤ wilsonExpect β L μ0 _
    rw [← integral_wilsonMeasure_eq_wilsonExpect]
    refine integral_nonneg fun U => Finset.prod_nonneg fun x _ => ?_
    split_ifs <;> [exact cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U; norm_num]

-- ============================================================================
-- Section 5: 100% ASSUMPTION-FREE VOLUME-UNIFORM 4D WEAK-COUPLING SUPPRESSION
-- ============================================================================

/-- Direct physical disseminated 4-cube large-field bound on `dyadicTorus4D`:
    using exact 4-fold incidence (`sum_cubePlaqs_le_four_mul`), when every unit 4-cube
    contains at least one plaquette with defect `≥ ε`, `wilsonDefect L U ≥ (ε / 4) * V`. -/
theorem wilsonMeasure_disseminated_cubeAnyDefect_le {k₀ k₁ k₂ k₃ : ℕ}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
    {β ε : ℝ} (hβ : 0 ≤ β) :
    ∫ U, (∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U)
        ∂(wilsonMeasure β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2)) ≤
      Real.exp (-β * (ε / 4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) /
        smallFieldZ β (dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃)
          (prodHaarMeasure (4 * dyadicVol k₀ k₁ k₂ k₃) canonicalHaarSU2) := by
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  haveI : IsProbabilityMeasure (wilsonMeasure β L μ0) := isProbabilityMeasure_wilsonMeasure β L μ0
  set E_all : Set (GaugeConfig L.E) :=
    ⋂ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x
  have hE_meas : MeasurableSet E_all :=
    MeasurableSet.iInter fun x => measurableSet_cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x
  have hprod_ind :
      (fun U : GaugeConfig L.E => ∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) =
        E_all.indicator (fun _ => (1 : ℝ)) := by
    funext U
    by_cases hU : U ∈ E_all
    · rw [Set.indicator_of_mem hU]
      refine Finset.prod_eq_one fun x _ => ?_
      have hx := Set.mem_iInter.mp hU x
      simp [cubeAnyDefectInd, cubeAnyDefectEvent] at hx ⊢
      exact hx
    · rw [Set.indicator_of_notMem hU]
      have hnot : ∃ x : Torus4D k₀ k₁ k₂ k₃, U ∉ cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε x := by
        by_contra h
        push Not at h
        exact hU (Set.mem_iInter.mpr h)
      rcases hnot with ⟨x₀, hx₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      unfold cubeAnyDefectInd
      exact if_neg hx₀
  have hint_eq :
      ∫ U, (∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U)
          ∂(wilsonMeasure β L μ0) =
        (wilsonMeasure β L μ0 E_all).toReal := by
    rw [hprod_ind]
    change ∫ U, E_all.indicator (1 : GaugeConfig L.E → ℝ) U
      ∂(wilsonMeasure β L μ0) = _
    rw [integral_indicator_one hE_meas]
    rfl
  set E₀ : ℝ := (ε / 4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)
  have hsub : E_all ⊆ {U | E₀ ≤ wilsonDefect L U} := by
    intro U hU
    let d : Fin (6 * dyadicVol k₀ k₁ k₂ k₃) → ℝ :=
      fun p => 1 - halfTr (plaqHolonomy L U p)
    have hd_nn : ∀ p, 0 ≤ d p := fun p => sub_nonneg.mpr (halfTr_mem_Icc _).2
    have h4 : ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p ≤ 4 * wilsonDefect L U :=
      sum_cubePlaqs_le_four_mul d hd_nn
    have hV_le : ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) ≤
        ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p := by
      calc
        ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)
            = ∑ _x : Torus4D k₀ k₁ k₂ k₃, ε := by
              rw [Finset.sum_const, Finset.card_univ, card_torus4D, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x : Torus4D k₀ k₁ k₂ k₃, ∑ p ∈ cubePlaqs x, d p := by
              refine Finset.sum_le_sum fun x _ => ?_
              rcases Set.mem_iInter.mp hU x with ⟨p₀, hp₀, hε⟩
              exact le_trans hε (Finset.single_le_sum (fun p _ => hd_nn p) hp₀)
    change (ε / 4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) ≤ wilsonDefect L U
    linarith
  have hmono :
      (wilsonMeasure β L μ0 E_all).toReal ≤
        (wilsonMeasure β L μ0 {U | E₀ ≤ wilsonDefect L U}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmarkov := wilson_large_field_markov_bound hβ L μ0 E₀
  have hrew : -β * E₀ = -β * (ε / 4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) := by
    dsimp only [E₀]; ring
  change ∫ U, (∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U)
      ∂(wilsonMeasure β L μ0) ≤
    Real.exp (-β * (ε / 4) * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) / smallFieldZ β L μ0
  rw [hint_eq]
  rw [hrew] at hmarkov
  exact le_trans hmono hmarkov

/-- **HEADLINE ZERO-HYPOTHESIS THEOREM (`su2_4d_periodic_torus_unconditional_weak_coupling_suppression`):**
    For ANY defect threshold `ε > 0`, there exists a single **volume-independent** weak-coupling
    threshold `β₀(ε) ≥ 1` such that on EVERY concrete 4D periodic hypercubic torus
    `L := periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` (`1 ≤ k₀, k₁, k₂, k₃`) with the canonical
    bi-invariant Haar measure `canonicalHaarSU2` and EVERY coupling `β ≥ β₀`:
    - **(a) Zero-hypothesis 4-axis reflection positivity:**
      `Is4DReflectionPositive (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε)`.
    - **(b) Volume-uniform multi-cube exponential suppression (for EVERY subset `S`):**
      `∫ U, (∏ x ∈ S, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) ≤ Real.exp (-(1 / 8) * β * ε * S.card)`.
    - **(c) Volume-uniform single-plaquette exponential suppression (for EVERY plaquette `p : Fin L.P`):**
      `(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2) {U | ε ≤ 1 - halfTr (plaqHolonomy L U p)}).toReal ≤ Real.exp (-(1 / 8) * β * ε)`.

    ZERO `Is4DReflectionPositive` hypothesis!
    ZERO `HasWeylSemicircleLaw` hypothesis!
    ZERO free-energy `κ` hypothesis!
    ZERO `RootedForest` hypothesis!
    ZERO abstract matching hypothesis! -/
theorem su2_4d_periodic_torus_unconditional_weak_coupling_suppression
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ)
        (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
        (β : ℝ), β₀ ≤ β →
        let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
        let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
        Is4DReflectionPositive (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε) ∧
        (∀ S : Finset (Torus4D k₀ k₁ k₂ k₃),
          ∫ U, (∏ x ∈ S, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) ∂μW ≤
            Real.exp (-(1 / 8 : ℝ) * β * ε * (S.card : ℝ))) ∧
        (∀ p : Fin L.P,
          (μW {U : GaugeConfig L.E | ε ≤ 1 - halfTr (plaqHolonomy L U p)}).toReal ≤
            Real.exp (-(1 / 8 : ℝ) * β * ε)) := by
  rcases chessboard_weak_coupling_kappa_discharged_uniform (ε := ε) (c_p := (1 / 4 : ℝ))
    hε (by norm_num) with ⟨β₀, hβ₀_ge1, hkap⟩
  refine ⟨β₀, hβ₀_ge1, ?_⟩
  intro k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let V := torus4DVol k₀ k₁ k₂ k₃
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  let μW := wilsonMeasure β L μ0
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  haveI : IsProbabilityMeasure μW := isProbabilityMeasure_wilsonMeasure β L μ0
  have hV_pos : 0 < V := torus4DVol_pos k₀ k₁ k₂ k₃
  have hβ_nn : 0 ≤ β := by linarith
  -- (1) Unconditional 4-axis reflection positivity
  have hRP4 : Is4DReflectionPositive (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε) :=
    physicalCubeExpect_is4DReflectionPositive hk₀ hk₁ hk₂ hk₃ β ε
  -- (2) Unconditional gauge-fixed free-energy & κ discharge via `torusSpanningTree` & `canonicalHaarSU2`
  have hfe := hkap L V hV_pos rfl rfl canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2
    (isTreeFin (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃))
    (torusSpanningTree (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃))
    (torusSpanningTree_card (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)
      (two_le_two_pow hk₀) (two_le_two_pow hk₁) (two_le_two_pow hk₂) (two_le_two_pow hk₃))
    β hβ
  -- (3) Multi-cube exponential suppression via 4D chessboard + disseminated 4-cube bound
  have hmulti : ∀ S : Finset (Torus4D k₀ k₁ k₂ k₃),
      ∫ U, (∏ x ∈ S, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) ∂μW ≤
        Real.exp (-(1 / 8 : ℝ) * β * ε * (S.card : ℝ)) := by
    intro S
    set lhs : ℝ := ∫ U, (∏ x ∈ S, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) ∂μW
    set dissem : ℝ :=
      ∫ U, (∏ x : Torus4D k₀ k₁ k₂ k₃, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U) ∂μW
    have hFalse : physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε (fun _ => false) = 1 := by
      change wilsonExpect β L μ0 _ = 1
      rw [← integral_wilsonMeasure_eq_wilsonExpect]
      simp [integral_const, probReal_univ]
    have hSub_eq :
        physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε (subsetAssign4D false true S) = lhs := by
      change wilsonExpect β L μ0
        (fun U : GaugeConfig L.E => ∏ x : Torus4D k₀ k₁ k₂ k₃,
          if (if x ∈ S then true else false) = true
          then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1) = lhs
      rw [← integral_wilsonMeasure_eq_wilsonExpect]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      have hite : ∀ x : Torus4D k₀ k₁ k₂ k₃,
          (if (if x ∈ S then true else false) = true
            then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1) =
          if x ∈ S then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1 := by
        intro x; by_cases hx : x ∈ S <;> simp [hx]
      simp_rw [hite]
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hTrue_eq : physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε (fun _ => true) = dissem := by
      change wilsonExpect β L μ0
        (fun U : GaugeConfig L.E => ∏ x : Torus4D k₀ k₁ k₂ k₃,
          if true = true then cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε x U else 1) = dissem
      rw [← integral_wilsonMeasure_eq_wilsonExpect]
      rfl
    have hlhs_nn : 0 ≤ lhs :=
      integral_nonneg fun U => Finset.prod_nonneg fun x _ =>
        cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U
    have hdissem_nn : 0 ≤ dissem :=
      integral_nonneg fun U => Finset.prod_nonneg fun x _ =>
        cubeAnyDefectInd_nonneg hk₀ hk₁ hk₂ hk₃ ε x U
    have hcb : lhs ^ V ≤ dissem ^ S.card := by
      have h := chessboard_subset_4d (physicalCubeExpect hk₀ hk₁ hk₂ hk₃ β ε) hRP4
        false true hFalse S
      rw [hSub_eq, hTrue_eq, abs_of_nonneg hlhs_nn] at h
      exact h
    have hdissem_le : dissem ≤ Real.exp (-(1 / 8 : ℝ) * β * ε) ^ V := by
      have h1 := wilsonMeasure_disseminated_cubeAnyDefect_le hk₀ hk₁ hk₂ hk₃ (ε := ε) hβ_nn
      have hZpos : 0 < smallFieldZ β L μ0 := smallFieldZ_pos β L μ0
      have h2 :
          Real.exp (-β * (ε / 4) * (V : ℝ)) / smallFieldZ β L μ0 ≤
            Real.exp (-β * (ε / 4) * (V : ℝ)) * Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hfe.1 (Real.exp_pos _).le
      have h3 :
          Real.exp (-β * (ε / 4) * (V : ℝ)) * Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) ≤
            Real.exp (-(1 / 8 : ℝ) * β * ε) ^ V := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hrate : (1 / 8 : ℝ) * β * ε ≤ β * (ε / 4) - kappaGaugeFixed4D V β := by
          linarith [hfe.2.2]
        have hV_nn : (0 : ℝ) ≤ (V : ℝ) := Nat.cast_nonneg V
        nlinarith
      exact le_trans h1 (le_trans h2 h3)
    have hpow : lhs ^ V ≤ (Real.exp (-(1 / 8 : ℝ) * β * ε * (S.card : ℝ))) ^ V := by
      calc
        lhs ^ V ≤ dissem ^ S.card := hcb
        _ ≤ (Real.exp (-(1 / 8 : ℝ) * β * ε) ^ V) ^ S.card :=
              pow_le_pow_left₀ hdissem_nn hdissem_le S.card
        _ = (Real.exp (-(1 / 8 : ℝ) * β * ε) ^ S.card) ^ V := pow_right_comm _ _ _
        _ = (Real.exp (-(1 / 8 : ℝ) * β * ε * (S.card : ℝ))) ^ V := by
              rw [← Real.exp_nat_mul]
              congr 2
              ring
    exact le_of_pow_le_pow_left₀ hV_pos.ne' (Real.exp_pos _).le hpow
  -- (4) Volume-uniform single-plaquette suppression for EVERY plaquette `p : Fin L.P`
  have hsingle : ∀ p : Fin L.P,
      (μW {U : GaugeConfig L.E | ε ≤ 1 - halfTr (plaqHolonomy L U p)}).toReal ≤
        Real.exp (-(1 / 8 : ℝ) * β * ε) := by
    intro p
    set q := (torusPlaqEquiv (2 ^ k₀) (2 ^ k₁) (2 ^ k₂) (2 ^ k₃)).symm p
    have hp_mem : p ∈ cubePlaqs q.1 := by
      have h := base_plaq_mem_cubePlaqs q.1 q.2
      rwa [show (q.1, q.2) = q from rfl, Equiv.apply_symm_apply] at h
    have hsub :
        {U : GaugeConfig L.E | ε ≤ 1 - halfTr (plaqHolonomy L U p)} ⊆
          cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1 :=
      fun U hU => ⟨p, hp_mem, hU⟩
    have hmono :
        (μW {U : GaugeConfig L.E | ε ≤ 1 - halfTr (plaqHolonomy L U p)}).toReal ≤
          (μW (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hcube := hmulti {q.1}
    simp only [Finset.prod_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hcube
    have hcube_ind :
        ∫ U, cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε q.1 U ∂μW =
          (μW (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1)).toReal := by
      have hind :
          (fun U : GaugeConfig L.E => cubeAnyDefectInd hk₀ hk₁ hk₂ hk₃ ε q.1 U) =
            (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1 : Set (GaugeConfig L.E)).indicator
              (1 : GaugeConfig L.E → ℝ) := by
        funext U; simp [cubeAnyDefectInd, cubeAnyDefectEvent, Set.indicator]
      have hmeas_ev : MeasurableSet (cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1 : Set (GaugeConfig L.E)) :=
        measurableSet_cubeAnyDefectEvent hk₀ hk₁ hk₂ hk₃ ε q.1
      rw [hind]
      exact (integral_indicator_one hmeas_ev).trans rfl
    rw [hcube_ind] at hcube
    exact le_trans hmono hcube
  exact ⟨hRP4, hmulti, hsingle⟩

/-- **ZERO-HYPOTHESIS VOLUME-UNIFORM STAPLE-CANCELLATION SUPPRESSION ON `periodicTorus4D`:**
    Specializing `su2_4d_periodic_torus_unconditional_weak_coupling_suppression` at `ε = 1 / 12`
    and composing with `SU2NoStapleCancellation.prob_staple_cancellation_le` proves that there
    exists a single volume-independent `β₀ ≥ 1` such that on EVERY concrete 4D periodic torus
    `periodicTorus4D (2^k₀) (2^k₁) (2^k₂) (2^k₃)` (`1 ≤ k_μ`) with `canonicalHaarSU2` and
    EVERY `β ≥ β₀`, for ANY link `e` and its 6 incident plaquettes `incPlaq` / staples `staples`:
    `(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2) {U | sixStapleFieldNorm (staples U) < 5}).toReal ≤ 6 * Real.exp (-(1 / 96) * β)`. -/
theorem su2_4d_periodic_torus_unconditional_staple_cancellation_suppression :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ)
        (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hk₃ : 1 ≤ k₃)
        (β : ℝ), β₀ ≤ β →
        let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
        let μW := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
        ∀ (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
          (staples : GaugeConfig L.E → Fin 6 → SU2),
          (∀ U : GaugeConfig L.E, ∀ i : Fin 6,
            halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)) →
          (μW {U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5}).toReal ≤
            6 * Real.exp (-(1 / 96 : ℝ) * β) := by
  rcases su2_4d_periodic_torus_unconditional_weak_coupling_suppression
    (ε := (1 / 12 : ℝ)) (by norm_num) with ⟨β₀, hβ₀_ge1, hmain⟩
  refine ⟨β₀, hβ₀_ge1, ?_⟩
  intro k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ
  dsimp only
  intro e incPlaq staples hinc
  let L := dyadicTorus4D k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃
  let μ0 := prodHaarMeasure L.E canonicalHaarSU2
  haveI : IsProbabilityMeasure μ0 := isProbabilityMeasure_prodHaarMeasure _ _
  have hsingle := (hmain k₀ k₁ k₂ k₃ hk₀ hk₁ hk₂ hk₃ β hβ).2.2
  calc
    (wilsonMeasure β L μ0 {U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5}).toReal
        ≤ ∑ i : Fin 6,
            (wilsonMeasure β L μ0
              {U : GaugeConfig L.E |
                (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i))}).toReal :=
          prob_staple_cancellation_le β L μ0 e incPlaq staples hinc
    _ ≤ ∑ i : Fin 6,
            (wilsonMeasure β L μ0
              {U : GaugeConfig L.E |
                (1 / 12 : ℝ) ≤ 1 - halfTr (plaqHolonomy L U (incPlaq i))}).toReal := by
          refine Finset.sum_le_sum fun i _ =>
            ENNReal.toReal_mono (measure_ne_top _ _)
              (measure_mono fun U (hU : (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i))) =>
                le_of_lt hU)
    _ ≤ ∑ _i : Fin 6, Real.exp (-(1 / 8 : ℝ) * β * (1 / 12 : ℝ)) :=
          Finset.sum_le_sum fun i _ => hsingle (incPlaq i)
    _ = 6 * Real.exp (-(1 / 96 : ℝ) * β) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          congr 2
          ring

end

end MathIR.YM.SU2PeriodicTorus4DReflectionPositivity

#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.measurePreserving_inv_canonicalHaarSU2
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.halfTr_plaqHolonomy_reflConfig
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.wilsonBoltzmann_siteRefl_factor
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.measurePreserving_reconstructConfig
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.periodicTorus4D_axis_rp_cauchy_schwarz
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.sum_cubePlaqs_le_four_mul
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.physicalCubeExpect_is4DReflectionPositive
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.wilsonMeasure_disseminated_cubeAnyDefect_le
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.su2_4d_periodic_torus_unconditional_weak_coupling_suppression
#print axioms MathIR.YM.SU2PeriodicTorus4DReflectionPositivity.su2_4d_periodic_torus_unconditional_staple_cancellation_suppression
