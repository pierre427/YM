/-
  MathIR/YM/SU2ProductHaarThermodynamicAndLoopEqBridge.lean
  ---------------------------------------------------------
  Haar-Uniqueness Unification Across the 4D `SU(2)` Wilson Corpus and Direct
  Discharge of Base-Measure / Haar-Invariance Hypotheses in Thermodynamic Limit,
  Free-Energy Positivity, Chessboard Large-Field Suppression, and Makeenko–Migdal
  Loop Equations (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A, B, C, D):
  Unifies the corpus's `SU(2)` Haar constructions onto the authoritative
  `SU2ProductHaarWilsonMeasure.SU2Haar.su2Haar` and `prodHaar L`, and directly
  discharges open base-measure, Weyl-volume, and Haar-invariance hypotheses across
  four downstream modules:
  1. **Section 1 — Haar Uniqueness Identification Across Modules:**
     - `su2HaarOnSU2_eq_su2Haar`: proves propositionally that
       `SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 = SU2Haar.su2Haar` via
       `SU2Haar.eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant`, hence
       `SU2ProductHaarWilsonAreaLaw.prodHaar L su2HaarOnSU2 = SU2Haar.prodHaar L`.
     - `map_halfTr_su2Haar_eq_weylSemicircle` & `integral_halfTr_su2Haar_eq_semicircle`:
       transports the exact Weyl semicircle pushforward `(2/π) √(1 - x²) dx` onto
       `SU2Haar.su2Haar`.
     - `map_su2ToPhysicalSU2_su2Haar_eq_canonicalHaarSU2`: identifies the pushforward
       of `SU2Haar.su2Haar` along the explicit group isomorphism `su2ToPhysicalSU2` with
       `SU2PhysicalWilson.canonicalHaarSU2`, and discharges the zero-mean hypothesis
       `∫ U, totalPlaq L U ∂(prodHaarMeasure L.E canonicalHaarSU2) = 0` in
       `SU2WilsonFreeEnergyAndLargeFieldBridge` for every simple lattice `L`, yielding
       unconditional `0 ≤ ⟨totalPlaq L⟩`, `0 ≤ log Z_{β,L}`, and `1 ≤ Z_{β,L}` for `β ≥ 0`.
  2. **Section 2 — Unconditional `SU2Haar.prodHaar` Thermodynamic Limit, Pressure
     Convexity, Infinite-Volume Elitzur & Mass-Gap Persistence:**
     - Transfers multi-loop `[-1, 1]` bounds, two-sided pressure bounds
       `-|β| ≤ wilsonPressure (SU2Haar.prodHaar L) β P ≤ |β|`, midpoint convexity,
       all-`β` pressure subsequences, infinite-volume Elitzur's theorem, infinite-volume
       OS reflection positivity into `OSHilbert`, and finite-to-infinite-volume mass-gap
       persistence directly onto `SU2Haar.prodHaar`.
  3. **Section 3 — Unconditional Product-Haar Chessboard Large-Field Suppression:**
     - Constructs the product Haar measure `prodHaarTorus m hm` on
       `PhysicalWilsonMeasureAndDeg6SOS.WilsonConfig (torus4DEven m hm)` as the product
       of the pushforward `su2HaarHQuat` of `SU2Haar.su2Haar`.
     - Discharges all four measure-theoretic and Weyl-volume hypotheses (`hZ_int`,
       `hB_meas`, `hB_vol`, `hLF_int`) of
       `WilsonChessboardLargeFieldSuppression.wilson_chessboard_large_field_suppression_optimized`,
       proving the exact single-link small-ball volume lower bound
       `ε³ / 16 ≤ (su2HaarHQuat {u | su2DistOne u ≤ ε}).toReal` from the Weyl semicircle
       pushforward and `weyl_small_ball_vol_lower_bound`.
  4. **Section 4 — Unconditional Product-Haar Finite-Shift, Schwinger–Dyson &
     Makeenko–Migdal Loop Equations:**
     - Proves `MeasurePreserving (leftShiftLink l g) (SU2Haar.prodHaar L) (SU2Haar.prodHaar L)`
       and `Measure.map (leftShiftLink l g) (SU2Haar.prodHaar L) = SU2Haar.prodHaar L`
       for every `l : L` and `g : SU2` (and similarly for right shifts).
     - Proves the exact product-Haar finite-shift invariance identity and discharges all
       arbitrary `μ₀` and `hinv` hypotheses in `wilson_schwinger_dyson_gen_eq`,
       `wilson_makeenko_migdal_loop_eq`, `wilson_makeenko_migdal_path_eq`,
       `wilson_plaquette_expect_abs_le`, and `wilson_makeenko_migdal_area_law`.

  `what_it_does_not_establish`:
  - Does not discharge the 4D periodic reflection-positivity hypothesis `hRP` in
    `WilsonChessboardLargeFieldSuppression` or the volume-uniform finite-volume
    exponential clustering hypothesis `hLatDecay` in `WilsonThermodynamicLimitAndGapPersistence`.
  - Does not establish the continuum limit or mass gap of 4D `SU(2)` Yang–Mills
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.SU2ProductHaarWilsonAreaLawBridge
import MathIR.YM.WilsonThermodynamicLimitAndGapPersistenceBridge
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.WilsonMakeenkoMigdalLoopEquationBridge
import MathIR.YM.WilsonChessboardLargeFieldSuppression

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology Set

namespace MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq

-- ============================================================================
-- Section 1: Haar Uniqueness Identification Across Modules
-- ============================================================================

section HaarUniqueness

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure

/-- `SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2` is left-translation invariant as a
    `Measure.IsMulLeftInvariant` instance for `SU2Haar.instGroupSU2`. -/
instance isMulLeftInvariant_su2HaarOnSU2 :
    Measure.IsMulLeftInvariant SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 :=
  ⟨fun g => SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2_mul_left_invariant g⟩

/-- **Haar Uniqueness Identification (`SU2ProductHaarWilsonAreaLaw` = `SU2ProductHaarWilsonMeasure`):**
    The transported matrix Haar measure `su2HaarOnSU2` is propositionally identical to
    the authoritative `SU2Haar.su2Haar`. -/
theorem su2HaarOnSU2_eq_su2Haar :
    SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 = SU2Haar.su2Haar :=
  SU2Haar.eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant
    SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2

/-- **Product-Haar Uniqueness Identification:**
    For every finite link type `L`, `SU2ProductHaarWilsonAreaLaw.prodHaar L su2HaarOnSU2`
    is propositionally identical to `SU2Haar.prodHaar L`. -/
theorem prodHaar_su2HaarOnSU2_eq_prodHaar (L : Type*) [Fintype L] :
    SU2ProductHaarWilsonAreaLaw.prodHaar L SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2 =
      SU2Haar.prodHaar L := by
  rw [su2HaarOnSU2_eq_su2Haar]
  rfl

/-- **Exact Weyl Semicircle Pushforward Directly on `SU2Haar.su2Haar`:**
    `Measure.map SU2.halfTr SU2Haar.su2Haar = weylSemicircleMeasure`. -/
theorem map_halfTr_su2Haar_eq_weylSemicircle :
    Measure.map SU2.halfTr SU2Haar.su2Haar =
      SU2HaarWeylPushforward.weylSemicircleMeasure := by
  rw [← su2HaarOnSU2_eq_su2Haar]
  exact SU2ProductHaarWilsonAreaLaw.map_halfTr_su2HaarOnSU2

/-- **Exact Weyl Semicircle Integration Formula Directly on `SU2Haar.su2Haar`:** -/
theorem integral_halfTr_su2Haar_eq_semicircle {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u, f (SU2.halfTr u) ∂SU2Haar.su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) := by
  rw [← su2HaarOnSU2_eq_su2Haar]
  exact SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2_integral_halfTr_eq_semicircle hf

-- Bridge from `SU2WilsonMeasureAndGauge.SU2` to `SU2PhysicalWilson.SU2`

/-- Explicit group isomorphism `SU2WilsonMeasureAndGauge.SU2 → SU2PhysicalWilson.SU2`
    preserving `halfTr` (`a0 ↦ re`, `(a1, a2, a3) ↦ (-a1, -a2, -a3)` to align Hamilton
    quaternion multiplication conventions). -/
def su2ToPhysicalSU2 (u : SU2) : SU2PhysicalWilson.SU2 :=
  ⟨⟨u.a0, -u.a1, -u.a2, -u.a3⟩, by
    rw [Quaternion.normSq_def']
    nlinarith [u.norm_sq]⟩

/-- Inverse isomorphism `SU2PhysicalWilson.SU2 → SU2WilsonMeasureAndGauge.SU2`. -/
def physicalSU2ToSU2 (u : SU2PhysicalWilson.SU2) : SU2 :=
  ⟨u.val.re, -u.val.imI, -u.val.imJ, -u.val.imK, by
    have h := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    nlinarith⟩

lemma su2ToPhysicalSU2_left_inv (u : SU2) : physicalSU2ToSU2 (su2ToPhysicalSU2 u) = u := by
  ext <;> simp [su2ToPhysicalSU2, physicalSU2ToSU2]

lemma su2ToPhysicalSU2_right_inv (u : SU2PhysicalWilson.SU2) :
    su2ToPhysicalSU2 (physicalSU2ToSU2 u) = u := by
  apply SU2PhysicalWilson.SU2.ext
  ext <;> simp [su2ToPhysicalSU2, physicalSU2ToSU2]

lemma su2ToPhysicalSU2_mul (u v : SU2) :
    su2ToPhysicalSU2 (u * v) = su2ToPhysicalSU2 u * su2ToPhysicalSU2 v := by
  apply SU2PhysicalWilson.SU2.ext
  ext <;> simp [su2ToPhysicalSU2, SU2Haar.mul_def, SU2.mul] <;> ring

lemma continuous_su2ToPhysicalSU2 : Continuous su2ToPhysicalSU2 := by
  rw [continuous_induced_rng]
  have hlin : (SU2PhysicalWilson.SU2.val ∘ su2ToPhysicalSU2) =
      fun u : SU2 => Quaternion.linearIsometryEquivTuple.symm
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![u.a0, -u.a1, -u.a2, -u.a3]) := by
    funext u
    ext <;> rfl
  rw [hlin]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact SU2Haar.continuous_a0
  · exact SU2Haar.continuous_a1.neg
  · exact SU2Haar.continuous_a2.neg
  · exact SU2Haar.continuous_a3.neg

/-- **Haar Uniqueness Identification (`SU2PhysicalWilson.canonicalHaarSU2` = pushforward of `SU2Haar.su2Haar`):** -/
theorem map_su2ToPhysicalSU2_su2Haar_eq_canonicalHaarSU2 :
    Measure.map su2ToPhysicalSU2 SU2Haar.su2Haar = SU2PhysicalWilson.canonicalHaarSU2 := by
  let ν : Measure SU2PhysicalWilson.SU2 := Measure.map su2ToPhysicalSU2 SU2Haar.su2Haar
  have hmeas : Measurable su2ToPhysicalSU2 := continuous_su2ToPhysicalSU2.measurable
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro g
    have hml : Measurable (fun x : SU2PhysicalWilson.SU2 => g * x) :=
      (continuous_const_mul g).measurable
    change Measure.map (fun x => g * x) (Measure.map su2ToPhysicalSU2 SU2Haar.su2Haar) =
      Measure.map su2ToPhysicalSU2 SU2Haar.su2Haar
    rw [Measure.map_map hml hmeas]
    have hcomp : (fun x => g * x) ∘ su2ToPhysicalSU2 =
        su2ToPhysicalSU2 ∘ (fun u : SU2 => physicalSU2ToSU2 g * u) := by
      funext u
      simp only [Function.comp_apply]
      rw [su2ToPhysicalSU2_mul, su2ToPhysicalSU2_right_inv]
    rw [hcomp, ← Measure.map_map hmeas (continuous_const_mul (physicalSU2ToSU2 g)).measurable,
      map_mul_left_eq_self SU2Haar.su2Haar (physicalSU2ToSU2 g)]
  exact ((Measure.haarMeasure_eq_iff SU2PhysicalWilson.su2PositiveCompactUniv ν).mpr
    (by simp [SU2PhysicalWilson.su2PositiveCompactUniv])).symm

-- Discharge `hmean0` in `SU2WilsonFreeEnergyAndLargeFieldBridge` directly on `canonicalHaarSU2`

/-- A plaquette `p` in `SU2PhysicalWilson.FiniteLattice` traverses link `e₀` with multiplicity one. -/
def PhysPlaqContainsOnce (L : SU2PhysicalWilson.FiniteLattice) (e₀ : Fin L.E) (p : Fin L.P) : Prop :=
  (L.plaqEdges p 0 = e₀ ∧ L.plaqEdges p 1 ≠ e₀ ∧ L.plaqEdges p 2 ≠ e₀ ∧ L.plaqEdges p 3 ≠ e₀) ∨
  (L.plaqEdges p 0 ≠ e₀ ∧ L.plaqEdges p 1 = e₀ ∧ L.plaqEdges p 2 ≠ e₀ ∧ L.plaqEdges p 3 ≠ e₀) ∨
  (L.plaqEdges p 0 ≠ e₀ ∧ L.plaqEdges p 1 ≠ e₀ ∧ L.plaqEdges p 2 = e₀ ∧ L.plaqEdges p 3 ≠ e₀) ∨
  (L.plaqEdges p 0 ≠ e₀ ∧ L.plaqEdges p 1 ≠ e₀ ∧ L.plaqEdges p 2 ≠ e₀ ∧ L.plaqEdges p 3 = e₀)

private noncomputable def physFlipLink {E : ℕ} (e₀ : Fin E) (U : SU2PhysicalWilson.GaugeConfig E) :
    SU2PhysicalWilson.GaugeConfig E :=
  fun e => if e = e₀ then SU2PhysicalWilson.SU2.negOne * U e else U e

private lemma physFlipLink_involutive {E : ℕ} (e₀ : Fin E) :
    Function.Involutive (physFlipLink e₀) := by
  intro U; funext e; unfold physFlipLink
  by_cases h : e = e₀
  · simp [h, ← mul_assoc, SU2PhysicalWilson.SU2.negOne_mul_negOne]
  · simp [h]

private noncomputable def physFlipLinkEquiv {E : ℕ} (e₀ : Fin E) :
    SU2PhysicalWilson.GaugeConfig E ≃ᵐ SU2PhysicalWilson.GaugeConfig E where
  toFun := physFlipLink e₀
  invFun := physFlipLink e₀
  left_inv := physFlipLink_involutive e₀
  right_inv := physFlipLink_involutive e₀
  measurable_toFun := measurable_pi_lambda _ fun e => by
    change Measurable (fun U : SU2PhysicalWilson.GaugeConfig E =>
      if e = e₀ then SU2PhysicalWilson.SU2.negOne * U e else U e)
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte]
      exact (continuous_const_mul SU2PhysicalWilson.SU2.negOne).measurable.comp (measurable_pi_apply e₀)
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e
  measurable_invFun := measurable_pi_lambda _ fun e => by
    change Measurable (fun U : SU2PhysicalWilson.GaugeConfig E =>
      if e = e₀ then SU2PhysicalWilson.SU2.negOne * U e else U e)
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte]
      exact (continuous_const_mul SU2PhysicalWilson.SU2.negOne).measurable.comp (measurable_pi_apply e₀)
    · simp only [h, ↓reduceIte]
      exact measurable_pi_apply e

private lemma measurePreserving_physFlipLink {E : ℕ} (e₀ : Fin E) :
    MeasurePreserving (physFlipLink e₀)
      (SU2PhysicalWilson.prodHaarMeasure E SU2PhysicalWilson.canonicalHaarSU2)
      (SU2PhysicalWilson.prodHaarMeasure E SU2PhysicalWilson.canonicalHaarSU2) := by
  unfold SU2PhysicalWilson.prodHaarMeasure physFlipLink
  refine MeasureTheory.measurePreserving_pi
    (fun _ : Fin E => SU2PhysicalWilson.canonicalHaarSU2)
    (fun _ : Fin E => SU2PhysicalWilson.canonicalHaarSU2)
    (f := fun e u => if e = e₀ then SU2PhysicalWilson.SU2.negOne * u else u) fun e => ?_
  by_cases h : e = e₀
  · simp only [h, ↓reduceIte]
    exact MeasureTheory.measurePreserving_mul_left SU2PhysicalWilson.canonicalHaarSU2
      SU2PhysicalWilson.SU2.negOne
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id _

private lemma orientedLink_physFlip_eq {E : ℕ} (e₀ : Fin E)
    (U : SU2PhysicalWilson.GaugeConfig E) (s : Bool) :
    SU2PhysicalWilson.orientedLink (physFlipLink e₀ U) e₀ s =
      SU2PhysicalWilson.SU2.negOne * SU2PhysicalWilson.orientedLink U e₀ s := by
  cases s
  · simp [SU2PhysicalWilson.orientedLink, physFlipLink, mul_inv_rev,
      SU2PhysicalWilson.SU2.negOne_inv, SU2PhysicalWilson.SU2.negOne_mul_comm]
  · simp [SU2PhysicalWilson.orientedLink, physFlipLink]

private lemma orientedLink_physFlip_ne {E : ℕ} (e₀ e : Fin E) (hne : e ≠ e₀)
    (U : SU2PhysicalWilson.GaugeConfig E) (s : Bool) :
    SU2PhysicalWilson.orientedLink (physFlipLink e₀ U) e s =
      SU2PhysicalWilson.orientedLink U e s := by
  cases s <;> simp [SU2PhysicalWilson.orientedLink, physFlipLink, hne]

private lemma halfTr_plaqHolonomy_physFlip (L : SU2PhysicalWilson.FiniteLattice)
    (e₀ : Fin L.E) (U : SU2PhysicalWilson.GaugeConfig L.E) (p : Fin L.P)
    (honce : PhysPlaqContainsOnce L e₀ p) :
    SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L (physFlipLink e₀ U) p) =
      -SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p) := by
  unfold SU2PhysicalWilson.plaqHolonomy
  have hcomm := SU2PhysicalWilson.SU2.negOne_mul_comm
  rcases honce with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · rw [h0, orientedLink_physFlip_eq, orientedLink_physFlip_ne e₀ _ h1,
      orientedLink_physFlip_ne e₀ _ h2, orientedLink_physFlip_ne e₀ _ h3]
    simp only [mul_assoc, SU2PhysicalWilson.halfTr_negOne_mul]
  · rw [h1, orientedLink_physFlip_ne e₀ _ h0, orientedLink_physFlip_eq,
      orientedLink_physFlip_ne e₀ _ h2, orientedLink_physFlip_ne e₀ _ h3]
    set a0 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0)
    set a1 := SU2PhysicalWilson.orientedLink U e₀ (L.plaqSigns p 1)
    set a2 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2)
    set a3 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)
    have hpull : a0 * (SU2PhysicalWilson.SU2.negOne * a1) * a2 * a3 =
        SU2PhysicalWilson.SU2.negOne * (a0 * a1 * a2 * a3) := by
      rw [← mul_assoc a0, ← hcomm a0]; simp only [mul_assoc]
    rw [hpull, SU2PhysicalWilson.halfTr_negOne_mul]
  · rw [h2, orientedLink_physFlip_ne e₀ _ h0, orientedLink_physFlip_ne e₀ _ h1,
      orientedLink_physFlip_eq, orientedLink_physFlip_ne e₀ _ h3]
    set a0 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0)
    set a1 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)
    set a2 := SU2PhysicalWilson.orientedLink U e₀ (L.plaqSigns p 2)
    set a3 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)
    have hpull : a0 * a1 * (SU2PhysicalWilson.SU2.negOne * a2) * a3 =
        SU2PhysicalWilson.SU2.negOne * (a0 * a1 * a2 * a3) := by
      rw [← mul_assoc (a0 * a1), ← hcomm (a0 * a1)]; simp only [mul_assoc]
    rw [hpull, SU2PhysicalWilson.halfTr_negOne_mul]
  · rw [h3, orientedLink_physFlip_ne e₀ _ h0, orientedLink_physFlip_ne e₀ _ h1,
      orientedLink_physFlip_ne e₀ _ h2, orientedLink_physFlip_eq]
    set a0 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0)
    set a1 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)
    set a2 := SU2PhysicalWilson.orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2)
    set a3 := SU2PhysicalWilson.orientedLink U e₀ (L.plaqSigns p 3)
    have hpull : a0 * a1 * a2 * (SU2PhysicalWilson.SU2.negOne * a3) =
        SU2PhysicalWilson.SU2.negOne * (a0 * a1 * a2 * a3) := by
      rw [← mul_assoc (a0 * a1 * a2), ← hcomm (a0 * a1 * a2), mul_assoc]
    rw [hpull, SU2PhysicalWilson.halfTr_negOne_mul]

/-- **Unconditional Zero-Mean Total Plaquette Under `prodHaarMeasure L.E canonicalHaarSU2`:**
    Discharges the abstract `hmean0` hypothesis of `SU2WilsonFreeEnergyAndLargeFieldBridge`
    whenever every plaquette in `L` traverses at least one link with multiplicity one. -/
theorem integral_totalPlaq_canonicalHaar_eq_zero (L : SU2PhysicalWilson.FiniteLattice)
    (hsimple : ∀ p : Fin L.P, ∃ e₀ : Fin L.E, PhysPlaqContainsOnce L e₀ p) :
    ∫ U, SU2WilsonFreeEnergy.totalPlaq L U
      ∂(SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) = 0 := by
  unfold SU2WilsonFreeEnergy.totalPlaq
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin L.P)),
      Integrable (fun U => SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p))
        (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) := fun p _ => by
    refine Integrable.of_bound
      (SU2PhysicalWilson.continuous_halfTr.comp
        (SU2PhysicalWilson.continuous_plaqHolonomy L p)).measurable.aestronglyMeasurable
      1 (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (SU2PhysicalWilson.halfTr_mem_Icc _)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun p _ => ?_
  rcases hsimple p with ⟨e₀, honce⟩
  have h1 :
      ∫ U, SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L (physFlipLink e₀ U) p)
        ∂(SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) =
      ∫ U, SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)
        ∂(SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) :=
    (measurePreserving_physFlipLink e₀).integral_comp
      (physFlipLinkEquiv e₀).measurableEmbedding
      (fun U => SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p))
  have h2 :
      ∫ U, SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L (physFlipLink e₀ U) p)
        ∂(SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) =
      -(∫ U, SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)
        ∂(SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)) := by
    simp_rw [halfTr_plaqHolonomy_physFlip L e₀ _ p honce]
    exact integral_neg _
  linarith

/-- **Unconditional Nonnegativity of Physical Average Plaquette (`β ≥ 0`) on Canonical Product Haar:** -/
theorem wilson_expect_totalPlaq_nonneg_canonical {β : ℝ} (hβ : 0 ≤ β)
    (L : SU2PhysicalWilson.FiniteLattice)
    (hsimple : ∀ p : Fin L.P, ∃ e₀ : Fin L.E, PhysPlaqContainsOnce L e₀ p) :
    0 ≤ SU2PhysicalWilson.wilsonExpect β L
      (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)
      (SU2WilsonFreeEnergy.totalPlaq L) :=
  SU2WilsonFreeEnergy.wilson_expect_totalPlaq_nonneg_of_nonneg hβ L
    (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)
    (integral_totalPlaq_canonicalHaar_eq_zero L hsimple)

/-- **Unconditional Free-Energy Lower Bound `0 ≤ log Z_{β,L}` (`β ≥ 0`) on Canonical Product Haar:** -/
theorem wilson_logZ_ge_zero_canonical {β : ℝ} (hβ : 0 ≤ β)
    (L : SU2PhysicalWilson.FiniteLattice)
    (hsimple : ∀ p : Fin L.P, ∃ e₀ : Fin L.E, PhysPlaqContainsOnce L e₀ p) :
    0 ≤ Real.log (SU2PhysicalWilson.wilsonZ β L
      (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)) :=
  SU2WilsonFreeEnergy.wilson_logZ_ge_zero_of_nonneg hβ L
    (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)
    (integral_totalPlaq_canonicalHaar_eq_zero L hsimple)

/-- **Unconditional Partition Function Lower Bound `1 ≤ Z_{β,L}` (`β ≥ 0`) on Canonical Product Haar:** -/
theorem one_le_wilsonZ_canonical {β : ℝ} (hβ : 0 ≤ β)
    (L : SU2PhysicalWilson.FiniteLattice)
    (hsimple : ∀ p : Fin L.P, ∃ e₀ : Fin L.E, PhysPlaqContainsOnce L e₀ p) :
    1 ≤ SU2PhysicalWilson.wilsonZ β L
      (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2) :=
  SU2WilsonFreeEnergy.one_le_wilsonZ_of_nonneg hβ L
    (SU2PhysicalWilson.prodHaarMeasure L.E SU2PhysicalWilson.canonicalHaarSU2)
    (integral_totalPlaq_canonicalHaar_eq_zero L hsimple)

end HaarUniqueness

-- ============================================================================
-- Section 2: Unconditional `SU2Haar.prodHaar` Thermodynamic Limit, Pressure
--            Convexity, Infinite-Volume Elitzur & Mass-Gap Persistence
-- ============================================================================

section ProdHaarThermodynamicLimit

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.WilsonThermodynamicLimitAndGapPersistence
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.OSHilbertCompletion

/-- Volume- and coupling-uniform `[-1, 1]` multi-loop bound directly on `SU2Haar.prodHaar L`. -/
theorem abs_wilsonExpect_multiLoopObs_prodHaar_le_one {V L : Type*} [Fintype L]
    {src dst : L → V} (β : ℝ) (P : Finset (Plaq src dst))
    (loops : Finset (List (OrientedLink src dst))) :
    |wilsonExpect (SU2Haar.prodHaar L) β P (fun U => multiLoopObs U loops)| ≤ 1 := by
  rw [← prodHaar_su2HaarOnSU2_eq_prodHaar L]
  exact abs_wilsonExpect_multiLoopObs_su2Haar_le_one β P loops

/-- Exact two-sided all-`β` pressure bounds `-|β| ≤ wilsonPressure (SU2Haar.prodHaar L) β P ≤ |β|`. -/
theorem wilsonPressure_prodHaar_bounds {V L : Type*} [Fintype L]
    {src dst : L → V} (β : ℝ) (P : Finset (Plaq src dst)) (hP : P.Nonempty) :
    -|β| ≤ wilsonPressure (SU2Haar.prodHaar L) β P ∧
      wilsonPressure (SU2Haar.prodHaar L) β P ≤ |β| := by
  rw [← prodHaar_su2HaarOnSU2_eq_prodHaar L]
  exact wilsonPressure_su2Haar_bounds β P hP

/-- Exact all-`β` midpoint convexity of `wilsonPressure (SU2Haar.prodHaar L) β P`. -/
theorem wilsonPressure_prodHaar_midpoint_le {V L : Type*} [Fintype L]
    {src dst : L → V} (β₁ β₂ : ℝ) (P : Finset (Plaq src dst)) :
    wilsonPressure (SU2Haar.prodHaar L) ((β₁ + β₂) / 2) P ≤
      (wilsonPressure (SU2Haar.prodHaar L) β₁ P +
        wilsonPressure (SU2Haar.prodHaar L) β₂ P) / 2 := by
  rw [← prodHaar_su2HaarOnSU2_eq_prodHaar L]
  exact wilsonPressure_su2Haar_midpoint_le β₁ β₂ P

/-- Identification of `finiteVolWilsonExpect` with `wilsonExpect (SU2Haar.prodHaar _)`. -/
theorem finiteVolWilsonExpect_eq_prodHaar
    (lat : SU2WilsonMeasureAndGauge.FiniteLattice) (β : ℝ) (f : (lat.L → SU2) → ℝ) :
    finiteVolWilsonExpect lat β f =
      @wilsonExpect lat.V lat.L lat.src lat.dst
        (@SU2Haar.prodHaar lat.L lat.fintypeL) β lat.plaqs f := by
  unfold finiteVolWilsonExpect
  letI := lat.fintypeL
  rw [prodHaar_su2HaarOnSU2_eq_prodHaar lat.L]

/-- Identification of `finiteVolWilsonPressure` with `wilsonPressure (SU2Haar.prodHaar _)`. -/
theorem finiteVolWilsonPressure_eq_prodHaar
    (lat : SU2WilsonMeasureAndGauge.FiniteLattice) (β : ℝ) :
    finiteVolWilsonPressure lat β =
      @wilsonPressure lat.V lat.L lat.src lat.dst
        (@SU2Haar.prodHaar lat.L lat.fintypeL) β lat.plaqs := by
  unfold finiteVolWilsonPressure
  letI := lat.fintypeL
  rw [prodHaar_su2HaarOnSU2_eq_prodHaar lat.L]

/-- **All-Coupling (`β : ℝ`) `SU2Haar.prodHaar` Thermodynamic Limit, Infinite-Volume Elitzur,
    `OSHilbert` Reflection Positivity, and Mass-Gap Persistence:**
    States and proves the full thermodynamic limit package directly on the authoritative
    product-Haar measure `SU2Haar.prodHaar`. -/
theorem wilson_prodHaar_all_beta_thermodynamic_limit_with_os_hilbert_and_gap
    {ι : Type*} [Countable ι] (pair : ι → ι → ι)
    (lat : ℕ → SU2WilsonMeasureAndGauge.FiniteLattice)
    (obs : ι → (∀ n : ℕ, ((lat n).L → SU2) → ℝ))
    (hMeas : ∀ i n, Measurable (obs i n))
    (hBound : ∀ i n U, |obs i n U| ≤ 1)
    (β : ℝ)
    (hLatSymm : ∀ n i j,
      @wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
        (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs (pair i j) n) =
      @wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
        (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs (pair j i) n))
    (hLatRP : ∀ n (s : Finset ι) (c : ι → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        @wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
          (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs (pair i j) n))
    (i_1 : ι) {N₁ : ℕ} (hOne : ∀ n, N₁ ≤ n → ∀ U, obs i_1 n U = 1)
    (i_open : ι) {N_open : ℕ}
    (hOpen : ∀ n, N_open ≤ n →
      ∃ (x y : (lat n).V) (γ : List (OrientedLink (lat n).src (lat n).dst)),
        x ≠ y ∧ SU2ProductHaarWilsonAreaLaw.IsPath x y γ ∧
        ∀ U, obs i_open n U = SU2.halfTr (SU2ProductHaarWilsonAreaLaw.pathHolonomy U γ))
    (iFG : ℝ → ι) (iF iG : ι) {C m : ℝ} (hm : 0 < m)
    (hLatDecay : ∀ t : ℝ, 0 ≤ t → ∃ N_t : ℕ, ∀ n, N_t ≤ n →
      |@wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
          (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs (iFG t) n) -
        @wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
          (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs iF n) *
        @wilsonExpect (lat n).V (lat n).L (lat n).src (lat n).dst
          (@SU2Haar.prodHaar (lat n).L (lat n).fintypeL) β (lat n).plaqs (obs iG n)| ≤
        C * Real.exp (-m * t)) :
    ∃ (φ : ℕ → ℕ) (ω_β : ι → ℝ)
      (hSymm : ∀ i j, ω_β (pair i j) = ω_β (pair j i))
      (hRP : ∀ (s : Finset ι) (c : ι → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ω_β (pair i j)),
      StrictMono φ ∧
      (∀ i, |ω_β i| ≤ 1) ∧
      (∀ i, Tendsto (fun k =>
        @wilsonExpect (lat (φ k)).V (lat (φ k)).L (lat (φ k)).src (lat (φ k)).dst
          (@SU2Haar.prodHaar (lat (φ k)).L (lat (φ k)).fintypeL) β (lat (φ k)).plaqs
          (obs i (φ k)))
        atTop (nhds (ω_β i))) ∧
      ω_β i_1 = 1 ∧
      ω_β i_open = 0 ∧
      (∀ i j,
        let F := continuumOSForm pair ω_β hSymm hRP
        ⟪osToHilbert F (osMk F (Finsupp.single i 1)),
          osToHilbert F (osMk F (Finsupp.single j 1))⟫ = ω_β (pair i j)) ∧
      (0 < m ∧ ∀ t : ℝ, 0 ≤ t →
        |ω_β (iFG t) - ω_β iF * ω_β iG| ≤ C * Real.exp (-m * t)) := by
  simp_rw [← finiteVolWilsonExpect_eq_prodHaar] at hLatSymm hLatRP hLatDecay ⊢
  exact wilson_all_beta_thermodynamic_limit_with_os_hilbert_and_gap pair lat obs hMeas hBound β
    hLatSymm hLatRP i_1 hOne i_open hOpen iFG iF iG hm hLatDecay

/-- All-`β` pressure subsequence extraction directly on `SU2Haar.prodHaar`. -/
theorem wilson_prodHaar_all_beta_pressure_subsequence_exists
    (lat : ℕ → SU2WilsonMeasureAndGauge.FiniteLattice)
    (hNonempty : ∀ n, (lat n).plaqs.Nonempty) (β : ℝ) :
    ∃ (φ : ℕ → ℕ) (p_β : ℝ),
      StrictMono φ ∧
      (-|β| ≤ p_β ∧ p_β ≤ |β|) ∧
      Tendsto (fun k =>
        @wilsonPressure (lat (φ k)).V (lat (φ k)).L (lat (φ k)).src (lat (φ k)).dst
          (@SU2Haar.prodHaar (lat (φ k)).L (lat (φ k)).fintypeL) β (lat (φ k)).plaqs)
        atTop (nhds p_β) := by
  simp_rw [← finiteVolWilsonPressure_eq_prodHaar]
  exact wilson_all_beta_pressure_subsequence_exists lat hNonempty β

/-- Midpoint convexity of any infinite-volume pressure limit directly on `SU2Haar.prodHaar`. -/
theorem infinite_vol_pressure_prodHaar_midpoint_convex
    (lat : ℕ → SU2WilsonMeasureAndGauge.FiniteLattice) (β₁ β₂ : ℝ)
    {φ : ℕ → ℕ} {p₁ p₂ p_mid : ℝ}
    (h1 : Tendsto (fun k =>
      @wilsonPressure (lat (φ k)).V (lat (φ k)).L (lat (φ k)).src (lat (φ k)).dst
        (@SU2Haar.prodHaar (lat (φ k)).L (lat (φ k)).fintypeL) β₁ (lat (φ k)).plaqs)
      atTop (nhds p₁))
    (h2 : Tendsto (fun k =>
      @wilsonPressure (lat (φ k)).V (lat (φ k)).L (lat (φ k)).src (lat (φ k)).dst
        (@SU2Haar.prodHaar (lat (φ k)).L (lat (φ k)).fintypeL) β₂ (lat (φ k)).plaqs)
      atTop (nhds p₂))
    (hm : Tendsto (fun k =>
      @wilsonPressure (lat (φ k)).V (lat (φ k)).L (lat (φ k)).src (lat (φ k)).dst
        (@SU2Haar.prodHaar (lat (φ k)).L (lat (φ k)).fintypeL) ((β₁ + β₂) / 2) (lat (φ k)).plaqs)
      atTop (nhds p_mid)) :
    p_mid ≤ (p₁ + p₂) / 2 := by
  simp_rw [← finiteVolWilsonPressure_eq_prodHaar] at h1 h2 hm
  exact infinite_vol_pressure_midpoint_convex lat β₁ β₂ h1 h2 hm

end ProdHaarThermodynamicLimit

-- ============================================================================
-- Section 3: Unconditional Product-Haar Chessboard Large-Field Suppression
-- ============================================================================

section ProdHaarChessboardSuppression

open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS
open MathIR.YM.WilsonChessboardLargeFieldSuppression

/-- Group isomorphism `SU2WilsonMeasureAndGauge.SU2 → PhysicalWilsonMeasureAndDeg6SOS.SU2`
    preserving the scalar coordinate `q0 = a0`. -/
def su2ToHQuatSU2 (u : SU2WilsonMeasureAndGauge.SU2) : PhysicalWilsonMeasureAndDeg6SOS.SU2 :=
  ⟨⟨u.a0, -u.a1, -u.a2, -u.a3⟩, by
    unfold HQuat.normSq HQuat.dot
    dsimp only
    nlinarith [u.norm_sq]⟩

/-- Inverse isomorphism `PhysicalWilsonMeasureAndDeg6SOS.SU2 → SU2WilsonMeasureAndGauge.SU2`. -/
def hquatSU2ToSU2 (u : PhysicalWilsonMeasureAndDeg6SOS.SU2) : SU2WilsonMeasureAndGauge.SU2 :=
  ⟨u.val.q0, -u.val.q1, -u.val.q2, -u.val.q3, by
    have h := u.unit
    unfold HQuat.normSq HQuat.dot at h
    nlinarith⟩

lemma su2ToHQuatSU2_left_inv (u : SU2WilsonMeasureAndGauge.SU2) :
    hquatSU2ToSU2 (su2ToHQuatSU2 u) = u := by
  ext <;> simp [su2ToHQuatSU2, hquatSU2ToSU2]

lemma su2ToHQuatSU2_right_inv (u : PhysicalWilsonMeasureAndDeg6SOS.SU2) :
    su2ToHQuatSU2 (hquatSU2ToSU2 u) = u := by
  apply PhysicalWilsonMeasureAndDeg6SOS.SU2.ext
  ext <;> simp [su2ToHQuatSU2, hquatSU2ToSU2]

/-- Borel measurable space on `PhysicalWilsonMeasureAndDeg6SOS.SU2` induced by `hquatSU2ToSU2`. -/
local instance instMeasurableSpaceHQuatSU2 :
    MeasurableSpace PhysicalWilsonMeasureAndDeg6SOS.SU2 :=
  MeasurableSpace.comap hquatSU2ToSU2 inferInstance

/-- Product measurable space on `WilsonConfig Λ`. -/
local instance instMeasurableSpaceWilsonConfig (Λ : PhysicalWilsonMeasureAndDeg6SOS.FiniteLattice) :
    MeasurableSpace (WilsonConfig Λ) :=
  @MeasurableSpace.pi Λ.Link (fun _ => PhysicalWilsonMeasureAndDeg6SOS.SU2)
    (fun _ => instMeasurableSpaceHQuatSU2)

private lemma measurable_hquatSU2ToSU2 : Measurable hquatSU2ToSU2 :=
  comap_measurable hquatSU2ToSU2

private lemma measurable_su2ToHQuatSU2 : Measurable su2ToHQuatSU2 := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap su2ToHQuatSU2 (MeasurableSpace.comap hquatSU2ToSU2 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  have hid : hquatSU2ToSU2 ∘ su2ToHQuatSU2 = id := funext su2ToHQuatSU2_left_inv
  rw [hid, MeasurableSpace.comap_id]

private lemma measurable_hquat_q0 :
    Measurable (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u.val.q0) := by
  have h : (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u.val.q0) =
      SU2WilsonMeasureAndGauge.SU2.halfTr ∘ hquatSU2ToSU2 := rfl
  rw [h]
  exact SU2WilsonMeasureAndGauge.SU2.measurable_halfTr.comp measurable_hquatSU2ToSU2

private lemma measurable_hquat_mul :
    Measurable (fun p : PhysicalWilsonMeasureAndDeg6SOS.SU2 × PhysicalWilsonMeasureAndDeg6SOS.SU2 =>
      p.1 * p.2) := by
  have hcomp :
      hquatSU2ToSU2 ∘ (fun p : PhysicalWilsonMeasureAndDeg6SOS.SU2 × PhysicalWilsonMeasureAndDeg6SOS.SU2 =>
        p.1 * p.2) =
      fun p => SU2WilsonMeasureAndGauge.SU2.mul (hquatSU2ToSU2 p.1) (hquatSU2ToSU2 p.2) := by
    funext p
    ext
    · change (HQuat.mul p.1.val p.2.val).q0 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.mul, HQuat.mul]
    · change -(HQuat.mul p.1.val p.2.val).q1 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.mul, HQuat.mul]; ring
    · change -(HQuat.mul p.1.val p.2.val).q2 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.mul, HQuat.mul]; ring
    · change -(HQuat.mul p.1.val p.2.val).q3 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.mul, HQuat.mul]; ring
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun p : PhysicalWilsonMeasureAndDeg6SOS.SU2 × PhysicalWilsonMeasureAndDeg6SOS.SU2 =>
      p.1 * p.2) (MeasurableSpace.comap hquatSU2ToSU2 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, hcomp, ← measurable_iff_comap_le]
  exact SU2WilsonMeasureAndGauge.SU2.measurable_mul.comp
    ((measurable_hquatSU2ToSU2.comp measurable_fst).prodMk
      (measurable_hquatSU2ToSU2.comp measurable_snd))

private lemma measurable_hquat_inv :
    Measurable (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u⁻¹) := by
  have hcomp : hquatSU2ToSU2 ∘ (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u⁻¹) =
      SU2WilsonMeasureAndGauge.SU2.inv ∘ hquatSU2ToSU2 := by
    funext u
    ext
    · change (HQuat.conj u.val).q0 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.inv, HQuat.conj]
    · change -(HQuat.conj u.val).q1 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.inv, HQuat.conj]
    · change -(HQuat.conj u.val).q2 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.inv, HQuat.conj]
    · change -(HQuat.conj u.val).q3 = _
      simp [hquatSU2ToSU2, SU2WilsonMeasureAndGauge.SU2.inv, HQuat.conj]
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u⁻¹)
    (MeasurableSpace.comap hquatSU2ToSU2 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, hcomp, ← measurable_iff_comap_le]
  exact SU2WilsonMeasureAndGauge.SU2.measurable_inv.comp measurable_hquatSU2ToSU2

/-- Single-link Haar probability measure on `PhysicalWilsonMeasureAndDeg6SOS.SU2`,
    pushed forward from `SU2Haar.su2Haar`. -/
noncomputable def su2HaarHQuat : Measure PhysicalWilsonMeasureAndDeg6SOS.SU2 :=
  Measure.map su2ToHQuatSU2 SU2Haar.su2Haar

local instance isProbabilityMeasure_su2HaarHQuat : IsProbabilityMeasure su2HaarHQuat :=
  Measure.isProbabilityMeasure_map measurable_su2ToHQuatSU2.aemeasurable

/-- Product Haar probability measure on `WilsonConfig (torus4DEven m hm)`. -/
noncomputable def prodHaarTorus (m : ℕ) (hm : 2 ≤ m) :
    Measure (WilsonConfig (torus4DEven m hm)) :=
  Measure.pi (fun _ : (torus4DEven m hm).Link => su2HaarHQuat)

local instance isProbabilityMeasure_prodHaarTorus (m : ℕ) (hm : 2 ≤ m) :
    IsProbabilityMeasure (prodHaarTorus m hm) :=
  Measure.pi.instIsProbabilityMeasure _

/-- **Exact Single-Link Small-Ball Volume Lower Bound Directly on `su2HaarHQuat`:**
    For every `ε ∈ (0, 1]`,
    `ε ^ 3 / 16 ≤ (su2HaarHQuat {u | su2DistOne u ≤ ε}).toReal`. -/
theorem su2HaarHQuat_small_ball_vol_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 3 / 16 ≤ (su2HaarHQuat {u | su2DistOne u ≤ ε}).toReal := by
  have hset : {u : PhysicalWilsonMeasureAndDeg6SOS.SU2 | su2DistOne u ≤ ε} =
      (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u.val.q0) ⁻¹' Set.Ici (1 - ε ^ 2 / 2) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ici]
    have hsq := su2DistOne_sq u
    have hnn := su2DistOne_nonneg u
    constructor
    · intro h
      have h2 : su2DistOne u ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hnn h 2
      linarith
    · intro h
      have h2 : su2DistOne u ^ 2 ≤ ε ^ 2 := by linarith
      nlinarith
  have hmap_q0 :
      Measure.map (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u.val.q0) su2HaarHQuat =
        SU2HaarWeylPushforward.weylSemicircleMeasure := by
    unfold su2HaarHQuat
    rw [Measure.map_map measurable_hquat_q0 measurable_su2ToHQuatSU2]
    have hcomp : (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => u.val.q0) ∘ su2ToHQuatSU2 =
        SU2WilsonMeasureAndGauge.SU2.halfTr := rfl
    rw [hcomp]
    exact map_halfTr_su2Haar_eq_weylSemicircle
  have hmeas_ball :
      su2HaarHQuat {u | su2DistOne u ≤ ε} =
        SU2HaarWeylPushforward.weylSemicircleMeasure (Set.Ici (1 - ε ^ 2 / 2)) := by
    rw [hset, ← Measure.map_apply measurable_hquat_q0 measurableSet_Ici, hmap_q0]
  rw [hmeas_ball]
  unfold SU2HaarWeylPushforward.weylSemicircleMeasure
  rw [withDensity_apply _ measurableSet_Ici]
  have ha_le : 1 - ε ^ 2 / 2 ≤ (1 : ℝ) := by nlinarith
  have hcont : Continuous (fun x : ℝ => (2 / Real.pi) * Real.sqrt (1 - x ^ 2)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hnn : ∀ x : ℝ, 0 ≤ (2 / Real.pi) * Real.sqrt (1 - x ^ 2) := fun x =>
    mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _)
  have hsplit :
      ∫⁻ x in Set.Ici (1 - ε ^ 2 / 2), ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) =
      ∫⁻ x in Set.Ioc (1 - ε ^ 2 / 2) 1, ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) := by
    have hae : (Set.Ici (1 - ε ^ 2 / 2) : Set ℝ) =ᵐ[volume] Set.Ioi (1 - ε ^ 2 / 2) :=
      Ioi_ae_eq_Ici.symm
    have hunion : Set.Ioi (1 - ε ^ 2 / 2) = Set.Ioc (1 - ε ^ 2 / 2) 1 ∪ Set.Ioi 1 := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x 1 with hle | hgt
        · left; exact ⟨hx, hle⟩
        · right; exact hgt
      · rintro (⟨hx, _⟩ | hgt)
        · exact hx
        · linarith
    rw [setLIntegral_congr hae, hunion]
    have hzero : ∫⁻ x in Set.Ioi (1 : ℝ),
        ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) = 0 := by
      have hcongr : ∫⁻ x in Set.Ioi (1 : ℝ),
          ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)) =
          ∫⁻ _x in Set.Ioi (1 : ℝ), (0 : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hle0 : 1 - x ^ 2 ≤ 0 := by nlinarith [Set.mem_Ioi.mp hx]
        rw [Real.sqrt_eq_zero_of_nonpos hle0, mul_zero, ENNReal.ofReal_zero]
      rw [hcongr, lintegral_zero]
    rw [lintegral_union measurableSet_Ioi
      (Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2), hzero, add_zero]
  rw [hsplit]
  have hint_Ioc : IntegrableOn (fun x : ℝ => (2 / Real.pi) * Real.sqrt (1 - x ^ 2))
      (Set.Ioc (1 - ε ^ 2 / 2) 1) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc (Eventually.of_forall hnn)]
  have hint_eq :
      ∫ x in Set.Ioc (1 - ε ^ 2 / 2) 1, (2 / Real.pi) * Real.sqrt (1 - x ^ 2) =
        (2 / Real.pi) * ∫ x in (1 - ε ^ 2 / 2)..(1 : ℝ), Real.sqrt (1 - x ^ 2) := by
    rw [← intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_const_mul]
  rw [hint_eq, ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
    (intervalIntegral.integral_nonneg ha_le fun _ _ => Real.sqrt_nonneg _))]
  exact weyl_small_ball_vol_lower_bound hε0 hε1

private lemma measurableSet_smallFieldBall_torus {m : ℕ} (hm : 2 ≤ m) (ε : ℝ) :
    MeasurableSet (smallFieldBall (torus4DEven m hm) ε) := by
  have hball_eq :
      smallFieldBall (torus4DEven m hm) ε =
        Set.pi Set.univ (fun _ : (torus4DEven m hm).Link =>
          {u : PhysicalWilsonMeasureAndDeg6SOS.SU2 | su2DistOne u ≤ ε}) := by
    ext U
    exact ⟨fun h ℓ _ => h ℓ, fun h ℓ => h ℓ (Set.mem_univ ℓ)⟩
  rw [hball_eq]
  refine MeasurableSet.univ_pi fun _ => ?_
  have h1 : Measurable (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => su2DistOne u) := by
    have heq : (fun u : PhysicalWilsonMeasureAndDeg6SOS.SU2 => su2DistOne u) =
        fun u => Real.sqrt (2 * (1 - u.val.q0)) := by
      funext u
      rw [← su2DistOne_sq u, Real.sqrt_sq (su2DistOne_nonneg u)]
    rw [heq]
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.mul (measurable_const.sub measurable_hquat_q0))
  exact measurableSet_le h1 measurable_const

private lemma prodHaarTorus_smallFieldBall_vol {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ε ^ 3 / 16) ^ (4 * (2 * m) ^ 4) ≤
      (prodHaarTorus m hm (smallFieldBall (torus4DEven m hm) ε)).toReal := by
  have hball_eq :
      smallFieldBall (torus4DEven m hm) ε =
        Set.pi Set.univ (fun _ : (torus4DEven m hm).Link =>
          {u : PhysicalWilsonMeasureAndDeg6SOS.SU2 | su2DistOne u ≤ ε}) := by
    ext U
    exact ⟨fun h ℓ _ => h ℓ, fun h ℓ => h ℓ (Set.mem_univ ℓ)⟩
  rw [hball_eq]
  change (ε ^ 3 / 16) ^ (4 * (2 * m) ^ 4) ≤
    ((Measure.pi (fun _ : (torus4DEven m hm).Link => su2HaarHQuat))
      (Set.pi Set.univ (fun _ : (torus4DEven m hm).Link =>
        {u : PhysicalWilsonMeasureAndDeg6SOS.SU2 | su2DistOne u ≤ ε}))).toReal
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, card_torus4D_link (2 * m) (by omega),
    ENNReal.toReal_pow]
  exact pow_le_pow_left₀ (by positivity) (su2HaarHQuat_small_ball_vol_lower_bound hε0 hε1) _

private lemma measurable_plaquetteHolonomy_torus {m : ℕ} (hm : 2 ≤ m)
    (p : (torus4DEven m hm).Plaq) :
    Measurable (fun U : WilsonConfig (torus4DEven m hm) => plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy
  have h1 : Measurable (fun U : WilsonConfig (torus4DEven m hm) => U ((torus4DEven m hm).e1 p)) :=
    measurable_pi_apply _
  have h2 : Measurable (fun U : WilsonConfig (torus4DEven m hm) => U ((torus4DEven m hm).e2 p)) :=
    measurable_pi_apply _
  have h3 : Measurable (fun U : WilsonConfig (torus4DEven m hm) => (U ((torus4DEven m hm).e3 p))⁻¹) :=
    measurable_hquat_inv.comp (measurable_pi_apply _)
  have h4 : Measurable (fun U : WilsonConfig (torus4DEven m hm) => (U ((torus4DEven m hm).e4 p))⁻¹) :=
    measurable_hquat_inv.comp (measurable_pi_apply _)
  exact measurable_hquat_mul.comp
    ((measurable_hquat_mul.comp ((measurable_hquat_mul.comp (h1.prodMk h2)).prodMk h3)).prodMk h4)

private lemma integrable_wilsonBoltzmann_prodHaarTorus {m : ℕ} (hm : 2 ≤ m) (β : ℝ) :
    Integrable (wilsonBoltzmann β (torus4DEven m hm)) (prodHaarTorus m hm) := by
  have hmeas_act : Measurable (wilsonAction β (torus4DEven m hm)) := by
    have heq : wilsonAction β (torus4DEven m hm) =
        fun U => β * ∑ p : (torus4DEven m hm).Plaq, (plaquetteHolonomy U p).val.q0 := by
      funext U; exact wilsonAction_eq_beta_sum_q0 β (torus4DEven m hm) U
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun p _ =>
      measurable_hquat_q0.comp (measurable_plaquetteHolonomy_torus hm p))
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp hmeas_act).aestronglyMeasurable
    (Real.exp (|β| * (Fintype.card (torus4DEven m hm).Plaq : ℝ)))
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann_pos β (torus4DEven m hm) U)]
  unfold wilsonBoltzmann
  refine Real.exp_le_exp.mpr ?_
  exact (le_abs_self _).trans (abs_wilsonAction_le β (torus4DEven m hm) U)

private lemma integrable_subsetLargeFieldInd_mul_boltzmann_prodHaarTorus {m : ℕ} (hm : 2 ≤ m)
    (β δ : ℝ) (π₀ : Plane4D) :
    Integrable (fun U => subsetLargeFieldInd (by omega) π₀ δ Finset.univ U *
        wilsonBoltzmann β (torus4DEven m hm) U) (prodHaarTorus m hm) := by
  have hmeas_ind : Measurable (subsetLargeFieldInd (by omega) π₀ δ (Finset.univ : Finset (TorusSite (2 * m)))) := by
    unfold subsetLargeFieldInd
    refine Finset.measurable_prod Finset.univ fun x _ => ?_
    unfold plaqLargeFieldInd
    have hset : MeasurableSet {U : WilsonConfig (torus4DEven m hm) |
        (plaquetteHolonomy U (x, π₀)).val.q0 ≤ 1 - δ} :=
      measurableSet_le (measurable_hquat_q0.comp (measurable_plaquetteHolonomy_torus hm (x, π₀)))
        measurable_const
    exact Measurable.ite hset measurable_const measurable_const
  have hmeas_boltz : Measurable (wilsonBoltzmann β (torus4DEven m hm)) := by
    have heq : wilsonAction β (torus4DEven m hm) =
        fun U => β * ∑ p : (torus4DEven m hm).Plaq, (plaquetteHolonomy U p).val.q0 := by
      funext U; exact wilsonAction_eq_beta_sum_q0 β (torus4DEven m hm) U
    unfold wilsonBoltzmann
    rw [heq]
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun p _ =>
        measurable_hquat_q0.comp (measurable_plaquetteHolonomy_torus hm p)))
  refine Integrable.of_bound
    (hmeas_ind.mul hmeas_boltz).aestronglyMeasurable
    (Real.exp (|β| * (Fintype.card (torus4DEven m hm).Plaq : ℝ)))
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann_pos β (torus4DEven m hm) U)]
  have hind_le : |subsetLargeFieldInd (by omega) π₀ δ Finset.univ U| ≤ 1 := by
    unfold subsetLargeFieldInd
    rw [Finset.abs_prod]
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun x _ => ?_
    unfold plaqLargeFieldInd
    split_ifs <;> norm_num
  have hboltz_le : wilsonBoltzmann β (torus4DEven m hm) U ≤
      Real.exp (|β| * (Fintype.card (torus4DEven m hm).Plaq : ℝ)) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_wilsonAction_le β (torus4DEven m hm) U))
  calc
    |subsetLargeFieldInd (by omega) π₀ δ Finset.univ U| * wilsonBoltzmann β (torus4DEven m hm) U
        ≤ 1 * wilsonBoltzmann β (torus4DEven m hm) U :=
          mul_le_mul_of_nonneg_right hind_le (wilsonBoltzmann_pos β (torus4DEven m hm) U).le
    _ = wilsonBoltzmann β (torus4DEven m hm) U := one_mul _
    _ ≤ Real.exp (|β| * (Fintype.card (torus4DEven m hm).Plaq : ℝ)) := hboltz_le

/-- **Unconditional Product-Haar Small-Field Lower Bound on `Z_{β, T⁴_{2m}}`:**
    Discharges `hB_meas`, `hB_vol`, and `hint` of `wilsonPartition_small_field_lower_bound`
    directly on `prodHaarTorus m hm`. -/
theorem wilsonPartition_prodHaar_small_field_lower_bound {m : ℕ} (hm : 2 ≤ m)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ε ^ 3 / 16) ^ (4 * (2 * m) ^ 4) *
        Real.exp (β * (1 - 8 * ε ^ 2) * (6 * ((2 * m) ^ 4 : ℝ))) ≤
      wilsonPartition β (torus4DEven m hm) (prodHaarTorus m hm) :=
  wilsonPartition_small_field_lower_bound hm hβ hε0.le (by positivity) (prodHaarTorus m hm)
    (measurableSet_smallFieldBall_torus hm ε)
    (prodHaarTorus_smallFieldBall_vol hm hε0 hε1)
    (integrable_wilsonBoltzmann_prodHaarTorus hm β)

/-- **Product-Haar All-`β`, Volume-Uniform Exponential Chessboard Large-Field Suppression:**
    Discharges ALL FOUR measure-theoretic and Weyl-volume hypotheses (`hZ_int`, `hB_meas`,
    `hB_vol`, `hLF_int`) of `wilson_chessboard_large_field_suppression_optimized` directly on
    the product Haar measure `prodHaarTorus m hm` (leaving only the 4D periodic reflection
    positivity hypothesis `hRP`). -/
theorem wilson_chessboard_large_field_suppression_prodHaar {m : ℕ} (hm : 2 ≤ m)
    {β δ : ℝ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) (π₀ : Plane4D)
    (hRP : IsPeriodicRP4D (by omega : 1 ≤ m)
      (fun (g : TorusSite (2 * m) → Bool) =>
        wilsonExpect β (torus4DEven m hm) (prodHaarTorus m hm)
          (fun U => ∏ x : TorusSite (2 * m),
            if g x then plaqLargeFieldInd (by omega) π₀ δ x U else 1))
      id id id id)
    (S : Finset (TorusSite (2 * m))) :
    wilsonExpect β (torus4DEven m hm) (prodHaarTorus m hm)
        (subsetLargeFieldInd (by omega) π₀ δ S) ≤
      (chessboardPrefactor δ * Real.exp (-β * δ / 2)) ^ S.card := by
  have hε0 : 0 < Real.sqrt (δ / 96) := Real.sqrt_pos.mpr (by linarith)
  have hε1 : Real.sqrt (δ / 96) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  exact wilson_chessboard_large_field_suppression_optimized hm hβ hδ0 hδ2 π₀
    (prodHaarTorus m hm)
    (integrable_wilsonBoltzmann_prodHaarTorus hm β)
    (measurableSet_smallFieldBall_torus hm (Real.sqrt (δ / 96)))
    (prodHaarTorus_smallFieldBall_vol hm hε0 hε1)
    (integrable_subsetLargeFieldInd_mul_boltzmann_prodHaarTorus hm β δ π₀)
    hRP S

end ProdHaarChessboardSuppression

-- ============================================================================
-- Section 4: Unconditional Product-Haar Finite-Shift, Schwinger–Dyson &
--            Makeenko–Migdal Loop Equations
-- ============================================================================

section ProdHaarMakeenkoMigdal

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.WilsonMakeenkoMigdalLoopEquation

variable {V L : Type*} [Fintype L] {src dst : L → V}

/-- Right translation of gauge configuration `U : L → SU2` at a single link `l` by `g ∈ SU(2)`. -/
def rightShiftLink [DecidableEq L] (l : L) (g : SU2) (U : L → SU2) : L → SU2 :=
  Function.update U l (SU2.mul (U l) g)

/-- **Exact Single-Link Left-Shift Invariance of `SU2Haar.prodHaar L`:**
    For every link `l : L` and every group element `g : SU2`, `leftShiftLink l g` is
    measure-preserving for `SU2Haar.prodHaar L`. -/
theorem measurePreserving_leftShiftLink_prodHaar [DecidableEq L] (l : L) (g : SU2) :
    MeasurePreserving (leftShiftLink l g) (SU2Haar.prodHaar L) (SU2Haar.prodHaar L) := by
  have heq : leftShiftLink l g = fun U l' => if l' = l then g * U l' else U l' := by
    funext U l'
    unfold leftShiftLink Function.update
    by_cases h : l' = l
    · subst h; simp [SU2Haar.mul_def]
    · simp [h]
  rw [heq]
  unfold SU2Haar.prodHaar
  refine MeasureTheory.measurePreserving_pi
    (fun _ : L => SU2Haar.su2Haar) (fun _ : L => SU2Haar.su2Haar)
    (f := fun l' u => if l' = l then g * u else u) fun l' => ?_
  by_cases h : l' = l
  · simp only [h, ↓reduceIte]
    exact SU2Haar.measurePreserving_mul_left g
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id SU2Haar.su2Haar

/-- Pushforward invariance `Measure.map (leftShiftLink l g) (SU2Haar.prodHaar L) = SU2Haar.prodHaar L`. -/
theorem map_leftShiftLink_prodHaar [DecidableEq L] (l : L) (g : SU2) :
    Measure.map (leftShiftLink l g) (SU2Haar.prodHaar L) = SU2Haar.prodHaar L :=
  (measurePreserving_leftShiftLink_prodHaar l g).map_eq

/-- **Exact Single-Link Right-Shift Invariance of `SU2Haar.prodHaar L`:** -/
theorem measurePreserving_rightShiftLink_prodHaar [DecidableEq L] (l : L) (g : SU2) :
    MeasurePreserving (rightShiftLink l g) (SU2Haar.prodHaar L) (SU2Haar.prodHaar L) := by
  have heq : rightShiftLink l g = fun U l' => if l' = l then U l' * g else U l' := by
    funext U l'
    unfold rightShiftLink Function.update
    by_cases h : l' = l
    · subst h; simp [SU2Haar.mul_def]
    · simp [h]
  rw [heq]
  unfold SU2Haar.prodHaar
  refine MeasureTheory.measurePreserving_pi
    (fun _ : L => SU2Haar.su2Haar) (fun _ : L => SU2Haar.su2Haar)
    (f := fun l' u => if l' = l then u * g else u) fun l' => ?_
  by_cases h : l' = l
  · simp only [h, ↓reduceIte]
    exact SU2Haar.measurePreserving_mul_right g
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id SU2Haar.su2Haar

/-- Pushforward invariance `Measure.map (rightShiftLink l g) (SU2Haar.prodHaar L) = SU2Haar.prodHaar L`. -/
theorem map_rightShiftLink_prodHaar [DecidableEq L] (l : L) (g : SU2) :
    Measure.map (rightShiftLink l g) (SU2Haar.prodHaar L) = SU2Haar.prodHaar L :=
  (measurePreserving_rightShiftLink_prodHaar l g).map_eq

/-- Measurable equivalence packaging `leftShiftLink l g`. -/
def leftShiftLinkEquiv [DecidableEq L] (l : L) (g : SU2) : (L → SU2) ≃ᵐ (L → SU2) where
  toFun := leftShiftLink l g
  invFun := leftShiftLink l (SU2.inv g)
  left_inv U := by
    rw [leftShiftLink_comp, SU2.inv_mul_cancel, leftShiftLink_one]
  right_inv U := by
    rw [leftShiftLink_comp, SU2.mul_inv_cancel, leftShiftLink_one]
  measurable_toFun := measurable_leftShiftLink l g
  measurable_invFun := measurable_leftShiftLink l (SU2.inv g)

/-- **Unconditional Product-Haar Finite-Shift Schwinger–Dyson Identity:**
    For every link `l : L`, every finite shift `g : SU2`, every coupling `β : ℝ`,
    every plaquette set `P`, and every observable `F : (L → SU2) → ℝ`:
    `wilsonExpect (SU2Haar.prodHaar L) β P (fun U => F (leftShiftLink l g U) * exp(β (S(g·_l U) - S(U)))) = wilsonExpect (SU2Haar.prodHaar L) β P F`. -/
theorem wilsonExpect_prodHaar_finite_leftShift [DecidableEq L]
    (β : ℝ) (l : L) (g : SU2) (P : Finset (Plaq src dst)) (F : (L → SU2) → ℝ) :
    wilsonExpect (SU2Haar.prodHaar L) β P
        (fun U => F (leftShiftLink l g U) *
          Real.exp (β * (wilsonAction P (leftShiftLink l g U) - wilsonAction P U))) =
      wilsonExpect (SU2Haar.prodHaar L) β P F := by
  unfold wilsonExpect
  congr 1
  have hfun :
      (fun U => F (leftShiftLink l g U) *
          Real.exp (β * (wilsonAction P (leftShiftLink l g U) - wilsonAction P U)) *
          wilsonWeight β P U) =
      fun U => (fun W => F W * wilsonWeight β P W) (leftShiftLink l g U) := by
    funext U
    unfold wilsonWeight
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun]
  exact (measurePreserving_leftShiftLink_prodHaar l g).integral_comp
    (leftShiftLinkEquiv l g).measurableEmbedding (fun W => F W * wilsonWeight β P W)

/-- **Unconditional Product-Haar Infinitesimal Schwinger–Dyson Equation:**
    Discharges `μ₀` and `hinv` in `wilson_schwinger_dyson_gen_eq` directly on `SU2Haar.prodHaar L`. -/
theorem wilson_schwinger_dyson_gen_eq_prodHaar [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β : ℝ) (l : L) (a : Fin 3) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (F D_F : (L → SU2) → ℝ)
    (hF_meas : Measurable F) (hDF_meas : Measurable D_F)
    {M_F B_F : ℝ} (hMF : 0 ≤ M_F) (hBF : 0 ≤ B_F)
    (hF_bound : ∀ U, |F U| ≤ M_F) (hDF_bound : ∀ U, |D_F U| ≤ B_F)
    (hderiv0 : ∀ U, HasDerivAt (fun t => F (leftShiftLink l (su2ExpGen a t) U)) (D_F U) 0) :
    wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest) D_F +
      β * ∑ p ∈ P_inc, wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
        (fun U => F U * (-su2Imag (orientedPlaqHolonomy l U p) a)) = 0 :=
  wilson_schwinger_dyson_gen_eq (SU2Haar.prodHaar L) β l a P_inc P_rest hdisj hinc hrest
    (fun t => map_leftShiftLink_prodHaar l (su2ExpGen a t))
    F D_F hF_meas hDF_meas hMF hBF hF_bound hDF_bound hderiv0

/-- **Unconditional Product-Haar Makeenko–Migdal Loop Equation:**
    Discharges `μ₀` and `hinv` in `wilson_makeenko_migdal_loop_eq` directly on `SU2Haar.prodHaar L`. -/
theorem wilson_makeenko_migdal_loop_eq_prodHaar [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β : ℝ) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    3 * wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U)) =
      (β / 2) * ∑ p ∈ P_inc,
        (wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul (W U) (orientedPlaqHolonomy l U p)))) :=
  wilson_makeenko_migdal_loop_eq (SU2Haar.prodHaar L) β l P_inc P_rest hdisj hinc hrest
    (fun a t => map_leftShiftLink_prodHaar l (su2ExpGen a t))
    W hW_meas hW_cov

/-- **Unconditional Product-Haar Concrete `WilsonPath` Makeenko–Migdal Loop Equation:** -/
theorem wilson_makeenko_migdal_path_eq_prodHaar [DecidableEq L] [DecidableEq (Plaq src dst)]
    (β : ℝ) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (e : OrientedLink src dst) (rest : List (OrientedLink src dst))
    (hlink : e.link = l) (hdir : e.dir = true) (hrest_path : ∀ e' ∈ rest, e'.link ≠ l) :
    3 * wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
        (fun U => SU2.halfTr (WilsonMakeenkoMigdalLoopEquation.pathHolonomy U (e :: rest))) =
      (β / 2) * ∑ p ∈ P_inc,
        (wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul
              (WilsonMakeenkoMigdalLoopEquation.pathHolonomy U (e :: rest))
              (SU2.inv (orientedPlaqHolonomy l U p)))) -
          wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest)
            (fun U => SU2.halfTr (SU2.mul
              (WilsonMakeenkoMigdalLoopEquation.pathHolonomy U (e :: rest))
              (orientedPlaqHolonomy l U p)))) :=
  wilson_makeenko_migdal_path_eq (SU2Haar.prodHaar L) β l P_inc P_rest hdisj hinc hrest
    (fun a t => map_leftShiftLink_prodHaar l (su2ExpGen a t))
    e rest hlink hdir hrest_path

/-- **Unconditional Product-Haar 4D Plaquette & Loop Bound (`|⟨halfTr W⟩| ≤ 2 β`):** -/
theorem wilson_plaquette_expect_abs_le_prodHaar [DecidableEq L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ : 0 ≤ β) (l : L) (P_inc P_rest : Finset (Plaq src dst))
    (hdisj : Disjoint P_inc P_rest)
    (hinc : ∀ p ∈ P_inc, PlaqContainsOnce l p)
    (hrest : ∀ p ∈ P_rest, PlaqDisjointLink l p)
    (hdeg : P_inc.card ≤ 6)
    (W : (L → SU2) → SU2)
    (hW_meas : Measurable W)
    (hW_cov : ∀ (g : SU2) (U : L → SU2), W (leftShiftLink l g U) = SU2.mul g (W U)) :
    |wilsonExpect (SU2Haar.prodHaar L) β (P_inc ∪ P_rest) (fun U => SU2.halfTr (W U))| ≤ 2 * β :=
  wilson_plaquette_expect_abs_le (SU2Haar.prodHaar L) hβ l P_inc P_rest hdisj hinc hrest hdeg
    (fun a t => map_leftShiftLink_prodHaar l (su2ExpGen a t))
    W hW_meas hW_cov

/-- Purely geometric 1-plaquette-closed loop family on `(L, P)` — with ZERO base-measure
    Haar-invariance field (`hinv` is discharged automatically on `SU2Haar.prodHaar L`). -/
structure ProdHaarMakeenkoMigdalLoopFamily [DecidableEq L] [DecidableEq (Plaq src dst)]
    (P : Finset (Plaq src dst)) where
  Loop : Type*
  hol : Loop → (L → SU2) → SU2
  area : Loop → ℕ
  hol_meas : ∀ C, Measurable (hol C)
  deform : ∀ C : Loop, 0 < area C →
    ∃ (l : L) (P_inc P_rest : Finset (Plaq src dst)),
      P = P_inc ∪ P_rest ∧
      Disjoint P_inc P_rest ∧
      (∀ p ∈ P_inc, PlaqContainsOnce l p) ∧
      (∀ p ∈ P_rest, PlaqDisjointLink l p) ∧
      P_inc.card ≤ 6 ∧
      (∀ (g : SU2) (U : L → SU2), hol C (leftShiftLink l g U) = SU2.mul g (hol C U)) ∧
      (∀ p ∈ P_inc, ∃ C_minus C_plus : Loop,
        (∀ U, SU2.halfTr (hol C_minus U) =
          SU2.halfTr (SU2.mul (hol C U) (SU2.inv (orientedPlaqHolonomy l U p)))) ∧
        (∀ U, SU2.halfTr (hol C_plus U) =
          SU2.halfTr (SU2.mul (hol C U) (orientedPlaqHolonomy l U p))) ∧
        area C - 1 ≤ area C_minus ∧
        area C - 1 ≤ area C_plus)

/-- **Unconditional Product-Haar Makeenko–Migdal Bootstrap Area Law (`0 < β < 1/2`):**
    Discharges all base-measure and Haar-invariance hypotheses directly on `SU2Haar.prodHaar L`. -/
theorem wilson_makeenko_migdal_area_law_prodHaar [DecidableEq L] [DecidableEq (Plaq src dst)]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 2)
    (P : Finset (Plaq src dst)) (fam : ProdHaarMakeenkoMigdalLoopFamily P) :
    0 < Real.log (1 / (2 * β)) ∧
      ∀ C : fam.Loop,
        |wilsonExpect (SU2Haar.prodHaar L) β P (fun U => SU2.halfTr (fam.hol C U))| ≤
          Real.exp (-Real.log (1 / (2 * β)) * (fam.area C : ℝ)) ∧
        (2 * β) ^ (fam.area C) =
          Real.exp (-Real.log (1 / (2 * β)) * (fam.area C : ℝ)) := by
  let fam' : MakeenkoMigdalLoopFamily (SU2Haar.prodHaar L) P :=
    { Loop := fam.Loop
      hol := fam.hol
      area := fam.area
      hol_meas := fam.hol_meas
      deform := fun C hpos => by
        rcases fam.deform C hpos with
          ⟨l, P_inc, P_rest, hP, hdisj, hinc, hrest, hdeg, hcov, hdef⟩
        exact ⟨l, P_inc, P_rest, hP, hdisj, hinc, hrest, hdeg,
          fun a t => map_leftShiftLink_prodHaar l (su2ExpGen a t), hcov, hdef⟩ }
  exact wilson_makeenko_migdal_area_law (SU2Haar.prodHaar L) hβ_pos hβ_lt P fam'

end ProdHaarMakeenkoMigdal

end MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq

-- ============================================================================
-- Kernel Axiom Audit (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.su2HaarOnSU2_eq_su2Haar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.prodHaar_su2HaarOnSU2_eq_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.map_halfTr_su2Haar_eq_weylSemicircle
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.integral_halfTr_su2Haar_eq_semicircle
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.map_su2ToPhysicalSU2_su2Haar_eq_canonicalHaarSU2
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.integral_totalPlaq_canonicalHaar_eq_zero
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_expect_totalPlaq_nonneg_canonical
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_logZ_ge_zero_canonical
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.one_le_wilsonZ_canonical
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.abs_wilsonExpect_multiLoopObs_prodHaar_le_one
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilsonPressure_prodHaar_bounds
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilsonPressure_prodHaar_midpoint_le
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_prodHaar_all_beta_thermodynamic_limit_with_os_hilbert_and_gap
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_prodHaar_all_beta_pressure_subsequence_exists
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.infinite_vol_pressure_prodHaar_midpoint_convex
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.su2HaarHQuat_small_ball_vol_lower_bound
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilsonPartition_prodHaar_small_field_lower_bound
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_chessboard_large_field_suppression_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.measurePreserving_leftShiftLink_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.map_leftShiftLink_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.measurePreserving_rightShiftLink_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilsonExpect_prodHaar_finite_leftShift
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_schwinger_dyson_gen_eq_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_makeenko_migdal_loop_eq_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_makeenko_migdal_path_eq_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_plaquette_expect_abs_le_prodHaar
#print axioms MathIR.YM.SU2ProductHaarThermodynamicAndLoopEq.wilson_makeenko_migdal_area_law_prodHaar
