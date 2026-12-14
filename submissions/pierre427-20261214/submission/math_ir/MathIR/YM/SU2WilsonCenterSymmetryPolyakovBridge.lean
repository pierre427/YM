/-
  MathIR/YM/SU2WilsonCenterSymmetryPolyakovBridge.lean
  ----------------------------------------------------
  Exact Global `Z₂` Center Symmetry, Polyakov Loop Vanishing, Center Superselection,
  and Connected Polyakov Correlator Identity on the Continuous 4D `SU(2)` Wilson Measure
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings, standard
  axioms only).

  Addresses Priorities A & C of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  deriving exact non-perturbative center-symmetry consequences directly on the continuous
  finite-volume `SU(2)` Wilson lattice gauge measure `wilsonMeasure` constructed in
  `MathIR.YM.SU2PhysicalWilsonMeasure`, with zero duplication of `SU2`, Haar, or Wilson-measure
  primitives.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Global `Z₂` Center-Twist Transformation (`centerTwist`):**
     - For any link cut `S : Finset (Fin E)`, `centerTwist S U e := if e ∈ S then negOne * U e else U e`.
     - Proved involutive (`centerTwist_involutive`), continuous (`centerTwist_continuous`),
       measurable (`centerTwist_measurable`), and measure-preserving for the product Haar
       measure `prodHaarMeasure E μH` (`measurePreserving_centerTwist`) for any left-invariant
       probability Haar measure `μH` (in particular `canonicalHaarSU2`).
  2. **Exact Center-Symmetry Invariance of the Physical Wilson Measure:**
     - Topological even-cut predicate `IsCenterCut L S`: every plaquette `p : Fin L.P` has an
       even number of its 4 boundary edges in `S`.
     - Proved `plaqHolonomy_centerTwist`, `wilsonAction_centerTwist`, `wilsonBoltzmann_centerTwist`,
       `measurePreserving_centerTwist_wilsonMeasure`, `wilsonExpect_centerTwist_invariant`, and
       `integral_wilsonMeasure_centerTwist_invariant`.
  3. **Exact Polyakov Loop Vanishing & Center Superselection on `wilsonMeasure`:**
     - Oriented loop holonomy `loopHolonomy γ U`, Polyakov loop observable
       `polyakovLoop γ U := halfTr (loopHolonomy γ U)`, and cut-crossing count `crossingCount S γ`.
     - `polyakovLoop_centerTwist_odd`: odd-crossing Polyakov loops flip sign under `centerTwist S`.
     - `polyakov_loop_expect_zero`: under `IsCenterCut L S` and `Odd (crossingCount S γ)`,
       for ALL `β : ℝ`, `∫ U, polyakovLoop γ U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0`.
     - `center_superselection_odd_even_zero`: for any odd-crossing Polyakov loop `γ` and any
       center-even observable `O`, `∫ U, polyakovLoop γ U * O U ∂(wilsonMeasure ...) = 0`.
     - `polyakov_two_point_cov_eq_expect`: for any two odd-crossing Polyakov loops `γ₁, γ₂`,
       their connected covariance equals their uncentered two-point expectation
       `∫ U, polyakovLoop γ₁ U * polyakovLoop γ₂ U ∂(wilsonMeasure ...)`.
  4. **Concrete Periodic Temporal-Cut Lattice Witness (`periodicTemporalCylinder`):**
     - Explicit 4-vertex, 6-link, 2-plaquette periodic temporal cylinder with temporal cut
       `temporalCut` and two spatially separated closed temporal Polyakov loops `polyakovPathX0`,
       `polyakovPathX1`, discharging `IsCenterCut` and `Odd (crossingCount ...)` unconditionally
       for all `β : ℝ`.

  `what_it_does_not_establish`:
  - Does NOT establish exponential decay (area law / confinement / string tension `σ(β) > 0`)
    of the Polyakov two-point correlator `⟨P(x) P(y)⟩_{β,L}` or a positive mass gap in the
    infinite-volume or continuum limit.
  - Does NOT establish spontaneous breaking or unbrokenness of `Z₂` center symmetry in the
    thermodynamic limit (`L → ∞`, finite temperature vs. zero temperature); finite-volume
    vanishing `⟨P⟩_{β,L} = 0` holds unconditionally for all `β : ℝ` by exact symmetry.
  - Exploratory mathematical physics research (`scope: "exploratory_research"`); does not
    verify `mlx2` inference runtime contracts.
-/

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure

set_option maxHeartbeats 200000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2WilsonCenterSymmetry

noncomputable section

-- ============================================================================
-- Section 1: Central `Z₂` Power Identities & Global Center-Twist Map
-- ============================================================================

lemma negOne_pow_mul_comm (n : ℕ) (u : SU2) :
    SU2.negOne ^ n * u = u * SU2.negOne ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, SU2.negOne_mul_comm, ← mul_assoc, ih, mul_assoc]

lemma negOne_pow_even {n : ℕ} (hn : Even n) : SU2.negOne ^ n = 1 := by
  rcases hn with ⟨k, rfl⟩
  rw [← two_mul, pow_mul, pow_two, SU2.negOne_mul_negOne, one_pow]

lemma negOne_pow_odd {n : ℕ} (hn : Odd n) : SU2.negOne ^ n = SU2.negOne := by
  rcases hn with ⟨k, rfl⟩
  rw [pow_add, pow_one, negOne_pow_even ⟨k, by ring⟩, one_mul]

lemma negOne_ite_eq_pow (P : Prop) [Decidable P] :
    (if P then SU2.negOne else (1 : SU2)) = SU2.negOne ^ (if P then 1 else 0) := by
  split_ifs <;> simp

/-- Global `Z₂` center-twist transformation supported on a link cut `S : Finset (Fin E)`:
    multiplies each link `e ∈ S` by the central element `-1 ∈ Z(SU(2))` and leaves
    all other links unchanged. -/
def centerTwist {E : ℕ} (S : Finset (Fin E)) (U : GaugeConfig E) (e : Fin E) : SU2 :=
  if e ∈ S then SU2.negOne * U e else U e

lemma centerTwist_eq_mul {E : ℕ} (S : Finset (Fin E)) (U : GaugeConfig E) (e : Fin E) :
    centerTwist S U e = (if e ∈ S then SU2.negOne else 1) * U e := by
  by_cases he : e ∈ S <;> simp [centerTwist, he]

/-- `centerTwist S` is an involution on `GaugeConfig E`. -/
theorem centerTwist_involutive {E : ℕ} (S : Finset (Fin E)) :
    Function.Involutive (centerTwist S) := by
  intro U
  funext e
  by_cases he : e ∈ S
  · simp [centerTwist, he, ← mul_assoc, SU2.negOne_mul_negOne]
  · simp [centerTwist, he]

/-- `centerTwist S` is continuous on `GaugeConfig E`. -/
theorem centerTwist_continuous {E : ℕ} (S : Finset (Fin E)) :
    Continuous (centerTwist S) := by
  refine continuous_pi fun e => ?_
  have h : (fun U : GaugeConfig E => centerTwist S U e) =
      fun U => (if e ∈ S then SU2.negOne else 1) * U e := by
    funext U
    exact centerTwist_eq_mul S U e
  rw [h]
  exact continuous_const.mul (continuous_apply e)

/-- `centerTwist S` is Borel measurable on `GaugeConfig E`. -/
theorem centerTwist_measurable {E : ℕ} (S : Finset (Fin E)) :
    Measurable (centerTwist S) :=
  (centerTwist_continuous S).measurable

/-- **Haar Invariance of the Center Twist:**
    For any left-invariant probability Haar measure `μH` on `SU2` (in particular
    `canonicalHaarSU2`), `centerTwist S` preserves the product Haar measure
    `prodHaarMeasure E μH`. -/
theorem measurePreserving_centerTwist {E : ℕ} (S : Finset (Fin E))
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] :
    MeasurePreserving (centerTwist S) (prodHaarMeasure E μH) (prodHaarMeasure E μH) := by
  have hfun : centerTwist S = fun U e => (if e ∈ S then SU2.negOne else 1) * U e := by
    funext U e
    exact centerTwist_eq_mul S U e
  rw [hfun]
  unfold prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin E => μH) (fun _ : Fin E => μH)
    (fun e => measurePreserving_mul_left μH (if e ∈ S then SU2.negOne else 1))

-- ============================================================================
-- Section 2: Exact Center-Symmetry Invariance of the Physical Wilson Measure
-- ============================================================================

/-- Number of boundary edges of plaquette `p` lying in the link cut `S`
    (counted with multiplicity along the 4-edge plaquette boundary). -/
def plaqCrossingCount (L : FiniteLattice) (S : Finset (Fin L.E)) (p : Fin L.P) : ℕ :=
  (if L.plaqEdges p 0 ∈ S then 1 else 0) +
  (if L.plaqEdges p 1 ∈ S then 1 else 0) +
  (if L.plaqEdges p 2 ∈ S then 1 else 0) +
  (if L.plaqEdges p 3 ∈ S then 1 else 0)

/-- Topological even-cut condition: every plaquette of `L` intersects `S` in an even
    number of boundary edges (e.g., a co-dimension-1 temporal slice cut on a periodic
    lattice). -/
def IsCenterCut (L : FiniteLattice) (S : Finset (Fin L.E)) : Prop :=
  ∀ p : Fin L.P, Even (plaqCrossingCount L S p)

lemma orientedLink_centerTwist {E : ℕ} (S : Finset (Fin E)) (U : GaugeConfig E)
    (e : Fin E) (s : Bool) :
    orientedLink (centerTwist S U) e s =
      (if e ∈ S then SU2.negOne else 1) * orientedLink U e s := by
  cases s with
  | true =>
    by_cases he : e ∈ S <;> simp [orientedLink, centerTwist, he]
  | false =>
    by_cases he : e ∈ S
    · simp only [orientedLink, centerTwist, he, ↓reduceIte, Bool.false_eq_true, mul_inv_rev,
        SU2.negOne_inv]
      exact (SU2.negOne_mul_comm (U e)⁻¹).symm
    · simp [orientedLink, centerTwist, he]

lemma negOne_pow_mul_assoc_pull (a b : ℕ) (u v : SU2) :
    (SU2.negOne ^ a * u) * (SU2.negOne ^ b * v) = SU2.negOne ^ (a + b) * (u * v) := by
  rw [mul_assoc, ← mul_assoc u, ← negOne_pow_mul_comm b u, mul_assoc (SU2.negOne ^ b),
    ← mul_assoc (SU2.negOne ^ a), ← pow_add]

lemma plaqHolonomy_centerTwist_eq_pow (L : FiniteLattice) (S : Finset (Fin L.E))
    (U : GaugeConfig L.E) (p : Fin L.P) :
    plaqHolonomy L (centerTwist S U) p =
      SU2.negOne ^ (plaqCrossingCount L S p) * plaqHolonomy L U p := by
  unfold plaqHolonomy plaqCrossingCount
  rw [orientedLink_centerTwist, orientedLink_centerTwist,
      orientedLink_centerTwist, orientedLink_centerTwist]
  rw [negOne_ite_eq_pow, negOne_ite_eq_pow, negOne_ite_eq_pow, negOne_ite_eq_pow]
  rw [negOne_pow_mul_assoc_pull, negOne_pow_mul_assoc_pull, negOne_pow_mul_assoc_pull]

/-- **Exact Plaquette Holonomy Invariance under a Center Cut:**
    Under `IsCenterCut L S`, every plaquette holonomy is strictly invariant under
    `centerTwist S`. -/
theorem plaqHolonomy_centerTwist (L : FiniteLattice) (S : Finset (Fin L.E))
    (hS : IsCenterCut L S) (U : GaugeConfig L.E) (p : Fin L.P) :
    plaqHolonomy L (centerTwist S U) p = plaqHolonomy L U p := by
  rw [plaqHolonomy_centerTwist_eq_pow, negOne_pow_even (hS p), one_mul]

/-- Exact invariance of the physical Wilson lattice gauge action under a center cut. -/
theorem wilsonAction_centerTwist (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E))
    (hS : IsCenterCut L S) (U : GaugeConfig L.E) :
    wilsonAction β L (centerTwist S U) = wilsonAction β L U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaqHolonomy_centerTwist L S hS U p]

/-- Exact invariance of the physical Wilson Boltzmann weight under a center cut. -/
theorem wilsonBoltzmann_centerTwist (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E))
    (hS : IsCenterCut L S) (U : GaugeConfig L.E) :
    wilsonBoltzmann β L (centerTwist S U) = wilsonBoltzmann β L U := by
  unfold wilsonBoltzmann
  rw [wilsonAction_centerTwist β L S hS U]

/-- **Exact Center-Symmetry Invariance of the Physical Wilson Expectation:**
    For any `AEStronglyMeasurable` observable `f`, `wilsonExpect` is invariant under
    precomposition with `centerTwist S`. -/
theorem wilsonExpect_centerTwist_invariant
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    (f : GaugeConfig L.E → ℝ)
    (hf : AEStronglyMeasurable f (prodHaarMeasure L.E μH)) :
    wilsonExpect β L (prodHaarMeasure L.E μH) (fun U => f (centerTwist S U)) =
      wilsonExpect β L (prodHaarMeasure L.E μH) f := by
  have hmp := measurePreserving_centerTwist S μH
  have hF_meas : AEStronglyMeasurable
      (fun U : GaugeConfig L.E => f U * wilsonBoltzmann β L U)
      (prodHaarMeasure L.E μH) :=
    hf.mul (continuous_wilsonBoltzmann β L).aestronglyMeasurable
  have hint_eq :
      ∫ U, f U * wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) =
        ∫ U, f (centerTwist S U) * wilsonBoltzmann β L (centerTwist S U)
          ∂(prodHaarMeasure L.E μH) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable
      (by simpa [hmp.map_eq] using hF_meas)
  unfold wilsonExpect
  congr 1
  rw [hint_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [wilsonBoltzmann_centerTwist β L S hS U]

/-- **Exact Center-Symmetry Invariance of the Normalized Physical Wilson Measure:**
    `centerTwist S` is measure-preserving for `wilsonMeasure β L (prodHaarMeasure L.E μH)`. -/
theorem measurePreserving_centerTwist_wilsonMeasure
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] :
    MeasurePreserving (centerTwist S)
      (wilsonMeasure β L (prodHaarMeasure L.E μH))
      (wilsonMeasure β L (prodHaarMeasure L.E μH)) := by
  have hmp := measurePreserving_centerTwist S μH
  refine ⟨centerTwist_measurable S, ?_⟩
  ext A hA
  rw [Measure.map_apply (centerTwist_measurable S) hA]
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (centerTwist_measurable S hA),
    withDensity_apply _ hA]
  congr 1
  have hmeas_w : Measurable (fun U : GaugeConfig L.E =>
      ENNReal.ofReal (wilsonBoltzmann β L U)) :=
    (continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal
  have hind : ∀ U : GaugeConfig L.E,
      (centerTwist S ⁻¹' A).indicator (fun V => ENNReal.ofReal (wilsonBoltzmann β L V)) U =
        (A.indicator (fun V => ENNReal.ofReal (wilsonBoltzmann β L V))) (centerTwist S U) := by
    intro U
    by_cases hU : centerTwist S U ∈ A
    · simp [Set.indicator_of_mem, hU, wilsonBoltzmann_centerTwist β L S hS U]
    · simp [Set.indicator_of_notMem, hU]
  rw [← lintegral_indicator (centerTwist_measurable S hA),
      ← lintegral_indicator hA]
  simp_rw [hind]
  rw [← lintegral_map (hmeas_w.indicator hA) (centerTwist_measurable S), hmp.map_eq]

/-- **Exact Center-Symmetry Invariance of Integrals against `wilsonMeasure`:** -/
theorem integral_wilsonMeasure_centerTwist_invariant
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    (f : GaugeConfig L.E → ℝ)
    (hf : AEStronglyMeasurable f (prodHaarMeasure L.E μH)) :
    ∫ U, f (centerTwist S U) ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) =
      ∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) := by
  rw [integral_wilsonMeasure_eq_wilsonExpect, integral_wilsonMeasure_eq_wilsonExpect]
  exact wilsonExpect_centerTwist_invariant β L S hS μH f hf

-- ============================================================================
-- Section 3: Exact Polyakov Loop Vanishing & Center Superselection
-- ============================================================================

/-- Ordered `SU(2)` holonomy along an oriented path `γ : List (Fin E × Bool)`. -/
def loopHolonomy {E : ℕ} : List (Fin E × Bool) → GaugeConfig E → SU2
  | [], _ => 1
  | (e, s) :: rest, U => orientedLink U e s * loopHolonomy rest U

/-- Physical Polyakov / Wilson loop observable `P_γ(U) := (1/2) ReTr(U_γ)`. -/
def polyakovLoop {E : ℕ} (γ : List (Fin E × Bool)) (U : GaugeConfig E) : ℝ :=
  halfTr (loopHolonomy γ U)

/-- Number of steps along the oriented path `γ` whose underlying link lies in the cut `S`. -/
def crossingCount {E : ℕ} (S : Finset (Fin E)) : List (Fin E × Bool) → ℕ
  | [] => 0
  | (e, _) :: rest => (if e ∈ S then 1 else 0) + crossingCount S rest

lemma continuous_loopHolonomy {E : ℕ} (γ : List (Fin E × Bool)) :
    Continuous (loopHolonomy γ) := by
  induction γ with
  | nil =>
    exact continuous_const
  | cons step rest ih =>
    rcases step with ⟨e, s⟩
    exact (continuous_orientedLink e s).mul ih

lemma continuous_polyakovLoop {E : ℕ} (γ : List (Fin E × Bool)) :
    Continuous (polyakovLoop γ) :=
  continuous_halfTr.comp (continuous_loopHolonomy γ)

lemma polyakovLoop_mem_Icc {E : ℕ} (γ : List (Fin E × Bool)) (U : GaugeConfig E) :
    -1 ≤ polyakovLoop γ U ∧ polyakovLoop γ U ≤ 1 :=
  halfTr_mem_Icc (loopHolonomy γ U)

lemma loopHolonomy_centerTwist {E : ℕ} (S : Finset (Fin E))
    (γ : List (Fin E × Bool)) (U : GaugeConfig E) :
    loopHolonomy γ (centerTwist S U) =
      SU2.negOne ^ (crossingCount S γ) * loopHolonomy γ U := by
  induction γ with
  | nil =>
    simp [loopHolonomy, crossingCount]
  | cons step rest ih =>
    rcases step with ⟨e, s⟩
    simp only [loopHolonomy, crossingCount, orientedLink_centerTwist, ih, negOne_ite_eq_pow]
    exact negOne_pow_mul_assoc_pull _ _ _ _

/-- **Exact Odd-Crossing Center-Twist Sign Flip:**
    If an oriented loop `γ` crosses the cut `S` an odd number of times, then
    `polyakovLoop γ (centerTwist S U) = -polyakovLoop γ U`. -/
theorem polyakovLoop_centerTwist_odd {E : ℕ} (S : Finset (Fin E))
    (γ : List (Fin E × Bool)) (hOdd : Odd (crossingCount S γ)) (U : GaugeConfig E) :
    polyakovLoop γ (centerTwist S U) = -polyakovLoop γ U := by
  unfold polyakovLoop
  rw [loopHolonomy_centerTwist, negOne_pow_odd hOdd, halfTr_negOne_mul]

/-- General vanishing of any center-odd observable under the physical Wilson measure. -/
theorem wilsonMeasure_integral_eq_zero_of_center_odd
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (μH : Measure SU2) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    (f : GaugeConfig L.E → ℝ)
    (hf : AEStronglyMeasurable f (prodHaarMeasure L.E μH))
    (hodd : ∀ U, f (centerTwist S U) = -f U) :
    ∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) = 0 := by
  have hinv := integral_wilsonMeasure_centerTwist_invariant β L S hS μH f hf
  have hneg :
      ∫ U, f (centerTwist S U) ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) =
        -(∫ U, f U ∂(wilsonMeasure β L (prodHaarMeasure L.E μH))) := by
    have hfun : (fun U => f (centerTwist S U)) = fun U => -f U := funext hodd
    rw [hfun, integral_neg]
  linarith

/-- **Exact Polyakov Loop Vanishing on the Continuous Physical `SU(2)` Wilson Measure:**
    Under any center cut `S` (`IsCenterCut L S`) and any odd-crossing loop `γ`
    (`Odd (crossingCount S γ)`), for ALL couplings `β : ℝ`,
    `∫ U, polyakovLoop γ U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0`. -/
theorem polyakov_loop_expect_zero
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (γ : List (Fin L.E × Bool)) (hOdd : Odd (crossingCount S γ)) :
    ∫ U, polyakovLoop γ U ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0 :=
  wilsonMeasure_integral_eq_zero_of_center_odd β L S hS canonicalHaarSU2
    (polyakovLoop γ) (continuous_polyakovLoop γ).aestronglyMeasurable
    (polyakovLoop_centerTwist_odd S γ hOdd)

/-- **Exact Center Superselection (`Z₂`-Odd × `Z₂`-Even Vanishing):**
    On the continuous physical `SU(2)` Wilson measure, every odd-crossing Polyakov loop
    has zero correlation with every center-even observable `O` (such as plaquettes,
    contractible Wilson loops, glueball operators, or the Wilson action). -/
theorem center_superselection_odd_even_zero
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (γ : List (Fin L.E × Bool)) (hOdd : Odd (crossingCount S γ))
    (O : GaugeConfig L.E → ℝ)
    (hO_meas : AEStronglyMeasurable O (prodHaarMeasure L.E canonicalHaarSU2))
    (hO_even : ∀ U, O (centerTwist S U) = O U) :
    ∫ U, polyakovLoop γ U * O U
      ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0 := by
  refine wilsonMeasure_integral_eq_zero_of_center_odd β L S hS canonicalHaarSU2
    (fun U => polyakovLoop γ U * O U)
    ((continuous_polyakovLoop γ).aestronglyMeasurable.mul hO_meas) ?_
  intro U
  rw [polyakovLoop_centerTwist_odd S γ hOdd U, hO_even U]
  ring

/-- The σ-algebra generated by the full vector of plaquette holonomies. -/
abbrev plaquetteHolonomySigma (L : FiniteLattice) : MeasurableSpace (GaugeConfig L.E) :=
  MeasurableSpace.comap (fun U p => plaqHolonomy L U p) inferInstance

theorem plaquetteHolonomySigma_le (L : FiniteLattice) :
    plaquetteHolonomySigma L ≤ (inferInstance : MeasurableSpace (GaugeConfig L.E)) :=
  (measurable_pi_lambda _ fun p => (continuous_plaqHolonomy L p).measurable).comap_le

/-- If a measure-preserving symmetry fixes the entire plaquette field and negates
    an integrable observable, the conditional expectation on that field vanishes. -/
theorem condExp_plaquetteHolonomy_eq_zero_of_odd
    {L : FiniteLattice} {μ : Measure (GaugeConfig L.E)} [IsFiniteMeasure μ]
    {T : GaugeConfig L.E → GaugeConfig L.E} (hT : MeasurePreserving T μ μ)
    (hP : ∀ U p, plaqHolonomy L (T U) p = plaqHolonomy L U p)
    {f : GaugeConfig L.E → ℝ} (hf : Measurable f) (hInt : Integrable f μ)
    (hOdd : ∀ U, f (T U) = -f U) :
    μ[f | plaquetteHolonomySigma L] =ᵐ[μ] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (plaquetteHolonomySigma_le L) hInt
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) (fun A hA _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable
  have hA' := plaquetteHolonomySigma_le L A hA
  have hmem (U : GaugeConfig L.E) : T U ∈ A ↔ U ∈ A := by
    obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    change (fun p => plaqHolonomy L (T U) p) ∈ B ↔ (fun p => plaqHolonomy L U p) ∈ B
    simp only [hP]
  change (∫ _ in A, (0 : ℝ) ∂μ) = ∫ U in A, f U ∂μ
  rw [integral_zero, ← integral_indicator hA']
  have hInv : (∫ U, A.indicator f U ∂μ) = ∫ U, A.indicator f (T U) ∂μ := by
    conv_lhs => rw [← hT.map_eq]
    exact integral_map hT.measurable.aemeasurable
      (hf.indicator hA').aestronglyMeasurable
  have hNeg : (fun U => A.indicator f (T U)) = fun U => -A.indicator f U := by
    funext U
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem ((hmem U).mpr hU), Set.indicator_of_mem hU, hOdd U]
    · rw [Set.indicator_of_notMem (mt (hmem U).mp hU), Set.indicator_of_notMem hU, neg_zero]
  rw [hNeg, integral_neg] at hInv
  linarith

/-- On the canonical Wilson law, a continuous nonzero observable whose conditional
    predictor vanishes admits no almost-everywhere plaquette-measurable representative. -/
theorem not_ae_eq_plaquette_measurable_of_condExp_zero
    (β : ℝ) (L : FiniteLattice) {f : GaugeConfig L.E → ℝ}
    (hf : Continuous f) (hne : f ≠ 0)
    (g : GaugeConfig L.E → ℝ) (hg : Measurable[plaquetteHolonomySigma L] g) :
    let μ := wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)
    Integrable f μ → μ[f | plaquetteHolonomySigma L] =ᵐ[μ] 0 → ¬ f =ᵐ[μ] g := by
  let μ₀ := prodHaarMeasure L.E canonicalHaarSU2
  let μ := wilsonMeasure β L μ₀
  change Integrable f μ → μ[f | plaquetteHolonomySigma L] =ᵐ[μ] 0 → ¬ f =ᵐ[μ] g
  intro hInt hCondZero h
  have hgInt := hInt.congr h
  have hCond := condExp_congr_ae (m := plaquetteHolonomySigma L) h
  rw [condExp_of_stronglyMeasurable (plaquetteHolonomySigma_le L) hg.stronglyMeasurable hgInt]
    at hCond
  have hZero := h.trans (hCond.symm.trans hCondZero)
  have hAC : μ₀ ≪ μ := by
    refine (withDensity_absolutelyContinuous'
      (continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun U =>
        (ENNReal.ofReal_pos.mpr (wilsonBoltzmann_pos β L U)).ne')).trans ?_
    exact Measure.absolutelyContinuous_smul
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  letI : canonicalHaarSU2.IsOpenPosMeasure := by
    unfold canonicalHaarSU2
    infer_instance
  letI : μ₀.IsOpenPosMeasure := by
    unfold μ₀ prodHaarMeasure
    infer_instance
  exact hne (Measure.eq_of_ae_eq (hAC.ae_eq hZero) hf continuous_const)

/-- Connected covariance `Cov_{β,L}(f, g) = ⟨f g⟩_{β,L} - ⟨f⟩_{β,L} ⟨g⟩_{β,L}` under
    the physical Wilson measure `wilsonMeasure β L μ_prod`. -/
def wilsonCov (β : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    (f g : GaugeConfig L.E → ℝ) : ℝ :=
  (∫ U, f U * g U ∂(wilsonMeasure β L μ_prod)) -
    (∫ U, f U ∂(wilsonMeasure β L μ_prod)) * (∫ U, g U ∂(wilsonMeasure β L μ_prod))

/-- **Exact Polyakov Two-Point Connected Covariance Identity:**
    For any two odd-crossing Polyakov loops `γ₁, γ₂`, their connected covariance under
    the physical `SU(2)` Wilson measure equals their uncentered two-point expectation
    `∫ U, polyakovLoop γ₁ U * polyakovLoop γ₂ U ∂(wilsonMeasure ...)`. -/
theorem polyakov_two_point_cov_eq_expect
    (β : ℝ) (L : FiniteLattice) (S : Finset (Fin L.E)) (hS : IsCenterCut L S)
    (γ₁ γ₂ : List (Fin L.E × Bool))
    (hOdd₁ : Odd (crossingCount S γ₁)) (hOdd₂ : Odd (crossingCount S γ₂)) :
    wilsonCov β L (prodHaarMeasure L.E canonicalHaarSU2) (polyakovLoop γ₁) (polyakovLoop γ₂) =
      ∫ U, polyakovLoop γ₁ U * polyakovLoop γ₂ U
        ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) := by
  unfold wilsonCov
  rw [polyakov_loop_expect_zero β L S hS γ₁ hOdd₁,
      polyakov_loop_expect_zero β L S hS γ₂ hOdd₂]
  ring

-- ============================================================================
-- Section 4: Concrete Periodic Temporal-Cut Lattice Witness
-- ============================================================================

/-- Concrete periodic temporal cylinder `L_per` with `V = 4` vertices
    `(t, x) ∈ {0, 1} × {0, 1}` (`0 = (0,0), 1 = (0,1), 2 = (1,0), 3 = (1,1)`),
    `E = 6` directed links (2 spatial links `0, 1`; 2 temporal links `2, 3` from `t=0` to `t=1`;
    2 periodic temporal wrap links `4, 5` from `t=1` to `t=0`), and `P = 2` closed
    spacetime plaquettes. -/
def periodicTemporalCylinder : FiniteLattice where
  V := 4
  E := 6
  P := 2
  src := ![0, 2, 0, 1, 2, 3]
  dst := ![1, 3, 2, 3, 0, 1]
  plaqEdges := ![
    ![0, 3, 1, 2],
    ![1, 5, 0, 4]
  ]
  plaqSigns := ![
    ![true, true, false, false],
    ![true, true, false, false]
  ]
  plaqClosed := by
    intro p
    fin_cases p <;> decide

/-- Co-dimension-1 temporal cut `S_t = {2, 3}` consisting of all temporal links
    from timeslice `t = 0` to `t = 1`. -/
def temporalCut : Finset (Fin periodicTemporalCylinder.E) :=
  {⟨2, by decide⟩, ⟨3, by decide⟩}

/-- Closed temporal Polyakov loop at spatial site `x = 0`: `0 → 2 → 0`. -/
def polyakovPathX0 : List (Fin periodicTemporalCylinder.E × Bool) :=
  [(⟨2, by decide⟩, true), (⟨4, by decide⟩, true)]

/-- Closed temporal Polyakov loop at spatial site `x = 1`: `1 → 3 → 1`. -/
def polyakovPathX1 : List (Fin periodicTemporalCylinder.E × Bool) :=
  [(⟨3, by decide⟩, true), (⟨5, by decide⟩, true)]

theorem isCenterCut_periodicTemporalCylinder :
    IsCenterCut periodicTemporalCylinder temporalCut := by
  intro p
  fin_cases p
  · refine ⟨1, ?_⟩
    simp [plaqCrossingCount, periodicTemporalCylinder, temporalCut]
    decide
  · refine ⟨0, ?_⟩
    simp [plaqCrossingCount, periodicTemporalCylinder, temporalCut]
    decide

theorem odd_crossingCount_polyakovPathX0 :
    Odd (crossingCount temporalCut polyakovPathX0) := by
  refine ⟨0, ?_⟩
  simp [crossingCount, temporalCut, polyakovPathX0]

theorem odd_crossingCount_polyakovPathX1 :
    Odd (crossingCount temporalCut polyakovPathX1) := by
  refine ⟨0, ?_⟩
  simp [crossingCount, temporalCut, polyakovPathX1]

/-- **Unconditional Physical Witness — Polyakov Loop Vanishing on `periodicTemporalCylinder`:**
    For ALL couplings `β : ℝ`, the Polyakov loop at `x = 0` has exact expectation `0`
    under the physical continuous `SU(2)` Wilson measure on `periodicTemporalCylinder`. -/
theorem witness_polyakov_expect_zero (β : ℝ) :
    ∫ U, polyakovLoop polyakovPathX0 U
      ∂(wilsonMeasure β periodicTemporalCylinder
          (prodHaarMeasure periodicTemporalCylinder.E canonicalHaarSU2)) = 0 :=
  polyakov_loop_expect_zero β periodicTemporalCylinder temporalCut
    isCenterCut_periodicTemporalCylinder polyakovPathX0 odd_crossingCount_polyakovPathX0

/-- **Unconditional Physical Witness — Polyakov Two-Point Connected Covariance Identity:**
    For ALL couplings `β : ℝ`, the connected covariance of the two spatially separated
    Polyakov loops `polyakovPathX0` and `polyakovPathX1` on `periodicTemporalCylinder`
    equals their uncentered two-point expectation. -/
theorem witness_polyakov_two_point_cov_eq_expect (β : ℝ) :
    wilsonCov β periodicTemporalCylinder
      (prodHaarMeasure periodicTemporalCylinder.E canonicalHaarSU2)
      (polyakovLoop polyakovPathX0) (polyakovLoop polyakovPathX1) =
      ∫ U, polyakovLoop polyakovPathX0 U * polyakovLoop polyakovPathX1 U
        ∂(wilsonMeasure β periodicTemporalCylinder
            (prodHaarMeasure periodicTemporalCylinder.E canonicalHaarSU2)) :=
  polyakov_two_point_cov_eq_expect β periodicTemporalCylinder temporalCut
    isCenterCut_periodicTemporalCylinder polyakovPathX0 polyakovPathX1
    odd_crossingCount_polyakovPathX0 odd_crossingCount_polyakovPathX1

#print axioms condExp_plaquetteHolonomy_eq_zero_of_odd
#print axioms not_ae_eq_plaquette_measurable_of_condExp_zero

end

end MathIR.YM.SU2WilsonCenterSymmetry

#print axioms MathIR.YM.SU2WilsonCenterSymmetry.centerTwist_involutive
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.centerTwist_measurable
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.measurePreserving_centerTwist
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.plaqHolonomy_centerTwist
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.wilsonAction_centerTwist
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.wilsonBoltzmann_centerTwist
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.measurePreserving_centerTwist_wilsonMeasure
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.wilsonExpect_centerTwist_invariant
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop_centerTwist_odd
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.polyakov_loop_expect_zero
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.center_superselection_odd_even_zero
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.polyakov_two_point_cov_eq_expect
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.witness_polyakov_expect_zero
#print axioms MathIR.YM.SU2WilsonCenterSymmetry.witness_polyakov_two_point_cov_eq_expect
