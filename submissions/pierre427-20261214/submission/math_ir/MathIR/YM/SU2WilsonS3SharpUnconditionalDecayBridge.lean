/-
  MathIR/YM/SU2WilsonS3SharpUnconditionalDecayBridge.lean
  -------------------------------------------------------
  Unconditional 4D `SU(2)` Wilson Exponential Covariance Decay & `ℓ²` Interacting
  Efron–Stein / Poincaré Variance Bound for `|β| < 1 / 9` via Exact `S³` Covariance
  Geometry (`leanprover/lean4:v4.32.0`, targeted Mathlib submodules, zero `sorryAx`,
  zero `native_decide`, zero custom axioms, zero warnings).

  Constructive Yang–Mills Directive (Categories C & D — Priorities A, B & C):
  Pushes the completely unconditional 4D `SU(2)` Wilson exponential covariance decay
  and `ℓ²` interacting Efron–Stein variance threshold from `|β| < 1 / 18` to
  `|β| < 1 / 9 ≈ 0.11111` directly on the canonical product-Haar 4D periodic torus
  `torus4D N hN` (`N ≥ 3`), with ZERO global mixing, oscillation, variance, or
  energy hypotheses.

  Reuses existing verified physical primitives with zero duplication:
  - `MathIR.YM.SU2TiltedS3CovarianceMatrixBridge`: `tiltedExpect`,
    `su2_tiltedExpect_linear_shift_le_quarter_norm`
  - `MathIR.YM.SU2WilsonConditionalExpectationOperator`: `condExpectLink`,
    `condExpectLink_continuous`, `condExpectLink_update_self`, `wilsonCovCan`,
    `wilsonCovCan_condExpectLink_left`, `wilson_law_of_total_variance`, `condVarLink`,
    `linkOsc`, `linkOsc_condExpectLink_self`, `abs_sub_update_le_linkOsc`
  - `MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge`: `plaqHasLink`, `sharedPlaqCount`,
    `plaqSetDist`, `plaqBlockDist`, `plaqSetDist_eq_zero_of_mem`,
    `plaqSetDist_le_succ_of_sharedPlaq`, `plaqBlockDist_le_plaqSetDist`, `torus4D`,
    `torus4D_sum_sharedPlaqCount_le_18`
  - `MathIR.YM.SU2WilsonUnconditionalCovarianceDecay`: `globalOsc`,
    `globalOsc_le_sum_linkOsc`, `abs_wilsonCovCan_le_quarter_osc`, `sweepOff`,
    `wilsonCovCan_sweepOff_iter`, `distWeight`, `weightedOsc`
  - `MathIR.YM.SU2WilsonUnconditionalPoincareBridge`: `fullSweep`,
    `wilson_fullSweep_iterate_variance_decomp`, `condVarLink_le_quarter_linkOsc_sq`,
    `wilsonCovCan_le_quarter_totalOsc_sq`, `sweepCondVarSum`, `schur_l2_contraction`

  What IS formally proved in this module:
  1. **Simple-Plaquette Condition & Exact Staple-Sum Representation of `condExpectLink`:**
     - `SimplePlaquettes L`: every plaquette has 4 distinct edges (`Function.Injective (L.plaqEdges p)`).
     - `torus4D_simplePlaquettes`: `SimplePlaquettes (torus4D N hN)` for all `N ≥ 3`.
     - `plaqStaple L p i U : SU2` and `linkStapleSum β L i U : Quaternion ℝ`.
     - `condExpectLink_eq_tiltedExpect`: under `SimplePlaquettes L`,
       `condExpectLink β L i f U = tiltedExpect (linkStapleSum β L i U) (fun u => f (Function.update U i u))`.
  2. **Exact `2×` Sharper Single-Link Dobrushin Contraction (`linkOsc_condExpectLink_ne_s3_sharp`):**
     - Under `SimplePlaquettes L`, for every continuous `f` and `i ≠ j`:
       `linkOsc (condExpectLink β L i f) j ≤ linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i`.
  3. **Unconditional 4D Torus Exponential Covariance Decay & `ℓ²` Variance Bound for `|β| < 1 / 9`:**
     - `wilson_4d_torus_unconditional_covariance_exp_decay_s3_sharp`:
       for all `N ≥ 3`, all `β` with `0 < |β|` and `9 * |β| < 1`, and all continuous
       `F, G` supported on `A, B`:
       `0 < Real.log (1 / (9 * |β|))` and
       `|wilsonCovCan β (torus4D N hN) F G| ≤ (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * Real.exp (-Real.log (1 / (9 * |β|)) * (plaqBlockDist (torus4D N hN) A B : ℝ))`.
     - `wilson_4d_torus_unconditional_l2_variance_bound_s3_sharp`:
       for all `N ≥ 3`, all `β` with `9 * |β| < 1`, and all continuous `f`:
       `wilsonCovCan β (torus4D N hN) f f ≤ (1 / (4 * (1 - 9 * |β|) ^ 2)) * ∑ j : Fin (torus4D N hN).E, (linkOsc f j) ^ 2`.

  `what_it_does_not_establish`:
  - Applies strictly to the strong-coupling Dobrushin regime `|β| < 1 / 9` on finite
    4D periodic lattices `torus4D N hN` (`N ≥ 3`); intermediate and weak coupling
    (`|β| ≥ 1 / 9`), infinite-volume thermodynamic limit construction, continuum
    scaling `a → 0`, replacing `(linkOsc f j)^2` by the `L²` Riemannian gradient energy,
    and Osterwalder–Schrader continuum mass-gap reconstruction remain open.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2TiltedS3CovarianceMatrixBridge
import MathIR.YM.SU2WilsonConditionalExpectationOperator
import MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge
import MathIR.YM.SU2WilsonUnconditionalCovarianceDecay
import MathIR.YM.SU2WilsonUnconditionalPoincareBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2TiltedS3CovarianceMatrix
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge hiding sharedPlaqCount
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay hiding sweepList sweepDrop sweepList_continuous
open MathIR.YM.SU2WilsonUnconditionalPoincareBridge hiding sweepList sweepDrop sweepList_continuous

namespace MathIR.YM.SU2WilsonS3SharpUnconditionalDecay

noncomputable section

-- ============================================================================
-- Section 1: Simple-Plaquette Condition & Exact Staple-Sum Representation
-- ============================================================================

/-- Every plaquette of `L` has four pairwise distinct boundary edges (no link appears
    more than once in the same plaquette). -/
def SimplePlaquettes (L : FiniteLattice) : Prop :=
  ∀ p : Fin L.P, Function.Injective (L.plaqEdges p)

private lemma planeDirs_fst_ne_snd (q : Fin 6) : (planeDirs q).1 ≠ (planeDirs q).2 := by
  fin_cases q <;> decide

/-- Every 4D periodic hypercubic torus `torus4D N hN` (`N ≥ 3`) has simple plaquettes. -/
theorem torus4D_simplePlaquettes (N : ℕ) (hN : 3 ≤ N) :
    SimplePlaquettes (torus4D N hN) := by
  intro p r₁ r₂ h
  set x : Site4 N := ((plaqEquiv N).symm p).1
  set q : Fin 6 := ((plaqEquiv N).symm p).2
  set μ : Fin 4 := (planeDirs q).1
  set ν : Fin 4 := (planeDirs q).2
  have hμν : μ ≠ ν := planeDirs_fst_ne_snd q
  have hshift_μ : shiftSite (by omega) x μ ≠ x := shiftSite_ne_self (by omega) x μ
  have hshift_ν : shiftSite (by omega) x ν ≠ x := shiftSite_ne_self (by omega) x ν
  fin_cases r₁ <;> fin_cases r₂
  · rfl
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj)
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hshift_ν (congrArg Prod.fst hinj).symm
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj)
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj).symm
  · rfl
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj).symm
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hshift_μ (congrArg Prod.fst hinj)
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hshift_ν (congrArg Prod.fst hinj)
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj)
  · rfl
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj)
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj).symm
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hshift_μ (congrArg Prod.fst hinj).symm
  · exfalso
    have hinj := (linkEquiv N).injective h
    exact hμν (congrArg Prod.snd hinj).symm
  · rfl

/-- Oriented unit-quaternion staple of plaquette `p` relative to link `i` at configuration `U`.
    Whenever `L` has simple plaquettes and `plaqHasLink L p i = true`, this unit quaternion
    is independent of `U i` and satisfies
    `halfTr (plaqHolonomy L (Function.update U i u) p) = (u.val * (plaqStaple L p i U).val).re`. -/
def plaqStaple (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) (U : GaugeConfig L.E) : SU2 :=
  let b0 := orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0)
  let b1 := orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)
  let b2 := orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2)
  let b3 := orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)
  if L.plaqEdges p 0 = i then
    let s := b1 * b2 * b3
    if L.plaqSigns p 0 then s else s⁻¹
  else if L.plaqEdges p 1 = i then
    let s := b2 * b3 * b0
    if L.plaqSigns p 1 then s else s⁻¹
  else if L.plaqEdges p 2 = i then
    let s := b3 * b0 * b1
    if L.plaqSigns p 2 then s else s⁻¹
  else if L.plaqEdges p 3 = i then
    let s := b0 * b1 * b2
    if L.plaqSigns p 3 then s else s⁻¹
  else 1

private lemma halfTr_oriented_mul (u s : SU2) (sign : Bool) :
    halfTr ((if sign then u else u⁻¹) * s) =
      (u.val * (if sign then s else s⁻¹).val).re := by
  cases sign with
  | true =>
    simp [halfTr]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← halfTr_inv (u⁻¹ * s), mul_inv_rev, inv_inv, halfTr_mul_comm]
    simp [halfTr]

/-- Exact staple factorization of a single plaquette trace under `SimplePlaquettes L`. -/
theorem halfTr_plaqHolonomy_update_eq_mul_re (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (p : Fin L.P) (i : Fin L.E)
    (hp : plaqHasLink L p i = true) (U : GaugeConfig L.E) (u : SU2) :
    halfTr (plaqHolonomy L (Function.update U i u) p) =
      (u.val * (plaqStaple L p i U).val).re := by
  have hinj := hSimple p
  have h01 : L.plaqEdges p 0 ≠ L.plaqEdges p 1 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have h02 : L.plaqEdges p 0 ≠ L.plaqEdges p 2 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have h03 : L.plaqEdges p 0 ≠ L.plaqEdges p 3 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have h12 : L.plaqEdges p 1 ≠ L.plaqEdges p 2 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have h13 : L.plaqEdges p 1 ≠ L.plaqEdges p 3 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have h23 : L.plaqEdges p 2 ≠ L.plaqEdges p 3 := fun h => by
    have := hinj h; exact absurd this (by decide)
  have horient_ne : ∀ (e : Fin L.E) (s : Bool), e ≠ i →
      orientedLink (Function.update U i u) e s = orientedLink U e s := by
    intro e s hne
    simp [orientedLink, Function.update_of_ne hne]
  have horient_eq : ∀ (s : Bool),
      orientedLink (Function.update U i u) i s = if s then u else u⁻¹ := by
    intro s
    simp [orientedLink]
  rcases (plaqHasLink_eq_true_iff L p i).mp hp with h0 | h1 | h2 | h3
  · have h1' : L.plaqEdges p 1 ≠ i := by rw [← h0]; exact h01.symm
    have h2' : L.plaqEdges p 2 ≠ i := by rw [← h0]; exact h02.symm
    have h3' : L.plaqEdges p 3 ≠ i := by rw [← h0]; exact h03.symm
    unfold plaqHolonomy plaqStaple
    rw [if_pos h0, horient_ne _ _ h1', horient_ne _ _ h2', horient_ne _ _ h3', h0, horient_eq]
    rw [mul_assoc, mul_assoc, ← mul_assoc (orientedLink U (L.plaqEdges p 1) _)]
    exact halfTr_oriented_mul u _ (L.plaqSigns p 0)
  · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h1]; exact h01
    have h2' : L.plaqEdges p 2 ≠ i := by rw [← h1]; exact h12.symm
    have h3' : L.plaqEdges p 3 ≠ i := by rw [← h1]; exact h13.symm
    unfold plaqHolonomy plaqStaple
    rw [if_neg h0', if_pos h1, horient_ne _ _ h0', horient_ne _ _ h2', horient_ne _ _ h3', h1,
      horient_eq]
    have hcyc :
        orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
          (if L.plaqSigns p 1 then u else u⁻¹) *
          orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2) *
          orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3) =
        orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
          ((if L.plaqSigns p 1 then u else u⁻¹) *
            (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2) *
              orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))) := by
      simp [mul_assoc]
    rw [hcyc, halfTr_mul_comm, mul_assoc]
    exact halfTr_oriented_mul u _ (L.plaqSigns p 1)
  · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h2]; exact h02
    have h1' : L.plaqEdges p 1 ≠ i := by rw [← h2]; exact h12
    have h3' : L.plaqEdges p 3 ≠ i := by rw [← h2]; exact h23.symm
    unfold plaqHolonomy plaqStaple
    rw [if_neg h0', if_neg h1', if_pos h2, horient_ne _ _ h0', horient_ne _ _ h1',
      horient_ne _ _ h3', h2, horient_eq]
    have hcyc :
        orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
          orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1) *
          (if L.plaqSigns p 2 then u else u⁻¹) *
          orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3) =
        (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
          orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)) *
          ((if L.plaqSigns p 2 then u else u⁻¹) *
            orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)) := by
      simp [mul_assoc]
    rw [hcyc, halfTr_mul_comm, mul_assoc, ← mul_assoc (orientedLink U (L.plaqEdges p 3) _)]
    exact halfTr_oriented_mul u _ (L.plaqSigns p 2)
  · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h3]; exact h03
    have h1' : L.plaqEdges p 1 ≠ i := by rw [← h3]; exact h13
    have h2' : L.plaqEdges p 2 ≠ i := by rw [← h3]; exact h23
    unfold plaqHolonomy plaqStaple
    rw [if_neg h0', if_neg h1', if_neg h2', if_pos h3, horient_ne _ _ h0', horient_ne _ _ h1',
      horient_ne _ _ h2', h3, horient_eq]
    rw [halfTr_mul_comm]
    exact halfTr_oriented_mul u _ (L.plaqSigns p 3)

/-- If plaquette `p` does not contain link `j`, then `plaqStaple L p i U` is independent
    of link `j`. -/
lemma plaqStaple_update_of_not_uses (L : FiniteLattice) (p : Fin L.P) (i j : Fin L.E)
    (hno : plaqHasLink L p j = false) (U : GaugeConfig L.E) (v : SU2) :
    plaqStaple L p i (Function.update U j v) = plaqStaple L p i U := by
  have hne : L.plaqEdges p 0 ≠ j ∧ L.plaqEdges p 1 ≠ j ∧
      L.plaqEdges p 2 ≠ j ∧ L.plaqEdges p 3 ≠ j := by
    have h := (plaqUsesLink_eq_false_iff L p j).mp hno
    exact h
  rcases hne with ⟨h0, h1, h2, h3⟩
  unfold plaqStaple orientedLink
  simp only [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

/-- Total quaternion staple sum `W_i(U) = ∑_{p ∋ i} β • staple(p, i, U)` acting on link `i`. -/
def linkStapleSum (β : ℝ) (L : FiniteLattice) (i : Fin L.E) (U : GaugeConfig L.E) :
    Quaternion ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i), β • (plaqStaple L p i U).val

private lemma quaternion_re_sum {α : Type*} (s : Finset α) (f : α → Quaternion ℝ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

private lemma mul_linkStapleSum_re (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (i : Fin L.E) (U : GaugeConfig L.E) (u : SU2) :
    (u.val * linkStapleSum β L i U).re =
      β * ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
        halfTr (plaqHolonomy L (Function.update U i u) p) := by
  unfold linkStapleSum
  rw [Finset.mul_sum, quaternion_re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hhas : plaqHasLink L p i = true := (Finset.mem_filter.mp hp).2
  rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul,
    halfTr_plaqHolonomy_update_eq_mul_re L hSimple p i hhas U u]

private lemma plaqHolonomy_update_of_not_has (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E)
    (hno : plaqHasLink L p i = false) (U : GaugeConfig L.E) (u : SU2) :
    plaqHolonomy L (Function.update U i u) p = plaqHolonomy L U p := by
  rcases (plaqUsesLink_eq_false_iff L p i).mp hno with ⟨h0, h1, h2, h3⟩
  unfold plaqHolonomy orientedLink
  simp [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

/-- **Exact Staple-Sum Representation of `condExpectLink`:**
    under `SimplePlaquettes L`, the single-link conditional expectation `condExpectLink β L i f U`
    on the canonical Wilson probability space equals the exact tilted `S³` expectation
    `tiltedExpect (linkStapleSum β L i U) (fun u => f (Function.update U i u))`. -/
theorem condExpectLink_eq_tiltedExpect (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (i : Fin L.E)
    (f : GaugeConfig L.E → ℝ) (U : GaugeConfig L.E) :
    condExpectLink β L i f U =
      tiltedExpect (linkStapleSum β L i U) (fun u => f (Function.update U i u)) := by
  set C_off : ℝ :=
    β * ∑ p ∈ Finset.univ.filter (fun p => ¬plaqHasLink L p i = true),
      halfTr (plaqHolonomy L U p)
  have hboltz : ∀ u : SU2,
      wilsonBoltzmann β L (Function.update U i u) =
        Real.exp C_off * Real.exp ((u.val * linkStapleSum β L i U).re) := by
    intro u
    unfold wilsonBoltzmann wilsonAction
    rw [← Real.exp_add]
    congr 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.P)))
      (p := fun p => plaqHasLink L p i = true)
      (f := fun p => halfTr (plaqHolonomy L (Function.update U i u) p))).symm
    rw [hsplit, mul_add, add_comm]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfalse : plaqHasLink L p i = false :=
        Bool.eq_false_iff.mpr (Finset.mem_filter.mp hp).2
      rw [plaqHolonomy_update_of_not_has L p i hfalse U u]
    · exact (mul_linkStapleSum_re β L hSimple i U u).symm
  unfold condExpectLink condZLink tiltedExpect tiltedZ
  have hnum :
      (∫ u, f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) =
        Real.exp C_off *
          ∫ u, f (Function.update U i u) * Real.exp ((u.val * linkStapleSum β L i U).re) ∂canonicalHaarSU2 := by
    have hpt :
        (fun u : SU2 => f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u)) =
        fun u => Real.exp C_off * (f (Function.update U i u) * Real.exp ((u.val * linkStapleSum β L i U).re)) := by
      funext u
      rw [hboltz u]
      ring
    rw [hpt, integral_const_mul]
  have hden :
      (∫ u, wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) =
        Real.exp C_off * ∫ u, Real.exp ((u.val * linkStapleSum β L i U).re) ∂canonicalHaarSU2 := by
    have hpt :
        (fun u : SU2 => wilsonBoltzmann β L (Function.update U i u)) =
        fun u => Real.exp C_off * Real.exp ((u.val * linkStapleSum β L i U).re) := by
      funext u
      exact hboltz u
    rw [hpt, integral_const_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (Real.exp_pos C_off).ne'

-- ============================================================================
-- Section 2: Exact `2×` Sharper Single-Link Dobrushin Contraction
-- ============================================================================

private lemma abs_tiltedExpect_le (W : Quaternion ℝ) {h : SU2 → ℝ} (hh : Continuous h)
    {C : ℝ} (hC : ∀ u : SU2, |h u| ≤ C) :
    |tiltedExpect W h| ≤ C := by
  have hZpos : 0 < tiltedZ W := tiltedZ_pos W
  unfold tiltedExpect
  rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  have hint_abs : Integrable (fun u : SU2 => |h u * Real.exp ((u.val * W).re)|) canonicalHaarSU2 :=
    ((hh.mul (continuous_tiltedWeight W)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun u : SU2 => C * Real.exp ((u.val * W).re)) canonicalHaarSU2 :=
    (continuous_const.mul (continuous_tiltedWeight W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    |∫ u, h u * Real.exp ((u.val * W).re) ∂canonicalHaarSU2|
        ≤ ∫ u, |h u * Real.exp ((u.val * W).re)| ∂canonicalHaarSU2 := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (f := fun u : SU2 => h u * Real.exp ((u.val * W).re)) (μ := canonicalHaarSU2))
    _ ≤ ∫ u, C * Real.exp ((u.val * W).re) ∂canonicalHaarSU2 := by
          refine integral_mono hint_abs hint_rhs fun u => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le
    _ = C * tiltedZ W := by
          rw [integral_const_mul]
          rfl

private lemma sqrt_normSq_linkStapleSum_sub_le (β : ℝ) (L : FiniteLattice)
    (i j : Fin L.E) (U : GaugeConfig L.E) (u v : SU2) :
    Real.sqrt (linkStapleSum β L i (Function.update U j u) -
        linkStapleSum β L i (Function.update U j v)).normSq ≤
      2 * |β| * (sharedPlaqCount L i j : ℝ) := by
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  have hsqrt :
      Real.sqrt (linkStapleSum β L i U₁ - linkStapleSum β L i U₂).normSq =
        ‖linkStapleSum β L i U₁ - linkStapleSum β L i U₂‖ := by
    rw [Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
  rw [hsqrt]
  have hdiff :
      linkStapleSum β L i U₁ - linkStapleSum β L i U₂ =
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
          β • ((plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val) := by
    unfold linkStapleSum
    rw [← Finset.sum_sub_distrib]
    have hfilt :
        Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i && plaqHasLink L p j) =
          (Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i = true)).filter
            (fun p : Fin L.P => plaqHasLink L p j = true) := by
      ext p; simp [Bool.and_eq_true]
    have hsub_smul :
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
          (β • (plaqStaple L p i U₁).val - β • (plaqStaple L p i U₂).val) =
        ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
          β • ((plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val) := by
      refine Finset.sum_congr rfl fun p _ => (smul_sub β _ _).symm
    rw [hsub_smul, hfilt]
    symm
    refine Finset.sum_filter_of_ne fun p _ hne => ?_
    by_contra hnot
    have hfalse : plaqHasLink L p j = false := Bool.eq_false_iff.mpr hnot
    have h1 := plaqStaple_update_of_not_uses L p i j hfalse U u
    have h2 := plaqStaple_update_of_not_uses L p i j hfalse U v
    exact hne (by simp [U₁, U₂, h1, h2])
  rw [hdiff]
  calc
    ‖∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
        β • ((plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val)‖
        ≤ ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
            ‖β • ((plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
            (2 * |β|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hsub : ‖(plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val‖ ≤ 2 := by
            calc
              ‖(plaqStaple L p i U₁).val - (plaqStaple L p i U₂).val‖
                  ≤ ‖(plaqStaple L p i U₁).val‖ + ‖(plaqStaple L p i U₂).val‖ := norm_sub_le _ _
              _ = 1 + 1 := by rw [SU2.norm_val, SU2.norm_val]
              _ = 2 := by norm_num
          have hmul := mul_le_mul_of_nonneg_left hsub (abs_nonneg β)
          linarith
    _ = ((Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card : ℝ) *
          (2 * |β|) := by
          simp
    _ = 2 * |β| * (sharedPlaqCount L i j : ℝ) := by
          have hcard :
              (Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card =
                sharedPlaqCount L i j := rfl
          rw [hcard]
          ring

/-- **EXACT `2×` SHARPER SINGLE-LINK DOBRUSHIN CONTRACTION (`linkOsc_condExpectLink_ne_s3_sharp`):**
    Under `SimplePlaquettes L`, for every coupling `β : ℝ`, every pair of distinct links `i ≠ j`,
    and every continuous observable `f : GaugeConfig L.E → ℝ`:
      `linkOsc (condExpectLink β L i f) j ≤ linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i`.

    Uses the exact `S³` spectral variance ceiling (`su2_tiltedExpect_linear_shift_le_quarter_norm`)
    to cut the Dobrushin coupling constant in half compared to abstract Popoviciu. -/
theorem linkOsc_condExpectLink_ne_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) {i j : Fin L.E} (hij : i ≠ j)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    linkOsc (condExpectLink β L i f) j ≤
      linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
  refine linkOsc_le_of_forall j fun U u v => ?_
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  set W₁ := linkStapleSum β L i U₁
  set W₂ := linkStapleSum β L i U₂
  set g₁ : SU2 → ℝ := fun w => f (Function.update U₁ i w)
  set g₂ : SU2 → ℝ := fun w => f (Function.update U₂ i w)
  have hg₁_cont : Continuous g₁ := hf.comp (continuous_update_link i U₁)
  have hg₂_cont : Continuous g₂ := hf.comp (continuous_update_link i U₂)
  rw [condExpectLink_eq_tiltedExpect β L hSimple i f U₁,
      condExpectLink_eq_tiltedExpect β L hSimple i f U₂]
  have htri :
      |tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂| ≤
        |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| + |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| := by
    have hsplit : tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂ =
        (tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂) + (tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂) := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  have hterm1 : |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| ≤ linkOsc f j := by
    rw [← tiltedExpect_sub W₁ hg₁_cont hg₂_cont]
    refine abs_tiltedExpect_le W₁ (hg₁_cont.sub hg₂_cont) fun w => ?_
    change |g₁ w - g₂ w| ≤ linkOsc f j
    dsimp only [g₁, g₂, U₁, U₂]
    rw [Function.update_comm hij.symm u w U, Function.update_comm hij.symm v w U]
    exact abs_sub_update_le_linkOsc hf j (Function.update U i w) u v
  have hosc_g₂ : ∀ w₁ w₂ : SU2, |g₂ w₁ - g₂ w₂| ≤ linkOsc f i := fun w₁ w₂ =>
    abs_sub_update_le_linkOsc hf i U₂ w₁ w₂
  have hterm2 :
      |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| ≤
        ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
    have hshift := su2_tiltedExpect_linear_shift_le_quarter_norm W₁ W₂ hg₂_cont hosc_g₂
    have hnorm := sqrt_normSq_linkStapleSum_sub_le β L i j U u v
    have hosc_nn : 0 ≤ linkOsc f i := linkOsc_nonneg hf i
    calc
      |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂|
          ≤ (1 / 4 : ℝ) * Real.sqrt (W₁ - W₂).normSq * linkOsc f i := hshift
      _ ≤ (1 / 4 : ℝ) * (2 * |β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
            gcongr
      _ = ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by ring
  linarith

-- ============================================================================
-- Section 3: Unconditional Exponential Covariance Decay for `|β| < 1 / 9`
-- ============================================================================

private lemma sum_sharedPlaq_half_distWeight_le (β : ℝ) (L : FiniteLattice) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {i : Fin L.E}
    (hρ_i : (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (T : Finset (Fin L.E)) (hT : T ⊆ Finset.univ.erase i) :
    ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
      (ρ / r) * distWeight L B r i := by
  have hterm : ∀ j ∈ T,
      ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
        ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) := by
    intro j _
    by_cases h0 : sharedPlaqCount L i j = 0
    · simp [h0]
    · have hpos : 0 < sharedPlaqCount L i j := Nat.pos_of_ne_zero h0
      exact mul_le_mul_of_nonneg_left
        (distWeight_le_inv_mul_of_sharedPlaq L B hr0 hr1 hpos)
        (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  calc
    ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j
        ≤ ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
              (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) *
          (r⁻¹ * distWeight L B r i) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ρ * (r⁻¹ * distWeight L B r i) :=
          mul_le_mul_of_nonneg_right hρ_i
            (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = (ρ / r) * distWeight L B r i := by
          rw [div_eq_mul_inv, mul_assoc]

private lemma weightedOsc_condExpectLink_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (i : Fin L.E) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (condExpectLink β L i f) +
        (1 - ρ / r) * (linkOsc f i * distWeight L B r i) ≤
      weightedOsc L B r f := by
  unfold weightedOsc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      linkOsc_condExpectLink_self, zero_mul, zero_add]
  have hsum_er :
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
        (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
          (ρ / r) * (linkOsc f i * distWeight L B r i) := by
    calc
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j
          ≤ ∑ j ∈ Finset.univ.erase i,
              (linkOsc f j * distWeight L B r j +
                (((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have hosc := linkOsc_condExpectLink_ne_s3_sharp β L hSimple hij hf
            have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
            linarith
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (∑ j ∈ Finset.univ.erase i,
              ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            ((ρ / r) * distWeight L B r i) * linkOsc f i :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right
                (sum_sharedPlaq_half_distWeight_le β L B hr0 hr1 (hρ i)
                  (Finset.univ.erase i) Finset.Subset.rfl)
                (linkOsc_nonneg hf i))
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
  have hsplit_f :
      ∑ j : Fin L.E, linkOsc f j * distWeight L B r j =
        linkOsc f i * distWeight L B r i +
          ∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  linarith

private lemma weightedOsc_sweepList_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (SU2WilsonUnconditionalCovarianceDecay.sweepList β L ls f) +
        (1 - ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls f ≤
      weightedOsc L B r f := by
  induction ls generalizing f with
  | nil => simp [SU2WilsonUnconditionalCovarianceDecay.sweepList,
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop]
  | cons i is ih =>
    unfold SU2WilsonUnconditionalCovarianceDecay.sweepList
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop
    have h1 := ih (condExpectLink_continuous β L i hf)
    have h2 := weightedOsc_condExpectLink_le_s3_sharp β L hSimple B hr0 hr1 hρ i hf
    linarith

private lemma subset_weightedOsc_sweepList_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) (S : Finset (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∑ j ∈ S, linkOsc (SU2WilsonUnconditionalCovarianceDecay.sweepList β L ls f) j *
        distWeight L B r j ≤
      (∑ j ∈ S.filter (fun j => j ∉ ls), linkOsc f j * distWeight L B r j) +
        (ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls f := by
  induction ls generalizing f with
  | nil => simp [SU2WilsonUnconditionalCovarianceDecay.sweepList,
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop]
  | cons i is ih =>
    unfold SU2WilsonUnconditionalCovarianceDecay.sweepList
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop
    have hih := ih (condExpectLink_continuous β L i hf)
    set T : Finset (Fin L.E) := S.filter (fun j => j ∉ is)
    have hT_er : T.erase i = S.filter (fun j => j ∉ i :: is) := by
      ext j
      simp [T, and_left_comm]
    have hT_sub : T.erase i ⊆ Finset.univ.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    have hT_eq :
        ∑ j ∈ T, linkOsc (condExpectLink β L i f) j * distWeight L B r j =
          ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j := by
      by_cases hi : i ∈ T
      · rw [← Finset.add_sum_erase _ _ hi, linkOsc_condExpectLink_self, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem hi]
    have hT_bd :
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
          (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by
      calc
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j
            ≤ ∑ j ∈ T.erase i,
                (linkOsc f j * distWeight L B r j +
                  (((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) *
                    linkOsc f i) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              have hosc := linkOsc_condExpectLink_ne_s3_sharp β L hSimple hij hf
              have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
              linarith
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (∑ j ∈ T.erase i,
                ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              ((ρ / r) * distWeight L B r i) * linkOsc f i :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_right
                  (sum_sharedPlaq_half_distWeight_le β L B hr0 hr1 (hρ i) (T.erase i) hT_sub)
                  (linkOsc_nonneg hf i))
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
    rw [hT_eq, hT_er] at hih
    rw [hT_er] at hT_bd
    linarith

private lemma weightedOsc_sweepOff_step_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {h : GaugeConfig L.E → ℝ} (hh : Continuous h) :
    weightedOsc L B r (sweepOff β L B h) +
        (1 - ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r
          (Finset.univ.filter (fun i => i ∉ B)).toList h ≤
      weightedOsc L B r h ∧
    ∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
        linkOsc (sweepOff β L B h) i * distWeight L B r i ≤
      (ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r
        (Finset.univ.filter (fun i => i ∉ B)).toList h := by
  constructor
  · exact weightedOsc_sweepList_le_s3_sharp β L hSimple B hr0 hr1 hρ _ hh
  · have hsub := subset_weightedOsc_sweepList_le_s3_sharp β L hSimple B hr0 hr1 hρ
      (Finset.univ.filter (fun i => i ∉ B)).toList
      (Finset.univ.filter (fun i => i ∉ B)) hh
    have hempty :
        (Finset.univ.filter (fun i => i ∉ B)).filter
            (fun j => j ∉ (Finset.univ.filter (fun i => i ∉ B)).toList) = ∅ := by
      ext j
      simp
    rw [hempty] at hsub
    simpa [sweepOff] using hsub

private lemma exists_iter_offB_osc_lt_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (B : Finset (Fin L.E))
    {ρ r : ℝ} (hρ_nn : 0 ≤ ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ,
      (∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
          linkOsc ((sweepOff β L B)^[n] f) i) < ε ∧
      weightedOsc L B r ((sweepOff β L B)^[n] f) ≤ weightedOsc L B r f := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ_nn hρr
  have hα_lt : ρ / r < 1 := (div_lt_one hr0).mpr hρr
  have h1α_pos : 0 < 1 - ρ / r := sub_pos.mpr hα_lt
  set ls : List (Fin L.E) := (Finset.univ.filter (fun i => i ∉ B)).toList
  let h : ℕ → GaugeConfig L.E → ℝ := fun k => (sweepOff β L B)^[k] f
  let d : ℕ → ℝ := fun k => SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls (h k)
  have hh_cont : ∀ k, Continuous (h k) := fun k => sweepOff_iter_continuous β L B hf k
  have hd_nn : ∀ k, 0 ≤ d k := fun k =>
    SU2WilsonUnconditionalCovarianceDecay.sweepDrop_nonneg β L B hr0 ls (hh_cont k)
  have htel : ∀ N : ℕ,
      weightedOsc L B r (h N) + (1 - ρ / r) * (∑ k ∈ Finset.range N, d k) ≤
        weightedOsc L B r f := by
    intro N
    induction N with
    | zero => simp [h]
    | succ N ih =>
      have hstep := (weightedOsc_sweepOff_step_s3_sharp β L hSimple B hr0 hr1 hρ (hh_cont N)).1
      have hsucc : h (N + 1) = sweepOff β L B (h N) := Function.iterate_succ_apply' ..
      rw [hsucc, Finset.sum_range_succ, mul_add]
      linarith
  have hmon : ∀ N : ℕ, weightedOsc L B r (h N) ≤ weightedOsc L B r f := by
    intro N
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, d k := Finset.sum_nonneg fun k _ => hd_nn k
    have h1 := htel N
    nlinarith
  set wmin : ℝ := r ^ (L.E + 1)
  have hwmin_pos : 0 < wmin := pow_pos hr0 _
  set δ : ℝ := wmin * ε
  have hδ_pos : 0 < δ := mul_pos hwmin_pos hε
  have hex_k : ∃ k : ℕ, d k < δ := by
    by_contra hno
    have hge : ∀ k : ℕ, δ ≤ d k := fun k => le_of_not_gt fun hk => hno ⟨k, hk⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((weightedOsc L B r f / (1 - ρ / r)) / δ)
    have hsum_ge : (N : ℝ) * δ ≤ ∑ k ∈ Finset.range N, d k := by
      calc
        (N : ℝ) * δ = ∑ _k ∈ Finset.range N, δ := by simp
        _ ≤ ∑ k ∈ Finset.range N, d k := Finset.sum_le_sum fun k _ => hge k
    have hsum_le : ∑ k ∈ Finset.range N, d k ≤ weightedOsc L B r f / (1 - ρ / r) := by
      rw [le_div_iff₀' h1α_pos]
      have h1 := htel N
      have h2 := weightedOsc_nonneg L B hr0 (hh_cont N)
      linarith
    have hN_mul : weightedOsc L B r f / (1 - ρ / r) < (N : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp hN
    linarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨k + 1, ?_, hmon (k + 1)⟩
  have hsucc : h (k + 1) = sweepOff β L B (h k) := Function.iterate_succ_apply' ..
  have hstep2 := (weightedOsc_sweepOff_step_s3_sharp β L hSimple B hr0 hr1 hρ (hh_cont k)).2
  have hw_le :
      wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc (h (k + 1)) i) ≤
        ∑ i ∈ Finset.univ.filter (fun i => i ∉ B),
          linkOsc (h (k + 1)) i * distWeight L B r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdist_le : plaqSetDist L i B ≤ L.E + 1 := plaqSetDist_le_edges_succ L i B
    have hw_ge : wmin ≤ distWeight L B r i :=
      pow_le_pow_of_le_one hr0.le hr1 hdist_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hw_ge (linkOsc_nonneg (hh_cont (k + 1)) i)
  have hbound :
      wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc (h (k + 1)) i) < wmin * ε := by
    have hα_le : (ρ / r) * d k ≤ 1 * d k :=
      mul_le_mul_of_nonneg_right hα_lt.le (hd_nn k)
    rw [← hsucc] at hstep2
    dsimp [d, δ] at hk hα_le hstep2
    linarith
  exact lt_of_mul_lt_mul_left hbound hwmin_pos.le

private lemma wilson_unconditional_covariance_exp_decay_of_r_s3_sharp
    (β : ℝ) (L : FiniteLattice) (hSimple : SimplePlaquettes L) (A B : Finset (Fin L.E))
    {ρ r : ℝ} (hρ_nn : 0 ≤ ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    |wilsonCovCan β L F G| ≤
      (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
  have hr0 : 0 < r := lt_of_le_of_lt hρ_nn hρr
  have hG_nn : 0 ≤ globalOsc G := globalOsc_nonneg hG
  have hF_weighted :
      weightedOsc L B r F ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
    unfold weightedOsc
    have hrestrict :
        ∑ j : Fin L.E, linkOsc F j * distWeight L B r j =
          ∑ j ∈ A, linkOsc F j * distWeight L B r j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA => ?_
      rw [hF_supp j hjA, zero_mul]
    rw [hrestrict, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hjA => ?_
    have hdist : plaqBlockDist L A B ≤ plaqSetDist L j B :=
      plaqBlockDist_le_plaqSetDist L A B hjA
    have hpow : distWeight L B r j ≤ r ^ (plaqBlockDist L A B) :=
      pow_le_pow_of_le_one hr0.le hr1 hdist
    exact mul_le_mul_of_nonneg_left hpow (linkOsc_nonneg hF j)
  by_cases hG0 : globalOsc G = 0
  · have hcov := abs_wilsonCovCan_le_quarter_osc β L hF hG
    rw [hG0, mul_zero] at hcov ⊢
    simpa using hcov
  · have hG_pos : 0 < globalOsc G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := 4 * η / globalOsc G
    have hε : 0 < ε := by positivity
    obtain ⟨n, hoff, hmon⟩ :=
      exists_iter_offB_osc_lt_s3_sharp β L hSimple B hρ_nn hρr hr1 hρ hF hε
    set H : GaugeConfig L.E → ℝ := (sweepOff β L B)^[n] F
    have hH_cont : Continuous H := sweepOff_iter_continuous β L B hF n
    have hcov_eq : wilsonCovCan β L F G = wilsonCovCan β L H G :=
      (wilsonCovCan_sweepOff_iter β L B hF hG hG_supp n).symm
    have hpop := abs_wilsonCovCan_le_quarter_osc β L hH_cont hG
    have hosc_sum := globalOsc_le_sum_linkOsc hH_cont
    have hsplit :
        ∑ j : Fin L.E, linkOsc H j =
          (∑ j ∈ B, linkOsc H j) +
            ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), linkOsc H j := by
      have h := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.E)))
        (p := fun j => j ∈ B) (f := fun j => linkOsc H j)).symm
      have hB : Finset.univ.filter (fun j : Fin L.E => j ∈ B) = B := by
        ext j; simp
      rw [hB] at h
      exact h
    have honB : ∑ j ∈ B, linkOsc H j ≤ weightedOsc L B r H := by
      have heq : ∑ j ∈ B, linkOsc H j = ∑ j ∈ B, linkOsc H j * distWeight L B r j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [distWeight_eq_one_of_mem L r hj, mul_one]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ =>
        mul_nonneg (linkOsc_nonneg hH_cont j) (distWeight_pos L B hr0 j).le
    have hosc_H :
        globalOsc H ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) + ε := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hosc_H hG_pos.le
    have hq_eps : (1 / 4) * ε * globalOsc G = η := by
      dsimp [ε]
      field_simp [hG_pos.ne']
    rw [hcov_eq]
    linarith

private lemma exp_neg_log_inv_mul_nat {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    Real.exp (-Real.log (1 / ρ) * (d : ℝ)) = ρ ^ d := by
  rw [one_div, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ]

/-- **Sharp `S³` Unconditional Exponential Covariance Decay on Any Simple-Plaquette Lattice:** -/
theorem wilson_unconditional_covariance_exp_decay_s3_sharp
    (β : ℝ) (L : FiniteLattice) (hSimple : SimplePlaquettes L) (A B : Finset (Fin L.E))
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    0 < Real.log (1 / ρ) ∧
      |wilsonCovCan β L F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) *
          Real.exp (-Real.log (1 / ρ) * (plaqBlockDist L A B : ℝ)) := by
  constructor
  · exact Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  · rw [exp_neg_log_inv_mul_nat hρ_pos]
    set C : ℝ := (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j)
    set d : ℕ := plaqBlockDist L A B
    let seq : ℕ → ℝ := fun n => ρ + (1 - ρ) / ((n : ℝ) + 2)
    have hseq_gt : ∀ n : ℕ, ρ < seq n := by
      intro n
      have hpos : 0 < (1 - ρ) / ((n : ℝ) + 2) := by
        have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        exact div_pos h1 h2
      dsimp [seq]
      linarith
    have hseq_le : ∀ n : ℕ, seq n ≤ 1 := by
      intro n
      have h1 : 0 < 1 - ρ := sub_pos.mpr hρ_lt
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (1 - ρ) / ((n : ℝ) + 2) ≤ 1 - ρ := div_le_self h1.le h2
      dsimp [seq]
      linarith
    have hbound_n : ∀ n : ℕ, |wilsonCovCan β L F G| ≤ C * (seq n) ^ d := fun n =>
      wilson_unconditional_covariance_exp_decay_of_r_s3_sharp β L hSimple A B
        hρ_pos.le (hseq_gt n) (hseq_le n) hρ hF hG hF_supp hG_supp
    have htend_inv : Filter.Tendsto (fun n : ℕ => (1 - ρ) / ((n : ℝ) + 2))
        Filter.atTop (nhds 0) := by
      have hadd : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hadd
    have htend_seq : Filter.Tendsto seq Filter.atTop (nhds ρ) := by
      simpa [seq] using tendsto_const_nhds.add htend_inv
    have htend_rhs : Filter.Tendsto (fun n : ℕ => C * (seq n) ^ d)
        Filter.atTop (nhds (C * ρ ^ d)) :=
      tendsto_const_nhds.mul (htend_seq.pow d)
    exact ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hbound_n)

/-- **HEADLINE THEOREM 1 — Unconditional 4D `SU(2)` Torus Exponential Covariance Decay
    for `|β| < 1 / 9` (`wilson_4d_torus_unconditional_covariance_exp_decay_s3_sharp`):**
    For ALL lattice sizes `N ≥ 3`, ALL couplings `β : ℝ` with `0 < |β|` and `9 * |β| < 1`,
    and ALL continuous observables `F, G : GaugeConfig (torus4D N hN).E → ℝ` supported on `A, B`:
    - strictly positive volume-uniform decay rate `m(β) = Real.log (1 / (9 * |β|)) > 0`, AND
    - `|wilsonCovCan β (torus4D N hN) F G| ≤ (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * Real.exp (-Real.log (1 / (9 * |β|)) * (plaqBlockDist (torus4D N hN) A B : ℝ))`.
    ZERO global hypotheses; strictly uniform in 4D lattice volume `N`. -/
theorem wilson_4d_torus_unconditional_covariance_exp_decay_s3_sharp
    (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ_pos : 0 < |β|) (hβ_lt : 9 * |β| < 1)
    (A B : Finset (Fin (torus4D N hN).E))
    {F G : GaugeConfig (torus4D N hN).E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    0 < Real.log (1 / (9 * |β|)) ∧
      |wilsonCovCan β (torus4D N hN) F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) *
          Real.exp (-Real.log (1 / (9 * |β|)) *
            (plaqBlockDist (torus4D N hN) A B : ℝ)) := by
  have hρ_pos : 0 < 9 * |β| := by positivity
  have hρ_row : ∀ i : Fin (torus4D N hN).E,
      (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ)) ≤
        9 * |β| := by
    intro i
    have hnat : ∑ j ∈ Finset.univ.erase i, sharedPlaqCount (torus4D N hN) i j ≤ 18 :=
      torus4D_sum_sharedPlaqCount_le_18 N hN i
    have hreal :
        ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ) ≤ (18 : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ |β| / 2)
    linarith
  exact wilson_unconditional_covariance_exp_decay_s3_sharp β (torus4D N hN)
    (torus4D_simplePlaquettes N hN) A B hρ_pos hβ_lt hρ_row hF hG hF_supp hG_supp

-- ============================================================================
-- Section 4: Unconditional `ℓ²` Interacting Efron–Stein Variance Bound for `|β| < 1 / 9`
-- ============================================================================

private lemma totalOsc_condExpectLink_contraction_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (i : Fin L.E)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f)
    (hρ : (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    totalOsc (condExpectLink β L i f) + (1 - ρ) * linkOsc f i ≤ totalOsc f := by
  have hsplit_Ef : totalOsc (condExpectLink β L i f) =
      linkOsc (condExpectLink β L i f) i +
        ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j := by
    unfold totalOsc
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hsplit_f : totalOsc f =
      linkOsc f i + ∑ j ∈ Finset.univ.erase i, linkOsc f j := by
    unfold totalOsc
    exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hsum :
      ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j ≤
        (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
          ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
    calc
      ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i f) j
        ≤ ∑ j ∈ Finset.univ.erase i,
            (linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact linkOsc_condExpectLink_ne_s3_sharp β L hSimple hji.symm hf
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
            ∑ j ∈ Finset.univ.erase i, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          rw [Finset.sum_add_distrib]
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j) +
            ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hρ_mul :
      ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i ≤
        ρ * linkOsc f i :=
    mul_le_mul_of_nonneg_right hρ (linkOsc_nonneg hf i)
  rw [hsplit_Ef, linkOsc_condExpectLink_self, zero_add, hsplit_f]
  linarith

private lemma totalOsc_sweepList_contraction_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      totalOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) +
          (1 - ρ) * sweepDropList β L l f ≤ totalOsc f
  | [], _, _ => by simp [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepDropList]
  | i :: is, _, hf => by
      have h1 := totalOsc_condExpectLink_contraction_s3_sharp β L hSimple ρ i hf (hρ i)
      have h2 := totalOsc_sweepList_contraction_s3_sharp β L hSimple ρ hρ is
        (condExpectLink_continuous β L i hf)
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepDropList]
      linarith

private def sweepInflowListSharp (β : ℝ) (L : FiniteLattice) (j : Fin L.E) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) +
        sweepInflowListSharp β L j is (condExpectLink β L i f)

private lemma linkOsc_sweepList_le_add_inflow_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (j : Fin L.E) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) j ≤
        linkOsc f j + sweepInflowListSharp β L j l f
  | [], _, _ => by simp [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListSharp]
  | i :: is, f, hf => by
      have ih := linkOsc_sweepList_le_add_inflow_s3_sharp β L hSimple j is
        (condExpectLink_continuous β L i hf)
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListSharp]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        rw [linkOsc_condExpectLink_self] at ih
        have hnn : 0 ≤ linkOsc f i := linkOsc_nonneg hf i
        linarith
      · rw [if_neg hij]
        have hstep := linkOsc_condExpectLink_ne_s3_sharp β L hSimple hij hf
        linarith

private lemma linkOsc_sweepList_le_inflow_of_mem_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (j : Fin L.E) :
    ∀ (l : List (Fin L.E)), j ∈ l → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) j ≤
        sweepInflowListSharp β L j l f
  | [], hmem, _, _ => absurd hmem List.not_mem_nil
  | i :: is, hmem, f, hf => by
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListSharp]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, zero_add]
        have h := linkOsc_sweepList_le_add_inflow_s3_sharp β L hSimple i is
          (condExpectLink_continuous β L i hf)
        rw [linkOsc_condExpectLink_self, zero_add] at h
        exact h
      · rw [if_neg hij]
        have hmem_is : j ∈ is := by
          rcases List.mem_cons.mp hmem with rfl | htail
          · exact absurd rfl hij
          · exact htail
        have ih := linkOsc_sweepList_le_inflow_of_mem_s3_sharp β L hSimple j is hmem_is
          (condExpectLink_continuous β L i hf)
        have hnn : 0 ≤ ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i :=
          mul_nonneg (by positivity) (linkOsc_nonneg hf i)
        linarith

private lemma sum_sweepInflowListSharp_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∑ j : Fin L.E, sweepInflowListSharp β L j l f ≤ ρ * sweepDropList β L l f
  | [], _, _ => by simp [sweepInflowListSharp, sweepDropList]
  | i :: is, f, hf => by
      have ih := sum_sweepInflowListSharp_le β L ρ hρ is (condExpectLink_continuous β L i hf)
      dsimp only [sweepInflowListSharp, sweepDropList]
      rw [Finset.sum_add_distrib]
      have hhead :
          (∑ j : Fin L.E,
            if i = j then (0 : ℝ) else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) ≤
            ρ * linkOsc f i := by
        have hsplit := (Finset.add_sum_erase Finset.univ
          (fun j : Fin L.E =>
            if i = j then (0 : ℝ) else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
          (Finset.mem_univ i)).symm
        rw [hsplit, if_pos rfl, zero_add]
        have herase :
            (∑ j ∈ Finset.univ.erase i,
              if i = j then (0 : ℝ) else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) =
              ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          have hcongr :
              ∑ j ∈ Finset.univ.erase i,
                (if i = j then (0 : ℝ) else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) =
              ∑ j ∈ Finset.univ.erase i, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            rw [if_neg hji.symm]
          rw [hcongr, ← Finset.sum_mul, ← Finset.mul_sum]
        rw [herase]
        exact mul_le_mul_of_nonneg_right (hρ i) (linkOsc_nonneg hf i)
      linarith

private lemma totalOsc_fullSweep_le_mul_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    totalOsc (fullSweep β L f) ≤ ρ * totalOsc f := by
  have h1 : totalOsc (fullSweep β L f) +
      (1 - ρ) * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L f ≤ totalOsc f :=
    totalOsc_sweepList_contraction_s3_sharp β L hSimple ρ hρ
      (Finset.univ : Finset (Fin L.E)).toList hf
  have h2 : totalOsc (fullSweep β L f) ≤ ρ * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L f := by
    calc
      totalOsc (fullSweep β L f)
        = ∑ j : Fin L.E, linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L
            (Finset.univ : Finset (Fin L.E)).toList f) j := rfl
      _ ≤ ∑ j : Fin L.E, sweepInflowListSharp β L j (Finset.univ : Finset (Fin L.E)).toList f := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact linkOsc_sweepList_le_inflow_of_mem_s3_sharp β L hSimple j _
            (Finset.mem_toList.mpr (Finset.mem_univ j)) hf
      _ ≤ ρ * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L f :=
          sum_sweepInflowListSharp_le β L ρ hρ _ hf
  nlinarith

private lemma totalOsc_fullSweep_iterate_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ N : ℕ, totalOsc ((fullSweep β L)^[N] f) ≤ ρ ^ N * totalOsc f
  | 0 => by simp
  | N + 1 => by
      have ih := totalOsc_fullSweep_iterate_le_s3_sharp β L hSimple ρ hρ_nn hρ_lt hρ hf N
      have hstep := totalOsc_fullSweep_le_mul_s3_sharp β L hSimple ρ hρ_nn hρ_lt hρ
        (fullSweep_iterate_continuous β L hf N)
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        totalOsc (fullSweep β L ((fullSweep β L)^[N] f))
          ≤ ρ * totalOsc ((fullSweep β L)^[N] f) := hstep
        _ ≤ ρ * (ρ ^ N * totalOsc f) := mul_le_mul_of_nonneg_left ih hρ_nn
        _ = (ρ * ρ ^ N) * totalOsc f := by ring

private lemma wilson_fullSweep_var_tendsto_zero_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    Filter.Tendsto
      (fun N : ℕ => wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f))
      Filter.atTop (nhds 0) := by
  by_cases hE : L.E = 0
  · have hzero : ∀ N : ℕ,
        wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) = 0 := by
      intro N
      have hle := wilsonCovCan_le_quarter_totalOsc_sq β L (fullSweep_iterate_continuous β L hf N)
      have hge := wilsonCovCan_nonneg β L (fullSweep_iterate_continuous β L hf N)
      have hosc : totalOsc ((fullSweep β L)^[N] f) = 0 := by
        unfold totalOsc
        haveI : IsEmpty (Fin L.E) := by rw [hE]; infer_instance
        simp
      rw [hosc] at hle
      nlinarith
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hE_pos : 0 < L.E := Nat.pos_of_ne_zero hE
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hρ ⟨0, hE_pos⟩
      have hsum_nn : 0 ≤ (|β| / 2) * (∑ j ∈ Finset.univ.erase (⟨0, hE_pos⟩ : Fin L.E),
          (sharedPlaqCount L ⟨0, hE_pos⟩ j : ℝ)) := by positivity
      linarith
    refine squeeze_zero
      (g := fun N : ℕ => (1 / 4 : ℝ) * (ρ ^ N * totalOsc f) ^ 2)
      (fun N => wilsonCovCan_nonneg β L (fullSweep_iterate_continuous β L hf N))
      (fun N => ?_)
      ?_
    · exact le_trans
        (wilsonCovCan_le_quarter_totalOsc_sq β L (fullSweep_iterate_continuous β L hf N))
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (totalOsc_nonneg (fullSweep_iterate_continuous β L hf N))
            (totalOsc_fullSweep_iterate_le_s3_sharp β L hSimple ρ hρ_nn hρ_lt hρ hf N) 2)
          (by positivity))
    · have hpow : Filter.Tendsto (fun N : ℕ => ρ ^ N) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
      have hlim : Filter.Tendsto
          (fun N : ℕ => (1 / 4 : ℝ) * (ρ ^ N * totalOsc f) ^ 2) Filter.atTop
          (nhds ((1 / 4 : ℝ) * (0 * totalOsc f) ^ 2)) :=
        ((hpow.mul_const (totalOsc f)).pow 2).const_mul (1 / 4 : ℝ)
      simpa using hlim

private lemma sweepDropVecList_eq_zero_of_not_mem_aux (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) (f : GaugeConfig L.E → ℝ) {j : Fin L.E},
      j ∉ l → sweepDropVecList β L l f j = 0
  | [], _, _, _ => rfl
  | i :: is, f, j, hmem => by
      have hji : j ≠ i := fun h => hmem (by simp [h])
      have hnot : j ∉ is := fun h => hmem (List.mem_cons_of_mem i h)
      simp [sweepDropVecList, hji, sweepDropVecList_eq_zero_of_not_mem_aux β L is _ hnot]

private lemma sweepDropVecList_add_linkOsc_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) :
    ∀ (l : List (Fin L.E)), l.Nodup → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∀ j : Fin L.E,
        sweepDropVecList β L l f j +
            linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) j ≤
          linkOsc f j + ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVecList β L l f i
  | [], _, _, _, _ => by simp [sweepDropVecList, SU2WilsonUnconditionalPoincareBridge.sweepList]
  | k :: is, hnodup, f, hf, j => by
      rcases List.nodup_cons.mp hnodup with ⟨hk_notin, his_nodup⟩
      have ih := sweepDropVecList_add_linkOsc_le_s3_sharp β L hSimple is his_nodup
        (condExpectLink_continuous β L k hf) j
      have hdk : sweepDropVecList β L is (condExpectLink β L k f) k = 0 :=
        sweepDropVecList_eq_zero_of_not_mem_aux β L is _ hk_notin
      have hsum_rhs :
          ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVecList β L (k :: is) f i =
            dobMatrix (β / 2) L k j * linkOsc f k +
              ∑ i : Fin L.E,
                dobMatrix (β / 2) L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
        have hpt : ∀ i : Fin L.E,
            dobMatrix (β / 2) L i j * sweepDropVecList β L (k :: is) f i =
              (if i = k then dobMatrix (β / 2) L k j * linkOsc f k else 0) +
                dobMatrix (β / 2) L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
          intro i
          dsimp only [sweepDropVecList]
          by_cases hik : i = k
          · subst hik; simp [mul_add]
          · simp [hik]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList]
      rw [hsum_rhs]
      by_cases hjk : j = k
      · subst hjk
        have hdrop_j : sweepDropVecList β L (j :: is) f j = linkOsc f j := by
          simp [sweepDropVecList, hdk]
        rw [hdrop_j, dobMatrix_self, zero_mul, zero_add]
        rw [hdk, zero_add, linkOsc_condExpectLink_self] at ih
        linarith
      · have hdrop_j : sweepDropVecList β L (k :: is) f j =
            sweepDropVecList β L is (condExpectLink β L k f) j := by
          simp [sweepDropVecList, hjk]
        rw [hdrop_j]
        have hstep : linkOsc (condExpectLink β L k f) j ≤
            linkOsc f j + dobMatrix (β / 2) L k j * linkOsc f k := by
          have hkj : k ≠ j := Ne.symm hjk
          have habs : |β / 2| = |β| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          simpa [dobMatrix, hkj, habs] using
            linkOsc_condExpectLink_ne_s3_sharp β L hSimple hkj hf
        linarith

private lemma cumDrop_add_linkOsc_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∀ (N : ℕ) (j : Fin L.E),
      cumDrop β L f N j + linkOsc ((fullSweep β L)^[N] f) j ≤
        linkOsc f j + ∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f N i
  | 0, _ => by simp [cumDrop]
  | N + 1, j => by
      have ih := cumDrop_add_linkOsc_le_s3_sharp β L hSimple hf N j
      have hstep := sweepDropVecList_add_linkOsc_le_s3_sharp β L hSimple
        (Finset.univ : Finset (Fin L.E)).toList (Finset.nodup_toList _)
        (fullSweep_iterate_continuous β L hf N) j
      have hcum : cumDrop β L f (N + 1) j =
          cumDrop β L f N j + sweepDropVec β L ((fullSweep β L)^[N] f) j := by
        unfold cumDrop
        rw [Finset.sum_range_succ]
      have hsum_rhs :
          ∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f (N + 1) i =
            (∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f N i) +
              ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i := by
        have hpt : ∀ i : Fin L.E,
            dobMatrix (β / 2) L i j * cumDrop β L f (N + 1) i =
              dobMatrix (β / 2) L i j * cumDrop β L f N i +
                dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i := by
          intro i
          unfold cumDrop
          rw [Finset.sum_range_succ, mul_add]
        simp_rw [hpt, Finset.sum_add_distrib]
      rw [hcum, hsum_rhs, Function.iterate_succ_apply']
      change (cumDrop β L f N j + sweepDropVec β L ((fullSweep β L)^[N] f) j) +
          linkOsc (fullSweep β L ((fullSweep β L)^[N] f)) j ≤ _
      change sweepDropVec β L ((fullSweep β L)^[N] f) j +
          linkOsc (fullSweep β L ((fullSweep β L)^[N] f)) j ≤
          linkOsc ((fullSweep β L)^[N] f) j +
            ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[N] f) i
          at hstep
      linarith

private lemma fin_sum_mul_sq_le_aux {n : ℕ} (u v : Fin n → ℝ) :
    (∑ j : Fin n, u j * v j) ^ 2 ≤ (∑ j : Fin n, (u j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid :
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
        2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) -
          (∑ i : Fin n, u i * v i) ^ 2) := by
    have hexp : ∀ i : Fin n,
        ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          (u i) ^ 2 * (∑ j : Fin n, (v j) ^ 2) -
            2 * (u i * v i) * (∑ j : Fin n, u j * v j) +
            (v i) ^ 2 * (∑ j : Fin n, (u j) ^ 2) := by
      intro i
      have hterm : ∀ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          ((u i) ^ 2 * (v j) ^ 2 - (2 * (u i * v i)) * (u j * v j)) + (v i) ^ 2 * (u j) ^ 2 := by
        intro j; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmul : ∑ i : Fin n, 2 * (u i * v i) = 2 * ∑ i : Fin n, u i * v i := by
      rw [← Finset.mul_sum]
    rw [hmul]
    ring
  linarith

private lemma sqrt_sum_sq_le_add_aux {n : ℕ} (s a b : Fin n → ℝ)
    (hs_nn : ∀ j, 0 ≤ s j)
    (hle : ∀ j, s j ≤ a j + b j) :
    Real.sqrt (∑ j : Fin n, (s j) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
  have hA_nn : 0 ≤ ∑ j : Fin n, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ j : Fin n, (b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hCS := fin_sum_mul_sq_le_aux a b
  have hcross_le : ∑ j : Fin n, a j * b j ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le hCS
  have hsum_le :
      ∑ j : Fin n, (s j) ^ 2 ≤
        (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
    calc
      ∑ j : Fin n, (s j) ^ 2
        ≤ ∑ j : Fin n, (a j + b j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hs_nn j) (hle j) 2
      _ = (∑ j : Fin n, (a j) ^ 2) + 2 * (∑ j : Fin n, a j * b j) +
            (∑ j : Fin n, (b j) ^ 2) := by
          have hexp : ∀ j : Fin n, (a j + b j) ^ 2 = ((a j) ^ 2 + 2 * (a j * b j)) + (b j) ^ 2 :=
            fun j => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ j : Fin n, (a j) ^ 2) +
            2 * (Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2)) +
            (∑ j : Fin n, (b j) ^ 2) := by linarith
      _ = (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
          have hsqA : (Real.sqrt (∑ j : Fin n, (a j) ^ 2)) ^ 2 = ∑ j : Fin n, (a j) ^ 2 :=
            Real.sq_sqrt hA_nn
          have hsqB : (Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 = ∑ j : Fin n, (b j) ^ 2 :=
            Real.sq_sqrt hB_nn
          nlinarith
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsum_le⟩

private lemma sum_sq_cumDrop_le_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) (N : ℕ) :
    ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 ≤
      (1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
  set s : Fin L.E → ℝ := cumDrop β L f N
  set a : Fin L.E → ℝ := linkOsc f
  set b : Fin L.E → ℝ := fun j => ∑ i : Fin L.E, dobMatrix (β / 2) L i j * s i
  have hs_nn : ∀ j, 0 ≤ s j := fun j => cumDrop_nonneg β L hf N j
  have hle : ∀ j, s j ≤ a j + b j := by
    intro j
    have htel := cumDrop_add_linkOsc_le_s3_sharp β L hSimple hf N j
    have hrem : 0 ≤ linkOsc ((fullSweep β L)^[N] f) j :=
      linkOsc_nonneg (fullSweep_iterate_continuous β L hf N) j
    linarith
  have htri := sqrt_sum_sq_le_add_aux s a b hs_nn hle
  have hρ_half : ∀ i : Fin L.E,
      |β / 2| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ := by
    intro i
    have habs : |β / 2| = |β| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs]
    exact hρ i
  have hschur : ∑ j : Fin L.E, (b j) ^ 2 ≤ ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2 := by
    have hsymm : ∀ j : Fin L.E, b j = ∑ i : Fin L.E, dobMatrix (β / 2) L j i * s i := fun j =>
      Finset.sum_congr rfl fun i _ => by rw [dobMatrix_symm]
    simp_rw [hsymm]
    exact schur_l2_contraction (β / 2) L ρ hρ_nn hρ_half s
  have hS_nn : 0 ≤ ∑ j : Fin L.E, (s j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA_nn : 0 ≤ ∑ j : Fin L.E, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsqrt_b : Real.sqrt (∑ j : Fin L.E, (b j) ^ 2) ≤ ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by
    calc
      Real.sqrt (∑ j : Fin L.E, (b j) ^ 2)
        ≤ Real.sqrt (ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2) := Real.sqrt_le_sqrt hschur
      _ = Real.sqrt (ρ ^ 2) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) :=
          Real.sqrt_mul (sq_nonneg ρ) _
      _ = ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by rw [Real.sqrt_sq hρ_nn]
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hlin : (1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) ≤
      Real.sqrt (∑ j : Fin L.E, (a j) ^ 2) := by linarith
  have hsq : ((1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ j : Fin L.E, (a j) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg h1mρ_pos.le (Real.sqrt_nonneg _)) hlin 2
  rw [mul_pow, Real.sq_sqrt hS_nn, Real.sq_sqrt hA_nn] at hsq
  have hpos_sq : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1mρ_pos
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos_sq]
  linarith

private lemma sum_sq_le_sq_sum_range_aux (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Finset.range N, (a n) ^ 2 ≤ (∑ n ∈ Finset.range N, a n) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, a n := Finset.sum_nonneg fun n _ => ha n
      have haN : 0 ≤ a N := ha N
      nlinarith

/-- **Sharp `S³` Unconditional `ℓ²` Interacting Efron–Stein Variance Bound on Any
    Simple-Plaquette Lattice:** -/
theorem wilson_unconditional_l2_variance_bound_s3_sharp (β : ℝ) (L : FiniteLattice)
    (hSimple : SimplePlaquettes L) (ρ : ℝ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonCovCan β L f f ≤
      (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
  by_cases hE : L.E = 0
  · haveI : IsEmpty (Fin L.E) := by rw [hE]; infer_instance
    have hle := wilsonCovCan_le_quarter_totalOsc_sq β L hf
    have hosc : totalOsc f = 0 := by unfold totalOsc; simp
    rw [hosc] at hle
    simpa using hle
  · have hE_pos : 0 < L.E := Nat.pos_of_ne_zero hE
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hρ ⟨0, hE_pos⟩
      have hsum_nn : 0 ≤ (|β| / 2) * (∑ j ∈ Finset.univ.erase (⟨0, hE_pos⟩ : Fin L.E),
          (sharedPlaqCount L ⟨0, hE_pos⟩ j : ℝ)) := by positivity
      linarith
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hfinite : ∀ N : ℕ,
        wilsonCovCan β L f f ≤
          (1 / (4 * (1 - ρ) ^ 2)) * (∑ j : Fin L.E, (linkOsc f j) ^ 2) +
            wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) := by
      intro N
      have hdecomp := wilson_fullSweep_iterate_variance_decomp β L hf N
      have hsum_var :
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f) ≤
            (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 := by
        calc
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f)
            ≤ ∑ n ∈ Finset.range N,
                (1 / 4 : ℝ) * ∑ j : Fin L.E, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              refine Finset.sum_le_sum fun n _ => ?_
              exact sweepCondVarSum_le_sum_sq β L (fullSweep_iterate_continuous β L hf n)
          _ = (1 / 4 : ℝ) *
                ∑ n ∈ Finset.range N,
                  ∑ j : Fin L.E, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              rw [← Finset.mul_sum]
          _ = (1 / 4 : ℝ) *
                ∑ j : Fin L.E,
                  ∑ n ∈ Finset.range N, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              rw [Finset.sum_comm]
          _ ≤ (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f N j) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
              exact sum_sq_le_sq_sum_range_aux N
                (fun n => sweepDropVec β L ((fullSweep β L)^[n] f) j)
                (fun n => sweepDropVec_nonneg β L (fullSweep_iterate_continuous β L hf n) j)
      have hcum_l2 := sum_sq_cumDrop_le_s3_sharp β L hSimple ρ hρ_nn hρ_lt hρ hf N
      have hcomb :
          (1 / 4 : ℝ) * ((1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (linkOsc f j) ^ 2) =
            (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
        field_simp [h1mρ_pos.ne']
      have hbound_var :
          ∑ n ∈ Finset.range N, sweepCondVarSum β L ((fullSweep β L)^[n] f) ≤
            (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hcum_l2 (by positivity : (0 : ℝ) ≤ 1 / 4)
        linarith
      linarith
    have htend := wilson_fullSweep_var_tendsto_zero_s3_sharp β L hSimple ρ hρ_lt hρ hf
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    rcases hev with ⟨N, hN⟩
    have hdist : dist (wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f)) 0 < ε :=
      hN N le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hrem_lt : wilsonCovCan β L ((fullSweep β L)^[N] f) ((fullSweep β L)^[N] f) < ε :=
      lt_of_le_of_lt (le_abs_self _) hdist
    have hfin := hfinite N
    linarith

/-- **HEADLINE THEOREM 2 — Unconditional 4D `SU(2)` Torus `ℓ²` Interacting Efron–Stein
    Variance Bound for `|β| < 1 / 9` (`wilson_4d_torus_unconditional_l2_variance_bound_s3_sharp`):**
    For ALL `N ≥ 3`, ALL `β : ℝ` with `9 * |β| < 1`, and ALL continuous observables
    `f : GaugeConfig (torus4D N hN).E → ℝ`:
      `wilsonCovCan β (torus4D N hN) f f ≤ (1 / (4 * (1 - 9 * |β|) ^ 2)) * ∑ j : Fin (torus4D N hN).E, (linkOsc f j) ^ 2`.
    ZERO global hypotheses; strictly uniform in 4D lattice volume `N`. -/
theorem wilson_4d_torus_unconditional_l2_variance_bound_s3_sharp
    (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ : 9 * |β| < 1)
    {f : GaugeConfig (torus4D N hN).E → ℝ} (hf : Continuous f) :
    wilsonCovCan β (torus4D N hN) f f ≤
      (1 / (4 * (1 - 9 * |β|) ^ 2)) * ∑ j : Fin (torus4D N hN).E, (linkOsc f j) ^ 2 := by
  refine wilson_unconditional_l2_variance_bound_s3_sharp β (torus4D N hN)
    (torus4D_simplePlaquettes N hN) (9 * |β|) hβ ?_ hf
  intro i
  have hnat : ∑ j ∈ Finset.univ.erase i,
      sharedPlaqCount (torus4D N hN) i j ≤ 18 :=
    torus4D_sum_sharedPlaqCount_le_18 N hN i
  have hreal : (∑ j ∈ Finset.univ.erase i,
      (sharedPlaqCount (torus4D N hN) i j : ℝ)) ≤ 18 := by
    exact_mod_cast hnat
  calc
    (|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (torus4D N hN) i j : ℝ)
      ≤ (|β| / 2) * 18 := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 9 * |β| := by ring

end

end MathIR.YM.SU2WilsonS3SharpUnconditionalDecay

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.torus4D_simplePlaquettes
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.halfTr_plaqHolonomy_update_eq_mul_re
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.condExpectLink_eq_tiltedExpect
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.linkOsc_condExpectLink_ne_s3_sharp
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.wilson_unconditional_covariance_exp_decay_s3_sharp
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.wilson_4d_torus_unconditional_covariance_exp_decay_s3_sharp
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.wilson_unconditional_l2_variance_bound_s3_sharp
#print axioms MathIR.YM.SU2WilsonS3SharpUnconditionalDecay.wilson_4d_torus_unconditional_l2_variance_bound_s3_sharp
