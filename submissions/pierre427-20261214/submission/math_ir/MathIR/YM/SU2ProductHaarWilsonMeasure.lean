/-
  MathIR/YM/SU2ProductHaarWilsonMeasure.lean
  ------------------------------------------
  Compact Topological Group `SU(2) ≅ S³`, Normalized Bi-Invariant Haar
  Probability Measure `su2Haar`, Exact Pure-Symmetry Haar Moments, Product
  Haar Measure `prodHaar` on `L → SU2`, Exact Local Gauge Invariance of the
  Physical Wilson Measure `wilsonMeasure (prodHaar L) β P`, and Unconditional
  Positivity of Average Wilson Action (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A & C):
  Discharges the base-measure hypothesis of `MathIR.YM.SU2WilsonMeasureAndGaugeBridge`
  by constructing the actual normalized bi-invariant Haar probability measure on
  `SU(2)` and the finite-volume product Haar measure on `L → SU2` directly in
  Lean/Mathlib — with zero synthetic-model substitutions (`Q8`, arbitrary `μ₀`,
  or rational moment functionals):

  1. **Compact Topological Group `SU2` & Normalized Bi-Invariant Haar Measure `su2Haar`:**
     - Equips `SU2` (imported from `MathIR.YM.SU2WilsonMeasureAndGaugeBridge`) with
       `Group SU2`, `TopologicalSpace SU2` (induced from `SU2.toVec4 : SU2 → Fin 4 → ℝ`),
       `BorelSpace SU2` (compatible with the existing comap `MeasurableSpace SU2`),
       `T2Space SU2`, `SecondCountableTopology SU2`, `CompactSpace SU2`, and
       `IsTopologicalGroup SU2`.
     - Constructs `su2Haar : Measure SU2 := Measure.haarMeasure PositiveCompacts.univ`.
     - Proves `IsProbabilityMeasure su2Haar`, `Measure.IsMulLeftInvariant su2Haar`,
       `Measure.IsMulRightInvariant su2Haar`, and `Measure.IsInvInvariant su2Haar`.
  2. **Exact Pure-Symmetry Haar Integrals on `SU2`:**
     - Defines the central element `negOne` and pure-imaginary quaternion units
       `qi, qj, qk : SU2`.
     - Proves exact zero mean of all four coordinates (`∫ u, u.a0 ∂su2Haar = 0`, etc.)
       and `∫ u, SU2.halfTr u ∂su2Haar = 0`.
     - Proves exact Peter–Weyl orthogonality and variance:
       `∫ u, (u.a_k)^2 ∂su2Haar = 1 / 4` for all `k ∈ {0, 1, 2, 3}`, and
       `∫ u, u.a_i * u.a_j ∂su2Haar = 0` for all `i ≠ j`.
     - Proves `∫ u, SU2.halfTr (u * v⁻¹) ∂su2Haar = 0` and
       `∫ u, (SU2.halfTr (u * v⁻¹))^2 ∂su2Haar = 1 / 4` for every fixed `v : SU2`.
  3. **Actual Product Haar Measure `prodHaar` & Exact Local Gauge Invariance of
     `wilsonMeasure (prodHaar L) β P`:**
     - Constructs `prodHaar L := Measure.pi (fun _ : L => su2Haar)` with
       `IsProbabilityMeasure (prodHaar L)` for any `[Fintype L]`.
     - Proves exact local gauge invariance of `prodHaar L`:
       `Measure.map (gaugeTransform src dst g) (prodHaar L) = prodHaar L`.
     - Proves exact local gauge invariance of the physical Wilson measure itself:
       `Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L) β P) = wilsonMeasure (prodHaar L) β P`
       and `wilsonExpect (prodHaar L) β P (fun U => F (gaugeTransform src dst g U)) = wilsonExpect (prodHaar L) β P F`.
     - Discharges `∫ U, wilsonAction P U ∂(prodHaar L) = 0` unconditionally for any
       simple plaquette set `P` (where each `p ∈ P` traverses at least one link once)
       via single-link `negOne` flip on `prodHaar L`, and invokes
       `wilsonExpect_action_nonneg_of_zero_mean` to prove unconditionally that
       `0 ≤ wilsonExpect (prodHaar L) β P (wilsonAction P)` for all `β ≥ 0`.

  `what_it_does_not_establish`:
  - Does not prove the full Weyl integration formula pushing `su2Haar` forward along
    `SU2.halfTr` to the 1D semicircle density `(2 / π) √(1 - x²) dx` on `[-1, 1]`
    (this module establishes exact low-order moments via quaternion group symmetries).
  - Does not establish reflection positivity, uniform-in-volume exponential clustering,
    a positive lattice transfer-matrix mass gap, or the continuum limit of 4D `SU(2)`
    Yang–Mills (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory TopologicalSpace
open MathIR.YM.SU2WilsonMeasureAndGauge

namespace MathIR.YM.SU2ProductHaarWilsonMeasure

-- ============================================================================
-- Section 1: Compact Topological Group `SU2` & Normalized Bi-Invariant Haar Measure
-- ============================================================================

namespace SU2Haar

/-- Group structure on `SU2` reusing `SU2.mul`, `SU2.one`, `SU2.inv`. -/
instance instGroupSU2 : Group SU2 where
  mul := SU2.mul
  one := SU2.one
  inv := SU2.inv
  mul_assoc := SU2.mul_assoc
  one_mul := SU2.one_mul
  mul_one := SU2.mul_one
  inv_mul_cancel := SU2.inv_mul_cancel

lemma mul_def (p q : SU2) : p * q = SU2.mul p q := rfl
lemma one_def : (1 : SU2) = SU2.one := rfl
lemma inv_def (q : SU2) : q⁻¹ = SU2.inv q := rfl

instance instNonemptySU2 : Nonempty SU2 := ⟨1⟩

/-- Induced topology on `SU2` from the unit-sphere embedding `SU2.toVec4 : SU2 → Fin 4 → ℝ`. -/
instance instTopologicalSpaceSU2 : TopologicalSpace SU2 :=
  TopologicalSpace.induced SU2.toVec4 inferInstance

lemma isInducing_toVec4 : Topology.IsInducing SU2.toVec4 := ⟨rfl⟩

lemma toVec4_injective : Function.Injective SU2.toVec4 := by
  intro p q h
  have h0 : p.a0 = q.a0 := congrFun h 0
  have h1 : p.a1 = q.a1 := congrFun h 1
  have h2 : p.a2 = q.a2 := congrFun h 2
  have h3 : p.a3 = q.a3 := congrFun h 3
  ext <;> assumption

lemma isEmbedding_toVec4 : Topology.IsEmbedding SU2.toVec4 :=
  ⟨isInducing_toVec4, toVec4_injective⟩

lemma continuous_toVec4 : Continuous SU2.toVec4 :=
  isInducing_toVec4.continuous

lemma continuous_a0 : Continuous SU2.a0 :=
  (continuous_apply (0 : Fin 4)).comp continuous_toVec4

lemma continuous_a1 : Continuous SU2.a1 :=
  (continuous_apply (1 : Fin 4)).comp continuous_toVec4

lemma continuous_a2 : Continuous SU2.a2 :=
  (continuous_apply (2 : Fin 4)).comp continuous_toVec4

lemma continuous_a3 : Continuous SU2.a3 :=
  (continuous_apply (3 : Fin 4)).comp continuous_toVec4

/-- `SU2` is Hausdorff (`T2Space`) as a subspace of `Fin 4 → ℝ`. -/
instance instT2SpaceSU2 : T2Space SU2 :=
  isEmbedding_toVec4.t2Space

/-- `SU2` is second-countable as a subspace of `Fin 4 → ℝ`. -/
instance instSecondCountableTopologySU2 : SecondCountableTopology SU2 :=
  isInducing_toVec4.secondCountableTopology

/-- The induced comap measurable space on `SU2` agrees with the Borel σ-algebra. -/
instance instBorelSpaceSU2 : BorelSpace SU2 := by
  refine ⟨?_⟩
  change MeasurableSpace.comap SU2.toVec4 inferInstance =
    @borel SU2 (TopologicalSpace.induced SU2.toVec4 inferInstance)
  rw [borel_comap, ← BorelSpace.measurable_eq (α := Fin 4 → ℝ)]

/-- Exact characterization of `Set.range SU2.toVec4` as the unit 3-sphere `S³ ⊂ ℝ⁴`. -/
lemma range_toVec4_eq :
    Set.range SU2.toVec4 = {x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact q.norm_sq
  · intro hx
    refine ⟨⟨x 0, x 1, x 2, x 3, hx⟩, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- `SU2` is compact as a closed bounded subset (`S³`) of `Fin 4 → ℝ`. -/
instance instCompactSpaceSU2 : CompactSpace SU2 := by
  refine ⟨?_⟩
  rw [isInducing_toVec4.isCompact_iff, Set.image_univ, range_toVec4_eq]
  have hclosed : IsClosed {x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1} := by
    have hcont : Continuous (fun x : Fin 4 → ℝ => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
      fun_prop
    exact isClosed_eq hcont continuous_const
  have hbounded : Bornology.IsBounded {x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1} := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : x i ^ 2 ≤ 1 := by
      have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := hx
      match i with
      | 0 => nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      | 1 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
      | 2 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
      | 3 => nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

/-- `SU2` is a topological group (`IsTopologicalGroup SU2`). -/
instance instIsTopologicalGroupSU2 : IsTopologicalGroup SU2 where
  continuous_mul := by
    rw [isInducing_toVec4.continuous_iff]
    refine continuous_pi fun i => ?_
    have h0₁ : Continuous (fun p : SU2 × SU2 => p.1.a0) := continuous_a0.comp continuous_fst
    have h1₁ : Continuous (fun p : SU2 × SU2 => p.1.a1) := continuous_a1.comp continuous_fst
    have h2₁ : Continuous (fun p : SU2 × SU2 => p.1.a2) := continuous_a2.comp continuous_fst
    have h3₁ : Continuous (fun p : SU2 × SU2 => p.1.a3) := continuous_a3.comp continuous_fst
    have h0₂ : Continuous (fun p : SU2 × SU2 => p.2.a0) := continuous_a0.comp continuous_snd
    have h1₂ : Continuous (fun p : SU2 × SU2 => p.2.a1) := continuous_a1.comp continuous_snd
    have h2₂ : Continuous (fun p : SU2 × SU2 => p.2.a2) := continuous_a2.comp continuous_snd
    have h3₂ : Continuous (fun p : SU2 × SU2 => p.2.a3) := continuous_a3.comp continuous_snd
    fin_cases i
    · change Continuous (fun p : SU2 × SU2 =>
        p.1.a0 * p.2.a0 - p.1.a1 * p.2.a1 - p.1.a2 * p.2.a2 - p.1.a3 * p.2.a3)
      exact (((h0₁.mul h0₂).sub (h1₁.mul h1₂)).sub (h2₁.mul h2₂)).sub (h3₁.mul h3₂)
    · change Continuous (fun p : SU2 × SU2 =>
        p.1.a0 * p.2.a1 + p.1.a1 * p.2.a0 - p.1.a2 * p.2.a3 + p.1.a3 * p.2.a2)
      exact (((h0₁.mul h1₂).add (h1₁.mul h0₂)).sub (h2₁.mul h3₂)).add (h3₁.mul h2₂)
    · change Continuous (fun p : SU2 × SU2 =>
        p.1.a0 * p.2.a2 + p.1.a2 * p.2.a0 - p.1.a3 * p.2.a1 + p.1.a1 * p.2.a3)
      exact (((h0₁.mul h2₂).add (h2₁.mul h0₂)).sub (h3₁.mul h1₂)).add (h1₁.mul h3₂)
    · change Continuous (fun p : SU2 × SU2 =>
        p.1.a0 * p.2.a3 + p.1.a3 * p.2.a0 - p.1.a1 * p.2.a2 + p.1.a2 * p.2.a1)
      exact (((h0₁.mul h3₂).add (h3₁.mul h0₂)).sub (h1₁.mul h2₂)).add (h2₁.mul h1₂)
  continuous_inv := by
    rw [isInducing_toVec4.continuous_iff]
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_a0
    · exact continuous_a1.neg
    · exact continuous_a2.neg
    · exact continuous_a3.neg

/-- `Set.univ : Set SU2` as a `PositiveCompacts SU2` (compact with nonempty interior). -/
def univPositiveCompact : PositiveCompacts SU2 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- **Normalized Haar probability measure on `SU(2) ≅ S³`:**
    constructed directly via Mathlib's `Measure.haarMeasure univPositiveCompact`. -/
noncomputable def su2Haar : Measure SU2 :=
  Measure.haarMeasure univPositiveCompact

/-- `su2Haar` is a probability measure (`su2Haar Set.univ = 1`). -/
instance isProbabilityMeasure_su2Haar : IsProbabilityMeasure su2Haar :=
  ⟨by simpa [su2Haar, univPositiveCompact] using
    Measure.haarMeasure_self (K₀ := univPositiveCompact)⟩

/-- `su2Haar` is a left Haar measure. -/
instance isHaarMeasure_su2Haar : Measure.IsHaarMeasure su2Haar :=
  Measure.isHaarMeasure_haarMeasure _

/-- `su2Haar` is left-translation invariant. -/
instance isMulLeftInvariant_su2Haar : Measure.IsMulLeftInvariant su2Haar :=
  Measure.isMulLeftInvariant_haarMeasure _

/-- Any left-invariant probability measure on the compact group `SU2` equals `su2Haar`. -/
lemma eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant (ν : Measure SU2)
    [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν] :
    ν = su2Haar := by
  have hsmul : ν = Measure.haarScalarFactor ν su2Haar • su2Haar :=
    Measure.isMulInvariant_eq_smul_of_compactSpace ν su2Haar
  have huniv : ν Set.univ = (Measure.haarScalarFactor ν su2Haar : ℝ≥0∞) * su2Haar Set.univ := by
    conv_lhs => rw [hsmul]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  simp only [measure_univ, mul_one] at huniv
  have hc : Measure.haarScalarFactor ν su2Haar = 1 := by
    exact_mod_cast huniv.symm
  rw [hsmul, hc, one_smul]

/-- `su2Haar` is right-translation invariant (unimodularity of compact `SU(2)`). -/
instance isMulRightInvariant_su2Haar : Measure.IsMulRightInvariant su2Haar := by
  refine ⟨fun g => ?_⟩
  let ν : Measure SU2 := Measure.map (· * g) su2Haar
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ]
  have hleft : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun h => ?_⟩
    dsimp only [ν]
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    have hcomp : (fun x : SU2 => h * x) ∘ (fun x : SU2 => x * g) =
        (fun x : SU2 => x * g) ∘ (fun x : SU2 => h * x) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable]
    rw [map_mul_left_eq_self su2Haar h]
  exact eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant ν

/-- `su2Haar` is inversion-invariant (`su2Haar.inv = su2Haar`). -/
instance isInvInvariant_su2Haar : Measure.IsInvInvariant su2Haar := by
  refine ⟨?_⟩
  let ν : Measure SU2 := su2Haar.inv
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp [ν, Measure.inv_def, Measure.map_apply continuous_inv.measurable MeasurableSet.univ]
  have hleft : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun h => ?_⟩
    dsimp only [ν]
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul h).measurable continuous_inv.measurable]
    have hcomp : (fun x : SU2 => h * x) ∘ Inv.inv = Inv.inv ∘ (fun x : SU2 => x * h⁻¹) := by
      funext x; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const h⁻¹).measurable]
    rw [map_mul_right_eq_self su2Haar h⁻¹]
  exact eq_su2Haar_of_isProbabilityMeasure_isMulLeftInvariant ν

lemma measurePreserving_mul_left (g : SU2) :
    MeasurePreserving (fun u : SU2 => g * u) su2Haar su2Haar :=
  ⟨(continuous_const_mul g).measurable, map_mul_left_eq_self su2Haar g⟩

lemma measurePreserving_mul_right (g : SU2) :
    MeasurePreserving (fun u : SU2 => u * g) su2Haar su2Haar :=
  ⟨(continuous_mul_const g).measurable, map_mul_right_eq_self su2Haar g⟩

lemma measurePreserving_mul_left_right (g h : SU2) :
    MeasurePreserving (fun u : SU2 => g * (u * h)) su2Haar su2Haar :=
  (measurePreserving_mul_left g).comp (measurePreserving_mul_right h)

lemma measurePreserving_inv :
    MeasurePreserving (fun u : SU2 => u⁻¹) su2Haar su2Haar :=
  ⟨continuous_inv.measurable, by simp⟩

/-- Left-translation invariance of the Bochner integral on `SU2`. -/
lemma integral_mul_left_su2Haar (g : SU2) (f : SU2 → ℝ) :
    ∫ u, f (g * u) ∂su2Haar = ∫ u, f u ∂su2Haar :=
  (measurePreserving_mul_left g).integral_comp (MeasurableEquiv.mulLeft g).measurableEmbedding f

/-- Right-translation invariance of the Bochner integral on `SU2`. -/
lemma integral_mul_right_su2Haar (g : SU2) (f : SU2 → ℝ) :
    ∫ u, f (u * g) ∂su2Haar = ∫ u, f u ∂su2Haar :=
  (measurePreserving_mul_right g).integral_comp (MeasurableEquiv.mulRight g).measurableEmbedding f

/-- Inversion invariance of the Bochner integral on `SU2`. -/
lemma integral_inv_su2Haar (f : SU2 → ℝ) :
    ∫ u, f u⁻¹ ∂su2Haar = ∫ u, f u ∂su2Haar :=
  measurePreserving_inv.integral_comp (MeasurableEquiv.inv SU2).measurableEmbedding f

-- ============================================================================
-- Section 2: Exact Pure-Symmetry Haar Integrals on `SU2`
-- ============================================================================

/-- Central element `-1 ∈ SU(2)`. -/
def negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

/-- Pure-imaginary quaternion unit `i ∈ SU(2)`. -/
def qi : SU2 := ⟨0, 1, 0, 0, by norm_num⟩

/-- Pure-imaginary quaternion unit `j ∈ SU(2)`. -/
def qj : SU2 := ⟨0, 0, 1, 0, by norm_num⟩

/-- Pure-imaginary quaternion unit `k ∈ SU(2)`. -/
def qk : SU2 := ⟨0, 0, 0, 1, by norm_num⟩

lemma negOne_mul_coords (u : SU2) :
    (negOne * u).a0 = -u.a0 ∧ (negOne * u).a1 = -u.a1 ∧
    (negOne * u).a2 = -u.a2 ∧ (negOne * u).a3 = -u.a3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_def, SU2.mul, negOne]

lemma qi_mul_coords (u : SU2) :
    (qi * u).a0 = -u.a1 ∧ (qi * u).a1 = u.a0 ∧
    (qi * u).a2 = u.a3 ∧ (qi * u).a3 = -u.a2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_def, SU2.mul, qi]

lemma qj_mul_coords (u : SU2) :
    (qj * u).a0 = -u.a2 ∧ (qj * u).a1 = -u.a3 ∧
    (qj * u).a2 = u.a0 ∧ (qj * u).a3 = u.a1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_def, SU2.mul, qj]

lemma qk_mul_coords (u : SU2) :
    (qk * u).a0 = -u.a3 ∧ (qk * u).a1 = u.a2 ∧
    (qk * u).a2 = -u.a1 ∧ (qk * u).a3 = u.a0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul_def, SU2.mul, qk]

lemma negOne_mul_negOne : negOne * negOne = (1 : SU2) := by
  ext <;> simp [mul_def, one_def, SU2.mul, SU2.one, negOne]

/-- Helper: any function `f` negated by left-multiplication by `g` has zero Haar integral. -/
lemma integral_eq_zero_of_mul_left_neg (g : SU2) (f : SU2 → ℝ)
    (hneg : ∀ u, f (g * u) = -f u) :
    ∫ u, f u ∂su2Haar = 0 := by
  have h1 : ∫ u, f (g * u) ∂su2Haar = ∫ u, f u ∂su2Haar :=
    integral_mul_left_su2Haar g f
  have h2 : ∫ u, f (g * u) ∂su2Haar = -(∫ u, f u ∂su2Haar) := by
    simp_rw [hneg]
    exact integral_neg f
  linarith

/-- Helper: any function `f` negated by inversion has zero Haar integral. -/
lemma integral_eq_zero_of_inv_neg (f : SU2 → ℝ)
    (hneg : ∀ u, f u⁻¹ = -f u) :
    ∫ u, f u ∂su2Haar = 0 := by
  have h1 : ∫ u, f u⁻¹ ∂su2Haar = ∫ u, f u ∂su2Haar :=
    integral_inv_su2Haar f
  have h2 : ∫ u, f u⁻¹ ∂su2Haar = -(∫ u, f u ∂su2Haar) := by
    simp_rw [hneg]
    exact integral_neg f
  linarith

/-- **Exact zero mean of coordinate `a0` under `su2Haar`.** -/
theorem integral_a0_su2Haar : ∫ u, u.a0 ∂su2Haar = 0 :=
  integral_eq_zero_of_mul_left_neg negOne SU2.a0 fun u => (negOne_mul_coords u).1

/-- **Exact zero mean of coordinate `a1` under `su2Haar`.** -/
theorem integral_a1_su2Haar : ∫ u, u.a1 ∂su2Haar = 0 :=
  integral_eq_zero_of_mul_left_neg negOne SU2.a1 fun u => (negOne_mul_coords u).2.1

/-- **Exact zero mean of coordinate `a2` under `su2Haar`.** -/
theorem integral_a2_su2Haar : ∫ u, u.a2 ∂su2Haar = 0 :=
  integral_eq_zero_of_mul_left_neg negOne SU2.a2 fun u => (negOne_mul_coords u).2.2.1

/-- **Exact zero mean of coordinate `a3` under `su2Haar`.** -/
theorem integral_a3_su2Haar : ∫ u, u.a3 ∂su2Haar = 0 :=
  integral_eq_zero_of_mul_left_neg negOne SU2.a3 fun u => (negOne_mul_coords u).2.2.2

/-- **Exact unconditional zero mean of `SU2.halfTr` under `su2Haar`.** -/
theorem integral_halfTr_su2Haar : ∫ u, SU2.halfTr u ∂su2Haar = 0 :=
  integral_a0_su2Haar

lemma integral_a1_sq_eq_a0_sq :
    ∫ u, u.a1 ^ 2 ∂su2Haar = ∫ u, u.a0 ^ 2 ∂su2Haar := by
  have h := integral_mul_left_su2Haar qi (fun u => u.a0 ^ 2)
  have hfun : (fun u => (qi * u).a0 ^ 2) = fun u => u.a1 ^ 2 := by
    funext u; rw [(qi_mul_coords u).1, neg_sq]
  rwa [hfun] at h

lemma integral_a2_sq_eq_a0_sq :
    ∫ u, u.a2 ^ 2 ∂su2Haar = ∫ u, u.a0 ^ 2 ∂su2Haar := by
  have h := integral_mul_left_su2Haar qj (fun u => u.a0 ^ 2)
  have hfun : (fun u => (qj * u).a0 ^ 2) = fun u => u.a2 ^ 2 := by
    funext u; rw [(qj_mul_coords u).1, neg_sq]
  rwa [hfun] at h

lemma integral_a3_sq_eq_a0_sq :
    ∫ u, u.a3 ^ 2 ∂su2Haar = ∫ u, u.a0 ^ 2 ∂su2Haar := by
  have h := integral_mul_left_su2Haar qk (fun u => u.a0 ^ 2)
  have hfun : (fun u => (qk * u).a0 ^ 2) = fun u => u.a3 ^ 2 := by
    funext u; rw [(qk_mul_coords u).1, neg_sq]
  rwa [hfun] at h

/-- **Exact Peter–Weyl second moment `∫ u, u.a0 ^ 2 ∂su2Haar = 1 / 4`.** -/
theorem integral_a0_sq_su2Haar : ∫ u, u.a0 ^ 2 ∂su2Haar = 1 / 4 := by
  have hi0 : Integrable (fun u : SU2 => u.a0 ^ 2) su2Haar :=
    (continuous_a0.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun u : SU2 => u.a1 ^ 2) su2Haar :=
    (continuous_a1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun u : SU2 => u.a2 ^ 2) su2Haar :=
    (continuous_a2.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable (fun u : SU2 => u.a3 ^ 2) su2Haar :=
    (continuous_a3.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi01 : Integrable (fun u : SU2 => u.a0 ^ 2 + u.a1 ^ 2) su2Haar := hi0.add hi1
  have hi012 : Integrable (fun u : SU2 => u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2) su2Haar := hi01.add hi2
  have hsum :
      ∫ u, (u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) ∂su2Haar = 1 := by
    have h1 : (fun u : SU2 => u.a0 ^ 2 + u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2) = fun _ => (1 : ℝ) := by
      funext u; exact u.norm_sq
    rw [h1]
    simp
  rw [integral_add hi012 hi3,
      integral_add hi01 hi2,
      integral_add hi0 hi1,
      integral_a1_sq_eq_a0_sq, integral_a2_sq_eq_a0_sq, integral_a3_sq_eq_a0_sq] at hsum
  linarith

theorem integral_a1_sq_su2Haar : ∫ u, u.a1 ^ 2 ∂su2Haar = 1 / 4 := by
  rw [integral_a1_sq_eq_a0_sq, integral_a0_sq_su2Haar]

theorem integral_a2_sq_su2Haar : ∫ u, u.a2 ^ 2 ∂su2Haar = 1 / 4 := by
  rw [integral_a2_sq_eq_a0_sq, integral_a0_sq_su2Haar]

theorem integral_a3_sq_su2Haar : ∫ u, u.a3 ^ 2 ∂su2Haar = 1 / 4 := by
  rw [integral_a3_sq_eq_a0_sq, integral_a0_sq_su2Haar]

/-- **Exact Peter–Weyl orthogonality of all six distinct coordinate pairs on `SU(2)`.** -/
theorem integral_a0_mul_a1_su2Haar : ∫ u, u.a0 * u.a1 ∂su2Haar = 0 :=
  integral_eq_zero_of_inv_neg (fun u => u.a0 * u.a1) fun u => by
    simp [inv_def, SU2.inv]

theorem integral_a0_mul_a2_su2Haar : ∫ u, u.a0 * u.a2 ∂su2Haar = 0 :=
  integral_eq_zero_of_inv_neg (fun u => u.a0 * u.a2) fun u => by
    simp [inv_def, SU2.inv]

theorem integral_a0_mul_a3_su2Haar : ∫ u, u.a0 * u.a3 ∂su2Haar = 0 :=
  integral_eq_zero_of_inv_neg (fun u => u.a0 * u.a3) fun u => by
    simp [inv_def, SU2.inv]

theorem integral_a1_mul_a2_su2Haar : ∫ u, u.a1 * u.a2 ∂su2Haar = 0 := by
  have h := integral_mul_left_su2Haar qi (fun u => u.a0 * u.a3)
  have hfun : (fun u => (qi * u).a0 * (qi * u).a3) = fun u => u.a1 * u.a2 := by
    funext u; rw [(qi_mul_coords u).1, (qi_mul_coords u).2.2.2]; ring
  rw [hfun, integral_a0_mul_a3_su2Haar] at h
  exact h

theorem integral_a1_mul_a3_su2Haar : ∫ u, u.a1 * u.a3 ∂su2Haar = 0 := by
  have h := integral_mul_left_su2Haar qi (fun u => u.a0 * u.a2)
  have hfun : (fun u => (qi * u).a0 * (qi * u).a2) = fun u => -(u.a1 * u.a3) := by
    funext u; rw [(qi_mul_coords u).1, (qi_mul_coords u).2.2.1]; ring
  rw [hfun, integral_neg, integral_a0_mul_a2_su2Haar] at h
  linarith

theorem integral_a2_mul_a3_su2Haar : ∫ u, u.a2 * u.a3 ∂su2Haar = 0 := by
  have h := integral_mul_left_su2Haar qj (fun u => u.a0 * u.a1)
  have hfun : (fun u => (qj * u).a0 * (qj * u).a1) = fun u => u.a2 * u.a3 := by
    funext u; rw [(qj_mul_coords u).1, (qj_mul_coords u).2.1]; ring
  rw [hfun, integral_a0_mul_a1_su2Haar] at h
  exact h

/-- Unified Peter–Weyl orthogonality for `toVec4`:
    `∫ u, toVec4 u i * toVec4 u j ∂su2Haar = if i = j then 1 / 4 else 0`. -/
theorem integral_toVec4_mul_su2Haar (i j : Fin 4) :
    ∫ u, SU2.toVec4 u i * SU2.toVec4 u j ∂su2Haar = if i = j then (1 / 4 : ℝ) else 0 := by
  fin_cases i <;> fin_cases j <;> simp only [SU2.toVec4, ↓reduceIte, ← sq]
  · exact integral_a0_sq_su2Haar
  · exact integral_a0_mul_a1_su2Haar
  · exact integral_a0_mul_a2_su2Haar
  · exact integral_a0_mul_a3_su2Haar
  · simpa [mul_comm] using integral_a0_mul_a1_su2Haar
  · exact integral_a1_sq_su2Haar
  · exact integral_a1_mul_a2_su2Haar
  · exact integral_a1_mul_a3_su2Haar
  · simpa [mul_comm] using integral_a0_mul_a2_su2Haar
  · simpa [mul_comm] using integral_a1_mul_a2_su2Haar
  · exact integral_a2_sq_su2Haar
  · exact integral_a2_mul_a3_su2Haar
  · simpa [mul_comm] using integral_a0_mul_a3_su2Haar
  · simpa [mul_comm] using integral_a1_mul_a3_su2Haar
  · simpa [mul_comm] using integral_a2_mul_a3_su2Haar
  · exact integral_a3_sq_su2Haar

/-- **Exact Haar integral of `halfTr (u * v⁻¹)` vanishes for every fixed `v ∈ SU(2)`.** -/
theorem integral_halfTr_mul_inv_su2Haar (v : SU2) :
    ∫ u, SU2.halfTr (u * v⁻¹) ∂su2Haar = 0 := by
  rw [integral_mul_right_su2Haar v⁻¹ SU2.halfTr, integral_halfTr_su2Haar]

/-- **Exact Haar second moment of `halfTr (u * v⁻¹)` equals `1 / 4` for every fixed `v ∈ SU(2)`.** -/
theorem integral_halfTr_mul_inv_sq_su2Haar (v : SU2) :
    ∫ u, (SU2.halfTr (u * v⁻¹)) ^ 2 ∂su2Haar = 1 / 4 := by
  rw [integral_mul_right_su2Haar v⁻¹ (fun u => (SU2.halfTr u) ^ 2)]
  exact integral_a0_sq_su2Haar

-- ============================================================================
-- Section 3: Actual Product Haar Measure `prodHaar` & Exact Local Gauge Invariance
-- ============================================================================

/-- **Actual product Haar probability measure `∏_{l ∈ L} dH(U_l)` on `L → SU2`.** -/
noncomputable def prodHaar (L : Type*) [Fintype L] : Measure (L → SU2) :=
  Measure.pi (fun _ : L => su2Haar)

instance isProbabilityMeasure_prodHaar (L : Type*) [Fintype L] :
    IsProbabilityMeasure (prodHaar L) := by
  unfold prodHaar
  infer_instance

section GaugeInvariance

variable {V L : Type*} [Fintype L] {src dst : L → V}

/-- Local gauge transformation packaged as a measurable equivalence `(L → SU2) ≃ᵐ (L → SU2)`. -/
def gaugeTransformEquiv (src dst : L → V) (g : V → SU2) : (L → SU2) ≃ᵐ (L → SU2) where
  toFun := gaugeTransform src dst g
  invFun := gaugeTransform src dst (fun v => (g v)⁻¹)
  left_inv U := by
    funext l
    change (g (src l))⁻¹ * ((g (src l) * (U l * (g (dst l))⁻¹)) * ((g (dst l))⁻¹)⁻¹) = U l
    group
  right_inv U := by
    funext l
    change g (src l) * (((g (src l))⁻¹ * (U l * ((g (dst l))⁻¹)⁻¹)) * (g (dst l))⁻¹) = U l
    group
  measurable_toFun := by
    refine measurable_pi_lambda _ fun l => ?_
    exact ((continuous_const_mul (g (src l))).comp
      (continuous_mul_const (g (dst l))⁻¹)).measurable.comp (measurable_pi_apply l)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun l => ?_
    exact ((continuous_const_mul (g (src l))⁻¹).comp
      (continuous_mul_const ((g (dst l))⁻¹)⁻¹)).measurable.comp (measurable_pi_apply l)

/-- **Exact local gauge invariance of the product Haar measure `prodHaar L`:**
    `gaugeTransform src dst g` is measure-preserving for `prodHaar L`. -/
theorem measurePreserving_gaugeTransform (g : V → SU2) :
    MeasurePreserving (gaugeTransform src dst g) (prodHaar L) (prodHaar L) := by
  unfold prodHaar
  exact MeasureTheory.measurePreserving_pi
    (fun _ : L => su2Haar) (fun _ : L => su2Haar)
    (fun l => measurePreserving_mul_left_right (g (src l)) (g (dst l))⁻¹)

/-- **Exact pushforward invariance of `prodHaar L` under local gauge transformations:**
    `Measure.map (gaugeTransform src dst g) (prodHaar L) = prodHaar L`. -/
theorem prodHaar_map_gaugeTransform (g : V → SU2) :
    Measure.map (gaugeTransform src dst g) (prodHaar L) = prodHaar L :=
  (measurePreserving_gaugeTransform (src := src) (dst := dst) g).map_eq

/-- **Exact local gauge invariance of the physical Wilson measure `wilsonMeasure (prodHaar L) β P`:**
    `Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L) β P) = wilsonMeasure (prodHaar L) β P`. -/
theorem wilsonMeasure_map_gaugeTransform (g : V → SU2) (β : ℝ) (P : Finset (Plaq src dst)) :
    Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L) β P) =
      wilsonMeasure (prodHaar L) β P := by
  have hmp := measurePreserving_gaugeTransform (src := src) (dst := dst) g
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs]
  have hw : ∀ U, ENNReal.ofReal (wilsonWeight β P (gaugeTransform src dst g U)) =
      ENNReal.ofReal (wilsonWeight β P U) := fun U => by
    unfold wilsonWeight
    rw [wilsonAction_gaugeTransform]
  have hcomp :
      ∫⁻ U in (gaugeTransform src dst g) ⁻¹' s, ENNReal.ofReal (wilsonWeight β P U) ∂(prodHaar L) =
      ∫⁻ U in (gaugeTransform src dst g) ⁻¹' s,
        ENNReal.ofReal (wilsonWeight β P (gaugeTransform src dst g U)) ∂(prodHaar L) := by
    refine setLIntegral_congr_fun (hmp.measurable hs) (fun U _ => (hw U).symm)
  rw [hcomp]
  exact hmp.setLIntegral_comp_preimage_emb (gaugeTransformEquiv src dst g).measurableEmbedding
    (fun U => ENNReal.ofReal (wilsonWeight β P U)) s

/-- **Exact local gauge invariance of physical Wilson expectations `wilsonExpect (prodHaar L) β P`:**
    for every observable `F : (L → SU2) → ℝ`,
    `wilsonExpect (prodHaar L) β P (fun U => F (gaugeTransform src dst g U)) = wilsonExpect (prodHaar L) β P F`. -/
theorem wilsonExpect_gaugeTransform (g : V → SU2) (β : ℝ) (P : Finset (Plaq src dst))
    (F : (L → SU2) → ℝ) :
    wilsonExpect (prodHaar L) β P (fun U => F (gaugeTransform src dst g U)) =
      wilsonExpect (prodHaar L) β P F := by
  unfold wilsonExpect
  congr 1
  have hw : ∀ U, wilsonWeight β P U = wilsonWeight β P (gaugeTransform src dst g U) := fun U => by
    unfold wilsonWeight
    rw [wilsonAction_gaugeTransform]
  have hrew :
      (fun U => F (gaugeTransform src dst g U) * wilsonWeight β P U) =
      (fun U => (fun W => F W * wilsonWeight β P W) (gaugeTransform src dst g U)) := by
    funext U
    rw [hw U]
  rw [hrew]
  exact (measurePreserving_gaugeTransform (src := src) (dst := dst) g).integral_comp
    (gaugeTransformEquiv src dst g).measurableEmbedding (fun W => F W * wilsonWeight β P W)

-- ============================================================================
-- Section 4: Unconditional Zero-Mean Wilson Action & Action Positivity (`β ≥ 0`)
-- ============================================================================

/-- Coordinate action of the single-link center-symmetry flip at `l0`. -/
def flipCoord [DecidableEq L] (l0 l : L) (u : SU2) : SU2 :=
  if l = l0 then negOne * u else u

/-- Single-link center-symmetry flip: multiplies link `l0` by `-1 ∈ SU(2)` and fixes all other links. -/
def flipLink [DecidableEq L] (l0 : L) (U : L → SU2) : L → SU2 :=
  fun l => flipCoord l0 l (U l)

omit [Fintype L] in
lemma flipLink_eq_update [DecidableEq L] (l0 : L) (U : L → SU2) :
    flipLink l0 U = Function.update U l0 (negOne * U l0) := by
  funext l
  unfold flipLink flipCoord Function.update
  by_cases h : l = l0
  · subst h; simp
  · simp [h]

omit [Fintype L] in
lemma flipLink_involutive [DecidableEq L] (l0 : L) :
    Function.Involutive (flipLink l0) := by
  intro U
  funext l
  unfold flipLink flipCoord
  by_cases h : l = l0
  · simp [h, ← mul_assoc, negOne_mul_negOne]
  · simp [h]

omit [Fintype L] in
lemma measurable_flipCoord [DecidableEq L] (l0 l : L) :
    Measurable (flipCoord l0 l) := by
  unfold flipCoord
  by_cases h : l = l0
  · simp only [h, ↓reduceIte]
    exact (continuous_const_mul negOne).measurable
  · simp only [h, ↓reduceIte]
    exact measurable_id

/-- Single-link center flip packaged as a measurable equivalence `(L → SU2) ≃ᵐ (L → SU2)`. -/
def flipLinkEquiv [DecidableEq L] (l0 : L) : (L → SU2) ≃ᵐ (L → SU2) where
  toFun := flipLink l0
  invFun := flipLink l0
  left_inv := flipLink_involutive l0
  right_inv := flipLink_involutive l0
  measurable_toFun :=
    measurable_pi_lambda _ fun l => (measurable_flipCoord l0 l).comp (measurable_pi_apply l)
  measurable_invFun :=
    measurable_pi_lambda _ fun l => (measurable_flipCoord l0 l).comp (measurable_pi_apply l)

/-- Single-link center flip preserves the product Haar measure `prodHaar L`. -/
theorem measurePreserving_flipLink [DecidableEq L] (l0 : L) :
    MeasurePreserving (flipLink l0) (prodHaar L) (prodHaar L) := by
  unfold prodHaar flipLink
  refine MeasureTheory.measurePreserving_pi
    (fun _ : L => su2Haar) (fun _ : L => su2Haar) (f := flipCoord l0) (fun l => ?_)
  unfold flipCoord
  by_cases h : l = l0
  · simp only [h, ↓reduceIte]
    exact measurePreserving_mul_left negOne
  · simp only [h, ↓reduceIte]
    exact MeasurePreserving.id su2Haar

omit [Fintype L] in
/-- Multiplying a single link `l0` by `-1` negates `halfTr (plaqHolonomy U p)` whenever
    `p` traverses `l0` once. -/
lemma halfTr_plaqHolonomy_flipLink [DecidableEq L] (l0 : L) (U : L → SU2) (p : Plaq src dst)
    (honce : PlaqContainsOnce l0 p) :
    SU2.halfTr (plaqHolonomy (flipLink l0 U) p) = -SU2.halfTr (plaqHolonomy U p) := by
  rw [halfTr_plaqHolonomy_eq_inner4 l0 (flipLink l0 U) p honce,
      halfTr_plaqHolonomy_eq_inner4 l0 U p honce,
      flipLink_eq_update l0 U,
      plaqStapleVec_update_eq l0 (negOne * U l0) U p honce,
      Function.update_self]
  unfold SU2.inner4
  rcases negOne_mul_coords (U l0) with ⟨h0, h1, h2, h3⟩
  rw [h0, h1, h2, h3]
  ring

/-- **Exact unconditional zero mean of every simple plaquette under `prodHaar L`:**
    if plaquette `p` traverses at least one link `l0` once, then
    `∫ U, SU2.halfTr (plaqHolonomy U p) ∂(prodHaar L) = 0`. -/
theorem integral_halfTr_plaqHolonomy_prodHaar [DecidableEq L]
    (p : Plaq src dst) (hsimple : ∃ l0 : L, PlaqContainsOnce l0 p) :
    ∫ U, SU2.halfTr (plaqHolonomy U p) ∂(prodHaar L) = 0 := by
  rcases hsimple with ⟨l0, honce⟩
  have h1 :
      ∫ U, SU2.halfTr (plaqHolonomy (flipLink l0 U) p) ∂(prodHaar L) =
        ∫ U, SU2.halfTr (plaqHolonomy U p) ∂(prodHaar L) :=
    (measurePreserving_flipLink l0).integral_comp
      (flipLinkEquiv l0).measurableEmbedding (fun U => SU2.halfTr (plaqHolonomy U p))
  have h2 :
      ∫ U, SU2.halfTr (plaqHolonomy (flipLink l0 U) p) ∂(prodHaar L) =
        -(∫ U, SU2.halfTr (plaqHolonomy U p) ∂(prodHaar L)) := by
    simp_rw [halfTr_plaqHolonomy_flipLink l0 _ p honce]
    exact integral_neg (fun U => SU2.halfTr (plaqHolonomy U p))
  linarith

/-- **Exact unconditional zero mean of the finite-volume Wilson action under `prodHaar L`:**
    for any simple plaquette set `P` (every `p ∈ P` traverses at least one link once),
    `∫ U, wilsonAction P U ∂(prodHaar L) = 0`. -/
theorem integral_wilsonAction_prodHaar [DecidableEq L]
    (P : Finset (Plaq src dst))
    (hsimple : ∀ p ∈ P, ∃ l0 : L, PlaqContainsOnce l0 p) :
    ∫ U, wilsonAction P U ∂(prodHaar L) = 0 := by
  unfold wilsonAction
  have hint : ∀ p ∈ P, Integrable (fun U => SU2.halfTr (plaqHolonomy U p)) (prodHaar L) := fun p _ => by
    refine Integrable.of_bound
      (SU2.measurable_halfTr.comp (measurable_plaqHolonomy p)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs]
    exact SU2.abs_halfTr_le_one _
  rw [integral_finsetSum P hint]
  exact Finset.sum_eq_zero fun p hp => integral_halfTr_plaqHolonomy_prodHaar p (hsimple p hp)

/-- **Unconditional Positivity of Average Wilson Action (`β ≥ 0`) on Actual Product Haar Measure:**
    discharges the zero-mean base-measure hypothesis of `wilsonExpect_action_nonneg_of_zero_mean`
    using the actual normalized product Haar measure `prodHaar L`. -/
theorem wilsonExpect_prodHaar_action_nonneg [DecidableEq L]
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaq src dst))
    (hsimple : ∀ p ∈ P, ∃ l0 : L, PlaqContainsOnce l0 p) :
    0 ≤ wilsonExpect (prodHaar L) β P (wilsonAction P) :=
  wilsonExpect_action_nonneg_of_zero_mean (prodHaar L) hβ P
    (integral_wilsonAction_prodHaar P hsimple)

end GaugeInvariance

end SU2Haar

end MathIR.YM.SU2ProductHaarWilsonMeasure

#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.isProbabilityMeasure_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.isMulLeftInvariant_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.isMulRightInvariant_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.isInvInvariant_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_halfTr_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_a0_sq_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_toVec4_mul_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_halfTr_mul_inv_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_halfTr_mul_inv_sq_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.prodHaar_map_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.wilsonMeasure_map_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.wilsonExpect_gaugeTransform
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.integral_wilsonAction_prodHaar
#print axioms MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar.wilsonExpect_prodHaar_action_nonneg
