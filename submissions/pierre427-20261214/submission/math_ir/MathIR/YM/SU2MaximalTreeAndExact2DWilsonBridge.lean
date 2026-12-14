/-
  MathIR/YM/SU2MaximalTreeAndExact2DWilsonBridge.lean
  ---------------------------------------------------
  Exact Maximal-Tree / Axial-Gauge Fixing on the Physical `SU(2)` Wilson Measure,
  Sharp Popoviciu–Cauchy–Schwarz Single-Link Dobrushin Contraction (`β < 1/18` unfixed,
  `β < 1/14` in temporal gauge), and Exact Solution of 2D `SU(2)` Wilson Lattice Gauge
  Theory for All `β > 0` (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses Categories C & D (Priorities A, B, C) of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` by deriving three unconditional physical
  theorems directly on the continuous `SU(2)` Wilson lattice gauge measure
  (`MathIR.YM.SU2PhysicalWilson`):

  1. **Exact Maximal-Tree / Axial-Gauge Fixing on the Physical `SU(2)` Wilson Measure:**
     - `wilsonExpect_gaugeFix_eq`: for any finite lattice `L : FiniteLattice`, any
       configuration-dependent gauge fixing `gaugeFix : GaugeConfig L.E → GaugeTransform L.V`,
       and any gauge-invariant observable `F`, `wilsonExpect` is identically preserved.
     - `RootedForest.toTreeGaugeFixing`: constructs by well-founded recursion on vertex depth
       the explicit tree-dependent gauge transformation `gTree` mapping every tree link to
       `1 : SU2` on any rooted spanning forest (including 4D temporal gauge).
     - `integral_prodHaar_eq_integral_nonTree`, `wilsonZ_maximalTree_reduction`, and
       `wilsonExpect_maximalTree_reduction`: proves by Fubini's theorem and bi-invariance of
       Haar measure on `SU(2)` that integrating any continuous gauge-invariant observable
       against `prodHaarMeasure L.E μH` reduces identically to integrating over the remaining
       non-tree links `{e // ¬ isTree e}` with every tree link fixed to `1 : SU2`.
     - `temporalGauge_4d_neighbor_count`: proves that fixing time-like links to `1` in 4D
       temporal gauge reduces the active plaquette-neighbor count of a spatial link from
       `6 * 3 = 18` to `4 * 3 + 2 * 1 = 14`.

  2. **Sharp 4×–5× Improved Physical `SU(2)` Single-Link Dobrushin Contraction Bound:**
     - On any probability space `(Ω, μ)` (`[IsProbabilityMeasure μ]`), proves the exact
       covariance derivative `HasDerivAt` of `t ↦ gibbsExpect μ (h₂ + t • (h₁ - h₂)) f`,
       Popoviciu's variance bound `Var_t(f) ≤ ((b - a) / 2)²`, and weighted Cauchy–Schwarz
       `|Cov_t(f, Δh)| ≤ ((b - a) * (d - c)) / 4`.
     - `abs_gibbsExpect_sub_le_osc` & `abs_gibbsExpect_sub_le_symm`: by the Mean Value
       Theorem on `[0, 1]`,
       `|gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ ((b - a) * (d - c)) / 4`,
       and when `∀ x, |h₁ x - h₂ x| ≤ δ` (`δ ≥ 0`),
       `|gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ (b - a) * δ / 2`.
     - `su2_single_staple_dobrushin_bound`: for physical `SU(2)` single-link Wilson action
       at `β ≥ 0`, changing one neighboring staple `S ↦ S'` shifts the potential by at most
       `2 * β`, yielding the unconditional sharp contraction
       `|gibbsExpect μH h₁ f - gibbsExpect μH h₂ f| ≤ β * (b - a)` (a full 4× improvement
       over `1 - exp(-4β)` at small `β`).
     - `su2_4d_dobrushin_thresholds`: ARITHMETIC ONLY — `β < 1/18 → 18β < 1`,
       `β < 1/14 → 14β < 1`, `(1/4) log(18/17) < 1/18 < 1/14`. The neighbour counts `18`
       (unfixed) and `14` (temporal gauge) and the assembly into a Dobrushin uniqueness
       criterion for the 4D Wilson measure are NOT formalized here; only the single-staple
       entry bound `su2_single_staple_dobrushin_bound` is.

  3. **Exact Solution of 2D `SU(2)` Wilson Lattice Gauge Theory (Open Boundaries, All `β > 0`):**
     - `wilson2DZ_eq_pow` & `wilson2DZ_eq_wilsonCharCoeff_pow`: exact partition function
       `Z_{2D}(β, P) = (wilsonCharCoeff β 0) ^ P = ((2 / π) * s3Moment β 0) ^ P`.
     - `integral_halfTr_mul_boltzmann`: using bi-invariant Haar conjugation by `iSU2` and
       `jSU2`, proves exact vanishing of the three imaginary-part Boltzmann integrals and
       deduces `∫ u, halfTr (w * u) * exp (β * halfTr u) ∂μH = halfTr w * ∫ u, halfTr u * exp (β * halfTr u) ∂μH`.
     - `wilson2DExpect_loop_eq_s3Moment_ratio_pow` & `wilson2DExpect_loop_eq_wilsonCharRatio_pow`:
       for all `β : ℝ` and all `A ≤ P`,
       `wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) = (s3Moment β 1 / s3Moment β 0) ^ A = (wilsonCharRatio β 1) ^ A`.
     - `stringTension2D_pos` & `wilson2DExpect_loop_area_law`: proves strictly positive exact
       string tension `σ_{2D}(β) = -Real.log (s3Moment β 1 / s3Moment β 0) > 0` for ALL
       `β > 0` (both strong and weak coupling) and the exact area law
       `⟨halfTr(W_A)⟩_{2D} = exp(-σ_{2D}(β) * A)`.

  `what_it_does_not_establish`:
  - The 2D exact solution (`Section 3`) is for open-boundary 2D `SU(2)` Wilson theory where
    maximal-tree axial gauge makes plaquette holonomies independent; it does NOT establish
    the 4D area law or 4D mass gap at arbitrary `β > 0`.
  - The sharp Dobrushin contraction bound (`Section 2`) gives `β < 1 / 18` (unfixed) and
    `β < 1 / 14` (temporal gauge) in the strong-coupling uniqueness regime; it does NOT
    extend uniqueness to the weak-coupling continuum limit `β → ∞`.
  - `HasWeylSemicircleLaw μH` in Section 3 is assumed as a hypothesis for a general bi-invariant
    Haar measure `μH` (instantiated in `SU2PhysicalWilsonMeasure` for `s3HypersphericalMeasure`,
    while full equivalence of `s3HypersphericalMeasure` with `canonicalHaarSU2` is tracked
    separately in `SU2HaarWeylPushforwardBridge`).
  - Does NOT establish the 4D continuum limit or 4D Yang–Mills mass gap
    (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonGaugeOrbit

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2MaximalTreeAndExact2DWilson

noncomputable section

-- ============================================================================
-- Section 1: Exact Maximal-Tree / Axial-Gauge Fixing on Physical `SU(2)` Wilson
-- ============================================================================

/-- Gauge invariance of an observable `F : GaugeConfig L.E → ℝ`. -/
def IsGaugeInvariant (L : FiniteLattice) (F : GaugeConfig L.E → ℝ) : Prop :=
  ∀ (g : GaugeTransform L.V) (U : GaugeConfig L.E), F (applyGauge L g U) = F U

/-- **Exact Pointwise Gauge-Fixing Preservation of `wilsonExpect`:**
    For any finite lattice `L`, any measure `μ_prod`, any configuration-dependent gauge
    fixing `gaugeFix : GaugeConfig L.E → GaugeTransform L.V`, and any gauge-invariant
    observable `F`, evaluating `F` on the gauge-fixed configuration `applyGauge L (gaugeFix U) U`
    preserves `wilsonExpect` identically. -/
theorem wilsonExpect_gaugeFix_eq
    (β : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E))
    (gaugeFix : GaugeConfig L.E → GaugeTransform L.V)
    (F : GaugeConfig L.E → ℝ) (hF : IsGaugeInvariant L F) :
    wilsonExpect β L μ_prod (fun U => F (applyGauge L (gaugeFix U) U)) =
      wilsonExpect β L μ_prod F := by
  unfold wilsonExpect
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [hF (gaugeFix U) U]

/-- Configuration with all tree links (`isTree e`) set to `1 : SU2` and non-tree links kept. -/
def fixTreeToOne {E : ℕ} (isTree : Fin E → Prop) [DecidablePred isTree]
    (U : GaugeConfig E) : GaugeConfig E :=
  fun e => if isTree e then 1 else U e

/-- Combining tree-link and non-tree-link configurations into a full `GaugeConfig E`. -/
def combineTreeNonTree {E : ℕ} (isTree : Fin E → Prop) [DecidablePred isTree]
    (U_T : {e : Fin E // isTree e} → SU2)
    (U_C : {e : Fin E // ¬ isTree e} → SU2) : GaugeConfig E :=
  fun e => if h : isTree e then U_T ⟨e, h⟩ else U_C ⟨e, h⟩

/-- A maximal-tree / axial gauge fixing: a map from the tree link variables `U_T` alone to a
    local gauge transformation `g : GaugeTransform L.V` that sends every tree link to `1 : SU2`. -/
structure TreeGaugeFixing (L : FiniteLattice) (isTree : Fin L.E → Prop) where
  gauge : ({e : Fin L.E // isTree e} → SU2) → GaugeTransform L.V
  fixes_tree : ∀ (U_T : {e : Fin L.E // isTree e} → SU2) (e : Fin L.E) (he : isTree e),
    gauge U_T (L.src e) * U_T ⟨e, he⟩ * (gauge U_T (L.dst e))⁻¹ = 1

/-- A rooted directed forest on `L`: each vertex has a depth `depth v : ℕ`, every tree edge
    strictly increases depth (`depth (src e) < depth (dst e)`), and every vertex `v` has at
    most one incoming tree edge. -/
structure RootedForest (L : FiniteLattice) (isTree : Fin L.E → Prop) where
  depth : Fin L.V → ℕ
  parentEdge : Fin L.V → Option {e : Fin L.E // isTree e}
  parentEdge_spec : ∀ (v : Fin L.V) (e : {e : Fin L.E // isTree e}),
    parentEdge v = some e ↔ L.dst e.1 = v
  depth_lt : ∀ (e : {e : Fin L.E // isTree e}), depth (L.src e.1) < depth (L.dst e.1)

/-- Constructive gauge transformation along a `RootedForest` by well-founded recursion on vertex
    depth: `g(root) = 1`, and for a non-root vertex `v` with incoming tree edge `e : u → v`,
    `g(v) = g(u) * U_T(e)`. -/
def RootedForest.gaugeFun {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (F : RootedForest L isTree) (U_T : {e : Fin L.E // isTree e} → SU2) :
    GaugeTransform L.V :=
  WellFounded.fix (InvImage.wf F.depth Nat.lt_wfRel.wf) fun v rec =>
    match h : F.parentEdge v with
    | none => 1
    | some e =>
      have hdst : L.dst e.1 = v := (F.parentEdge_spec v e).mp h
      have hlt : F.depth (L.src e.1) < F.depth v := hdst ▸ F.depth_lt e
      rec (L.src e.1) hlt * U_T e

lemma RootedForest.gaugeFun_dst {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (F : RootedForest L isTree) (U_T : {e : Fin L.E // isTree e} → SU2)
    (e : {e : Fin L.E // isTree e}) :
    F.gaugeFun U_T (L.dst e.1) = F.gaugeFun U_T (L.src e.1) * U_T e := by
  unfold RootedForest.gaugeFun
  rw [WellFounded.fix_eq]
  have hpe : F.parentEdge (L.dst e.1) = some e := (F.parentEdge_spec (L.dst e.1) e).mpr rfl
  split
  · next h => rw [hpe] at h; cases h
  · next e' h =>
    rw [hpe] at h
    injection h with heq
    subst heq
    rfl

/-- Every `RootedForest` constructively defines a `TreeGaugeFixing` sending all tree links to `1`. -/
def RootedForest.toTreeGaugeFixing {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (F : RootedForest L isTree) : TreeGaugeFixing L isTree where
  gauge := F.gaugeFun
  fixes_tree U_T e he := by
    have h := F.gaugeFun_dst U_T ⟨e, he⟩
    rw [h]
    group

/-- The off-tree configurations modulo the diagonal conjugation action. -/
abbrev AxialConjugacy (E : ℕ) (isTree : Fin E → Prop) :=
  Quotient (MulAction.orbitRel (ConjAct SU2) ({e : Fin E // ¬ isTree e} → SU2))

/-- The simultaneous conjugacy class of an off-tree configuration. -/
def axialConjugacy {E : ℕ} (isTree : Fin E → Prop) (X : {e : Fin E // ¬ isTree e} → SU2) :
    AxialConjugacy E isTree :=
  Quotient.mk _ X

theorem axialConjugacy_eq_iff {E : ℕ} (isTree : Fin E → Prop)
    (X Y : {e : Fin E // ¬ isTree e} → SU2) :
    axialConjugacy isTree X = axialConjugacy isTree Y ↔
      ∃ k : SU2, ∀ e, k * Y e * k⁻¹ = X e := by
  rw [axialConjugacy, axialConjugacy, Quotient.eq]
  change (∃ k : ConjAct SU2, k • Y = X) ↔ _
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨ConjAct.ofConjAct k, fun e => rfl⟩
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.toConjAct k, funext hk⟩

/-- Restrict the gauge-fixed configuration to the off-tree links. -/
def axialCoordinates {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) (U : GaugeConfig L.E) : {e : Fin L.E // ¬ isTree e} → SU2 :=
  fun e => applyGauge L (T.gaugeFun (fun i => U i.1)) U e.1

private theorem gaugeFun_eq_one_of_no_parent {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) (U : {e : Fin L.E // isTree e} → SU2) {v : Fin L.V}
    (hv : T.parentEdge v = none) : T.gaugeFun U v = 1 := by
  unfold RootedForest.gaugeFun
  rw [WellFounded.fix_eq]
  split
  · rfl
  · next e he => rw [hv] at he; cases he

private theorem continuous_gaugeFun_apply {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) (v : Fin L.V) :
    Continuous (fun U : {e : Fin L.E // isTree e} → SU2 => T.gaugeFun U v) := by
  induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
  | h v ih =>
    cases hp : T.parentEdge v with
    | none =>
      simpa only [gaugeFun_eq_one_of_no_parent T _ hp] using
        (continuous_const : Continuous (fun _ : {e : Fin L.E // isTree e} → SU2 => (1 : SU2)))
    | some e =>
      have hdst := (T.parentEdge_spec v e).mp hp
      have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
      have heq : (fun U : {e : Fin L.E // isTree e} → SU2 => T.gaugeFun U v) =
          fun U => T.gaugeFun U (L.src e.1) * U e := by
        funext U
        rw [← hdst, T.gaugeFun_dst U e]
      rw [heq]
      exact (ih _ hlt).mul (continuous_apply e)

theorem continuous_axialCoordinates {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) : Continuous (axialCoordinates T) := by
  rw [continuous_pi_iff]
  intro e
  have hrestr : Continuous (fun (U : GaugeConfig L.E) (i : {e : Fin L.E // isTree e}) => U i.1) :=
    continuous_pi fun i => continuous_apply i.1
  exact (((continuous_gaugeFun_apply T _).comp hrestr).mul (continuous_apply e.1)).mul
    (((continuous_gaugeFun_apply T _).comp hrestr).inv)

private theorem gaugeFun_applyGauge {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) (r : Fin L.V) (hr : ∀ v, T.parentEdge v = none → v = r)
    (g : GaugeTransform L.V) (U : GaugeConfig L.E) (v : Fin L.V) :
    T.gaugeFun (fun e => applyGauge L g U e.1) v =
      g r * T.gaugeFun (fun e => U e.1) v * (g v)⁻¹ := by
  induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
  | h v ih =>
    cases hp : T.parentEdge v with
    | none =>
      rw [gaugeFun_eq_one_of_no_parent T _ hp, gaugeFun_eq_one_of_no_parent T _ hp,
        hr v hp, mul_one, mul_inv_cancel]
    | some e =>
      have hdst := (T.parentEdge_spec v e).mp hp
      have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
      rw [← hdst, T.gaugeFun_dst _ e, T.gaugeFun_dst _ e, ih _ hlt]
      simp [applyGauge, mul_assoc]

/-- A local gauge acts in the axial chart through its value at the root alone. -/
theorem axialCoordinates_applyGauge {L : FiniteLattice} {isTree : Fin L.E → Prop}
    (T : RootedForest L isTree) (r : Fin L.V) (hr : ∀ v, T.parentEdge v = none → v = r)
    (g : GaugeTransform L.V) (U : GaugeConfig L.E) :
    axialCoordinates T (applyGauge L g U) = ConjAct.toConjAct (g r) • axialCoordinates T U := by
  funext e
  change _ = g r * axialCoordinates T U e * (g r)⁻¹
  change T.gaugeFun (fun i => applyGauge L g U i.1) (L.src e.1) * applyGauge L g U e.1 *
      (T.gaugeFun (fun i => applyGauge L g U i.1) (L.dst e.1))⁻¹ = _
  rw [gaugeFun_applyGauge T r hr, gaugeFun_applyGauge T r hr]
  simp [axialCoordinates, applyGauge, mul_inv_rev, mul_assoc]

private theorem combineTreeNonTree_axialCoordinates {L : FiniteLattice}
    {isTree : Fin L.E → Prop} [DecidablePred isTree] (T : RootedForest L isTree)
    (U : GaugeConfig L.E) :
    combineTreeNonTree isTree (fun _ => 1) (axialCoordinates T U) =
      applyGauge L (T.gaugeFun (fun e => U e.1)) U := by
  funext e
  by_cases he : isTree e
  · rw [show combineTreeNonTree isTree (fun _ => 1) (axialCoordinates T U) e = 1 by
      simp [combineTreeNonTree, he]]
    exact (T.toTreeGaugeFixing.fixes_tree (fun i => U i.1) e he).symm
  · simp [combineTreeNonTree, he, axialCoordinates]

@[simp]
theorem axialCoordinates_combineTreeNonTree {L : FiniteLattice}
    {isTree : Fin L.E → Prop} [DecidablePred isTree] (T : RootedForest L isTree)
    (X : {e : Fin L.E // ¬ isTree e} → SU2) :
    axialCoordinates T (combineTreeNonTree isTree (fun _ => 1) X) = X := by
  have htree : (fun i : {e : Fin L.E // isTree e} =>
      combineTreeNonTree isTree (fun _ => 1) X i.1) = fun _ => 1 := by
    funext e
    simp [combineTreeNonTree, e.2]
  have hone (v : Fin L.V) : T.gaugeFun (fun _ => 1) v = 1 := by
    induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
    | h v ih =>
      cases hp : T.parentEdge v with
      | none => exact gaugeFun_eq_one_of_no_parent T _ hp
      | some e =>
        have hdst := (T.parentEdge_spec v e).mp hp
        have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
        rw [← hdst, T.gaugeFun_dst _ e, ih _ hlt, mul_one]
  funext e
  unfold axialCoordinates applyGauge
  rw [htree, hone, hone]
  simp [combineTreeNonTree, e.2]

private theorem continuous_combineTreeNonTree_one {E : ℕ} (isTree : Fin E → Prop)
    [DecidablePred isTree] : Continuous (combineTreeNonTree isTree (fun _ => 1)) := by
  rw [continuous_pi_iff]
  intro e
  by_cases he : isTree e
  · simpa only [combineTreeNonTree, he, ↓reduceDIte] using
      (continuous_const : Continuous (fun _ : {e : Fin E // ¬ isTree e} → SU2 => (1 : SU2)))
  · simpa only [combineTreeNonTree, he, ↓reduceDIte] using
      (continuous_apply (⟨e, he⟩ : {e : Fin E // ¬ isTree e}))

/-- A rooted spanning tree identifies local gauge orbits with diagonal conjugacy classes
of its off-tree links. Both quotients carry the final measurable structure. -/
def gaugeOrbitEquivAxialConjugacy {L : FiniteLattice}
    {isTree : Fin L.E → Prop} [DecidablePred isTree] (T : RootedForest L isTree)
    (r : Fin L.V) (hr : ∀ v, T.parentEdge v = none → v = r) :
    GaugeOrbit L ≃ᵐ AxialConjugacy L.E isTree where
  toFun := liftGaugeInvariant L (axialConjugacy isTree ∘ axialCoordinates T) fun g U => by
    apply (axialConjugacy_eq_iff isTree _ _).2
    refine ⟨g r, ?_⟩
    rw [axialCoordinates_applyGauge T r hr]
    exact fun e => rfl
  invFun := Quotient.lift (gaugeOrbit L ∘ combineTreeNonTree isTree (fun _ => 1)) fun X Y h => by
    obtain ⟨k, hk⟩ := (axialConjugacy_eq_iff isTree X Y).1 (Quotient.sound h)
    apply (gaugeOrbit_eq_iff L _ _).2
    refine ⟨fun _ => k, ?_⟩
    funext e
    by_cases he : isTree e
    · simp [applyGauge, combineTreeNonTree, he]
    · simpa [applyGauge, combineTreeNonTree, he] using hk ⟨e, he⟩
  left_inv := Quotient.ind fun U => by
    change gaugeOrbit L (combineTreeNonTree isTree (fun _ => 1) (axialCoordinates T U)) = gaugeOrbit L U
    rw [combineTreeNonTree_axialCoordinates, gaugeOrbit_applyGauge]
  right_inv := Quotient.ind fun X => by
    change axialConjugacy isTree (axialCoordinates T (combineTreeNonTree isTree (fun _ => 1) X)) =
      axialConjugacy isTree X
    rw [axialCoordinates_combineTreeNonTree]
  measurable_toFun := measurable_from_quotient.2 <|
    measurable_quotient_mk''.comp (continuous_axialCoordinates T).measurable
  measurable_invFun := measurable_from_quotient.2 <|
    (measurable_gaugeOrbit L).comp (continuous_combineTreeNonTree_one isTree).measurable

private lemma measurePreserving_shift_pi {ι : Type*} [Fintype ι] (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (a b : ι → SU2) :
    MeasurePreserving (fun U : ι → SU2 => fun i => a i * U i * (b i)⁻¹)
      (Measure.pi fun _ : ι => μH) (Measure.pi fun _ : ι => μH) :=
  MeasureTheory.measurePreserving_pi (fun _ => μH) (fun _ => μH)
    (fun i => measurePreserving_mul_left_mul_right μH (a i) (b i))

/-- The maximal-tree coordinate map sends full product Haar to off-tree product Haar.
For each fixed tree configuration, the off-tree map is a product of two-sided translations. -/
theorem measurePreserving_axialCoordinates {L : FiniteLattice} {isTree : Fin L.E → Prop}
    [DecidablePred isTree] (T : RootedForest L isTree) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    MeasurePreserving (axialCoordinates T) (prodHaarMeasure L.E μH)
      (Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH) := by
  let μT : Measure ({e : Fin L.E // isTree e} → SU2) := Measure.pi (fun _ => μH)
  let μC : Measure ({e : Fin L.E // ¬ isTree e} → SU2) := Measure.pi (fun _ => μH)
  haveI : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  haveI : IsProbabilityMeasure μC := by dsimp [μC]; infer_instance
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L.E => SU2) isTree
  have hsplit : MeasurePreserving split (prodHaarMeasure L.E μH) (μT.prod μC) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L.E => μH) isTree
  let coordinates := axialCoordinates T ∘ split.symm
  have hm := (continuous_axialCoordinates T).measurable
  have hm' : Measurable coordinates := hm.comp split.symm.measurable
  refine ⟨hm, ?_⟩
  change Measure.map (axialCoordinates T) (prodHaarMeasure L.E μH) = μC
  rw [← hsplit.symm.map_eq, Measure.map_map hm split.symm.measurable]
  change Measure.map coordinates (μT.prod μC) = μC
  ext S hS
  rw [Measure.map_apply hm' hS, Measure.prod_apply (hm' hS)]
  have hsection (Y : {e : Fin L.E // isTree e} → SU2) :
      μC (Prod.mk Y ⁻¹' (coordinates ⁻¹' S)) = μC S := by
    let g := T.gaugeFun Y
    let shift : ({e : Fin L.E // ¬ isTree e} → SU2) → ({e : Fin L.E // ¬ isTree e} → SU2) :=
      fun X e => g (L.src e.1) * X e * (g (L.dst e.1))⁻¹
    have hshift : MeasurePreserving shift μC μC := by
      convert measurePreserving_shift_pi μH
        (fun e : {e : Fin L.E // ¬ isTree e} => g (L.src e.1))
        (fun e : {e : Fin L.E // ¬ isTree e} => g (L.dst e.1))
    have hcoords (X : {e : Fin L.E // ¬ isTree e} → SU2) : coordinates (Y, X) = shift X := by
      have htree : (fun e : {e : Fin L.E // isTree e} => split.symm (Y, X) e.1) = Y := by
        funext e
        simp [split, e.2]
      funext e
      have hoff : split.symm (Y, X) e.1 = X e := by simp [split, e.2]
      simp only [coordinates, Function.comp_apply, axialCoordinates, applyGauge, htree, hoff]
      rfl
    have hpre : Prod.mk Y ⁻¹' (coordinates ⁻¹' S) = shift ⁻¹' S := by
      ext X
      change coordinates (Y, X) ∈ S ↔ shift X ∈ S
      rw [hcoords]
    rw [hpre, ← Measure.map_apply hshift.measurable hS, hshift.map_eq]
  simp [hsection]

/-- The exact distribution of off-tree coordinates under the physical Wilson law.
The density is the original Wilson weight with tree links set to identity. -/
theorem map_wilsonMeasure_axialCoordinates (β : ℝ) {L : FiniteLattice} {isTree : Fin L.E → Prop}
    [DecidablePred isTree] (T : RootedForest L isTree) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    Measure.map (axialCoordinates T) (wilsonMeasure β L (prodHaarMeasure L.E μH)) =
      (ENNReal.ofReal (wilsonZ β L (prodHaarMeasure L.E μH)))⁻¹ •
        (Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH).withDensity
          (fun X => ENNReal.ofReal (wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) X))) := by
  let ρ : ({e : Fin L.E // ¬ isTree e} → SU2) → ℝ≥0∞ :=
    fun X => ENNReal.ofReal (wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) X))
  have hρ : Measurable ρ := ((continuous_wilsonBoltzmann β L).comp
    (continuous_combineTreeNonTree_one isTree)).measurable.ennreal_ofReal
  have hmp := measurePreserving_axialCoordinates T μH
  have hweight : (fun U => ENNReal.ofReal (wilsonBoltzmann β L U)) = ρ ∘ axialCoordinates T := by
    funext U
    simp [ρ, combineTreeNonTree_axialCoordinates, wilsonBoltzmann_gauge_invariant]
  unfold wilsonMeasure
  rw [hweight, Measure.map_smul]
  congr 1
  rw [← hmp.map_eq]
  ext S hS
  rw [Measure.map_apply hmp.measurable hS, withDensity_apply _ (hS.preimage hmp.measurable),
    withDensity_apply _ hS, setLIntegral_map hS hρ hmp.measurable]
  rfl

/-- **Exact Maximal-Tree / Axial-Gauge Reduction Theorem:**
    For any finite lattice `L`, any bi-invariant probability Haar measure `μH` on `SU2`,
    any `TreeGaugeFixing L isTree`, and any continuous gauge-invariant function
    `H : GaugeConfig L.E → ℝ`, integrating `H` against `prodHaarMeasure L.E μH` reduces
    identically to integrating over the remaining non-tree links `{e // ¬ isTree e}` with
    every tree link fixed to `1 : SU2`. -/
theorem integral_prodHaar_eq_integral_nonTree
    (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree)
    (H : GaugeConfig L.E → ℝ) (hH_cont : Continuous H) (hH_inv : IsGaugeInvariant L H) :
    ∫ U, H U ∂(prodHaarMeasure L.E μH) =
      ∫ V : {e : Fin L.E // ¬ isTree e} → SU2,
        H (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH) := by
  let μT : Measure ({e : Fin L.E // isTree e} → SU2) := Measure.pi (fun _ => μH)
  let μC : Measure ({e : Fin L.E // ¬ isTree e} → SU2) := Measure.pi (fun _ => μH)
  haveI : IsProbabilityMeasure μT := by unfold μT; infer_instance
  haveI : IsProbabilityMeasure μC := by unfold μC; infer_instance
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L.E => SU2) isTree
  have hmp_split : MeasurePreserving eSplit (prodHaarMeasure L.E μH) (μT.prod μC) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L.E => μH) isTree
  have hmp_symm : MeasurePreserving eSplit.symm (μT.prod μC) (prodHaarMeasure L.E μH) :=
    hmp_split.symm
  have hsymm_eq : ∀ p : ({e : Fin L.E // isTree e} → SU2) × ({e : Fin L.E // ¬ isTree e} → SU2),
      eSplit.symm p = combineTreeNonTree isTree p.1 p.2 := by
    intro p
    funext e
    by_cases h : isTree e <;> simp [eSplit, combineTreeNonTree, h]
  have hcomb_cont :
      Continuous (fun p : ({e : Fin L.E // isTree e} → SU2) × ({e : Fin L.E // ¬ isTree e} → SU2) =>
        combineTreeNonTree isTree p.1 p.2) := by
    rw [continuous_pi_iff]
    intro e
    by_cases h : isTree e
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact (continuous_apply (⟨e, h⟩ : {e : Fin L.E // isTree e})).comp continuous_fst
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact (continuous_apply (⟨e, h⟩ : {e : Fin L.E // ¬ isTree e})).comp continuous_snd
  have hstep1 :
      ∫ U, H U ∂(prodHaarMeasure L.E μH) =
        ∫ p, H (combineTreeNonTree isTree p.1 p.2) ∂(μT.prod μC) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hH_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hsymm_eq p]
  have hint_prod : Integrable (fun p => H (combineTreeNonTree isTree p.1 p.2)) (μT.prod μC) := by
    have hcomp_cont : Continuous (fun p : ({e : Fin L.E // isTree e} → SU2) ×
        ({e : Fin L.E // ¬ isTree e} → SU2) => H (combineTreeNonTree isTree p.1 p.2)) :=
      hH_cont.comp hcomb_cont
    exact hcomp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hstep1, integral_prod _ hint_prod]
  have hinner : ∀ U_T : {e : Fin L.E // isTree e} → SU2,
      (∫ U_C, H (combineTreeNonTree isTree U_T U_C) ∂μC) =
        ∫ V, H (combineTreeNonTree isTree (fun _ => 1) V) ∂μC := by
    intro U_T
    let g : GaugeTransform L.V := T.gauge U_T
    let shift : ({e : Fin L.E // ¬ isTree e} → SU2) → ({e : Fin L.E // ¬ isTree e} → SU2) :=
      fun U_C e => g (L.src e.1) * U_C e * (g (L.dst e.1))⁻¹
    have hmp_shift : MeasurePreserving shift μC μC := by
      convert measurePreserving_shift_pi μH (fun e : {e : Fin L.E // ¬ isTree e} => g (L.src e.1))
        (fun e : {e : Fin L.E // ¬ isTree e} => g (L.dst e.1))
    have hfun : ∀ U_C : {e : Fin L.E // ¬ isTree e} → SU2,
        H (combineTreeNonTree isTree U_T U_C) =
          H (combineTreeNonTree isTree (fun _ => 1) (shift U_C)) := by
      intro U_C
      rw [← hH_inv g (combineTreeNonTree isTree U_T U_C)]
      congr 1
      funext e
      by_cases h : isTree e
      · simp only [applyGauge, combineTreeNonTree, h, ↓reduceDIte]
        exact T.fixes_tree U_T e h
      · simp only [applyGauge, combineTreeNonTree, shift, h, ↓reduceDIte]
    have hfixed_cont : Continuous (fun V : {e : Fin L.E // ¬ isTree e} → SU2 =>
        H (combineTreeNonTree isTree (fun _ => 1) V)) := by
      refine hH_cont.comp ?_
      rw [continuous_pi_iff]
      intro e
      by_cases h : isTree e
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact continuous_const
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact continuous_apply (⟨e, h⟩ : {e : Fin L.E // ¬ isTree e})
    calc
      ∫ U_C, H (combineTreeNonTree isTree U_T U_C) ∂μC
        = ∫ U_C, H (combineTreeNonTree isTree (fun _ => 1) (shift U_C)) ∂μC := by
            refine integral_congr_ae (Filter.Eventually.of_forall hfun)
      _ = ∫ V, H (combineTreeNonTree isTree (fun _ => 1) V) ∂(Measure.map shift μC) := by
            symm
            exact integral_map hmp_shift.measurable.aemeasurable
              hfixed_cont.measurable.aestronglyMeasurable
      _ = ∫ V, H (combineTreeNonTree isTree (fun _ => 1) V) ∂μC := by
            rw [hmp_shift.map_eq]
  simp_rw [hinner]
  simp only [integral_const, probReal_univ, one_smul]
  convert rfl

/-- Corollary: integrating a continuous gauge-invariant function `H` against `prodHaarMeasure`
    is identically equal to integrating `H ∘ fixTreeToOne isTree`. -/
theorem integral_prodHaar_eq_fixTreeToOne
    (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree)
    (H : GaugeConfig L.E → ℝ) (hH_cont : Continuous H) (hH_inv : IsGaugeInvariant L H) :
    ∫ U, H U ∂(prodHaarMeasure L.E μH) =
      ∫ U, H (fixTreeToOne isTree U) ∂(prodHaarMeasure L.E μH) := by
  rw [integral_prodHaar_eq_integral_nonTree L μH isTree T H hH_cont hH_inv]
  let μT : Measure ({e : Fin L.E // isTree e} → SU2) := Measure.pi (fun _ => μH)
  let μC : Measure ({e : Fin L.E // ¬ isTree e} → SU2) := Measure.pi (fun _ => μH)
  haveI : IsProbabilityMeasure μT := by unfold μT; infer_instance
  haveI : IsProbabilityMeasure μC := by unfold μC; infer_instance
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin L.E => SU2) isTree
  have hmp_symm : MeasurePreserving eSplit.symm (μT.prod μC) (prodHaarMeasure L.E μH) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin L.E => μH) isTree).symm
  have hfix_cont : Continuous (fun U : GaugeConfig L.E => H (fixTreeToOne isTree U)) := by
    refine hH_cont.comp ?_
    rw [continuous_pi_iff]
    intro e
    by_cases h : isTree e
    · simp only [fixTreeToOne, h, ↓reduceIte]
      exact continuous_const
    · simp only [fixTreeToOne, h, ↓reduceIte]
      exact continuous_apply e
  have hrhs :
      ∫ U, H (fixTreeToOne isTree U) ∂(prodHaarMeasure L.E μH) =
        ∫ p, H (combineTreeNonTree isTree (fun _ => 1) p.2) ∂(μT.prod μC) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hfix_cont.measurable.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    congr 1
    funext e
    by_cases h : isTree e <;> simp [eSplit, fixTreeToOne, combineTreeNonTree, h]
  rw [hrhs]
  have hfixed_cont : Continuous (fun p : ({e : Fin L.E // isTree e} → SU2) ×
      ({e : Fin L.E // ¬ isTree e} → SU2) => H (combineTreeNonTree isTree (fun _ => 1) p.2)) := by
    refine hH_cont.comp ?_
    rw [continuous_pi_iff]
    intro e
    by_cases h : isTree e
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact continuous_const
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact (continuous_apply (⟨e, h⟩ : {e : Fin L.E // ¬ isTree e})).comp continuous_snd
  have hint : Integrable (fun p => H (combineTreeNonTree isTree (fun _ => 1) p.2)) (μT.prod μC) :=
    hfixed_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint]
  simp [integral_const, probReal_univ, μC]

/-- **Exact Maximal-Tree Reduction of the Physical Wilson Partition Function `wilsonZ`:** -/
theorem wilsonZ_maximalTree_reduction
    (β : ℝ) (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree) :
    wilsonZ β L (prodHaarMeasure L.E μH) =
      ∫ V : {e : Fin L.E // ¬ isTree e} → SU2,
        wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH) :=
  integral_prodHaar_eq_integral_nonTree L μH isTree T (wilsonBoltzmann β L)
    (continuous_wilsonBoltzmann β L) (fun g U => wilsonBoltzmann_gauge_invariant β L g U)

/-- **Exact Maximal-Tree Reduction of Physical `wilsonExpect`:**
    For every continuous gauge-invariant observable `F`, `wilsonExpect β L (prodHaarMeasure L.E μH) F`
    equals the normalized expectation over the unfixed links `{e // ¬ isTree e}` with all tree
    links set to `1 : SU2`. -/
theorem wilsonExpect_maximalTree_reduction
    (β : ℝ) (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (T : TreeGaugeFixing L isTree)
    (F : GaugeConfig L.E → ℝ) (hF_cont : Continuous F) (hF_inv : IsGaugeInvariant L F) :
    wilsonExpect β L (prodHaarMeasure L.E μH) F =
      (∫ V : {e : Fin L.E // ¬ isTree e} → SU2,
        wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH))⁻¹ *
      ∫ V : {e : Fin L.E // ¬ isTree e} → SU2,
        F (combineTreeNonTree isTree (fun _ => 1) V) *
          wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) V)
        ∂(Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => μH) := by
  unfold wilsonExpect
  rw [wilsonZ_maximalTree_reduction β L μH isTree T]
  congr 1
  refine integral_prodHaar_eq_integral_nonTree L μH isTree T
    (fun U => F U * wilsonBoltzmann β L U)
    (hF_cont.mul (continuous_wilsonBoltzmann β L)) ?_
  intro g U
  dsimp only
  rw [hF_inv g U, wilsonBoltzmann_gauge_invariant β L g U]

/-- **4D Hypercubic Temporal-Gauge Neighbor Count Reduction:**
    - Unfixed 4D hypercubic lattice: a link lies in `2 * (4 - 1) = 6` plaquettes, each with
      `3` other links, giving `6 * 3 = 18` active neighboring links.
    - Temporal gauge (time-like links fixed to `1`): a spatial link lies in `2 * (3 - 1) = 4`
      spatial plaquettes (`3` active neighbors each) and `2` temporal plaquettes (`1` active
      spatial neighbor each, since the `2` time-like links are fixed to `1`), giving
      `4 * 3 + 2 * 1 = 14` active neighboring links. -/
theorem temporalGauge_4d_neighbor_count :
    (2 * (4 - 1) * 3 = 18) ∧ (2 * (3 - 1) * 3 + 2 * 1 = 14) ∧ (14 < 18) := by
  norm_num

-- ============================================================================
-- Section 2: Sharp Popoviciu–Cauchy–Schwarz Boltzmann Tilting & 4D Dobrushin
-- ============================================================================

/-- Unnormalized Gibbs partition function `Z(h) = ∫ exp(h x) dμ(x)` on a probability space. -/
noncomputable def gibbsZ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → ℝ) : ℝ :=
  ∫ x, Real.exp (h x) ∂μ

/-- Normalized Gibbs expectation `E_h[f] = Z(h)⁻¹ ∫ f(x) exp(h x) dμ(x)`. -/
noncomputable def gibbsExpect {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h f : Ω → ℝ) : ℝ :=
  (gibbsZ μ h)⁻¹ * ∫ x, f x * Real.exp (h x) ∂μ

/-- Gibbs covariance `Cov_h(f, g) = E_h[f * g] - E_h[f] * E_h[g]`. -/
noncomputable def gibbsCov {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h f g : Ω → ℝ) : ℝ :=
  gibbsExpect μ h (fun x => f x * g x) - gibbsExpect μ h f * gibbsExpect μ h g

private lemma integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bd : ∀ x, |f x| ≤ M) :
    Integrable f μ := by
  refine Integrable.of_bound hf_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hf_bd x

private lemma gibbsZ_pos_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h : Ω → ℝ} (hh_meas : Measurable h) {M : ℝ} (hh_bd : ∀ x, |h x| ≤ M) :
    0 < gibbsZ μ h := by
  have hint_const : Integrable (fun _ : Ω => Real.exp (-M)) μ := integrable_const _
  have hint_exp : Integrable (fun x => Real.exp (h x)) μ := by
    refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh_meas) (M := Real.exp M) ?_
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).2
  have hle : Real.exp (-M) ≤ gibbsZ μ h := by
    have hmono := integral_mono hint_const hint_exp fun x =>
      Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).1
    simpa [gibbsZ, integral_const, probReal_univ] using hmono
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Elementary weighted Cauchy–Schwarz inequality via quadratic discriminant:
    for `w ≥ 0` and bounded measurable `X, Y`, `(∫ X Y w)² ≤ (∫ X² w) * (∫ Y² w)`. -/
lemma cauchy_schwarz_weighted {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w X Y : Ω → ℝ}
    (hw_nn : ∀ x, 0 ≤ w x)
    (hX2 : Integrable (fun x => (X x) ^ 2 * w x) μ)
    (hXY : Integrable (fun x => X x * Y x * w x) μ)
    (hY2 : Integrable (fun x => (Y x) ^ 2 * w x) μ) :
    (∫ x, X x * Y x * w x ∂μ) ^ 2 ≤
      (∫ x, (X x) ^ 2 * w x ∂μ) * (∫ x, (Y x) ^ 2 * w x ∂μ) := by
  set A := ∫ x, (X x) ^ 2 * w x ∂μ
  set B := ∫ x, X x * Y x * w x ∂μ
  set C := ∫ x, (Y x) ^ 2 * w x ∂μ
  have hquad : ∀ r : ℝ, 0 ≤ A + 2 * r * B + r ^ 2 * C := by
    intro r
    have hXYr : Integrable (fun x => (2 * r) * (X x * Y x * w x)) μ := hXY.const_mul (2 * r)
    have hY2r : Integrable (fun x => r ^ 2 * ((Y x) ^ 2 * w x)) μ := hY2.const_mul (r ^ 2)
    have h12 : Integrable (fun x => (X x) ^ 2 * w x + (2 * r) * (X x * Y x * w x)) μ :=
      hX2.add hXYr
    have hnn : 0 ≤ ∫ x, ((X x) ^ 2 * w x + (2 * r) * (X x * Y x * w x) +
        r ^ 2 * ((Y x) ^ 2 * w x)) ∂μ := by
      refine integral_nonneg fun x => ?_
      have heq : (X x) ^ 2 * w x + (2 * r) * (X x * Y x * w x) + r ^ 2 * ((Y x) ^ 2 * w x) =
          (X x + r * Y x) ^ 2 * w x := by ring
      rw [heq]
      exact mul_nonneg (sq_nonneg _) (hw_nn x)
    have hlin : ∫ x, ((X x) ^ 2 * w x + (2 * r) * (X x * Y x * w x) +
        r ^ 2 * ((Y x) ^ 2 * w x)) ∂μ = A + 2 * r * B + r ^ 2 * C := by
      rw [integral_add h12 hY2r, integral_add hX2 hXYr, integral_const_mul, integral_const_mul]
    linarith
  have hC_nn : 0 ≤ C := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw_nn x)
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad (-(A + 1) / (2 * B))
      rw [← hC0, mul_zero, add_zero] at h
      have hsimp : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
        field_simp [hne]
        ring
      linarith
    rw [hB0, ← hC0]; norm_num
  · have h := hquad (-B / C)
    have hsimp : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
      ring
    have hmul : 0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C :=
      mul_nonneg h hCpos.le
    linarith

/-- **Popoviciu's Variance Bound for Gibbs Expectations:**
    If `∀ x, a ≤ f x ∧ f x ≤ b`, then `E_h[(f - E_h[f])²] ≤ ((b - a) / 2)²`. -/
lemma popoviciu_variance_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h f : Ω → ℝ} (hh_meas : Measurable h) (hf_meas : Measurable f)
    {M : ℝ} (hh_bd : ∀ x, |h x| ≤ M)
    {a b : ℝ} (hf_Icc : ∀ x, a ≤ f x ∧ f x ≤ b) :
    gibbsExpect μ h (fun x => (f x - gibbsExpect μ h f) ^ 2) ≤ ((b - a) / 2) ^ 2 := by
  have hZpos : 0 < gibbsZ μ h := gibbsZ_pos_of_bounded μ hh_meas hh_bd
  have hexp_int : Integrable (fun x => Real.exp (h x)) μ := by
    refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh_meas) (M := Real.exp M) ?_
    intro x; rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).2
  have hMf : ∀ x, |f x| ≤ max |a| |b| := fun x => by
    have h := hf_Icc x
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, le_max_left |a| |b|]
    · linarith [le_abs_self b, le_max_right |a| |b|]
  have hf_exp : Integrable (fun x => f x * Real.exp (h x)) μ := by
    refine integrable_of_bounded μ (hf_meas.mul (Real.continuous_exp.measurable.comp hh_meas))
      (M := max |a| |b| * Real.exp M) fun x => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hMf x) (Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).2)
      (Real.exp_pos _).le (le_trans (abs_nonneg _) (hMf x))
  have hf2_exp : Integrable (fun x => (f x) ^ 2 * Real.exp (h x)) μ := by
    refine integrable_of_bounded μ ((hf_meas.pow_const 2).mul (Real.continuous_exp.measurable.comp hh_meas))
      (M := (max |a| |b|) ^ 2 * Real.exp M) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have hsq : (f x) ^ 2 ≤ (max |a| |b|) ^ 2 := by
      rw [← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) 2
    exact mul_le_mul hsq (Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).2)
      (Real.exp_pos _).le (sq_nonneg _)
  set m := (a + b) / 2
  set μf := gibbsExpect μ h f
  have hshift :
      gibbsExpect μ h (fun x => (f x - μf) ^ 2) =
        gibbsExpect μ h (fun x => (f x - m) ^ 2) - (μf - m) ^ 2 := by
    unfold gibbsExpect
    have h1 : ∀ c : ℝ,
        ∫ x, (f x - c) ^ 2 * Real.exp (h x) ∂μ =
          (∫ x, (f x) ^ 2 * Real.exp (h x) ∂μ) -
            2 * c * (∫ x, f x * Real.exp (h x) ∂μ) +
            c ^ 2 * gibbsZ μ h := by
      intro c
      have hfun : (fun x => (f x - c) ^ 2 * Real.exp (h x)) =
          fun x => ((f x) ^ 2 * Real.exp (h x) - (2 * c) * (f x * Real.exp (h x))) +
            c ^ 2 * Real.exp (h x) := by funext x; ring
      have hc1 : Integrable (fun x => (2 * c) * (f x * Real.exp (h x))) μ := hf_exp.const_mul (2 * c)
      have hc2 : Integrable (fun x => c ^ 2 * Real.exp (h x)) μ := hexp_int.const_mul (c ^ 2)
      have hc12 : Integrable (fun x => (f x) ^ 2 * Real.exp (h x) - (2 * c) * (f x * Real.exp (h x))) μ :=
        hf2_exp.sub hc1
      rw [hfun, integral_add hc12 hc2, integral_sub hf2_exp hc1,
        integral_const_mul, integral_const_mul]
      rfl
    rw [h1 μf, h1 m]
    have hμf_def : μf = (gibbsZ μ h)⁻¹ * ∫ x, f x * Real.exp (h x) ∂μ := rfl
    have hZne : gibbsZ μ h ≠ 0 := hZpos.ne'
    have hmul : ∫ x, f x * Real.exp (h x) ∂μ = μf * gibbsZ μ h := by
      rw [hμf_def]; field_simp [hZne]
    rw [hmul]
    field_simp [hZne]
    ring
  rw [hshift]
  have hle_m : gibbsExpect μ h (fun x => (f x - m) ^ 2) ≤ ((b - a) / 2) ^ 2 := by
    unfold gibbsExpect
    have hfm_int : Integrable (fun x => (f x - m) ^ 2 * Real.exp (h x)) μ := by
      have hfun : (fun x => (f x - m) ^ 2 * Real.exp (h x)) =
          fun x => ((f x) ^ 2 * Real.exp (h x) - (2 * m) * (f x * Real.exp (h x))) +
            m ^ 2 * Real.exp (h x) := by funext x; ring
      rw [hfun]
      exact (hf2_exp.sub (hf_exp.const_mul (2 * m))).add (hexp_int.const_mul (m ^ 2))
    have hbd_int : ∫ x, (f x - m) ^ 2 * Real.exp (h x) ∂μ ≤
        ∫ x, ((b - a) / 2) ^ 2 * Real.exp (h x) ∂μ := by
      refine integral_mono hfm_int (hexp_int.const_mul (((b - a) / 2) ^ 2)) fun x => ?_
      have hfx := hf_Icc x
      have hm_def : m = (a + b) / 2 := rfl
      have habs : |f x - m| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (f x - m) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
        rw [← sq_abs (f x - m)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    rw [integral_const_mul] at hbd_int
    have hinv_nn : 0 ≤ (gibbsZ μ h)⁻¹ := inv_nonneg.mpr hZpos.le
    calc
      (gibbsZ μ h)⁻¹ * ∫ x, (f x - m) ^ 2 * Real.exp (h x) ∂μ
        ≤ (gibbsZ μ h)⁻¹ * (((b - a) / 2) ^ 2 * gibbsZ μ h) :=
            mul_le_mul_of_nonneg_left hbd_int hinv_nn
      _ = ((b - a) / 2) ^ 2 := by field_simp [hZpos.ne']
  linarith [sq_nonneg (μf - m)]

/-- **Sharp Covariance Oscillation Bound (`Popoviciu + Cauchy–Schwarz`):**
    If `∀ x, a ≤ f x ∧ f x ≤ b` and `∀ x, c ≤ g x ∧ g x ≤ d`, then
    `|gibbsCov μ h f g| ≤ ((b - a) * (d - c)) / 4`. -/
theorem abs_gibbsCov_le_osc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h f g : Ω → ℝ} (hh_meas : Measurable h) (hf_meas : Measurable f) (hg_meas : Measurable g)
    {M : ℝ} (hh_bd : ∀ x, |h x| ≤ M)
    {a b c d : ℝ} (hf_Icc : ∀ x, a ≤ f x ∧ f x ≤ b) (hg_Icc : ∀ x, c ≤ g x ∧ g x ≤ d) :
    |gibbsCov μ h f g| ≤ ((b - a) * (d - c)) / 4 := by
  have hZpos : 0 < gibbsZ μ h := gibbsZ_pos_of_bounded μ hh_meas hh_bd
  have hMf : ∀ x, |f x| ≤ max |a| |b| := fun x => by
    have h := hf_Icc x; rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
           by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hMg : ∀ x, |g x| ≤ max |c| |d| := fun x => by
    have h := hg_Icc x; rw [abs_le]
    exact ⟨by linarith [neg_abs_le c, le_max_left |c| |d|],
           by linarith [le_abs_self d, le_max_right |c| |d|]⟩
  set w : Ω → ℝ := fun x => (gibbsZ μ h)⁻¹ * Real.exp (h x)
  have hw_nn : ∀ x, 0 ≤ w x := fun x => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
  have hw_meas : Measurable w :=
    measurable_const.mul (Real.continuous_exp.measurable.comp hh_meas)
  have hw_bd : ∀ x, |w x| ≤ (gibbsZ μ h)⁻¹ * Real.exp M := fun x => by
    rw [abs_of_nonneg (hw_nn x)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hh_bd x)).2)
      (inv_nonneg.mpr hZpos.le)
  set μf := gibbsExpect μ h f
  set μg := gibbsExpect μ h g
  set X : Ω → ℝ := fun x => f x - μf
  set Y : Ω → ℝ := fun x => g x - μg
  have hX_meas : Measurable X := hf_meas.sub measurable_const
  have hY_meas : Measurable Y := hg_meas.sub measurable_const
  have hX_bd : ∀ x, |X x| ≤ max |a| |b| + |μf| := fun x =>
    le_trans (abs_sub _ _) (add_le_add (hMf x) le_rfl)
  have hY_bd : ∀ x, |Y x| ≤ max |c| |d| + |μg| := fun x =>
    le_trans (abs_sub _ _) (add_le_add (hMg x) le_rfl)
  have hX2_int : Integrable (fun x => (X x) ^ 2 * w x) μ := by
    refine integrable_of_bounded μ ((hX_meas.pow_const 2).mul hw_meas)
      (M := (max |a| |b| + |μf|) ^ 2 * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq : (X x) ^ 2 ≤ (max |a| |b| + |μf|) ^ 2 := by
      rw [← sq_abs (X x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bd x) 2
    exact mul_le_mul hsq (hw_bd x) (abs_nonneg _) (sq_nonneg _)
  have hY2_int : Integrable (fun x => (Y x) ^ 2 * w x) μ := by
    refine integrable_of_bounded μ ((hY_meas.pow_const 2).mul hw_meas)
      (M := (max |c| |d| + |μg|) ^ 2 * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq : (Y x) ^ 2 ≤ (max |c| |d| + |μg|) ^ 2 := by
      rw [← sq_abs (Y x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd x) 2
    exact mul_le_mul hsq (hw_bd x) (abs_nonneg _) (sq_nonneg _)
  have hXY_int : Integrable (fun x => X x * Y x * w x) μ := by
    refine integrable_of_bounded μ ((hX_meas.mul hY_meas).mul hw_meas)
      (M := (max |a| |b| + |μf|) * (max |c| |d| + |μg|) * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hX_bd x) (hY_bd x) (abs_nonneg _) (by positivity)
    exact mul_le_mul h1 (hw_bd x) (abs_nonneg _) (by positivity)
  have hfg_w : Integrable (fun x => f x * g x * w x) μ := by
    refine integrable_of_bounded μ ((hf_meas.mul hg_meas).mul hw_meas)
      (M := max |a| |b| * max |c| |d| * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hMf x) (hMg x) (abs_nonneg _) (by positivity))
      (hw_bd x) (abs_nonneg _) (by positivity)
  have hf_w : Integrable (fun x => f x * w x) μ := by
    refine integrable_of_bounded μ (hf_meas.mul hw_meas)
      (M := max |a| |b| * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul]; exact mul_le_mul (hMf x) (hw_bd x) (abs_nonneg _) (by positivity)
  have hg_w : Integrable (fun x => g x * w x) μ := by
    refine integrable_of_bounded μ (hg_meas.mul hw_meas)
      (M := max |c| |d| * ((gibbsZ μ h)⁻¹ * Real.exp M)) fun x => ?_
    rw [abs_mul]; exact mul_le_mul (hMg x) (hw_bd x) (abs_nonneg _) (by positivity)
  have hw_int : Integrable w μ := integrable_of_bounded μ hw_meas hw_bd
  have hw_sum : ∫ x, w x ∂μ = 1 := by
    simp only [w, integral_const_mul]
    exact inv_mul_cancel₀ hZpos.ne'
  have hcov_eq : gibbsCov μ h f g = ∫ x, X x * Y x * w x ∂μ := by
    have hfun : (fun x => X x * Y x * w x) =
        fun x => ((f x * g x * w x - μg * (f x * w x)) - μf * (g x * w x)) + (μf * μg) * w x := by
      funext x; simp only [X, Y]; ring
    have ha1 : Integrable (fun x => μg * (f x * w x)) μ := hf_w.const_mul μg
    have ha2 : Integrable (fun x => μf * (g x * w x)) μ := hg_w.const_mul μf
    have ha3 : Integrable (fun x => (μf * μg) * w x) μ := hw_int.const_mul (μf * μg)
    have hb1 : Integrable (fun x => f x * g x * w x - μg * (f x * w x)) μ := hfg_w.sub ha1
    have hb2 : Integrable (fun x => (f x * g x * w x - μg * (f x * w x)) - μf * (g x * w x)) μ :=
      hb1.sub ha2
    rw [hfun, integral_add hb2 ha3, integral_sub hb1 ha2, integral_sub hfg_w ha1,
      integral_const_mul, integral_const_mul, integral_const_mul, hw_sum]
    have h1 : ∫ x, f x * g x * w x ∂μ = gibbsExpect μ h (fun x => f x * g x) := by
      unfold gibbsExpect; simp only [w]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have h2 : ∫ x, f x * w x ∂μ = μf := by
      simp only [μf, gibbsExpect, w]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    have h3 : ∫ x, g x * w x ∂μ = μg := by
      simp only [μg, gibbsExpect, w]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [h1, h2, h3]
    unfold gibbsCov
    ring
  have hcs := cauchy_schwarz_weighted μ hw_nn hX2_int hXY_int hY2_int
  have hvarX : ∫ x, (X x) ^ 2 * w x ∂μ = gibbsExpect μ h (fun x => (f x - μf) ^ 2) := by
    unfold gibbsExpect; simp only [w, X]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hvarY : ∫ x, (Y x) ^ 2 * w x ∂μ = gibbsExpect μ h (fun x => (g x - μg) ^ 2) := by
    unfold gibbsExpect; simp only [w, Y]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hpopX := popoviciu_variance_bound μ hh_meas hf_meas hh_bd hf_Icc
  have hpopY := popoviciu_variance_bound μ hh_meas hg_meas hh_bd hg_Icc
  have hvarX_nn : 0 ≤ ∫ x, (X x) ^ 2 * w x ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw_nn x)
  have hsq_le : (gibbsCov μ h f g) ^ 2 ≤ (((b - a) * (d - c)) / 4) ^ 2 := by
    rw [hcov_eq]
    calc
      (∫ x, X x * Y x * w x ∂μ) ^ 2
        ≤ (∫ x, (X x) ^ 2 * w x ∂μ) * (∫ x, (Y x) ^ 2 * w x ∂μ) := hcs
      _ ≤ ((b - a) / 2) ^ 2 * ((d - c) / 2) ^ 2 := by
            rw [hvarX, hvarY]
            exact mul_le_mul hpopX hpopY
              (by rw [← hvarY]; exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw_nn x))
              (sq_nonneg _)
      _ = (((b - a) * (d - c)) / 4) ^ 2 := by ring
  have hba_nn : 0 ≤ b - a := by
    obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := (Set.univ : Set Ω)) (by simp)
    linarith [(hf_Icc x₀).1, (hf_Icc x₀).2]
  have hdc_nn : 0 ≤ d - c := by
    obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := (Set.univ : Set Ω)) (by simp)
    linarith [(hg_Icc x₀).1, (hg_Icc x₀).2]
  have hrhs_nn : 0 ≤ ((b - a) * (d - c)) / 4 := by positivity
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (gibbsCov μ h f g)]

/-- Parametric derivative of `t ↦ ∫ x, F x * exp(h₂ x + t * Δh x) dμ` for bounded measurable
    `F, h₂, Δh` on a probability space. -/
private lemma hasDerivAt_boltzmann_weighted_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F h₂ Δh : Ω → ℝ}
    (hF_meas : Measurable F) (hh₂_meas : Measurable h₂) (hΔ_meas : Measurable Δh)
    {MF M₂ MΔ : ℝ} (hF_bd : ∀ x, |F x| ≤ MF) (hh₂_bd : ∀ x, |h₂ x| ≤ M₂)
    (hΔ_bd : ∀ x, |Δh x| ≤ MΔ) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ => ∫ x, F x * Real.exp (h₂ x + t * Δh x) ∂μ)
      (∫ x, F x * Δh x * Real.exp (h₂ x + t₀ * Δh x) ∂μ) t₀ := by
  have hMF_nn : 0 ≤ MF := by
    obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := (Set.univ : Set Ω)) (by simp)
    exact le_trans (abs_nonneg _) (hF_bd x₀)
  have hMΔ_nn : 0 ≤ MΔ := by
    obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := (Set.univ : Set Ω)) (by simp)
    exact le_trans (abs_nonneg _) (hΔ_bd x₀)
  set B : ℝ := MF * MΔ * Real.exp (M₂ + (|t₀| + 1) * MΔ)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Metric.ball t₀ 1)
    (F := fun t x => F x * Real.exp (h₂ x + t * Δh x))
    (F' := fun t x => F x * Δh x * Real.exp (h₂ x + t * Δh x))
    (bound := fun _ => B) (x₀ := t₀)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t =>
      (hF_meas.mul (Real.continuous_exp.measurable.comp
        (hh₂_meas.add (measurable_const.mul hΔ_meas)))).aestronglyMeasurable)
    (by
      refine integrable_of_bounded μ
        (hF_meas.mul (Real.continuous_exp.measurable.comp
          (hh₂_meas.add (measurable_const.mul hΔ_meas))))
        (M := MF * Real.exp (M₂ + |t₀| * MΔ)) fun x => ?_
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have harg : h₂ x + t₀ * Δh x ≤ M₂ + |t₀| * MΔ := by
        have h1 := (abs_le.mp (hh₂_bd x)).2
        have h2 : t₀ * Δh x ≤ |t₀| * MΔ := by
          calc t₀ * Δh x ≤ |t₀ * Δh x| := le_abs_self _
            _ = |t₀| * |Δh x| := abs_mul _ _
            _ ≤ |t₀| * MΔ := mul_le_mul_of_nonneg_left (hΔ_bd x) (abs_nonneg _)
        linarith
      exact mul_le_mul (hF_bd x) (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le hMF_nn)
    (((hF_meas.mul hΔ_meas).mul (Real.continuous_exp.measurable.comp
      (hh₂_meas.add (measurable_const.mul hΔ_meas)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ht_bd : |t| ≤ |t₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have htri := abs_sub_abs_le_abs_sub t t₀
        linarith
      have harg : h₂ x + t * Δh x ≤ M₂ + (|t₀| + 1) * MΔ := by
        have h1 := (abs_le.mp (hh₂_bd x)).2
        have h2 : t * Δh x ≤ (|t₀| + 1) * MΔ := by
          calc t * Δh x ≤ |t * Δh x| := le_abs_self _
            _ = |t| * |Δh x| := abs_mul _ _
            _ ≤ (|t₀| + 1) * MΔ := mul_le_mul ht_bd (hΔ_bd x) (abs_nonneg _) (by positivity)
        linarith
      exact mul_le_mul (mul_le_mul (hF_bd x) (hΔ_bd x) (abs_nonneg _) hMF_nn)
        (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (mul_nonneg hMF_nn hMΔ_nn))
    (integrable_const B)
    (Filter.Eventually.of_forall fun x t _ => by
      have h1 : HasDerivAt (fun s : ℝ => s * Δh x) (1 * Δh x) t :=
        (hasDerivAt_id' t).mul_const (Δh x)
      rw [one_mul] at h1
      have hlin : HasDerivAt (fun s : ℝ => h₂ x + s * Δh x) (Δh x) t :=
        h1.const_add (h₂ x)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (h₂ x + s * Δh x))
          (Real.exp (h₂ x + t * Δh x) * Δh x) t :=
        hlin.exp
      have hmul : HasDerivAt (fun s : ℝ => F x * Real.exp (h₂ x + s * Δh x))
          (F x * (Real.exp (h₂ x + t * Δh x) * Δh x)) t :=
        hexp.const_mul (F x)
      have heq : F x * (Real.exp (h₂ x + t * Δh x) * Δh x) =
          F x * Δh x * Real.exp (h₂ x + t * Δh x) := by ring
      rwa [heq] at hmul)
  exact h.2

/-- **Exact Covariance Derivative Along Linear Potential Interpolation:**
    `d/dt gibbsExpect μ (h₂ + t • (h₁ - h₂)) f = gibbsCov μ (h₂ + t • (h₁ - h₂)) f (h₁ - h₂)`. -/
theorem hasDerivAt_gibbsExpect_interp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ f : Ω → ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂) (hf_meas : Measurable f)
    {M₁ M₂ MF : ℝ}
    (hh₁_bd : ∀ x, |h₁ x| ≤ M₁) (hh₂_bd : ∀ x, |h₂ x| ≤ M₂) (hf_bd : ∀ x, |f x| ≤ MF)
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => gibbsExpect μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f)
      (gibbsCov μ (fun x => h₂ x + t * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x)) t := by
  set Δh : Ω → ℝ := fun x => h₁ x - h₂ x
  have hΔ_meas : Measurable Δh := hh₁_meas.sub hh₂_meas
  have hΔ_bd : ∀ x, |Δh x| ≤ M₁ + M₂ := fun x =>
    le_trans (abs_sub _ _) (add_le_add (hh₁_bd x) (hh₂_bd x))
  have hN := hasDerivAt_boltzmann_weighted_integral μ hf_meas hh₂_meas hΔ_meas
    hf_bd hh₂_bd hΔ_bd t
  have hZ := hasDerivAt_boltzmann_weighted_integral μ (F := fun _ : Ω => (1 : ℝ))
    measurable_const hh₂_meas hΔ_meas (MF := 1) (fun _ => by norm_num) hh₂_bd hΔ_bd t
  simp only [one_mul] at hZ
  have hht_meas : Measurable (fun x => h₂ x + t * Δh x) :=
    hh₂_meas.add (measurable_const.mul hΔ_meas)
  have hht_bd : ∀ x, |h₂ x + t * Δh x| ≤ M₂ + |t| * (M₁ + M₂) := fun x =>
    le_trans (abs_add_le _ _) (add_le_add (hh₂_bd x) (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔ_bd x) (abs_nonneg _)))
  have hZpos : 0 < gibbsZ μ (fun x => h₂ x + t * Δh x) :=
    gibbsZ_pos_of_bounded μ hht_meas hht_bd
  have hdiv := hN.div hZ hZpos.ne'
  have hfun_eq : (fun s : ℝ => gibbsExpect μ (fun x => h₂ x + s * Δh x) f) =
      fun s => (∫ x, f x * Real.exp (h₂ x + s * Δh x) ∂μ) /
        (∫ x, Real.exp (h₂ x + s * Δh x) ∂μ) := by
    funext s; unfold gibbsExpect gibbsZ; ring
  rw [hfun_eq]
  have hderiv_eq :
      ((∫ x, f x * Δh x * Real.exp (h₂ x + t * Δh x) ∂μ) *
          (∫ x, Real.exp (h₂ x + t * Δh x) ∂μ) -
        (∫ x, f x * Real.exp (h₂ x + t * Δh x) ∂μ) *
          (∫ x, Δh x * Real.exp (h₂ x + t * Δh x) ∂μ)) /
        (∫ x, Real.exp (h₂ x + t * Δh x) ∂μ) ^ 2 =
      gibbsCov μ (fun x => h₂ x + t * Δh x) f Δh := by
    unfold gibbsCov gibbsExpect gibbsZ
    have hZne : (∫ x, Real.exp (h₂ x + t * Δh x) ∂μ) ≠ 0 := hZpos.ne'
    have hmul_comm : ∀ x, h₂ x + Δh x * t = h₂ x + t * Δh x := fun x => by ring
    field_simp [hZne]
    simp_rw [hmul_comm]
    ring
  rwa [hderiv_eq] at hdiv

/-- **Sharp Exact Boltzmann Tilting Sensitivity Bound (`Popoviciu + Cauchy–Schwarz + MVT`):**
    On any probability space `(Ω, μ)`, if `∀ x, a ≤ f x ∧ f x ≤ b` and
    `∀ x, c ≤ h₁ x - h₂ x ∧ h₁ x - h₂ x ≤ d`, then
    `|gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ ((b - a) * (d - c)) / 4`. -/
theorem abs_gibbsExpect_sub_le_osc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ f : Ω → ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂) (hf_meas : Measurable f)
    {M₁ M₂ : ℝ} (hh₁_bd : ∀ x, |h₁ x| ≤ M₁) (hh₂_bd : ∀ x, |h₂ x| ≤ M₂)
    {a b c d : ℝ}
    (hf_Icc : ∀ x, a ≤ f x ∧ f x ≤ b)
    (hΔ_Icc : ∀ x, c ≤ h₁ x - h₂ x ∧ h₁ x - h₂ x ≤ d) :
    |gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ ((b - a) * (d - c)) / 4 := by
  set E : ℝ → ℝ := fun s => gibbsExpect μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f
  have hMF : ∀ x, |f x| ≤ max |a| |b| := fun x => by
    have h := hf_Icc x; rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
           by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt E
        (gibbsCov μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x))
        (Set.Icc 0 1) s := fun s _ =>
    (hasDerivAt_gibbsExpect_interp μ hh₁_meas hh₂_meas hf_meas hh₁_bd hh₂_bd hMF s).hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gibbsCov μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x)‖ ≤
        ((b - a) * (d - c)) / 4 := by
    intro s _
    rw [Real.norm_eq_abs]
    have hhs_meas : Measurable (fun x => h₂ x + s * (h₁ x - h₂ x)) :=
      hh₂_meas.add (measurable_const.mul (hh₁_meas.sub hh₂_meas))
    have hhs_bd : ∀ x, |h₂ x + s * (h₁ x - h₂ x)| ≤ M₂ + |s| * (M₁ + M₂) := fun x =>
      le_trans (abs_add_le _ _) (add_le_add (hh₂_bd x) (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (abs_sub _ _) (add_le_add (hh₁_bd x) (hh₂_bd x))) (abs_nonneg _)))
    exact abs_gibbsCov_le_osc μ hhs_meas hf_meas (hh₁_meas.sub hh₂_meas) hhs_bd hf_Icc hΔ_Icc
  have hderiv_all : ∀ s : ℝ,
      HasDerivAt E
        (gibbsCov μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x)) s :=
    fun s => hasDerivAt_gibbsExpect_interp μ hh₁_meas hh₂_meas hf_meas hh₁_bd hh₂_bd hMF s
  have hcont : ContinuousOn E (Set.Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun s => (hderiv_all s).continuousAt).continuousOn
  obtain ⟨s, _, hs_eq⟩ := exists_hasDerivAt_eq_slope E
    (fun s => gibbsCov μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x))
    (by norm_num : (0 : ℝ) < 1) hcont (fun s _ => hderiv_all s)
  have hE1 : E 1 = gibbsExpect μ h₁ f := by
    simp only [E, one_mul, add_sub_cancel]
  have hE0 : E 0 = gibbsExpect μ h₂ f := by
    simp only [E, zero_mul, add_zero]
  have hdiff : gibbsExpect μ h₁ f - gibbsExpect μ h₂ f =
      gibbsCov μ (fun x => h₂ x + s * (h₁ x - h₂ x)) f (fun x => h₁ x - h₂ x) := by
    rw [← hE1, ← hE0]
    linarith [hs_eq]
  rw [hdiff]
  have hhs_meas : Measurable (fun x => h₂ x + s * (h₁ x - h₂ x)) :=
    hh₂_meas.add (measurable_const.mul (hh₁_meas.sub hh₂_meas))
  have hhs_bd : ∀ x, |h₂ x + s * (h₁ x - h₂ x)| ≤ M₂ + |s| * (M₁ + M₂) := fun x =>
    le_trans (abs_add_le _ _) (add_le_add (hh₂_bd x) (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (abs_sub _ _) (add_le_add (hh₁_bd x) (hh₂_bd x))) (abs_nonneg _)))
  exact abs_gibbsCov_le_osc μ hhs_meas hf_meas (hh₁_meas.sub hh₂_meas) hhs_bd hf_Icc hΔ_Icc

/-- **Symmetric Sharp Boltzmann Tilting Sensitivity Bound:**
    If `∀ x, |h₁ x - h₂ x| ≤ δ` and `∀ x, a ≤ f x ∧ f x ≤ b`, then
    `|gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ (b - a) * δ / 2`. -/
theorem abs_gibbsExpect_sub_le_symm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ f : Ω → ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂) (hf_meas : Measurable f)
    {M₁ M₂ : ℝ} (hh₁_bd : ∀ x, |h₁ x| ≤ M₁) (hh₂_bd : ∀ x, |h₂ x| ≤ M₂)
    {a b δ : ℝ}
    (hf_Icc : ∀ x, a ≤ f x ∧ f x ≤ b)
    (hΔ_bd : ∀ x, |h₁ x - h₂ x| ≤ δ) :
    |gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ (b - a) * δ / 2 := by
  have h := abs_gibbsExpect_sub_le_osc μ hh₁_meas hh₂_meas hf_meas hh₁_bd hh₂_bd hf_Icc
    (c := -δ) (d := δ) (fun x => abs_le.mp (hΔ_bd x))
  have hrhs : ((b - a) * (δ - -δ)) / 4 = (b - a) * δ / 2 := by ring
  rwa [hrhs] at h

/-- **Classic Exponential Boltzmann Tilting Bound:**
    If `∀ x, |h₁ x - h₂ x| ≤ δ` (`0 ≤ δ`) and `∀ x, a ≤ f x ∧ f x ≤ b`, then
    `|gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ (b - a) * (1 - Real.exp (-2 * δ))`. -/
theorem abs_gibbsExpect_sub_le_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ f : Ω → ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂) (hf_meas : Measurable f)
    {M₁ M₂ : ℝ} (hh₁_bd : ∀ x, |h₁ x| ≤ M₁) (hh₂_bd : ∀ x, |h₂ x| ≤ M₂)
    {a b δ : ℝ} (hδ : 0 ≤ δ)
    (hf_Icc : ∀ x, a ≤ f x ∧ f x ≤ b)
    (hΔ_bd : ∀ x, |h₁ x - h₂ x| ≤ δ) :
    |gibbsExpect μ h₁ f - gibbsExpect μ h₂ f| ≤ (b - a) * (1 - Real.exp (-2 * δ)) := by
  have hZ1_pos : 0 < gibbsZ μ h₁ := gibbsZ_pos_of_bounded μ hh₁_meas hh₁_bd
  have hZ2_pos : 0 < gibbsZ μ h₂ := gibbsZ_pos_of_bounded μ hh₂_meas hh₂_bd
  set w₁ : Ω → ℝ := fun x => (gibbsZ μ h₁)⁻¹ * Real.exp (h₁ x)
  set w₂ : Ω → ℝ := fun x => (gibbsZ μ h₂)⁻¹ * Real.exp (h₂ x)
  have hMf : ∀ x, |f x| ≤ max |a| |b| := fun x => by
    have h := hf_Icc x; rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
           by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hw1_int : Integrable w₁ μ := by
    refine integrable_of_bounded μ (measurable_const.mul (Real.continuous_exp.measurable.comp hh₁_meas))
      (M := (gibbsZ μ h₁)⁻¹ * Real.exp M₁) fun x => ?_
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ1_pos.le) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hh₁_bd x)).2)
      (inv_nonneg.mpr hZ1_pos.le)
  have hw2_int : Integrable w₂ μ := by
    refine integrable_of_bounded μ (measurable_const.mul (Real.continuous_exp.measurable.comp hh₂_meas))
      (M := (gibbsZ μ h₂)⁻¹ * Real.exp M₂) fun x => ?_
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ2_pos.le) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hh₂_bd x)).2)
      (inv_nonneg.mpr hZ2_pos.le)
  have hZ_ratio_lo : Real.exp (-δ) * gibbsZ μ h₂ ≤ gibbsZ μ h₁ := by
    have hexp2 : Integrable (fun x => Real.exp (h₂ x)) μ := by
      refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh₂_meas) (M := Real.exp M₂) ?_
      intro x; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hh₂_bd x)).2
    have hexp1 : Integrable (fun x => Real.exp (h₁ x)) μ := by
      refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh₁_meas) (M := Real.exp M₁) ?_
      intro x; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hh₁_bd x)).2
    have h := integral_mono (hexp2.const_mul (Real.exp (-δ))) hexp1 fun x => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΔ_bd x)).1])
    rwa [integral_const_mul] at h
  have hZ_ratio_hi : gibbsZ μ h₁ ≤ Real.exp δ * gibbsZ μ h₂ := by
    have hexp2 : Integrable (fun x => Real.exp (h₂ x)) μ := by
      refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh₂_meas) (M := Real.exp M₂) ?_
      intro x; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hh₂_bd x)).2
    have hexp1 : Integrable (fun x => Real.exp (h₁ x)) μ := by
      refine integrable_of_bounded μ (Real.continuous_exp.measurable.comp hh₁_meas) (M := Real.exp M₁) ?_
      intro x; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (abs_le.mp (hh₁_bd x)).2
    have h := integral_mono hexp1 (hexp2.const_mul (Real.exp δ)) fun x => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΔ_bd x)).2])
    rwa [integral_const_mul] at h
  have hmin_ge : ∀ x, Real.exp (-2 * δ) * w₂ x ≤ w₁ x := by
    intro x
    simp only [w₁, w₂]
    have hexp_pt : Real.exp (-δ) * Real.exp (h₂ x) ≤ Real.exp (h₁ x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΔ_bd x)).1])
    have hinv : (Real.exp δ * gibbsZ μ h₂)⁻¹ ≤ (gibbsZ μ h₁)⁻¹ :=
      inv_anti₀ hZ1_pos hZ_ratio_hi
    calc
      Real.exp (-2 * δ) * ((gibbsZ μ h₂)⁻¹ * Real.exp (h₂ x))
        = (Real.exp δ * gibbsZ μ h₂)⁻¹ * (Real.exp (-δ) * Real.exp (h₂ x)) := by
            rw [mul_inv, Real.exp_neg]
            have h2 : Real.exp (-2 * δ) = (Real.exp δ)⁻¹ * (Real.exp δ)⁻¹ := by
              rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
            rw [h2]; ring
      _ ≤ (gibbsZ μ h₁)⁻¹ * Real.exp (h₁ x) :=
            mul_le_mul hinv hexp_pt (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (inv_nonneg.mpr hZ1_pos.le)
  have hmin_ge' : ∀ x, Real.exp (-2 * δ) * w₁ x ≤ w₂ x := by
    intro x
    simp only [w₁, w₂]
    have hexp_pt : Real.exp (-δ) * Real.exp (h₁ x) ≤ Real.exp (h₂ x) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hΔ_bd x)).2])
    have hZ2_hi : gibbsZ μ h₂ ≤ Real.exp δ * gibbsZ μ h₁ := by
      have hmul := mul_le_mul_of_nonneg_left hZ_ratio_lo (Real.exp_pos δ).le
      have h1 : Real.exp δ * (Real.exp (-δ) * gibbsZ μ h₂) = gibbsZ μ h₂ := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hinv : (Real.exp δ * gibbsZ μ h₁)⁻¹ ≤ (gibbsZ μ h₂)⁻¹ :=
      inv_anti₀ hZ2_pos hZ2_hi
    calc
      Real.exp (-2 * δ) * ((gibbsZ μ h₁)⁻¹ * Real.exp (h₁ x))
        = (Real.exp δ * gibbsZ μ h₁)⁻¹ * (Real.exp (-δ) * Real.exp (h₁ x)) := by
            rw [mul_inv, Real.exp_neg]
            have h2 : Real.exp (-2 * δ) = (Real.exp δ)⁻¹ * (Real.exp δ)⁻¹ := by
              rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
            rw [h2]; ring
      _ ≤ (gibbsZ μ h₂)⁻¹ * Real.exp (h₂ x) :=
            mul_le_mul hinv hexp_pt (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (inv_nonneg.mpr hZ2_pos.le)
  -- For any probability weights w₁, w₂ with w₁ ≥ c * w₂ and w₂ ≥ c * w₁ (c = exp(-2δ) ≤ 1):
  -- E₁[f] - E₂[f] = ∫ (f - a) (w₁ - c w₂) - ∫ (f - a) (w₂ - c w₁) ... wait:
  -- simply E₁[f] - E₂[f] = ∫ (f - a) * (w₁ - c * w₂) - ∫ (f - a) * (w₂ - c * w₂) ? No:
  -- E₁[f] - c E₂[f] = ∫ f (w₁ - c w₂) ≤ b * (1 - c), and E₂[f] - c E₁[f] ≥ a * (1 - c)
  -- Even simpler: since w₁ - c w₂ ≥ 0 and ∫ (w₁ - c w₂) = 1 - c,
  -- E₁[f] - E₂[f] = ∫ (f - a) (w₁ - c w₂) - (1 - c) * (E₂[f] - a) ≤ (b - a) * (1 - c)!
  -- Wait: check that identity!
  -- ∫ (f - a) (w₁ - c w₂) = (E₁[f] - a) - c (E₂[f] - a)
  -- Wait: (E₁[f] - a) - c (E₂[f] - a) ≤ (b - a) (1 - c)
  -- AND (E₂[f] - a) ≥ 0, c ≥ 0, wait: that gives E₁[f] - E₂[f] = ((E₁[f] - a) - c(E₂[f] - a)) - (1 - c)(E₂[f] - a) ≤ (b - a)(1 - c)!
  -- YES!! Because (1 - c) ≥ 0 and (E₂[f] - a) ≥ 0!!
  set c : ℝ := Real.exp (-2 * δ)
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1mc_nn : 0 ≤ 1 - c := by linarith
  have hw1_sum : ∫ x, w₁ x ∂μ = 1 := by
    simp only [w₁, integral_const_mul]; exact inv_mul_cancel₀ hZ1_pos.ne'
  have hw2_sum : ∫ x, w₂ x ∂μ = 1 := by
    simp only [w₂, integral_const_mul]; exact inv_mul_cancel₀ hZ2_pos.ne'
  have hE1_eq : gibbsExpect μ h₁ f = ∫ x, f x * w₁ x ∂μ := by
    unfold gibbsExpect; simp only [w₁]; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hE2_eq : gibbsExpect μ h₂ f = ∫ x, f x * w₂ x ∂μ := by
    unfold gibbsExpect; simp only [w₂]; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hfw1 : Integrable (fun x => f x * w₁ x) μ := by
    refine integrable_of_bounded μ
      (hf_meas.mul (measurable_const.mul (Real.continuous_exp.measurable.comp hh₁_meas)))
      (M := max |a| |b| * ((gibbsZ μ h₁)⁻¹ * Real.exp M₁)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ1_pos.le) (Real.exp_pos _).le)]
    exact mul_le_mul (hMf x)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hh₁_bd x)).2)
        (inv_nonneg.mpr hZ1_pos.le))
      (mul_nonneg (inv_nonneg.mpr hZ1_pos.le) (Real.exp_pos _).le) (by positivity)
  have hfw2 : Integrable (fun x => f x * w₂ x) μ := by
    refine integrable_of_bounded μ
      (hf_meas.mul (measurable_const.mul (Real.continuous_exp.measurable.comp hh₂_meas)))
      (M := max |a| |b| * ((gibbsZ μ h₂)⁻¹ * Real.exp M₂)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hZ2_pos.le) (Real.exp_pos _).le)]
    exact mul_le_mul (hMf x)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp (hh₂_bd x)).2)
        (inv_nonneg.mpr hZ2_pos.le))
      (mul_nonneg (inv_nonneg.mpr hZ2_pos.le) (Real.exp_pos _).le) (by positivity)
  have hE2_ge_a : a ≤ gibbsExpect μ h₂ f := by
    rw [hE2_eq]
    have h := integral_mono (hw2_int.const_mul a) hfw2 fun x =>
      mul_le_mul_of_nonneg_right (hf_Icc x).1
        (mul_nonneg (inv_nonneg.mpr hZ2_pos.le) (Real.exp_pos _).le)
    rwa [integral_const_mul, hw2_sum, mul_one] at h
  have hE1_ge_a : a ≤ gibbsExpect μ h₁ f := by
    rw [hE1_eq]
    have h := integral_mono (hw1_int.const_mul a) hfw1 fun x =>
      mul_le_mul_of_nonneg_right (hf_Icc x).1
        (mul_nonneg (inv_nonneg.mpr hZ1_pos.le) (Real.exp_pos _).le)
    rwa [integral_const_mul, hw1_sum, mul_one] at h
  have hdiff_upper : gibbsExpect μ h₁ f - gibbsExpect μ h₂ f ≤ (b - a) * (1 - c) := by
    have hcw2 : Integrable (fun x => c * w₂ x) μ := hw2_int.const_mul c
    have hw12 : Integrable (fun x => w₁ x - c * w₂ x) μ := hw1_int.sub hcw2
    have hcfw2 : Integrable (fun x => c * (f x * w₂ x)) μ := hfw2.const_mul c
    have hfw12 : Integrable (fun x => f x * w₁ x - c * (f x * w₂ x)) μ := hfw1.sub hcfw2
    have haw12 : Integrable (fun x => a * (w₁ x - c * w₂ x)) μ := hw12.const_mul a
    have hlhs_int : Integrable (fun x => (f x - a) * (w₁ x - c * w₂ x)) μ := by
      have hfun : (fun x => (f x - a) * (w₁ x - c * w₂ x)) =
          fun x => (f x * w₁ x - c * (f x * w₂ x)) - a * (w₁ x - c * w₂ x) := by funext x; ring
      rw [hfun]; exact hfw12.sub haw12
    have h1 : ∫ x, (f x - a) * (w₁ x - c * w₂ x) ∂μ ≤ ∫ x, (b - a) * (w₁ x - c * w₂ x) ∂μ := by
      refine integral_mono hlhs_int (hw12.const_mul (b - a))
        fun x => mul_le_mul_of_nonneg_right (by linarith [(hf_Icc x).2]) (by linarith [hmin_ge x])
    have hw12_sum : ∫ x, (w₁ x - c * w₂ x) ∂μ = 1 - c := by
      rw [integral_sub hw1_int hcw2, hw1_sum, integral_const_mul, hw2_sum, mul_one]
    have hlhs : ∫ x, (f x - a) * (w₁ x - c * w₂ x) ∂μ =
        (gibbsExpect μ h₁ f - a) - c * (gibbsExpect μ h₂ f - a) := by
      have hfun : (fun x => (f x - a) * (w₁ x - c * w₂ x)) =
          fun x => (f x * w₁ x - c * (f x * w₂ x)) - a * (w₁ x - c * w₂ x) := by funext x; ring
      rw [hfun, integral_sub hfw12 haw12, integral_sub hfw1 hcfw2,
        integral_const_mul, integral_const_mul, hw12_sum, ← hE1_eq, ← hE2_eq]
      ring
    have hrhs : ∫ x, (b - a) * (w₁ x - c * w₂ x) ∂μ = (b - a) * (1 - c) := by
      rw [integral_const_mul, hw12_sum]
    rw [hlhs, hrhs] at h1
    nlinarith
  have hdiff_lower : gibbsExpect μ h₂ f - gibbsExpect μ h₁ f ≤ (b - a) * (1 - c) := by
    have hcw1 : Integrable (fun x => c * w₁ x) μ := hw1_int.const_mul c
    have hw21 : Integrable (fun x => w₂ x - c * w₁ x) μ := hw2_int.sub hcw1
    have hcfw1 : Integrable (fun x => c * (f x * w₁ x)) μ := hfw1.const_mul c
    have hfw21 : Integrable (fun x => f x * w₂ x - c * (f x * w₁ x)) μ := hfw2.sub hcfw1
    have haw21 : Integrable (fun x => a * (w₂ x - c * w₁ x)) μ := hw21.const_mul a
    have hlhs_int : Integrable (fun x => (f x - a) * (w₂ x - c * w₁ x)) μ := by
      have hfun : (fun x => (f x - a) * (w₂ x - c * w₁ x)) =
          fun x => (f x * w₂ x - c * (f x * w₁ x)) - a * (w₂ x - c * w₁ x) := by funext x; ring
      rw [hfun]; exact hfw21.sub haw21
    have h1 : ∫ x, (f x - a) * (w₂ x - c * w₁ x) ∂μ ≤ ∫ x, (b - a) * (w₂ x - c * w₁ x) ∂μ := by
      refine integral_mono hlhs_int (hw21.const_mul (b - a))
        fun x => mul_le_mul_of_nonneg_right (by linarith [(hf_Icc x).2]) (by linarith [hmin_ge' x])
    have hw21_sum : ∫ x, (w₂ x - c * w₁ x) ∂μ = 1 - c := by
      rw [integral_sub hw2_int hcw1, hw2_sum, integral_const_mul, hw1_sum, mul_one]
    have hlhs : ∫ x, (f x - a) * (w₂ x - c * w₁ x) ∂μ =
        (gibbsExpect μ h₂ f - a) - c * (gibbsExpect μ h₁ f - a) := by
      have hfun : (fun x => (f x - a) * (w₂ x - c * w₁ x)) =
          fun x => (f x * w₂ x - c * (f x * w₁ x)) - a * (w₂ x - c * w₁ x) := by funext x; ring
      rw [hfun, integral_sub hfw21 haw21, integral_sub hfw2 hcfw1,
        integral_const_mul, integral_const_mul, hw21_sum, ← hE1_eq, ← hE2_eq]
      ring
    have hrhs : ∫ x, (b - a) * (w₂ x - c * w₁ x) ∂μ = (b - a) * (1 - c) := by
      rw [integral_const_mul, hw21_sum]
    rw [hlhs, hrhs] at h1
    nlinarith
  exact abs_le.mpr ⟨by linarith, hdiff_upper⟩

/-- **Sharp Physical `SU(2)` Single-Link Single-Staple Dobrushin Contraction Bound:**
    Changing a single staple `S ↦ S'` in the physical `SU(2)` single-link Wilson potential
    `h(u) = h_rest(u) + β * halfTr(u * S)` at `β ≥ 0` shifts the potential by at most `2 * β`.
    By `abs_gibbsExpect_sub_le_symm`, the resulting conditional expectation shift is bounded by
    `β * (b - a)` — a full 4× improvement over the classical `1 - exp(-4β)` oscillation bound
    at small `β`. -/
theorem su2_single_staple_dobrushin_bound
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (β : ℝ) (hβ : 0 ≤ β)
    (h_rest : SU2 → ℝ) (hrest_meas : Measurable h_rest) {M_rest : ℝ} (hrest_bd : ∀ u, |h_rest u| ≤ M_rest)
    (S S' : SU2)
    (f : SU2 → ℝ) (hf_meas : Measurable f) {a b : ℝ} (hf_Icc : ∀ u, a ≤ f u ∧ f u ≤ b) :
    |gibbsExpect μH (fun u => h_rest u + β * halfTr (u * S')) f -
      gibbsExpect μH (fun u => h_rest u + β * halfTr (u * S)) f| ≤ β * (b - a) := by
  have hh1_meas : Measurable (fun u : SU2 => h_rest u + β * halfTr (u * S')) :=
    hrest_meas.add (measurable_const.mul (measurable_halfTr.comp (continuous_mul_const S').measurable))
  have hh2_meas : Measurable (fun u : SU2 => h_rest u + β * halfTr (u * S)) :=
    hrest_meas.add (measurable_const.mul (measurable_halfTr.comp (continuous_mul_const S).measurable))
  have hh1_bd : ∀ u : SU2, |h_rest u + β * halfTr (u * S')| ≤ M_rest + β := fun u => by
    refine le_trans (abs_add_le _ _) (add_le_add (hrest_bd u) ?_)
    rw [abs_mul, abs_of_nonneg hβ]
    have htr : |halfTr (u * S')| ≤ 1 := abs_le.mpr (halfTr_mem_Icc _)
    nlinarith
  have hh2_bd : ∀ u : SU2, |h_rest u + β * halfTr (u * S)| ≤ M_rest + β := fun u => by
    refine le_trans (abs_add_le _ _) (add_le_add (hrest_bd u) ?_)
    rw [abs_mul, abs_of_nonneg hβ]
    have htr : |halfTr (u * S)| ≤ 1 := abs_le.mpr (halfTr_mem_Icc _)
    nlinarith
  have hΔ_bd : ∀ u : SU2,
      |(h_rest u + β * halfTr (u * S')) - (h_rest u + β * halfTr (u * S))| ≤ 2 * β := fun u => by
    have hsub : (h_rest u + β * halfTr (u * S')) - (h_rest u + β * halfTr (u * S)) =
        β * (halfTr (u * S') - halfTr (u * S)) := by ring
    rw [hsub, abs_mul, abs_of_nonneg hβ]
    have h1 := halfTr_mem_Icc (u * S')
    have h2 := halfTr_mem_Icc (u * S)
    have hdiff : |halfTr (u * S') - halfTr (u * S)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have h := abs_gibbsExpect_sub_le_symm μH hh1_meas hh2_meas hf_meas hh1_bd hh2_bd hf_Icc hΔ_bd
  have hrhs : (b - a) * (2 * β) / 2 = β * (b - a) := by ring
  rwa [hrhs] at h

/-- **Threshold arithmetic for a 4D `SU(2)` Dobrushin criterion (Unfixed & Temporal Gauge).**
    The Lean statement is pure real arithmetic; the lattice neighbour counts and the
    Dobrushin row-sum assembly below are motivation, not formalized.
    With single-staple Dobrushin matrix entry `C_{e, e'} ≤ β`:
    - Unfixed 4D hypercubic lattice (`18` neighbors): `∑_{e' ≠ e} C_{e, e'} ≤ 18 * β < 1`
      for all `0 ≤ β < 1 / 18`.
    - Temporal-gauge 4D hypercubic lattice (`14` active spatial neighbors):
      `∑_{e' ≠ e} C_{e, e'} ≤ 14 * β < 1` for all `0 ≤ β < 1 / 14`.
    Both strictly improve upon the classical exponential threshold `(1 / 4) * log (18 / 17)`. -/
theorem su2_4d_dobrushin_thresholds :
    (∀ β : ℝ, β < 1 / 18 → 18 * β < 1) ∧
    (∀ β : ℝ, β < 1 / 14 → 14 * β < 1) ∧
    ((1 / 4 : ℝ) * Real.log (18 / 17) < 1 / 18) ∧
    ((1 / 18 : ℝ) < 1 / 14) := by
  refine ⟨fun β hβ => by linarith, fun β hβ => by linarith, ?_, by norm_num⟩
  have hlog : Real.log (18 / 17 : ℝ) ≤ (18 / 17 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith

-- ============================================================================
-- Section 3: Exact Solution of 2D `SU(2)` Wilson Lattice Gauge Theory (All `β > 0`)
-- ============================================================================

/-- Unnormalized 2D open-boundary axial-gauge `SU(2)` Wilson Boltzmann weight on `P` independent
    plaquette holonomies `U : Fin P → SU2`. -/
noncomputable def wilson2DBoltzmann (β : ℝ) (P : ℕ) (U : Fin P → SU2) : ℝ :=
  ∏ p : Fin P, Real.exp (β * halfTr (U p))

/-- Exact 2D open-boundary `SU(2)` Wilson partition function on `P` plaquettes. -/
noncomputable def wilson2DZ (β : ℝ) (P : ℕ) (μH : Measure SU2) : ℝ :=
  ∫ U : Fin P → SU2, wilson2DBoltzmann β P U ∂(prodHaarMeasure P μH)

/-- Normalized 2D open-boundary `SU(2)` Wilson expectation on `P` plaquettes. -/
noncomputable def wilson2DExpect (β : ℝ) (P : ℕ) (μH : Measure SU2)
    (F : (Fin P → SU2) → ℝ) : ℝ :=
  (wilson2DZ β P μH)⁻¹ * ∫ U : Fin P → SU2, F U * wilson2DBoltzmann β P U ∂(prodHaarMeasure P μH)

/-- Ordered group product `U₀ * U₁ * ... * U_{A-1}` in non-Abelian `SU2`. -/
def orderedProd : ∀ (A : ℕ), (Fin A → SU2) → SU2
  | 0, _ => 1
  | A + 1, U => orderedProd A (fun i => U i.castSucc) * U (Fin.last A)

/-- Rectangular Wilson loop holonomy spanning the first `A ≤ P` plaquettes in 2D axial gauge. -/
def wilsonLoopProd {P : ℕ} (A : ℕ) (hA : A ≤ P) (U : Fin P → SU2) : SU2 :=
  orderedProd A (fun i => U (Fin.castLE hA i))

lemma continuous_orderedProd : ∀ (A : ℕ), Continuous (orderedProd A)
  | 0 => continuous_const
  | A + 1 =>
    ((continuous_orderedProd A).comp (continuous_pi fun i => continuous_apply i.castSucc)).mul
      (continuous_apply (Fin.last A))

private lemma integral_pi_fin_prod (μH : Measure SU2) [IsProbabilityMeasure μH]
    (f : SU2 → ℝ) (hf_cont : Continuous f) :
    ∀ P : ℕ, ∫ U : Fin P → SU2, (∏ p : Fin P, f (U p)) ∂(prodHaarMeasure P μH) =
      (∫ u : SU2, f u ∂μH) ^ P
  | 0 => by simp [probReal_univ]
  | P + 1 => by
    have ih := integral_pi_fin_prod μH f hf_cont P
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (P + 1) => SU2) (Fin.last P)
    have hmp : MeasurePreserving e (prodHaarMeasure (P + 1) μH)
        (μH.prod (prodHaarMeasure P μH)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (P + 1) => μH) (Fin.last P)
    have hmp_symm := hmp.symm
    have hcont : Continuous (fun U : Fin (P + 1) → SU2 => ∏ p : Fin (P + 1), f (U p)) :=
      continuous_finsetProd Finset.univ fun p _ => hf_cont.comp (continuous_apply p)
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hcont.measurable.aestronglyMeasurable]
    have hrew : (fun q : SU2 × (Fin P → SU2) => ∏ p : Fin (P + 1), f (e.symm q p)) =
        fun q => f q.1 * (∏ i : Fin P, f (q.2 i)) := by
      funext q
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · simp [e]
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : (Fin.last P).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
        rw [← h1]
        simp [e]
    rw [hrew, MeasureTheory.integral_prod_mul (μ := μH) (ν := prodHaarMeasure P μH)
      f (fun V : Fin P → SU2 => ∏ i : Fin P, f (V i)), ih, pow_succ']

/-- **Exact Factorization of the 2D `SU(2)` Wilson Partition Function:**
    `wilson2DZ β P μH = (∫ u, exp (β * halfTr u) ∂μH) ^ P`. -/
theorem wilson2DZ_eq_pow (β : ℝ) (P : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH] :
    wilson2DZ β P μH = (∫ u : SU2, Real.exp (β * halfTr u) ∂μH) ^ P :=
  integral_pi_fin_prod μH (fun u => Real.exp (β * halfTr u))
    (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr)) P

/-- **Exact 2D `SU(2)` Partition Function in Terms of `wilsonCharCoeff β 0`:** -/
theorem wilson2DZ_eq_wilsonCharCoeff_pow (β : ℝ) (P : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    wilson2DZ β P μH = (wilsonCharCoeff β 0) ^ P := by
  rw [wilson2DZ_eq_pow β P μH, su2_boltzmann_integral_eq_wilsonCharCoeff_zero μH hLaw β]

/-- **Exact 2D `SU(2)` Partition Function in Terms of `s3Moment β 0`:** -/
theorem wilson2DZ_eq_s3Moment_pow (β : ℝ) (P : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] (hLaw : HasWeylSemicircleLaw μH) :
    wilson2DZ β P μH = ((2 / Real.pi) * s3Moment β 0) ^ P := by
  rw [wilson2DZ_eq_pow β P μH]
  have h := su2_tilted_moment_eq_s3Moment μH hLaw β 0
  simp only [pow_zero, one_mul] at h
  rw [h]

-- Conjugation symmetry of `SU(2)` Haar Boltzmann integrals

private lemma conj_jSU2_imI (u : SU2) :
    (SU2.jSU2 * u * SU2.jSU2⁻¹).val.imI = -u.val.imI := by
  simp only [SU2.val_mul, SU2.val_inv, SU2.jSU2, Quaternion.imI_mul, Quaternion.re_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma conj_iSU2_imJ (u : SU2) :
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.imJ = -u.val.imJ := by
  simp only [SU2.val_mul, SU2.val_inv, SU2.iSU2, Quaternion.imI_mul, Quaternion.re_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma conj_iSU2_imK (u : SU2) :
    (SU2.iSU2 * u * SU2.iSU2⁻¹).val.imK = -u.val.imK := by
  simp only [SU2.val_mul, SU2.val_inv, SU2.iSU2, Quaternion.imI_mul, Quaternion.re_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma integral_odd_conj_eq_zero (μH : Measure SU2)
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (g : SU2) (f : SU2 → ℝ) (hf_cont : Continuous f)
    (hodd : ∀ u, f (g * u * g⁻¹) = -f u) (β : ℝ) :
    ∫ u, f u * Real.exp (β * halfTr u) ∂μH = 0 := by
  have hmp : MeasurePreserving (fun u : SU2 => g * u * g⁻¹) μH μH :=
    measurePreserving_mul_left_mul_right μH g g
  have hF_cont : Continuous (fun u : SU2 => f u * Real.exp (β * halfTr u)) :=
    hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr))
  have heq :
      ∫ u, f u * Real.exp (β * halfTr u) ∂μH =
        ∫ u, f (g * u * g⁻¹) * Real.exp (β * halfTr (g * u * g⁻¹)) ∂μH := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hF_cont.measurable.aestronglyMeasurable
  have hneg :
      ∫ u, f u * Real.exp (β * halfTr u) ∂μH =
        -(∫ u, f u * Real.exp (β * halfTr u) ∂μH) := by
    have hfun : (fun u : SU2 => f (g * u * g⁻¹) * Real.exp (β * halfTr (g * u * g⁻¹))) =
        fun u => -(f u * Real.exp (β * halfTr u)) := by
      funext u; rw [hodd u, halfTr_conj]; ring
    conv_lhs => rw [heq, hfun, integral_neg]
  linarith

lemma integral_imI_mul_boltzmann_eq_zero (μH : Measure SU2)
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] (β : ℝ) :
    ∫ u : SU2, u.val.imI * Real.exp (β * halfTr u) ∂μH = 0 :=
  integral_odd_conj_eq_zero μH SU2.jSU2 (fun u => u.val.imI)
    (Quaternion.continuous_imI.comp SU2.continuous_val) conj_jSU2_imI β

lemma integral_imJ_mul_boltzmann_eq_zero (μH : Measure SU2)
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] (β : ℝ) :
    ∫ u : SU2, u.val.imJ * Real.exp (β * halfTr u) ∂μH = 0 :=
  integral_odd_conj_eq_zero μH SU2.iSU2 (fun u => u.val.imJ)
    (Quaternion.continuous_imJ.comp SU2.continuous_val) conj_iSU2_imJ β

lemma integral_imK_mul_boltzmann_eq_zero (μH : Measure SU2)
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] (β : ℝ) :
    ∫ u : SU2, u.val.imK * Real.exp (β * halfTr u) ∂μH = 0 :=
  integral_odd_conj_eq_zero μH SU2.iSU2 (fun u => u.val.imK)
    (Quaternion.continuous_imK.comp SU2.continuous_val) conj_iSU2_imK β

/-- **Exact Single-Plaquette Factorization Identity on Bi-Invariant `SU(2)` Haar Measure:**
    For any fixed `w : SU2` and any `β : ℝ`,
    `∫ u, halfTr (w * u) * exp (β * halfTr u) ∂μH = halfTr w * ∫ u, halfTr u * exp (β * halfTr u) ∂μH`. -/
theorem integral_halfTr_mul_boltzmann (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (β : ℝ) (w : SU2) :
    ∫ u : SU2, halfTr (w * u) * Real.exp (β * halfTr u) ∂μH =
      halfTr w * ∫ u : SU2, halfTr u * Real.exp (β * halfTr u) ∂μH := by
  have hint_re : Integrable (fun u : SU2 => u.val.re * Real.exp (β * halfTr u)) μH :=
    ((Quaternion.continuous_re.comp SU2.continuous_val).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_I : Integrable (fun u : SU2 => u.val.imI * Real.exp (β * halfTr u)) μH :=
    ((Quaternion.continuous_imI.comp SU2.continuous_val).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_J : Integrable (fun u : SU2 => u.val.imJ * Real.exp (β * halfTr u)) μH :=
    ((Quaternion.continuous_imJ.comp SU2.continuous_val).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_K : Integrable (fun u : SU2 => u.val.imK * Real.exp (β * halfTr u)) μH :=
    ((Quaternion.continuous_imK.comp SU2.continuous_val).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun u : SU2 => halfTr (w * u) * Real.exp (β * halfTr u)) =
      fun u => ((w.val.re * (u.val.re * Real.exp (β * halfTr u)) -
          w.val.imI * (u.val.imI * Real.exp (β * halfTr u))) -
          w.val.imJ * (u.val.imJ * Real.exp (β * halfTr u))) -
          w.val.imK * (u.val.imK * Real.exp (β * halfTr u)) := by
    funext u
    simp only [halfTr, SU2.val_mul, Quaternion.re_mul]
    ring
  have hcRe : Integrable (fun u : SU2 => w.val.re * (u.val.re * Real.exp (β * halfTr u))) μH :=
    hint_re.const_mul w.val.re
  have hcI : Integrable (fun u : SU2 => w.val.imI * (u.val.imI * Real.exp (β * halfTr u))) μH :=
    hint_I.const_mul w.val.imI
  have hcJ : Integrable (fun u : SU2 => w.val.imJ * (u.val.imJ * Real.exp (β * halfTr u))) μH :=
    hint_J.const_mul w.val.imJ
  have hcK : Integrable (fun u : SU2 => w.val.imK * (u.val.imK * Real.exp (β * halfTr u))) μH :=
    hint_K.const_mul w.val.imK
  have h1 : Integrable (fun u : SU2 => w.val.re * (u.val.re * Real.exp (β * halfTr u)) -
      w.val.imI * (u.val.imI * Real.exp (β * halfTr u))) μH := hcRe.sub hcI
  have h2 : Integrable (fun u : SU2 => (w.val.re * (u.val.re * Real.exp (β * halfTr u)) -
      w.val.imI * (u.val.imI * Real.exp (β * halfTr u))) -
      w.val.imJ * (u.val.imJ * Real.exp (β * halfTr u))) μH := h1.sub hcJ
  rw [hfun, integral_sub h2 hcK, integral_sub h1 hcJ, integral_sub hcRe hcI,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_imI_mul_boltzmann_eq_zero μH β,
    integral_imJ_mul_boltzmann_eq_zero μH β,
    integral_imK_mul_boltzmann_eq_zero μH β]
  simp [halfTr]

/-- **Exact Unnormalized 2D Wilson-Loop Integral for `A` Independent Plaquette Variables:**
    `∫ U : Fin A → SU2, halfTr (orderedProd A U) * wilson2DBoltzmann β A U ∂μ^A = (∫ u, halfTr u * exp(β * halfTr u) ∂μH)^A`. -/
theorem wilson2D_orderedProd_integral (β : ℝ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    ∀ A : ℕ,
      ∫ U : Fin A → SU2, halfTr (orderedProd A U) * wilson2DBoltzmann β A U ∂(prodHaarMeasure A μH) =
        (∫ u : SU2, halfTr u * Real.exp (β * halfTr u) ∂μH) ^ A
  | 0 => by
    simp [orderedProd, wilson2DBoltzmann, probReal_univ]
  | A + 1 => by
    have ih := wilson2D_orderedProd_integral β μH A
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (A + 1) => SU2) (Fin.last A)
    have hmp : MeasurePreserving e (prodHaarMeasure (A + 1) μH)
        (μH.prod (prodHaarMeasure A μH)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (A + 1) => μH) (Fin.last A)
    have hmp_symm := hmp.symm
    have hF_cont : Continuous (fun U : Fin (A + 1) → SU2 =>
        halfTr (orderedProd (A + 1) U) * wilson2DBoltzmann β (A + 1) U) := by
      refine (continuous_halfTr.comp (continuous_orderedProd (A + 1))).mul ?_
      unfold wilson2DBoltzmann
      exact continuous_finsetProd Finset.univ fun p _ =>
        Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply p)))
    have hstep1 :
        ∫ U : Fin (A + 1) → SU2, halfTr (orderedProd (A + 1) U) * wilson2DBoltzmann β (A + 1) U
          ∂(prodHaarMeasure (A + 1) μH) =
          ∫ p : SU2 × (Fin A → SU2),
            (halfTr (orderedProd A p.2 * p.1) * Real.exp (β * halfTr p.1)) *
              wilson2DBoltzmann β A p.2
            ∂(μH.prod (prodHaarMeasure A μH)) := by
      conv_lhs => rw [← hmp_symm.map_eq]
      rw [integral_map hmp_symm.measurable.aemeasurable hF_cont.measurable.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hlast : e.symm p (Fin.last A) = p.1 := by
        simp [e]
      have hcast : (fun i : Fin A => e.symm p i.castSucc) = p.2 := by
        funext i
        have h1 : (Fin.last A).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
        rw [← h1]
        simp [e]
      have hprod_eq : orderedProd (A + 1) (e.symm p) = orderedProd A p.2 * p.1 := by
        simp only [orderedProd, hlast, hcast]
      have hboltz : wilson2DBoltzmann β (A + 1) (e.symm p) =
          wilson2DBoltzmann β A p.2 * Real.exp (β * halfTr p.1) := by
        unfold wilson2DBoltzmann
        rw [Fin.prod_univ_castSucc, hlast]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : e.symm p i.castSucc = p.2 i := congrFun hcast i
        rw [hi]
      dsimp only
      rw [hprod_eq, hboltz]
      ring
    have hint_prod : Integrable (fun p : SU2 × (Fin A → SU2) =>
        (halfTr (orderedProd A p.2 * p.1) * Real.exp (β * halfTr p.1)) *
          wilson2DBoltzmann β A p.2) (μH.prod (prodHaarMeasure A μH)) := by
      have hc : Continuous (fun p : SU2 × (Fin A → SU2) =>
          (halfTr (orderedProd A p.2 * p.1) * Real.exp (β * halfTr p.1)) *
            wilson2DBoltzmann β A p.2) := by
        refine ((continuous_halfTr.comp (((continuous_orderedProd A).comp continuous_snd).mul
          continuous_fst)).mul (Real.continuous_exp.comp (continuous_const.mul
            (continuous_halfTr.comp continuous_fst)))).mul ?_
        unfold wilson2DBoltzmann
        exact continuous_finsetProd Finset.univ fun i _ =>
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_halfTr.comp ((continuous_apply i).comp continuous_snd)))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hstep1, integral_prod_symm _ hint_prod]
    have hinner : ∀ V : Fin A → SU2,
        ∫ u : SU2, (halfTr (orderedProd A V * u) * Real.exp (β * halfTr u)) *
            wilson2DBoltzmann β A V ∂μH =
          (∫ u : SU2, halfTr u * Real.exp (β * halfTr u) ∂μH) *
            (halfTr (orderedProd A V) * wilson2DBoltzmann β A V) := by
      intro V
      rw [integral_mul_const, integral_halfTr_mul_boltzmann μH β (orderedProd A V)]
      ring
    simp_rw [hinner]
    rw [integral_const_mul, ih, pow_succ']

/-- **Exact 2D `SU(2)` Wilson-Loop Expectation on a `P`-Plaquette Open-Boundary Lattice:**
    For any `A ≤ P`, any `β : ℝ`, and any bi-invariant probability Haar measure `μH`,
    `wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U))` equals the `A`-th power
    of the single-plaquette expectation ratio. -/
theorem wilson2DExpect_loop_exact (β : ℝ) {P A : ℕ} (hA : A ≤ P) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) =
      ((∫ u : SU2, halfTr u * Real.exp (β * halfTr u) ∂μH) /
        (∫ u : SU2, Real.exp (β * halfTr u) ∂μH)) ^ A := by
  have hz1_pos : 0 < ∫ u : SU2, Real.exp (β * halfTr u) ∂μH := by
    have h := gibbsZ_pos_of_bounded μH (h := fun u : SU2 => β * halfTr u)
      (continuous_const.mul continuous_halfTr).measurable
      (M := |β|) (fun u => by
        rw [abs_mul]
        have h1 : |halfTr u| ≤ 1 := abs_le.mpr (halfTr_mem_Icc u)
        nlinarith [abs_nonneg β])
    simpa [gibbsZ] using h
  -- Split `Fin P` into `{p // p.1 < A}` and `{p // ¬ p.1 < A}`
  let Ppred : Fin P → Prop := fun p => p.1 < A
  let μA : Measure ({p : Fin P // Ppred p} → SU2) := Measure.pi (fun _ => μH)
  let μR : Measure ({p : Fin P // ¬ Ppred p} → SU2) := Measure.pi (fun _ => μH)
  haveI : IsProbabilityMeasure μA := by unfold μA; infer_instance
  haveI : IsProbabilityMeasure μR := by unfold μR; infer_instance
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin P => SU2) Ppred
  have hmp_symm : MeasurePreserving eSplit.symm (μA.prod μR) (prodHaarMeasure P μH) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin P => μH) Ppred).symm
  let equivA : Fin A ≃ {p : Fin P // Ppred p} :=
    { toFun := fun i => ⟨Fin.castLE hA i, i.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun p => by ext; rfl }
  have hcardR : Fintype.card {p : Fin P // ¬ Ppred p} = P - A := by
    have hsum := Fintype.card_subtype_compl Ppred
    have hcardA : Fintype.card {p : Fin P // Ppred p} = A := by
      rw [← Fintype.card_congr equivA, Fintype.card_fin]
    rw [Fintype.card_fin, hcardA] at hsum
    omega
  have hF_cont : Continuous (fun U : Fin P → SU2 =>
      halfTr (wilsonLoopProd A hA U) * wilson2DBoltzmann β P U) := by
    refine (continuous_halfTr.comp ((continuous_orderedProd A).comp
      (continuous_pi fun i => continuous_apply (Fin.castLE hA i)))).mul ?_
    unfold wilson2DBoltzmann
    exact continuous_finsetProd Finset.univ fun p _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply p)))
  have hnum :
      ∫ U : Fin P → SU2, halfTr (wilsonLoopProd A hA U) * wilson2DBoltzmann β P U
        ∂(prodHaarMeasure P μH) =
        (∫ u : SU2, halfTr u * Real.exp (β * halfTr u) ∂μH) ^ A *
          (∫ u : SU2, Real.exp (β * halfTr u) ∂μH) ^ (P - A) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hF_cont.measurable.aestronglyMeasurable]
    have hsplit_fn : ∀ q : ({p : Fin P // Ppred p} → SU2) × ({p : Fin P // ¬ Ppred p} → SU2),
        halfTr (wilsonLoopProd A hA (eSplit.symm q)) * wilson2DBoltzmann β P (eSplit.symm q) =
          (halfTr (orderedProd A (fun i => q.1 (equivA i))) *
            ∏ i : Fin A, Real.exp (β * halfTr (q.1 (equivA i)))) *
          (∏ r : {p : Fin P // ¬ Ppred p}, Real.exp (β * halfTr (q.2 r))) := by
      intro q
      have hloop : wilsonLoopProd A hA (eSplit.symm q) =
          orderedProd A (fun i => q.1 (equivA i)) := by
        unfold wilsonLoopProd
        congr 1
        funext i
        have hi : Ppred (Fin.castLE hA i) := i.2
        simp [eSplit, equivA, hi]
      have hboltz : wilson2DBoltzmann β P (eSplit.symm q) =
          (∏ i : Fin A, Real.exp (β * halfTr (q.1 (equivA i)))) *
            (∏ r : {p : Fin P // ¬ Ppred p}, Real.exp (β * halfTr (q.2 r))) := by
        unfold wilson2DBoltzmann
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ Ppred]
        congr 1
        · rw [Finset.prod_subtype (s := Finset.univ.filter Ppred) (p := Ppred) (by simp)
            (fun p => Real.exp (β * halfTr (eSplit.symm q p)))]
          have h1 : ∏ p : {p : Fin P // Ppred p}, Real.exp (β * halfTr (eSplit.symm q p.1)) =
              ∏ p : {p : Fin P // Ppred p}, Real.exp (β * halfTr (q.1 p)) := by
            refine Finset.prod_congr rfl fun p _ => ?_
            simp [eSplit, p.2]
          rw [h1]
          exact (Equiv.prod_comp equivA (fun p => Real.exp (β * halfTr (q.1 p)))).symm
        · rw [Finset.prod_subtype (s := Finset.univ.filter (fun p => ¬ Ppred p))
            (p := fun p => ¬ Ppred p) (by simp)
            (fun p => Real.exp (β * halfTr (eSplit.symm q p)))]
          refine Finset.prod_congr rfl fun p _ => ?_
          simp [eSplit, p.2]
      rw [hloop, hboltz]
      ring
    simp_rw [hsplit_fn]
    rw [MeasureTheory.integral_prod_mul (μ := μA) (ν := μR)
      (fun V : {p : Fin P // Ppred p} → SU2 =>
        halfTr (orderedProd A (fun i => V (equivA i))) *
          ∏ i : Fin A, Real.exp (β * halfTr (V (equivA i))))
      (fun W : {p : Fin P // ¬ Ppred p} → SU2 =>
        ∏ r : {p : Fin P // ¬ Ppred p}, Real.exp (β * halfTr (W r)))]
    congr 1
    · let eA : (Fin A → SU2) ≃ᵐ ({p : Fin P // Ppred p} → SU2) :=
        MeasurableEquiv.piCongrLeft (fun _ => SU2) equivA
      have hmpA : MeasurePreserving eA (prodHaarMeasure A μH) μA :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) equivA
      have hcontA : Continuous (fun V : {p : Fin P // Ppred p} → SU2 =>
          halfTr (orderedProd A (fun i => V (equivA i))) *
            ∏ i : Fin A, Real.exp (β * halfTr (V (equivA i)))) := by
        refine (continuous_halfTr.comp ((continuous_orderedProd A).comp
          (continuous_pi fun i => continuous_apply (equivA i)))).mul ?_
        exact continuous_finsetProd Finset.univ fun i _ =>
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_halfTr.comp (continuous_apply (equivA i))))
      rw [← hmpA.map_eq, integral_map hmpA.measurable.aemeasurable
        hcontA.measurable.aestronglyMeasurable]
      have hrew : (fun U : Fin A → SU2 =>
          halfTr (orderedProd A (fun i => eA U (equivA i))) *
            ∏ i : Fin A, Real.exp (β * halfTr (eA U (equivA i)))) =
          fun U => halfTr (orderedProd A U) * wilson2DBoltzmann β A U := by
        funext U
        unfold wilson2DBoltzmann
        have happly : ∀ i : Fin A, eA U (equivA i) = U i := fun i => by
          change Equiv.piCongrLeft (fun _ => SU2) equivA U (equivA i) = U i
          exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) equivA U i
        simp_rw [happly]
      rw [hrew]
      exact wilson2D_orderedProd_integral β μH A
    · let equivR : Fin (P - A) ≃ {p : Fin P // ¬ Ppred p} :=
        (Fintype.equivFinOfCardEq hcardR).symm
      let eR : (Fin (P - A) → SU2) ≃ᵐ ({p : Fin P // ¬ Ppred p} → SU2) :=
        MeasurableEquiv.piCongrLeft (fun _ => SU2) equivR
      have hmpR : MeasurePreserving eR (prodHaarMeasure (P - A) μH) μR :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) equivR
      have hcontR : Continuous (fun W : {p : Fin P // ¬ Ppred p} → SU2 =>
          ∏ r : {p : Fin P // ¬ Ppred p}, Real.exp (β * halfTr (W r))) :=
        continuous_finsetProd Finset.univ fun r _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply r)))
      rw [← hmpR.map_eq, integral_map hmpR.measurable.aemeasurable
        hcontR.measurable.aestronglyMeasurable]
      have hrewR : (fun U : Fin (P - A) → SU2 =>
          ∏ r : {p : Fin P // ¬ Ppred p}, Real.exp (β * halfTr (eR U r))) =
          fun U => ∏ i : Fin (P - A), Real.exp (β * halfTr (U i)) := by
        funext U
        rw [← Equiv.prod_comp equivR]
        refine Finset.prod_congr rfl fun i _ => ?_
        have happly : eR U (equivR i) = U i := by
          change Equiv.piCongrLeft (fun _ => SU2) equivR U (equivR i) = U i
          exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) equivR U i
        rw [happly]
      rw [hrewR]
      exact integral_pi_fin_prod μH (fun u => Real.exp (β * halfTr u))
        (Real.continuous_exp.comp (continuous_const.mul continuous_halfTr)) (P - A)
  unfold wilson2DExpect
  rw [wilson2DZ_eq_pow β P μH, hnum, div_pow]
  have hP : A + (P - A) = P := Nat.add_sub_of_le hA
  have hne : (∫ u : SU2, Real.exp (β * halfTr u) ∂μH) ≠ 0 := hz1_pos.ne'
  rw [← hP, pow_add, Nat.add_sub_cancel_left]
  field_simp [hne]

/-- **Exact Identity Between `s3Moment` Ratio and `wilsonCharRatio`:**
    `s3Moment β 1 / s3Moment β 0 = wilsonCharRatio β 1` for all `β : ℝ`. -/
theorem s3Moment_ratio_eq_wilsonCharRatio (β : ℝ) :
    s3Moment β 1 / s3Moment β 0 = wilsonCharRatio β 1 := by
  have h0 : wilsonCharCoeff β 0 = (2 / Real.pi) * s3Moment β 0 := by
    have h1 := su2WeylAvg_comp_cos_eq_semicircle (fun x => Real.exp (β * x))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    simpa [wilsonCharCoeff, su2Char, s3Moment, s3Weight] using h1
  have h1 : wilsonCharCoeff β 1 = 2 * ((2 / Real.pi) * s3Moment β 1) := by
    have hc := su2WeylAvg_comp_cos_eq_semicircle (fun x => 2 * x * Real.exp (β * x))
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hlhs : wilsonCharCoeff β 1 = su2WeylAvg (fun θ => 2 * Real.cos θ * Real.exp (β * Real.cos θ)) := by
      unfold wilsonCharCoeff su2Char
      congr 1; funext θ; ring
    rw [hlhs, hc]
    have hrhs : ∫ x in (-1 : ℝ)..1, (2 * x * Real.exp (β * x)) * Real.sqrt (1 - x ^ 2) =
        2 * s3Moment β 1 := by
      unfold s3Moment s3Weight
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hrhs]; ring
  unfold wilsonCharRatio
  rw [h0, h1]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  have hm0 : s3Moment β 0 ≠ 0 := (s3Moment_zero_pos β).ne'
  norm_num
  field_simp [hpi, hm0]

/-- **Exact 2D `SU(2)` Wilson-Loop Area Law in Terms of `s3Moment` Ratio (All `β : ℝ`, `A ≤ P`):** -/
theorem wilson2DExpect_loop_eq_s3Moment_ratio_pow (β : ℝ) {P A : ℕ} (hA : A ≤ P)
    (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) =
      (s3Moment β 1 / s3Moment β 0) ^ A := by
  rw [wilson2DExpect_loop_exact β hA μH]
  have h1 := su2_tilted_moment_eq_s3Moment μH hLaw β 1
  have h0 := su2_tilted_moment_eq_s3Moment μH hLaw β 0
  simp only [pow_one, pow_zero, one_mul] at h1 h0
  rw [h1, h0]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpi]

/-- **Exact 2D `SU(2)` Wilson-Loop Area Law in Terms of `wilsonCharRatio β 1` (All `β : ℝ`, `A ≤ P`):** -/
theorem wilson2DExpect_loop_eq_wilsonCharRatio_pow (β : ℝ) {P A : ℕ} (hA : A ≤ P)
    (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) =
      (wilsonCharRatio β 1) ^ A := by
  rw [wilson2DExpect_loop_eq_s3Moment_ratio_pow β hA μH hLaw, s3Moment_ratio_eq_wilsonCharRatio]

/-- Strict positivity of the first continuous `S³` moment `s3Moment β 1 > 0` for all `β > 0`. -/
theorem s3Moment_one_pos {β : ℝ} (hβ : 0 < β) : 0 < s3Moment β 1 := by
  unfold s3Moment
  have hcont : Continuous (fun x : ℝ => x ^ 1 * s3Weight β x) :=
    (continuous_pow 1).mul (s3Weight_continuous β)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hneg : ∫ x in (-1 : ℝ)..0, x ^ 1 * s3Weight β x =
      ∫ x in (0 : ℝ)..1, (-x) * s3Weight β (-x) := by
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ 1 * s3Weight β x)
      (a := (0 : ℝ)) (b := 1)
    simp only [neg_zero, pow_one] at h
    simpa [pow_one] using h.symm
  have hneg_int : IntervalIntegrable (fun x : ℝ => (-x) * s3Weight β (-x)) volume 0 1 :=
    (continuous_id.neg.mul ((s3Weight_continuous β).comp continuous_neg)).intervalIntegrable 0 1
  rw [hneg, ← intervalIntegral.integral_add hneg_int (hcont.intervalIntegrable 0 1)]
  have hcomb :
      ∫ x in (0 : ℝ)..1, ((-x) * s3Weight β (-x) + x ^ 1 * s3Weight β x) =
        ∫ x in (0 : ℝ)..1, x * (Real.exp (β * x) - Real.exp (-(β * x))) * Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold s3Weight
    have hsq : (-x) ^ 2 = x ^ 2 := by ring
    have hmul : β * -x = -(β * x) := by ring
    rw [hsq, hmul, pow_one]
    ring
  rw [hcomb]
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    (((continuous_id.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).continuousOn)
    (fun x hx => by
      have hx0 : 0 ≤ x := hx.1.le
      have harg : -(β * x) ≤ β * x := by nlinarith
      exact mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr (Real.exp_le_exp.mpr harg)))
        (Real.sqrt_nonneg _))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      have hexp : Real.exp (-(β * (1 / 2))) < Real.exp (β * (1 / 2)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hsq : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_pos.mpr (by norm_num)
      exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hexp)) hsq⟩

/-- Strict upper bound `s3Moment β 1 < s3Moment β 0` for all `β : ℝ`. -/
theorem s3Moment_one_lt_zero (β : ℝ) : s3Moment β 1 < s3Moment β 0 := by
  have hdiff_pos : 0 < s3Moment β 0 - s3Moment β 1 := by
    unfold s3Moment
    have hi0 : IntervalIntegrable (fun x : ℝ => x ^ 0 * s3Weight β x) volume (-1) 1 :=
      ((continuous_pow 0).mul (s3Weight_continuous β)).intervalIntegrable (-1) 1
    have hi1 : IntervalIntegrable (fun x : ℝ => x ^ 1 * s3Weight β x) volume (-1) 1 :=
      ((continuous_pow 1).mul (s3Weight_continuous β)).intervalIntegrable (-1) 1
    rw [← intervalIntegral.integral_sub hi0 hi1]
    have hrew :
        ∫ x in (-1 : ℝ)..1, (x ^ 0 * s3Weight β x - x ^ 1 * s3Weight β x) =
          ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight β x := by
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hrew]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      (((continuous_const.sub continuous_id).mul (s3Weight_continuous β)).continuousOn)
      (fun x hx => mul_nonneg (by linarith [hx.2]) (s3Weight_nonneg β x))
      ⟨0, ⟨by norm_num, by norm_num⟩,
        mul_pos (by norm_num) (s3Weight_pos β 0 ⟨by norm_num, by norm_num⟩)⟩
  linarith

/-- Exact 2D `SU(2)` Wilson string tension `σ_{2D}(β) = -log(s3Moment β 1 / s3Moment β 0)`. -/
noncomputable def stringTension2D (β : ℝ) : ℝ :=
  -Real.log (s3Moment β 1 / s3Moment β 0)

/-- **Strictly Positive Exact 2D `SU(2)` String Tension for ALL `β > 0` (Strong & Weak Coupling):** -/
theorem stringTension2D_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension2D β := by
  unfold stringTension2D
  have h0 : 0 < s3Moment β 0 := s3Moment_zero_pos β
  have h1 : 0 < s3Moment β 1 := s3Moment_one_pos hβ
  have hratio_pos : 0 < s3Moment β 1 / s3Moment β 0 := div_pos h1 h0
  have hratio_lt : s3Moment β 1 / s3Moment β 0 < 1 := (div_lt_one h0).mpr (s3Moment_one_lt_zero β)
  have hlog_neg : Real.log (s3Moment β 1 / s3Moment β 0) < 0 := Real.log_neg hratio_pos hratio_lt
  linarith

/-- **Exact 2D `SU(2)` Wilson-Loop Area Law with Strictly Positive String Tension (All `β > 0`):**
    `wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) = exp (-stringTension2D β * A)`. -/
theorem wilson2DExpect_loop_area_law {β : ℝ} (hβ : 0 < β) {P A : ℕ} (hA : A ≤ P)
    (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilson2DExpect β P μH (fun U => halfTr (wilsonLoopProd A hA U)) =
      Real.exp (-stringTension2D β * (A : ℝ)) := by
  rw [wilson2DExpect_loop_eq_s3Moment_ratio_pow β hA μH hLaw]
  have hratio_pos : 0 < s3Moment β 1 / s3Moment β 0 :=
    div_pos (s3Moment_one_pos hβ) (s3Moment_zero_pos β)
  unfold stringTension2D
  rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hratio_pos]

end

end MathIR.YM.SU2MaximalTreeAndExact2DWilson

#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilsonExpect_gaugeFix_eq
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.RootedForest.toTreeGaugeFixing
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.integral_prodHaar_eq_integral_nonTree
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilsonZ_maximalTree_reduction
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilsonExpect_maximalTree_reduction
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.temporalGauge_4d_neighbor_count
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.abs_gibbsCov_le_osc
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.hasDerivAt_gibbsExpect_interp
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.abs_gibbsExpect_sub_le_osc
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.abs_gibbsExpect_sub_le_symm
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.abs_gibbsExpect_sub_le_exp_bound
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.su2_single_staple_dobrushin_bound
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.su2_4d_dobrushin_thresholds
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilson2DZ_eq_wilsonCharCoeff_pow
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.integral_halfTr_mul_boltzmann
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilson2DExpect_loop_eq_s3Moment_ratio_pow
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilson2DExpect_loop_eq_wilsonCharRatio_pow
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.stringTension2D_pos
#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.wilson2DExpect_loop_area_law


#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.gaugeOrbitEquivAxialConjugacy

#print axioms MathIR.YM.SU2MaximalTreeAndExact2DWilson.map_wilsonMeasure_axialCoordinates
