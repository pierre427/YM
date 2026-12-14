/-
  MathIR/YM/SU2GaugeOrbitReductionAndAxialPoincareBridge.lean
  -----------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priority B, Section 6:
  Gauge Fixing & Elimination of Redundant Degrees of Freedom):
  Proves **exact maximal-tree axial-gauge reduction on the physical finite-volume `SU(2)`
  product Haar Wilson measure** `su2ProductHaar L` (`Measure.pi (fun _ : L.E => su2Haar)`),
  showing that integrating out the `|T|` tree links eliminates all redundant gauge degrees
  of freedom identically for every bounded measurable gauge-invariant observable, and
  constructs the concrete reduced physical link spaces on elementary 3-cube (`12 → 5` links)
  and 4-hypercube (`32 → 17` links) blocks.

  Deconfliction note:
    - `SU2MaximalTreeAndExact2DWilsonBridge.lean` proves maximal-tree reduction for
      continuous observables on the `SU2PhysicalWilson` (`FiniteLattice` / `GaugeConfig` /
      `SU2`) stack.
    - This module works directly on the canonical `SU2Mat` / `WilsonLattice` / `LinkConfig L` /
      `su2ProductHaar L` / `wilsonAction L β` / `wilsonExpect` stack shared with
      `SU2WilsonLatticeMeasureAndTransferBridge`, `SU2HaarWeylPushforwardBridge`, and
      `WilsonWeakCouplingChessboardDischargeBridge`, upgrades the reduction to arbitrary
      **bounded measurable** gauge-invariant observables (including indicators such as
      `allLargeField`), proves exact Wilson **variance** reduction alongside expectation
      reduction, and constructs explicit `d`-dimensional hypercube axial-gauge realizations
      specializing to the 3-cube (`12 → 5` links) and 4-hypercube (`32 → 17` links).

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Exact Left/Right Gauge-Transformation Invariance of `su2ProductHaar L`:**
       - `measurePreserving_mul_left_mul_right_su2Haar`: two-sided translation
         `U ↦ a * U * b⁻¹` preserves `su2Haar`.
       - `measurePreserving_gaugeTransform` & `map_gaugeTransform_su2ProductHaar`: for every
         local gauge transformation `g : L.V → SU2Mat`,
         `Measure.map (gaugeTransform g) (su2ProductHaar L) = su2ProductHaar L`.
    2. **Exact Maximal-Tree Axial-Gauge Elimination (`TreeData`, `axialFix`,
       `su2_product_haar_axial_gauge_integral_eq`, `su2_wilson_axial_gauge_reduction`):**
       - `TreeData L`: rooted spanning tree structure on `L : WilsonLattice` with tree link
         set `treeEdges : Finset L.E`, root `root : L.V`, vertex depth `depth : L.V → ℕ`,
         and unique incoming parent tree link `parentEdge` strictly increasing depth.
       - `treeHolonomy T U v : SU2Mat` constructed by well-founded recursion on `T.depth`
         satisfying `treeHolonomy T U (L.src e) * U e = treeHolonomy T U (L.dst e)` for every
         `e ∈ T.treeEdges` (`treeHolonomy_dst_eq`).
       - On a connected tree (a single vertex without a parent), `axialCoordinates T U`
         classifies local gauge orbits up to simultaneous `SU(2)` conjugation. Restriction
         to the slice and pullback are inverse on invariant observables, and the new Wilson
         expectation theorem applies directly to a bounded measurable invariant on the slice.
       - `axialFix T U := gaugeTransform (treeHolonomy T U) U` satisfies
         `axialFix_eq_one_on_tree` (`axialFix T U e = 1` for all `e ∈ T.treeEdges`) and
         `wilsonAction_axialFix` (`wilsonAction L β (axialFix T U) = wilsonAction L β U`).
       - `su2_product_haar_axial_gauge_integral_eq`: for EVERY bounded measurable
         gauge-invariant observable `F : LinkConfig L → ℝ`,
         `∫ U, F U ∂(su2ProductHaar L) = ∫ U_phys, F (extendByOne T U_phys) ∂(su2ProductHaarReduced L T)`
         where `su2ProductHaarReduced L T := Measure.pi (fun _ : {e : L.E // e ∉ T.treeEdges} => su2Haar)`.
       - `su2_wilson_axial_gauge_partition_eq`, `su2_wilson_axial_gauge_expect_eq`,
         `su2_wilson_axial_gauge_variance_eq`, and `su2_wilson_axial_gauge_reduction`:
         exact equality of partition function, physical finite-volume Wilson expectation, and
         physical finite-volume Wilson variance on `LinkConfig L` with those on the reduced
         `(|L.E| - |T|)`-link axial-gauge Wilson measure.
    3. **Concrete Physical 3-Cube (`12 → 5` Links) & 4-Hypercube (`32 → 17` Links) Realizations:**
       - General `d`-dimensional unit hypercube `hypercubeLattice d : WilsonLattice` and
         complete axial spanning tree `hypercubeAxialTree d : TreeData (hypercubeLattice d)`
         with `2^d` vertices, `d * 2^(d - 1)` links, `2^d - 1` tree links, and
         `d * 2^(d - 1) - (2^d - 1)` physical links.
       - Concrete 3-cube (`cube3Lattice`, `cube3Tree`): `8` vertices, `12` links, `6` plaquettes,
         `7` tree links → **`5` physical `SU(2)` links**, discharging `axialFix_eq_one_on_tree`,
         `su2_wilson_axial_gauge_expect_eq`, and `su2_wilson_axial_gauge_variance_eq`.
       - Concrete 4-hypercube (`hypercube4Lattice`, `hypercube4Tree`): `16` vertices, `32` links,
         `24` plaquettes, `15` tree links → **`17` physical `SU(2)` links**, discharging
         `axialFix_eq_one_on_tree`, `su2_wilson_axial_gauge_expect_eq`, and
         `su2_wilson_axial_gauge_variance_eq`.

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (Priority B, Section 6: discharges exact maximal-tree
      axial-gauge reduction on the physical `SU(2)` product Haar Wilson measure for all bounded
      measurable gauge-invariant observables and constructs concrete 3-cube (`12 → 5`) and
      4-hypercube (`32 → 17`) reduced physical link spaces).
    - Does NOT connect the reduced `SU(2)^n` product Haar measure (`su2ProductHaarReduced L T`)
      to the full non-radial `C_PI = 1/3` Poincaré inequality or Holley–Stroock perturbation
      bounds — that functional-inequality step is completed in the companion module
      `SU2ProductPoincareAndWilsonBridge`.
    - Does NOT establish uniform-in-volume infinite-volume mixing, multiscale RG contraction,
      or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import MathIR.YM.WilsonWeakCouplingChessboardDischargeBridge

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
open MathIR.YM.WilsonChessboardLargeField
open MathIR.YM.WilsonWeakCouplingChessboardDischarge

namespace MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincare

-- ============================================================================
-- Section 1: Exact Left/Right Gauge-Transformation Invariance of `su2ProductHaar L`
-- ============================================================================

section GaugeInvarianceProductHaar

/-- Two-sided translation `U ↦ a * U * b⁻¹` preserves the normalized `SU(2)` Haar
    probability measure `su2Haar`. -/
theorem measurePreserving_mul_left_mul_right_su2Haar (a b : SU2Mat) :
    MeasurePreserving (fun U : SU2Mat => a * U * b⁻¹) su2Haar su2Haar := by
  have hL : MeasurePreserving (fun U : SU2Mat => a * U) su2Haar su2Haar :=
    ⟨(continuous_const_mul a).measurable, isMulLeftInvariant_su2Haar.map_mul_left_eq_self a⟩
  have hR : MeasurePreserving (fun U : SU2Mat => U * b⁻¹) su2Haar su2Haar :=
    ⟨(continuous_mul_const b⁻¹).measurable, isMulRightInvariant_su2Haar.map_mul_right_eq_self b⁻¹⟩
  exact hR.comp hL

/-- Coordinatewise two-sided translation preserves any finite product of `su2Haar`. -/
theorem measurePreserving_shift_su2ProductHaar {ι : Type*} [Fintype ι] (a b : ι → SU2Mat) :
    MeasurePreserving (fun U : ι → SU2Mat => fun i => a i * U i * (b i)⁻¹)
      (Measure.pi fun _ : ι => su2Haar) (Measure.pi fun _ : ι => su2Haar) :=
  MeasureTheory.measurePreserving_pi (fun _ : ι => su2Haar) (fun _ : ι => su2Haar)
    (fun i => measurePreserving_mul_left_mul_right_su2Haar (a i) (b i))

/-- **Exact Measure-Preserving Local Gauge Transformation on `LinkConfig L`:**
    For EVERY finite lattice `L` and EVERY local gauge transformation `g : L.V → SU2Mat`,
    `gaugeTransform g` preserves `su2ProductHaar L`. -/
theorem measurePreserving_gaugeTransform (L : WilsonLattice) (g : L.V → SU2Mat) :
    MeasurePreserving (gaugeTransform g) (su2ProductHaar L) (su2ProductHaar L) :=
  measurePreserving_shift_su2ProductHaar (fun e : L.E => g (L.src e)) (fun e : L.E => g (L.dst e))

/-- **Exact Left/Right Gauge-Transformation Invariance of `su2ProductHaar L`:**
    For EVERY local gauge transformation `g : L.V → SU2Mat`,
    `Measure.map (gaugeTransform g) (su2ProductHaar L) = su2ProductHaar L`. -/
theorem map_gaugeTransform_su2ProductHaar (L : WilsonLattice) (g : L.V → SU2Mat) :
    Measure.map (gaugeTransform g) (su2ProductHaar L) = su2ProductHaar L :=
  (measurePreserving_gaugeTransform L g).map_eq

end GaugeInvarianceProductHaar

-- ============================================================================
-- Section 2: Rooted Spanning Tree Data, Axial-Gauge Fixing & Exact Integral Reduction
-- ============================================================================

section MaximalTreeAxialGaugeReduction

/-- Rooted spanning tree structure on a finite-volume oriented lattice `L : WilsonLattice`:
    a subset of tree links `treeEdges : Finset L.E`, a root vertex `root : L.V`, a vertex
    depth function `depth : L.V → ℕ` strictly increasing along every tree link, and a
    parent-edge map assigning to each vertex its unique incoming tree link (and `none` at
    `root`). -/
structure TreeData (L : WilsonLattice) where
  treeEdges : Finset L.E
  root : L.V
  depth : L.V → ℕ
  parentEdge : L.V → Option { e : L.E // e ∈ treeEdges }
  parentEdge_spec : ∀ (v : L.V) (e : { e : L.E // e ∈ treeEdges }),
    parentEdge v = some e ↔ L.dst e.1 = v
  depth_lt : ∀ (e : { e : L.E // e ∈ treeEdges }), depth (L.src e.1) < depth (L.dst e.1)
  parentEdge_root : parentEdge root = none

/-- Unique tree holonomy from the root `T.root` to vertex `v : L.V`, defined by
    well-founded recursion on `T.depth` using ONLY the tree-link variables `U_T`. -/
noncomputable def treeHolonomyOnTree {L : WilsonLattice} (T : TreeData L)
    (U_T : { e : L.E // e ∈ T.treeEdges } → SU2Mat) : L.V → SU2Mat :=
  WellFounded.fix (InvImage.wf T.depth Nat.lt_wfRel.wf) fun v rec =>
    match h : T.parentEdge v with
    | none => 1
    | some e =>
      have hdst : L.dst e.1 = v := (T.parentEdge_spec v e).mp h
      have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
      rec (L.src e.1) hlt * U_T e

/-- Tree holonomy `treeHolonomy T U v : SU2Mat` evaluated on a full link configuration `U`. -/
noncomputable def treeHolonomy {L : WilsonLattice} (T : TreeData L) (U : LinkConfig L) :
    L.V → SU2Mat :=
  treeHolonomyOnTree T (fun e => U e.1)

/-- At the root vertex `T.root`, the tree holonomy is the identity `1 : SU2Mat`. -/
theorem treeHolonomyOnTree_root {L : WilsonLattice} (T : TreeData L)
    (U_T : { e : L.E // e ∈ T.treeEdges } → SU2Mat) :
    treeHolonomyOnTree T U_T T.root = 1 := by
  unfold treeHolonomyOnTree
  rw [WellFounded.fix_eq]
  split
  · rfl
  · next e h => rw [T.parentEdge_root] at h; cases h

/-- Along every tree link `e ∈ T.treeEdges`, the tree holonomy satisfies
    `treeHolonomyOnTree T U_T (L.src e) * U_T e = treeHolonomyOnTree T U_T (L.dst e)`. -/
theorem treeHolonomyOnTree_dst_eq {L : WilsonLattice} (T : TreeData L)
    (U_T : { e : L.E // e ∈ T.treeEdges } → SU2Mat) (e : { e : L.E // e ∈ T.treeEdges }) :
    treeHolonomyOnTree T U_T (L.src e.1) * U_T e = treeHolonomyOnTree T U_T (L.dst e.1) := by
  conv_rhs => unfold treeHolonomyOnTree; rw [WellFounded.fix_eq]
  have hpe : T.parentEdge (L.dst e.1) = some e := (T.parentEdge_spec (L.dst e.1) e).mpr rfl
  split
  · next h => rw [hpe] at h; cases h
  · next e' h =>
    rw [hpe] at h
    injection h with heq
    subst heq
    rfl

/-- Along every tree link `e ∈ T.treeEdges`,
    `treeHolonomy T U (L.src e) * U e = treeHolonomy T U (L.dst e)`. -/
theorem treeHolonomy_dst_eq {L : WilsonLattice} (T : TreeData L) (U : LinkConfig L)
    {e : L.E} (he : e ∈ T.treeEdges) :
    treeHolonomy T U (L.src e) * U e = treeHolonomy T U (L.dst e) :=
  treeHolonomyOnTree_dst_eq T (fun e' => U e'.1) ⟨e, he⟩

/-- Axial-gauge fixing map: applies the tree-holonomy local gauge transformation
    `treeHolonomy T U` to `U`. -/
noncomputable def axialFix {L : WilsonLattice} (T : TreeData L) (U : LinkConfig L) :
    LinkConfig L :=
  gaugeTransform (treeHolonomy T U) U

/-- **Exact Tree-Link Elimination (`axialFix_eq_one_on_tree`):**
    For every tree link `e ∈ T.treeEdges`, `axialFix T U e = 1`. -/
theorem axialFix_eq_one_on_tree {L : WilsonLattice} (T : TreeData L) (U : LinkConfig L)
    {e : L.E} (he : e ∈ T.treeEdges) :
    axialFix T U e = 1 := by
  unfold axialFix gaugeTransform
  rw [treeHolonomy_dst_eq T U he, mul_inv_cancel]

/-- **Exact Wilson Action Invariance Under Axial-Gauge Fixing (`wilsonAction_axialFix`):**
    `wilsonAction L β (axialFix T U) = wilsonAction L β U`. -/
theorem wilsonAction_axialFix (L : WilsonLattice) (T : TreeData L) (β : ℝ) (U : LinkConfig L) :
    wilsonAction L β (axialFix T U) = wilsonAction L β U :=
  wilsonAction_gauge_invariant L β (treeHolonomy T U) U

/-- Reduced physical link configuration space: `SU(2)` variables on the `|L.E| - |T|`
    off-tree links `{ e : L.E // e ∉ T.treeEdges }` only. -/
abbrev PhysLinkConfig (L : WilsonLattice) (T : TreeData L) :=
  { e : L.E // e ∉ T.treeEdges } → SU2Mat

/-- Reduced product Haar probability measure on ONLY the `|L.E| - |T|` physical off-tree links. -/
noncomputable def su2ProductHaarReduced (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) :
    Measure (PhysLinkConfig L T) :=
  Measure.pi (fun _ : { e : L.E // e ∉ T.treeEdges } => su2Haar)

instance isProbabilityMeasure_su2ProductHaarReduced (L : WilsonLattice) [DecidableEq L.E]
    (T : TreeData L) :
    IsProbabilityMeasure (su2ProductHaarReduced L T) := by
  unfold su2ProductHaarReduced
  infer_instance

/-- Combine tree-link variables `U_T` and physical off-tree variables `U_phys` into a full
    `LinkConfig L`. -/
def combineTreePhys {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (U_T : { e : L.E // e ∈ T.treeEdges } → SU2Mat)
    (U_phys : PhysLinkConfig L T) : LinkConfig L :=
  fun e => if h : e ∈ T.treeEdges then U_T ⟨e, h⟩ else U_phys ⟨e, h⟩

/-- Extend a physical off-tree link configuration `U_phys` to a full `LinkConfig L` by setting
    every tree link `e ∈ T.treeEdges` to `1 : SU2Mat`. -/
def extendByOne {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (U_phys : PhysLinkConfig L T) : LinkConfig L :=
  combineTreePhys T (fun _ => 1) U_phys

lemma extendByOne_eq_one_on_tree {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (U_phys : PhysLinkConfig L T) {e : L.E} (he : e ∈ T.treeEdges) :
    extendByOne T U_phys e = 1 := by
  simp [extendByOne, combineTreePhys, he]

lemma extendByOne_eq_phys_off_tree {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (U_phys : PhysLinkConfig L T) {e : L.E} (he : e ∉ T.treeEdges) :
    extendByOne T U_phys e = U_phys ⟨e, he⟩ := by
  simp [extendByOne, combineTreePhys, he]

lemma measurable_extendByOne {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L) :
    Measurable (extendByOne T) := by
  rw [measurable_pi_iff]
  intro e
  by_cases h : e ∈ T.treeEdges
  · simp only [extendByOne, combineTreePhys, h, ↓reduceDIte]
    exact measurable_const
  · simp only [extendByOne, combineTreePhys, h, ↓reduceDIte]
    exact measurable_pi_apply (⟨e, h⟩ : { e : L.E // e ∉ T.treeEdges })

/-- The axial coordinates are the off-tree links in the tree-fixed configuration. -/
noncomputable def axialCoordinates {L : WilsonLattice} (T : TreeData L) (U : LinkConfig L) :
    PhysLinkConfig L T :=
  fun e => axialFix T U e.1

private theorem treeHolonomy_eq_one_of_no_parent {L : WilsonLattice} (T : TreeData L)
    (U : LinkConfig L) {v : L.V} (hv : T.parentEdge v = none) : treeHolonomy T U v = 1 := by
  unfold treeHolonomy treeHolonomyOnTree
  rw [WellFounded.fix_eq]
  split
  · rfl
  · next e he => rw [hv] at he; cases he

theorem measurable_axialCoordinates {L : WilsonLattice} (T : TreeData L) :
    Measurable (axialCoordinates T) := by
  have hhol (v : L.V) : Measurable (fun U : LinkConfig L => treeHolonomy T U v) := by
    induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
    | h v ih =>
      cases hpe : T.parentEdge v with
      | none =>
        simpa only [treeHolonomy_eq_one_of_no_parent T _ hpe] using
          (measurable_const : Measurable (fun _ : LinkConfig L => (1 : SU2Mat)))
      | some e =>
        have hdst := (T.parentEdge_spec v e).mp hpe
        have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
        have heq : (fun U : LinkConfig L => treeHolonomy T U v) =
            fun U => treeHolonomy T U (L.src e.1) * U e.1 := by
          funext U
          exact (congrArg (treeHolonomy T U) hdst).symm.trans (treeHolonomy_dst_eq T U e.2).symm
        rw [heq]
        exact (ih (L.src e.1) hlt).mul (measurable_pi_apply e.1)
  rw [measurable_pi_iff]
  intro e
  exact ((hhol (L.src e.1)).mul (measurable_pi_apply e.1)).mul ((hhol (L.dst e.1)).inv)

private theorem extendByOne_axialCoordinates {L : WilsonLattice} [DecidableEq L.E]
    (T : TreeData L) (U : LinkConfig L) : extendByOne T (axialCoordinates T U) = axialFix T U := by
  funext e
  by_cases h : e ∈ T.treeEdges
  · rw [extendByOne_eq_one_on_tree T _ h, axialFix_eq_one_on_tree T U h]
  · exact extendByOne_eq_phys_off_tree T _ h

/-- Extending an off-tree configuration by identity links leaves its axial coordinates unchanged. -/
theorem axialCoordinates_extendByOne {L : WilsonLattice} [DecidableEq L.E]
    (T : TreeData L) (X : PhysLinkConfig L T) : axialCoordinates T (extendByOne T X) = X := by
  have hhol (v : L.V) : treeHolonomy T (extendByOne T X) v = 1 := by
    induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
    | h v ih =>
      cases hpe : T.parentEdge v with
      | none => exact treeHolonomy_eq_one_of_no_parent T _ hpe
      | some e =>
        have hdst := (T.parentEdge_spec v e).mp hpe
        have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
        rw [← hdst, ← treeHolonomy_dst_eq T _ e.2, ih _ hlt, extendByOne_eq_one_on_tree T X e.2,
          one_mul]
  funext e
  simp [axialCoordinates, axialFix, gaugeTransform, hhol, extendByOne_eq_phys_off_tree T X e.2]

private theorem treeHolonomy_gaugeTransform {L : WilsonLattice} (T : TreeData L)
    (hroot : ∀ v, T.parentEdge v = none → v = T.root) (g : L.V → SU2Mat)
    (U : LinkConfig L) (v : L.V) :
    treeHolonomy T (gaugeTransform g U) v = g T.root * treeHolonomy T U v * (g v)⁻¹ := by
  induction v using (InvImage.wf T.depth Nat.lt_wfRel.wf).induction with
  | h v ih =>
    cases hpe : T.parentEdge v with
    | none =>
      rw [treeHolonomy_eq_one_of_no_parent T _ hpe, treeHolonomy_eq_one_of_no_parent T U hpe,
        hroot v hpe, mul_one, mul_inv_cancel]
    | some e =>
      have hdst := (T.parentEdge_spec v e).mp hpe
      have hlt : T.depth (L.src e.1) < T.depth v := hdst ▸ T.depth_lt e
      rw [← hdst, ← treeHolonomy_dst_eq T (gaugeTransform g U) e.2,
        ← treeHolonomy_dst_eq T U e.2, ih _ hlt]
      simp [gaugeTransform, mul_assoc]

/-- A local gauge transformation becomes simultaneous conjugation by its value at the root. -/
theorem axialCoordinates_gaugeTransform {L : WilsonLattice} (T : TreeData L)
    (hroot : ∀ v, T.parentEdge v = none → v = T.root) (g : L.V → SU2Mat)
    (U : LinkConfig L) (e : {e : L.E // e ∉ T.treeEdges}) :
    axialCoordinates T (gaugeTransform g U) e = g T.root * axialCoordinates T U e * (g T.root)⁻¹ := by
  simp only [axialCoordinates, axialFix, gaugeTransform]
  simp [treeHolonomy_gaugeTransform T hroot, mul_inv_rev, mul_assoc]

/-- Two full configurations lie in the same local gauge orbit exactly when their off-tree
coordinates differ by a single simultaneous conjugation. The unique-root condition excludes
disconnected forests, whose distinct components can carry independent residual gauges. -/
theorem gauge_orbit_iff_axialCoordinates_conj {L : WilsonLattice}
    (T : TreeData L) (hroot : ∀ v, T.parentEdge v = none → v = T.root) (U V : LinkConfig L) :
    (∃ g : L.V → SU2Mat, gaugeTransform g U = V) ↔
      ∃ k : SU2Mat, ∀ e, axialCoordinates T V e = k * axialCoordinates T U e * k⁻¹ := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g T.root, axialCoordinates_gaugeTransform T hroot g U⟩
  · rintro ⟨k, hk⟩
    have hfixed : gaugeTransform (fun _ => k) (axialFix T U) = axialFix T V := by
      funext e
      by_cases h : e ∈ T.treeEdges
      · simp [gaugeTransform, axialFix_eq_one_on_tree T U h, axialFix_eq_one_on_tree T V h]
      · exact (hk ⟨e, h⟩).symm
    refine ⟨fun v => (treeHolonomy T V v)⁻¹ * (k * treeHolonomy T U v), ?_⟩
    rw [gaugeTransform_mul, gaugeTransform_mul, ← axialFix, hfixed, axialFix, ← gaugeTransform_mul]
    simpa only [inv_mul_cancel] using gaugeTransform_one V

/-- Every gauge-invariant observable factors through the axial coordinates, with the function on
the slice obtained by extending the omitted tree links by identity. -/
theorem gauge_invariant_factor_axialCoordinates {L : WilsonLattice} [DecidableEq L.E]
    (T : TreeData L) {α : Type*} (F : LinkConfig L → α)
    (hF : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U) (U : LinkConfig L) :
    F (extendByOne T (axialCoordinates T U)) = F U := by
  rw [extendByOne_axialCoordinates]
  exact hF (treeHolonomy T U) U

/-- A function on the axial coordinates pulls back to a local gauge-invariant observable exactly
when it is invariant under simultaneous conjugation. -/
theorem axialCoordinates_invariant_observable {L : WilsonLattice} [DecidableEq L.E]
    (T : TreeData L) (hroot : ∀ v, T.parentEdge v = none → v = T.root)
    {α : Type*} (f : PhysLinkConfig L T → α) :
    (∀ k : SU2Mat, ∀ X : PhysLinkConfig L T, f (fun e => k * X e * k⁻¹) = f X) ↔
      ∀ (g : L.V → SU2Mat) (U : LinkConfig L),
        f (axialCoordinates T (gaugeTransform g U)) = f (axialCoordinates T U) := by
  constructor
  · intro hf g U
    rw [show axialCoordinates T (gaugeTransform g U) =
      (fun e => g T.root * axialCoordinates T U e * (g T.root)⁻¹) from
        funext (axialCoordinates_gaugeTransform T hroot g U)]
    exact hf _ _
  · intro hf k X
    specialize hf (fun _ => k) (extendByOne T X)
    have hconj : axialCoordinates T (gaugeTransform (fun _ => k) (extendByOne T X)) =
        fun e => k * X e * k⁻¹ := by
      funext e
      rw [axialCoordinates_gaugeTransform T hroot, axialCoordinates_extendByOne]
    rwa [hconj, axialCoordinates_extendByOne] at hf

/-- Restriction of a local gauge-invariant observable to the axial slice is invariant under
simultaneous conjugation. Together with the axial-coordinate retraction, this makes pullback
and restriction inverse operations on the two spaces of invariant functions. -/
theorem gauge_invariant_restrict_axialCoordinates {L : WilsonLattice} [DecidableEq L.E]
    (T : TreeData L) (hroot : ∀ v, T.parentEdge v = none → v = T.root)
    {α : Type*} (F : LinkConfig L → α)
    (hF : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U)
    (k : SU2Mat) (X : PhysLinkConfig L T) :
    F (extendByOne T (fun e => k * X e * k⁻¹)) = F (extendByOne T X) := by
  apply (axialCoordinates_invariant_observable T hroot (fun X => F (extendByOne T X))).mpr
  intro g U
  rw [gauge_invariant_factor_axialCoordinates T F hF, gauge_invariant_factor_axialCoordinates T F hF,
    hF]

/-- **Exact Maximal-Tree Axial-Gauge Integral Reduction (`su2_product_haar_axial_gauge_integral_eq`):**
    For EVERY bounded measurable gauge-invariant observable `F : LinkConfig L → ℝ`,
    integrating `F` against the full `|L.E|`-link product Haar measure `su2ProductHaar L`
    equals integrating `F ∘ extendByOne T` against the reduced `(|L.E| - |T|)`-link
    product Haar measure `su2ProductHaarReduced L T`. -/
theorem su2_product_haar_axial_gauge_integral_eq
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L)
    (F : LinkConfig L → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig L, |F U| ≤ C)
    (hF_inv : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U) :
    ∫ U, F U ∂(su2ProductHaar L) =
      ∫ U_phys, F (extendByOne T U_phys) ∂(su2ProductHaarReduced L T) := by
  rcases hF_bd with ⟨C, hC⟩
  let μT : Measure ({ e : L.E // e ∈ T.treeEdges } → SU2Mat) := Measure.pi (fun _ => su2Haar)
  let μC : Measure (PhysLinkConfig L T) := su2ProductHaarReduced L T
  haveI : IsProbabilityMeasure μT := by unfold μT; infer_instance
  haveI : IsProbabilityMeasure μC := by unfold μC; infer_instance
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L.E => SU2Mat) (fun e => e ∈ T.treeEdges)
  have hmp_split : MeasurePreserving eSplit (su2ProductHaar L) (μT.prod μC) := by
    dsimp only [μT, μC, su2ProductHaar, su2ProductHaarReduced]
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : L.E => su2Haar) (fun e => e ∈ T.treeEdges)
  have hmp_symm : MeasurePreserving eSplit.symm (μT.prod μC) (su2ProductHaar L) :=
    hmp_split.symm
  have hsymm_eq : ∀ p : ({ e : L.E // e ∈ T.treeEdges } → SU2Mat) × PhysLinkConfig L T,
      eSplit.symm p = combineTreePhys T p.1 p.2 := by
    intro p
    funext e
    by_cases h : e ∈ T.treeEdges <;> simp [eSplit, combineTreePhys, h]
  have hstep1 :
      ∫ U, F U ∂(su2ProductHaar L) =
        ∫ p, F (combineTreePhys T p.1 p.2) ∂(μT.prod μC) := by
    conv_lhs => rw [← hmp_symm.map_eq]
    rw [integral_map hmp_symm.measurable.aemeasurable hF_meas.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hsymm_eq p]
  have hcomb_meas : Measurable (fun p : ({ e : L.E // e ∈ T.treeEdges } → SU2Mat) ×
      PhysLinkConfig L T => combineTreePhys T p.1 p.2) := by
    have heq : (fun p : ({ e : L.E // e ∈ T.treeEdges } → SU2Mat) × PhysLinkConfig L T =>
        combineTreePhys T p.1 p.2) = eSplit.symm := funext (fun p => (hsymm_eq p).symm)
    rw [heq]
    exact eSplit.symm.measurable
  have hint_prod : Integrable (fun p => F (combineTreePhys T p.1 p.2)) (μT.prod μC) := by
    refine Integrable.of_bound (hF_meas.comp hcomb_meas).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => ?_)
    simpa [Real.norm_eq_abs] using hC (combineTreePhys T p.1 p.2)
  rw [hstep1, integral_prod _ hint_prod]
  have hinner : ∀ U_T : { e : L.E // e ∈ T.treeEdges } → SU2Mat,
      (∫ U_C, F (combineTreePhys T U_T U_C) ∂μC) =
        ∫ U_phys, F (extendByOne T U_phys) ∂μC := by
    intro U_T
    let g : L.V → SU2Mat := treeHolonomyOnTree T U_T
    let shift : PhysLinkConfig L T → PhysLinkConfig L T :=
      fun U_C e => g (L.src e.1) * U_C e * (g (L.dst e.1))⁻¹
    have hmp_shift : MeasurePreserving shift μC μC :=
      measurePreserving_shift_su2ProductHaar
        (fun e : { e : L.E // e ∉ T.treeEdges } => g (L.src e.1))
        (fun e : { e : L.E // e ∉ T.treeEdges } => g (L.dst e.1))
    have hfun : ∀ U_C : PhysLinkConfig L T,
        F (combineTreePhys T U_T U_C) = F (extendByOne T (shift U_C)) := by
      intro U_C
      rw [← hF_inv g (combineTreePhys T U_T U_C)]
      congr 1
      funext e
      by_cases h : e ∈ T.treeEdges
      · simp only [gaugeTransform, combineTreePhys, extendByOne, h, ↓reduceDIte]
        rw [treeHolonomyOnTree_dst_eq T U_T ⟨e, h⟩, mul_inv_cancel]
      · simp only [gaugeTransform, combineTreePhys, extendByOne, shift, h, ↓reduceDIte]
    have hfixed_meas : Measurable (fun U_phys : PhysLinkConfig L T => F (extendByOne T U_phys)) :=
      hF_meas.comp (measurable_extendByOne T)
    calc
      ∫ U_C, F (combineTreePhys T U_T U_C) ∂μC
        = ∫ U_C, F (extendByOne T (shift U_C)) ∂μC :=
            integral_congr_ae (Filter.Eventually.of_forall hfun)
      _ = ∫ U_phys, F (extendByOne T U_phys) ∂(Measure.map shift μC) := by
            symm
            exact integral_map hmp_shift.measurable.aemeasurable hfixed_meas.aestronglyMeasurable
      _ = ∫ U_phys, F (extendByOne T U_phys) ∂μC := by
            rw [hmp_shift.map_eq]
  simp_rw [hinner]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

end MaximalTreeAxialGaugeReduction

-- ============================================================================
-- Section 3: Exact Wilson Partition Function, Expectation & Variance Reduction
-- ============================================================================

section WilsonExpectAndVarianceReduction

/-- Reduced axial-gauge Wilson partition function on the `|L.E| - |T|` physical links. -/
noncomputable def wilsonPartitionFnReduced (L : WilsonLattice) [DecidableEq L.E]
    (T : TreeData L) (β : ℝ) : ℝ :=
  ∫ U_phys, wilsonWeight L β (extendByOne T U_phys) ∂(su2ProductHaarReduced L T)

/-- Reduced axial-gauge Wilson expectation on the `|L.E| - |T|` physical links. -/
noncomputable def wilsonExpectReduced (L : WilsonLattice) [DecidableEq L.E]
    (T : TreeData L) (β : ℝ) (F : LinkConfig L → ℝ) : ℝ :=
  (∫ U_phys, F (extendByOne T U_phys) * wilsonWeight L β (extendByOne T U_phys)
    ∂(su2ProductHaarReduced L T)) / wilsonPartitionFnReduced L T β

/-- Physical finite-volume `SU(2)` Wilson variance `Var_{β, L}(F) = E[(F - E[F])²]`. -/
noncomputable def wilsonVariance (L : WilsonLattice) [MeasurableSpace (LinkConfig L)]
    (ν : Measure (LinkConfig L)) (β : ℝ) (F : LinkConfig L → ℝ) : ℝ :=
  wilsonExpect L ν β (fun U => (F U - wilsonExpect L ν β F) ^ 2)

/-- Reduced axial-gauge Wilson variance on the `|L.E| - |T|` physical links. -/
noncomputable def wilsonVarianceReduced (L : WilsonLattice) [DecidableEq L.E]
    (T : TreeData L) (β : ℝ) (F : LinkConfig L → ℝ) : ℝ :=
  wilsonExpectReduced L T β (fun U => (F U - wilsonExpectReduced L T β F) ^ 2)

lemma wilsonWeight_gauge_invariant (L : WilsonLattice) (β : ℝ)
    (g : L.V → SU2Mat) (U : LinkConfig L) :
    wilsonWeight L β (gaugeTransform g U) = wilsonWeight L β U := by
  unfold wilsonWeight
  rw [wilsonAction_gauge_invariant]

lemma abs_wilsonWeight_le (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) :
    |wilsonWeight L β U| ≤ Real.exp (|β| * (Fintype.card L.P : ℝ)) := by
  unfold wilsonWeight
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_wilsonAction_le L β U))

/-- **Exact Partition-Function Reduction (`su2_wilson_axial_gauge_partition_eq`):**
    `wilsonPartitionFn L (su2ProductHaar L) β = wilsonPartitionFnReduced L T β`. -/
theorem su2_wilson_axial_gauge_partition_eq
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ) :
    wilsonPartitionFn L (su2ProductHaar L) β = wilsonPartitionFnReduced L T β :=
  su2_product_haar_axial_gauge_integral_eq L T (wilsonWeight L β)
    (continuous_wilsonWeight L β).measurable
    ⟨Real.exp (|β| * (Fintype.card L.P : ℝ)), abs_wilsonWeight_le L β⟩
    (wilsonWeight_gauge_invariant L β)

/-- **Exact Wilson Expectation Reduction (`su2_wilson_axial_gauge_expect_eq`):**
    For EVERY bounded measurable gauge-invariant observable `F : LinkConfig L → ℝ`,
    `wilsonExpect L (su2ProductHaar L) β F = wilsonExpectReduced L T β F`. -/
theorem su2_wilson_axial_gauge_expect_eq
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    (F : LinkConfig L → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig L, |F U| ≤ C)
    (hF_inv : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U) :
    wilsonExpect L (su2ProductHaar L) β F = wilsonExpectReduced L T β F := by
  rcases hF_bd with ⟨C, hC⟩
  unfold wilsonExpect wilsonExpectReduced
  rw [su2_wilson_axial_gauge_partition_eq L T β]
  congr 1
  refine su2_product_haar_axial_gauge_integral_eq L T
    (fun U => F U * wilsonWeight L β U)
    (hF_meas.mul (continuous_wilsonWeight L β).measurable)
    ⟨C * Real.exp (|β| * (Fintype.card L.P : ℝ)), fun U => ?_⟩
    (fun g U => by rw [hF_inv g U, wilsonWeight_gauge_invariant L β g U])
  rw [abs_mul]
  exact mul_le_mul (hC U) (abs_wilsonWeight_le L β U) (abs_nonneg _)
    (le_trans (abs_nonneg (F U)) (hC U))

/-- A bounded measurable simultaneous-conjugation invariant of axial coordinates is an actual
finite-volume Wilson observable. Its native expectation is the corresponding off-tree integral
with the same Wilson weight and partition function. -/
theorem su2_wilson_axial_conjugacy_expect_eq
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L)
    (hroot : ∀ v, T.parentEdge v = none → v = T.root) (β : ℝ)
    (f : PhysLinkConfig L T → ℝ) (hf_meas : Measurable f)
    (hf_bd : ∃ C : ℝ, ∀ X, |f X| ≤ C)
    (hf_inv : ∀ k : SU2Mat, ∀ X : PhysLinkConfig L T, f (fun e => k * X e * k⁻¹) = f X) :
    wilsonExpect L (su2ProductHaar L) β (fun U => f (axialCoordinates T U)) =
      (∫ X, f X * wilsonWeight L β (extendByOne T X) ∂(su2ProductHaarReduced L T)) /
        wilsonPartitionFnReduced L T β := by
  rw [su2_wilson_axial_gauge_expect_eq L T β (fun U => f (axialCoordinates T U))
    (hf_meas.comp (measurable_axialCoordinates T))
    (by obtain ⟨C, hC⟩ := hf_bd; exact ⟨C, fun U => hC (axialCoordinates T U)⟩)
    ((axialCoordinates_invariant_observable T hroot f).mp hf_inv)]
  simp only [wilsonExpectReduced, axialCoordinates_extendByOne]

/-- **Exact Wilson Variance Reduction (`su2_wilson_axial_gauge_variance_eq`):**
    For EVERY bounded measurable gauge-invariant observable `F : LinkConfig L → ℝ`,
    `wilsonVariance L (su2ProductHaar L) β F = wilsonVarianceReduced L T β F`. -/
theorem su2_wilson_axial_gauge_variance_eq
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    (F : LinkConfig L → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig L, |F U| ≤ C)
    (hF_inv : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U) :
    wilsonVariance L (su2ProductHaar L) β F = wilsonVarianceReduced L T β F := by
  have hexp := su2_wilson_axial_gauge_expect_eq L T β F hF_meas hF_bd hF_inv
  rcases hF_bd with ⟨C, hC⟩
  unfold wilsonVariance wilsonVarianceReduced
  rw [hexp]
  set μ := wilsonExpectReduced L T β F
  refine su2_wilson_axial_gauge_expect_eq L T β (fun U => (F U - μ) ^ 2)
    ((hF_meas.sub measurable_const).pow_const 2)
    ⟨(C + |μ|) ^ 2, fun U => ?_⟩
    (fun g U => by rw [hF_inv g U])
  rw [abs_of_nonneg (sq_nonneg _)]
  have hsub : |F U - μ| ≤ C + |μ| :=
    le_trans (abs_sub (F U) μ) (add_le_add (hC U) le_rfl)
  rw [← sq_abs (F U - μ)]
  exact pow_le_pow_left₀ (abs_nonneg _) hsub 2

/-- **Headline Maximal-Tree Axial-Gauge Reduction Theorem (`su2_wilson_axial_gauge_reduction`):**
    Combines exact partition-function, expectation, and variance reduction on `su2ProductHaar L`
    to the reduced `(|L.E| - |T|)`-link axial-gauge Wilson measure. -/
theorem su2_wilson_axial_gauge_reduction
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    (F : LinkConfig L → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig L, |F U| ≤ C)
    (hF_inv : ∀ (g : L.V → SU2Mat) (U : LinkConfig L), F (gaugeTransform g U) = F U) :
    wilsonPartitionFn L (su2ProductHaar L) β = wilsonPartitionFnReduced L T β ∧
    wilsonExpect L (su2ProductHaar L) β F = wilsonExpectReduced L T β F ∧
    wilsonVariance L (su2ProductHaar L) β F = wilsonVarianceReduced L T β F :=
  ⟨su2_wilson_axial_gauge_partition_eq L T β,
   su2_wilson_axial_gauge_expect_eq L T β F hF_meas hF_bd hF_inv,
   su2_wilson_axial_gauge_variance_eq L T β F hF_meas hF_bd hF_inv⟩

end WilsonExpectAndVarianceReduction

-- ============================================================================
-- Section 4: Concrete Physical Hypercube Lattices: 3-Cube (12 → 5) & 4-Hypercube (32 → 17)
-- ============================================================================

section HypercubeAxialRealizations

/-- Vertices of the `d`-dimensional unit hypercube `{0, 1}^d`. -/
abbrev HypercubeV (d : ℕ) := Fin d → Bool

/-- Oriented edges of the `d`-dimensional unit hypercube: pairs `(x, μ)` with `x μ = false`,
    oriented from `x` to `Function.update x μ true`. -/
abbrev HypercubeE (d : ℕ) := { p : HypercubeV d × Fin d // p.1 p.2 = false }

/-- Oriented plaquettes of the `d`-dimensional unit hypercube: triples `(x, μ, ν)` with
    `μ < ν` and `x μ = false`, `x ν = false`. -/
abbrev HypercubeP (d : ℕ) :=
  { p : HypercubeV d × Fin d × Fin d // p.2.1 < p.2.2 ∧ p.1 p.2.1 = false ∧ p.1 p.2.2 = false }

/-- Source vertex of a hypercube link `(x, μ)`. -/
def hypercubeSrc {d : ℕ} (e : HypercubeE d) : HypercubeV d := e.1.1

/-- Destination vertex of a hypercube link `(x, μ)`: flips coordinate `μ` from `false` to `true`. -/
def hypercubeDst {d : ℕ} (e : HypercubeE d) : HypercubeV d :=
  Function.update e.1.1 e.1.2 true

/-- Elementary 4-link plaquette on the `d`-dimensional unit hypercube. -/
def hypercubePlaq {d : ℕ} (p : HypercubeP d) :
    Plaquette (HypercubeV d) (HypercubeE d) hypercubeSrc hypercubeDst :=
  let x := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  have hμν : μ ≠ ν := ne_of_lt p.2.1
  have hxμ : x μ = false := p.2.2.1
  have hxν : x ν = false := p.2.2.2
  let e₁ : HypercubeE d := ⟨(x, μ), hxμ⟩
  let e₂ : HypercubeE d := ⟨(Function.update x μ true, ν), by simp [Function.update_of_ne hμν.symm, hxν]⟩
  let e₃ : HypercubeE d := ⟨(Function.update x ν true, μ), by simp [Function.update_of_ne hμν, hxμ]⟩
  let e₄ : HypercubeE d := ⟨(x, ν), hxν⟩
  { e₁ := ⟨e₁, true⟩
    e₂ := ⟨e₂, true⟩
    e₃ := ⟨e₃, false⟩
    e₄ := ⟨e₄, false⟩
    join₁₂ := rfl
    join₂₃ := by
      simp only [oDst, oSrc, ↓reduceIte, Bool.false_eq_true, hypercubeDst, e₂, e₃]
      exact Function.update_comm hμν true true x
    join₃₄ := rfl
    join₄₁ := rfl }

/-- Explicit finite-volume `WilsonLattice` for the `d`-dimensional unit hypercube `Q_d`. -/
def hypercubeLattice (d : ℕ) : WilsonLattice where
  V := HypercubeV d
  E := HypercubeE d
  P := HypercubeP d
  src := hypercubeSrc
  dst := hypercubeDst
  plaq := hypercubePlaq

instance (d : ℕ) : DecidableEq (hypercubeLattice d).V :=
  inferInstanceAs (DecidableEq (HypercubeV d))

instance (d : ℕ) : DecidableEq (hypercubeLattice d).E :=
  inferInstanceAs (DecidableEq (HypercubeE d))

/-- Hamming weight (number of `true` coordinates) of a hypercube vertex `x : Fin d → Bool`. -/
def hammingWeight {d : ℕ} (x : HypercubeV d) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => x i = true)).card

lemma hammingWeight_update_true {d : ℕ} (x : HypercubeV d) (μ : Fin d) (hx : x μ = false) :
    hammingWeight (Function.update x μ true) = hammingWeight x + 1 := by
  unfold hammingWeight
  have hset : Finset.univ.filter (fun i : Fin d => Function.update x μ true i = true) =
      insert μ (Finset.univ.filter (fun i : Fin d => x i = true)) := by
    ext i
    by_cases hi : i = μ
    · subst hi
      simp [Function.update_self]
    · simp [hi]
  have hnotmem : μ ∉ Finset.univ.filter (fun i : Fin d => x i = true) := by
    simp [hx]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Complete axial spanning tree edge predicate on `Q_d`: an edge `(x, μ)` is in the axial
    spanning tree iff all coordinates strictly above `μ` vanish (`∀ j > μ, x j = false`). -/
def isAxialTreeEdge {d : ℕ} (e : HypercubeE d) : Prop :=
  ∀ j : Fin d, e.1.2 < j → e.1.1 j = false

instance decidable_isAxialTreeEdge {d : ℕ} : DecidablePred (@isAxialTreeEdge d) := by
  intro e
  unfold isAxialTreeEdge
  infer_instance

/-- The `Finset` of axial spanning-tree links on the `d`-dimensional unit hypercube. -/
def hypercubeAxialTreeEdges (d : ℕ) : Finset (HypercubeE d) :=
  Finset.univ.filter isAxialTreeEdge

/-- Parent tree edge of a hypercube vertex `v`: `none` at the origin `0`, and at `v ≠ 0`
    the unique axial tree edge flipping the largest `true` coordinate `μ` of `v`. -/
def hypercubeParentEdge {d : ℕ} (v : HypercubeV d) :
    Option { e : HypercubeE d // e ∈ hypercubeAxialTreeEdges d } :=
  let S := Finset.univ.filter (fun j : Fin d => v j = true)
  if h : S.Nonempty then
    let μ := S.max' h
    have hvμ : v μ = true := (Finset.mem_filter.mp (S.max'_mem h)).2
    let x := Function.update v μ false
    have hxμ : x μ = false := Function.update_self μ false v
    let e : HypercubeE d := ⟨(x, μ), hxμ⟩
    have he_tree : e ∈ hypercubeAxialTreeEdges d := by
      rw [hypercubeAxialTreeEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hjne : j ≠ μ := ne_of_gt hj
      dsimp only [e, x]
      rw [Function.update_of_ne hjne]
      cases hvj : v j
      · rfl
      · exfalso
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
        exact not_lt_of_ge (S.le_max' j hmem) hj
    some ⟨e, he_tree⟩
  else
    none

/-- **Complete Axial Spanning Tree `TreeData (hypercubeLattice d)` for Every Dimension `d : ℕ`:** -/
def hypercubeAxialTree (d : ℕ) : TreeData (hypercubeLattice d) where
  treeEdges := hypercubeAxialTreeEdges d
  root := fun _ => false
  depth := hammingWeight
  parentEdge := hypercubeParentEdge
  parentEdge_spec := by
    intro v e
    constructor
    · intro h
      dsimp only [hypercubeParentEdge] at h
      split_ifs at h with hne
      · injection h with heq
        subst heq
        funext i
        dsimp only [hypercubeLattice, hypercubeDst]
        by_cases hi : i = (Finset.univ.filter (fun j : Fin d => v j = true)).max' hne
        · subst hi
          rw [Function.update_self]
          exact ((Finset.mem_filter.mp (Finset.max'_mem _ hne)).2).symm
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    · intro hdst
      have hv_eq : Function.update e.1.1.1 e.1.1.2 true = v := hdst
      have he_tree : ∀ j : Fin d, e.1.1.2 < j → e.1.1.1 j = false :=
        (Finset.mem_filter.mp e.2).2
      let S := Finset.univ.filter (fun j : Fin d => v j = true)
      have hμ_mem : e.1.1.2 ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hv_eq, Function.update_self]
      have hne : S.Nonempty := ⟨e.1.1.2, hμ_mem⟩
      have hmax : S.max' hne = e.1.1.2 := by
        refine le_antisymm ?_ (S.le_max' e.1.1.2 hμ_mem)
        refine Finset.max'_le S hne e.1.1.2 fun j hj => ?_
        by_contra hlt
        have hgt : e.1.1.2 < j := lt_of_not_ge hlt
        have hvj : v j = true := (Finset.mem_filter.mp hj).2
        have hxj : e.1.1.1 j = false := he_tree j hgt
        rw [← hv_eq, Function.update_of_ne (ne_of_gt hgt), hxj] at hvj
        cases hvj
      dsimp only [hypercubeParentEdge]
      rw [dif_pos hne]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · funext i
        dsimp only
        rw [hmax]
        by_cases hi : i = e.1.1.2
        · subst hi
          rw [Function.update_self]
          exact e.1.2.symm
        · rw [Function.update_of_ne hi, ← hv_eq, Function.update_of_ne hi]
      · exact hmax
  depth_lt := by
    intro e
    dsimp only [hypercubeLattice, hypercubeSrc, hypercubeDst]
    rw [hammingWeight_update_true e.1.1.1 e.1.1.2 e.1.2]
    exact Nat.lt_succ_self _
  parentEdge_root := by
    dsimp only [hypercubeParentEdge]
    have hempty : ¬ (Finset.univ.filter (fun j : Fin d => (fun _ : Fin d => false) j = true)).Nonempty := by
      simp
    exact dif_neg hempty

/-- The origin is the only root of the hypercube axial tree. -/
theorem hypercubeAxialTree_unique_root (d : ℕ) (v : (hypercubeLattice d).V)
    (hv : (hypercubeAxialTree d).parentEdge v = none) : v = (hypercubeAxialTree d).root := by
  change hypercubeParentEdge v = none at hv
  dsimp [hypercubeParentEdge] at hv
  split_ifs at hv with hnonempty
  funext j
  change v j = false
  cases hj : v j
  · rfl
  · exact (hnonempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩).elim

/-- Complete gauge-orbit classification for the physical unit hypercube in every dimension,
including the four-dimensional Wilson block with seventeen simultaneous-conjugation variables. -/
theorem hypercube_gauge_orbit_iff_axialCoordinates_conj (d : ℕ) (U V : LinkConfig (hypercubeLattice d)) :
    (∃ g : (hypercubeLattice d).V → SU2Mat, gaugeTransform g U = V) ↔
      ∃ k : SU2Mat, ∀ e, axialCoordinates (hypercubeAxialTree d) V e =
        k * axialCoordinates (hypercubeAxialTree d) U e * k⁻¹ := by
  exact gauge_orbit_iff_axialCoordinates_conj (hypercubeAxialTree d)
    (hypercubeAxialTree_unique_root d) U V

/-- Exact bijection between axial tree edges of `Q_d` and non-root vertices of `Q_d`,
    giving `|T| = 2^d - 1`. -/
theorem hypercubeAxialTreeEdges_card (d : ℕ) :
    (hypercubeAxialTree d).treeEdges.card = 2 ^ d - 1 := by
  let T := hypercubeAxialTree d
  have hbij : T.treeEdges.card =
      (Finset.univ.filter (fun v : HypercubeV d => v ≠ T.root)).card := by
    refine Finset.card_bij (fun e _ => (hypercubeLattice d).dst e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun hroot => ?_⟩
      have hpe := (T.parentEdge_spec T.root ⟨e, he⟩).mpr hroot
      rw [T.parentEdge_root] at hpe
      cases hpe
    · intro e₁ he₁ e₂ he₂ hdst
      have h1 := (T.parentEdge_spec ((hypercubeLattice d).dst e₁) ⟨e₁, he₁⟩).mpr rfl
      have h2 := (T.parentEdge_spec ((hypercubeLattice d).dst e₁) ⟨e₂, he₂⟩).mpr hdst.symm
      rw [h1] at h2
      injection h2 with hsub
      exact congrArg Subtype.val hsub
    · intro v hv
      have hne : v ≠ T.root := (Finset.mem_filter.mp hv).2
      have hS : (Finset.univ.filter (fun j : Fin d => v j = true)).Nonempty := by
        by_contra hempty
        apply hne
        funext j
        cases hvj : v j
        · rfl
        · exfalso
          exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩⟩
      cases hpe : T.parentEdge v with
      | none =>
        exfalso
        dsimp only [T, hypercubeAxialTree, hypercubeParentEdge] at hpe
        simp [hS] at hpe
      | some e =>
        exact ⟨e.1, e.2, (T.parentEdge_spec v e).mp hpe⟩
  rw [hbij]
  let r : HypercubeV d := T.root
  have hcompl : (Finset.univ.filter (fun v : HypercubeV d => v ≠ r)) =
      Finset.univ.erase r := by
    ext v
    simp
  rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact link count of the `d`-dimensional unit hypercube: `|E(Q_d)| = d * 2^(d - 1)`. -/
theorem hypercubeE_card (d : ℕ) :
    Fintype.card (HypercubeE d) = d * 2 ^ (d - 1) := by
  have heq : HypercubeE d ≃ Σ μ : Fin d, { x : HypercubeV d // x μ = false } :=
    { toFun := fun e => ⟨e.1.2, ⟨e.1.1, e.2⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  have hfiber : ∀ μ : Fin d, Fintype.card { x : HypercubeV d // x μ = false } = 2 ^ (d - 1) := by
    intro μ
    have hfib : { x : HypercubeV d // x μ = false } ≃ ({ j : Fin d // j ≠ μ } → Bool) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun f => ⟨fun j => if h : j = μ then false else f ⟨j, h⟩, by simp⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext j
          by_cases h : j = μ
          · subst h; simp [x.2]
          · simp [h]
        right_inv := fun f => by
          funext j
          simp [j.2] }
    rw [Fintype.card_congr hfib, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact plaquette count of the `d`-dimensional unit hypercube (`d ≥ 2`):
    `|P(Q_d)| = (d * (d - 1) / 2) * 2^(d - 2)`. -/
theorem hypercubeP_card (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card (HypercubeP d) = (d * (d - 1) / 2) * 2 ^ (d - 2) := by
  have heq : HypercubeP d ≃
      Σ p : { q : Fin d × Fin d // q.1 < q.2 },
        { x : HypercubeV d // x p.1.1 = false ∧ x p.1.2 = false } :=
    { toFun := fun p => ⟨⟨(p.1.2.1, p.1.2.2), p.2.1⟩, ⟨p.1.1, p.2.2⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1.1.1, s.1.1.2), ⟨s.1.2, s.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  have hfiber : ∀ p : { q : Fin d × Fin d // q.1 < q.2 },
      Fintype.card { x : HypercubeV d // x p.1.1 = false ∧ x p.1.2 = false } = 2 ^ (d - 2) := by
    intro p
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hfib : { x : HypercubeV d // x p.1.1 = false ∧ x p.1.2 = false } ≃
        ({ j : Fin d // j ≠ p.1.1 ∧ j ≠ p.1.2 } → Bool) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun f =>
          ⟨fun j => if h1 : j = p.1.1 then false else if h2 : j = p.1.2 then false else f ⟨j, h1, h2⟩,
           by simp [hne.symm]⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext j
          by_cases h1 : j = p.1.1
          · subst h1; simp [x.2.1]
          · by_cases h2 : j = p.1.2
            · subst h2; simp [h1, x.2.2]
            · simp [h1, h2]
        right_inv := fun f => by
          funext j
          simp [j.2.1, j.2.2] }
    rw [Fintype.card_congr hfib, Fintype.card_fun, Fintype.card_bool]
    have hcard : Fintype.card { j : Fin d // j ≠ p.1.1 ∧ j ≠ p.1.2 } = d - 2 := by
      have hset : (Finset.univ.filter (fun j : Fin d => j ≠ p.1.1 ∧ j ≠ p.1.2)) =
          (Finset.univ.erase p.1.1).erase p.1.2 := by
        ext j
        simp [and_comm]
      rw [Fintype.card_subtype, hset,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard]
  simp_rw [hfiber]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hpairs : Fintype.card { q : Fin d × Fin d // q.1 < q.2 } = Nat.choose d 2 := by
    have hbi : Fintype.card { q : Fin d × Fin d // q.1 < q.2 } =
        (Finset.univ.powersetCard 2 : Finset (Finset (Fin d))).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun q _ => ({q.1, q.2} : Finset (Fin d))) ?_ ?_ ?_
      · intro q hq
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        have hlt₁ : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
        have hlt₂ : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
        have h1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        have h2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin d)) := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exfalso; exact ne_of_lt hlt₁ (h1a.trans h2a.symm)
        · exact Prod.ext h1a h2b
        · exfalso; exact not_lt_of_gt hlt₁ (h1b ▸ h2a ▸ hlt₂)
        · exfalso; exact ne_of_lt hlt₁ (h1b.trans h2b.symm)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hpairs, Nat.choose_two_right]

/-- Exact reduced physical link count on the `d`-dimensional unit hypercube:
    `|{ e : E(Q_d) // e ∉ T }| = d * 2^(d - 1) - (2^d - 1)`. -/
theorem hypercube_physLinks_card (d : ℕ) :
    Fintype.card { e : (hypercubeLattice d).E // e ∉ (hypercubeAxialTree d).treeEdges } =
      d * 2 ^ (d - 1) - (2 ^ d - 1) := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  change Fintype.card (HypercubeE d) - (hypercubeAxialTree d).treeEdges.card = _
  rw [hypercubeE_card d, hypercubeAxialTreeEdges_card d]

-- ----------------------------------------------------------------------------
-- Concrete 3-Cube (`8` vertices, `12` links, `6` plaquettes, `7` tree → `5` physical)
-- ----------------------------------------------------------------------------

/-- Elementary 3D unit cube `WilsonLattice` (`8` vertices, `12` links, `6` plaquettes). -/
def cube3Lattice : WilsonLattice := hypercubeLattice 3

instance : DecidableEq cube3Lattice.V := inferInstanceAs (DecidableEq (HypercubeV 3))
instance : DecidableEq cube3Lattice.E := inferInstanceAs (DecidableEq (HypercubeE 3))

/-- Complete axial spanning tree on the 3D unit cube (`7` tree links → `5` physical links). -/
def cube3Tree : TreeData cube3Lattice := hypercubeAxialTree 3

/-- Exact combinatorial counts of the 3-cube axial-gauge reduction:
    `8` vertices, `12` links, `6` plaquettes, `7` tree links, **`5` physical `SU(2)` links**. -/
theorem cube3_axial_counts :
    Fintype.card cube3Lattice.V = 8 ∧
    Fintype.card cube3Lattice.E = 12 ∧
    Fintype.card cube3Lattice.P = 6 ∧
    cube3Tree.treeEdges.card = 7 ∧
    Fintype.card { e : cube3Lattice.E // e ∉ cube3Tree.treeEdges } = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (HypercubeV 3) = 8
    simp
  · exact hypercubeE_card 3
  · exact hypercubeP_card 3 (by norm_num)
  · exact hypercubeAxialTreeEdges_card 3
  · exact hypercube_physLinks_card 3

/-- Concrete 3-cube axial-gauge tree-link elimination (`7` tree links fixed to `1`). -/
theorem cube3_axialFix_eq_one_on_tree (U : LinkConfig cube3Lattice)
    {e : cube3Lattice.E} (he : e ∈ cube3Tree.treeEdges) :
    axialFix cube3Tree U e = 1 :=
  axialFix_eq_one_on_tree cube3Tree U he

/-- Concrete 3-cube exact Wilson expectation & variance reduction (`12 → 5` `SU(2)` links). -/
theorem cube3_wilson_axial_gauge_reduction (β : ℝ)
    (F : LinkConfig cube3Lattice → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig cube3Lattice, |F U| ≤ C)
    (hF_inv : ∀ (g : cube3Lattice.V → SU2Mat) (U : LinkConfig cube3Lattice),
      F (gaugeTransform g U) = F U) :
    wilsonExpect cube3Lattice (su2ProductHaar cube3Lattice) β F =
      wilsonExpectReduced cube3Lattice cube3Tree β F ∧
    wilsonVariance cube3Lattice (su2ProductHaar cube3Lattice) β F =
      wilsonVarianceReduced cube3Lattice cube3Tree β F :=
  ⟨su2_wilson_axial_gauge_expect_eq cube3Lattice cube3Tree β F hF_meas hF_bd hF_inv,
   su2_wilson_axial_gauge_variance_eq cube3Lattice cube3Tree β F hF_meas hF_bd hF_inv⟩

-- ----------------------------------------------------------------------------
-- Concrete 4-Hypercube (`16` vertices, `32` links, `24` plaquettes, `15` tree → `17` physical)
-- ----------------------------------------------------------------------------

/-- Elementary 4D unit hypercube `WilsonLattice` (`16` vertices, `32` links, `24` plaquettes). -/
def hypercube4Lattice : WilsonLattice := hypercubeLattice 4

instance : DecidableEq hypercube4Lattice.V := inferInstanceAs (DecidableEq (HypercubeV 4))
instance : DecidableEq hypercube4Lattice.E := inferInstanceAs (DecidableEq (HypercubeE 4))

/-- Complete axial spanning tree on the 4D unit hypercube (`15` tree links → `17` physical links). -/
def hypercube4Tree : TreeData hypercube4Lattice := hypercubeAxialTree 4

/-- Exact combinatorial counts of the 4-hypercube axial-gauge reduction:
    `16` vertices, `32` links, `24` plaquettes, `15` tree links, **`17` physical `SU(2)` links**. -/
theorem hypercube4_axial_counts :
    Fintype.card hypercube4Lattice.V = 16 ∧
    Fintype.card hypercube4Lattice.E = 32 ∧
    Fintype.card hypercube4Lattice.P = 24 ∧
    hypercube4Tree.treeEdges.card = 15 ∧
    Fintype.card { e : hypercube4Lattice.E // e ∉ hypercube4Tree.treeEdges } = 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (HypercubeV 4) = 16
    simp
  · exact hypercubeE_card 4
  · exact hypercubeP_card 4 (by norm_num)
  · exact hypercubeAxialTreeEdges_card 4
  · exact hypercube_physLinks_card 4

/-- Concrete 4-hypercube axial-gauge tree-link elimination (`15` tree links fixed to `1`). -/
theorem hypercube4_axialFix_eq_one_on_tree (U : LinkConfig hypercube4Lattice)
    {e : hypercube4Lattice.E} (he : e ∈ hypercube4Tree.treeEdges) :
    axialFix hypercube4Tree U e = 1 :=
  axialFix_eq_one_on_tree hypercube4Tree U he

/-- Concrete 4-hypercube exact Wilson expectation & variance reduction (`32 → 17` `SU(2)` links). -/
theorem hypercube4_wilson_axial_gauge_reduction (β : ℝ)
    (F : LinkConfig hypercube4Lattice → ℝ)
    (hF_meas : Measurable F)
    (hF_bd : ∃ C : ℝ, ∀ U : LinkConfig hypercube4Lattice, |F U| ≤ C)
    (hF_inv : ∀ (g : hypercube4Lattice.V → SU2Mat) (U : LinkConfig hypercube4Lattice),
      F (gaugeTransform g U) = F U) :
    wilsonExpect hypercube4Lattice (su2ProductHaar hypercube4Lattice) β F =
      wilsonExpectReduced hypercube4Lattice hypercube4Tree β F ∧
    wilsonVariance hypercube4Lattice (su2ProductHaar hypercube4Lattice) β F =
      wilsonVarianceReduced hypercube4Lattice hypercube4Tree β F :=
  ⟨su2_wilson_axial_gauge_expect_eq hypercube4Lattice hypercube4Tree β F hF_meas hF_bd hF_inv,
   su2_wilson_axial_gauge_variance_eq hypercube4Lattice hypercube4Tree β F hF_meas hF_bd hF_inv⟩

end HypercubeAxialRealizations

/-! ## Axiom Audits -/

#print axioms gauge_orbit_iff_axialCoordinates_conj
#print axioms gauge_invariant_restrict_axialCoordinates
#print axioms su2_wilson_axial_conjugacy_expect_eq
#print axioms hypercube_gauge_orbit_iff_axialCoordinates_conj
#print axioms measurePreserving_gaugeTransform
#print axioms map_gaugeTransform_su2ProductHaar
#print axioms treeHolonomy_dst_eq
#print axioms axialFix_eq_one_on_tree
#print axioms wilsonAction_axialFix
#print axioms su2_product_haar_axial_gauge_integral_eq
#print axioms su2_wilson_axial_gauge_partition_eq
#print axioms su2_wilson_axial_gauge_expect_eq
#print axioms su2_wilson_axial_gauge_variance_eq
#print axioms su2_wilson_axial_gauge_reduction
#print axioms cube3_axial_counts
#print axioms cube3_axialFix_eq_one_on_tree
#print axioms cube3_wilson_axial_gauge_reduction
#print axioms hypercube4_axial_counts
#print axioms hypercube4_axialFix_eq_one_on_tree
#print axioms hypercube4_wilson_axial_gauge_reduction

end MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincare
