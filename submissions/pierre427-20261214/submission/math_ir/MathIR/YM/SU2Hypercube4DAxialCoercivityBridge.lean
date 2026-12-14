/-
  MathIR/YM/SU2Hypercube4DAxialCoercivityBridge.lean
  ---------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities A, B & D):
  Proves **canonical axial-tree plaquette peeling**, **global all-field nonlinear SU(2)
  Wilson coercivity**, **exact linearized discrete Hodge / Yang–Mills spectral gap**, and
  **small-field nonlinear-to-quadratic action & S³-chart Jacobian bounds** directly on the
  physical `d`-dimensional (and concretely 4D) `SU(2)` Wilson hypercube `hypercubeLattice d`
  in axial tree gauge `hypercubeAxialTree d` — with ZERO synthetic-model substitutions and
  ZERO computer-assisted matrix checks.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Canonical Axial-Tree Plaquette Peeling on `Q_d` for Every Dimension `d : ℕ`:**
       - `nonTreeEdges d`, `aboveSet e`, `aboveCount e`, `peelDir e he`, `peelParent e he`,
         and `canonicalPeelPlaq e he : HypercubeP d`.
       - `canonicalPeelPlaq_tree_edges`: in `hypercubePlaq (canonicalPeelPlaq e he)`, edges
         `e₂` and `e₄` lie in `hypercubeAxialTreeEdges d`, `e₃` has underlying edge `e`,
         `e₁` has underlying edge `peelParent e he`, and
         `aboveCount (peelParent e he) = aboveCount e - 1`.
       - `canonicalPeelPlaq_injective`: `e ↦ canonicalPeelPlaq e he` is injective on
         `nonTreeEdges d`.
       - `plaqHolonomy_canonicalPeelPlaq_of_axial`: for EVERY axial-gauge configuration `U`,
         `plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he) = U (peelParent e he) * (U e)⁻¹`
         (and `= (U e)⁻¹` whenever `aboveCount e = 1`).
    2. **Exact Global All-Field Nonlinear `SU(2)` Wilson Coercivity on `Q_d` and `Q_4`:**
       - `su2Defect U := 1 - halfReTr U ≥ 0`, with exact `SU2Mat` chordal identities:
         `su2Defect_inv`, `su2Defect_mul_le` (`defect (U * V) ≤ 2 defect U + 2 defect V`),
         and `sqrt_su2Defect_mul_le` (`√(defect (U * V)) ≤ √(defect U) + √(defect V)`).
       - `hypercube_axial_link_defect_le_peel_chain`: for EVERY `d`, EVERY axial-gauge `U`,
         and EVERY non-tree edge `e`,
         `su2Defect (U e) ≤ (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, su2Defect (plaqHolonomy ...)`
         (at most `d - 1` plaquettes; at most `3` on `Q_4`).
       - `hypercube_global_nonlinear_wilson_coercivity`: for EVERY `d : ℕ` and EVERY
         axial-gauge `U` (ALL-FIELD, NO SMALL-FIELD ASSUMPTION),
         `∑ e ∈ nonTreeEdges d, su2Defect (U e) ≤ (peelCoercivityConst d : ℝ) * ∑ p : HypercubeP d, su2Defect (plaqHolonomy U p)`
         with `peelCoercivityConst d := (d - 1) * 2 ^ (d - 2)`.
       - `hypercube_4d_global_nonlinear_wilson_coercivity` and
         `hypercube_4d_wilson_action_global_coercivity`: sharp 4D specialization with
         explicit constant **`C_peel 4 = 8`** on the 17 physical links / 24 plaquettes of
         `hypercubeLattice 4`: for all `β ≥ 0` and ALL `U : LinkConfig (hypercubeLattice 4)`,
         `β * ∑ e ∈ nonTreeEdges 4, su2Defect (axialFix (hypercubeAxialTree 4) U e) ≤ 8 * (24 * β - wilsonAction (hypercubeLattice 4) β U)`.
    3. **Exact Linearized Discrete Hodge / Yang–Mills Spectral Gap on `Q_d` and `Q_4`:**
       - `linPlaqCurv d A p` and `linPlaqCurv_canonicalPeelPlaq_of_axial`
         (`linPlaqCurv d A (canonicalPeelPlaq e he) = A (peelParent e he) - A e`).
       - `hypercube_linearized_ym_hodge_coercivity` (general `d`, constant `(d - 1) * 2 ^ (d - 2)`)
         and `hypercube_4d_linearized_ym_spectral_gap` (sharp 4D spectral gap **`λ_min ≥ 1 / 8`**
         on the 17 physical links = 51 real degrees of freedom of `hypercubeLattice 4`).
    4. **Small-Field Nonlinear-to-Quadratic Action & `S³`-Chart Jacobian Comparison:**
       - Northern-hemisphere chart `projSU2 : (Fin 3 → ℝ) → SU2Mat`.
       - `hypercube_small_field_peel_plaq_quartic_approx`: exact **`O(r⁴)`** quartic error
         `0 ≤ defect U_p - (1/2) ‖linPlaqCurv_p‖² ≤ (1/2) r⁴` on every `canonicalPeelPlaq`
         (2 non-tree links, where the cubic non-Abelian term vanishes identically).
       - `hypercube_small_field_action_quadratic_approx_cubic`: exact **`O(r³)`** pointwise
         action approximation on all plaquettes of `Q_d` (reflecting the genuine `O(g A² ∂A)`
         cubic Yang–Mills vertex on 3- and 4-link plaquettes).
       - `hypercube_small_field_action_quadratic_sandwich`: exact two-sided `ε`-quadratic +
         **`O(r⁴)`** quartic action sandwich for all `0 < ε ≤ 1` (`O(1/β)` additive error at
         `r = c / √β`).
       - `hypercube_small_field_jacobian_osc`: exact product Haar log-Jacobian oscillation
         `0 ≤ ∑ e ∈ nonTreeEdges d, (-(1/2) * Real.log (1 - normSq3 (A e))) ≤ (nonTreeEdges d).card * r²`
         (`≤ 17 * r² = O(1/β)` on `Q_4`).

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (discharges global all-field nonlinear coercivity,
      linearized Hodge spectral gap, and small-field action/Jacobian bounds on the actual
      4D `SU(2)` unit hypercube `hypercubeLattice 4` in axial tree gauge).
    - Does NOT prove uniform-in-volume coercivity on arbitrarily large tori `Λ_L` (where the
      axial-tree peeling chain length grows with `L`), nor does it construct multiscale
      Balaban RG blocking or establish the continuum 4D Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincareBridge

set_option maxHeartbeats 600000

open scoped BigOperators
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
open MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincare

namespace MathIR.YM.SU2Hypercube4DAxialCoercivity

-- ============================================================================
-- Section 1: Canonical Axial-Tree Plaquette Peeling on `Q_d` (Every `d : ℕ`)
-- ============================================================================

section CanonicalPeeling

/-- The `Finset` of non-tree (physical) edges of the `d`-dimensional unit hypercube `Q_d`. -/
def nonTreeEdges (d : ℕ) : Finset (HypercubeE d) :=
  Finset.univ.filter (fun e => ¬ isAxialTreeEdge e)

lemma mem_nonTreeEdges_iff {d : ℕ} {e : HypercubeE d} :
    e ∈ nonTreeEdges d ↔ ¬ isAxialTreeEdge e := by
  simp [nonTreeEdges]

lemma mem_nonTreeEdges_iff_not_mem_tree {d : ℕ} {e : HypercubeE d} :
    e ∈ nonTreeEdges d ↔ e ∉ hypercubeAxialTreeEdges d := by
  simp [nonTreeEdges, hypercubeAxialTreeEdges]

/-- For a hypercube edge `e = (x, μ)`, the set of coordinates `j > μ` where `x j = true`. -/
def aboveSet {d : ℕ} (e : HypercubeE d) : Finset (Fin d) :=
  Finset.univ.filter (fun j : Fin d => e.1.2 < j ∧ e.1.1 j = true)

/-- Number of `true` coordinates strictly above the edge direction `μ`. -/
def aboveCount {d : ℕ} (e : HypercubeE d) : ℕ :=
  (aboveSet e).card

lemma aboveSet_nonempty {d : ℕ} {e : HypercubeE d} (he : ¬ isAxialTreeEdge e) :
    (aboveSet e).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply he
  intro j hj
  cases hxj : e.1.1 j
  · rfl
  · exfalso
    have hmem : j ∈ aboveSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hxj⟩
    rw [h] at hmem
    exact Finset.notMem_empty j hmem

lemma aboveCount_eq_zero_iff {d : ℕ} (e : HypercubeE d) :
    aboveCount e = 0 ↔ isAxialTreeEdge e := by
  unfold aboveCount
  rw [Finset.card_eq_zero]
  constructor
  · intro h j hj
    cases hxj : e.1.1 j
    · rfl
    · exfalso
      have hmem : j ∈ aboveSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hxj⟩
      rw [h] at hmem
      exact Finset.notMem_empty j hmem
  · intro h
    ext j
    simp only [aboveSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hj
    rw [h j hj]
    exact Bool.false_ne_true

lemma aboveCount_pos {d : ℕ} {e : HypercubeE d} (he : ¬ isAxialTreeEdge e) :
    0 < aboveCount e :=
  Finset.card_pos.mpr (aboveSet_nonempty he)

lemma aboveCount_le_pred {d : ℕ} (e : HypercubeE d) :
    aboveCount e ≤ d - 1 := by
  have hsub : aboveSet e ⊆ Finset.univ.erase e.1.2 := by
    intro j hj
    have hlt : e.1.2 < j := (Finset.mem_filter.mp hj).2.1
    exact Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩
  calc
    aboveCount e = (aboveSet e).card := rfl
    _ ≤ (Finset.univ.erase e.1.2).card := Finset.card_le_card hsub
    _ = d - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Canonical peeling direction `ν = max { j > μ : x j = true }` for a non-tree edge `e = (x, μ)`. -/
def peelDir {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) : Fin d :=
  (aboveSet e).max' (aboveSet_nonempty he)

lemma peelDir_mem_aboveSet {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    peelDir e he ∈ aboveSet e :=
  Finset.max'_mem (aboveSet e) (aboveSet_nonempty he)

lemma peelDir_gt {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    e.1.2 < peelDir e he :=
  (Finset.mem_filter.mp (peelDir_mem_aboveSet e he)).2.1

lemma peelDir_true {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    e.1.1 (peelDir e he) = true :=
  (Finset.mem_filter.mp (peelDir_mem_aboveSet e he)).2.2

lemma peelDir_maximal {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e)
    {j : Fin d} (hj : peelDir e he < j) :
    e.1.1 j = false := by
  cases hxj : e.1.1 j
  · rfl
  · exfalso
    have hmem : j ∈ aboveSet e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (peelDir_gt e he) hj, hxj⟩
    exact not_lt_of_ge (Finset.le_max' (aboveSet e) j hmem) hj

/-- Canonical peeling parent edge `e' = (Function.update x ν false, μ)` of a non-tree edge `e`. -/
def peelParent {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) : HypercubeE d :=
  ⟨(Function.update e.1.1 (peelDir e he) false, e.1.2), by
    dsimp only
    rw [Function.update_of_ne (ne_of_lt (peelDir_gt e he))]
    exact e.2⟩

/-- Canonical peeling plaquette `((x', μ), ν)` peeling non-tree edge `e = (x, μ)` toward
    `peelParent e he = (x', μ)` across two axial-tree edges in direction `ν = peelDir e he`. -/
def canonicalPeelPlaq {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) : HypercubeP d :=
  ⟨(Function.update e.1.1 (peelDir e he) false, e.1.2, peelDir e he),
    ⟨peelDir_gt e he,
     by dsimp only; rw [Function.update_of_ne (ne_of_lt (peelDir_gt e he))]; exact e.2,
     Function.update_self (peelDir e he) false e.1.1⟩⟩

lemma aboveSet_peelParent {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    aboveSet (peelParent e he) = (aboveSet e).erase (peelDir e he) := by
  ext j
  simp only [aboveSet, peelParent, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j = peelDir e he
  · subst hj
    simp [Function.update_self]
  · simp [hj]

lemma aboveCount_peelParent {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    aboveCount (peelParent e he) = aboveCount e - 1 := by
  unfold aboveCount
  rw [aboveSet_peelParent, Finset.card_erase_of_mem (peelDir_mem_aboveSet e he)]

lemma aboveCount_peelParent_lt {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    aboveCount (peelParent e he) < aboveCount e := by
  rw [aboveCount_peelParent]
  exact Nat.sub_lt (aboveCount_pos he) Nat.one_pos

lemma peelParent_tree_of_aboveCount_one {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e)
    (h1 : aboveCount e = 1) :
    peelParent e he ∈ hypercubeAxialTreeEdges d := by
  rw [hypercubeAxialTreeEdges, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, (aboveCount_eq_zero_iff _).mp ?_⟩
  rw [aboveCount_peelParent, h1]

/-- **Canonical Peeling Plaquette Structure (`canonicalPeelPlaq_tree_edges`):**
    In `hypercubePlaq (canonicalPeelPlaq e he)`:
    - `e₂` and `e₄` are BOTH axial spanning-tree edges (`∈ hypercubeAxialTreeEdges d`);
    - `e₃` has underlying edge `e`;
    - `e₁` has underlying edge `peelParent e he`;
    - `aboveCount (peelParent e he) = aboveCount e - 1`. -/
theorem canonicalPeelPlaq_tree_edges {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    (hypercubePlaq (canonicalPeelPlaq e he)).e₂.edge ∈ hypercubeAxialTreeEdges d ∧
    (hypercubePlaq (canonicalPeelPlaq e he)).e₄.edge ∈ hypercubeAxialTreeEdges d ∧
    (hypercubePlaq (canonicalPeelPlaq e he)).e₃.edge = e ∧
    (hypercubePlaq (canonicalPeelPlaq e he)).e₁.edge = peelParent e he ∧
    aboveCount (peelParent e he) = aboveCount e - 1 := by
  refine ⟨?_, ?_, ?_, ?_, aboveCount_peelParent e he⟩
  · rw [hypercubeAxialTreeEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
    dsimp only [hypercubePlaq, canonicalPeelPlaq] at hj ⊢
    have hjne_ν : j ≠ peelDir e he := ne_of_gt hj
    have hjne_μ : j ≠ e.1.2 := ne_of_gt (lt_trans (peelDir_gt e he) hj)
    rw [Function.update_of_ne hjne_μ, Function.update_of_ne hjne_ν]
    exact peelDir_maximal e he hj
  · rw [hypercubeAxialTreeEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
    dsimp only [hypercubePlaq, canonicalPeelPlaq] at hj ⊢
    have hjne_ν : j ≠ peelDir e he := ne_of_gt hj
    rw [Function.update_of_ne hjne_ν]
    exact peelDir_maximal e he hj
  · apply Subtype.ext
    apply Prod.ext
    · funext j
      dsimp only [hypercubePlaq, canonicalPeelPlaq]
      by_cases hj : j = peelDir e he
      · subst hj
        rw [Function.update_self]
        exact (peelDir_true e he).symm
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    · rfl
  · rfl

/-- **Injectivity of Canonical Plaquette Peeling (`canonicalPeelPlaq_injective`):**
    Distinct non-tree edges map to distinct plaquettes of `Q_d`. -/
theorem canonicalPeelPlaq_injective {d : ℕ}
    {e₁ e₂ : HypercubeE d} (h₁ : ¬ isAxialTreeEdge e₁) (h₂ : ¬ isAxialTreeEdge e₂)
    (heq : canonicalPeelPlaq e₁ h₁ = canonicalPeelPlaq e₂ h₂) :
    e₁ = e₂ := by
  have h3₁ := (canonicalPeelPlaq_tree_edges e₁ h₁).2.2.1
  have h3₂ := (canonicalPeelPlaq_tree_edges e₂ h₂).2.2.1
  rw [← h3₁, ← h3₂, heq]

/-- **Exact Nonlinear Axial-Gauge Peeling Identity (`plaqHolonomy_canonicalPeelPlaq_of_axial`):**
    For EVERY axial-gauge configuration `U` (`∀ t ∈ hypercubeAxialTreeEdges d, U t = 1`),
    `plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he) = U (peelParent e he) * (U e)⁻¹`. -/
theorem plaqHolonomy_canonicalPeelPlaq_of_axial {d : ℕ}
    (U : LinkConfig (hypercubeLattice d))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges d, U t = 1)
    (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he) =
      U (peelParent e he) * (U e)⁻¹ := by
  rcases canonicalPeelPlaq_tree_edges e he with ⟨he₂, he₄, he₃, he₁, _⟩
  unfold plaqHolonomy
  change orientedLinkVal (L := hypercubeLattice d) U (hypercubePlaq (canonicalPeelPlaq e he)).e₁ *
      orientedLinkVal (L := hypercubeLattice d) U (hypercubePlaq (canonicalPeelPlaq e he)).e₂ *
      orientedLinkVal (L := hypercubeLattice d) U (hypercubePlaq (canonicalPeelPlaq e he)).e₃ *
      orientedLinkVal (L := hypercubeLattice d) U (hypercubePlaq (canonicalPeelPlaq e he)).e₄ = _
  unfold orientedLinkVal
  have hf₁ : (hypercubePlaq (canonicalPeelPlaq e he)).e₁.fwd = true := rfl
  have hf₂ : (hypercubePlaq (canonicalPeelPlaq e he)).e₂.fwd = true := rfl
  have hf₃ : (hypercubePlaq (canonicalPeelPlaq e he)).e₃.fwd = false := rfl
  have hf₄ : (hypercubePlaq (canonicalPeelPlaq e he)).e₄.fwd = false := rfl
  rw [hf₁, hf₂, hf₃, hf₄]
  simp only [↓reduceIte, Bool.false_eq_true, he₁, he₃, hU _ he₂, hU _ he₄, mul_one, inv_one]

/-- When `aboveCount e = 1`, `peelParent e he` is a tree edge, so the canonical peeling
    plaquette holonomy equals `(U e)⁻¹` identically. -/
theorem plaqHolonomy_canonicalPeelPlaq_of_aboveCount_one {d : ℕ}
    (U : LinkConfig (hypercubeLattice d))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges d, U t = 1)
    (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) (h1 : aboveCount e = 1) :
    plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he) = (U e)⁻¹ := by
  rw [plaqHolonomy_canonicalPeelPlaq_of_axial U hU e he,
    hU _ (peelParent_tree_of_aboveCount_one e he h1), one_mul]

/-- The finite peeling chain of non-tree edges starting at `e` and stepping via `peelParent`
    until reaching the axial spanning tree. -/
def peelChain {d : ℕ} (e : HypercubeE d) : Finset (HypercubeE d) :=
  if he : ¬ isAxialTreeEdge e then
    insert e (peelChain (peelParent e he))
  else
    ∅
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

lemma peelChain_of_tree {d : ℕ} {e : HypercubeE d} (he : isAxialTreeEdge e) :
    peelChain e = ∅ := by
  rw [peelChain, dif_neg (not_not.mpr he)]

lemma peelChain_of_nonTree {d : ℕ} {e : HypercubeE d} (he : ¬ isAxialTreeEdge e) :
    peelChain e = insert e (peelChain (peelParent e he)) := by
  rw [peelChain, dif_pos he]

lemma mem_peelChain_nonTree {d : ℕ} {e e' : HypercubeE d} (hmem : e' ∈ peelChain e) :
    ¬ isAxialTreeEdge e' := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he, Finset.mem_insert] at hmem
    rcases hmem with rfl | hrest
    · exact he
    · exact mem_peelChain_nonTree hrest
  · rw [peelChain_of_tree (not_not.mp he)] at hmem
    exact (Finset.notMem_empty _ hmem).elim
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

lemma mem_peelChain_aboveCount_le {d : ℕ} {e e' : HypercubeE d} (hmem : e' ∈ peelChain e) :
    aboveCount e' ≤ aboveCount e := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he, Finset.mem_insert] at hmem
    rcases hmem with rfl | hrest
    · exact le_rfl
    · exact le_trans (mem_peelChain_aboveCount_le hrest) (le_of_lt (aboveCount_peelParent_lt e he))
  · rw [peelChain_of_tree (not_not.mp he)] at hmem
    exact (Finset.notMem_empty _ hmem).elim
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

lemma peelChain_card {d : ℕ} (e : HypercubeE d) :
    (peelChain e).card = aboveCount e := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he]
    have hnotmem : e ∉ peelChain (peelParent e he) := by
      intro hmem
      have hle := mem_peelChain_aboveCount_le hmem
      exact not_lt_of_ge hle (aboveCount_peelParent_lt e he)
    rw [Finset.card_insert_of_notMem hnotmem, peelChain_card (peelParent e he),
      aboveCount_peelParent e he]
    have hpos := aboveCount_pos he
    omega
  · rw [peelChain_of_tree (not_not.mp he), Finset.card_empty,
      (aboveCount_eq_zero_iff e).mpr (not_not.mp he)]
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

lemma peelDir_peelParent_lt {d : ℕ} (e : HypercubeE d) (he : ¬ isAxialTreeEdge e)
    (hp : ¬ isAxialTreeEdge (peelParent e he)) :
    peelDir (peelParent e he) hp < peelDir e he := by
  have hmem : peelDir (peelParent e he) hp ∈ (aboveSet e).erase (peelDir e he) := by
    rw [← aboveSet_peelParent e he]
    exact peelDir_mem_aboveSet (peelParent e he) hp
  have hne : peelDir (peelParent e he) hp ≠ peelDir e he := (Finset.mem_erase.mp hmem).1
  have hle : peelDir (peelParent e he) hp ≤ peelDir e he :=
    Finset.le_max' (aboveSet e) _ (Finset.mem_erase.mp hmem).2
  exact lt_of_le_of_ne hle hne

lemma mem_peelChain_props {d : ℕ} {e e' : HypercubeE d} (hmem : e' ∈ peelChain e)
    (he' : ¬ isAxialTreeEdge e') :
    e.1.2 = e'.1.2 ∧
    (∀ j : Fin d, j ≤ peelDir e' he' → e.1.1 j = e'.1.1 j) ∧
    (∀ he : ¬ isAxialTreeEdge e, peelDir e' he' ≤ peelDir e he) := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he, Finset.mem_insert] at hmem
    rcases hmem with rfl | hrest
    · exact ⟨rfl, fun _ _ => rfl, fun _ => le_rfl⟩
    · have ih := mem_peelChain_props hrest he'
      have hp : ¬ isAxialTreeEdge (peelParent e he) := by
        intro hpt
        rw [peelChain_of_tree hpt] at hrest
        exact Finset.notMem_empty _ hrest
      have hdir_lt : peelDir e' he' < peelDir e he :=
        lt_of_le_of_lt (ih.2.2 hp) (peelDir_peelParent_lt e he hp)
      refine ⟨ih.1, fun j hj => ?_, fun _ => le_of_lt hdir_lt⟩
      have hjne : j ≠ peelDir e he := ne_of_lt (lt_of_le_of_lt hj hdir_lt)
      have hparent : (peelParent e he).1.1 j = e'.1.1 j := ih.2.1 j hj
      simpa [peelParent, Function.update_of_ne hjne] using hparent
  · rw [peelChain_of_tree (not_not.mp he)] at hmem
    exact (Finset.notMem_empty _ hmem).elim
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

/-- General `d`-dimensional peeling coercivity constant `C_peel d := (d - 1) * 2 ^ (d - 2)`. -/
def peelCoercivityConst (d : ℕ) : ℕ :=
  (d - 1) * 2 ^ (d - 2)

/-- For any fixed non-tree edge `e'`, at most `2 ^ (d - 2)` non-tree edges `e` have `e'` in
    their peeling chain. -/
lemma peelDescendants_card_le {d : ℕ} (e' : HypercubeE d) (he' : ¬ isAxialTreeEdge e') :
    ((nonTreeEdges d).filter (fun e => e' ∈ peelChain e)).card ≤ 2 ^ (d - 2) := by
  let S := (nonTreeEdges d).filter (fun e => e' ∈ peelChain e)
  let tailIdx := { j : Fin d // peelDir e' he' < j }
  let proj : HypercubeE d → (tailIdx → Bool) := fun e j => e.1.1 j.1
  have hinj : Set.InjOn proj S := by
    intro e₁ h₁ e₂ h₂ hproj
    have hm₁ : e' ∈ peelChain e₁ := (Finset.mem_filter.mp h₁).2
    have hm₂ : e' ∈ peelChain e₂ := (Finset.mem_filter.mp h₂).2
    have hp₁ := mem_peelChain_props hm₁ he'
    have hp₂ := mem_peelChain_props hm₂ he'
    apply Subtype.ext
    apply Prod.ext
    · funext j
      by_cases hj : j ≤ peelDir e' he'
      · rw [hp₁.2.1 j hj, hp₂.2.1 j hj]
      · have hgt : peelDir e' he' < j := lt_of_not_ge hj
        exact congrFun hproj ⟨j, hgt⟩
    · rw [hp₁.1, hp₂.1]
  have hcard_le : S.card ≤ Fintype.card (tailIdx → Bool) := by
    have h1 := Finset.card_image_of_injOn hinj
    rw [← h1]
    exact Finset.card_le_univ _
  have htail : Fintype.card tailIdx ≤ d - 2 := by
    have hsub : (Finset.univ.filter (fun j : Fin d => peelDir e' he' < j)) ⊆
        (Finset.univ.erase e'.1.2).erase (peelDir e' he') := by
      intro j hj
      have hgt : peelDir e' he' < j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨ne_of_gt hgt,
        Finset.mem_erase.mpr ⟨ne_of_gt (lt_trans (peelDir_gt e' he') hgt), Finset.mem_univ _⟩⟩
    rw [Fintype.card_subtype]
    calc
      (Finset.univ.filter (fun j : Fin d => peelDir e' he' < j)).card
          ≤ ((Finset.univ.erase e'.1.2).erase (peelDir e' he')).card := Finset.card_le_card hsub
      _ = d - 2 := by
            have hne : peelDir e' he' ≠ e'.1.2 := ne_of_gt (peelDir_gt e' he')
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
  calc
    S.card ≤ Fintype.card (tailIdx → Bool) := hcard_le
    _ = 2 ^ (Fintype.card tailIdx) := by rw [Fintype.card_fun, Fintype.card_bool]
    _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by norm_num) htail

/-- Sharp 4D descendant-weight bound: on `Q_4`, for every non-tree edge `e'`,
    `∑ e ∈ nonTreeEdges 4 with e' ∈ peelChain e, aboveCount e ≤ 8`. -/
lemma peelDescendants_weight_le_eight (e' : HypercubeE 4) (he' : ¬ isAxialTreeEdge e') :
    ∑ e ∈ (nonTreeEdges 4).filter (fun e => e' ∈ peelChain e), aboveCount e ≤ 8 := by
  let S := (nonTreeEdges 4).filter (fun e => e' ∈ peelChain e)
  have hgt : e'.1.2.val < (peelDir e' he').val := peelDir_gt e' he'
  have hlt4 : (peelDir e' he').val < 4 := (peelDir e' he').isLt
  by_cases h3 : (peelDir e' he').val = 3
  · -- No coordinate strictly above 3, so S has at most 1 element with aboveCount ≤ 3.
    have hcard : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro e₁ h₁ e₂ h₂
      have hp₁ := mem_peelChain_props (Finset.mem_filter.mp h₁).2 he'
      have hp₂ := mem_peelChain_props (Finset.mem_filter.mp h₂).2 he'
      apply Subtype.ext
      apply Prod.ext
      · funext j
        have hj : j ≤ peelDir e' he' := by
          change j.val ≤ (peelDir e' he').val
          omega
        rw [hp₁.2.1 j hj, hp₂.2.1 j hj]
      · rw [hp₁.1, hp₂.1]
    calc
      ∑ e ∈ S, aboveCount e ≤ ∑ _e ∈ S, 3 := Finset.sum_le_sum fun e _ => aboveCount_le_pred e
      _ = S.card * 3 := by simp
      _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 hcard
      _ ≤ 8 := by norm_num
  · by_cases h2 : (peelDir e' he').val = 2
    · -- Only coordinate 3 lies above 2, so S has at most 2 elements with aboveCount ≤ 3.
      let proj : HypercubeE 4 → Bool := fun e => e.1.1 (3 : Fin 4)
      have hinj : Set.InjOn proj S := by
        intro e₁ h₁ e₂ h₂ hproj
        have hp₁ := mem_peelChain_props (Finset.mem_filter.mp h₁).2 he'
        have hp₂ := mem_peelChain_props (Finset.mem_filter.mp h₂).2 he'
        apply Subtype.ext
        apply Prod.ext
        · funext j
          by_cases hj : j.val ≤ 2
          · have hj' : j ≤ peelDir e' he' := by change j.val ≤ (peelDir e' he').val; omega
            rw [hp₁.2.1 j hj', hp₂.2.1 j hj']
          · have hjlt : j.val < 4 := j.isLt
            have hj3 : j = (3 : Fin 4) := Fin.ext (by change j.val = 3; omega)
            rw [hj3]
            exact hproj
        · rw [hp₁.1, hp₂.1]
      have hcard : S.card ≤ 2 := by
        have h1 := Finset.card_image_of_injOn hinj
        rw [← h1]
        exact (Finset.card_le_univ _).trans (by simp)
      calc
        ∑ e ∈ S, aboveCount e ≤ ∑ _e ∈ S, 3 := Finset.sum_le_sum fun e _ => aboveCount_le_pred e
        _ = S.card * 3 := by simp
        _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 hcard
        _ ≤ 8 := by norm_num
    · -- Must have peelDir = 1 and μ = 0; S injects into Bool × Bool with exact weights 1, 2, 2, 3.
      have h1 : (peelDir e' he').val = 1 := by omega
      have hμ : e'.1.2 = (0 : Fin 4) := Fin.ext (by change e'.1.2.val = 0; omega)
      have hν : peelDir e' he' = (1 : Fin 4) := Fin.ext h1
      let proj : HypercubeE 4 → Bool × Bool :=
        fun e => (e.1.1 (2 : Fin 4), e.1.1 (3 : Fin 4))
      let w : Bool × Bool → ℕ :=
        fun b => 1 + (if b.1 = true then 1 else 0) + (if b.2 = true then 1 else 0)
      have hinj : Set.InjOn proj S := by
        intro e₁ h₁ e₂ h₂ hproj
        have hp₁ := mem_peelChain_props (Finset.mem_filter.mp h₁).2 he'
        have hp₂ := mem_peelChain_props (Finset.mem_filter.mp h₂).2 he'
        apply Subtype.ext
        apply Prod.ext
        · funext j
          by_cases hj : j.val ≤ 1
          · have hj' : j ≤ peelDir e' he' := by change j.val ≤ (peelDir e' he').val; omega
            rw [hp₁.2.1 j hj', hp₂.2.1 j hj']
          · by_cases hj2 : j.val = 2
            · have : j = (2 : Fin 4) := Fin.ext hj2
              rw [this]; exact congrArg Prod.fst hproj
            · have hjlt : j.val < 4 := j.isLt
              have : j = (3 : Fin 4) := Fin.ext (by change j.val = 3; omega)
              rw [this]; exact congrArg Prod.snd hproj
        · rw [hp₁.1, hp₂.1]
      have hw : ∀ e ∈ S, aboveCount e = w (proj e) := by
        intro e heS
        have hp := mem_peelChain_props (Finset.mem_filter.mp heS).2 he'
        have heμ : e.1.2 = (0 : Fin 4) := hp.1.trans hμ
        have he1 : e.1.1 (1 : Fin 4) = true := by
          have := hp.2.1 (1 : Fin 4) (by rw [hν])
          rw [this, ← hν]
          exact peelDir_true e' he'
        unfold aboveCount aboveSet w proj
        rw [heμ]
        have hsum : (Finset.univ.filter (fun j : Fin 4 => (0 : Fin 4) < j ∧ e.1.1 j = true)).card =
            ∑ j : Fin 4, if (0 : Fin 4) < j ∧ e.1.1 j = true then 1 else 0 := by
          rw [Finset.card_filter]
        rw [hsum, Fin.sum_univ_four]
        have h01 : (0 : Fin 4) < (1 : Fin 4) := by decide
        have h02 : (0 : Fin 4) < (2 : Fin 4) := by decide
        have h03 : (0 : Fin 4) < (3 : Fin 4) := by decide
        simp [h01, h02, h03, he1, add_assoc]
      calc
        ∑ e ∈ S, aboveCount e = ∑ e ∈ S, w (proj e) := Finset.sum_congr rfl hw
        _ = ∑ b ∈ S.image proj, w b := (Finset.sum_image (fun _ h₁ _ h₂ h => hinj h₁ h₂ h)).symm
        _ ≤ ∑ b : Bool × Bool, w b :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 8 := by decide

/-- Core double-sum rearrangement lemma for ANY nonnegative function `f : HypercubeE d → ℝ`:
    summing `aboveCount e * ∑ e' ∈ peelChain e, f e'` over all non-tree edges `e` is bounded
    by `peelCoercivityConst d * ∑ e' ∈ nonTreeEdges d, f e'`. -/
lemma peelChain_double_sum_le {d : ℕ} (f : HypercubeE d → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ nonTreeEdges d, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' ≤
      (peelCoercivityConst d : ℝ) * ∑ e' ∈ nonTreeEdges d, f e' := by
  have hrewrite :
      ∑ e ∈ nonTreeEdges d, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' =
        ∑ e' ∈ nonTreeEdges d,
          (∑ e ∈ (nonTreeEdges d).filter (fun e => e' ∈ peelChain e), (aboveCount e : ℝ)) * f e' := by
    calc
      ∑ e ∈ nonTreeEdges d, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e'
          = ∑ e ∈ nonTreeEdges d, ∑ e' ∈ nonTreeEdges d,
              if e' ∈ peelChain e then (aboveCount e : ℝ) * f e' else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext e'
              simp only [Finset.mem_filter, mem_nonTreeEdges_iff]
              exact ⟨fun h => ⟨mem_peelChain_nonTree h, h⟩, fun h => h.2⟩
      _ = ∑ e' ∈ nonTreeEdges d, ∑ e ∈ nonTreeEdges d,
              if e' ∈ peelChain e then (aboveCount e : ℝ) * f e' else 0 := Finset.sum_comm
      _ = ∑ e' ∈ nonTreeEdges d,
              (∑ e ∈ (nonTreeEdges d).filter (fun e => e' ∈ peelChain e), (aboveCount e : ℝ)) * f e' := by
              refine Finset.sum_congr rfl fun e' _ => ?_
              rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hrewrite, Finset.mul_sum]
  refine Finset.sum_le_sum fun e' he' => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf e')
  have hne' : ¬ isAxialTreeEdge e' := mem_nonTreeEdges_iff.mp he'
  have hnat : ∑ e ∈ (nonTreeEdges d).filter (fun e => e' ∈ peelChain e), aboveCount e ≤
      peelCoercivityConst d := by
    calc
      ∑ e ∈ (nonTreeEdges d).filter (fun e => e' ∈ peelChain e), aboveCount e
          ≤ ∑ _e ∈ (nonTreeEdges d).filter (fun e => e' ∈ peelChain e), (d - 1) :=
            Finset.sum_le_sum fun e _ => aboveCount_le_pred e
      _ = ((nonTreeEdges d).filter (fun e => e' ∈ peelChain e)).card * (d - 1) := by simp
      _ ≤ 2 ^ (d - 2) * (d - 1) := Nat.mul_le_mul_right _ (peelDescendants_card_le e' hne')
      _ = peelCoercivityConst d := Nat.mul_comm _ _
  exact_mod_cast hnat

/-- Sharp 4D double-sum rearrangement lemma with constant **`8`**. -/
lemma peelChain_double_sum_le_4 (f : HypercubeE 4 → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e ∈ nonTreeEdges 4, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' ≤
      8 * ∑ e' ∈ nonTreeEdges 4, f e' := by
  have hrewrite :
      ∑ e ∈ nonTreeEdges 4, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' =
        ∑ e' ∈ nonTreeEdges 4,
          (∑ e ∈ (nonTreeEdges 4).filter (fun e => e' ∈ peelChain e), (aboveCount e : ℝ)) * f e' := by
    calc
      ∑ e ∈ nonTreeEdges 4, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e'
          = ∑ e ∈ nonTreeEdges 4, ∑ e' ∈ nonTreeEdges 4,
              if e' ∈ peelChain e then (aboveCount e : ℝ) * f e' else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext e'
              simp only [Finset.mem_filter, mem_nonTreeEdges_iff]
              exact ⟨fun h => ⟨mem_peelChain_nonTree h, h⟩, fun h => h.2⟩
      _ = ∑ e' ∈ nonTreeEdges 4, ∑ e ∈ nonTreeEdges 4,
              if e' ∈ peelChain e then (aboveCount e : ℝ) * f e' else 0 := Finset.sum_comm
      _ = ∑ e' ∈ nonTreeEdges 4,
              (∑ e ∈ (nonTreeEdges 4).filter (fun e => e' ∈ peelChain e), (aboveCount e : ℝ)) * f e' := by
              refine Finset.sum_congr rfl fun e' _ => ?_
              rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hrewrite, Finset.mul_sum]
  refine Finset.sum_le_sum fun e' he' => ?_
  refine mul_le_mul_of_nonneg_right ?_ (hf e')
  have hnat := peelDescendants_weight_le_eight e' (mem_nonTreeEdges_iff.mp he')
  exact_mod_cast hnat

/-- Summing any nonnegative plaquette observable over the canonical peeling plaquettes is
    bounded by the sum over all plaquettes of `Q_d`. -/
lemma sum_canonicalPeelPlaq_le_sum_plaq {d : ℕ} (g : HypercubeP d → ℝ) (hg : ∀ p, 0 ≤ g p) :
    ∑ e ∈ nonTreeEdges d, (if he : ¬ isAxialTreeEdge e then g (canonicalPeelPlaq e he) else 0) ≤
      ∑ p : HypercubeP d, g p := by
  let S : Finset { e : HypercubeE d // ¬ isAxialTreeEdge e } := Finset.univ
  have hsum1 :
      ∑ e ∈ nonTreeEdges d, (if he : ¬ isAxialTreeEdge e then g (canonicalPeelPlaq e he) else 0) =
        ∑ e : { e : HypercubeE d // ¬ isAxialTreeEdge e }, g (canonicalPeelPlaq e.1 e.2) := by
    refine Finset.sum_bij (fun e he => ⟨e, mem_nonTreeEdges_iff.mp he⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x _; exact ⟨x.1, mem_nonTreeEdges_iff.mpr x.2, rfl⟩
    · intro e he; simp [mem_nonTreeEdges_iff.mp he]
  rw [hsum1]
  let φ : { e : HypercubeE d // ¬ isAxialTreeEdge e } → HypercubeP d :=
    fun e => canonicalPeelPlaq e.1 e.2
  have hinj : Function.Injective φ := by
    intro a b h
    exact Subtype.ext (canonicalPeelPlaq_injective a.2 b.2 h)
  have himg : ∑ e : { e : HypercubeE d // ¬ isAxialTreeEdge e }, g (φ e) =
      ∑ p ∈ Finset.univ.image φ, g p :=
    (Finset.sum_image (fun a _ b _ h => hinj h)).symm
  rw [himg]
  exact Finset.sum_le_univ_sum_of_nonneg hg

end CanonicalPeeling

-- ============================================================================
-- Section 2: Exact Global All-Field Nonlinear SU(2) Coercivity on `Q_d` & `Q_4`
-- ============================================================================

section GlobalNonlinearCoercivity

/-- Pure-imaginary `su(2) ≅ ℝ³` coordinates `(q₁, q₂, q₃)` of `U ∈ SU2Mat` via `su2ToS3`. -/
def vec3Mat (U : SU2Mat) : Fin 3 → ℝ :=
  ![(su2ToS3 U).1 1, (su2ToS3 U).1 2, (su2ToS3 U).1 3]

/-- Squared Euclidean norm on `ℝ³` (`Fin 3 → ℝ`). -/
def normSq3 (x : Fin 3 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2

/-- Euclidean inner product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Standard 3D cross product on `ℝ³` (`Fin 3 → ℝ`). -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Physical `SU(2)` chordal defect `defect(U) := 1 - (1/2) Re Tr(U) ∈ [0, 2]`. -/
noncomputable def su2Defect (U : SU2Mat) : ℝ :=
  1 - halfReTr U

lemma normSq3_nonneg (x : Fin 3 → ℝ) : 0 ≤ normSq3 x := by
  unfold normSq3; positivity

lemma normSq3_eq_sum (x : Fin 3 → ℝ) : normSq3 x = ∑ a : Fin 3, (x a) ^ 2 := by
  rw [Fin.sum_univ_three]; rfl

lemma su2Defect_nonneg (U : SU2Mat) : 0 ≤ su2Defect U := by
  unfold su2Defect
  linarith [(halfReTr_mem_Icc U).2]

lemma su2Defect_le_two (U : SU2Mat) : su2Defect U ≤ 2 := by
  unfold su2Defect
  linarith [(halfReTr_mem_Icc U).1]

lemma halfReTr_one : halfReTr (1 : SU2Mat) = 1 := by
  unfold halfReTr
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
  simp [Matrix.trace]

lemma su2Defect_one : su2Defect (1 : SU2Mat) = 0 := by
  unfold su2Defect
  rw [halfReTr_one, sub_self]

lemma halfReTr_inv (U : SU2Mat) : halfReTr U⁻¹ = halfReTr U :=
  MathIR.YM.WilsonWeakCouplingChessboardDischarge.halfReTr_inv U

/-- Exact inverse symmetry of the `SU(2)` chordal defect: `su2Defect U⁻¹ = su2Defect U`. -/
theorem su2Defect_inv (U : SU2Mat) : su2Defect U⁻¹ = su2Defect U := by
  unfold su2Defect
  rw [halfReTr_inv]

lemma halfReTr_sq_add_normSq3 (U : SU2Mat) :
    (halfReTr U) ^ 2 + normSq3 (vec3Mat U) = 1 := by
  rw [halfReTr_eq_coord0]
  have hq : (su2ToS3 U).1 0 ^ 2 + (su2ToS3 U).1 1 ^ 2 +
      (su2ToS3 U).1 2 ^ 2 + (su2ToS3 U).1 3 ^ 2 = 1 := (su2ToS3 U).2
  change (su2ToS3 U).1 0 ^ 2 + ((su2ToS3 U).1 1 ^ 2 + (su2ToS3 U).1 2 ^ 2 + (su2ToS3 U).1 3 ^ 2) = 1
  linarith

lemma vec3Mat_inv (U : SU2Mat) : vec3Mat U⁻¹ = -vec3Mat U := by
  rcases su2Mat_entries U with ⟨_, h10, _⟩
  have hinv : U⁻¹.val = star U.val := rfl
  funext i
  fin_cases i <;>
    simp [vec3Mat, su2ToS3, hinv, Matrix.star_apply, h10]

lemma halfReTr_mul (U V : SU2Mat) :
    halfReTr (U * V) = halfReTr U * halfReTr V - dot3 (vec3Mat U) (vec3Mat V) := by
  rcases su2Mat_entries U with ⟨hU11, hU10, _⟩
  rcases su2Mat_entries V with ⟨hV11, hV10, _⟩
  rw [halfReTr_eq_coord0, halfReTr_eq_coord0, halfReTr_eq_coord0]
  change (su2ToS3 (U * V)).1 0 =
    (su2ToS3 U).1 0 * (su2ToS3 V).1 0 -
      ((su2ToS3 U).1 1 * (su2ToS3 V).1 1 +
       (su2ToS3 U).1 2 * (su2ToS3 V).1 2 +
       (su2ToS3 U).1 3 * (su2ToS3 V).1 3)
  simp only [su2ToS3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change ((U.val * V.val) 0 0).re = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, hV10]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma vec3Mat_mul (U V : SU2Mat) :
    vec3Mat (U * V) =
      halfReTr U • vec3Mat V + halfReTr V • vec3Mat U + cross3 (vec3Mat U) (vec3Mat V) := by
  rcases su2Mat_entries U with ⟨hU11, hU10, _⟩
  rcases su2Mat_entries V with ⟨hV11, hV10, _⟩
  rw [halfReTr_eq_coord0, halfReTr_eq_coord0]
  funext i
  fin_cases i
  · change ((U.val * V.val) 0 0).im = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hV10]
    simp [vec3Mat, cross3, su2ToS3, su2ToS3Homeomorph]
    ring
  · change ((U.val * V.val) 0 1).re = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hV11]
    simp [vec3Mat, cross3, su2ToS3, su2ToS3Homeomorph]
    ring
  · change ((U.val * V.val) 0 1).im = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hV11]
    simp [vec3Mat, cross3, su2ToS3, su2ToS3Homeomorph]
    ring

/-- **Exact `SU(2)` Chordal-Defect Multiplication Bound (`su2Defect_mul_le`):**
    `su2Defect (U * V) ≤ 2 * su2Defect U + 2 * su2Defect V`, proved directly from the
    exact sum-of-squares identity on `S³`. -/
theorem su2Defect_mul_le (U V : SU2Mat) :
    su2Defect (U * V) ≤ 2 * su2Defect U + 2 * su2Defect V := by
  have hU := halfReTr_sq_add_normSq3 U
  have hV := halfReTr_sq_add_normSq3 V
  have hM := halfReTr_mul U V
  unfold su2Defect
  unfold normSq3 at hU hV
  unfold dot3 at hM
  nlinarith [sq_nonneg (halfReTr U + halfReTr V - 2),
             sq_nonneg (vec3Mat U 0 - vec3Mat V 0),
             sq_nonneg (vec3Mat U 1 - vec3Mat V 1),
             sq_nonneg (vec3Mat U 2 - vec3Mat V 2)]

/-- **Exact `SU(2)` Chordal Metric Triangle Inequality (`sqrt_su2Defect_mul_le`):**
    `√(su2Defect (U * V)) ≤ √(su2Defect U) + √(su2Defect V)`. -/
theorem sqrt_su2Defect_mul_le (U V : SU2Mat) :
    Real.sqrt (su2Defect (U * V)) ≤ Real.sqrt (su2Defect U) + Real.sqrt (su2Defect V) := by
  have hU0 := su2Defect_nonneg U
  have hV0 := su2Defect_nonneg V
  have hU := halfReTr_sq_add_normSq3 U
  have hV := halfReTr_sq_add_normSq3 V
  have hM := halfReTr_mul U V
  unfold normSq3 at hU hV
  unfold dot3 at hM
  -- 4D Cauchy–Schwarz on x = (q₀ - 1, -q₁, -q₂, -q₃) and y = (1 - r₀, -r₁, -r₂, -r₃):
  let x0 := halfReTr U - 1
  let x1 := -vec3Mat U 0
  let x2 := -vec3Mat U 1
  let x3 := -vec3Mat U 2
  let y0 := 1 - halfReTr V
  let y1 := -vec3Mat V 0
  let y2 := -vec3Mat V 1
  let y3 := -vec3Mat V 2
  have hcs : (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ^ 2 ≤
      (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by
    nlinarith [sq_nonneg (x0 * y1 - x1 * y0), sq_nonneg (x0 * y2 - x2 * y0),
               sq_nonneg (x0 * y3 - x3 * y0), sq_nonneg (x1 * y2 - x2 * y1),
               sq_nonneg (x1 * y3 - x3 * y1), sq_nonneg (x2 * y3 - x3 * y2)]
  have hx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 2 * su2Defect U := by
    unfold su2Defect; dsimp [x0, x1, x2, x3]; linarith
  have hy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 2 * su2Defect V := by
    unfold su2Defect; dsimp [y0, y1, y2, y3]; linarith
  have hxy : x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 =
      su2Defect (U * V) - su2Defect U - su2Defect V := by
    unfold su2Defect; dsimp [x0, x1, x2, x3, y0, y1, y2, y3]; linarith
  rw [hx, hy, hxy] at hcs
  have hprod : (su2Defect (U * V) - su2Defect U - su2Defect V) ≤
      2 * (Real.sqrt (su2Defect U) * Real.sqrt (su2Defect V)) := by
    have hsq : (2 * (Real.sqrt (su2Defect U) * Real.sqrt (su2Defect V))) ^ 2 =
        4 * (su2Defect U * su2Defect V) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt hV0]; ring
    have hnonneg : 0 ≤ 2 * (Real.sqrt (su2Defect U) * Real.sqrt (su2Defect V)) := by positivity
    nlinarith
  have hmain : su2Defect (U * V) ≤ (Real.sqrt (su2Defect U) + Real.sqrt (su2Defect V)) ^ 2 := by
    have hsq : (Real.sqrt (su2Defect U) + Real.sqrt (su2Defect V)) ^ 2 =
        su2Defect U + su2Defect V + 2 * (Real.sqrt (su2Defect U) * Real.sqrt (su2Defect V)) := by
      rw [add_sq, Real.sq_sqrt hU0, Real.sq_sqrt hV0]; ring
    linarith
  have hnonneg : 0 ≤ Real.sqrt (su2Defect U) + Real.sqrt (su2Defect V) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hmain

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma sqrt_su2Defect_le_peelChain {d : ℕ}
    (U : LinkConfig (hypercubeLattice d))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges d, U t = 1)
    (e : HypercubeE d) :
    Real.sqrt (su2Defect (U e)) ≤
      ∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          Real.sqrt (su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he')))
        else 0 := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he]
    have hnotmem : e ∉ peelChain (peelParent e he) := by
      intro hmem
      exact not_lt_of_ge (mem_peelChain_aboveCount_le hmem) (aboveCount_peelParent_lt e he)
    rw [Finset.sum_insert hnotmem, dif_pos he]
    have hhol := plaqHolonomy_canonicalPeelPlaq_of_axial U hU e he
    have hUe : U e =
        (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he))⁻¹ *
          U (peelParent e he) := by
      rw [hhol, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hstep : Real.sqrt (su2Defect (U e)) ≤
        Real.sqrt (su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he))) +
          Real.sqrt (su2Defect (U (peelParent e he))) := by
      rw [hUe]
      simpa [su2Defect_inv] using
        sqrt_su2Defect_mul_le
          (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e he))⁻¹
          (U (peelParent e he))
    exact hstep.trans (add_le_add le_rfl (sqrt_su2Defect_le_peelChain U hU (peelParent e he)))
  · have htree : e ∈ hypercubeAxialTreeEdges d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp he⟩
    rw [hU e htree, su2Defect_one, Real.sqrt_zero, peelChain_of_tree (not_not.mp he),
      Finset.sum_empty]
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

/-- **Per-Link Nonlinear Peeling Chain Coercivity (`hypercube_axial_link_defect_le_peel_chain`):**
    For EVERY `d : ℕ`, EVERY axial-gauge configuration `U`, and EVERY link `e`,
    `su2Defect (U e)` is bounded by `aboveCount e` times the sum of plaquette defects along
    the peeling chain `peelChain e` (at most `d - 1` plaquettes; at most `3` on `Q_4`). -/
theorem hypercube_axial_link_defect_le_peel_chain {d : ℕ}
    (U : LinkConfig (hypercubeLattice d))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges d, U t = 1)
    (e : HypercubeE d) :
    su2Defect (U e) ≤
      (aboveCount e : ℝ) *
        ∑ e' ∈ peelChain e,
          if he' : ¬ isAxialTreeEdge e' then
            su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he'))
          else 0 := by
  have hsqrt := sqrt_su2Defect_le_peelChain U hU e
  have hsq : su2Defect (U e) ≤
      (∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          Real.sqrt (su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he')))
        else 0) ^ 2 := by
    rw [← Real.sq_sqrt (su2Defect_nonneg (U e))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := peelChain e)
    (f := fun e' =>
      if he' : ¬ isAxialTreeEdge e' then
        Real.sqrt (su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he')))
      else 0)
  rw [peelChain_card] at hcs
  have hsum_eq :
      ∑ e' ∈ peelChain e,
        (if he' : ¬ isAxialTreeEdge e' then
          Real.sqrt (su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he')))
        else 0) ^ 2 =
      ∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he'))
        else 0 := by
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases he' : ¬ isAxialTreeEdge e'
    · rw [dif_pos he', dif_pos he']; exact Real.sq_sqrt (su2Defect_nonneg _)
    · rw [dif_neg he', dif_neg he']; norm_num
  rw [hsum_eq] at hcs
  exact hsq.trans hcs

/-- **Global All-Field Nonlinear `SU(2)` Wilson Coercivity on `Q_d`
    (`hypercube_global_nonlinear_wilson_coercivity`):**
    For EVERY dimension `d : ℕ` and EVERY axial-gauge configuration `U` (with NO small-field
    assumption),
    `∑ e ∈ nonTreeEdges d, su2Defect (U e) ≤ peelCoercivityConst d * ∑ p : HypercubeP d, su2Defect (plaqHolonomy U p)`. -/
theorem hypercube_global_nonlinear_wilson_coercivity (d : ℕ)
    (U : LinkConfig (hypercubeLattice d))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges d, U t = 1) :
    ∑ e ∈ nonTreeEdges d, su2Defect (U e) ≤
      (peelCoercivityConst d : ℝ) *
        ∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) U p) := by
  let f : HypercubeE d → ℝ := fun e' =>
    if he' : ¬ isAxialTreeEdge e' then
      su2Defect (plaqHolonomy (L := hypercubeLattice d) U (canonicalPeelPlaq e' he'))
    else 0
  have hf : ∀ e', 0 ≤ f e' := fun e' => by
    dsimp [f]
    by_cases he' : ¬ isAxialTreeEdge e'
    · rw [dif_pos he']; exact su2Defect_nonneg _
    · rw [dif_neg he']
  calc
    ∑ e ∈ nonTreeEdges d, su2Defect (U e)
        ≤ ∑ e ∈ nonTreeEdges d, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' :=
          Finset.sum_le_sum fun e _ => hypercube_axial_link_defect_le_peel_chain U hU e
    _ ≤ (peelCoercivityConst d : ℝ) * ∑ e' ∈ nonTreeEdges d, f e' :=
          peelChain_double_sum_le f hf
    _ ≤ (peelCoercivityConst d : ℝ) *
          ∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) U p) :=
          mul_le_mul_of_nonneg_left
            (sum_canonicalPeelPlaq_le_sum_plaq
              (fun p => su2Defect (plaqHolonomy (L := hypercubeLattice d) U p))
              (fun _ => su2Defect_nonneg _))
            (Nat.cast_nonneg _)

/-- **Sharp 4D Global All-Field Nonlinear `SU(2)` Coercivity (`C_peel 4 = 8`):**
    On the 4D unit hypercube `hypercubeLattice 4` (17 physical links, 24 plaquettes),
    for EVERY axial-gauge configuration `U`,
    `∑ e ∈ nonTreeEdges 4, su2Defect (U e) ≤ 8 * ∑ p : HypercubeP 4, su2Defect (plaqHolonomy U p)`. -/
theorem hypercube_4d_global_nonlinear_wilson_coercivity
    (U : LinkConfig (hypercubeLattice 4))
    (hU : ∀ t ∈ hypercubeAxialTreeEdges 4, U t = 1) :
    ∑ e ∈ nonTreeEdges 4, su2Defect (U e) ≤
      8 * ∑ p : HypercubeP 4, su2Defect (plaqHolonomy (L := hypercubeLattice 4) U p) := by
  let f : HypercubeE 4 → ℝ := fun e' =>
    if he' : ¬ isAxialTreeEdge e' then
      su2Defect (plaqHolonomy (L := hypercubeLattice 4) U (canonicalPeelPlaq e' he'))
    else 0
  have hf : ∀ e', 0 ≤ f e' := fun e' => by
    dsimp [f]
    by_cases he' : ¬ isAxialTreeEdge e'
    · rw [dif_pos he']; exact su2Defect_nonneg _
    · rw [dif_neg he']
  calc
    ∑ e ∈ nonTreeEdges 4, su2Defect (U e)
        ≤ ∑ e ∈ nonTreeEdges 4, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' :=
          Finset.sum_le_sum fun e _ => hypercube_axial_link_defect_le_peel_chain U hU e
    _ ≤ 8 * ∑ e' ∈ nonTreeEdges 4, f e' :=
          peelChain_double_sum_le_4 f hf
    _ ≤ 8 * ∑ p : HypercubeP 4, su2Defect (plaqHolonomy (L := hypercubeLattice 4) U p) :=
          mul_le_mul_of_nonneg_left
            (sum_canonicalPeelPlaq_le_sum_plaq
              (fun p => su2Defect (plaqHolonomy (L := hypercubeLattice 4) U p))
              (fun _ => su2Defect_nonneg _))
            (by norm_num)

lemma wilsonAction_defect_identity (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) :
    (Fintype.card L.P : ℝ) * β - wilsonAction L β U =
      β * ∑ p : L.P, su2Defect (plaqHolonomy U p) := by
  unfold wilsonAction su2Defect halfReTr su2ReTr
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_sub, ← Finset.sum_div]
  ring

/-- **4D `SU(2)` Wilson Action Global All-Field Coercivity
    (`hypercube_4d_wilson_action_global_coercivity`):**
    For EVERY `β ≥ 0` and EVERY link configuration `U : LinkConfig (hypercubeLattice 4)`
    (no small-field assumption), the axial-gauge-fixed physical link defects are globally
    coerced by the nonnegative 4D Wilson defect action `24 * β - wilsonAction (hypercubeLattice 4) β U`
    with explicit constant **`C_peel 4 = 8`**. -/
theorem hypercube_4d_wilson_action_global_coercivity (β : ℝ) (hβ : 0 ≤ β)
    (U : LinkConfig (hypercubeLattice 4)) :
    β * (∑ e ∈ nonTreeEdges 4, su2Defect (axialFix (hypercubeAxialTree 4) U e)) ≤
      8 * (24 * β - wilsonAction (hypercubeLattice 4) β U) := by
  have hcard : (Fintype.card (hypercubeLattice 4).P : ℝ) = 24 := by
    exact_mod_cast hypercubeP_card 4 (by norm_num)
  have hact : 24 * β - wilsonAction (hypercubeLattice 4) β U =
      β * ∑ p : HypercubeP 4,
        su2Defect (plaqHolonomy (L := hypercubeLattice 4) (axialFix (hypercubeAxialTree 4) U) p) := by
    rw [← wilsonAction_axialFix (hypercubeLattice 4) (hypercubeAxialTree 4) β U, ← hcard]
    exact wilsonAction_defect_identity (hypercubeLattice 4) β (axialFix (hypercubeAxialTree 4) U)
  rw [hact]
  have hax : ∀ t ∈ hypercubeAxialTreeEdges 4, axialFix (hypercubeAxialTree 4) U t = 1 :=
    fun t ht => axialFix_eq_one_on_tree (hypercubeAxialTree 4) U ht
  have hcoerc := hypercube_4d_global_nonlinear_wilson_coercivity (axialFix (hypercubeAxialTree 4) U) hax
  calc
    β * ∑ e ∈ nonTreeEdges 4, su2Defect (axialFix (hypercubeAxialTree 4) U e)
        ≤ β * (8 * ∑ p : HypercubeP 4,
            su2Defect (plaqHolonomy (L := hypercubeLattice 4) (axialFix (hypercubeAxialTree 4) U) p)) :=
          mul_le_mul_of_nonneg_left hcoerc hβ
    _ = 8 * (β * ∑ p : HypercubeP 4,
            su2Defect (plaqHolonomy (L := hypercubeLattice 4) (axialFix (hypercubeAxialTree 4) U) p)) := by
          ring

end GlobalNonlinearCoercivity

-- ============================================================================
-- Section 3: Exact Linearized Discrete Hodge / Yang–Mills Spectral Gap on `Q_d` & `Q_4`
-- ============================================================================

section LinearizedHodgeSpectralGap

/-- Linearized `su(2)` plaquette curvature `d₁ A (p) = A(e₁) + A(e₂) - A(e₃) - A(e₄)`
    matching the exact orientation of `hypercubePlaq p`. -/
def linPlaqCurv (d : ℕ) (A : HypercubeE d → (Fin 3 → ℝ)) (p : HypercubeP d) : Fin 3 → ℝ :=
  A (hypercubePlaq p).e₁.edge + A (hypercubePlaq p).e₂.edge -
    A (hypercubePlaq p).e₃.edge - A (hypercubePlaq p).e₄.edge

/-- **Exact Linearized Axial-Gauge Peeling Identity:**
    For every axial-gauge Lie-algebra field `A` (`∀ t ∈ hypercubeAxialTreeEdges d, A t = 0`),
    `linPlaqCurv d A (canonicalPeelPlaq e he) = A (peelParent e he) - A e`. -/
theorem linPlaqCurv_canonicalPeelPlaq_of_axial {d : ℕ}
    (A : HypercubeE d → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges d, A t = 0)
    (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    linPlaqCurv d A (canonicalPeelPlaq e he) = A (peelParent e he) - A e := by
  rcases canonicalPeelPlaq_tree_edges e he with ⟨he₂, he₄, he₃, he₁, _⟩
  unfold linPlaqCurv
  rw [he₁, he₃, hA _ he₂, hA _ he₄, add_zero, sub_zero]

private lemma abs_axial_field_le_peelChain {d : ℕ}
    (A : HypercubeE d → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges d, A t = 0)
    (e : HypercubeE d) (a : Fin 3) :
    |A e a| ≤
      ∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          |linPlaqCurv d A (canonicalPeelPlaq e' he') a|
        else 0 := by
  by_cases he : ¬ isAxialTreeEdge e
  · rw [peelChain_of_nonTree he]
    have hnotmem : e ∉ peelChain (peelParent e he) := by
      intro hmem
      exact not_lt_of_ge (mem_peelChain_aboveCount_le hmem) (aboveCount_peelParent_lt e he)
    rw [Finset.sum_insert hnotmem, dif_pos he]
    have hcurv := congrFun (linPlaqCurv_canonicalPeelPlaq_of_axial A hA e he) a
    simp only [Pi.sub_apply] at hcurv
    have hAe : A e a = A (peelParent e he) a - linPlaqCurv d A (canonicalPeelPlaq e he) a := by
      linarith
    have htri : |A e a| ≤
        |linPlaqCurv d A (canonicalPeelPlaq e he) a| + |A (peelParent e he) a| := by
      rw [hAe]
      calc
        |A (peelParent e he) a - linPlaqCurv d A (canonicalPeelPlaq e he) a|
            ≤ |A (peelParent e he) a| + |linPlaqCurv d A (canonicalPeelPlaq e he) a| :=
              abs_sub _ _
        _ = |linPlaqCurv d A (canonicalPeelPlaq e he) a| + |A (peelParent e he) a| := add_comm _ _
    exact htri.trans (add_le_add le_rfl (abs_axial_field_le_peelChain A hA (peelParent e he) a))
  · have htree : e ∈ hypercubeAxialTreeEdges d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp he⟩
    rw [hA e htree, Pi.zero_apply, abs_zero, peelChain_of_tree (not_not.mp he), Finset.sum_empty]
termination_by aboveCount e
decreasing_by exact aboveCount_peelParent_lt e he

private lemma sq_axial_field_le_peelChain {d : ℕ}
    (A : HypercubeE d → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges d, A t = 0)
    (e : HypercubeE d) (a : Fin 3) :
    (A e a) ^ 2 ≤
      (aboveCount e : ℝ) *
        ∑ e' ∈ peelChain e,
          if he' : ¬ isAxialTreeEdge e' then
            (linPlaqCurv d A (canonicalPeelPlaq e' he') a) ^ 2
          else 0 := by
  have habs := abs_axial_field_le_peelChain A hA e a
  have hsq : (A e a) ^ 2 ≤
      (∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          |linPlaqCurv d A (canonicalPeelPlaq e' he') a|
        else 0) ^ 2 := by
    rw [← sq_abs (A e a)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := peelChain e)
    (f := fun e' =>
      if he' : ¬ isAxialTreeEdge e' then
        |linPlaqCurv d A (canonicalPeelPlaq e' he') a|
      else 0)
  rw [peelChain_card] at hcs
  have hsum_eq :
      ∑ e' ∈ peelChain e,
        (if he' : ¬ isAxialTreeEdge e' then
          |linPlaqCurv d A (canonicalPeelPlaq e' he') a|
        else 0) ^ 2 =
      ∑ e' ∈ peelChain e,
        if he' : ¬ isAxialTreeEdge e' then
          (linPlaqCurv d A (canonicalPeelPlaq e' he') a) ^ 2
        else 0 := by
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases he' : ¬ isAxialTreeEdge e'
    · rw [dif_pos he', dif_pos he']; exact sq_abs _
    · rw [dif_neg he', dif_neg he']; norm_num
  rw [hsum_eq] at hcs
  exact hsq.trans hcs

/-- **Exact Linearized Discrete Hodge / Yang–Mills Coercivity on `Q_d`
    (`hypercube_linearized_ym_hodge_coercivity`):**
    For EVERY dimension `d : ℕ` and EVERY axial-gauge `su(2)` field `A`,
    `∑ e ∈ nonTreeEdges d, ∑ a : Fin 3, (A e a)^2 ≤ peelCoercivityConst d * ∑ p : HypercubeP d, ∑ a : Fin 3, (linPlaqCurv d A p a)^2`. -/
theorem hypercube_linearized_ym_hodge_coercivity (d : ℕ)
    (A : HypercubeE d → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges d, A t = 0) :
    ∑ e ∈ nonTreeEdges d, ∑ a : Fin 3, (A e a) ^ 2 ≤
      (peelCoercivityConst d : ℝ) *
        ∑ p : HypercubeP d, ∑ a : Fin 3, (linPlaqCurv d A p a) ^ 2 := by
  have hlhs : ∑ e ∈ nonTreeEdges d, ∑ a : Fin 3, (A e a) ^ 2 =
      ∑ a : Fin 3, ∑ e ∈ nonTreeEdges d, (A e a) ^ 2 := Finset.sum_comm
  have hrhs : ∑ p : HypercubeP d, ∑ a : Fin 3, (linPlaqCurv d A p a) ^ 2 =
      ∑ a : Fin 3, ∑ p : HypercubeP d, (linPlaqCurv d A p a) ^ 2 := Finset.sum_comm
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  let f : HypercubeE d → ℝ := fun e' =>
    if he' : ¬ isAxialTreeEdge e' then
      (linPlaqCurv d A (canonicalPeelPlaq e' he') a) ^ 2
    else 0
  have hf : ∀ e', 0 ≤ f e' := fun e' => by
    dsimp [f]; split_ifs <;> positivity
  calc
    ∑ e ∈ nonTreeEdges d, (A e a) ^ 2
        ≤ ∑ e ∈ nonTreeEdges d, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' :=
          Finset.sum_le_sum fun e _ => sq_axial_field_le_peelChain A hA e a
    _ ≤ (peelCoercivityConst d : ℝ) * ∑ e' ∈ nonTreeEdges d, f e' :=
          peelChain_double_sum_le f hf
    _ ≤ (peelCoercivityConst d : ℝ) * ∑ p : HypercubeP d, (linPlaqCurv d A p a) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_canonicalPeelPlaq_le_sum_plaq
              (fun p => (linPlaqCurv d A p a) ^ 2)
              (fun _ => sq_nonneg _))
            (Nat.cast_nonneg _)

/-- **Sharp 4D Linearized Yang–Mills Spectral Gap (`λ_min ≥ 1 / 8`):**
    On the 17 physical links (51 real coordinates) of `hypercubeLattice 4`, the linearized
    Yang–Mills Gram form `⟨A, d₁ᵀ d₁ A⟩ = ∑ p, ‖linPlaqCurv 4 A p‖²` is strictly positive
    definite with explicit spectral gap lower bound `λ_min ≥ 1 / 8`. -/
theorem hypercube_4d_linearized_ym_spectral_gap
    (A : HypercubeE 4 → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges 4, A t = 0) :
    (1 / 8 : ℝ) * (∑ e ∈ nonTreeEdges 4, ∑ a : Fin 3, (A e a) ^ 2) ≤
      ∑ p : HypercubeP 4, ∑ a : Fin 3, (linPlaqCurv 4 A p a) ^ 2 := by
  have h8 : ∑ e ∈ nonTreeEdges 4, ∑ a : Fin 3, (A e a) ^ 2 ≤
      8 * ∑ p : HypercubeP 4, ∑ a : Fin 3, (linPlaqCurv 4 A p a) ^ 2 := by
    have hlhs : ∑ e ∈ nonTreeEdges 4, ∑ a : Fin 3, (A e a) ^ 2 =
        ∑ a : Fin 3, ∑ e ∈ nonTreeEdges 4, (A e a) ^ 2 := Finset.sum_comm
    have hrhs : ∑ p : HypercubeP 4, ∑ a : Fin 3, (linPlaqCurv 4 A p a) ^ 2 =
        ∑ a : Fin 3, ∑ p : HypercubeP 4, (linPlaqCurv 4 A p a) ^ 2 := Finset.sum_comm
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    let f : HypercubeE 4 → ℝ := fun e' =>
      if he' : ¬ isAxialTreeEdge e' then
        (linPlaqCurv 4 A (canonicalPeelPlaq e' he') a) ^ 2
      else 0
    have hf : ∀ e', 0 ≤ f e' := fun e' => by
      dsimp [f]; split_ifs <;> positivity
    calc
      ∑ e ∈ nonTreeEdges 4, (A e a) ^ 2
          ≤ ∑ e ∈ nonTreeEdges 4, (aboveCount e : ℝ) * ∑ e' ∈ peelChain e, f e' :=
            Finset.sum_le_sum fun e _ => sq_axial_field_le_peelChain A hA e a
      _ ≤ 8 * ∑ e' ∈ nonTreeEdges 4, f e' :=
            peelChain_double_sum_le_4 f hf
      _ ≤ 8 * ∑ p : HypercubeP 4, (linPlaqCurv 4 A p a) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_canonicalPeelPlaq_le_sum_plaq
                (fun p => (linPlaqCurv 4 A p a) ^ 2)
                (fun _ => sq_nonneg _))
              (by norm_num)
  linarith

end LinearizedHodgeSpectralGap

-- ============================================================================
-- Section 4: Small-Field Nonlinear-to-Quadratic Action & S³-Chart Jacobian Bounds
-- ============================================================================

section SmallFieldComparison

/-- Northern-hemisphere `S³` chart `projSU2 : (Fin 3 → ℝ) → SU2Mat`:
    for `‖a‖² ≤ 1`, maps `a ↦ s3ToSU2 (√(1 - ‖a‖²), a₀, a₁, a₂)` (and `1` outside the ball). -/
noncomputable def projSU2 (a : Fin 3 → ℝ) : SU2Mat :=
  if h : normSq3 a ≤ 1 then
    s3ToSU2 ⟨![Real.sqrt (1 - normSq3 a), a 0, a 1, a 2], by
      unfold sqNorm4
      unfold normSq3 at h ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sq_sqrt (by linarith)]
      ring⟩
  else 1

lemma projSU2_zero : projSU2 0 = 1 := by
  have h0 : normSq3 (0 : Fin 3 → ℝ) ≤ 1 := by unfold normSq3; norm_num
  unfold projSU2
  rw [dif_pos h0]
  apply SU2Mat.ext
  change (s3ToSU2 _).val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [s3ToSU2, normSq3]

lemma halfReTr_projSU2 {a : Fin 3 → ℝ} (ha : normSq3 a ≤ 1) :
    halfReTr (projSU2 a) = Real.sqrt (1 - normSq3 a) := by
  unfold projSU2
  rw [dif_pos ha, halfReTr_eq_coord0]
  change (su2ToS3 (s3ToSU2 _)).1 0 = _
  have hrinv := su2ToS3Homeomorph.right_inv ⟨![Real.sqrt (1 - normSq3 a), a 0, a 1, a 2], by
    unfold sqNorm4
    unfold normSq3 at ha ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by linarith)]
    ring⟩
  exact congrFun (congrArg Subtype.val hrinv) 0

lemma vec3Mat_projSU2 {a : Fin 3 → ℝ} (ha : normSq3 a ≤ 1) :
    vec3Mat (projSU2 a) = a := by
  unfold projSU2
  rw [dif_pos ha]
  have hrinv := su2ToS3Homeomorph.right_inv ⟨![Real.sqrt (1 - normSq3 a), a 0, a 1, a 2], by
    unfold sqNorm4
    unfold normSq3 at ha ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by linarith)]
    ring⟩
  have hcoord : ∀ k : Fin 4, (su2ToS3 (s3ToSU2 ⟨![Real.sqrt (1 - normSq3 a), a 0, a 1, a 2], _⟩)).1 k =
      (![Real.sqrt (1 - normSq3 a), a 0, a 1, a 2] : Fin 4 → ℝ) k :=
    fun k => congrFun (congrArg Subtype.val hrinv) k
  funext i
  fin_cases i
  · simpa [vec3Mat] using hcoord 1
  · simpa [vec3Mat] using hcoord 2
  · simpa [vec3Mat] using hcoord 3

private lemma lagrange_3d (x y : Fin 3 → ℝ) :
    normSq3 (cross3 x y) + (dot3 x y) ^ 2 = normSq3 x * normSq3 y := by
  unfold normSq3 cross3 dot3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma sqrt_normSq3_cross3_le (x y : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (cross3 x y)) ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) := by
  rw [← Real.sqrt_mul (normSq3_nonneg x)]
  exact Real.sqrt_le_sqrt (by nlinarith [lagrange_3d x y, sq_nonneg (dot3 x y)])

private lemma abs_dot3_le (x y : Fin 3 → ℝ) :
    |dot3 x y| ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (normSq3_nonneg x)]
  exact Real.sqrt_le_sqrt (by nlinarith [lagrange_3d x y, normSq3_nonneg (cross3 x y)])

private lemma sqrt_normSq3_add_le (x y : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (x + y)) ≤ Real.sqrt (normSq3 x) + Real.sqrt (normSq3 y) := by
  have hnonneg : 0 ≤ Real.sqrt (normSq3 x) + Real.sqrt (normSq3 y) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  have hexp : normSq3 (x + y) = normSq3 x + 2 * dot3 x y + normSq3 y := by
    unfold normSq3 dot3; simp only [Pi.add_apply]; ring
  have hdot : dot3 x y ≤ Real.sqrt (normSq3 x) * Real.sqrt (normSq3 y) :=
    (le_abs_self _).trans (abs_dot3_le x y)
  have hsqx : Real.sqrt (normSq3 x) ^ 2 = normSq3 x := Real.sq_sqrt (normSq3_nonneg x)
  have hsqy : Real.sqrt (normSq3 y) ^ 2 = normSq3 y := Real.sq_sqrt (normSq3_nonneg y)
  nlinarith

private lemma sqrt_normSq3_smul (c : ℝ) (x : Fin 3 → ℝ) :
    Real.sqrt (normSq3 (c • x)) = |c| * Real.sqrt (normSq3 x) := by
  have h : normSq3 (c • x) = c ^ 2 * normSq3 x := by
    unfold normSq3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma su2Defect_le_normSq3_of_nonneg {U : SU2Mat} (hpos : 0 ≤ halfReTr U) :
    su2Defect U ≤ normSq3 (vec3Mat U) := by
  have h := halfReTr_sq_add_normSq3 U
  have hle : halfReTr U ≤ 1 := (halfReTr_mem_Icc U).2
  unfold su2Defect
  nlinarith

private lemma su2Defect_sub_half_normSq3 (U : SU2Mat) :
    su2Defect U - (1 / 2 : ℝ) * normSq3 (vec3Mat U) = (1 / 2 : ℝ) * (su2Defect U) ^ 2 := by
  have h := halfReTr_sq_add_normSq3 U
  unfold su2Defect
  linarith

private lemma sqrt_normSq3_vec3Mat_mul_sub_add (U V : SU2Mat) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hU0 : 0 ≤ halfReTr U) (hV0 : 0 ≤ halfReTr V)
    (hU : normSq3 (vec3Mat U) ≤ R₁ ^ 2) (hV : normSq3 (vec3Mat V) ≤ R₂ ^ 2) :
    Real.sqrt (normSq3 (vec3Mat (U * V) - (vec3Mat U + vec3Mat V))) ≤
      R₁ * R₂ * (1 + R₁ + R₂) := by
  have hdev : vec3Mat (U * V) - (vec3Mat U + vec3Mat V) =
      ((-su2Defect U) • vec3Mat V + (-su2Defect V) • vec3Mat U) +
        cross3 (vec3Mat U) (vec3Mat V) := by
    rw [vec3Mat_mul]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, su2Defect]
    ring
  rw [hdev]
  have hnU : Real.sqrt (normSq3 (vec3Mat U)) ≤ R₁ := by
    rw [← Real.sqrt_sq hR₁]; exact Real.sqrt_le_sqrt hU
  have hnV : Real.sqrt (normSq3 (vec3Mat V)) ≤ R₂ := by
    rw [← Real.sqrt_sq hR₂]; exact Real.sqrt_le_sqrt hV
  have hdU : su2Defect U ≤ R₁ ^ 2 := (su2Defect_le_normSq3_of_nonneg hU0).trans hU
  have hdV : su2Defect V ≤ R₂ ^ 2 := (su2Defect_le_normSq3_of_nonneg hV0).trans hV
  have h1 := sqrt_normSq3_add_le
    ((-su2Defect U) • vec3Mat V + (-su2Defect V) • vec3Mat U)
    (cross3 (vec3Mat U) (vec3Mat V))
  have h2 := sqrt_normSq3_add_le
    ((-su2Defect U) • vec3Mat V) ((-su2Defect V) • vec3Mat U)
  have h3 := sqrt_normSq3_cross3_le (vec3Mat U) (vec3Mat V)
  rw [sqrt_normSq3_smul, sqrt_normSq3_smul, abs_neg, abs_neg,
    abs_of_nonneg (su2Defect_nonneg U), abs_of_nonneg (su2Defect_nonneg V)] at h2
  have hm1 : su2Defect U * Real.sqrt (normSq3 (vec3Mat V)) ≤ R₁ ^ 2 * R₂ :=
    mul_le_mul hdU hnV (Real.sqrt_nonneg _) (sq_nonneg R₁)
  have hm2 : su2Defect V * Real.sqrt (normSq3 (vec3Mat U)) ≤ R₂ ^ 2 * R₁ :=
    mul_le_mul hdV hnU (Real.sqrt_nonneg _) (sq_nonneg R₂)
  have hm3 : Real.sqrt (normSq3 (vec3Mat U)) * Real.sqrt (normSq3 (vec3Mat V)) ≤ R₁ * R₂ :=
    mul_le_mul hnU hnV (Real.sqrt_nonneg _) hR₁
  linarith

private lemma plaq4_small_field_dev (u₁ u₂ u₃ u₄ : SU2Mat) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 16)
    (hp₁ : 0 ≤ halfReTr u₁) (hp₂ : 0 ≤ halfReTr u₂)
    (hp₃ : 0 ≤ halfReTr u₃) (hp₄ : 0 ≤ halfReTr u₄)
    (h₁ : normSq3 (vec3Mat u₁) ≤ r ^ 2) (h₂ : normSq3 (vec3Mat u₂) ≤ r ^ 2)
    (h₃ : normSq3 (vec3Mat u₃) ≤ r ^ 2) (h₄ : normSq3 (vec3Mat u₄) ≤ r ^ 2) :
    su2Defect (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) ≤ 16 * r ^ 2 ∧
    Real.sqrt (normSq3 (vec3Mat (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) -
      (vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄))) ≤ 22 * r ^ 2 := by
  have hd₁ : su2Defect u₁ ≤ r ^ 2 := (su2Defect_le_normSq3_of_nonneg hp₁).trans h₁
  have hd₂ : su2Defect u₂ ≤ r ^ 2 := (su2Defect_le_normSq3_of_nonneg hp₂).trans h₂
  have hd₃ : su2Defect u₃ ≤ r ^ 2 := (su2Defect_le_normSq3_of_nonneg hp₃).trans h₃
  have hd₄ : su2Defect u₄ ≤ r ^ 2 := (su2Defect_le_normSq3_of_nonneg hp₄).trans h₄
  have hs₁ : Real.sqrt (su2Defect u₁) ≤ r := by
    rw [← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hd₁
  have hs₂ : Real.sqrt (su2Defect u₂) ≤ r := by
    rw [← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hd₂
  have hs₃ : Real.sqrt (su2Defect u₃⁻¹) ≤ r := by
    rw [su2Defect_inv, ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hd₃
  have hs₄ : Real.sqrt (su2Defect u₄⁻¹) ≤ r := by
    rw [su2Defect_inv, ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt hd₄
  have hs12 : Real.sqrt (su2Defect (u₁ * u₂)) ≤ 2 * r :=
    (sqrt_su2Defect_mul_le u₁ u₂).trans (by linarith)
  have hs34 : Real.sqrt (su2Defect (u₃⁻¹ * u₄⁻¹)) ≤ 2 * r :=
    (sqrt_su2Defect_mul_le u₃⁻¹ u₄⁻¹).trans (by linarith)
  have hassoc : u₁ * u₂ * u₃⁻¹ * u₄⁻¹ = (u₁ * u₂) * (u₃⁻¹ * u₄⁻¹) := by simp [mul_assoc]
  have hsall : Real.sqrt (su2Defect (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)) ≤ 4 * r := by
    rw [hassoc]
    exact (sqrt_su2Defect_mul_le (u₁ * u₂) (u₃⁻¹ * u₄⁻¹)).trans (by linarith)
  have hdall : su2Defect (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) ≤ 16 * r ^ 2 := by
    rw [← Real.sq_sqrt (su2Defect_nonneg _)]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsall 2
    linarith
  refine ⟨hdall, ?_⟩
  have hd12 : su2Defect (u₁ * u₂) ≤ 4 * r ^ 2 := by
    rw [← Real.sq_sqrt (su2Defect_nonneg _)]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs12 2
    linarith
  have hd34 : su2Defect (u₃⁻¹ * u₄⁻¹) ≤ 4 * r ^ 2 := by
    rw [← Real.sq_sqrt (su2Defect_nonneg _)]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs34 2
    linarith
  have hp12 : 0 ≤ halfReTr (u₁ * u₂) := by unfold su2Defect at hd12; nlinarith
  have hp34 : 0 ≤ halfReTr (u₃⁻¹ * u₄⁻¹) := by unfold su2Defect at hd34; nlinarith
  have hn12 : normSq3 (vec3Mat (u₁ * u₂)) ≤ (3 * r) ^ 2 := by
    have h := su2Defect_sub_half_normSq3 (u₁ * u₂)
    nlinarith [sq_nonneg (su2Defect (u₁ * u₂))]
  have hn34 : normSq3 (vec3Mat (u₃⁻¹ * u₄⁻¹)) ≤ (3 * r) ^ 2 := by
    have h := su2Defect_sub_half_normSq3 (u₃⁻¹ * u₄⁻¹)
    nlinarith [sq_nonneg (su2Defect (u₃⁻¹ * u₄⁻¹))]
  have hdev12 := sqrt_normSq3_vec3Mat_mul_sub_add u₁ u₂ hr0 hr0 hp₁ hp₂ h₁ h₂
  have hdev34 : Real.sqrt (normSq3 (vec3Mat (u₃⁻¹ * u₄⁻¹) - (vec3Mat u₃⁻¹ + vec3Mat u₄⁻¹))) ≤
      r * r * (1 + r + r) := by
    refine sqrt_normSq3_vec3Mat_mul_sub_add u₃⁻¹ u₄⁻¹ hr0 hr0 ?_ ?_ ?_ ?_
    · rw [halfReTr_inv]; exact hp₃
    · rw [halfReTr_inv]; exact hp₄
    · rw [vec3Mat_inv]; simpa [normSq3] using h₃
    · rw [vec3Mat_inv]; simpa [normSq3] using h₄
  have hdevAll := sqrt_normSq3_vec3Mat_mul_sub_add (u₁ * u₂) (u₃⁻¹ * u₄⁻¹)
    (by positivity) (by positivity) hp12 hp34 hn12 hn34
  have hsplit :
      vec3Mat (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) - (vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄) =
        (vec3Mat ((u₁ * u₂) * (u₃⁻¹ * u₄⁻¹)) - (vec3Mat (u₁ * u₂) + vec3Mat (u₃⁻¹ * u₄⁻¹))) +
        ((vec3Mat (u₁ * u₂) - (vec3Mat u₁ + vec3Mat u₂)) +
          (vec3Mat (u₃⁻¹ * u₄⁻¹) - (vec3Mat u₃⁻¹ + vec3Mat u₄⁻¹))) := by
    rw [hassoc, vec3Mat_inv, vec3Mat_inv]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
    ring
  rw [hsplit]
  have htri1 := sqrt_normSq3_add_le
    (vec3Mat ((u₁ * u₂) * (u₃⁻¹ * u₄⁻¹)) - (vec3Mat (u₁ * u₂) + vec3Mat (u₃⁻¹ * u₄⁻¹)))
    ((vec3Mat (u₁ * u₂) - (vec3Mat u₁ + vec3Mat u₂)) +
      (vec3Mat (u₃⁻¹ * u₄⁻¹) - (vec3Mat u₃⁻¹ + vec3Mat u₄⁻¹)))
  have htri2 := sqrt_normSq3_add_le
    (vec3Mat (u₁ * u₂) - (vec3Mat u₁ + vec3Mat u₂))
    (vec3Mat (u₃⁻¹ * u₄⁻¹) - (vec3Mat u₃⁻¹ + vec3Mat u₄⁻¹))
  nlinarith [sq_nonneg r]

/-- **Exact `O(r⁴)` Quartic Action Approximation on Every Canonical Peeling Plaquette
    (`hypercube_small_field_peel_plaq_quartic_approx`):**
    Because every `canonicalPeelPlaq` has at most 2 non-tree links, the cubic non-Abelian
    term vanishes identically (`defect (u₁ * u₃⁻¹) - (1/2) ‖a₁ - a₃‖² = (1/2) (q₁ - q₃)²`),
    yielding the exact `O(r⁴)` bound `0 ≤ defect - (1/2) ‖F‖² ≤ (1/2) r⁴`. -/
theorem hypercube_small_field_peel_plaq_quartic_approx {d : ℕ}
    (A : HypercubeE d → (Fin 3 → ℝ))
    (hA : ∀ t ∈ hypercubeAxialTreeEdges d, A t = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hbd : ∀ e : HypercubeE d, normSq3 (A e) ≤ r ^ 2)
    (e : HypercubeE d) (he : ¬ isAxialTreeEdge e) :
    0 ≤ su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) (canonicalPeelPlaq e he)) -
          (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A (canonicalPeelPlaq e he)) ∧
    su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) (canonicalPeelPlaq e he)) -
          (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A (canonicalPeelPlaq e he)) ≤
      (1 / 2 : ℝ) * r ^ 4 := by
  have hU : ∀ t ∈ hypercubeAxialTreeEdges d, (projSU2 ∘ A) t = 1 := fun t ht => by
    simp [Function.comp, hA t ht, projSU2_zero]
  rw [plaqHolonomy_canonicalPeelPlaq_of_axial (projSU2 ∘ A) hU e he,
    linPlaqCurv_canonicalPeelPlaq_of_axial A hA e he]
  let a₁ := A (peelParent e he)
  let a₃ := A e
  have h1le : normSq3 a₁ ≤ 1 := (hbd (peelParent e he)).trans (by nlinarith)
  have h3le : normSq3 a₃ ≤ 1 := (hbd e).trans (by nlinarith)
  have hq₁ : halfReTr (projSU2 a₁) = Real.sqrt (1 - normSq3 a₁) := halfReTr_projSU2 h1le
  have hq₃ : halfReTr (projSU2 a₃) = Real.sqrt (1 - normSq3 a₃) := halfReTr_projSU2 h3le
  have hv₁ : vec3Mat (projSU2 a₁) = a₁ := vec3Mat_projSU2 h1le
  have hv₃ : vec3Mat (projSU2 a₃) = a₃ := vec3Mat_projSU2 h3le
  have hid : su2Defect (projSU2 a₁ * (projSU2 a₃)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₃) =
      (1 / 2 : ℝ) * (halfReTr (projSU2 a₁) - halfReTr (projSU2 a₃)) ^ 2 := by
    have hmul := halfReTr_mul (projSU2 a₁) (projSU2 a₃)⁻¹
    rw [halfReTr_inv, vec3Mat_inv, hv₁, hv₃] at hmul
    have hsq₁ := halfReTr_sq_add_normSq3 (projSU2 a₁)
    have hsq₃ := halfReTr_sq_add_normSq3 (projSU2 a₃)
    rw [hv₁] at hsq₁
    rw [hv₃] at hsq₃
    have hdiff : normSq3 (a₁ - a₃) = normSq3 a₁ - 2 * dot3 a₁ a₃ + normSq3 a₃ := by
      unfold normSq3 dot3; simp only [Pi.sub_apply]; ring
    have hdotneg : dot3 a₁ (-a₃) = -dot3 a₁ a₃ := by
      unfold dot3; simp only [Pi.neg_apply]; ring
    unfold su2Defect
    rw [hmul, hdotneg, hdiff]
    linarith
  change 0 ≤ su2Defect (projSU2 a₁ * (projSU2 a₃)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₃) ∧
    su2Defect (projSU2 a₁ * (projSU2 a₃)⁻¹) - (1 / 2 : ℝ) * normSq3 (a₁ - a₃) ≤ (1 / 2 : ℝ) * r ^ 4
  rw [hid]
  constructor
  · positivity
  · have hq1_nonneg : 0 ≤ halfReTr (projSU2 a₁) := by rw [hq₁]; exact Real.sqrt_nonneg _
    have hq3_nonneg : 0 ≤ halfReTr (projSU2 a₃) := by rw [hq₃]; exact Real.sqrt_nonneg _
    have hd1 : 1 - halfReTr (projSU2 a₁) ≤ r ^ 2 := by
      have := su2Defect_le_normSq3_of_nonneg hq1_nonneg
      rw [hv₁] at this
      exact this.trans (hbd (peelParent e he))
    have hd3 : 1 - halfReTr (projSU2 a₃) ≤ r ^ 2 := by
      have := su2Defect_le_normSq3_of_nonneg hq3_nonneg
      rw [hv₃] at this
      exact this.trans (hbd e)
    have hle1 : halfReTr (projSU2 a₁) ≤ 1 := (halfReTr_mem_Icc _).2
    have hle3 : halfReTr (projSU2 a₃) ≤ 1 := (halfReTr_mem_Icc _).2
    have hdiff_le : |halfReTr (projSU2 a₁) - halfReTr (projSU2 a₃)| ≤ r ^ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsq_le : (halfReTr (projSU2 a₁) - halfReTr (projSU2 a₃)) ^ 2 ≤ r ^ 4 := by
      rw [← sq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
      linarith
    linarith

/-- **Small-Field Nonlinear-to-Quadratic 4D/dD Action Approximation (`O(r³)` Pointwise):**
    For all `0 ≤ r ≤ 1/16`, `β ≥ 0`, and small-field `A` with `∀ e, normSq3 (A e) ≤ r²`,
    `| β * ∑ p, su2Defect U_p - (β / 2) * ∑ p, normSq3 (linPlaqCurv d A p) | ≤ 112 * |P(Q_d)| * β * r³`
    (which is `O(1 / √β)` at weak-coupling scale `r = c / √β`, reflecting the genuine
    `O(g A² ∂A)` cubic non-Abelian Yang–Mills vertex on 3- and 4-link plaquettes). -/
theorem hypercube_small_field_action_quadratic_approx_cubic (d : ℕ)
    (A : HypercubeE d → (Fin 3 → ℝ))
    {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 16)
    (hbd : ∀ e : HypercubeE d, normSq3 (A e) ≤ r ^ 2) :
    |β * (∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p)) -
      (β / 2) * (∑ p : HypercubeP d, normSq3 (linPlaqCurv d A p))| ≤
      112 * (Fintype.card (HypercubeP d) : ℝ) * β * r ^ 3 := by
  have hrewrite :
      β * (∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p)) -
        (β / 2) * (∑ p : HypercubeP d, normSq3 (linPlaqCurv d A p)) =
      β * ∑ p : HypercubeP d,
        (su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) -
          (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A p)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg hβ]
  have hper : ∀ p : HypercubeP d,
      |su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) -
        (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A p)| ≤ 112 * r ^ 3 := by
    intro p
    let e₁ := (hypercubePlaq p).e₁.edge
    let e₂ := (hypercubePlaq p).e₂.edge
    let e₃ := (hypercubePlaq p).e₃.edge
    let e₄ := (hypercubePlaq p).e₄.edge
    let u₁ := projSU2 (A e₁)
    let u₂ := projSU2 (A e₂)
    let u₃ := projSU2 (A e₃)
    let u₄ := projSU2 (A e₄)
    have hle1 : ∀ e, normSq3 (A e) ≤ 1 := fun e => (hbd e).trans (by nlinarith)
    have hUp : plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p = u₁ * u₂ * u₃⁻¹ * u₄⁻¹ := rfl
    have hF : linPlaqCurv d A p = vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄ := by
      unfold linPlaqCurv
      rw [vec3Mat_projSU2 (hle1 e₁), vec3Mat_projSU2 (hle1 e₂),
        vec3Mat_projSU2 (hle1 e₃), vec3Mat_projSU2 (hle1 e₄)]
    rw [hUp, hF]
    have hdev := plaq4_small_field_dev u₁ u₂ u₃ u₄ hr0 hr
      (by rw [halfReTr_projSU2 (hle1 e₁)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₂)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₃)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₄)]; exact Real.sqrt_nonneg _)
      (by rw [vec3Mat_projSU2 (hle1 e₁)]; exact hbd e₁)
      (by rw [vec3Mat_projSU2 (hle1 e₂)]; exact hbd e₂)
      (by rw [vec3Mat_projSU2 (hle1 e₃)]; exact hbd e₃)
      (by rw [vec3Mat_projSU2 (hle1 e₄)]; exact hbd e₄)
    set U_p := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    set F := vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄
    set R := vec3Mat U_p - F
    have hFR : vec3Mat U_p = F + R := by funext i; simp [R]
    have hnormF : Real.sqrt (normSq3 F) ≤ 4 * r := by
      have h1 : Real.sqrt (normSq3 (vec3Mat u₁)) ≤ r := by
        rw [vec3Mat_projSU2 (hle1 e₁), ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt (hbd e₁)
      have h2 : Real.sqrt (normSq3 (vec3Mat u₂)) ≤ r := by
        rw [vec3Mat_projSU2 (hle1 e₂), ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt (hbd e₂)
      have h3 : Real.sqrt (normSq3 (-vec3Mat u₃)) ≤ r := by
        have : normSq3 (-vec3Mat u₃) = normSq3 (vec3Mat u₃) := by
          unfold normSq3; simp only [Pi.neg_apply]; ring
        rw [this, vec3Mat_projSU2 (hle1 e₃), ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt (hbd e₃)
      have h4 : Real.sqrt (normSq3 (-vec3Mat u₄)) ≤ r := by
        have : normSq3 (-vec3Mat u₄) = normSq3 (vec3Mat u₄) := by
          unfold normSq3; simp only [Pi.neg_apply]; ring
        rw [this, vec3Mat_projSU2 (hle1 e₄), ← Real.sqrt_sq hr0]; exact Real.sqrt_le_sqrt (hbd e₄)
      have hFeq : F = (vec3Mat u₁ + vec3Mat u₂) + (-vec3Mat u₃ + -vec3Mat u₄) := by
        funext i; simp only [F, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
      rw [hFeq]
      have t1 := sqrt_normSq3_add_le (vec3Mat u₁ + vec3Mat u₂) (-vec3Mat u₃ + -vec3Mat u₄)
      have t2 := sqrt_normSq3_add_le (vec3Mat u₁) (vec3Mat u₂)
      have t3 := sqrt_normSq3_add_le (-vec3Mat u₃) (-vec3Mat u₄)
      linarith
    have hnormR : Real.sqrt (normSq3 R) ≤ 22 * r ^ 2 := hdev.2
    have hRsq : normSq3 R ≤ 484 * r ^ 4 := by
      rw [← Real.sq_sqrt (normSq3_nonneg R)]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnormR 2
      linarith
    have hdot : |dot3 F R| ≤ 88 * r ^ 3 := by
      have hc := abs_dot3_le F R
      have hm := mul_le_mul hnormF hnormR (Real.sqrt_nonneg _) (by positivity)
      linarith
    have hexp : normSq3 (vec3Mat U_p) - normSq3 F = 2 * dot3 F R + normSq3 R := by
      rw [hFR]; unfold normSq3 dot3; simp only [Pi.add_apply]; ring
    have hdef := su2Defect_sub_half_normSq3 U_p
    have hdef_sq : (su2Defect U_p) ^ 2 ≤ 256 * r ^ 4 := by
      have := pow_le_pow_left₀ (su2Defect_nonneg U_p) hdev.1 2
      linarith
    have hdiff_eq : su2Defect U_p - (1 / 2 : ℝ) * normSq3 F =
        dot3 F R + (1 / 2 : ℝ) * normSq3 R + (1 / 2 : ℝ) * (su2Defect U_p) ^ 2 := by
      linarith
    rw [hdiff_eq]
    have habs_dot : -88 * r ^ 3 ≤ dot3 F R ∧ dot3 F R ≤ 88 * r ^ 3 := by
      simpa [abs_le] using hdot
    have hr4 : r ^ 4 ≤ (1 / 16 : ℝ) * r ^ 3 := by nlinarith [sq_nonneg r]
    rw [abs_le]
    constructor <;> nlinarith [normSq3_nonneg R, sq_nonneg (su2Defect U_p)]
  calc
    β * |∑ p : HypercubeP d,
        (su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) -
          (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A p))|
        ≤ β * ∑ p : HypercubeP d,
            |su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) -
              (1 / 2 : ℝ) * normSq3 (linPlaqCurv d A p)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ
    _ ≤ β * ∑ _p : HypercubeP d, (112 * r ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hper p) hβ
    _ = 112 * (Fintype.card (HypercubeP d) : ℝ) * β * r ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Two-Sided Small-Field `ε`-Quadratic + `O(r⁴)` Quartic Action Sandwich
    (`hypercube_small_field_action_quadratic_sandwich`):**
    For all `0 < ε ≤ 1`, `0 ≤ r ≤ 1/16`, `β ≥ 0`, and `∀ e, normSq3 (A e) ≤ r²`:
    `((1 - ε) * β / 2) * ∑ p, ‖F_p‖² - (242 / ε) * |P| * β * r⁴ ≤ β * ∑ p, defect U_p`
    and
    `β * ∑ p, defect U_p ≤ ((1 + ε) * β / 2) * ∑ p, ‖F_p‖² + (612 / ε) * |P| * β * r⁴`.
    At weak-coupling scale `r = c / √β`, the additive quartic remainder is **`O(1 / β)`**. -/
theorem hypercube_small_field_action_quadratic_sandwich (d : ℕ)
    (A : HypercubeE d → (Fin 3 → ℝ))
    {β r ε : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 16)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbd : ∀ e : HypercubeE d, normSq3 (A e) ≤ r ^ 2) :
    ((1 - ε) * β / 2) * (∑ p : HypercubeP d, normSq3 (linPlaqCurv d A p)) -
        (242 / ε) * (Fintype.card (HypercubeP d) : ℝ) * β * r ^ 4 ≤
      β * (∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p)) ∧
    β * (∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p)) ≤
      ((1 + ε) * β / 2) * (∑ p : HypercubeP d, normSq3 (linPlaqCurv d A p)) +
        (612 / ε) * (Fintype.card (HypercubeP d) : ℝ) * β * r ^ 4 := by
  have hper : ∀ p : HypercubeP d,
      ((1 - ε) / 2) * normSq3 (linPlaqCurv d A p) - (242 / ε) * r ^ 4 ≤
        su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) ∧
      su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) ≤
        ((1 + ε) / 2) * normSq3 (linPlaqCurv d A p) + (612 / ε) * r ^ 4 := by
    intro p
    let e₁ := (hypercubePlaq p).e₁.edge
    let e₂ := (hypercubePlaq p).e₂.edge
    let e₃ := (hypercubePlaq p).e₃.edge
    let e₄ := (hypercubePlaq p).e₄.edge
    let u₁ := projSU2 (A e₁)
    let u₂ := projSU2 (A e₂)
    let u₃ := projSU2 (A e₃)
    let u₄ := projSU2 (A e₄)
    have hle1 : ∀ e, normSq3 (A e) ≤ 1 := fun e => (hbd e).trans (by nlinarith)
    have hUp : plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p = u₁ * u₂ * u₃⁻¹ * u₄⁻¹ := rfl
    have hF : linPlaqCurv d A p = vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄ := by
      unfold linPlaqCurv
      rw [vec3Mat_projSU2 (hle1 e₁), vec3Mat_projSU2 (hle1 e₂),
        vec3Mat_projSU2 (hle1 e₃), vec3Mat_projSU2 (hle1 e₄)]
    rw [hUp, hF]
    have hdev := plaq4_small_field_dev u₁ u₂ u₃ u₄ hr0 hr
      (by rw [halfReTr_projSU2 (hle1 e₁)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₂)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₃)]; exact Real.sqrt_nonneg _)
      (by rw [halfReTr_projSU2 (hle1 e₄)]; exact Real.sqrt_nonneg _)
      (by rw [vec3Mat_projSU2 (hle1 e₁)]; exact hbd e₁)
      (by rw [vec3Mat_projSU2 (hle1 e₂)]; exact hbd e₂)
      (by rw [vec3Mat_projSU2 (hle1 e₃)]; exact hbd e₃)
      (by rw [vec3Mat_projSU2 (hle1 e₄)]; exact hbd e₄)
    set U_p := u₁ * u₂ * u₃⁻¹ * u₄⁻¹
    set F := vec3Mat u₁ + vec3Mat u₂ - vec3Mat u₃ - vec3Mat u₄
    set R := vec3Mat U_p - F
    have hFR : vec3Mat U_p = F + R := by funext i; simp [R]
    have hRsq : normSq3 R ≤ 484 * r ^ 4 := by
      rw [← Real.sq_sqrt (normSq3_nonneg R)]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdev.2 2
      linarith
    have hdef := su2Defect_sub_half_normSq3 U_p
    have hdef_sq : (su2Defect U_p) ^ 2 ≤ 256 * r ^ 4 := by
      have := pow_le_pow_left₀ (su2Defect_nonneg U_p) hdev.1 2
      linarith
    have hexp : normSq3 (vec3Mat U_p) = normSq3 F + 2 * dot3 F R + normSq3 R := by
      rw [hFR]; unfold normSq3 dot3; simp only [Pi.add_apply]; ring
    -- Young's inequality: 2 |⟨F, R⟩| ≤ ε ‖F‖² + (1/ε) ‖R‖².
    have hyoung : |2 * dot3 F R| ≤ ε * normSq3 F + (1 / ε) * normSq3 R := by
      have hcs : (dot3 F R) ^ 2 ≤ normSq3 F * normSq3 R := by
        nlinarith [lagrange_3d F R, normSq3_nonneg (cross3 F R)]
      have hsq : 0 ≤ (ε * Real.sqrt (normSq3 F) - Real.sqrt (normSq3 R)) ^ 2 := sq_nonneg _
      have hmul : 2 * ε * (Real.sqrt (normSq3 F) * Real.sqrt (normSq3 R)) ≤
          ε ^ 2 * normSq3 F + normSq3 R := by
        have h1 : (ε * Real.sqrt (normSq3 F)) ^ 2 = ε ^ 2 * normSq3 F := by
          rw [mul_pow, Real.sq_sqrt (normSq3_nonneg F)]
        have h2 : (Real.sqrt (normSq3 R)) ^ 2 = normSq3 R := Real.sq_sqrt (normSq3_nonneg R)
        nlinarith
      have hdot_le : |2 * dot3 F R| ≤ 2 * (Real.sqrt (normSq3 F) * Real.sqrt (normSq3 R)) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (abs_dot3_le F R) (by norm_num)
      have hdiv : 2 * (Real.sqrt (normSq3 F) * Real.sqrt (normSq3 R)) ≤
          ε * normSq3 F + (1 / ε) * normSq3 R := by
        have hεne : ε ≠ 0 := ne_of_gt hε0
        have := div_le_div_of_nonneg_right hmul (le_of_lt hε0)
        have hlhs : 2 * ε * (Real.sqrt (normSq3 F) * Real.sqrt (normSq3 R)) / ε =
            2 * (Real.sqrt (normSq3 F) * Real.sqrt (normSq3 R)) := by field_simp
        have hrhs : (ε ^ 2 * normSq3 F + normSq3 R) / ε =
            ε * normSq3 F + (1 / ε) * normSq3 R := by field_simp
        linarith
      exact hdot_le.trans hdiv
    have hinv_ge : 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hRdiv : (1 / ε) * normSq3 R ≤ (484 / ε) * r ^ 4 := by
      have := mul_le_mul_of_nonneg_left hRsq (div_nonneg zero_le_one (le_of_lt hε0))
      exact this.trans_eq (by ring)
    have hRle_div : normSq3 R ≤ (484 / ε) * r ^ 4 := by
      calc normSq3 R ≤ 1 * normSq3 R := by linarith
      _ ≤ (1 / ε) * normSq3 R := mul_le_mul_of_nonneg_right hinv_ge (normSq3_nonneg R)
      _ ≤ (484 / ε) * r ^ 4 := hRdiv
    have hdef_div : (su2Defect U_p) ^ 2 ≤ (256 / ε) * r ^ 4 := by
      calc (su2Defect U_p) ^ 2 ≤ 256 * r ^ 4 := hdef_sq
      _ = 1 * (256 * r ^ 4) := by ring
      _ ≤ (1 / ε) * (256 * r ^ 4) := mul_le_mul_of_nonneg_right hinv_ge (by positivity)
      _ = (256 / ε) * r ^ 4 := by ring
    have habs_y := abs_le.mp hyoung
    have h242 : (1 / 2 : ℝ) * ((1 / ε) * normSq3 R) ≤ (242 / ε) * r ^ 4 := by
      calc (1 / 2 : ℝ) * ((1 / ε) * normSq3 R)
          ≤ (1 / 2 : ℝ) * ((484 / ε) * r ^ 4) := mul_le_mul_of_nonneg_left hRdiv (by norm_num)
      _ = (242 / ε) * r ^ 4 := by ring
    have h612 : (1 / 2 : ℝ) * ((1 / ε) * normSq3 R) + (1 / 2 : ℝ) * normSq3 R +
        (1 / 2 : ℝ) * (su2Defect U_p) ^ 2 ≤ (612 / ε) * r ^ 4 := by
      calc (1 / 2 : ℝ) * ((1 / ε) * normSq3 R) + (1 / 2 : ℝ) * normSq3 R +
            (1 / 2 : ℝ) * (su2Defect U_p) ^ 2
          ≤ (1 / 2 : ℝ) * ((484 / ε) * r ^ 4) + (1 / 2 : ℝ) * ((484 / ε) * r ^ 4) +
            (1 / 2 : ℝ) * ((256 / ε) * r ^ 4) := by linarith
      _ = (612 / ε) * r ^ 4 := by ring
    constructor
    · linarith [normSq3_nonneg R, sq_nonneg (su2Defect U_p)]
    · linarith [normSq3_nonneg R, sq_nonneg (su2Defect U_p)]
  constructor
  · have hsum : ∑ p : HypercubeP d, (((1 - ε) / 2) * normSq3 (linPlaqCurv d A p) - (242 / ε) * r ^ 4) ≤
        ∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) :=
      Finset.sum_le_sum fun p _ => (hper p).1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum hβ
    linarith
  · have hsum : ∑ p : HypercubeP d, su2Defect (plaqHolonomy (L := hypercubeLattice d) (projSU2 ∘ A) p) ≤
        ∑ p : HypercubeP d, (((1 + ε) / 2) * normSq3 (linPlaqCurv d A p) + (612 / ε) * r ^ 4) :=
      Finset.sum_le_sum fun p _ => (hper p).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    have := mul_le_mul_of_nonneg_left hsum hβ
    linarith

/-- **Single-Link `S³` Haar Jacobian Log-Oscillation Bound:**
    For `0 ≤ t ≤ 1 / 2`, `0 ≤ -(1 / 2) * Real.log (1 - t) ≤ t`. -/
lemma neg_half_log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    0 ≤ -(1 / 2 : ℝ) * Real.log (1 - t) ∧ -(1 / 2 : ℝ) * Real.log (1 - t) ≤ t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_le : 1 - t ≤ 1 := by linarith
  constructor
  · have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos (le_of_lt h1t_pos) h1t_le
    linarith
  · have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by
      have := Real.add_one_le_exp (2 * t)
      linarith
    have hpos2 : 0 < 1 + 2 * t := by linarith
    have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hinv : Real.exp (-2 * t) ≤ 1 - t := by
      have h1 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ :=
        inv_anti₀ hpos2 hexp
      have h2 : (1 + 2 * t)⁻¹ ≤ 1 - t := by
        rw [inv_le_iff_one_le_mul₀ hpos2]
        linarith
      rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
      exact h1.trans h2
    have hlog := Real.log_le_log (Real.exp_pos (-2 * t)) hinv
    rw [Real.log_exp] at hlog
    linarith

/-- **Exact Product Haar Jacobian Oscillation Bound (`hypercube_small_field_jacobian_osc`):**
    On the northern-hemisphere chart `projSU2` of the `(nonTreeEdges d).card` physical links
    (17 links on `Q_4`), for `0 ≤ r ≤ 1 / 2` and `∀ e ∈ nonTreeEdges d, normSq3 (A e) ≤ r²`,
    the total log-Jacobian oscillation satisfies:
    `0 ≤ ∑ e ∈ nonTreeEdges d, (-(1 / 2) * Real.log (1 - normSq3 (A e))) ≤ (nonTreeEdges d).card * r²`
    (`≤ 17 * r² = O(1 / β)` on `Q_4` at `r = c / √β`). -/
theorem hypercube_small_field_jacobian_osc (d : ℕ)
    (A : HypercubeE d → (Fin 3 → ℝ))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2)
    (hbd : ∀ e ∈ nonTreeEdges d, normSq3 (A e) ≤ r ^ 2) :
    0 ≤ ∑ e ∈ nonTreeEdges d, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e))) ∧
    ∑ e ∈ nonTreeEdges d, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e))) ≤
      ((nonTreeEdges d).card : ℝ) * r ^ 2 := by
  have hper : ∀ e ∈ nonTreeEdges d,
      0 ≤ -(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)) ∧
      -(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)) ≤ r ^ 2 := by
    intro e he
    have ht0 : 0 ≤ normSq3 (A e) := normSq3_nonneg (A e)
    have htr : normSq3 (A e) ≤ r ^ 2 := hbd e he
    have ht : normSq3 (A e) ≤ 1 / 2 := htr.trans (by nlinarith)
    have hb := neg_half_log_one_sub_bounds ht0 ht
    exact ⟨hb.1, hb.2.trans htr⟩
  constructor
  · exact Finset.sum_nonneg fun e he => (hper e he).1
  · calc
      ∑ e ∈ nonTreeEdges d, (-(1 / 2 : ℝ) * Real.log (1 - normSq3 (A e)))
          ≤ ∑ _e ∈ nonTreeEdges d, r ^ 2 := Finset.sum_le_sum fun e he => (hper e he).2
      _ = ((nonTreeEdges d).card : ℝ) * r ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact physical link count of `nonTreeEdges 4`: `(nonTreeEdges 4).card = 17`. -/
theorem nonTreeEdges_4_card : (nonTreeEdges 4).card = 17 := by
  have h : (nonTreeEdges 4).card =
      Fintype.card { e : (hypercubeLattice 4).E // e ∉ (hypercubeAxialTree 4).treeEdges } := by
    rw [Fintype.card_subtype]
    congr 1
  rw [h]
  exact hypercube_physLinks_card 4

end SmallFieldComparison

/-! ## Axiom Audits -/

#print axioms canonicalPeelPlaq_tree_edges
#print axioms canonicalPeelPlaq_injective
#print axioms plaqHolonomy_canonicalPeelPlaq_of_axial
#print axioms su2Defect_inv
#print axioms su2Defect_mul_le
#print axioms sqrt_su2Defect_mul_le
#print axioms hypercube_axial_link_defect_le_peel_chain
#print axioms hypercube_global_nonlinear_wilson_coercivity
#print axioms hypercube_4d_global_nonlinear_wilson_coercivity
#print axioms hypercube_4d_wilson_action_global_coercivity
#print axioms linPlaqCurv_canonicalPeelPlaq_of_axial
#print axioms hypercube_linearized_ym_hodge_coercivity
#print axioms hypercube_4d_linearized_ym_spectral_gap
#print axioms hypercube_small_field_peel_plaq_quartic_approx
#print axioms hypercube_small_field_action_quadratic_approx_cubic
#print axioms hypercube_small_field_action_quadratic_sandwich
#print axioms hypercube_small_field_jacobian_osc
#print axioms nonTreeEdges_4_card

end MathIR.YM.SU2Hypercube4DAxialCoercivity
