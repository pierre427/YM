/-
  MathIR/YM/Wilson4DPlaquetteAnimalEntropyBridge.lean
  ---------------------------------------------------
  First-Principles Rooted Connected-Animal Entropy Bound (`≤ (4 Δ)^(n - 1)`) for
  Arbitrary Degree-`Δ` Graphs, Instantiation on the 4D Hypercubic Plaquette Incidence
  Graph (`Δ = 20`, yielding `≤ 80^(A - 1)`), and Unconditional Continuous `SU(2)` 4D
  Closed-Surface Kotecký–Preiss Polymer Convergence (`0 < β ≤ 1 / 200`).

  Toolchain: `leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero warnings,
  kernel-checked with standard Lean axioms only, `scope: "exploratory_research"`.

  Discharges the external 4D lattice connected-animal entropy hypothesis previously
  taken as an input in `SU2WilsonCharacterPolymerExpansionBridge` and
  `SU2StrongCouplingKPBridge` (Category C constructive progress on the 4D `SU(2)`
  Wilson lattice gauge theory).

  Reuses directly with zero duplication:
    - `MathIR.YM.KoteckyPreissPolymerConvergenceBridge`:
      `Plaquette4D`, `plaquetteNeighbors`, `plaquette_neighbor_count_eq_twenty`,
      `IsClosedSurface4D`, `closed_surface_4d_card_ge_six`,
      `plaquette_kp_zero_free_and_log_bound`.
    - `MathIR.YM.SU2AllOrderCharacterDecayBridge`:
      `su2AllOrderRepSum`, `su2AllOrderRepSum_nonneg`, `su2AllOrderRepSum_le`,
      `summable_su2AllOrderRepSum`, `wilsonCharRatio_geometric_bound`,
      `su2_physical_wilson_all_order_decay`.

  Mathematical scope (what IS proved in Lean 4.32.0 + Mathlib):
    1. **First-Principles Rooted Connected-Animal Counting in Any Degree-`Δ` Graph:**
       - `ReachableIn nbrs S u v`: vertex reachability inside a finite subset `S : Finset V`.
       - `IsRootedAnimal nbrs v₀ n S`: `v₀ ∈ S ∧ S.card = n ∧ ∀ v ∈ S, ReachableIn nbrs S v₀ v`.
       - `RTree V` with `insertChild` and `exists_spanning_tree`: every rooted connected animal
         `S` of size `n ≥ 1` rooted at `v₀` admits a valid rooted spanning tree `t` with
         `t.root = v₀`, `t.verts = S`, and `t.edges = n - 1`.
       - `runDFSState` / `decodeDFS`: total DFS Euler-tour decoder from
         `DFSCode Δ m := (Fin (2 * m) → Bool) × (Fin m → Fin Δ)` (of exact cardinality
         `(4 * Δ) ^ m`) to `Finset V`, proved surjective onto all rooted animals of size
         `m + 1` via `euler_tour_exists`.
       - `rootedAnimals nbrs Δ v₀ n : Finset (Finset V)`: exact finite set of all rooted
         connected animals of size `n` containing `v₀` (`mem_rootedAnimals_iff`), with
         unconditional first-principles cardinality bound
         `connected_animal_card_le`: `(rootedAnimals nbrs Δ v₀ n).card ≤ (4 * Δ) ^ (n - 1)`
         for all `1 ≤ n`.
    2. **4D Hypercubic Plaquette-Animal & Closed-Surface Entropy Bound (`Δ = 20`, `μ = 80`):**
       - `rootedPlaqAnimals4D p₀ A` and `rootedPlaqAnimals4D_card_le`:
         `(rootedPlaqAnimals4D p₀ A).card ≤ 80 ^ (A - 1)` for all `1 ≤ A`, instantiated
         directly from `plaquette_neighbor_count_eq_twenty`.
       - `rootedClosedSurfaces4D p₀ A`: exact finite set of rooted connected 4D `ℤ₂`-closed
         surfaces of area `A` containing `p₀`, satisfying
         `rootedClosedSurfaces4D_eq_empty_of_lt_six` (`A < 6 → ∅` via
         `closed_surface_4d_card_ge_six`) and
         `rootedClosedSurfaces4D_card_le` (`≤ 80 ^ (A - 1)`, equivalently
         `≤ (1 / 80) * 80 ^ A` in `ℝ`).
    3. **Unconditional Continuous `SU(2)` 4D Closed-Surface KP Convergence (`0 < β ≤ 1 / 200`):**
       - `su2_4d_unconditional_closed_surface_kp_convergence`: with ZERO external
         combinatorial hypotheses and ZERO external analytic hypotheses, for every
         `p₀ : Plaquette4D` and every `0 < β ≤ 1 / 200`:
           * `80 * su2AllOrderRepSum β ≤ 1 / 2`,
           * `∑' k, |rootedClosedSurfaces4D p₀ (6 + k)| * (su2AllOrderRepSum β)^(6 + k) ≤ 1 / 2560 < 1`,
           * with KP exponential weight `a = 1 / 6` per plaquette,
             `80 * su2AllOrderRepSum β * exp (1 / 6) ≤ 1 / 2` and
             `∑' k, |rootedClosedSurfaces4D p₀ (6 + k)| * (su2AllOrderRepSum β * exp (1 / 6))^(6 + k) ≤ 1 / 6`
             (directly discharging the Kotecký–Preiss convergence inequality `≤ a`).
       - `su2_physical_wilson_4d_unconditional_kp_bridge`: connects the unconditional 4D
         closed-surface KP convergence directly to any physical `SU(2)` probability measure `μH`
         satisfying `HasWeylSemicircleLaw μH` (including `s3HypersphericalMeasure`).

  `what_it_does_not_establish`:
    - The universal DFS tree bound `μ = 4 * Δ = 80` is intentionally general and conservative;
      tighter 4D closed-surface constants (e.g., `μ ≈ 27 / 7` via branching-tree / Klarner
      methods) are not proved here.
    - Does NOT construct the full multi-plaquette 4D lattice `SU(2)` Wilson Haar-integral
      partition function or establish the infinite-volume Ursell cluster expansion of
      `log Z(Λ)`, intermediate/weak-coupling decay (`β > 1 / 200`), continuum scaling,
      or the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.SU2AllOrderCharacterDecayBridge

open MeasureTheory
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2AllOrderCharacterDecay
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge

-- ============================================================================
-- Section 1: First-Principles Rooted Connected-Animal Counting (Degree `≤ Δ`)
-- ============================================================================

section ConnectedAnimals

variable {V : Type*} [DecidableEq V]

/-- Reachability inside a finite vertex set `S` along directed edges `v ∈ nbrs u`. -/
inductive ReachableIn (nbrs : V → Finset V) (S : Finset V) : V → V → Prop
  | refl {v : V} (hv : v ∈ S) : ReachableIn nbrs S v v
  | step {u v w : V} (hu : u ∈ S) (huv : v ∈ nbrs u) (hvw : ReachableIn nbrs S v w) :
      ReachableIn nbrs S u w

omit [DecidableEq V] in
lemma ReachableIn.left_mem {nbrs : V → Finset V} {S : Finset V} {u v : V}
    (h : ReachableIn nbrs S u v) : u ∈ S := by
  cases h with
  | refl hv => exact hv
  | step hu _ _ => exact hu

/-- A rooted connected animal of size `n` at root `v₀` in graph `nbrs`:
    a finite vertex set `S` with `v₀ ∈ S`, `S.card = n`, and every `v ∈ S`
    reachable from `v₀` by a walk staying inside `S`. -/
def IsRootedAnimal (nbrs : V → Finset V) (v₀ : V) (n : ℕ) (S : Finset V) : Prop :=
  v₀ ∈ S ∧ S.card = n ∧ ∀ v ∈ S, ReachableIn nbrs S v₀ v

/-- Crossing-edge lemma: if `u ∈ T` and `w ∉ T` with `ReachableIn nbrs S u w`,
    then some edge `(x, y)` crosses from `x ∈ T` to `y ∈ S \ T`. -/
lemma exists_crossing_edge {nbrs : V → Finset V} {S T : Finset V} {u w : V}
    (hreach : ReachableIn nbrs S u w) (hu : u ∈ T) (hw : w ∉ T) :
    ∃ x ∈ T, ∃ y ∈ S \ T, y ∈ nbrs x := by
  induction hreach with
  | refl =>
    exact absurd hu hw
  | @step a b c _ hab hbc ih =>
    by_cases hb : b ∈ T
    · exact ih hb hw
    · exact ⟨a, hu, b, Finset.mem_sdiff.mpr ⟨hbc.left_mem, hb⟩, hab⟩

/-- Finite rooted ordered trees with vertices in `V`. -/
inductive RTree (V : Type*) where
  | node : V → List (RTree V) → RTree V

namespace RTree

/-- Root vertex of a rooted tree. -/
def root : RTree V → V
  | .node r _ => r

mutual
/-- Set of vertices occurring in a rooted tree. -/
def verts : RTree V → Finset V
  | .node r cs => insert r (vertsList cs)

/-- Set of vertices occurring in a forest of rooted trees. -/
def vertsList : List (RTree V) → Finset V
  | [] => ∅
  | c :: cs => verts c ∪ vertsList cs
end

mutual
/-- Number of edges in a rooted tree. -/
def edges : RTree V → ℕ
  | .node _ cs => edgesList cs

/-- Number of edges in a forest (counting the parent edge to each child root). -/
def edgesList : List (RTree V) → ℕ
  | [] => 0
  | c :: cs => (1 + edges c) + edgesList cs
end

mutual
/-- Validity of a rooted tree with respect to `nbrs`: every parent-child pair is an edge in `nbrs`. -/
def Valid (nbrs : V → Finset V) : RTree V → Prop
  | .node r cs => ValidList nbrs r cs

/-- Validity of a list of children attached to parent `r`. -/
def ValidList (nbrs : V → Finset V) (r : V) : List (RTree V) → Prop
  | [] => True
  | c :: cs => c.root ∈ nbrs r ∧ Valid nbrs c ∧ ValidList nbrs r cs
end

lemma root_mem_verts : ∀ (t : RTree V), t.root ∈ t.verts
  | .node r cs => Finset.mem_insert_self r (vertsList cs)

mutual
/-- Insert a new leaf `v` as a child of vertex `u` in tree `t` (first occurrence in DFS order). -/
def insertChild (u v : V) : RTree V → RTree V
  | .node r cs =>
      if r = u then .node r (.node v [] :: cs)
      else .node r (insertChildList u v cs)

/-- Forest helper for `insertChild`. -/
def insertChildList (u v : V) : List (RTree V) → List (RTree V)
  | [] => []
  | c :: cs =>
      if u ∈ c.verts then insertChild u v c :: cs
      else c :: insertChildList u v cs
end

lemma insertChild_root (u v : V) : ∀ (t : RTree V), (insertChild u v t).root = t.root
  | .node r cs => by
      unfold insertChild
      split_ifs <;> rfl

mutual
lemma insertChild_verts (u v : V) :
    ∀ (t : RTree V), u ∈ t.verts → (insertChild u v t).verts = insert v t.verts
  | .node r cs, hu => by
      unfold insertChild
      split_ifs with hru
      · simp only [verts, vertsList, Finset.insert_union, Finset.empty_union]
        rw [Finset.insert_comm]
      · simp only [verts, Finset.mem_insert] at hu ⊢
        have hcs : u ∈ vertsList cs := hu.resolve_left (Ne.symm hru)
        rw [insertChildList_verts u v cs hcs, Finset.insert_comm]

lemma insertChildList_verts (u v : V) :
    ∀ (cs : List (RTree V)), u ∈ vertsList cs →
      vertsList (insertChildList u v cs) = insert v (vertsList cs)
  | [], hu => by
      simp [vertsList] at hu
  | c :: cs, hu => by
      unfold insertChildList
      split_ifs with huc
      · simp only [vertsList]
        rw [insertChild_verts u v c huc, Finset.insert_union]
      · simp only [vertsList, Finset.mem_union] at hu ⊢
        have hcs : u ∈ vertsList cs := hu.resolve_left huc
        rw [insertChildList_verts u v cs hcs, Finset.union_insert]
end

mutual
lemma insertChild_edges (u v : V) :
    ∀ (t : RTree V), u ∈ t.verts → (insertChild u v t).edges = t.edges + 1
  | .node r cs, hu => by
      unfold insertChild
      split_ifs with hru
      · simp only [edges, edgesList]
        omega
      · simp only [verts, Finset.mem_insert] at hu
        have hcs : u ∈ vertsList cs := hu.resolve_left (Ne.symm hru)
        simp only [edges]
        exact insertChildList_edges u v cs hcs

lemma insertChildList_edges (u v : V) :
    ∀ (cs : List (RTree V)), u ∈ vertsList cs →
      edgesList (insertChildList u v cs) = edgesList cs + 1
  | [], hu => by
      simp [vertsList] at hu
  | c :: cs, hu => by
      unfold insertChildList
      split_ifs with huc
      · simp only [edgesList]
        rw [insertChild_edges u v c huc]
        omega
      · simp only [vertsList, Finset.mem_union] at hu
        have hcs : u ∈ vertsList cs := hu.resolve_left huc
        simp only [edgesList]
        rw [insertChildList_edges u v cs hcs]
        omega
end

mutual
lemma insertChild_valid {nbrs : V → Finset V} (u v : V) (huv : v ∈ nbrs u) :
    ∀ (t : RTree V), Valid nbrs t → u ∈ t.verts → Valid nbrs (insertChild u v t)
  | .node r cs, ht, hu => by
      unfold insertChild
      split_ifs with hru
      · subst hru
        simp only [Valid] at ht
        simp only [Valid, ValidList, root]
        exact ⟨huv, trivial, ht⟩
      · simp only [verts, Finset.mem_insert] at hu
        have hcs : u ∈ vertsList cs := hu.resolve_left (Ne.symm hru)
        simp only [Valid] at ht ⊢
        exact insertChildList_valid u v huv r cs ht hcs

lemma insertChildList_valid {nbrs : V → Finset V} (u v : V) (huv : v ∈ nbrs u) (r : V) :
    ∀ (cs : List (RTree V)), ValidList nbrs r cs → u ∈ vertsList cs →
      ValidList nbrs r (insertChildList u v cs)
  | [], _, hu => by
      simp [vertsList] at hu
  | c :: cs, hcs, hu => by
      simp only [ValidList] at hcs
      rcases hcs with ⟨hcr, hcval, hcsval⟩
      unfold insertChildList
      split_ifs with huc
      · simp only [ValidList]
        refine ⟨?_, insertChild_valid u v huv c hcval huc, hcsval⟩
        rwa [insertChild_root]
      · simp only [vertsList, Finset.mem_union] at hu
        have hcs_mem : u ∈ vertsList cs := hu.resolve_left huc
        simp only [ValidList]
        exact ⟨hcr, hcval, insertChildList_valid u v huv r cs hcsval hcs_mem⟩
end

end RTree

/-- Inductive spanning-tree growth: any valid subtree `t` of a rooted connected animal `S`
    (with `t.edges + 1 = t.verts.card` and `v₀ ∈ t.verts`) can be grown to a full spanning
    tree `t'` of `S` with `t'.root = t.root`, `t'.verts = S`, and `t'.edges + 1 = S.card`. -/
lemma grow_spanning_tree {nbrs : V → Finset V} {S : Finset V} {v₀ : V}
    (hreach : ∀ v ∈ S, ReachableIn nbrs S v₀ v) :
    ∀ (k : ℕ) (t : RTree V),
      t.Valid nbrs →
      t.verts ⊆ S →
      v₀ ∈ t.verts →
      t.edges + 1 = t.verts.card →
      (S \ t.verts).card = k →
      ∃ t' : RTree V,
        t'.root = t.root ∧
        t'.Valid nbrs ∧
        t'.verts = S ∧
        t'.edges + 1 = S.card
  | 0, t, hval, hsub, _, hedg, hcard => by
      have hdiff : S \ t.verts = ∅ := Finset.card_eq_zero.mp hcard
      have hSsub : S ⊆ t.verts := Finset.sdiff_eq_empty_iff_subset.mp hdiff
      have heq : t.verts = S := Finset.Subset.antisymm hsub hSsub
      exact ⟨t, rfl, hval, heq, heq ▸ hedg⟩
  | k + 1, t, hval, hsub, hv0, hedg, hcard => by
      have hne : (S \ t.verts).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hwT : w ∉ t.verts := (Finset.mem_sdiff.mp hw).2
      obtain ⟨x, hxT, y, hyDiff, hxy⟩ := exists_crossing_edge (hreach w hwS) hv0 hwT
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyDiff).1
      have hyT : y ∉ t.verts := (Finset.mem_sdiff.mp hyDiff).2
      let t₁ := RTree.insertChild x y t
      have ht₁_root : t₁.root = t.root := RTree.insertChild_root x y t
      have ht₁_val : t₁.Valid nbrs := RTree.insertChild_valid x y hxy t hval hxT
      have ht₁_verts : t₁.verts = insert y t.verts := RTree.insertChild_verts x y t hxT
      have ht₁_edges : t₁.edges = t.edges + 1 := RTree.insertChild_edges x y t hxT
      have ht₁_sub : t₁.verts ⊆ S := by
        rw [ht₁_verts]
        exact Finset.insert_subset_iff.mpr ⟨hyS, hsub⟩
      have ht₁_v0 : v₀ ∈ t₁.verts := by
        rw [ht₁_verts]
        exact Finset.mem_insert_of_mem hv0
      have ht₁_ecard : t₁.edges + 1 = t₁.verts.card := by
        rw [ht₁_edges, ht₁_verts, Finset.card_insert_of_notMem hyT]
        omega
      have ht₁_diff : S \ t₁.verts = (S \ t.verts).erase y := by
        ext z
        simp only [ht₁_verts, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have ht₁_dcard : (S \ t₁.verts).card = k := by
        rw [ht₁_diff, Finset.card_erase_of_mem hyDiff, hcard]
        omega
      obtain ⟨t', hroot', hval', hverts', hedg'⟩ :=
        grow_spanning_tree hreach k t₁ ht₁_val ht₁_sub ht₁_v0 ht₁_ecard ht₁_dcard
      exact ⟨t', hroot'.trans ht₁_root, hval', hverts', hedg'⟩

/-- **Spanning Tree Existence for Rooted Connected Animals:**
    Every rooted connected animal `S` of size `m + 1` rooted at `v₀` admits a valid rooted
    spanning tree `t` with `t.root = v₀`, `t.verts = S`, and `t.edges = m`. -/
theorem exists_spanning_tree {nbrs : V → Finset V} {v₀ : V} {m : ℕ} {S : Finset V}
    (hS : IsRootedAnimal nbrs v₀ (m + 1) S) :
    ∃ t : RTree V,
      t.root = v₀ ∧
      t.Valid nbrs ∧
      t.verts = S ∧
      t.edges = m := by
  rcases hS with ⟨hv0, hcard, hreach⟩
  let t₀ : RTree V := RTree.node v₀ []
  have ht₀_verts : t₀.verts = {v₀} := by simp [t₀, RTree.verts, RTree.vertsList]
  have ht₀_val : t₀.Valid nbrs := by simp [t₀, RTree.Valid, RTree.ValidList]
  have ht₀_sub : t₀.verts ⊆ S := by
    rw [ht₀_verts]
    exact Finset.singleton_subset_iff.mpr hv0
  have ht₀_v0 : v₀ ∈ t₀.verts := by
    rw [ht₀_verts]
    exact Finset.mem_singleton_self v₀
  have ht₀_ecard : t₀.edges + 1 = t₀.verts.card := by
    simp [t₀, RTree.edges, RTree.edgesList, ht₀_verts]
  obtain ⟨t', hroot', hval', hverts', hedg'⟩ :=
    grow_spanning_tree hreach (S \ t₀.verts).card t₀ ht₀_val ht₀_sub ht₀_v0 ht₀_ecard rfl
  refine ⟨t', hroot', hval', hverts', ?_⟩
  omega

/-- Indexing the neighbor set `nbrs v` by `Fin Δ` (returning `v` for out-of-range indices). -/
noncomputable def nthNbr (nbrs : V → Finset V) (Δ : ℕ) (v : V) (i : Fin Δ) : V :=
  if h : i.val < (nbrs v).card then
    ((nbrs v).equivFin.symm ⟨i.val, h⟩).val
  else v

omit [DecidableEq V] in
lemma exists_nthNbr {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) {v w : V} (hw : w ∈ nbrs v) :
    ∃ i : Fin Δ, nthNbr nbrs Δ v i = w := by
  let k : Fin (nbrs v).card := (nbrs v).equivFin ⟨w, hw⟩
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (hdeg v)⟩, ?_⟩
  unfold nthNbr
  rw [dif_pos k.isLt]
  have hk : (⟨k.val, k.isLt⟩ : Fin (nbrs v).card) = k := rfl
  rw [hk]
  exact congrArg Subtype.val ((nbrs v).equivFin.symm_apply_apply ⟨w, hw⟩)

/-- Total DFS Euler-tour state machine:
    - `true` + index `i : Fin Δ`: step from `cur` to `nxt = nthNbr nbrs Δ cur i`, push `cur` to
      parent stack, insert `nxt` into `vis`;
    - `false`: backtrack by popping the parent stack. -/
noncomputable def runDFSState (nbrs : V → Finset V) (Δ : ℕ) :
    List Bool → List (Fin Δ) → V → List V → Finset V → V × List V × Finset V
  | [], _, cur, parents, vis => (cur, parents, vis)
  | true :: bs, i :: is, cur, parents, vis =>
      let nxt := nthNbr nbrs Δ cur i
      runDFSState nbrs Δ bs is nxt (cur :: parents) (insert nxt vis)
  | true :: bs, [], cur, parents, vis =>
      runDFSState nbrs Δ bs [] cur parents vis
  | false :: bs, is, _, p :: ps, vis =>
      runDFSState nbrs Δ bs is p ps vis
  | false :: bs, is, cur, [], vis =>
      runDFSState nbrs Δ bs is cur [] vis

/-- Composition lemma for `runDFSState`: when `bs₁.count true = is₁.length`,
    running on `(bs₁ ++ bs₂, is₁ ++ is₂)` factors sequentially. -/
lemma runDFSState_append (nbrs : V → Finset V) (Δ : ℕ) :
    ∀ (bs₁ bs₂ : List Bool) (is₁ is₂ : List (Fin Δ))
      (cur : V) (parents : List V) (vis : Finset V),
      bs₁.count true = is₁.length →
      runDFSState nbrs Δ (bs₁ ++ bs₂) (is₁ ++ is₂) cur parents vis =
        let st := runDFSState nbrs Δ bs₁ is₁ cur parents vis
        runDFSState nbrs Δ bs₂ is₂ st.1 st.2.1 st.2.2
  | [], bs₂, is₁, is₂, cur, parents, vis, hcnt => by
      have his₁ : is₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hcnt.symm)
      subst his₁
      rfl
  | true :: bs₁, bs₂, [], is₂, cur, parents, vis, hcnt => by
      simp at hcnt
  | true :: bs₁, bs₂, i :: is₁, is₂, cur, parents, vis, hcnt => by
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        Nat.add_right_cancel_iff] at hcnt
      simp only [List.cons_append, runDFSState]
      exact runDFSState_append nbrs Δ bs₁ bs₂ is₁ is₂
        (nthNbr nbrs Δ cur i) (cur :: parents) (insert (nthNbr nbrs Δ cur i) vis) hcnt
  | false :: bs₁, bs₂, is₁, is₂, cur, parents, vis, hcnt => by
      simp only [List.count_cons, Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at hcnt
      cases parents with
      | nil =>
        simp only [List.cons_append, runDFSState]
        exact runDFSState_append nbrs Δ bs₁ bs₂ is₁ is₂ cur [] vis hcnt
      | cons p ps =>
        simp only [List.cons_append, runDFSState]
        exact runDFSState_append nbrs Δ bs₁ bs₂ is₁ is₂ p ps vis hcnt

mutual
/-- **Euler-Tour Encoding for Valid Rooted Trees:**
    Every valid rooted tree `t` with `t.edges` edges has a DFS code `(bs, is)` of lengths
    `(2 * t.edges, t.edges)` with `bs.count true = t.edges` that visits `vis ∪ t.verts`
    and returns to `(t.root, parents)`. -/
lemma euler_tour_tree {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) :
    ∀ (t : RTree V), t.Valid nbrs →
      ∃ (bs : List Bool) (is : List (Fin Δ)),
        bs.length = 2 * t.edges ∧
        is.length = t.edges ∧
        bs.count true = t.edges ∧
        ∀ (parents : List V) (vis : Finset V),
          runDFSState nbrs Δ bs is t.root parents (insert t.root vis) =
            (t.root, parents, vis ∪ t.verts)
  | .node r cs, hval => by
      simp only [RTree.Valid] at hval
      obtain ⟨bs, is, hbs, his, hcnt, hrun⟩ := euler_tour_forest hdeg r cs hval
      refine ⟨bs, is, hbs, his, hcnt, fun parents vis => ?_⟩
      simp only [RTree.root]
      rw [hrun parents (insert r vis)]
      congr 2
      simp only [RTree.verts, Finset.insert_union, Finset.union_insert]

/-- Forest companion lemma for `euler_tour_tree`. -/
lemma euler_tour_forest {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) (r : V) :
    ∀ (cs : List (RTree V)), RTree.ValidList nbrs r cs →
      ∃ (bs : List Bool) (is : List (Fin Δ)),
        bs.length = 2 * RTree.edgesList cs ∧
        is.length = RTree.edgesList cs ∧
        bs.count true = RTree.edgesList cs ∧
        ∀ (parents : List V) (vis : Finset V),
          runDFSState nbrs Δ bs is r parents vis =
            (r, parents, vis ∪ RTree.vertsList cs)
  | [], _ => by
      refine ⟨[], [], rfl, rfl, rfl, fun parents vis => ?_⟩
      simp [runDFSState, RTree.vertsList]
  | c :: cs, hval => by
      simp only [RTree.ValidList] at hval
      rcases hval with ⟨hc_nbr, hc_val, hcs_val⟩
      obtain ⟨i, hi⟩ := exists_nthNbr hdeg hc_nbr
      obtain ⟨bs_c, is_c, hbs_c, his_c, hcnt_c, hrun_c⟩ := euler_tour_tree hdeg c hc_val
      obtain ⟨bs_cs, is_cs, hbs_cs, his_cs, hcnt_cs, hrun_cs⟩ := euler_tour_forest hdeg r cs hcs_val
      let bs₁ : List Bool := true :: (bs_c ++ [false])
      let is₁ : List (Fin Δ) := i :: is_c
      have hcnt₁ : bs₁.count true = is₁.length := by
        simp only [bs₁, is₁, List.count_cons, List.count_append, List.count_nil,
          beq_self_eq_true, Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons, Nat.add_zero]
        omega
      refine ⟨bs₁ ++ bs_cs, is₁ ++ is_cs, ?_, ?_, ?_, fun parents vis => ?_⟩
      · simp only [bs₁, RTree.edgesList, List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [is₁, RTree.edgesList, List.length_append, List.length_cons]
        omega
      · simp only [RTree.edgesList, List.count_append]
        rw [hcnt₁, hcnt_cs]
        simp only [is₁, List.length_cons]
        omega
      · rw [runDFSState_append nbrs Δ bs₁ bs_cs is₁ is_cs r parents vis hcnt₁]
        have hstep1 :
            runDFSState nbrs Δ bs₁ is₁ r parents vis = (r, parents, vis ∪ c.verts) := by
          simp only [bs₁, is₁, runDFSState, hi]
          have hsub := runDFSState_append nbrs Δ bs_c [false] is_c []
            c.root (r :: parents) (insert c.root vis) (by omega)
          simp only [List.append_nil] at hsub
          rw [hsub, hrun_c (r :: parents) vis]
          rfl
        rw [hstep1, hrun_cs parents (vis ∪ c.verts)]
        simp only [RTree.vertsList, Finset.union_assoc]
end

/-- Finite space of DFS Euler-tour codes for rooted animals with `m` spanning-tree edges
    (i.e. `m + 1` vertices) in a degree-`≤ Δ` graph:
    `2 * m` direction bits (`Bool`) and `m` neighbor indices (`Fin Δ`). -/
abbrev DFSCode (Δ m : ℕ) := (Fin (2 * m) → Bool) × (Fin m → Fin Δ)

lemma card_DFSCode (Δ m : ℕ) :
    Fintype.card (DFSCode Δ m) = (4 * Δ) ^ m := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [mul_pow, pow_mul]
  norm_num

/-- Total DFS decoder mapping a finite `DFSCode Δ m` to the visited vertex set starting from `v₀`. -/
noncomputable def decodeDFS (nbrs : V → Finset V) (Δ : ℕ) (v₀ : V) (m : ℕ)
    (code : DFSCode Δ m) : Finset V :=
  (runDFSState nbrs Δ (List.ofFn code.1) (List.ofFn code.2) v₀ [] {v₀}).2.2

/-- Surjectivity of `decodeDFS` onto all rooted connected animals of size `m + 1` at `v₀`. -/
theorem decodeDFS_surj_on_rooted_animals {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) (v₀ : V) (m : ℕ) {S : Finset V}
    (hS : IsRootedAnimal nbrs v₀ (m + 1) S) :
    ∃ code : DFSCode Δ m, decodeDFS nbrs Δ v₀ m code = S := by
  obtain ⟨t, hroot, hval, hverts, hedg⟩ := exists_spanning_tree hS
  obtain ⟨bs, is, hbs, his, _, hrun⟩ := euler_tour_tree hdeg t hval
  have hbs' : bs.length = 2 * m := by omega
  have his' : is.length = m := by omega
  let f₁ : Fin (2 * m) → Bool := fun k => bs.get (k.cast hbs'.symm)
  let f₂ : Fin m → Fin Δ := fun k => is.get (k.cast his'.symm)
  have hf₁ : List.ofFn f₁ = bs := by
    apply List.ext_getElem
    · simp [hbs']
    · intro k hk1 hk2
      simp [f₁]
  have hf₂ : List.ofFn f₂ = is := by
    apply List.ext_getElem
    · simp [his']
    · intro k hk1 hk2
      simp [f₂]
  refine ⟨(f₁, f₂), ?_⟩
  unfold decodeDFS
  rw [hf₁, hf₂]
  have hst := hrun [] ∅
  rw [hroot] at hst
  simp only [Finset.empty_union, hverts] at hst
  change (runDFSState nbrs Δ bs is v₀ [] (insert v₀ ∅)).2.2 = S
  rw [hst]

/-- Explicit finite set of all rooted connected animals of size `n` containing `v₀`
    in a degree-`≤ Δ` graph `nbrs` (empty when `n = 0`). -/
noncomputable def rootedAnimals (nbrs : V → Finset V) (Δ : ℕ) (v₀ : V) (n : ℕ) :
    Finset (Finset V) :=
  letI : DecidablePred (IsRootedAnimal nbrs v₀ n) := Classical.decPred _
  if n = 0 then ∅
  else (Finset.univ.image (decodeDFS nbrs Δ v₀ (n - 1))).filter (IsRootedAnimal nbrs v₀ n)

/-- Exact membership characterization of `rootedAnimals`: for every `n ≥ 1`,
    `S ∈ rootedAnimals nbrs Δ v₀ n ↔ IsRootedAnimal nbrs v₀ n S`. -/
theorem mem_rootedAnimals_iff {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) (v₀ : V) {n : ℕ} (hn : 1 ≤ n) (S : Finset V) :
    S ∈ rootedAnimals nbrs Δ v₀ n ↔ IsRootedAnimal nbrs v₀ n S := by
  have hn0 : n ≠ 0 := by omega
  classical
  unfold rootedAnimals
  rw [if_neg hn0, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hS
    refine ⟨?_, hS⟩
    rw [Finset.mem_image]
    have hSn : IsRootedAnimal nbrs v₀ ((n - 1) + 1) S := by
      rwa [Nat.sub_add_cancel hn]
    obtain ⟨code, hcode⟩ := decodeDFS_surj_on_rooted_animals hdeg v₀ (n - 1) hSn
    exact ⟨code, Finset.mem_univ code, hcode⟩

/-- **First-Principles Rooted Connected-Animal Counting Bound (`≤ (4 Δ)^(n - 1)`):**
    In ANY graph `(V, nbrs)` where every vertex has degree `≤ Δ`, the number of rooted
    connected animals of size `n ≥ 1` containing `v₀` is at most `(4 * Δ) ^ (n - 1)`. -/
theorem connected_animal_card_le (nbrs : V → Finset V) (Δ : ℕ)
    (v₀ : V) {n : ℕ} (hn : 1 ≤ n) :
    (rootedAnimals nbrs Δ v₀ n).card ≤ (4 * Δ) ^ (n - 1) := by
  have hn0 : n ≠ 0 := by omega
  classical
  unfold rootedAnimals
  rw [if_neg hn0]
  calc
    ((Finset.univ.image (decodeDFS nbrs Δ v₀ (n - 1))).filter (IsRootedAnimal nbrs v₀ n)).card
        ≤ (Finset.univ.image (decodeDFS nbrs Δ v₀ (n - 1))).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (DFSCode Δ (n - 1))).card := Finset.card_image_le
    _ = Fintype.card (DFSCode Δ (n - 1)) := Finset.card_univ
    _ = (4 * Δ) ^ (n - 1) := card_DFSCode Δ (n - 1)

/-- Corollary for any arbitrary finite collection `F : Finset (Finset V)` of rooted connected
    animals of size `n ≥ 1` containing `v₀`: `F.card ≤ (4 * Δ) ^ (n - 1)`. -/
theorem finset_rooted_animals_card_le {nbrs : V → Finset V} {Δ : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ Δ) (v₀ : V) {n : ℕ} (hn : 1 ≤ n)
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, IsRootedAnimal nbrs v₀ n S) :
    F.card ≤ (4 * Δ) ^ (n - 1) := by
  have hsub : F ⊆ rootedAnimals nbrs Δ v₀ n := by
    intro S hS
    exact (mem_rootedAnimals_iff hdeg v₀ hn S).mpr (hF S hS)
  exact le_trans (Finset.card_le_card hsub) (connected_animal_card_le nbrs Δ v₀ hn)

end ConnectedAnimals

-- ============================================================================
-- Section 2: Instantiation on the 4D Hypercubic Plaquette Incidence Graph (`Δ = 20`)
-- ============================================================================

section PlaquetteAnimals4D

/-- Every 4D plaquette has neighbor degree `≤ 20` (in fact `= 20` by
    `KoteckyPreissPolymerConvergenceBridge.plaquette_neighbor_count_eq_twenty`). -/
lemma plaquetteNeighbors_card_le_20 (p : Plaquette4D) :
    (plaquetteNeighbors p).card ≤ 20 :=
  (plaquette_neighbor_count_eq_twenty p).le

/-- Exact finite set of all rooted connected 4D plaquette animals of area `A` containing `p₀`. -/
noncomputable def rootedPlaqAnimals4D (p₀ : Plaquette4D) (A : ℕ) :
    Finset (Finset Plaquette4D) :=
  rootedAnimals plaquetteNeighbors 20 p₀ A

/-- Exact membership characterization of `rootedPlaqAnimals4D p₀ A` for `A ≥ 1`. -/
theorem mem_rootedPlaqAnimals4D_iff (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A)
    (S : Finset Plaquette4D) :
    S ∈ rootedPlaqAnimals4D p₀ A ↔ IsRootedAnimal plaquetteNeighbors p₀ A S :=
  mem_rootedAnimals_iff plaquetteNeighbors_card_le_20 p₀ hA S

/-- **Unconditional First-Principles 4D Plaquette-Animal Entropy Bound (`μ = 80`):**
    For every root plaquette `p₀ : Plaquette4D` and every area `A ≥ 1`:
    `|(rootedPlaqAnimals4D p₀ A)| ≤ 80 ^ (A - 1)`. -/
theorem rootedPlaqAnimals4D_card_le (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A) :
    (rootedPlaqAnimals4D p₀ A).card ≤ 80 ^ (A - 1) := by
  unfold rootedPlaqAnimals4D
  simpa using connected_animal_card_le plaquetteNeighbors 20 p₀ hA

/-- Exact finite set of all rooted connected 4D `ℤ₂`-closed surfaces of area `A` containing `p₀`. -/
noncomputable def rootedClosedSurfaces4D (p₀ : Plaquette4D) (A : ℕ) :
    Finset (Finset Plaquette4D) :=
  letI : DecidablePred IsClosedSurface4D := Classical.decPred _
  (rootedPlaqAnimals4D p₀ A).filter IsClosedSurface4D

/-- Exact membership characterization of `rootedClosedSurfaces4D p₀ A` for `A ≥ 1`. -/
theorem mem_rootedClosedSurfaces4D_iff (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A)
    (S : Finset Plaquette4D) :
    S ∈ rootedClosedSurfaces4D p₀ A ↔
      IsRootedAnimal plaquetteNeighbors p₀ A S ∧ IsClosedSurface4D S := by
  classical
  unfold rootedClosedSurfaces4D
  rw [Finset.mem_filter, mem_rootedPlaqAnimals4D_iff p₀ hA]

/-- **Sharp Minimal-Area Vanishing (`1 ≤ A < 6`):**
    There are NO rooted connected 4D `ℤ₂`-closed surfaces of area `1 ≤ A < 6`
    (directly from `closed_surface_4d_card_ge_six`). -/
theorem rootedClosedSurfaces4D_eq_empty_of_lt_six (p₀ : Plaquette4D) {A : ℕ}
    (hA1 : 1 ≤ A) (hA6 : A < 6) :
    rootedClosedSurfaces4D p₀ A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_rootedClosedSurfaces4D_iff p₀ hA1] at hS
  have hne : S.Nonempty := ⟨p₀, hS.1.1⟩
  have hge6 : 6 ≤ S.card := closed_surface_4d_card_ge_six hne hS.2
  have hcard : S.card = A := hS.1.2.1
  omega

/-- **Unconditional First-Principles 4D Closed-Surface Entropy Bound (`μ = 80`):**
    For every root plaquette `p₀ : Plaquette4D` and every area `A ≥ 1`:
    `|(rootedClosedSurfaces4D p₀ A)| ≤ 80 ^ (A - 1)`. -/
theorem rootedClosedSurfaces4D_card_le (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A) :
    (rootedClosedSurfaces4D p₀ A).card ≤ 80 ^ (A - 1) := by
  classical
  calc
    (rootedClosedSurfaces4D p₀ A).card
        ≤ (rootedPlaqAnimals4D p₀ A).card := Finset.card_filter_le _ _
    _ ≤ 80 ^ (A - 1) := rootedPlaqAnimals4D_card_le p₀ hA

/-- Real-valued area-stratified entropy form matching the KP polymer literature:
    `|(rootedClosedSurfaces4D p₀ A)| ≤ (1 / 80) * 80 ^ A` for all `A ≥ 1`. -/
theorem rootedClosedSurfaces4D_card_real_le (p₀ : Plaquette4D) {A : ℕ} (hA : 1 ≤ A) :
    ((rootedClosedSurfaces4D p₀ A).card : ℝ) ≤ (1 / 80 : ℝ) * (80 : ℝ) ^ A := by
  have hnat : ((rootedClosedSurfaces4D p₀ A).card : ℝ) ≤ ((80 ^ (A - 1) : ℕ) : ℝ) := by
    exact_mod_cast rootedClosedSurfaces4D_card_le p₀ hA
  have hpow : ((80 ^ (A - 1) : ℕ) : ℝ) = (1 / 80 : ℝ) * (80 : ℝ) ^ A := by
    push_cast
    have hA' : A = (A - 1) + 1 := (Nat.sub_add_cancel hA).symm
    conv_rhs => rw [hA', pow_succ]
    ring
  linarith

end PlaquetteAnimals4D

-- ============================================================================
-- Section 3: Unconditional Continuous `SU(2)` 4D Closed-Surface KP Convergence
-- ============================================================================

section UnconditionalSU2KP

/-- Elementary exponential upper bound `exp (1 / 6) ≤ 6 / 5`, proved directly from
    `1 + (-1 / 6) ≤ exp (-1 / 6)` (`Real.add_one_le_exp`). -/
lemma exp_one_div_six_le : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 6 : ℝ))
    linarith
  have hexp_pos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤ 1 := by
    calc
      (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ)
          ≤ Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = Real.exp (-(1 / 6 : ℝ) + (1 / 6 : ℝ)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  linarith

/-- Certified `μ = 80` continuous `SU(2)` all-order contraction on `0 < β ≤ 1 / 200`:
    both `80 * su2AllOrderRepSum β ≤ 1 / 2` and the KP-weighted contraction
    `80 * su2AllOrderRepSum β * exp (1 / 6) ≤ 1 / 2` hold unconditionally. -/
theorem su2_4d_mu80_contraction_le_half {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 200) :
    80 * su2AllOrderRepSum β ≤ 1 / 2 ∧
    80 * (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ≤ 1 / 2 := by
  have hβ6 : β < 6 := by linarith
  have hsum : su2AllOrderRepSum β ≤ β / (1 - β / 6) ^ 3 := su2AllOrderRepSum_le hβ0 hβ6
  have h1m : (1199 / 1200 : ℝ) ≤ 1 - β / 6 := by linarith
  have hpow : (1199 / 1200 : ℝ) ^ 3 ≤ (1 - β / 6) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1m 3
  have hden_pos : (0 : ℝ) < (1 - β / 6) ^ 3 := by positivity
  have hfrac : β / (1 - β / 6) ^ 3 ≤ (1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3 := by
    calc
      β / (1 - β / 6) ^ 3 ≤ (1 / 200 : ℝ) / (1 - β / 6) ^ 3 :=
        div_le_div_of_nonneg_right hβ hden_pos.le
      _ ≤ (1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hW_le : su2AllOrderRepSum β ≤ (1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3 :=
    le_trans hsum hfrac
  have hW_nonneg : 0 ≤ su2AllOrderRepSum β := su2AllOrderRepSum_nonneg hβ0
  have hplain : 80 * su2AllOrderRepSum β ≤ 1 / 2 := by
    have hnum : 80 * ((1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3) ≤ 1 / 2 := by norm_num
    linarith
  have hweighted : 80 * (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ≤ 1 / 2 := by
    have hexp := exp_one_div_six_le
    have hprod : su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ) ≤
        ((1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3) * (6 / 5 : ℝ) :=
      mul_le_mul hW_le hexp (Real.exp_pos _).le (by positivity)
    have hnum : 80 * (((1 / 200 : ℝ) / (1199 / 1200 : ℝ) ^ 3) * (6 / 5 : ℝ)) ≤ 1 / 2 := by
      norm_num
    linarith
  exact ⟨hplain, hweighted⟩

/-- Geometric tail helper for area `A = 6 + k`:
    if `0 ≤ w` and `80 * w ≤ 1 / 2`, then
    `∑' k, |rootedClosedSurfaces4D p₀ (6 + k)| * w ^ (6 + k)` is summable and `≤ 1 / 2560`. -/
lemma closed_surface_area_series_le (p₀ : Plaquette4D) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : 80 * w ≤ 1 / 2) :
    Summable (fun k : ℕ => ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k)) ∧
    (∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k)) ≤ 1 / 2560 := by
  have hterm : ∀ k : ℕ,
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k) ≤
        ((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hcard := rootedClosedSurfaces4D_card_real_le p₀ (A := 6 + k) (by omega)
    have hpow : (80 : ℝ) ^ (6 + k) * w ^ (6 + k) = (80 * w) ^ (6 + k) := (mul_pow 80 w (6 + k)).symm
    have hq_le : (80 * w) ^ (6 + k) ≤ (1 / 2 : ℝ) ^ (6 + k) :=
      pow_le_pow_left₀ (by positivity) hw (6 + k)
    calc
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k)
          ≤ ((1 / 80 : ℝ) * (80 : ℝ) ^ (6 + k)) * w ^ (6 + k) :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg hw0 _)
      _ = (1 / 80 : ℝ) * ((80 : ℝ) ^ (6 + k) * w ^ (6 + k)) := by ring
      _ = (1 / 80 : ℝ) * (80 * w) ^ (6 + k) := by rw [hpow]
      _ ≤ (1 / 80 : ℝ) * (1 / 2 : ℝ) ^ (6 + k) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = ((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 / 2 : ℝ) ^ k := by
            rw [pow_add]; ring
  have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) ((1 - (1 / 2 : ℝ))⁻¹) :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmaj :
      HasSum (fun k : ℕ => ((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 / 2 : ℝ) ^ k)
        (((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 - (1 / 2 : ℝ))⁻¹) :=
    hg.mul_left _
  have hsum : Summable (fun k : ℕ => ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hmaj.summable
  refine ⟨hsum, ?_⟩
  calc
    ∑' k : ℕ, ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * w ^ (6 + k)
        ≤ ∑' k : ℕ, ((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum hterm hsum hmaj.summable
    _ = ((1 / 80 : ℝ) * (1 / 2 : ℝ) ^ 6) * (1 - (1 / 2 : ℝ))⁻¹ := hmaj.tsum_eq
    _ = 1 / 2560 := by norm_num

/-- **Unconditional Continuous `SU(2)` 4D Closed-Surface Kotecký–Preiss Convergence Theorem:**
    With **ZERO external combinatorial hypotheses** and **ZERO external analytic hypotheses**,
    for EVERY root plaquette `p₀ : Plaquette4D` and EVERY coupling `0 < β ≤ 1 / 200`:
      1. `80 * su2AllOrderRepSum β ≤ 1 / 2`,
      2. The exact area-stratified 4D closed-surface polymer sum
         `∑' k, |rootedClosedSurfaces4D p₀ (6 + k)| * (su2AllOrderRepSum β) ^ (6 + k)`
         converges unconditionally with sum `≤ 1 / 2560 < 1`,
      3. With Kotecký–Preiss exponential weight `a = 1 / 6` per plaquette, the weighted sum
         `∑' k, |rootedClosedSurfaces4D p₀ (6 + k)| * (su2AllOrderRepSum β * exp (1 / 6)) ^ (6 + k)`
         converges unconditionally with sum `≤ 1 / 2560 ≤ 1 / 6` (discharging the exact
         area-stratified KP convergence criterion `≤ a`). -/
theorem su2_4d_unconditional_closed_surface_kp_convergence
    (p₀ : Plaquette4D) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 200) :
    80 * su2AllOrderRepSum β ≤ 1 / 2 ∧
    Summable (fun k : ℕ =>
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (6 + k)) ∧
    (∑' k : ℕ,
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) * (su2AllOrderRepSum β) ^ (6 + k)) < 1 ∧
    Summable (fun k : ℕ =>
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) *
        (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ^ (6 + k)) ∧
    (∑' k : ℕ,
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) *
        (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ^ (6 + k)) ≤ 1 / 6 := by
  obtain ⟨hplain, hweighted⟩ := su2_4d_mu80_contraction_le_half hβ0 hβ
  have hW0 : 0 ≤ su2AllOrderRepSum β := su2AllOrderRepSum_nonneg hβ0
  obtain ⟨hsum1, hle1⟩ := closed_surface_area_series_le p₀ hW0 hplain
  obtain ⟨hsum2, hle2⟩ :=
    closed_surface_area_series_le p₀ (mul_nonneg hW0 (Real.exp_pos _).le) hweighted
  exact ⟨hplain, hsum1, by linarith, hsum2, by linarith⟩

/-- **Physical `SU(2)` Wilson Haar/Weyl Measure End-to-End 4D Unconditional KP Bridge:**
    Connects `su2_4d_unconditional_closed_surface_kp_convergence` directly to any physical
    `SU(2)` probability measure `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH`
    (in particular `s3HypersphericalMeasure`) on `0 < β ≤ 1 / 200`. -/
theorem su2_physical_wilson_4d_unconditional_kp_bridge
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    (p₀ : Plaquette4D) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 200) :
    (∫ u, Real.exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0) ∧
    (∀ A : ℕ, 1 ≤ A → (rootedClosedSurfaces4D p₀ A).card ≤ 80 ^ (A - 1)) ∧
    (∀ A : ℕ, 1 ≤ A → A < 6 → rootedClosedSurfaces4D p₀ A = ∅) ∧
    Summable (fun k : ℕ =>
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) *
        (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ^ (6 + k)) ∧
    (∑' k : ℕ,
      ((rootedClosedSurfaces4D p₀ (6 + k)).card : ℝ) *
        (su2AllOrderRepSum β * Real.exp (1 / 6 : ℝ)) ^ (6 + k)) ≤ 1 / 6 := by
  have hphys := su2_physical_wilson_all_order_decay μH hLaw hβ0 (by linarith : β ≤ 1 / 50)
  have hkp := su2_4d_unconditional_closed_surface_kp_convergence p₀ hβ0 hβ
  exact ⟨hphys.1,
    fun A hA => rootedClosedSurfaces4D_card_le p₀ hA,
    fun A hA1 hA6 => rootedClosedSurfaces4D_eq_empty_of_lt_six p₀ hA1 hA6,
    hkp.2.2.2.1,
    hkp.2.2.2.2⟩

end UnconditionalSU2KP

end MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge

-- Axiom audit for headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.exists_spanning_tree
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.decodeDFS_surj_on_rooted_animals
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.connected_animal_card_le
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.rootedPlaqAnimals4D_card_le
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.rootedClosedSurfaces4D_eq_empty_of_lt_six
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.rootedClosedSurfaces4D_card_le
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.su2_4d_unconditional_closed_surface_kp_convergence
#print axioms MathIR.YM.Wilson4DPlaquetteAnimalEntropyBridge.su2_physical_wilson_4d_unconditional_kp_bridge
