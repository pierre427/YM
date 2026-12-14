/-
  MathIR/YM/SU2MultiBlockChessboardLargeFieldPolymerBridge.lean
  -------------------------------------------------------------
  Multi-Block 4D Small/Large-Field Polymer Decoupling Uniform in `T_L^4`:
  1. Unconditional General Degree-`D` & 4D Hypercubic Degree-`8` Block-Cluster
     Euler-Tour Entropy Bound (`(D^2)^(k-1)` and `64^(k-1)`), plus `L¹` Cluster
     Diameter Bound.
  2. Gauge-Invariant 4D `2^4`-Block Large-Field Event & Volume-Uniform Multi-Block
     Chessboard Suppression on Arbitrary Finite 4D Tori `T_L^4` (both via maximal-tree
     gauge-fixed free-energy discharge and via single-block 32-link Faddeev–Popov
     Peierls bounds).
  3. Convergent Kotecký–Preiss Large-Field Block-Polymer Gas Uniform in `|Λ_blk|`:
     `WeightedKPCondition`, `KPCondition`, `polymerZ > 0`, volume-uniform free-energy
     density bound `|log Z_lf(Λ_blk)| ≤ C(β, ε) * |Λ_blk|`, exponential boundary
     insensitivity, and exponential decay `O(exp(-m * d(B₁, B₂)))` of connected
     two-point large-field block correlations for all `β ≥ β_UV(C_blk, c_blk, ε, m)`.
  4. Direct Plug-In to `BalabanSmallLargeFieldRG.summable_balabanErr`
     (`su2_multiblock_large_field_kp_summable_all_scales`) at the 4D `SU(2)`
     asymptotic-freedom running coupling `β_k = 4 / g_k²`.

  Target toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`,
  zero `admit`, zero custom axioms, zero `native_decide`).
  Scope: exploratory_research (NOT mlx2 runtime verification).

  What this module does NOT establish:
    - Does NOT construct the full Balaban small-field Gaussian integration /
      block-spin effective action or prove that the exact non-Gaussian small-field
      fluctuation remainder satisfies `C_pert * g_k^4`.
    - Does NOT construct the 4D periodic torus Haar product measure + explicit
      spanning tree of `V - 1` edges from scratch inside this file; the chessboard
      theorems take a `ReflectionPositiveTorus4D` and a `RootedForest` spanning tree
      with `V - 1` edges (matching `WilsonChessboardLargeFieldBridge` and
      `SU2GaugeFixedFreeEnergyAndChessboardBridge`).
    - Does NOT derive the exact multi-block polymer cluster expansion identity
      `Z_torus / Z_small = polymerZ` from the full interacting 4D `SU(2)` torus
      integral; it establishes the multi-block chessboard large-field suppression
      and proves unconditional volume-uniform Kotecký–Preiss convergence, free-energy
      control, boundary insensitivity, and exponential correlation decay for any
      4D block-cluster polymer system obeying that chessboard activity bound.
    - Does NOT establish the 4D continuum limit (`a ↓ 0`) or solve the Yang–Mills
      Millennium Mass Gap problem.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2GaugeInvariantBlockFaddeevPopovPeierlsBridge
import MathIR.YM.WilsonChessboardLargeFieldBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecayBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option maxHeartbeats 600000
set_option linter.unusedVariables false

open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecay
open MathIR.YM.WilsonChessboardLargeField
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2GaugeInvariantBlockFaddeevPopovPeierls
open MathIR.YM.SU2ExactHaarBlockPeierlsCancellation
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer

-- ============================================================================
-- Section 1: General Degree-D Euler-Tour Cluster Entropy Bound &
--            4D Hypercubic Block-Tile Lattice (`Block4D`, Degree 8)
-- ============================================================================

section GeneralGraphEulerTour

variable {V : Type*} [DecidableEq V]

/-- A finite list `L` is a valid path inside `S` from `u` to `v` in the graph
    defined by `nbrs : V → Finset V` (where `L` lists the vertices AFTER `u`). -/
def IsGraphPathIn (nbrs : V → Finset V) (S : Finset V) : V → V → List V → Prop
  | u, v, [] => u ∈ S ∧ u = v
  | u, v, r :: rest => u ∈ S ∧ r ∈ S ∧ r ∈ nbrs u ∧ IsGraphPathIn nbrs S r v rest

omit [DecidableEq V] in
lemma IsGraphPathIn.append {nbrs : V → Finset V} {S : Finset V}
    {u v w : V} {L₁ L₂ : List V}
    (h₁ : IsGraphPathIn nbrs S u v L₁) (h₂ : IsGraphPathIn nbrs S v w L₂) :
    IsGraphPathIn nbrs S u w (L₁ ++ L₂) := by
  induction L₁ generalizing u with
  | nil =>
    rcases h₁ with ⟨_, rfl⟩
    exact h₂
  | cons a rest ih =>
    rcases h₁ with ⟨hu, ha, hadj, hrest⟩
    exact ⟨hu, ha, hadj, ih hrest⟩

omit [DecidableEq V] in
lemma IsGraphPathIn.reverse_aux {nbrs : V → Finset V}
    (hsymm : ∀ x y, y ∈ nbrs x → x ∈ nbrs y)
    {S : Finset V} {u v : V} {L : List V}
    (h : IsGraphPathIn nbrs S u v L) : ∃ L', IsGraphPathIn nbrs S v u L' := by
  induction L generalizing u with
  | nil =>
    rcases h with ⟨hu, rfl⟩
    exact ⟨[], hu, rfl⟩
  | cons r rest ih =>
    rcases h with ⟨hu, hr, hadj, hrest⟩
    obtain ⟨L', hL'⟩ := ih hrest
    exact ⟨L' ++ [u], hL'.append ⟨hr, hu, hsymm u r hadj, hu, rfl⟩⟩

lemma IsGraphPathIn.to_erase {nbrs : V → Finset V} {S : Finset V}
    {x u v : V} {L : List V}
    (h : IsGraphPathIn nbrs S u v L) (hu : u ≠ x) (hL : x ∉ L) :
    IsGraphPathIn nbrs (S.erase x) u v L := by
  induction L generalizing u with
  | nil =>
    exact ⟨Finset.mem_erase.mpr ⟨hu, h.1⟩, h.2⟩
  | cons r rest ih =>
    rcases h with ⟨huS, hrS, hadj, hrest⟩
    have hrx : r ≠ x := fun heq => hL (heq ▸ List.mem_cons_self)
    have hrest_not : x ∉ rest := fun hmem => hL (List.mem_cons_of_mem r hmem)
    exact ⟨Finset.mem_erase.mpr ⟨hu, huS⟩, Finset.mem_erase.mpr ⟨hrx, hrS⟩, hadj,
      ih hrest hrx hrest_not⟩

omit [DecidableEq V] in
lemma IsGraphPathIn.prefix_of_mem {nbrs : V → Finset V} {S : Finset V}
    {u v x : V} {L : List V}
    (h : IsGraphPathIn nbrs S u v L) (hx : x ∈ L) (hxv : x ≠ v) :
    ∃ L', IsGraphPathIn nbrs S u x L' ∧ L'.length < L.length := by
  induction L generalizing u with
  | nil => exact absurd hx List.not_mem_nil
  | cons r rest ih =>
    rcases h with ⟨huS, hrS, hadj, hrest⟩
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · cases rest with
      | nil => exact absurd hrest.2 hxv
      | cons r2 rest2 =>
        refine ⟨[x], ⟨huS, hrS, hadj, hrS, rfl⟩, ?_⟩
        simp
    · obtain ⟨L', hL', hlen⟩ := ih hrest hx_rest
      exact ⟨r :: L', ⟨huS, hrS, hadj, hL'⟩, by simp; omega⟩

/-- A finite subset `S : Finset V` is connected in the graph `nbrs` if every pair
    of vertices in `S` is joined by a path inside `S`. -/
def IsGraphConnected (nbrs : V → Finset V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ L : List V, IsGraphPathIn nbrs S u v L

/-- **General Non-Cut-Vertex Lemma:** Every connected `S : Finset V` of cardinality
    `≥ 2` containing `v₀` has a vertex `q ∈ S` (`q ≠ v₀`) with a neighbor `r ∈ S.erase q`
    such that `S.erase q` remains connected. -/
theorem exists_removable_leaf_of_isGraphConnected
    {nbrs : V → Finset V}
    (hsymm : ∀ x y, y ∈ nbrs x → x ∈ nbrs y)
    (hirrefl : ∀ x, x ∉ nbrs x)
    {S : Finset V} {v₀ : V}
    (hv₀ : v₀ ∈ S) (hconn : IsGraphConnected nbrs S) (hcard : 2 ≤ S.card) :
    ∃ q ∈ S, q ≠ v₀ ∧ (∃ r ∈ S.erase q, q ∈ nbrs r) ∧ IsGraphConnected nbrs (S.erase q) := by
  classical
  have hex : ∀ x ∈ S, ∃ n : ℕ, ∃ L : List V, L.length = n ∧ IsGraphPathIn nbrs S v₀ x L := by
    intro x hx
    obtain ⟨L, hL⟩ := hconn v₀ hv₀ x hx
    exact ⟨L.length, L, rfl, hL⟩
  let distS : V → ℕ := fun x => if hx : x ∈ S then Nat.find (hex x hx) else 0
  have hdist_spec : ∀ x (hx : x ∈ S),
      ∃ L : List V, L.length = distS x ∧ IsGraphPathIn nbrs S v₀ x L := by
    intro x hx
    simpa [distS, hx] using Nat.find_spec (hex x hx)
  have hdist_min : ∀ x (hx : x ∈ S) (L : List V),
      IsGraphPathIn nbrs S v₀ x L → distS x ≤ L.length := by
    intro x hx L hL
    have h := Nat.find_min' (hex x hx) ⟨L, rfl, hL⟩
    simpa [distS, hx] using h
  obtain ⟨q, hqS, hq_max⟩ := Finset.exists_max_image S distS ⟨v₀, hv₀⟩
  have hq_ne : q ≠ v₀ := by
    have h1lt : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have hy : ∃ y ∈ S, y ≠ v₀ := by
      by_cases hap : a = v₀
      · exact ⟨b, hb, fun h => hab (hap.trans h.symm)⟩
      · exact ⟨a, ha, hap⟩
    obtain ⟨y, hyS, hyp⟩ := hy
    obtain ⟨Ly, hLy_len, hLy⟩ := hdist_spec y hyS
    have hdy_pos : 1 ≤ distS y := by
      cases Ly with
      | nil => exact absurd hLy.2.symm hyp
      | cons _ _ => simp at hLy_len; omega
    have hdq_pos : 1 ≤ distS q := le_trans hdy_pos (hq_max y hyS)
    intro hqp
    have hd0 : distS v₀ ≤ 0 := hdist_min v₀ hv₀ [] ⟨hv₀, rfl⟩
    rw [hqp] at hdq_pos
    omega
  obtain ⟨Lq, hLq_len, hLq⟩ := hdist_spec q hqS
  have hneighbor : ∃ r ∈ S.erase q, q ∈ nbrs r := by
    have hlast : ∀ (u : V) (L : List V),
        IsGraphPathIn nbrs S u q L → u ≠ q → ∃ r ∈ S, r ≠ q ∧ q ∈ nbrs r := by
      intro u L hL
      induction L generalizing u with
      | nil => intro hne; exact absurd hL.2 hne
      | cons a rest ih =>
        intro _
        rcases hL with ⟨huS, haS, hadj, hrest⟩
        cases rest with
        | nil =>
          rcases hrest with ⟨_, rfl⟩
          exact ⟨u, huS, fun h => hirrefl u (h ▸ hadj), hadj⟩
        | cons b rest2 =>
          by_cases haq : a = q
          · subst haq
            exact ⟨u, huS, fun h => hirrefl u (h ▸ hadj), hadj⟩
          · exact ih a hrest haq
    obtain ⟨r, hrS, hrq, hadj⟩ := hlast v₀ Lq hLq hq_ne.symm
    exact ⟨r, Finset.mem_erase.mpr ⟨hrq, hrS⟩, hadj⟩
  have hconn_er : IsGraphConnected nbrs (S.erase q) := by
    have hto_v0 : ∀ x ∈ S.erase q, ∃ L, IsGraphPathIn nbrs (S.erase q) v₀ x L := by
      intro x hx
      have hx_ne : x ≠ q := (Finset.mem_erase.mp hx).1
      have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
      obtain ⟨Lx, hLx_len, hLx⟩ := hdist_spec x hxS
      have hq_not_in : q ∉ Lx := by
        intro hmem
        obtain ⟨L', hL', hlen'⟩ := hLx.prefix_of_mem hmem hx_ne.symm
        have hmin := hdist_min q hqS L' hL'
        have hle := hq_max x hxS
        omega
      exact ⟨Lx, hLx.to_erase hq_ne.symm hq_not_in⟩
    intro x hx y hy
    obtain ⟨Lx, hLx⟩ := hto_v0 x hx
    obtain ⟨Ly, hLy⟩ := hto_v0 y hy
    obtain ⟨Lx_rev, hLx_rev⟩ := hLx.reverse_aux hsymm
    exact ⟨Lx_rev ++ Ly, hLx_rev.append hLy⟩
  exact ⟨q, hqS, hq_ne, hneighbor, hconn_er⟩

/-- Step function indexing neighbors of `v` by `Fin D` whenever `(nbrs v).card ≤ D`. -/
noncomputable def stepOfDeg (nbrs : V → Finset V) (D : ℕ) (v : V) (i : Fin D) : V :=
  if h : i.val < (nbrs v).card then
    ((nbrs v).equivFin.symm ⟨i.val, h⟩).1
  else v

omit [DecidableEq V] in
lemma exists_stepOfDeg_of_mem {nbrs : V → Finset V} {D : ℕ}
    (hdeg : ∀ v, (nbrs v).card ≤ D) {u v : V} (hv : v ∈ nbrs u) :
    ∃ i : Fin D, stepOfDeg nbrs D u i = v := by
  let j : Fin (nbrs u).card := (nbrs u).equivFin ⟨v, hv⟩
  let i : Fin D := ⟨j.val, lt_of_lt_of_le j.isLt (hdeg u)⟩
  refine ⟨i, ?_⟩
  unfold stepOfDeg
  simp only [i, j, dif_pos j.isLt, Fin.eta, Equiv.symm_apply_apply]

/-- Endpoint of a walk `w : List (Fin D)` starting at `v`. -/
noncomputable def graphWalkEnd (nbrs : V → Finset V) (D : ℕ) : V → List (Fin D) → V
  | v, [] => v
  | v, i :: rest => graphWalkEnd nbrs D (stepOfDeg nbrs D v i) rest

/-- Set of all vertices visited by a walk `w : List (Fin D)` starting at `v`. -/
noncomputable def graphWalkVisited (nbrs : V → Finset V) (D : ℕ) : V → List (Fin D) → Finset V
  | v, [] => {v}
  | v, i :: rest => insert v (graphWalkVisited nbrs D (stepOfDeg nbrs D v i) rest)

lemma mem_graphWalkVisited_start (nbrs : V → Finset V) (D : ℕ) (v : V) (w : List (Fin D)) :
    v ∈ graphWalkVisited nbrs D v w := by
  cases w <;> simp [graphWalkVisited]

omit [DecidableEq V] in
lemma graphWalkEnd_append (nbrs : V → Finset V) (D : ℕ) (v : V) (w₁ w₂ : List (Fin D)) :
    graphWalkEnd nbrs D v (w₁ ++ w₂) = graphWalkEnd nbrs D (graphWalkEnd nbrs D v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons i rest ih => exact ih (stepOfDeg nbrs D v i)

lemma graphWalkVisited_append (nbrs : V → Finset V) (D : ℕ) (v : V) (w₁ w₂ : List (Fin D)) :
    graphWalkVisited nbrs D v (w₁ ++ w₂) =
      graphWalkVisited nbrs D v w₁ ∪ graphWalkVisited nbrs D (graphWalkEnd nbrs D v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil =>
    simp only [List.nil_append, graphWalkVisited, graphWalkEnd, Finset.singleton_union]
    exact (Finset.insert_eq_of_mem (mem_graphWalkVisited_start nbrs D v w₂)).symm
  | cons i rest ih =>
    simp only [List.cons_append, graphWalkVisited, graphWalkEnd, ih, Finset.insert_union]

lemma exists_split_of_mem_graphWalkVisited {nbrs : V → Finset V} {D : ℕ}
    {v r : V} {w : List (Fin D)} (hr : r ∈ graphWalkVisited nbrs D v w) :
    ∃ w₁ w₂ : List (Fin D), w = w₁ ++ w₂ ∧ graphWalkEnd nbrs D v w₁ = r := by
  induction w generalizing v with
  | nil =>
    simp only [graphWalkVisited, Finset.mem_singleton] at hr
    exact ⟨[], [], rfl, hr.symm⟩
  | cons i rest ih =>
    simp only [graphWalkVisited, Finset.mem_insert] at hr
    rcases hr with rfl | hrest
    · exact ⟨[], i :: rest, rfl, rfl⟩
    · obtain ⟨w₁, w₂, heq, hend⟩ := ih hrest
      exact ⟨i :: w₁, w₂, by simp [heq], hend⟩

/-- **General Degree-`D` Euler-Tour Spanning-Tree Surjection:**
    Every connected finite subset `S : Finset V` of cardinality `k ≥ 1` containing `v₀`
    in a symmetric irreflexive graph of maximum degree `≤ D` is the exact visited set
    of a closed walk `w : List (Fin D)` of length `2 * (k - 1)` starting and ending at `v₀`. -/
theorem euler_tour_surjection_of_deg_le
    {nbrs : V → Finset V} {D : ℕ}
    (hsymm : ∀ x y, y ∈ nbrs x → x ∈ nbrs y)
    (hirrefl : ∀ x, x ∉ nbrs x)
    (hdeg : ∀ v, (nbrs v).card ≤ D)
    {v₀ : V} :
    ∀ (k : ℕ), 1 ≤ k → ∀ (S : Finset V),
      IsGraphConnected nbrs S → v₀ ∈ S → S.card = k →
        ∃ w : List (Fin D),
          w.length = 2 * (k - 1) ∧
          graphWalkEnd nbrs D v₀ w = v₀ ∧
          graphWalkVisited nbrs D v₀ w = S := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ S hconn hv₀ hcard
    cases m with
    | zero =>
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      have hxv : x = v₀ := (Finset.mem_singleton.mp hv₀).symm
      subst hxv
      refine ⟨[], by simp, rfl, ?_⟩
      simp [graphWalkVisited]
    | succ n =>
      obtain ⟨q, hqS, hq_ne, ⟨r, hr_er, hrq⟩, hconn_er⟩ :=
        exists_removable_leaf_of_isGraphConnected hsymm hirrefl hv₀ hconn (by omega)
      have hv₀_er : v₀ ∈ S.erase q := Finset.mem_erase.mpr ⟨hq_ne.symm, hv₀⟩
      have hcard_er : (S.erase q).card = n + 1 := by
        rw [Finset.card_erase_of_mem hqS, hcard]
        omega
      obtain ⟨w', hw'_len, hw'_end, hw'_vis⟩ :=
        ih (by omega) (S.erase q) hconn_er hv₀_er hcard_er
      have hr_vis : r ∈ graphWalkVisited nbrs D v₀ w' := hw'_vis.symm ▸ hr_er
      obtain ⟨w₁, w₂, hw'_split, hw₁_end⟩ := exists_split_of_mem_graphWalkVisited hr_vis
      obtain ⟨i_rq, hi_rq⟩ := exists_stepOfDeg_of_mem hdeg hrq
      obtain ⟨i_qr, hi_qr⟩ := exists_stepOfDeg_of_mem hdeg (hsymm r q hrq)
      let w : List (Fin D) := (w₁ ++ [i_rq, i_qr]) ++ w₂
      have hdetour_end : graphWalkEnd nbrs D r [i_rq, i_qr] = r := by
        simp [graphWalkEnd, hi_rq, hi_qr]
      have hdetour_vis : graphWalkVisited nbrs D r [i_rq, i_qr] = {r, q} := by
        ext x
        simp only [graphWalkVisited, hi_rq, hi_qr, Finset.mem_insert, Finset.mem_singleton]
        tauto
      refine ⟨w, ?_, ?_, ?_⟩
      · have hlen_split : w₁.length + w₂.length = 2 * n := by
          have := congrArg List.length hw'_split
          simp only [List.length_append] at this
          omega
        simp only [w, List.length_append, List.length_cons, List.length_nil]
        omega
      · dsimp only [w]
        rw [graphWalkEnd_append, graphWalkEnd_append, hw₁_end, hdetour_end, ← hw₁_end,
          ← graphWalkEnd_append, ← hw'_split, hw'_end]
      · dsimp only [w]
        rw [graphWalkVisited_append, graphWalkVisited_append, graphWalkEnd_append, hw₁_end,
          hdetour_end, hdetour_vis]
        have hbase_vis :
            graphWalkVisited nbrs D v₀ w₁ ∪ graphWalkVisited nbrs D r w₂ = S.erase q := by
          rw [← hw₁_end, ← graphWalkVisited_append, ← hw'_split, hw'_vis]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hx | (rfl | rfl)) | hx)
          · have : x ∈ S.erase q := hbase_vis ▸ Finset.mem_union_left _ hx
            exact (Finset.mem_erase.mp this).2
          · exact (Finset.mem_erase.mp hr_er).2
          · exact hqS
          · have : x ∈ S.erase q := hbase_vis ▸ Finset.mem_union_right _ hx
            exact (Finset.mem_erase.mp this).2
        · intro hxS
          by_cases hxq : x = q
          · subst hxq; exact Or.inl (Or.inr (Or.inr rfl))
          · have hx_er : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxq, hxS⟩
            have hx_base : x ∈ graphWalkVisited nbrs D v₀ w₁ ∪ graphWalkVisited nbrs D r w₂ :=
              hbase_vis.symm ▸ hx_er
            rcases Finset.mem_union.mp hx_base with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2

/-- Finite set of all connected clusters of cardinality `k` containing `v₀` in a degree-`≤ D`
    graph, constructed explicitly as the image of length-`2(k-1)` walks filtered by
    connectivity and cardinality. -/
noncomputable def rootedGraphClusters (nbrs : V → Finset V) (D : ℕ) (v₀ : V) (k : ℕ) :
    Finset (Finset V) :=
  by
    classical
    exact ((Finset.univ : Finset (Fin (2 * (k - 1)) → Fin D)).image
      (fun f => graphWalkVisited nbrs D v₀ (List.ofFn f))).filter
      (fun S => IsGraphConnected nbrs S ∧ v₀ ∈ S ∧ S.card = k)

/-- Exact characterization of `rootedGraphClusters` for `1 ≤ k`. -/
theorem mem_rootedGraphClusters_iff
    {nbrs : V → Finset V} {D : ℕ}
    (hsymm : ∀ x y, y ∈ nbrs x → x ∈ nbrs y)
    (hirrefl : ∀ x, x ∉ nbrs x)
    (hdeg : ∀ v, (nbrs v).card ≤ D)
    {v₀ : V} {k : ℕ} (hk : 1 ≤ k) (S : Finset V) :
    S ∈ rootedGraphClusters nbrs D v₀ k ↔
      IsGraphConnected nbrs S ∧ v₀ ∈ S ∧ S.card = k := by
  classical
  unfold rootedGraphClusters
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · rintro ⟨hconn, hv₀, hcard⟩
    refine ⟨?_, hconn, hv₀, hcard⟩
    obtain ⟨w, hw_len, _, hw_vis⟩ :=
      euler_tour_surjection_of_deg_le hsymm hirrefl hdeg k hk S hconn hv₀ hcard
    refine ⟨fun i => w.get ⟨i.val, by omega⟩, ?_⟩
    have hofFn : List.ofFn (fun i : Fin (2 * (k - 1)) => w.get ⟨i.val, by omega⟩) = w := by
      refine List.ext_get ?_ ?_
      · simp [hw_len]
      · intro i hi1 hi2
        simp
    rw [hofFn, hw_vis]

/-- **HEADLINE GENERAL GRAPH ENTROPY THEOREM (`rootedGraphClusters_card_le`):**
    In ANY symmetric irreflexive graph of maximum degree `≤ D`, the number of rooted
    connected clusters of size `k` containing `v₀` is unconditionally bounded by
      `(rootedGraphClusters nbrs D v₀ k).card ≤ (D ^ 2) ^ (k - 1)`. -/
theorem rootedGraphClusters_card_le (nbrs : V → Finset V) (D : ℕ) (v₀ : V) (k : ℕ) :
    (rootedGraphClusters nbrs D v₀ k).card ≤ (D ^ 2) ^ (k - 1) := by
  classical
  unfold rootedGraphClusters
  calc
    (((Finset.univ : Finset (Fin (2 * (k - 1)) → Fin D)).image
        (fun f => graphWalkVisited nbrs D v₀ (List.ofFn f))).filter _).card
        ≤ ((Finset.univ : Finset (Fin (2 * (k - 1)) → Fin D)).image
            (fun f => graphWalkVisited nbrs D v₀ (List.ofFn f))).card :=
          Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin (2 * (k - 1)) → Fin D)).card := Finset.card_image_le
    _ = Fintype.card (Fin (2 * (k - 1)) → Fin D) := Finset.card_univ
    _ = D ^ (2 * (k - 1)) := by simp
    _ = (D ^ 2) ^ (k - 1) := by rw [pow_mul]

/-- Shortest-path length bound in any connected `S : Finset V`:
    any two vertices `u, v ∈ S` are joined by a path in `S` of length `≤ S.card - 1`. -/
lemma exists_short_graphPathIn {nbrs : V → Finset V} {S : Finset V}
    (hconn : IsGraphConnected nbrs S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    ∃ L : List V, IsGraphPathIn nbrs S u v L ∧ L.length ≤ S.card - 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ L : List V, L.length = n ∧ IsGraphPathIn nbrs S u v L := by
    obtain ⟨L, hL⟩ := hconn u hu v hv
    exact ⟨L.length, L, rfl, hL⟩
  let n := Nat.find hex
  obtain ⟨L, hL_len, hL⟩ := Nat.find_spec hex
  have hmin : ∀ L', IsGraphPathIn nbrs S u v L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hL_len]
    exact Nat.find_min' hex ⟨L', rfl, hL'⟩
  -- A shortest path has no repeated vertices in `u :: L`!
  have hnodup_helper : ∀ (a : V) (P : List V),
      IsGraphPathIn nbrs S a v P →
      (∀ P', IsGraphPathIn nbrs S a v P' → P.length ≤ P'.length) →
      (a :: P).Nodup ∧ ∀ x ∈ a :: P, x ∈ S := by
    intro a P
    induction P generalizing a with
    | nil =>
      intro hP _
      refine ⟨List.nodup_singleton a, ?_⟩
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hP.1
    | cons r rest ih =>
      intro hP hPmin
      rcases hP with ⟨haS, hrS, hadj, hrest⟩
      have hrest_min : ∀ P', IsGraphPathIn nbrs S r v P' → rest.length ≤ P'.length := by
        intro P' hP'
        have h := hPmin (r :: P') ⟨haS, hrS, hadj, hP'⟩
        simp only [List.length_cons] at h
        omega
      obtain ⟨hnd_rest, hmem_rest⟩ := ih r hrest hrest_min
      have ha_not_in : a ∉ r :: rest := by
        intro hmem
        -- Find the tail starting from `a` inside `r :: rest`, giving a strictly shorter path!
        have htail : ∀ (b : V) (Q : List V), IsGraphPathIn nbrs S b v Q →
            a ∈ b :: Q → ∃ Q', IsGraphPathIn nbrs S a v Q' ∧ Q'.length ≤ Q.length := by
          intro b Q
          induction Q generalizing b with
          | nil =>
            intro hQ ha_mem
            have hab : a = b := List.mem_singleton.mp ha_mem
            subst hab
            exact ⟨[], hQ, le_rfl⟩
          | cons c restQ ihQ =>
            intro hQ ha_mem
            rcases List.mem_cons.mp ha_mem with rfl | ha_tail
            · exact ⟨c :: restQ, hQ, le_rfl⟩
            · obtain ⟨Q', hQ', hlen'⟩ := ihQ c hQ.2.2.2 ha_tail
              exact ⟨Q', hQ', by simp; omega⟩
        obtain ⟨Q', hQ', hQ'_len⟩ := htail r rest hrest hmem
        have hle := hPmin Q' hQ'
        simp only [List.length_cons] at hle
        omega
      refine ⟨List.nodup_cons.mpr ⟨ha_not_in, hnd_rest⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx_tail
      · exact haS
      · exact hmem_rest x hx_tail
  obtain ⟨hnd, hmem⟩ := hnodup_helper u L hL hmin
  have hsub : (u :: L).toFinset ⊆ S := by
    intro x hx
    exact hmem x (List.mem_toFinset.mp hx)
  have hcard_le : (u :: L).length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  simp only [List.length_cons] at hcard_le
  exact ⟨L, hL, by omega⟩

end GeneralGraphEulerTour

-- ============================================================================
-- Section 1b: Coarse 4D Block-Tile Lattice (`Block4D := Site4D`, Degree 8)
-- ============================================================================

section Block4DGeometry

/-- Coarse 4D block-tile lattice site in `ℤ^4` (each `B : Block4D` indexes a `2^4` block). -/
abbrev Block4D := Site4D

/-- The 8 nearest-neighbor blocks of `x : Block4D` in `ℤ^4` (`x ± e_μ`, `μ ∈ Fin 4`). -/
def blockNeighbors4D (x : Block4D) : Finset Block4D :=
  ((Finset.univ : Finset (Fin 4)) ×ˢ ({false, true} : Finset Bool)).image
    (fun ⟨μ, neg⟩ => if neg then back4D x μ else step4D x μ)

/-- Nearest-neighbor adjacency in the 4D block-tile lattice (`degree = 8`). -/
def blockAdj4D (x y : Block4D) : Prop :=
  y ∈ blockNeighbors4D x

instance : DecidableRel blockAdj4D := fun x y => by
  unfold blockAdj4D
  infer_instance

lemma mem_blockNeighbors4D_iff (x y : Block4D) :
    y ∈ blockNeighbors4D x ↔ ∃ μ : Fin 4, y = step4D x μ ∨ y = back4D x μ := by
  unfold blockNeighbors4D
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, true_and, Prod.exists]
  constructor
  · rintro ⟨μ, b, _, rfl⟩
    cases b
    · exact ⟨μ, Or.inl rfl⟩
    · exact ⟨μ, Or.inr rfl⟩
  · rintro ⟨μ, rfl | rfl⟩
    · exact ⟨μ, false, Or.inl rfl, rfl⟩
    · exact ⟨μ, true, Or.inr rfl, rfl⟩

lemma blockAdj4D_symm {x y : Block4D} (h : blockAdj4D x y) : blockAdj4D y x := by
  rw [blockAdj4D, mem_blockNeighbors4D_iff] at h ⊢
  rcases h with ⟨μ, rfl | rfl⟩
  · exact ⟨μ, Or.inr (back4D_step4D x μ).symm⟩
  · exact ⟨μ, Or.inl (step4D_back4D x μ).symm⟩

lemma blockAdj4D_irrefl (x : Block4D) : ¬ blockAdj4D x x := by
  rw [blockAdj4D, mem_blockNeighbors4D_iff]
  rintro ⟨μ, h | h⟩
  · exact step4D_ne_self x μ h.symm
  · exact back4D_ne_self x μ h.symm

lemma back4D_ne_back4D_of_ne (x : Block4D) {μ ν : Fin 4} (h : μ ≠ ν) :
    back4D x μ ≠ back4D x ν := by
  intro heq
  have := congrFun heq μ
  rw [back4D_apply_same, back4D_apply_ne x h] at this
  omega

/-- Every block in the 4D hypercubic block-tile lattice has exact degree **8**. -/
theorem blockNeighbors4D_card_eq_eight (x : Block4D) :
    (blockNeighbors4D x).card = 8 := by
  unfold blockNeighbors4D
  rw [Finset.card_image_of_injOn]
  · simp
  · rintro ⟨μ₁, b₁⟩ _ ⟨μ₂, b₂⟩ _ heq
    dsimp only at heq
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      by_contra hne
      have hμ : μ₁ ≠ μ₂ := fun h => hne (by subst h; rfl)
      exact step4D_ne_step4D_of_ne x hμ heq
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact absurd heq (step4D_ne_back4D x μ₁ μ₂)
    · simp only [Bool.false_eq_true, ↓reduceIte] at heq
      exact absurd heq.symm (step4D_ne_back4D x μ₂ μ₁)
    · simp only [↓reduceIte] at heq
      by_contra hne
      have hμ : μ₁ ≠ μ₂ := fun h => hne (by subst h; rfl)
      exact back4D_ne_back4D_of_ne x hμ heq

lemma siteDist4D_back4D (x : Block4D) (μ : Fin 4) :
    siteDist4D x (back4D x μ) = 1 := by
  rw [siteDist4D_comm]
  simpa [step4D_back4D] using siteDist4D_step4D (back4D x μ) μ

lemma siteDist4D_eq_one_of_blockAdj4D {x y : Block4D} (h : blockAdj4D x y) :
    siteDist4D x y = 1 := by
  rw [blockAdj4D, mem_blockNeighbors4D_iff] at h
  rcases h with ⟨μ, rfl | rfl⟩
  · exact siteDist4D_step4D x μ
  · exact siteDist4D_back4D x μ

/-- Connectedness of a finite block cluster in the 4D nearest-neighbor block graph. -/
def IsBlockConnected4D (X : Finset Block4D) : Prop :=
  IsGraphConnected blockNeighbors4D X

/-- Finite set of all rooted connected 4D block clusters of size `k` containing `x₀`. -/
noncomputable def rootedBlockClusters4D (x₀ : Block4D) (k : ℕ) : Finset (Finset Block4D) :=
  rootedGraphClusters blockNeighbors4D 8 x₀ k

theorem mem_rootedBlockClusters4D_iff {x₀ : Block4D} {k : ℕ} (hk : 1 ≤ k) (X : Finset Block4D) :
    X ∈ rootedBlockClusters4D x₀ k ↔ IsBlockConnected4D X ∧ x₀ ∈ X ∧ X.card = k :=
  mem_rootedGraphClusters_iff (fun _ _ h => blockAdj4D_symm h) blockAdj4D_irrefl
    (fun v => (blockNeighbors4D_card_eq_eight v).le) hk X

/-- **HEADLINE ENTROPY THEOREM (`rootedBlockClusters4D_card_le`):**
    Unconditional 4D connected block-cluster entropy bound (Euler tour on `ℤ^4`, degree 8):
    for EVERY root block `x₀ : Block4D` and EVERY cluster size `k : ℕ`,
      `(rootedBlockClusters4D x₀ k).card ≤ 64 ^ (k - 1)`. -/
theorem rootedBlockClusters4D_card_le (x₀ : Block4D) (k : ℕ) :
    (rootedBlockClusters4D x₀ k).card ≤ 64 ^ (k - 1) := by
  have h := rootedGraphClusters_card_le blockNeighbors4D 8 x₀ k
  simpa only [rootedBlockClusters4D, show 8 ^ 2 = 64 by norm_num] using h

/-- **4D Block-Cluster Diameter Bound:**
    In any connected 4D block cluster `X`, the `L¹` (Manhattan) distance between any two
    blocks `u, v ∈ X` is at most `X.card - 1`. -/
theorem siteDist4D_le_card_sub_one_of_isBlockConnected4D {X : Finset Block4D}
    (hconn : IsBlockConnected4D X) {u v : Block4D} (hu : u ∈ X) (hv : v ∈ X) :
    siteDist4D u v ≤ X.card - 1 := by
  obtain ⟨L, hL, hlen⟩ := exists_short_graphPathIn hconn hu hv
  have hpath_dist : ∀ (a : Block4D) (P : List Block4D),
      IsGraphPathIn blockNeighbors4D X a v P → siteDist4D a v ≤ P.length := by
    intro a P
    induction P generalizing a with
    | nil =>
      intro hP
      rw [hP.2, siteDist4D_self]
      exact Nat.zero_le _
    | cons r rest ih =>
      intro hP
      rcases hP with ⟨_, _, hadj, hrest⟩
      have h1 : siteDist4D a r = 1 := siteDist4D_eq_one_of_blockAdj4D hadj
      have h2 : siteDist4D r v ≤ rest.length := ih r hrest
      have htri := siteDist4D_triangle a r v
      simp only [List.length_cons]
      omega
  exact le_trans (hpath_dist u L hL) hlen

end Block4DGeometry

-- ============================================================================
-- Section 2: 4D Block-Tile Gauge-Invariant Large-Field Event &
--            Volume-Uniform Multi-Block Chessboard Suppression on `T_L^4`
-- ============================================================================

section MultiBlockChessboardSuppression

/-- **Gauge-Invariant Block Large-Field Event on a Finite Lattice `L`:**
    Given a block's plaquette set `P_B : Finset (Fin L.P)`, the event that at least
    one plaquette `p ∈ P_B` has Wilson defect `1 - halfTr(U_p) ≥ ε`. -/
def blockLargeFieldEvent (L : SU2PhysicalWilson.FiniteLattice)
    (P_B : Finset (Fin L.P)) (ε : ℝ) : Set (SU2PhysicalWilson.GaugeConfig L.E) :=
  { U | ∃ p ∈ P_B, ε ≤ 1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p) }

/-- `blockLargeFieldEvent L P_B ε` is 100% locally `SU(2)` gauge-invariant. -/
theorem blockLargeFieldEvent_gauge_invariant (L : SU2PhysicalWilson.FiniteLattice)
    (P_B : Finset (Fin L.P)) (ε : ℝ)
    (g : SU2PhysicalWilson.GaugeTransform L.V) (U : SU2PhysicalWilson.GaugeConfig L.E) :
    SU2PhysicalWilson.applyGauge L g U ∈ blockLargeFieldEvent L P_B ε ↔
      U ∈ blockLargeFieldEvent L P_B ε := by
  simp only [blockLargeFieldEvent, Set.mem_setOf_eq,
    SU2PhysicalWilson.halfTr_plaqHolonomy_gauge_invariant]

/-- `blockLargeFieldEvent L P_B ε` is Borel measurable. -/
theorem measurableSet_blockLargeFieldEvent (L : SU2PhysicalWilson.FiniteLattice)
    (P_B : Finset (Fin L.P)) (ε : ℝ) :
    MeasurableSet (blockLargeFieldEvent L P_B ε) := by
  have heq : blockLargeFieldEvent L P_B ε =
      ⋃ p ∈ P_B,
        { U : SU2PhysicalWilson.GaugeConfig L.E |
            ε ≤ 1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p) } := by
    ext U
    simp [blockLargeFieldEvent]
  rw [heq]
  refine Finset.measurableSet_biUnion P_B fun p _ => ?_
  have hcont : Continuous (fun U : SU2PhysicalWilson.GaugeConfig L.E =>
      1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) :=
    continuous_const.sub
      (SU2PhysicalWilson.continuous_halfTr.comp (SU2PhysicalWilson.continuous_plaqHolonomy L p))
  exact (isClosed_le continuous_const hcont).measurableSet

/-- The all-block disseminated large-field event on a 4D block torus `Torus4D k₀ k₁ k₂ k₃`:
    every block `B` simultaneously exhibits a large-field plaquette with defect `≥ ε`. -/
def allBlocksLargeFieldEvent {k₀ k₁ k₂ k₃ : ℕ}
    (L : SU2PhysicalWilson.FiniteLattice)
    (blockPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P)) (ε : ℝ) :
    Set (SU2PhysicalWilson.GaugeConfig L.E) :=
  ⋂ B : Torus4D k₀ k₁ k₂ k₃, blockLargeFieldEvent L (blockPlaqs B) ε

lemma measurableSet_allBlocksLargeFieldEvent {k₀ k₁ k₂ k₃ : ℕ}
    (L : SU2PhysicalWilson.FiniteLattice)
    (blockPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P)) (ε : ℝ) :
    MeasurableSet (allBlocksLargeFieldEvent L blockPlaqs ε) :=
  MeasurableSet.iInter fun B => measurableSet_blockLargeFieldEvent L (blockPlaqs B) ε

/-- **Pointwise Multi-Block Wilson Defect Lower Bound:**
    If the block plaquette sets `blockPlaqs B` are pairwise disjoint across the 4D block
    torus `Torus4D k₀ k₁ k₂ k₃`, then on `allBlocksLargeFieldEvent L blockPlaqs ε` the
    total lattice Wilson defect is at least `ε * torus4DVol k₀ k₁ k₂ k₃`. -/
theorem allBlocksLargeField_defect_ge {k₀ k₁ k₂ k₃ : ℕ}
    (L : SU2PhysicalWilson.FiniteLattice)
    (blockPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P))
    (hdisj : Pairwise (fun B₁ B₂ => Disjoint (blockPlaqs B₁) (blockPlaqs B₂)))
    (ε : ℝ) {U : SU2PhysicalWilson.GaugeConfig L.E}
    (hU : U ∈ allBlocksLargeFieldEvent L blockPlaqs ε) :
    ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ) ≤ SU2WilsonFreeEnergy.wilsonDefect L U := by
  have hnn_plaq : ∀ p : Fin L.P,
      0 ≤ 1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p) :=
    fun p => sub_nonneg.mpr (SU2PhysicalWilson.halfTr_mem_Icc _).2
  have hB_ge : ∀ B : Torus4D k₀ k₁ k₂ k₃,
      ε ≤ ∑ p ∈ blockPlaqs B,
        (1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) := by
    intro B
    have hmem : U ∈ blockLargeFieldEvent L (blockPlaqs B) ε := Set.mem_iInter.mp hU B
    rcases hmem with ⟨p₀, hp₀, hdef₀⟩
    have hsingle :
        1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p₀) ≤
          ∑ p ∈ blockPlaqs B,
            (1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) :=
      Finset.single_le_sum (fun p _ => hnn_plaq p) hp₀
    linarith
  have hbiUnion_sub :
      (Finset.univ : Finset (Torus4D k₀ k₁ k₂ k₃)).biUnion blockPlaqs ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard_torus : Fintype.card (Torus4D k₀ k₁ k₂ k₃) = torus4DVol k₀ k₁ k₂ k₃ := by
    simp [Torus4D, torus4DVol]
  calc
    ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)
        = ∑ _B : Torus4D k₀ k₁ k₂ k₃, ε := by
            rw [Finset.sum_const, Finset.card_univ, hcard_torus, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ B : Torus4D k₀ k₁ k₂ k₃,
          ∑ p ∈ blockPlaqs B,
            (1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) :=
          Finset.sum_le_sum fun B _ => hB_ge B
    _ = ∑ p ∈ (Finset.univ : Finset (Torus4D k₀ k₁ k₂ k₃)).biUnion blockPlaqs,
          (1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) :=
          (Finset.sum_biUnion (fun B₁ _ B₂ _ hne => hdisj hne)).symm
    _ ≤ ∑ p : Fin L.P,
          (1 - SU2PhysicalWilson.halfTr (SU2PhysicalWilson.plaqHolonomy L U p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub (fun p _ _ => hnn_plaq p)
    _ = SU2WilsonFreeEnergy.wilsonDefect L U := rfl

/-- Normalized probability of a measurable event `A` under the physical finite-volume
    `SU(2)` Wilson measure `smallFieldZ` on `L`. -/
noncomputable def wilsonEventProb (β : ℝ) (L : SU2PhysicalWilson.FiniteLattice)
    (μH : Measure SU2PhysicalWilson.SU2) (A : Set (SU2PhysicalWilson.GaugeConfig L.E)) : ℝ :=
  (∫ U in A, Real.exp (-β * SU2WilsonFreeEnergy.wilsonDefect L U)
    ∂(SU2PhysicalWilson.prodHaarMeasure L.E μH)) /
    SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)

/-- **All-Block Disseminated Large-Field Probability Bound on `Torus4D`:**
    For EVERY `β ≥ 0` and pairwise disjoint block plaquette sets `blockPlaqs`:
      `wilsonEventProb β L μH (allBlocksLargeFieldEvent L blockPlaqs ε) ≤`
      `exp (-β * ε * torus4DVol k₀ k₁ k₂ k₃) / smallFieldZ β L (prodHaarMeasure L.E μH)`. -/
theorem allBlocksLargeField_prob_le {k₀ k₁ k₂ k₃ : ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (L : SU2PhysicalWilson.FiniteLattice)
    (μH : Measure SU2PhysicalWilson.SU2) [IsProbabilityMeasure μH]
    (blockPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P))
    (hdisj : Pairwise (fun B₁ B₂ => Disjoint (blockPlaqs B₁) (blockPlaqs B₂)))
    (ε : ℝ) :
    wilsonEventProb β L μH (allBlocksLargeFieldEvent L blockPlaqs ε) ≤
      Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) /
        SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH) := by
  set μ := SU2PhysicalWilson.prodHaarMeasure L.E μH
  haveI : IsProbabilityMeasure μ := by unfold μ SU2PhysicalWilson.prodHaarMeasure; infer_instance
  set A := allBlocksLargeFieldEvent L blockPlaqs ε
  have hA_meas : MeasurableSet A := measurableSet_allBlocksLargeFieldEvent L blockPlaqs ε
  have hZpos : 0 < SU2WilsonFreeEnergy.smallFieldZ β L μ :=
    SU2WilsonFreeEnergy.smallFieldZ_pos β L μ
  have hf_cont : Continuous (fun U : SU2PhysicalWilson.GaugeConfig L.E =>
      Real.exp (-β * SU2WilsonFreeEnergy.wilsonDefect L U)) :=
    Real.continuous_exp.comp (continuous_const.mul (SU2WilsonFreeEnergy.continuous_wilsonDefect L))
  have hf_int : Integrable (fun U : SU2PhysicalWilson.GaugeConfig L.E =>
      Real.exp (-β * SU2WilsonFreeEnergy.wilsonDefect L U)) μ :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum :
      ∫ U in A, Real.exp (-β * SU2WilsonFreeEnergy.wilsonDefect L U) ∂μ ≤
        Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) := by
    calc
      ∫ U in A, Real.exp (-β * SU2WilsonFreeEnergy.wilsonDefect L U) ∂μ
          ≤ ∫ _U in A, Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) ∂μ := by
            refine setIntegral_mono_on hf_int.integrableOn integrableOn_const hA_meas ?_
            intro U hU
            refine Real.exp_le_exp.mpr ?_
            have hdef := allBlocksLargeField_defect_ge L blockPlaqs hdisj ε hU
            have hmul := mul_le_mul_of_nonneg_left hdef hβ
            linarith
      _ = (μ A).toReal * Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) := by
            simp [Measure.real, smul_eq_mul]
      _ ≤ 1 * Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hle : μ A ≤ 1 := by
              calc μ A ≤ μ Set.univ := measure_mono (Set.subset_univ A)
                _ = 1 := measure_univ
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      _ = Real.exp (-β * ε * (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) := one_mul _
  exact div_le_div_of_nonneg_right hnum hZpos.le

/-- Explicit closed-form weak-coupling chessboard threshold `β_cb(ε) ≥ 1` for a 4D
    `2^4`-block tiling (`16` fine sites per block), **completely independent of torus volume**. -/
noncomputable def betaChessboardBlock4D (ε : ℝ) : ℝ :=
  betaThreshold ε 96 (16 * (12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2)))

lemma one_le_betaChessboardBlock4D (ε : ℝ) : 1 ≤ betaChessboardBlock4D ε :=
  one_le_betaThreshold _ _ _

/-- **HEADLINE THEOREM 1A (`su2_4d_multiblock_chessboard_volume_uniform_suppression`):**
    **Volume-Uniform 4D Multi-Block Chessboard Large-Field Suppression on Arbitrary Finite `T_L^4`
    (with Gauge-Fixed Free-Energy Hypothesis Completely Discharged!).**
    Let `T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A` be any normalized 4D reflection-positive
    block-torus expectation on `V_blk = 2^{k₀+k₁+k₂+k₃}` elementary `2^4`-blocks tiling a
    fine 4D periodic lattice `L` (`V_fine = 16 * V_blk`, `L.E = 4 * V_fine`, `L.P = 6 * V_fine`)
    equipped with a `RootedForest` spanning tree of `V_fine - 1` edges and pairwise disjoint
    block plaquette sets `blockPlaqs`.
    Then for ALL `ε > 0`, ALL `β ≥ betaChessboardBlock4D ε` (**independent of `k₀, k₁, k₂, k₃`**),
    and EVERY finite subset `X` of blocks on `Torus4D k₀ k₁ k₂ k₃`:
      `|T.E (subsetAssign oneObs I X)| ≤ (Real.exp (-(1 / 2) * β * ε)) ^ X.card`. -/
theorem su2_4d_multiblock_chessboard_volume_uniform_suppression
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    (L : SU2PhysicalWilson.FiniteLattice)
    (hE : L.E = 4 * (16 * torus4DVol k₀ k₁ k₂ k₃))
    (hP : L.P = 6 * (16 * torus4DVol k₀ k₁ k₂ k₃))
    (μH : Measure SU2PhysicalWilson.SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : SU2PhysicalWilson.HasWeylSemicircleLaw μH)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (F : SU2MaximalTreeAndExact2DWilson.RootedForest L isTree)
    (hTree : (Finset.univ.filter isTree).card = 16 * torus4DVol k₀ k₁ k₂ k₃ - 1)
    (blockPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P))
    (hdisj : Pairwise (fun B₁ B₂ => Disjoint (blockPlaqs B₁) (blockPlaqs B₂)))
    {β ε : ℝ} (hε : 0 < ε) (hβ : betaChessboardBlock4D ε ≤ β)
    (hmatch : T.E (fun _ => I) ≤
      wilsonEventProb β L μH (allBlocksLargeFieldEvent L blockPlaqs ε))
    (X : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I X)| ≤ (Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ X.card := by
  set V_blk : ℕ := torus4DVol k₀ k₁ k₂ k₃
  set V_fine : ℕ := 16 * V_blk
  have hVblk_pos : 0 < V_blk := torus4DVol_pos k₀ k₁ k₂ k₃
  have hVfine_ge1 : 1 ≤ V_fine := by omega
  have hβ1 : 1 ≤ β := le_trans (one_le_betaChessboardBlock4D ε) hβ
  have hβ0 : 0 ≤ β := by linarith
  -- Step 1: Discharge the gauge-fixed free-energy density bound on `V_fine = 16 * V_blk`
  have hfe := neg_log_smallFieldZ_4d_gaugeFixed_per_site hβ1 L hVfine_ge1 hE hP μH hLaw
    isTree F hTree
  have hZpos : 0 < SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH) :=
    SU2WilsonFreeEnergy.smallFieldZ_pos β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)
  have hVfine_pos : (0 : ℝ) < (V_fine : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVfine_ge1R : (1 : ℝ) ≤ (V_fine : ℝ) := by exact_mod_cast hVfine_ge1
  have hneg_log :
      -Real.log (SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)) ≤
        kappaGaugeFixed4D V_fine β * (V_fine : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hfe hVfine_pos.le
    have hlhs :
        -(1 / (V_fine : ℝ)) *
            Real.log (SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)) *
            (V_fine : ℝ) =
          -Real.log (SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)) := by
      have hne : (V_fine : ℝ) ≠ 0 := hVfine_pos.ne'
      field_simp [hne]
    rwa [hlhs] at hmul
  have hinvZ_le :
      1 / SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH) ≤
        Real.exp (kappaGaugeFixed4D V_fine β * (V_fine : ℝ)) := by
    have hexp := Real.exp_le_exp.mpr hneg_log
    rw [Real.exp_neg, Real.exp_log hZpos, ← one_div] at hexp
    exact hexp
  -- Step 2: Uniformly dominate `16 * kappaGaugeFixed4D V_fine β` by `(1/2) * β * ε`
  have hinvV_le1 : 1 / (V_fine : ℝ) ≤ 1 := (div_le_one hVfine_pos).mpr hVfine_ge1R
  have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg hβ1
  have hlogC_nn : 0 ≤ Real.log (64 * Real.pi * Real.sqrt 2) := by
    refine Real.log_nonneg ?_
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hsq2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hkap_le :
      kappaGaugeFixed4D V_fine β ≤ 6 * Real.log β + (12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2)) := by
    unfold kappaGaugeFixed4D
    have h1 : 3 / (2 * (V_fine : ℝ)) ≤ 3 / 2 := by
      have h2 : (3 / 2 : ℝ) * (1 / (V_fine : ℝ)) ≤ (3 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hinvV_le1 (by norm_num)
      linarith [show 3 / (2 * (V_fine : ℝ)) = (3 / 2 : ℝ) * (1 / (V_fine : ℝ)) by ring]
    have h2 : (9 / 2 + 3 / (2 * (V_fine : ℝ))) * Real.log β ≤ 6 * Real.log β :=
      mul_le_mul_of_nonneg_right (by linarith) hlogβ_nn
    have h3 : (3 + 1 / (V_fine : ℝ)) * Real.log (64 * Real.pi * Real.sqrt 2) ≤
        4 * Real.log (64 * Real.pi * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogC_nn
    linarith
  have hlin := linear_beta_beats_log_entropy hε (by norm_num : (0 : ℝ) < 96)
    (16 * (12 + 4 * Real.log (64 * Real.pi * Real.sqrt 2))) hβ
  have h16kap_le : 16 * kappaGaugeFixed4D V_fine β ≤ (1 / 2 : ℝ) * β * ε := by
    linarith [hlin.1]
  -- Step 3: Bound the disseminated expectation by `(exp (-(1/2) * β * ε)) ^ V_blk`
  have hdissem : T.E (fun _ => I) ≤ (Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ V_blk := by
    have hprob := allBlocksLargeField_prob_le hβ0 L μH blockPlaqs hdisj ε
    have hVfine_cast : (V_fine : ℝ) = 16 * (V_blk : ℝ) := by
      dsimp only [V_fine]; push_cast; ring
    calc
      T.E (fun _ => I)
          ≤ wilsonEventProb β L μH (allBlocksLargeFieldEvent L blockPlaqs ε) := hmatch
      _ ≤ Real.exp (-β * ε * (V_blk : ℝ)) /
            SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH) := hprob
      _ = Real.exp (-β * ε * (V_blk : ℝ)) *
            (1 / SU2WilsonFreeEnergy.smallFieldZ β L (SU2PhysicalWilson.prodHaarMeasure L.E μH)) := by
            ring
      _ ≤ Real.exp (-β * ε * (V_blk : ℝ)) *
            Real.exp (kappaGaugeFixed4D V_fine β * (V_fine : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvZ_le (Real.exp_pos _).le
      _ = Real.exp ((-β * ε + 16 * kappaGaugeFixed4D V_fine β) * (V_blk : ℝ)) := by
            rw [← Real.exp_add, hVfine_cast]; congr 1; ring
      _ ≤ Real.exp ((-(1 / 2 : ℝ) * β * ε) * (V_blk : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg V_blk)
      _ = (Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ V_blk := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  -- Step 4: Apply the 4D hypercubic chessboard estimate and cancel `V_blk`!
  have hcb := chessboard_subset_dissemination_4d T oneObs I hnorm X
  have hI_nn : 0 ≤ T.E (fun _ => I) := by
    rw [← T.axis3_eq (fun _ => I)]
    exact T.axis3.const_nonneg I
  have hpow :
      |T.E (subsetAssign oneObs I X)| ^ V_blk ≤
        ((Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ X.card) ^ V_blk := by
    calc
      |T.E (subsetAssign oneObs I X)| ^ V_blk
          ≤ (T.E (fun _ => I)) ^ X.card := hcb
      _ ≤ ((Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ V_blk) ^ X.card :=
            pow_le_pow_left₀ hI_nn hdissem X.card
      _ = ((Real.exp (-(1 / 2 : ℝ) * β * ε)) ^ X.card) ^ V_blk := by
            rw [← pow_mul, mul_comm V_blk X.card, pow_mul]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg (Real.exp_pos _).le _)
    (Nat.ne_of_gt hVblk_pos)).mp hpow

/-- **HEADLINE THEOREM 1B (`su2_4d_multiblock_chessboard_from_single_block_peierls`):**
    **All-Coupling (`β ≥ 1/10`) Volume-Uniform Multi-Block Chessboard Bound via the Exact
    32-Link Gauge-Invariant Single-Block Faddeev–Popov Peierls Bound:**
    Whenever the all-block disseminated expectation on a normalized 4D reflection-positive
    block torus `T` is bounded by the `V_blk`-th power of the single-block 32-link
    gauge-invariant plaquette large-field probability `fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε)`,
    then for ALL `β ≥ 1 / 10`, ALL `ε > 0`, and EVERY block subset `X`:
      `|T.E (subsetAssign oneObs I X)| ≤ (blockPeierlsConst * Real.exp (-β * ε / 2)) ^ X.card`,
    uniformly in `torus4DVol k₀ k₁ k₂ k₃`. -/
theorem su2_4d_multiblock_chessboard_from_single_block_peierls
    {k₀ k₁ k₂ k₃ : ℕ} {A : Type*}
    (T : ReflectionPositiveTorus4D k₀ k₁ k₂ k₃ A) (oneObs I : A)
    (hnorm : T.E (fun _ => oneObs) = 1)
    {β ε : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) (hε : 0 < ε)
    (hmatch : T.E (fun _ => I) ≤
      (fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε)) ^ (torus4DVol k₀ k₁ k₂ k₃))
    (X : Finset (Torus4D k₀ k₁ k₂ k₃)) :
    |T.E (subsetAssign oneObs I X)| ≤
      (blockPeierlsConst * Real.exp (-β * ε / 2)) ^ X.card := by
  set V_blk : ℕ := torus4DVol k₀ k₁ k₂ k₃
  have hVblk_pos : 0 < V_blk := torus4DVol_pos k₀ k₁ k₂ k₃
  have hpeierls := su2_32link_gauge_invariant_plaq_peierls_beta_independent hβ hε
  have hprob_nn : 0 ≤ fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε) :=
    fullBlockWilsonProb32_nonneg hβ _
  have hconst_nn : 0 ≤ blockPeierlsConst * Real.exp (-β * ε / 2) :=
    le_trans hprob_nn hpeierls
  have hdissem : T.E (fun _ => I) ≤ (blockPeierlsConst * Real.exp (-β * ε / 2)) ^ V_blk :=
    le_trans hmatch (pow_le_pow_left₀ hprob_nn hpeierls V_blk)
  have hcb := chessboard_subset_dissemination_4d T oneObs I hnorm X
  have hI_nn : 0 ≤ T.E (fun _ => I) := by
    rw [← T.axis3_eq (fun _ => I)]
    exact T.axis3.const_nonneg I
  have hpow :
      |T.E (subsetAssign oneObs I X)| ^ V_blk ≤
        ((blockPeierlsConst * Real.exp (-β * ε / 2)) ^ X.card) ^ V_blk := by
    calc
      |T.E (subsetAssign oneObs I X)| ^ V_blk
          ≤ (T.E (fun _ => I)) ^ X.card := hcb
      _ ≤ ((blockPeierlsConst * Real.exp (-β * ε / 2)) ^ V_blk) ^ X.card :=
            pow_le_pow_left₀ hI_nn hdissem X.card
      _ = ((blockPeierlsConst * Real.exp (-β * ε / 2)) ^ X.card) ^ V_blk := by
            rw [← pow_mul, mul_comm V_blk X.card, pow_mul]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hconst_nn _)
    (Nat.ne_of_gt hVblk_pos)).mp hpow

end MultiBlockChessboardSuppression

-- ============================================================================
-- Section 3: Convergent Kotecký–Preiss Large-Field Block-Polymer Gas
--            Uniform in `|Λ_blk|` (Free Energy, Boundary Insensitivity &
--            Exponential Decay of Connected Two-Point Correlations)
-- ============================================================================

section LargeFieldBlockPolymerGas

/-- Finite set of all connected nonempty 4D block-cluster polymers supported inside `Λ_blk`. -/
noncomputable def blockPolymers4D (Λ_blk : Finset Block4D) : Finset (Finset Block4D) :=
  by
    classical
    exact Λ_blk.powerset.filter (fun X => X.Nonempty ∧ IsBlockConnected4D X)

lemma mem_blockPolymers4D_iff (Λ_blk X : Finset Block4D) :
    X ∈ blockPolymers4D Λ_blk ↔ X ⊆ Λ_blk ∧ X.Nonempty ∧ IsBlockConnected4D X := by
  classical
  unfold blockPolymers4D
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Reflexive, symmetric incompatibility relation on 4D block-cluster polymers:
    two clusters are incompatible if they are equal, share a block, or contain
    nearest-neighbor blocks (`siteDist4D ≤ 1`). -/
def blockPolymerIncompat (X Y : Finset Block4D) : Prop :=
  X = Y ∨ ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ blockAdj4D x y

instance : DecidableRel blockPolymerIncompat := fun X Y => by
  unfold blockPolymerIncompat
  infer_instance

lemma blockPolymerIncompat_refl (X : Finset Block4D) : blockPolymerIncompat X X :=
  Or.inl rfl

lemma blockPolymerIncompat_symm (X Y : Finset Block4D) (h : blockPolymerIncompat X Y) :
    blockPolymerIncompat Y X := by
  rcases h with rfl | ⟨x, hx, y, hy, rfl | hadj⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, hy, x, hx, Or.inl rfl⟩
  · exact Or.inr ⟨y, hy, x, hx, Or.inr (blockAdj4D_symm hadj)⟩

/-- Closed neighborhood of a block `x` in `ℤ^4`: `{x} ∪ blockNeighbors4D x` (size `9`). -/
def closedBlockNbhd4D (x : Block4D) : Finset Block4D :=
  insert x (blockNeighbors4D x)

lemma closedBlockNbhd4D_card (x : Block4D) : (closedBlockNbhd4D x).card = 9 := by
  unfold closedBlockNbhd4D
  rw [Finset.card_insert_of_notMem (blockAdj4D_irrefl x), blockNeighbors4D_card_eq_eight]

/-- Anchor-block halo of a cluster `X`: all blocks equal to or adjacent to some `x ∈ X`. -/
def blockHalo4D (X : Finset Block4D) : Finset Block4D :=
  X.biUnion closedBlockNbhd4D

lemma blockHalo4D_card_le (X : Finset Block4D) :
    (blockHalo4D X).card ≤ 9 * X.card := by
  unfold blockHalo4D
  calc
    (X.biUnion closedBlockNbhd4D).card
        ≤ ∑ x ∈ X, (closedBlockNbhd4D x).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ X, 9 := Finset.sum_congr rfl fun x _ => closedBlockNbhd4D_card x
    _ = 9 * X.card := by simp [mul_comm]

/-- Every polymer `Y ∈ incompatNbhd blockPolymerIncompat (blockPolymers4D Λ_blk) X`
    contains at least one anchor block `y ∈ blockHalo4D X`. -/
lemma exists_anchor_of_mem_incompatNbhd {Λ_blk X Y : Finset Block4D}
    (hY : Y ∈ incompatNbhd blockPolymerIncompat (blockPolymers4D Λ_blk) X) :
    ∃ y ∈ blockHalo4D X, y ∈ Y := by
  have hmem := Finset.mem_filter.mp hY
  have hY_poly := (mem_blockPolymers4D_iff Λ_blk Y).mp hmem.1
  rcases hmem.2 with rfl | ⟨x, hx, y, hy, hxy⟩
  · obtain ⟨y, hy⟩ := hY_poly.2.1
    refine ⟨y, ?_, hy⟩
    unfold blockHalo4D closedBlockNbhd4D
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_insert_self y _⟩
  · refine ⟨y, ?_, hy⟩
    unfold blockHalo4D closedBlockNbhd4D
    refine Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩
    rcases hxy with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hadj

/-- Elementary finite geometric sum bound for ratio `r ≤ 1 / 2`:
    `∑ j ∈ Finset.range N, r ^ j ≤ 2`. -/
lemma sum_geom_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    (∑ j ∈ Finset.range N, r ^ j) ≤ 2 := by
  have hle : (∑ j ∈ Finset.range N, r ^ j) ≤ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ hr0 hr j
  have hgeom : (∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j)) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by
    have h1 := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
    rw [h1]
    ring
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Rooted cluster exponential sum bound at a single anchor block `y`:
    if `0 ≤ t` and `64 * t ≤ 1 / 2`, then
    `∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y), t ^ Y.card ≤ 2 * t`. -/
lemma sum_rooted_blockPolymers_pow_le {Λ_blk : Finset Block4D} (y : Block4D)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 64 * t ≤ 1 / 2) :
    (∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y), t ^ Y.card) ≤ 2 * t := by
  classical
  set F := (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y)
  have hsplit :
      (∑ Y ∈ F, t ^ Y.card) =
        ∑ k ∈ Finset.Icc 1 Λ_blk.card, ∑ Y ∈ F.filter (fun Y => Y.card = k), t ^ Y.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
    intro Y hY
    have hY_poly := (mem_blockPolymers4D_iff Λ_blk Y).mp (Finset.mem_filter.mp hY).1
    exact Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hY_poly.2.1, Finset.card_le_card hY_poly.1⟩
  rw [hsplit]
  have hfiber : ∀ k ∈ Finset.Icc 1 Λ_blk.card,
      (∑ Y ∈ F.filter (fun Y => Y.card = k), t ^ Y.card) ≤ (64 : ℝ) ^ (k - 1) * t ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : F.filter (fun Y => Y.card = k) ⊆ rootedBlockClusters4D y k := by
      intro Y hY
      have hY1 := Finset.mem_filter.mp hY
      have hY2 := Finset.mem_filter.mp hY1.1
      have hY_poly := (mem_blockPolymers4D_iff Λ_blk Y).mp hY2.1
      exact (mem_rootedBlockClusters4D_iff hk1 Y).mpr ⟨hY_poly.2.2, hY2.2, hY1.2⟩
    have hcard_le : ((F.filter (fun Y => Y.card = k)).card : ℝ) ≤ (64 : ℝ) ^ (k - 1) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (rootedBlockClusters4D_card_le y k)
    calc
      ∑ Y ∈ F.filter (fun Y => Y.card = k), t ^ Y.card
          = ∑ _Y ∈ F.filter (fun Y => Y.card = k), t ^ k :=
            Finset.sum_congr rfl fun Y hY => by rw [(Finset.mem_filter.mp hY).2]
      _ = ((F.filter (fun Y => Y.card = k)).card : ℝ) * t ^ k := by simp
      _ ≤ (64 : ℝ) ^ (k - 1) * t ^ k :=
            mul_le_mul_of_nonneg_right hcard_le (pow_nonneg ht0 k)
  calc
    ∑ k ∈ Finset.Icc 1 Λ_blk.card, ∑ Y ∈ F.filter (fun Y => Y.card = k), t ^ Y.card
        ≤ ∑ k ∈ Finset.Icc 1 Λ_blk.card, (64 : ℝ) ^ (k - 1) * t ^ k :=
          Finset.sum_le_sum hfiber
    _ = t * ∑ j ∈ Finset.range Λ_blk.card, (64 * t) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk
            have hk' := Finset.mem_Icc.mp hk
            exact Finset.mem_range.mpr (by omega)
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_Icc.mp hk₁).1
            have h2 := (Finset.mem_Icc.mp hk₂).1
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have htk : t ^ k = t * t ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hk1]
            rw [htk, mul_pow]
            ring
    _ ≤ t * 2 := mul_le_mul_of_nonneg_left (sum_geom_le_two (by positivity) ht Λ_blk.card) ht0
    _ = 2 * t := by ring

/-- Explicit volume-independent weak-coupling UV threshold `β_UV(C_blk, c_blk, ε, m) ≥ 1`
    ensuring `C_blk * exp (-c_blk * β * ε) * exp (2 + m) ≤ 1 / 128`. -/
noncomputable def betaUVLargeField (C_blk c_blk ε m : ℝ) : ℝ :=
  max 1 ((max 0 (Real.log (128 * C_blk)) + 2 + m) / (c_blk * ε))

lemma one_le_betaUVLargeField (C_blk c_blk ε m : ℝ) :
    1 ≤ betaUVLargeField C_blk c_blk ε m :=
  le_max_left _ _

/-- Key threshold inequality: for `β ≥ betaUVLargeField C_blk c_blk ε m`,
    `C_blk * exp (-c_blk * β * ε) * exp (2 + m) ≤ 1 / 128`. -/
lemma blockLargeField_rho_exp_le
    {C_blk c_blk ε m β : ℝ} (hC : 0 < C_blk) (hc : 0 < c_blk) (hε : 0 < ε)
    (hβ : betaUVLargeField C_blk c_blk ε m ≤ β) :
    C_blk * Real.exp (-c_blk * β * ε) * Real.exp (2 + m) ≤ 1 / 128 := by
  have hce : 0 < c_blk * ε := mul_pos hc hε
  have hβ_ge : (max 0 (Real.log (128 * C_blk)) + 2 + m) / (c_blk * ε) ≤ β :=
    le_trans (le_max_right _ _) hβ
  have hmul : max 0 (Real.log (128 * C_blk)) + 2 + m ≤ β * (c_blk * ε) :=
    (div_le_iff₀ hce).mp hβ_ge
  have hlog_le : Real.log (128 * C_blk) + 2 + m ≤ c_blk * β * ε := by
    have := le_max_right 0 (Real.log (128 * C_blk))
    linarith
  have h128C : 0 < 128 * C_blk := by positivity
  have hexp_le : Real.exp (Real.log (128 * C_blk) + (2 + m) - c_blk * β * ε) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hlhs_eq :
      128 * (C_blk * Real.exp (-c_blk * β * ε) * Real.exp (2 + m)) =
        Real.exp (Real.log (128 * C_blk) + (2 + m) - c_blk * β * ε) := by
    calc
      128 * (C_blk * Real.exp (-c_blk * β * ε) * Real.exp (2 + m))
          = (128 * C_blk) * (Real.exp (2 + m) * Real.exp (-c_blk * β * ε)) := by ring
      _ = Real.exp (Real.log (128 * C_blk)) * Real.exp ((2 + m) + (-c_blk * β * ε)) := by
            rw [Real.exp_log h128C, ← Real.exp_add]
      _ = Real.exp (Real.log (128 * C_blk) + (2 + m) - c_blk * β * ε) := by
            rw [← Real.exp_add]; congr 1; ring
  linarith

/-- Subadditivity of a nonnegative sum over a `Finset.biUnion`. -/
lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + (∑ b ∈ s.biUnion t, f b) := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- Per-block large-field polymer free-energy density upper bound:
    `2 * exp(1) * C_blk * exp(-c_blk * β * ε)`. -/
noncomputable def multiBlockLargeFieldDensityRate (C_blk c_blk ε β : ℝ) : ℝ :=
  2 * Real.exp 1 * C_blk * Real.exp (-c_blk * β * ε)

/-- **HEADLINE THEOREM 2 (`su2_4d_block_large_field_weighted_kp`):**
    **Unconditional Volume-Uniform Kotecký–Preiss Convergence of the 4D Large-Field
    Block-Polymer Gas:**
    For ANY finite block region `Λ_blk : Finset Block4D`, ANY constants `C_blk > 0`,
    `c_blk > 0`, `ε > 0`, ANY target decay mass `m ≥ 0`, ANY coupling
    `β ≥ betaUVLargeField C_blk c_blk ε m` (**completely independent of `|Λ_blk|`**),
    and ANY polymer activity `w : Finset Block4D → ℝ` satisfying the chessboard bound
    `∀ Y ∈ blockPolymers4D Λ_blk, |w Y| ≤ (C_blk * exp (-c_blk * β * ε)) ^ Y.card`:
    1. `WeightedKPCondition blockPolymerIncompat w (fun Y => Y.card) (fun Y => m * Y.card) (blockPolymers4D Λ_blk)`
    2. `KPCondition blockPolymerIncompat w (fun Y => Y.card) (blockPolymers4D Λ_blk)`
    3. `0 < polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk)` (zero-freeness)
    4. Volume-uniform free-energy bound:
       `|Real.log (polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk))| ≤`
       `multiBlockLargeFieldDensityRate C_blk c_blk ε β * (Λ_blk.card : ℝ)`. -/
theorem su2_4d_block_large_field_weighted_kp
    {C_blk c_blk ε m β : ℝ}
    (hC : 0 < C_blk) (hc : 0 < c_blk) (hε : 0 < ε) (hm : 0 ≤ m)
    (hβ : betaUVLargeField C_blk c_blk ε m ≤ β)
    (Λ_blk : Finset Block4D)
    (w : Finset Block4D → ℝ)
    (hw : ∀ Y ∈ blockPolymers4D Λ_blk,
      |w Y| ≤ (C_blk * Real.exp (-c_blk * β * ε)) ^ Y.card) :
    WeightedKPCondition blockPolymerIncompat w
        (fun Y => (Y.card : ℝ)) (fun Y => m * (Y.card : ℝ)) (blockPolymers4D Λ_blk) ∧
      KPCondition blockPolymerIncompat w (fun Y => (Y.card : ℝ)) (blockPolymers4D Λ_blk) ∧
      0 < polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk) ∧
      |Real.log (polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk))| ≤
        multiBlockLargeFieldDensityRate C_blk c_blk ε β * (Λ_blk.card : ℝ) := by
  classical
  set ρ : ℝ := C_blk * Real.exp (-c_blk * β * ε)
  have hρ_pos : 0 < ρ := by positivity
  set t : ℝ := ρ * Real.exp (2 + m)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 128 := blockLargeField_rho_exp_le hC hc hε hβ
  have h64t : 64 * t ≤ 1 / 2 := by linarith
  -- Part 1: WeightedKPCondition
  have hwkp : WeightedKPCondition blockPolymerIncompat w
      (fun Y => (Y.card : ℝ)) (fun Y => m * (Y.card : ℝ)) (blockPolymers4D Λ_blk) := by
    refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by positivity, fun X hX => ?_⟩
    have hnbhd_sub :
        incompatNbhd blockPolymerIncompat (blockPolymers4D Λ_blk) X ⊆
          (blockHalo4D X).biUnion (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y)) := by
      intro Y hY
      obtain ⟨y, hy_halo, hyY⟩ := exists_anchor_of_mem_incompatNbhd hY
      exact Finset.mem_biUnion.mpr ⟨y, hy_halo,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hY).1, hyY⟩⟩
    have hterm_le : ∀ Y ∈ blockPolymers4D Λ_blk,
        |w Y| * Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ)) ≤ t ^ Y.card := by
      intro Y hY
      have hexp : Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ)) = (Real.exp (2 + m)) ^ Y.card := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp, show t ^ Y.card = ρ ^ Y.card * (Real.exp (2 + m)) ^ Y.card by rw [mul_pow]]
      exact mul_le_mul_of_nonneg_right (hw Y hY) (by positivity)
    calc
      ∑ Y ∈ incompatNbhd blockPolymerIncompat (blockPolymers4D Λ_blk) X,
          |w Y| * Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ))
          ≤ ∑ Y ∈ (blockHalo4D X).biUnion
              (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y)),
              |w Y| * Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hnbhd_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ y ∈ blockHalo4D X,
            ∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y),
              |w Y| * Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ)) :=
            sum_biUnion_le_sum (blockHalo4D X)
              (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y))
              (fun Y => |w Y| * Real.exp (2 * (Y.card : ℝ) + m * (Y.card : ℝ)))
              (fun _ => by positivity)
      _ ≤ ∑ y ∈ blockHalo4D X,
            ∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y), t ^ Y.card := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun Y hY => ?_
            exact hterm_le Y (Finset.mem_filter.mp hY).1
      _ ≤ ∑ _y ∈ blockHalo4D X, (2 * t) :=
            Finset.sum_le_sum fun y _ => sum_rooted_blockPolymers_pow_le y ht_pos.le h64t
      _ = ((blockHalo4D X).card : ℝ) * (2 * t) := by simp
      _ ≤ (9 * (X.card : ℝ)) * (2 * t) := by
            have hcard : ((blockHalo4D X).card : ℝ) ≤ 9 * (X.card : ℝ) := by
              exact_mod_cast blockHalo4D_card_le X
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (18 * t) * (X.card : ℝ) := by ring
      _ ≤ 1 * (X.card : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            linarith
      _ = (X.card : ℝ) := one_mul _
  -- Part 2 & 3: Standard KP condition & strict positivity
  have hkp := hwkp.toKPCondition
  have hpos : 0 < polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk) :=
    kp_partition_pos blockPolymerIncompat_refl blockPolymerIncompat_symm hkp
  -- Part 4: Volume-uniform free-energy bound
  have hlog_le :
      |Real.log (polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk))| ≤
        multiBlockLargeFieldDensityRate C_blk c_blk ε β * (Λ_blk.card : ℝ) := by
    set s : ℝ := ρ * Real.exp 1
    have hs_pos : 0 < s := by positivity
    have hs_le_t : s ≤ t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hρ_pos.le
    have h64s : 64 * s ≤ 1 / 2 := by linarith
    have hcover : blockPolymers4D Λ_blk ⊆
        Λ_blk.biUnion (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y)) := by
      intro Y hY
      have hY_poly := (mem_blockPolymers4D_iff Λ_blk Y).mp hY
      obtain ⟨y, hyY⟩ := hY_poly.2.1
      exact Finset.mem_biUnion.mpr ⟨y, hY_poly.1 hyY, Finset.mem_filter.mpr ⟨hY, hyY⟩⟩
    have hbase := kp_abs_log_partition_bound blockPolymerIncompat_refl blockPolymerIncompat_symm
      (blockPolymers4D Λ_blk) hkp
    calc
      |Real.log (polymerZ blockPolymerIncompat w (blockPolymers4D Λ_blk))|
          ≤ ∑ Y ∈ blockPolymers4D Λ_blk, kpWeight w (fun Y => (Y.card : ℝ)) Y := hbase
      _ ≤ ∑ Y ∈ Λ_blk.biUnion (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y)),
            kpWeight w (fun Y => (Y.card : ℝ)) Y :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => kpWeight_nonneg _ _ _)
      _ ≤ ∑ y ∈ Λ_blk,
            ∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y),
              kpWeight w (fun Y => (Y.card : ℝ)) Y :=
            sum_biUnion_le_sum Λ_blk
              (fun y => (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y))
              (fun Y => kpWeight w (fun Y => (Y.card : ℝ)) Y)
              (fun _ => kpWeight_nonneg _ _ _)
      _ ≤ ∑ y ∈ Λ_blk,
            ∑ Y ∈ (blockPolymers4D Λ_blk).filter (fun Y => y ∈ Y), s ^ Y.card := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun Y hY => ?_
            unfold kpWeight
            have hexp : Real.exp (Y.card : ℝ) = (Real.exp 1) ^ Y.card := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rw [hexp, show s ^ Y.card = ρ ^ Y.card * (Real.exp 1) ^ Y.card by rw [mul_pow]]
            exact mul_le_mul_of_nonneg_right (hw Y (Finset.mem_filter.mp hY).1) (by positivity)
      _ ≤ ∑ _y ∈ Λ_blk, (2 * s) :=
            Finset.sum_le_sum fun y _ => sum_rooted_blockPolymers_pow_le y hs_pos.le h64s
      _ = (Λ_blk.card : ℝ) * (2 * s) := by simp
      _ = multiBlockLargeFieldDensityRate C_blk c_blk ε β * (Λ_blk.card : ℝ) := by
            unfold multiBlockLargeFieldDensityRate; dsimp only [s, ρ]; ring
  exact ⟨hwkp, hkp, hpos, hlog_le⟩

-- ----------------------------------------------------------------------------
-- Section 3b: 4D Block-Set Manhattan Distance, Boundary Insensitivity &
--             Exponential Decay of Connected Two-Point Block Correlations
-- ----------------------------------------------------------------------------

/-- Minimum `L¹` (Manhattan) distance between two finite sets of 4D blocks (0 if either is empty). -/
noncomputable def minBlockDist4D (X T : Finset Block4D) : ℕ :=
  if h : (X ×ˢ T).Nonempty then
    ((X ×ˢ T).image (fun p => siteDist4D p.1 p.2)).min' (h.image _)
  else 0

lemma minBlockDist4D_le_of_mem {X T : Finset Block4D} {u v : Block4D}
    (hu : u ∈ X) (hv : v ∈ T) :
    minBlockDist4D X T ≤ siteDist4D u v := by
  have hne : (X ×ˢ T).Nonempty := ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩
  unfold minBlockDist4D
  rw [dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)

lemma exists_attaining_minBlockDist4D {X T : Finset Block4D}
    (hX : X.Nonempty) (hT : T.Nonempty) :
    ∃ u ∈ X, ∃ v ∈ T, siteDist4D u v = minBlockDist4D X T := by
  have hne : (X ×ˢ T).Nonempty := hX.product hT
  unfold minBlockDist4D
  rw [dif_pos hne]
  have hmem := Finset.min'_mem ((X ×ˢ T).image (fun p => siteDist4D p.1 p.2)) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, huv, heq⟩
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  exact ⟨u, hu, v, hv, heq⟩

lemma minBlockDist4D_singleton (B₁ B₂ : Block4D) :
    minBlockDist4D {B₁} {B₂} = siteDist4D B₁ B₂ := by
  have hne : (({B₁} : Finset Block4D) ×ˢ ({B₂} : Finset Block4D)).Nonempty :=
    ⟨(B₁, B₂), by simp⟩
  unfold minBlockDist4D
  rw [dif_pos hne]
  simp

/-- **Exact Lipschitz Step of `minBlockDist4D` along `blockPolymerIncompat`:**
    For any nonempty connected block clusters `γ, x` with `blockPolymerIncompat γ x`
    and any nonempty target block set `T`:
      `minBlockDist4D γ T ≤ minBlockDist4D x T + x.card`. -/
theorem minBlockDist4D_lipschitz_incompat {γ x T : Finset Block4D}
    (hx_ne : x.Nonempty) (hx_conn : IsBlockConnected4D x) (hT : T.Nonempty)
    (hinc : blockPolymerIncompat γ x) :
    minBlockDist4D γ T ≤ minBlockDist4D x T + x.card := by
  obtain ⟨w, hw_x, t, ht_T, hdist_wt⟩ := exists_attaining_minBlockDist4D hx_ne hT
  rcases hinc with rfl | ⟨u, hu_γ, v, hv_x, h_uv⟩
  · omega
  · have h_uv_le : siteDist4D u v ≤ 1 := by
      rcases h_uv with rfl | hadj
      · simp
      · rw [siteDist4D_eq_one_of_blockAdj4D hadj]
    have h_vw_le : siteDist4D v w ≤ x.card - 1 :=
      siteDist4D_le_card_sub_one_of_isBlockConnected4D hx_conn hv_x hw_x
    have hx_card1 : 1 ≤ x.card := Finset.one_le_card.mpr hx_ne
    have htri1 := siteDist4D_triangle u v t
    have htri2 := siteDist4D_triangle v w t
    have hmin_le : minBlockDist4D γ T ≤ siteDist4D u t := minBlockDist4D_le_of_mem hu_γ ht_T
    omega

/-- **HEADLINE THEOREM 3A (`su2_4d_block_large_field_boundary_insensitivity`):**
    **Exponential Boundary Insensitivity of Large-Field Block-Polymer Ratios in 4D `L¹` Distance:**
    For any `Λ₁ ⊆ Λ₂ : Finset Block4D` with `Bdry := Λ₂ \ Λ₁` nonempty, any `β ≥ betaUVLargeField`,
    and any polymer `γ₀ ∈ blockPolymers4D Λ₁`:
      `|delRatio (blockPolymers4D Λ₂) N₂ - delRatio (blockPolymers4D Λ₁) N₁|`
      `≤ 2 * γ₀.card * exp (γ₀.card) * exp (-m * minBlockDist4D γ₀ (Λ₂ \ Λ₁))`. -/
theorem su2_4d_block_large_field_boundary_insensitivity
    {C_blk c_blk ε m β : ℝ}
    (hC : 0 < C_blk) (hc : 0 < c_blk) (hε : 0 < ε) (hm : 0 ≤ m)
    (hβ : betaUVLargeField C_blk c_blk ε m ≤ β)
    {Λ₁ Λ₂ : Finset Block4D} (hsub : Λ₁ ⊆ Λ₂) (hbdry : (Λ₂ \ Λ₁).Nonempty)
    (w : Finset Block4D → ℝ)
    (hw : ∀ Y ∈ blockPolymers4D Λ₂,
      |w Y| ≤ (C_blk * Real.exp (-c_blk * β * ε)) ^ Y.card)
    {γ₀ : Finset Block4D} (hγ₀ : γ₀ ∈ blockPolymers4D Λ₁) :
    |delRatio blockPolymerIncompat w (blockPolymers4D Λ₂)
        (incompatNbhd blockPolymerIncompat (blockPolymers4D Λ₂) γ₀) -
      delRatio blockPolymerIncompat w (blockPolymers4D Λ₁)
        (incompatNbhd blockPolymerIncompat (blockPolymers4D Λ₁) γ₀)| ≤
      2 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) *
        Real.exp (-m * (minBlockDist4D γ₀ (Λ₂ \ Λ₁) : ℝ)) := by
  have hwkp := (su2_4d_block_large_field_weighted_kp hC hc hε hm hβ Λ₂ w hw).1
  have hpoly_sub : blockPolymers4D Λ₁ ⊆ blockPolymers4D Λ₂ := by
    intro Y hY
    have h := (mem_blockPolymers4D_iff Λ₁ Y).mp hY
    exact (mem_blockPolymers4D_iff Λ₂ Y).mpr ⟨Finset.Subset.trans h.1 hsub, h.2⟩
  let r : Finset Block4D → ℝ := fun Y => m * (minBlockDist4D Y (Λ₂ \ Λ₁) : ℝ)
  have hr_bdry : ∀ X ∈ blockPolymers4D Λ₂ \ blockPolymers4D Λ₁, r X ≤ 0 := by
    intro X hX
    have hX' := Finset.mem_sdiff.mp hX
    have hX₂ := (mem_blockPolymers4D_iff Λ₂ X).mp hX'.1
    have hnot_sub : ¬ X ⊆ Λ₁ := fun hX₁ => hX'.2 ((mem_blockPolymers4D_iff Λ₁ X).mpr ⟨hX₁, hX₂.2⟩)
    obtain ⟨u, huX, hu_not₁⟩ := Finset.not_subset.mp hnot_sub
    have hu_bdry : u ∈ Λ₂ \ Λ₁ := Finset.mem_sdiff.mpr ⟨hX₂.1 huX, hu_not₁⟩
    have hzero : minBlockDist4D X (Λ₂ \ Λ₁) = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [siteDist4D_self] using minBlockDist4D_le_of_mem huX hu_bdry)
    simp [r, hzero]
  have hr_lip : ∀ γ ∈ blockPolymers4D Λ₂, ∀ x ∈ blockPolymers4D Λ₂,
      blockPolymerIncompat γ x → r γ - r x ≤ m * (x.card : ℝ) := by
    intro γ _ x hx hinc
    have hx' := (mem_blockPolymers4D_iff Λ₂ x).mp hx
    have hlip : (minBlockDist4D γ (Λ₂ \ Λ₁) : ℝ) ≤ (minBlockDist4D x (Λ₂ \ Λ₁) : ℝ) + (x.card : ℝ) := by
      exact_mod_cast minBlockDist4D_lipschitz_incompat hx'.2.1 hx'.2.2 hbdry hinc
    dsimp only [r]
    nlinarith
  have hres := kp_pinned_ratio_boundary_insensitivity
    blockPolymerIncompat_refl blockPolymerIncompat_symm hpoly_sub hwkp hr_bdry hr_lip hγ₀
  simpa only [r, neg_mul] using hres

/-- **HEADLINE THEOREM 3B (`su2_4d_block_large_field_two_point_exp_decay`):**
    **Volume-Uniform Exponential Decay of Large-Field Block-Cluster Connected Correlations:**
    For ANY finite block region `Λ_blk : Finset Block4D`, ANY `β ≥ betaUVLargeField C_blk c_blk ε m`,
    and ANY two blocks `B₁, B₂ ∈ Λ_blk` at 4D Manhattan distance `2 ≤ siteDist4D B₁ B₂`:
      `|connectedTwoPoint blockPolymerIncompat w (blockPolymers4D Λ_blk) {B₁} {B₂}|`
      `≤ 2 * |w {B₁}| * |w {B₂}| * exp (2 + m) * exp (-m * siteDist4D B₁ B₂)`. -/
theorem su2_4d_block_large_field_two_point_exp_decay
    {C_blk c_blk ε m β : ℝ}
    (hC : 0 < C_blk) (hc : 0 < c_blk) (hε : 0 < ε) (hm : 0 ≤ m)
    (hβ : betaUVLargeField C_blk c_blk ε m ≤ β)
    (Λ_blk : Finset Block4D)
    (w : Finset Block4D → ℝ)
    (hw : ∀ Y ∈ blockPolymers4D Λ_blk,
      |w Y| ≤ (C_blk * Real.exp (-c_blk * β * ε)) ^ Y.card)
    {B₁ B₂ : Block4D} (hB₁ : B₁ ∈ Λ_blk) (hB₂ : B₂ ∈ Λ_blk)
    (hdist : 2 ≤ siteDist4D B₁ B₂) :
    |connectedTwoPoint blockPolymerIncompat w (blockPolymers4D Λ_blk) {B₁} {B₂}| ≤
      2 * |w {B₁}| * |w {B₂}| * Real.exp (2 + m) *
        Real.exp (-m * (siteDist4D B₁ B₂ : ℝ)) := by
  have hwkp := (su2_4d_block_large_field_weighted_kp hC hc hε hm hβ Λ_blk w hw).1
  have hconn_sing : ∀ B : Block4D, IsBlockConnected4D {B} := by
    intro B u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact ⟨[], Finset.mem_singleton_self B, rfl⟩
  have hγ₁ : ({B₁} : Finset Block4D) ∈ blockPolymers4D Λ_blk :=
    (mem_blockPolymers4D_iff Λ_blk {B₁}).mpr
      ⟨Finset.singleton_subset_iff.mpr hB₁, Finset.singleton_nonempty B₁, hconn_sing B₁⟩
  have hγ₂ : ({B₂} : Finset Block4D) ∈ blockPolymers4D Λ_blk :=
    (mem_blockPolymers4D_iff Λ_blk {B₂}).mpr
      ⟨Finset.singleton_subset_iff.mpr hB₂, Finset.singleton_nonempty B₂, hconn_sing B₂⟩
  have hcompat : ¬ blockPolymerIncompat ({B₁} : Finset Block4D) {B₂} := by
    rintro (heq | ⟨u, hu, v, hv, rfl | hadj⟩)
    · have hB : B₁ = B₂ := Finset.singleton_injective heq
      subst hB; simp at hdist
    · rw [Finset.mem_singleton.mp hu] at hv
      have hB : B₁ = B₂ := Finset.mem_singleton.mp hv
      subst hB; simp at hdist
    · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      have := siteDist4D_eq_one_of_blockAdj4D hadj
      omega
  let r : Finset Block4D → ℝ := fun Y => m * ((minBlockDist4D Y {B₂} : ℝ) - 1)
  have hr_bdry : ∀ X ∈ incompatNbhd blockPolymerIncompat (blockPolymers4D Λ_blk) {B₂}, r X ≤ 0 := by
    intro X hX
    have hinc := (Finset.mem_filter.mp hX).2
    have hle1 : minBlockDist4D X {B₂} ≤ 1 := by
      rcases hinc with rfl | ⟨u, hu, v, hv, h_uv⟩
      · simp [minBlockDist4D_singleton]
      · rw [Finset.mem_singleton.mp hu] at h_uv
        have hmin : minBlockDist4D X {B₂} ≤ siteDist4D v B₂ :=
          minBlockDist4D_le_of_mem hv (Finset.mem_singleton_self B₂)
        rcases h_uv with rfl | hadj
        · simp at hmin; omega
        · rw [siteDist4D_comm, siteDist4D_eq_one_of_blockAdj4D hadj] at hmin
          exact hmin
    have hle1R : (minBlockDist4D X {B₂} : ℝ) ≤ 1 := by exact_mod_cast hle1
    dsimp only [r]
    nlinarith
  have hr_lip : ∀ γ ∈ blockPolymers4D Λ_blk, ∀ x ∈ blockPolymers4D Λ_blk,
      blockPolymerIncompat γ x → r γ - r x ≤ m * (x.card : ℝ) := by
    intro γ _ x hx hinc
    have hx' := (mem_blockPolymers4D_iff Λ_blk x).mp hx
    have hlip : (minBlockDist4D γ {B₂} : ℝ) ≤ (minBlockDist4D x {B₂} : ℝ) + (x.card : ℝ) := by
      exact_mod_cast minBlockDist4D_lipschitz_incompat hx'.2.1 hx'.2.2
        (Finset.singleton_nonempty B₂) hinc
    dsimp only [r]
    nlinarith
  have hres := kp_connected_two_point_exp_decay
    blockPolymerIncompat_refl blockPolymerIncompat_symm hwkp hγ₁ hγ₂ hcompat hr_bdry hr_lip
  have hrew :
      2 * |w {B₁}| * |w {B₂}| * (({B₁} : Finset Block4D).card : ℝ) *
          Real.exp ((({B₁} : Finset Block4D).card : ℝ) + (({B₂} : Finset Block4D).card : ℝ)) *
          Real.exp (-r {B₁}) =
        2 * |w {B₁}| * |w {B₂}| * Real.exp (2 + m) *
          Real.exp (-m * (siteDist4D B₁ B₂ : ℝ)) := by
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, r, minBlockDist4D_singleton]
    have hexp :
        Real.exp ((1 : ℝ) + 1) * Real.exp (-(m * ((siteDist4D B₁ B₂ : ℝ) - 1))) =
          Real.exp (2 + m) * Real.exp (-m * (siteDist4D B₁ B₂ : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      2 * |w {B₁}| * |w {B₂}| * Real.exp ((1 : ℝ) + 1) *
          Real.exp (-(m * ((siteDist4D B₁ B₂ : ℝ) - 1)))
          = 2 * |w {B₁}| * |w {B₂}| *
              (Real.exp ((1 : ℝ) + 1) * Real.exp (-(m * ((siteDist4D B₁ B₂ : ℝ) - 1)))) := by
            ring
      _ = 2 * |w {B₁}| * |w {B₂}| * (Real.exp (2 + m) * Real.exp (-m * (siteDist4D B₁ B₂ : ℝ))) := by
            rw [hexp]
      _ = 2 * |w {B₁}| * |w {B₂}| * Real.exp (2 + m) * Real.exp (-m * (siteDist4D B₁ B₂ : ℝ)) := by
            ring
  rwa [hrew] at hres

end LargeFieldBlockPolymerGas

-- ============================================================================
-- Section 4: Direct Plug-In to `BalabanSmallLargeFieldRG.summable_balabanErr`
--            (`su2_multiblock_large_field_kp_summable_all_scales`)
-- ============================================================================

section AllScalesBalabanPlugIn

/-- At the 4D `SU(2)` 1-loop running coupling `β_k = 4 / g_k²`, `β_k` grows linearly in `k`:
    `β_k = 4 / g₀² + 8 * b₀ * log 2 * k`. -/
lemma su2RunningBeta_eq_linear {g₀Sq : ℝ} (hg0 : 0 < g₀Sq) (k : ℕ) :
    su2RunningBeta g₀Sq k =
      4 / g₀Sq + 8 * ymBeta0 2 * Real.log 2 * (k : ℝ) := by
  unfold su2RunningBeta gSq
  have hg_ne : g₀Sq ≠ 0 := hg0.ne'
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : 0 < ymBeta0 2 := ymBeta0_two_pos
  have hden : 0 < 1 + 2 * ymBeta0 2 * Real.log 2 * g₀Sq * (k : ℝ) := by positivity
  field_simp [hg_ne, hden.ne']
  ring

/-- For ANY target threshold `B : ℝ` and ANY `g₀Sq > 0`, there exists a finite UV scale
    `k_UV : ℕ` beyond which `B ≤ su2RunningBeta g₀Sq k` for all `k ≥ k_UV`. -/
theorem exists_uv_scale_su2RunningBeta_ge {g₀Sq : ℝ} (hg0 : 0 < g₀Sq) (B : ℝ) :
    ∃ k_UV : ℕ, ∀ k : ℕ, k_UV ≤ k → B ≤ su2RunningBeta g₀Sq k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb0 : 0 < ymBeta0 2 := ymBeta0_two_pos
  have hstep : 0 < 8 * ymBeta0 2 * Real.log 2 := by positivity
  obtain ⟨k_UV, hk_UV⟩ := exists_nat_gt ((B - 4 / g₀Sq) / (8 * ymBeta0 2 * Real.log 2))
  refine ⟨k_UV, fun k hk => ?_⟩
  rw [su2RunningBeta_eq_linear hg0 k]
  have hkR : (k_UV : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (B - 4 / g₀Sq) / (8 * ymBeta0 2 * Real.log 2) < (k : ℝ) := lt_of_lt_of_le hk_UV hkR
  have h2 : B - 4 / g₀Sq < 8 * ymBeta0 2 * Real.log 2 * (k : ℝ) := by
    have := (div_lt_iff₀ hstep).mp h1
    linarith
  linarith

/-- Exact algebraic match between the multi-block large-field KP free-energy density rate
    at `β_k = 4 / g_k²` and the Balaban exponential large-field term `C_lf * exp (-(4 c_blk ε) / g_k²)`. -/
lemma multiBlockLargeFieldDensityRate_at_runningBeta
    (C_blk c_blk ε g₀Sq : ℝ) (k : ℕ) :
    multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k) =
      (2 * Real.exp 1 * C_blk) * Real.exp (-(4 * c_blk * ε) / gSq (ymBeta0 2) g₀Sq k) := by
  unfold multiBlockLargeFieldDensityRate su2RunningBeta
  congr 1
  congr 1
  ring

/-- **HEADLINE ALL-SCALES THEOREM (`su2_multiblock_large_field_kp_summable_all_scales`):**
    Plugs the volume-uniform 4D multi-block large-field Kotecký–Preiss polymer gas
    directly into `BalabanSmallLargeFieldRG.summable_balabanErr` at the 4D `SU(2)`
    running coupling `β_k = 4 / g_k²`:
    For ALL `g₀Sq > 0`, `C_blk > 0`, `c_blk > 0`, `ε > 0`, `m ≥ 0`, and `C_pert ≥ 0`:
    1. There exists a finite UV scale `k_UV : ℕ` (**independent of `|Λ_blk|`**) such that
       for EVERY `k ≥ k_UV`, `betaUVLargeField C_blk c_blk ε m ≤ su2RunningBeta g₀Sq k`
       (activating the full `WeightedKPCondition`, `polymerZ > 0`, free-energy density bound,
       boundary insensitivity, and `O(exp (-m * d))` two-point decay uniformly in `|Λ_blk|`);
    2. At EVERY scale `k : ℕ`, the large-field polymer free-energy density rate is dominated
       by `balabanErr C_pert (2 * exp 1 * C_blk) (4 * c_blk * ε) (ymBeta0 2) g₀Sq k`;
    3. Both the combined Balaban error `balabanErr` (via `BalabanSmallLargeFieldRG.summable_balabanErr`)
       and the multi-block large-field KP density rate are `Summable` over all `k : ℕ`
       and tend to `0` as `k → ∞`. -/
theorem su2_multiblock_large_field_kp_summable_all_scales
    {g₀Sq C_blk c_blk ε m C_pert : ℝ}
    (hg0 : 0 < g₀Sq) (hC : 0 < C_blk) (hc : 0 < c_blk) (hε : 0 < ε) (hm : 0 ≤ m)
    (hCp : 0 ≤ C_pert) :
    (∃ k_UV : ℕ, ∀ k : ℕ, k_UV ≤ k →
      betaUVLargeField C_blk c_blk ε m ≤ su2RunningBeta g₀Sq k) ∧
    (∀ k : ℕ,
      multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k) ≤
        balabanErr C_pert (2 * Real.exp 1 * C_blk) (4 * c_blk * ε) (ymBeta0 2) g₀Sq k) ∧
    Summable (balabanErr C_pert (2 * Real.exp 1 * C_blk) (4 * c_blk * ε) (ymBeta0 2) g₀Sq) ∧
    Summable (fun k : ℕ =>
      multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k)) ∧
    Tendsto (fun k : ℕ =>
      multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k))
      atTop (𝓝 0) := by
  have hc_bal : 0 < 4 * c_blk * ε := by positivity
  have hbal_sum :
      Summable (balabanErr C_pert (2 * Real.exp 1 * C_blk) (4 * c_blk * ε) (ymBeta0 2) g₀Sq) :=
    summable_balabanErr hc_bal ymBeta0_two_pos hg0
  have hle : ∀ k : ℕ,
      multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k) ≤
        balabanErr C_pert (2 * Real.exp 1 * C_blk) (4 * c_blk * ε) (ymBeta0 2) g₀Sq k := by
    intro k
    rw [multiBlockLargeFieldDensityRate_at_runningBeta]
    unfold balabanErr
    have hpert_nn : 0 ≤ C_pert * (gSq (ymBeta0 2) g₀Sq k) ^ 2 := mul_nonneg hCp (sq_nonneg _)
    linarith
  have hrate_nn : ∀ k : ℕ,
      0 ≤ multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k) := by
    intro k
    unfold multiBlockLargeFieldDensityRate
    positivity
  have hrate_sum :
      Summable (fun k : ℕ =>
        multiBlockLargeFieldDensityRate C_blk c_blk ε (su2RunningBeta g₀Sq k)) :=
    Summable.of_nonneg_of_le hrate_nn hle hbal_sum
  exact ⟨exists_uv_scale_su2RunningBeta_ge hg0 (betaUVLargeField C_blk c_blk ε m),
    hle, hbal_sum, hrate_sum, hrate_sum.tendsto_atTop_zero⟩

/-- Specialization of `su2_multiblock_large_field_kp_summable_all_scales` to the exact
    multi-block chessboard constants (`C_blk = 1`, `c_blk = 1/2`, exponent `-2 * ε / g_k²`). -/
theorem su2_chessboard_multiblock_kp_summable_all_scales
    {g₀Sq ε m C_pert : ℝ} (hg0 : 0 < g₀Sq) (hε : 0 < ε) (hm : 0 ≤ m) (hCp : 0 ≤ C_pert) :
    (∃ k_UV : ℕ, ∀ k : ℕ, k_UV ≤ k →
      betaUVLargeField 1 (1 / 2) ε m ≤ su2RunningBeta g₀Sq k) ∧
    Summable (balabanErr C_pert (2 * Real.exp 1) (2 * ε) (ymBeta0 2) g₀Sq) ∧
    Summable (fun k : ℕ =>
      multiBlockLargeFieldDensityRate 1 (1 / 2) ε (su2RunningBeta g₀Sq k)) := by
  have h := su2_multiblock_large_field_kp_summable_all_scales
    hg0 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hε hm hCp
  have h1 : 2 * Real.exp 1 * (1 : ℝ) = 2 * Real.exp 1 := by ring
  have h2 : 4 * (1 / 2 : ℝ) * ε = 2 * ε := by ring
  rw [h1, h2] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

end AllScalesBalabanPlugIn

end MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer

-- ============================================================================
-- Axiom Audits (Headline Theorems — Must Report Only Standard Lean 4 Axioms)
-- ============================================================================

#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.rootedGraphClusters_card_le
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.rootedBlockClusters4D_card_le
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.siteDist4D_le_card_sub_one_of_isBlockConnected4D
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.blockLargeFieldEvent_gauge_invariant
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_4d_multiblock_chessboard_volume_uniform_suppression
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_4d_multiblock_chessboard_from_single_block_peierls
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_4d_block_large_field_weighted_kp
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_4d_block_large_field_boundary_insensitivity
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_4d_block_large_field_two_point_exp_decay
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_multiblock_large_field_kp_summable_all_scales
#print axioms MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer.su2_chessboard_multiblock_kp_summable_all_scales
