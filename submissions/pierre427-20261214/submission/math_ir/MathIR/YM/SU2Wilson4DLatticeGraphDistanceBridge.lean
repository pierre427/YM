/-
  MathIR/YM/SU2Wilson4DLatticeGraphDistanceBridge.lean
  ----------------------------------------------------
  Actual 4D Periodic Hypercubic `FiniteLattice` (`torus4D N` for `N ≥ 3`),
  Shared-Plaquette Graph Distance, and Combinatorial Plaquette-Degree Bounds
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero `native_decide`,
  zero warnings, standard axioms only).

  Addresses Priority C of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  constructing the actual 4D periodic hypercubic lattice `torus4D N` directly as a
  `MathIR.YM.SU2PhysicalWilson.FiniteLattice` (with `V = N⁴`, `E = 4 N⁴`, `P = 6 N⁴`,
  and proved closed 4-link plaquettes), equipping any `FiniteLattice` with a computable
  shared-plaquette graph distance satisfying the 1-step triangle inequality needed for
  exponentially weighted Dobrushin covariance decay, and proving the exact 4D combinatorial
  degree bound `linkPlaqDegree ≤ 6` and shared-plaquette sum bound `≤ 18` uniformly in `N ≥ 3`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Shared-Plaquette Adjacency & Computable Graph Distance on any `FiniteLattice L`:**
     - `plaqHasLink`, `sharedPlaqCount`, `plaqAdj`, `PlaqReachable`, `plaqSetDist`,
       and `plaqBlockDist`.
     - `plaqSetDist_eq_zero_of_mem`: `i ∈ B → plaqSetDist L i B = 0`.
     - `plaqSetDist_le_succ_of_sharedPlaq`: `0 < sharedPlaqCount L i j → plaqSetDist L i B ≤ plaqSetDist L j B + 1`.
     - `plaqSetDist_symm_step`: `0 < sharedPlaqCount L i j → plaqSetDist L j B ≤ plaqSetDist L i B + 1`.
     - `plaqBlockDist_le_plaqSetDist`: `i ∈ A → plaqBlockDist L A B ≤ plaqSetDist L i B`.
  2. **Combinatorial Degree Bound on any `FiniteLattice L`:**
     - `linkPlaqDegree L i`: number of plaquettes incident to link `i`.
     - `sum_sharedPlaqCount_le`: `∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j ≤ 3 * linkPlaqDegree L i`.
     - `sum_sharedPlaqCount_le_18_of_deg_le_6`: `linkPlaqDegree L i ≤ 6 → ∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j ≤ 18`.
  3. **Concrete 4D Periodic Hypercubic `FiniteLattice` (`torus4D N hN` for `N ≥ 3`):**
     - Explicit bijections `siteEquiv N : Site4 N ≃ Fin (N ^ 4)`,
       `linkEquiv N : Site4 N × Fin 4 ≃ Fin (4 * N ^ 4)`, and
       `plaqEquiv N : Site4 N × Fin 6 ≃ Fin (6 * N ^ 4)`.
     - Explicit `src`, `dst`, `plaqEdges`, `plaqSigns`, and full proof of `plaqClosed`
       (plus `torus4D_no_self_loop : (torus4D N hN).src e ≠ (torus4D N hN).dst e`).
     - `torus4D_linkPlaqDegree_le_six`: uniformly for all `N ≥ 3` and every link `i`,
       `linkPlaqDegree (torus4D N hN) i ≤ 6`.
     - `torus4D_sum_sharedPlaqCount_le_18`: uniformly for all `N ≥ 3` and every link `i`,
       `∑ j ∈ Finset.univ.erase i, sharedPlaqCount (torus4D N hN) i j ≤ 18`.

  `what_it_does_not_establish`:
  - Does NOT itself prove exponential covariance decay, a uniform spectral gap,
    thermodynamic-limit existence, or continuum-limit reconstruction for 4D `SU(2)`
    Yang–Mills theory; it supplies the exact 4D hypercubic lattice geometry, graph
    distance, and uniform degree/adjacency bounds consumed by downstream Wilson-measure
    Dobrushin and correlation-decay bridges (`scope: "exploratory_research"`).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import MathIR.YM.SU2PhysicalWilsonMeasure

open scoped BigOperators
open MathIR.YM.SU2PhysicalWilson

namespace MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge

-- ============================================================================
-- Section 1: Shared-Plaquette Adjacency & Graph Distance on any `FiniteLattice`
-- ============================================================================

/-- Boolean indicator that plaquette `p` contains link `i` among its 4 boundary edges. -/
def plaqHasLink (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) : Bool :=
  (L.plaqEdges p 0 == i) || (L.plaqEdges p 1 == i) ||
  (L.plaqEdges p 2 == i) || (L.plaqEdges p 3 == i)

lemma plaqHasLink_eq_true_iff (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) :
    plaqHasLink L p i = true ↔
      L.plaqEdges p 0 = i ∨ L.plaqEdges p 1 = i ∨
      L.plaqEdges p 2 = i ∨ L.plaqEdges p 3 = i := by
  simp [plaqHasLink, Bool.or_eq_true, beq_iff_eq, or_assoc]

lemma plaqHasLink_iff_exists (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E) :
    plaqHasLink L p i = true ↔ ∃ r : Fin 4, L.plaqEdges p r = i := by
  rw [plaqHasLink_eq_true_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))

/-- Number of plaquettes in `L` containing both links `i` and `j`. -/
def sharedPlaqCount (L : FiniteLattice) (i j : Fin L.E) : ℕ :=
  (Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card

lemma sharedPlaqCount_symm (L : FiniteLattice) (i j : Fin L.E) :
    sharedPlaqCount L i j = sharedPlaqCount L j i := by
  unfold sharedPlaqCount
  congr 1
  ext p
  simp [Bool.and_comm]

/-- Distinct links `i ≠ j` are plaquette-adjacent if they share at least one plaquette. -/
def plaqAdj (L : FiniteLattice) (i j : Fin L.E) : Prop :=
  i ≠ j ∧ 0 < sharedPlaqCount L i j

instance decidablePlaqAdj (L : FiniteLattice) (i j : Fin L.E) :
    Decidable (plaqAdj L i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ 0 < sharedPlaqCount L i j))

lemma plaqAdj_symm {L : FiniteLattice} {i j : Fin L.E} (h : plaqAdj L i j) :
    plaqAdj L j i :=
  ⟨h.1.symm, by rw [sharedPlaqCount_symm]; exact h.2⟩

/-- Reachability in at most `k` steps along `plaqAdj` (allowing stationary steps `m = j`). -/
def PlaqReachable (L : FiniteLattice) : ℕ → Fin L.E → Fin L.E → Prop
  | 0, i, j => i = j
  | k + 1, i, j => ∃ m : Fin L.E, PlaqReachable L k i m ∧ (m = j ∨ plaqAdj L m j)

instance decidablePlaqReachable (L : FiniteLattice) :
    ∀ k i j, Decidable (PlaqReachable L k i j)
  | 0, i, j => inferInstanceAs (Decidable (i = j))
  | k + 1, _, _ =>
    haveI := decidablePlaqReachable L k
    Fintype.decidableExistsFintype

lemma PlaqReachable.refl (L : FiniteLattice) :
    ∀ (k : ℕ) (i : Fin L.E), PlaqReachable L k i i
  | 0, _ => rfl
  | k + 1, i => ⟨i, PlaqReachable.refl L k i, Or.inl rfl⟩

lemma PlaqReachable.step_left {L : FiniteLattice} :
    ∀ {k : ℕ} {i m j : Fin L.E},
      (i = m ∨ plaqAdj L i m) → PlaqReachable L k m j → PlaqReachable L (k + 1) i j
  | 0, i, m, j, hstep, hr => by
    subst hr
    exact ⟨i, rfl, hstep⟩
  | k + 1, i, m, j, hstep, ⟨x, hmx, hxj⟩ =>
    ⟨x, PlaqReachable.step_left hstep hmx, hxj⟩

/-- Finset of step counts `k ≤ L.E` from which link `i` reaches some `j ∈ B`. -/
def plaqReachSet (L : FiniteLattice) (i : Fin L.E) (B : Finset (Fin L.E)) : Finset ℕ :=
  (Finset.range (L.E + 1)).filter (fun k => ∃ j ∈ B, PlaqReachable L k i j)

/-- Plaquette-graph distance from link `i` to a link set `B`, capped at `L.E + 1`
    when `B` is unreachable from `i`. -/
def plaqSetDist (L : FiniteLattice) (i : Fin L.E) (B : Finset (Fin L.E)) : ℕ :=
  if h : (plaqReachSet L i B).Nonempty then (plaqReachSet L i B).min' h else L.E + 1

lemma plaqSetDist_le_edges_succ (L : FiniteLattice) (i : Fin L.E) (B : Finset (Fin L.E)) :
    plaqSetDist L i B ≤ L.E + 1 := by
  unfold plaqSetDist
  split_ifs with h
  · have hmem : (plaqReachSet L i B).min' h ∈ plaqReachSet L i B := Finset.min'_mem _ h
    have hlt : (plaqReachSet L i B).min' h < L.E + 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    omega
  · exact le_rfl

lemma plaqSetDist_le_of_reachable (L : FiniteLattice) (i : Fin L.E) (B : Finset (Fin L.E))
    {k : ℕ} (hk : k ≤ L.E) {j : Fin L.E} (hj : j ∈ B) (hr : PlaqReachable L k i j) :
    plaqSetDist L i B ≤ k := by
  have hmem : k ∈ plaqReachSet L i B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, hj, hr⟩⟩
  have hne : (plaqReachSet L i B).Nonempty := ⟨k, hmem⟩
  simp only [plaqSetDist, dif_pos hne]
  exact Finset.min'_le _ _ hmem

/-- Every link `i ∈ B` has zero plaquette-graph distance to `B`. -/
theorem plaqSetDist_eq_zero_of_mem (L : FiniteLattice) {i : Fin L.E} {B : Finset (Fin L.E)}
    (hi : i ∈ B) :
    plaqSetDist L i B = 0 :=
  Nat.eq_zero_of_le_zero (plaqSetDist_le_of_reachable L i B (Nat.zero_le L.E) hi rfl)

/-- **1-Step Triangle Inequality for Plaquette-Graph Distance:**
    whenever links `i` and `j` share at least one plaquette,
    `plaqSetDist L i B ≤ plaqSetDist L j B + 1`. -/
theorem plaqSetDist_le_succ_of_sharedPlaq (L : FiniteLattice) (i j : Fin L.E)
    (B : Finset (Fin L.E)) (hshared : 0 < sharedPlaqCount L i j) :
    plaqSetDist L i B ≤ plaqSetDist L j B + 1 := by
  by_cases hge : L.E ≤ plaqSetDist L j B
  · exact le_trans (plaqSetDist_le_edges_succ L i B) (by omega)
  · have hlt : plaqSetDist L j B < L.E := Nat.lt_of_not_ge hge
    have hne : (plaqReachSet L j B).Nonempty := by
      by_contra hempty
      have heq : plaqSetDist L j B = L.E + 1 := by
        simp [plaqSetDist, dif_neg hempty]
      omega
    have hmin_mem : plaqSetDist L j B ∈ plaqReachSet L j B := by
      simpa [plaqSetDist, dif_pos hne] using Finset.min'_mem (plaqReachSet L j B) hne
    rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨b, hbB, hreach⟩
    have hstep : i = j ∨ plaqAdj L i j := by
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr ⟨hij, hshared⟩
    exact plaqSetDist_le_of_reachable L i B (by omega) hbB
      (PlaqReachable.step_left hstep hreach)

/-- Symmetric 1-step triangle inequality for plaquette-graph distance. -/
theorem plaqSetDist_symm_step (L : FiniteLattice) (i j : Fin L.E)
    (B : Finset (Fin L.E)) (hshared : 0 < sharedPlaqCount L i j) :
    plaqSetDist L j B ≤ plaqSetDist L i B + 1 := by
  rw [sharedPlaqCount_symm] at hshared
  exact plaqSetDist_le_succ_of_sharedPlaq L j i B hshared

/-- Plaquette-graph distance between two link sets `A` and `B`. -/
def plaqBlockDist (L : FiniteLattice) (A B : Finset (Fin L.E)) : ℕ :=
  if h : A.Nonempty then A.inf' h (fun i => plaqSetDist L i B) else 0

/-- Block distance is bounded above by the distance from any link `i ∈ A`. -/
theorem plaqBlockDist_le_plaqSetDist (L : FiniteLattice) (A B : Finset (Fin L.E))
    {i : Fin L.E} (hi : i ∈ A) :
    plaqBlockDist L A B ≤ plaqSetDist L i B := by
  have hne : A.Nonempty := ⟨i, hi⟩
  simp only [plaqBlockDist, dif_pos hne]
  exact Finset.inf'_le (fun x => plaqSetDist L x B) hi

-- ============================================================================
-- Section 2: Combinatorial Degree Bound on any `FiniteLattice`
-- ============================================================================

/-- Number of plaquettes in `L` incident to link `i`. -/
def linkPlaqDegree (L : FiniteLattice) (i : Fin L.E) : ℕ :=
  (Finset.univ.filter (fun p => plaqHasLink L p i)).card

/-- **Combinatorial Double-Counting Bound on any `FiniteLattice`:**
    every plaquette incident to `i` has at most 3 other distinct links `j ≠ i`, so
    `∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j ≤ 3 * linkPlaqDegree L i`. -/
theorem sum_sharedPlaqCount_le (L : FiniteLattice) (i : Fin L.E) :
    ∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j ≤ 3 * linkPlaqDegree L i := by
  have hrew :
      ∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j =
        ∑ p : Fin L.P,
          ∑ j ∈ Finset.univ.erase i,
            if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0 := by
    calc
      ∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j
          = ∑ j ∈ Finset.univ.erase i,
              ∑ p : Fin L.P,
                if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sharedPlaqCount, Finset.card_filter]
      _ = ∑ p : Fin L.P,
            ∑ j ∈ Finset.univ.erase i,
              if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0 :=
            Finset.sum_comm
  rw [hrew]
  have hterm :
      ∀ p : Fin L.P,
        (∑ j ∈ Finset.univ.erase i,
            if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0) ≤
          if plaqHasLink L p i = true then 3 else 0 := by
    intro p
    cases hpi : plaqHasLink L p i
    · simp
    · simp only [Bool.true_and, ↓reduceIte, ← Finset.card_filter]
      let edgeSet : Finset (Fin L.E) :=
        (Finset.univ : Finset (Fin 4)).image (fun r => L.plaqEdges p r)
      have hsub :
          (Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true) ⊆
            edgeSet.erase i := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj_er, hj_has⟩
        have hne : j ≠ i := (Finset.mem_erase.mp hj_er).1
        rcases (plaqHasLink_iff_exists L p j).mp hj_has with ⟨r, hr⟩
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩⟩
      have hi_mem : i ∈ edgeSet := by
        rcases (plaqHasLink_iff_exists L p i).mp hpi with ⟨r, hr⟩
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      have hcard_le_four : edgeSet.card ≤ 4 := by
        calc
          edgeSet.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
          _ = 4 := by simp
      calc
        ((Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true)).card
            ≤ (edgeSet.erase i).card := Finset.card_le_card hsub
        _ = edgeSet.card - 1 := Finset.card_erase_of_mem hi_mem
        _ ≤ 3 := by omega
  have hsum :
      (∑ p : Fin L.P,
          ∑ j ∈ Finset.univ.erase i,
            if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0) ≤
        ∑ p : Fin L.P, if plaqHasLink L p i = true then 3 else 0 :=
    Finset.sum_le_sum fun p _ => hterm p
  have hrhs :
      (∑ p : Fin L.P, if plaqHasLink L p i = true then 3 else 0) =
        3 * linkPlaqDegree L i := by
    have hmul :
        (∑ p : Fin L.P, if plaqHasLink L p i = true then 3 else 0) =
          ∑ p : Fin L.P, 3 * (if plaqHasLink L p i = true then 1 else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    rw [hmul, ← Finset.mul_sum, linkPlaqDegree, Finset.card_filter]
  omega

/-- If every link belongs to at most 6 plaquettes, the sum of shared plaquette counts
    over all distinct links `j ≠ i` is at most 18. -/
theorem sum_sharedPlaqCount_le_18_of_deg_le_6 (L : FiniteLattice) (i : Fin L.E)
    (hdeg : linkPlaqDegree L i ≤ 6) :
    ∑ j ∈ Finset.univ.erase i, sharedPlaqCount L i j ≤ 18 := by
  have h := sum_sharedPlaqCount_le L i
  omega

-- ============================================================================
-- Section 3: Concrete 4D Periodic Hypercubic `FiniteLattice` (`torus4D N`)
-- ============================================================================

/-- 4D periodic hypercubic lattice site coordinates `(x₀, x₁, x₂, x₃) ∈ (ℤ/Nℤ)⁴`. -/
abbrev Site4 (N : ℕ) := Fin N × Fin N × Fin N × Fin N

/-- Explicit bijection `Site4 N ≃ Fin (N ^ 4)`. -/
def siteEquiv (N : ℕ) : Site4 N ≃ Fin (N ^ 4) :=
  ((Equiv.prodAssoc (Fin N) (Fin N) (Fin N × Fin N)).symm.trans
    ((finProdFinEquiv.prodCongr finProdFinEquiv).trans
      (finProdFinEquiv.trans (finCongr (by ring)))))

/-- Explicit bijection `Site4 N × Fin 4 ≃ Fin (4 * N ^ 4)` for directed links `(x, μ)`. -/
def linkEquiv (N : ℕ) : Site4 N × Fin 4 ≃ Fin (4 * N ^ 4) :=
  (Equiv.prodComm (Site4 N) (Fin 4)).trans
    (((Equiv.refl (Fin 4)).prodCongr (siteEquiv N)).trans finProdFinEquiv)

/-- Explicit bijection `Site4 N × Fin 6 ≃ Fin (6 * N ^ 4)` for oriented plaquettes `(x, q)`. -/
def plaqEquiv (N : ℕ) : Site4 N × Fin 6 ≃ Fin (6 * N ^ 4) :=
  (Equiv.prodComm (Site4 N) (Fin 6)).trans
    (((Equiv.refl (Fin 6)).prodCongr (siteEquiv N)).trans finProdFinEquiv)

/-- Forward cyclic coordinate step `c ↦ (c + 1) mod N` on `Fin N`. -/
def stepCoord {N : ℕ} (hN : 0 < N) (c : Fin N) : Fin N :=
  ⟨(c.val + 1) % N, Nat.mod_lt _ hN⟩

/-- Backward cyclic coordinate step `c ↦ (c + N - 1) mod N` on `Fin N`. -/
def stepBackCoord {N : ℕ} (hN : 0 < N) (c : Fin N) : Fin N :=
  ⟨(c.val + N - 1) % N, Nat.mod_lt _ hN⟩

lemma stepCoord_stepBackCoord {N : ℕ} (hN : 0 < N) (c : Fin N) :
    stepCoord hN (stepBackCoord hN c) = c := by
  apply Fin.ext
  change ((c.val + N - 1) % N + 1) % N = c.val
  have hc : c.val < N := c.isLt
  have h1 : ((c.val + N - 1) % N + 1) % N = (c.val + N - 1 + 1) % N := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : c.val + N - 1 + 1 = c.val + N := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

lemma stepBackCoord_stepCoord {N : ℕ} (hN : 0 < N) (c : Fin N) :
    stepBackCoord hN (stepCoord hN c) = c := by
  apply Fin.ext
  change ((c.val + 1) % N + N - 1) % N = c.val
  have hc : c.val < N := c.isLt
  by_cases hlt : c.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : c.val + 1 + N - 1 = c.val + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have heq : c.val + 1 = N := by omega
    rw [heq, Nat.mod_self, zero_add]
    have hlt2 : N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt2]
    omega

lemma stepCoord_ne_self {N : ℕ} (hN : 2 ≤ N) (c : Fin N) :
    stepCoord (by omega) c ≠ c := by
  intro h
  have hval : (c.val + 1) % N = c.val := congrArg Fin.val h
  have hc : c.val < N := c.isLt
  by_cases hlt : c.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : c.val + 1 = N := by omega
    rw [heq, Nat.mod_self] at hval
    omega

/-- Shift a 4D site `x` by `+e_μ` modulo `N`. -/
def shiftSite {N : ℕ} (hN : 0 < N) (x : Site4 N) (μ : Fin 4) : Site4 N :=
  match μ with
  | ⟨0, _⟩ => (stepCoord hN x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, stepCoord hN x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, stepCoord hN x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, stepCoord hN x.2.2.2)

/-- Shift a 4D site `x` by `-e_μ` modulo `N`. -/
def shiftSiteBack {N : ℕ} (hN : 0 < N) (x : Site4 N) (μ : Fin 4) : Site4 N :=
  match μ with
  | ⟨0, _⟩ => (stepBackCoord hN x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, stepBackCoord hN x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, stepBackCoord hN x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, stepBackCoord hN x.2.2.2)

lemma shiftSite_comm {N : ℕ} (hN : 0 < N) (x : Site4 N) (μ ν : Fin 4) :
    shiftSite hN (shiftSite hN x μ) ν = shiftSite hN (shiftSite hN x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma shiftSiteBack_shiftSite {N : ℕ} (hN : 0 < N) (x : Site4 N) (μ : Fin 4) :
    shiftSiteBack hN (shiftSite hN x μ) μ = x := by
  fin_cases μ <;> simp [shiftSite, shiftSiteBack, stepBackCoord_stepCoord]

lemma shiftSite_ne_self {N : ℕ} (hN : 2 ≤ N) (x : Site4 N) (μ : Fin 4) :
    shiftSite (by omega) x μ ≠ x := by
  fin_cases μ
  · intro h
    exact stepCoord_ne_self hN x.1 (congrArg Prod.fst h)
  · intro h
    exact stepCoord_ne_self hN x.2.1 (congrArg (fun s : Site4 N => s.2.1) h)
  · intro h
    exact stepCoord_ne_self hN x.2.2.1 (congrArg (fun s : Site4 N => s.2.2.1) h)
  · intro h
    exact stepCoord_ne_self hN x.2.2.2 (congrArg (fun s : Site4 N => s.2.2.2) h)

/-- The 6 ordered coordinate planes `(μ, ν)` with `μ < ν` in 4D. -/
def planeDirs : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- **Actual Concrete 4D Periodic Hypercubic `FiniteLattice` (`(ℤ/Nℤ)⁴` for `N ≥ 3`):**
    - `V = N^4` vertices,
    - `E = 4 * N^4` directed links `(x, μ) : x → x + e_μ`,
    - `P = 6 * N^4` oriented elementary plaquettes `(x, μ < ν)` with boundary
      `(x, μ)⁺, (x + e_μ, ν)⁺, (x + e_ν, μ)⁻, (x, ν)⁻`. -/
def torus4D (N : ℕ) (hN : 3 ≤ N) : FiniteLattice where
  V := N ^ 4
  E := 4 * N ^ 4
  P := 6 * N ^ 4
  src := fun e => siteEquiv N ((linkEquiv N).symm e).1
  dst := fun e =>
    let xm := (linkEquiv N).symm e
    siteEquiv N (shiftSite (by omega) xm.1 xm.2)
  plaqEdges := fun p r =>
    let xq := (plaqEquiv N).symm p
    let x := xq.1
    let dirs := planeDirs xq.2
    let μ := dirs.1
    let ν := dirs.2
    match r with
    | ⟨0, _⟩ => linkEquiv N (x, μ)
    | ⟨1, _⟩ => linkEquiv N (shiftSite (by omega) x μ, ν)
    | ⟨2, _⟩ => linkEquiv N (shiftSite (by omega) x ν, μ)
    | ⟨3, _⟩ => linkEquiv N (x, ν)
  plaqSigns := fun _ r =>
    match r with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  plaqClosed := by
    intro p
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
      exact congrArg (siteEquiv N)
        (shiftSite_comm (by omega) ((plaqEquiv N).symm p).1
          (planeDirs ((plaqEquiv N).symm p).2).1 (planeDirs ((plaqEquiv N).symm p).2).2)
    · simp
    · simp

/-- No link in `torus4D N hN` (`N ≥ 3`) is a self-loop (`src e ≠ dst e`). -/
theorem torus4D_no_self_loop (N : ℕ) (hN : 3 ≤ N) (e : Fin (torus4D N hN).E) :
    (torus4D N hN).src e ≠ (torus4D N hN).dst e := by
  intro h
  have hsite := (siteEquiv N).injective h
  exact shiftSite_ne_self (by omega) ((linkEquiv N).symm e).1 ((linkEquiv N).symm e).2 hsite.symm

/-- For each link direction `μ : Fin 4`, the 3 pairs `(planeIndex, orthogonalDirection)`
    of coordinate planes containing `μ`. -/
def incidentPlanes : Fin 4 → Fin 3 → Fin 6 × Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨0, _⟩, ⟨1, _⟩ => (1, 2)
  | ⟨0, _⟩, ⟨2, _⟩ => (2, 3)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (3, 2)
  | ⟨1, _⟩, ⟨2, _⟩ => (4, 3)
  | ⟨2, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (3, 1)
  | ⟨2, _⟩, ⟨2, _⟩ => (5, 3)
  | ⟨3, _⟩, ⟨0, _⟩ => (2, 0)
  | ⟨3, _⟩, ⟨1, _⟩ => (4, 1)
  | ⟨3, _⟩, ⟨2, _⟩ => (5, 2)

lemma exists_incidentPlane_of_fst (μ : Fin 4) (q : Fin 6) (h : (planeDirs q).1 = μ) :
    ∃ k : Fin 3, (incidentPlanes μ k).1 = q ∧ (incidentPlanes μ k).2 = (planeDirs q).2 := by
  fin_cases μ <;> fin_cases q <;> simp [planeDirs] at h
  all_goals first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩

lemma exists_incidentPlane_of_snd (μ : Fin 4) (q : Fin 6) (h : (planeDirs q).2 = μ) :
    ∃ k : Fin 3, (incidentPlanes μ k).1 = q ∧ (incidentPlanes μ k).2 = (planeDirs q).1 := by
  fin_cases μ <;> fin_cases q <;> simp [planeDirs] at h
  all_goals first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩

/-- Explicit 6-element parameterization of all plaquettes incident to a link `(x, μ)`
    on `torus4D N hN`. -/
def incidentPlaqMap (N : ℕ) (hN : 3 ≤ N) (x : Site4 N) (μ : Fin 4) (kb : Fin 3 × Bool) :
    Fin (6 * N ^ 4) :=
  let qν := incidentPlanes μ kb.1
  let y := if kb.2 then x else shiftSiteBack (by omega) x qν.2
  plaqEquiv N (y, qν.1)

/-- **Uniform 4D Plaquette-Degree Bound (`linkPlaqDegree ≤ 6`):**
    on the actual 4D periodic hypercubic lattice `torus4D N hN` (`N ≥ 3`),
    every link `i` belongs to at most 6 plaquettes. -/
theorem torus4D_linkPlaqDegree_le_six (N : ℕ) (hN : 3 ≤ N)
    (i : Fin (torus4D N hN).E) :
    linkPlaqDegree (torus4D N hN) i ≤ 6 := by
  let x : Site4 N := ((linkEquiv N).symm i).1
  let μ : Fin 4 := ((linkEquiv N).symm i).2
  have hi_eq : i = linkEquiv N (x, μ) := ((linkEquiv N).apply_symm_apply i).symm
  let cover : Finset (Fin (6 * N ^ 4)) :=
    (Finset.univ : Finset (Fin 3 × Bool)).image (incidentPlaqMap N hN x μ)
  have hsub :
      (Finset.univ.filter (fun p => plaqHasLink (torus4D N hN) p i = true)) ⊆ cover := by
    intro p hp
    have hhas : plaqHasLink (torus4D N hN) p i = true := (Finset.mem_filter.mp hp).2
    let y : Site4 N := ((plaqEquiv N).symm p).1
    let q : Fin 6 := ((plaqEquiv N).symm p).2
    have hp_eq : p = plaqEquiv N (y, q) := ((plaqEquiv N).apply_symm_apply p).symm
    have hcases :
        (y, (planeDirs q).1) = (x, μ) ∨
        (shiftSite (by omega) y (planeDirs q).1, (planeDirs q).2) = (x, μ) ∨
        (shiftSite (by omega) y (planeDirs q).2, (planeDirs q).1) = (x, μ) ∨
        (y, (planeDirs q).2) = (x, μ) := by
      rw [plaqHasLink_eq_true_iff, hi_eq] at hhas
      rcases hhas with h0 | h1 | h2 | h3
      · exact Or.inl ((linkEquiv N).injective h0)
      · exact Or.inr (Or.inl ((linkEquiv N).injective h1))
      · exact Or.inr (Or.inr (Or.inl ((linkEquiv N).injective h2)))
      · exact Or.inr (Or.inr (Or.inr ((linkEquiv N).injective h3)))
    have hmem_of :
        ∀ (k : Fin 3) (b : Bool),
          (incidentPlanes μ k).1 = q →
          (if b then x else shiftSiteBack (by omega) x (incidentPlanes μ k).2) = y →
          p ∈ cover := by
      intro k b hq hy
      refine Finset.mem_image.mpr ⟨(k, b), Finset.mem_univ _, ?_⟩
      simp only [incidentPlaqMap, hq, hy, ← hp_eq]
    rcases hcases with h0 | h1 | h2 | h3
    · rcases Prod.mk.inj h0 with ⟨hyx, hdir⟩
      rcases exists_incidentPlane_of_fst μ q hdir with ⟨k, hq, _⟩
      exact hmem_of k true hq hyx.symm
    · rcases Prod.mk.inj h1 with ⟨hyx, hdir⟩
      rcases exists_incidentPlane_of_snd μ q hdir with ⟨k, hq, hν⟩
      refine hmem_of k false hq ?_
      simp only [Bool.false_eq_true, ↓reduceIte, hν, ← hyx]
      exact shiftSiteBack_shiftSite (by omega) y (planeDirs q).1
    · rcases Prod.mk.inj h2 with ⟨hyx, hdir⟩
      rcases exists_incidentPlane_of_fst μ q hdir with ⟨k, hq, hν⟩
      refine hmem_of k false hq ?_
      simp only [Bool.false_eq_true, ↓reduceIte, hν, ← hyx]
      exact shiftSiteBack_shiftSite (by omega) y (planeDirs q).2
    · rcases Prod.mk.inj h3 with ⟨hyx, hdir⟩
      rcases exists_incidentPlane_of_snd μ q hdir with ⟨k, hq, _⟩
      exact hmem_of k true hq hyx.symm
  calc
    linkPlaqDegree (torus4D N hN) i
        = (Finset.univ.filter (fun p => plaqHasLink (torus4D N hN) p i = true)).card := rfl
    _ ≤ cover.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3 × Bool)).card := Finset.card_image_le
    _ = 6 := by simp

/-- **Uniform 4D Shared-Plaquette Adjacency Sum Bound (`≤ 18`):**
    for every `N ≥ 3` and every link `i` on `torus4D N hN`,
    `∑ j ∈ Finset.univ.erase i, sharedPlaqCount (torus4D N hN) i j ≤ 18`. -/
theorem torus4D_sum_sharedPlaqCount_le_18 (N : ℕ) (hN : 3 ≤ N)
    (i : Fin (torus4D N hN).E) :
    ∑ j ∈ Finset.univ.erase i, sharedPlaqCount (torus4D N hN) i j ≤ 18 :=
  sum_sharedPlaqCount_le_18_of_deg_le_6 (torus4D N hN) i
    (torus4D_linkPlaqDegree_le_six N hN i)

-- ============================================================================
-- Section 4: Axiom Audit
-- ============================================================================

#print axioms plaqSetDist_eq_zero_of_mem
#print axioms plaqSetDist_le_succ_of_sharedPlaq
#print axioms plaqSetDist_symm_step
#print axioms plaqBlockDist_le_plaqSetDist
#print axioms sum_sharedPlaqCount_le
#print axioms sum_sharedPlaqCount_le_18_of_deg_le_6
#print axioms torus4D_no_self_loop
#print axioms torus4D_linkPlaqDegree_le_six
#print axioms torus4D_sum_sharedPlaqCount_le_18

end MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge
