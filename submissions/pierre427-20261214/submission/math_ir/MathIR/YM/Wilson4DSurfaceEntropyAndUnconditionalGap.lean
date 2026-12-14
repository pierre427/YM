/-
  MathIR/YM/Wilson4DSurfaceEntropyAndUnconditionalGap.lean
  --------------------------------------------------------
  Unconditional 4D Lattice-Animal (Connected Plaquette-Cluster) Counting Bound,
  Unconditional 4D Closed-Surface Kotecký–Preiss Polymer Convergence, and
  Explicit Strong-Coupling Threshold `β₀ = 1 / 600` for the 4D `SU(2)` Area Law
  and Lattice Mass Gap (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`,
  zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D, Priorities A & C):
  Discharges the previously assumed 4D surface/cluster entropy sum hypotheses in
  `MathIR.YM.KoteckyPreissPolymerConvergenceBridge` and
  `MathIR.YM.WilsonStrongCouplingHaarClusterGap` with ZERO assumed entropy constant `μ`:

  1. **Unconditional Finite-Graph Rooted Connected-Subgraph (Lattice-Animal) Counting:**
     - Defines `ReachableIn`, `IsConnectedFrom`, and `IsConnectedSubgraph` for any locally
       finite symmetric graph `(V, nbhd)` with maximum degree `∀ v, (nbhd v).card ≤ Δ`.
     - Proves `exists_peelable_vertex`: every connected finite subgraph `S` with `v₀ ∈ S`
       and `2 ≤ S.card` has a farthest-from-`v₀` vertex `u ≠ v₀` whose removal leaves
       `S.erase u` connected and preserves a neighbor `p ∈ S.erase u`.
     - Proves `exists_spanning_walk`: by induction on `S.card`, splicing a 2-step detour
       `p → u → p` yields a walk `w` starting at `v₀` of length `2 * (S.card - 1) + 1`
       whose vertex set is exactly `S`.
     - Encodes walks by functions `Fin (2 * (n - 1)) → Fin Δ` (`decodeWalk`,
       `exists_code_of_walk`) to prove unconditionally:
       **`rooted_connected_finset_card_le`**: `ℱ.card ≤ (Δ ^ 2) ^ (n - 1)` for every finite
       family `ℱ` of connected subsets of size `n ≥ 1` containing `v₀`.

  2. **Specialization to 4D `Plaquette4D` (`Δ = 20`, `μ_4D = 400`) & Unconditional KP Sum:**
     - Reuses `plaquette_neighbor_count_eq_twenty` (`Δ = 20`), `link_plaquette_degree_eq_six`,
       `plaquetteIncompat_nbhd_card_le_21`, and `closed_surface_4d_card_ge_six` (`A ≥ 6`)
       from `KoteckyPreissPolymerConvergenceBridge`.
     - Proves `plaquette_rooted_connected_card_le` (`≤ 400 ^ (n - 1)`),
       `plaquette_link_pinned_connected_card_le` (`≤ 6 * 400 ^ (n - 1)`), and
       `plaquette_incompat_pinned_connected_card_le` (`≤ 21 * 400 ^ (n - 1)`).
     - Proves the unconditional geometric cluster-entropy sum bound
       `rooted_connected_geom_sum_le` and the 4D closed-surface KP entropy sum bound
       `closed_surface_kp_sum_le`:
       `∑ S ∈ ℱ, (u * exp a) ^ S.card ≤ (u * exp a) ^ 6 * 400 ^ 5 / (1 - 400 * u * exp a)`
       whenever `400 * u * exp a < 1`.
     - Discharges `KPCondition` unconditionally on the 4D connected closed-surface polymer
       gas (`closed_surface_polymer_kp_unconditional`) for all `0 ≤ u ≤ 1 / 2400`, yielding
       `0 < polymerZ` and `kp_pinned_polymer_bound` with no assumed entropy constant.

  3. **Explicit Unconditional `SU(2)` Strong-Coupling Threshold `β₀ = 1 / 600`:**
     - Combines `su2_char_ratio_le_beta_div_four` (`u₁(β) ≤ β / 4`) with `μ_4D = 400` and
       `Real.exp 1 < 3` (`Real.exp_one_lt_d9`) to establish the explicit rational threshold
       `betaStrongCouplingThreshold = 1 / 600`.
     - Discharges `su2_closed_surface_polymer_kp_unconditional_4d` for all `0 ≤ β ≤ 1 / 600`.
     - Plugs directly into `su2_strong_coupling_area_law_4d` and
       `su2_strong_coupling_mass_gap_4d` to prove:
       - `su2_unconditional_strong_coupling_area_law_4d` (prefactor `1 / 400`, rooted),
       - `su2_unconditional_link_pinned_area_law_4d` (prefactor `3 / 200`, link-pinned),
       - `su2_unconditional_strong_coupling_mass_gap_4d` (prefactor `1 / 400`, linking clusters),
       all uniform in finite lattice volume `|Λ|` with ZERO assumed entropy constant `μ`.
     - "Unconditional" in this module means the ENTROPY (lattice-animal) input is proved.
       The three headline bounds are about polymer ratios built from caller-supplied
       activities `w`, `w_loop`, `w_conn` and families `Γ_span`, `𝒞_link` with
       `|w p| ≤ β / 4` and `|w_conn C| ≤ u₁(β)^|C|` as hypotheses; they are not stated for
       the Wilson measure, and `m_lat` is a decay rate of that polymer ratio in
       `plaqDist4D`, not a transfer-matrix gap (see `what_it_does_not_establish`).

  `what_it_does_not_establish`:
  - Does NOT construct the full Peter–Weyl character expansion of the 4D `SU(2)` Wilson
    Boltzmann weight `∏_{p ∈ Λ} exp(β * halfTr U_p)` over all higher `SU(2)` irreps
    `j ≥ 1` into a single polymer gas (the area-law and mass-gap theorems still take the
    polymer-cluster representation with `|w_loop S| ≤ u₁(β)^|S|` / `|w_conn C| ≤ u₁(β)^|C|`
    as inputs).
  - Does NOT optimize the 4D lattice-animal growth constant beyond the elementary Euler-tour
    bound `μ_4D = Δ² = 400` (giving `β₀ = 1 / 600`; sharper spanning-tree / Klarner bounds
    yield larger `β₀` without changing the strong-coupling regime qualitatively).
  - Does NOT construct the infinite-volume (`Λ ↑ ℤ⁴`) thermodynamic limit measure or extend
    the strong-coupling mass gap past the crossover into the continuum scaling limit
    (`β → ∞`, `a ↓ 0`).
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.KoteckyPreissPolymerConvergenceBridge
import MathIR.YM.WilsonStrongCouplingHaarClusterGap

set_option maxHeartbeats 400000

open scoped BigOperators
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.WilsonStrongCouplingHaarClusterGap

namespace MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap

-- ============================================================================
-- Section 1: Unconditional Finite-Graph Rooted Connected-Subgraph Counting
-- ============================================================================

section LatticeAnimalCounting

variable {V : Type*} [DecidableEq V]

/-- Reachability from `v₀` to `x` inside a finite vertex subset `S` in at most `k` steps
    along the neighbor relation `y ↦ nbhd y`. -/
def ReachableIn (nbhd : V → Finset V) (S : Finset V) (v₀ : V) : ℕ → V → Prop
  | 0, x => x = v₀ ∧ v₀ ∈ S
  | k + 1, x =>
      ReachableIn nbhd S v₀ k x ∨
        ∃ y ∈ S, ReachableIn nbhd S v₀ k y ∧ x ∈ nbhd y ∧ x ∈ S

/-- A finite subset `S` is connected from root `v₀` if `v₀ ∈ S` and every `x ∈ S` is
    reachable from `v₀` inside `S`. -/
def IsConnectedFrom (nbhd : V → Finset V) (S : Finset V) (v₀ : V) : Prop :=
  v₀ ∈ S ∧ ∀ x ∈ S, ∃ k : ℕ, ReachableIn nbhd S v₀ k x

/-- A finite subset `S` is a connected subgraph if every pair of vertices in `S` is mutually
    reachable inside `S`. -/
def IsConnectedSubgraph (nbhd : V → Finset V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ k : ℕ, ReachableIn nbhd S u k v

omit [DecidableEq V] in
lemma IsConnectedSubgraph.isConnectedFrom {nbhd : V → Finset V} {S : Finset V} {v₀ : V}
    (hconn : IsConnectedSubgraph nbhd S) (hv₀ : v₀ ∈ S) :
    IsConnectedFrom nbhd S v₀ :=
  ⟨hv₀, fun x hx => hconn v₀ hv₀ x hx⟩

omit [DecidableEq V] in
lemma reachableIn_mem {nbhd : V → Finset V} {S : Finset V} {v₀ : V} :
    ∀ {k : ℕ} {x : V}, ReachableIn nbhd S v₀ k x → x ∈ S
  | 0, _, h => by rcases h with ⟨rfl, hv₀⟩; exact hv₀
  | _ + 1, _, Or.inl h => reachableIn_mem h
  | _ + 1, _, Or.inr ⟨_, _, _, _, hxS⟩ => hxS

/-- **Peeling Lemma for Connected Finite Subgraphs:**
    Every connected finite subset `S` with `v₀ ∈ S` and `2 ≤ S.card` contains a vertex
    `u ≠ v₀` (maximizing graph distance from `v₀` inside `S`) such that `u` has a neighbor
    `p ∈ S.erase u` and `S.erase u` remains connected from `v₀`. -/
theorem exists_peelable_vertex {nbhd : V → Finset V} {S : Finset V} {v₀ : V}
    (hconn : IsConnectedFrom nbhd S v₀) (hcard : 2 ≤ S.card) :
    ∃ u ∈ S, u ≠ v₀ ∧ (∃ p ∈ S.erase u, u ∈ nbhd p) ∧
      IsConnectedFrom nbhd (S.erase u) v₀ := by
  classical
  rcases hconn with ⟨hv₀, hreach⟩
  let dist : V → ℕ := fun x =>
    if h : ∃ k : ℕ, ReachableIn nbhd S v₀ k x then Nat.find h else 0
  have hdist_spec : ∀ x ∈ S, ReachableIn nbhd S v₀ (dist x) x := by
    intro x hx
    dsimp only [dist]
    rw [dif_pos (hreach x hx)]
    exact Nat.find_spec (hreach x hx)
  have hdist_le : ∀ {x : V} {k : ℕ}, ReachableIn nbhd S v₀ k x → dist x ≤ k := by
    intro x k hk
    dsimp only [dist]
    have hex : ∃ m, ReachableIn nbhd S v₀ m x := ⟨k, hk⟩
    rw [dif_pos hex]
    exact Nat.find_min' hex hk
  have hdist_not_lt : ∀ {x : V} {k : ℕ}, x ∈ S → k < dist x → ¬ ReachableIn nbhd S v₀ k x := by
    intro x k hx hlt hrc
    have := hdist_le hrc
    omega
  have hdist_root : dist v₀ = 0 := by
    have h0 : ReachableIn nbhd S v₀ 0 v₀ := ⟨rfl, hv₀⟩
    have := hdist_le h0
    omega
  have hdist_pos : ∀ {x : V}, x ∈ S → x ≠ v₀ → 1 ≤ dist x := by
    intro x hx hne
    by_contra hlt
    have hd0 : dist x = 0 := by omega
    have h0 := hdist_spec x hx
    rw [hd0] at h0
    exact hne h0.1
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S dist ⟨v₀, hv₀⟩
  have h1_lt : 1 < S.card := by omega
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp h1_lt
  have hdist_u_pos : 1 ≤ dist u := by
    by_cases hav : a = v₀
    · subst hav
      exact le_trans (hdist_pos hbS hab.symm) (humax b hbS)
    · exact le_trans (hdist_pos haS hav) (humax a haS)
  have hu_ne : u ≠ v₀ := by
    intro heq
    subst heq
    omega
  set d := dist u - 1
  have hd_eq : dist u = d + 1 := by omega
  have hu_step : ReachableIn nbhd S v₀ (d + 1) u := by
    rw [← hd_eq]
    exact hdist_spec u huS
  have hu_not_d : ¬ ReachableIn nbhd S v₀ d u :=
    hdist_not_lt huS (by omega)
  have hp_exists : ∃ p ∈ S.erase u, u ∈ nbhd p := by
    rcases hu_step with hprev | ⟨p, hpS, hpr, hup, _⟩
    · exact absurd hprev hu_not_d
    · have hp_ne : p ≠ u := by
        intro heq
        subst heq
        exact hu_not_d hpr
      exact ⟨p, Finset.mem_erase.mpr ⟨hp_ne, hpS⟩, hup⟩
  -- Every vertex reachable in `< dist u` steps in `S` is reachable in the same steps in `S.erase u`.
  have hstay : ∀ k : ℕ, k < dist u → ∀ x : V,
      ReachableIn nbhd S v₀ k x → ReachableIn nbhd (S.erase u) v₀ k x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      rcases hx with ⟨rfl, _⟩
      exact ⟨rfl, Finset.mem_erase.mpr ⟨hu_ne.symm, hv₀⟩⟩
    | succ m ih =>
      intro hmlt x hx
      have hx_ne : x ≠ u := by
        intro heq
        subst heq
        have := hdist_le hx
        omega
      have hxS : x ∈ S := reachableIn_mem hx
      have hx_er : x ∈ S.erase u := Finset.mem_erase.mpr ⟨hx_ne, hxS⟩
      rcases hx with hprev | ⟨y, _, hyr, hxy, _⟩
      · exact Or.inl (ih (by omega) x hprev)
      · have hy_er_r : ReachableIn nbhd (S.erase u) v₀ m y := ih (by omega) y hyr
        exact Or.inr ⟨y, reachableIn_mem hy_er_r, hy_er_r, hxy, hx_er⟩
  refine ⟨u, huS, hu_ne, hp_exists, Finset.mem_erase.mpr ⟨hu_ne.symm, hv₀⟩, ?_⟩
  intro x hx_er
  have hx_ne : x ≠ u := (Finset.mem_erase.mp hx_er).1
  have hxS : x ∈ S := (Finset.mem_erase.mp hx_er).2
  have hle : dist x ≤ dist u := humax x hxS
  by_cases hlt : dist x < dist u
  · exact ⟨dist x, hstay (dist x) hlt x (hdist_spec x hxS)⟩
  · have hxeq : dist x = d + 1 := by omega
    have hx_step : ReachableIn nbhd S v₀ (d + 1) x := by
      rw [← hxeq]
      exact hdist_spec x hxS
    have hx_not_d : ¬ ReachableIn nbhd S v₀ d x := hdist_not_lt hxS (by omega)
    rcases hx_step with hprev | ⟨y, _, hyr, hxy, _⟩
    · exact absurd hprev hx_not_d
    · have hy_er_r : ReachableIn nbhd (S.erase u) v₀ d y := hstay d (by omega) y hyr
      exact ⟨d + 1, Or.inr ⟨y, reachableIn_mem hy_er_r, hy_er_r, hxy, hx_er⟩⟩

omit [DecidableEq V] in
/-- Splicing a 2-step detour `p → u → p` into a chain preserves `List.IsChain`. -/
lemma isChain_splice_detour {R : V → V → Prop} {w₁ w₂ : List V} {p u : V}
    (hchain : (w₁ ++ p :: w₂).IsChain R) (hpu : R p u) (hup : R u p) :
    (w₁ ++ p :: u :: p :: w₂).IsChain R := by
  induction w₁ with
  | nil =>
    simp only [List.nil_append] at hchain ⊢
    exact List.isChain_cons_cons.mpr ⟨hpu, List.isChain_cons_cons.mpr ⟨hup, hchain⟩⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hchain ⊢
      have ⟨hap, hpw⟩ := List.isChain_cons_cons.mp hchain
      exact List.isChain_cons_cons.mpr
        ⟨hap, List.isChain_cons_cons.mpr ⟨hpu, List.isChain_cons_cons.mpr ⟨hup, hpw⟩⟩⟩
    | cons b tail =>
      simp only [List.cons_append] at hchain ⊢
      have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hchain
      exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

/-- **Euler-Tour Spanning Walk Existence:**
    For any symmetric neighbor relation `nbhd` and any finite subset `S` connected from `v₀`,
    there exists a walk `w : List V` starting at `v₀` of length `2 * (S.card - 1) + 1`
    whose vertex set `w.toFinset` equals `S`. -/
theorem exists_spanning_walk {nbhd : V → Finset V}
    (h_symm : ∀ u v, v ∈ nbhd u → u ∈ nbhd v)
    {S : Finset V} {v₀ : V}
    (hconn : IsConnectedFrom nbhd S v₀) :
    ∃ w : List V,
      w.length = 2 * (S.card - 1) + 1 ∧
      w.head? = some v₀ ∧
      w.IsChain (fun x y => y ∈ nbhd x) ∧
      w.toFinset = S := by
  induction hn : S.card generalizing S with
  | zero =>
    exfalso
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v₀, hconn.1⟩
    omega
  | succ k ih =>
    cases k with
    | zero =>
      have hS_eq : S = {v₀} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hn
        have hv : v₀ ∈ ({x} : Finset V) := hx ▸ hconn.1
        rw [Finset.mem_singleton] at hv
        subst hv
        exact hx
      refine ⟨[v₀], by simp, rfl, List.isChain_singleton _, ?_⟩
      simp [hS_eq]
    | succ m =>
      have hcard2 : 2 ≤ S.card := by omega
      obtain ⟨u, huS, hu_ne, ⟨p, hp_er, hup⟩, hconn_er⟩ :=
        exists_peelable_vertex hconn hcard2
      have hcard_er : (S.erase u).card = m + 1 := by
        rw [Finset.card_erase_of_mem huS, hn]
        omega
      obtain ⟨w', hw'_len, hw'_head, hw'_chain, hw'_finset⟩ := ih hconn_er hcard_er
      have hp_mem_w' : p ∈ w' := by
        rw [← List.mem_toFinset, hw'_finset]
        exact hp_er
      obtain ⟨w₁, w₂, hw'_split⟩ := List.append_of_mem hp_mem_w'
      refine ⟨w₁ ++ p :: u :: p :: w₂, ?_, ?_, ?_, ?_⟩
      · rw [hw'_split] at hw'_len
        simp only [List.length_append, List.length_cons] at hw'_len ⊢
        omega
      · rw [hw'_split] at hw'_head
        cases w₁ with
        | nil => simpa using hw'_head
        | cons a rest => simpa using hw'_head
      · rw [hw'_split] at hw'_chain
        exact isChain_splice_detour hw'_chain hup (h_symm p u hup)
      · ext x
        have hmem_w' : x ∈ w' ↔ x ∈ S.erase u := by
          rw [← List.mem_toFinset, hw'_finset]
        rw [List.mem_toFinset]
        simp only [List.mem_append, List.mem_cons]
        rw [hw'_split] at hmem_w'
        simp only [List.mem_append, List.mem_cons, Finset.mem_erase] at hmem_w'
        constructor
        · rintro (h | rfl | rfl | rfl | h)
          · exact (hmem_w'.mp (Or.inl h)).2
          · exact (Finset.mem_erase.mp hp_er).2
          · exact huS
          · exact (Finset.mem_erase.mp hp_er).2
          · exact (hmem_w'.mp (Or.inr (Or.inr h))).2
        · intro hxS
          by_cases hxu : x = u
          · exact Or.inr (Or.inr (Or.inl hxu))
          · rcases hmem_w'.mpr ⟨hxu, hxS⟩ with h1 | rfl | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

/-- Deterministic walk decoder from a sequence of neighbor indices `Fin m → Fin Δ`. -/
def decodeWalk {Δ : ℕ} (step : V → Fin Δ → Option V) (v : V) :
    ∀ m : ℕ, (Fin m → Fin Δ) → List V
  | 0, _ => [v]
  | m + 1, f =>
      match step v (f 0) with
      | some v' => v :: decodeWalk step v' m (fun i => f i.succ)
      | none => [v]

omit [DecidableEq V] in
/-- Every neighbor-walk of `m` steps starting at `v` is decoded from some code
    `f : Fin m → Fin Δ`. -/
lemma exists_code_of_walk {nbhd : V → Finset V} {Δ : ℕ}
    (step : V → Fin Δ → Option V)
    (hstep : ∀ x y, y ∈ nbhd x → ∃ i : Fin Δ, step x i = some y) :
    ∀ (m : ℕ) (v : V) (w : List V),
      w.length = m + 1 →
      w.head? = some v →
      w.IsChain (fun x y => y ∈ nbhd x) →
      ∃ f : Fin m → Fin Δ, decodeWalk step v m f = w
  | 0, v, w, hlen, hhead, _ => by
    cases w with
    | nil => simp at hlen
    | cons a tail =>
      cases tail with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨Fin.elim0, rfl⟩
      | cons _ _ => simp at hlen
  | m + 1, v, w, hlen, hhead, hchain => by
    cases w with
    | nil => simp at hlen
    | cons a tail =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tail with
      | nil => simp at hlen
      | cons b rest =>
        have ⟨hab, hrest_chain⟩ := List.isChain_cons_cons.mp hchain
        obtain ⟨i₀, hi₀⟩ := hstep a b hab
        have hrest_len : (b :: rest).length = m + 1 := by
          simp only [List.length_cons] at hlen ⊢
          omega
        obtain ⟨f', hf'⟩ := exists_code_of_walk step hstep m b (b :: rest) hrest_len rfl hrest_chain
        refine ⟨Fin.cons i₀ f', ?_⟩
        simp only [decodeWalk, Fin.cons_zero, hi₀, Fin.cons_succ, hf']

/-- **Unconditional Finite-Graph Rooted Connected-Subgraph (Lattice-Animal) Counting Theorem:**
    On ANY locally finite symmetric graph `(V, nbhd)` with maximum degree `∀ v, (nbhd v).card ≤ Δ`,
    for ANY root vertex `v₀ : V`, ANY size `n ≥ 1`, and ANY finite family `ℱ : Finset (Finset V)`
    of connected subsets containing `v₀` of cardinality `n`:
      `ℱ.card ≤ (Δ ^ 2) ^ (n - 1)` (equivalently `Δ ^ (2 * (n - 1))`). -/
theorem rooted_connected_finset_card_le {nbhd : V → Finset V} {Δ : ℕ}
    (h_symm : ∀ u v, v ∈ nbhd u → u ∈ nbhd v)
    (h_deg : ∀ v, (nbhd v).card ≤ Δ)
    (v₀ : V) {n : ℕ} (ℱ : Finset (Finset V))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom nbhd S v₀ ∧ S.card = n) :
    ℱ.card ≤ (Δ ^ 2) ^ (n - 1) := by
  let step : V → Fin Δ → Option V := fun v i => (nbhd v).toList[i.val]?
  have hstep : ∀ x y, y ∈ nbhd x → ∃ i : Fin Δ, step x i = some y := by
    intro x y hy
    have hy_list : y ∈ (nbhd x).toList := Finset.mem_toList.mpr hy
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy_list
    have hkΔ : k < Δ := by
      have hlen : (nbhd x).toList.length = (nbhd x).card := Finset.length_toList _
      exact lt_of_lt_of_le (hlen ▸ hk) (h_deg x)
    refine ⟨⟨k, hkΔ⟩, ?_⟩
    dsimp only [step]
    rw [List.getElem?_eq_getElem hk, hget]
  let g : (Fin (2 * (n - 1)) → Fin Δ) → Finset V :=
    fun f => (decodeWalk step v₀ (2 * (n - 1)) f).toFinset
  have hsub : ℱ ⊆ Finset.univ.image g := by
    intro S hS
    obtain ⟨hconn, hcard⟩ := hℱ S hS
    obtain ⟨w, hw_len, hw_head, hw_chain, hw_finset⟩ := exists_spanning_walk h_symm hconn
    rw [hcard] at hw_len
    obtain ⟨f, hf⟩ := exists_code_of_walk step hstep (2 * (n - 1)) v₀ w hw_len hw_head hw_chain
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [g]
    rw [hf, hw_finset]
  calc
    ℱ.card ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (2 * (n - 1)) → Fin Δ)).card := Finset.card_image_le
    _ = Fintype.card (Fin (2 * (n - 1)) → Fin Δ) := Finset.card_univ
    _ = Δ ^ (2 * (n - 1)) := by simp
    _ = (Δ ^ 2) ^ (n - 1) := by rw [pow_mul]

end LatticeAnimalCounting

-- ============================================================================
-- Section 2: 4D Plaquette Animal Counting (`Δ = 20`, `μ_4D = 400`) & KP Sum
-- ============================================================================

section Plaquette4DEntropy

lemma plaquetteNeighbors_symm (p q : Plaquette4D) (h : q ∈ plaquetteNeighbors p) :
    p ∈ plaquetteNeighbors q := by
  rw [mem_plaquetteNeighbors_iff] at h ⊢
  rcases h with ⟨hne, ℓ, hℓp, hℓq⟩
  exact ⟨hne.symm, ℓ, hℓq, hℓp⟩

lemma plaquetteNeighbors_card_le_20 (p : Plaquette4D) :
    (plaquetteNeighbors p).card ≤ 20 := by
  rw [plaquette_neighbor_count_eq_twenty]

/-- **Unconditional 4D Plaquette Lattice-Animal Bound (`μ_4D = 400`):**
    For any root plaquette `p₀ : Plaquette4D`, any size `n`, and any finite family `ℱ`
    of connected 4D plaquette clusters of size `n` containing `p₀`:
      `ℱ.card ≤ 400 ^ (n - 1)`. -/
theorem plaquette_rooted_connected_card_le (p₀ : Plaquette4D) {n : ℕ}
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom plaquetteNeighbors S p₀ ∧ S.card = n) :
    ℱ.card ≤ 400 ^ (n - 1) := by
  have h := rooted_connected_finset_card_le plaquetteNeighbors_symm
    plaquetteNeighbors_card_le_20 p₀ ℱ hℱ
  simpa using h

/-- **Unconditional 4D Link-Pinned Connected-Cluster Bound (`≤ 6 * 400 ^ (n - 1)`):**
    Every finite family `ℱ` of connected 4D plaquette clusters of size `n` that contain
    at least one plaquette incident to a fixed link `ℓ₀` has cardinality at most
    `6 * 400 ^ (n - 1)`. -/
theorem plaquette_link_pinned_connected_card_le (ℓ₀ : Link4D) {n : ℕ}
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedSubgraph plaquetteNeighbors S ∧ S.card = n ∧
      ∃ p ∈ S, ℓ₀ ∈ plaquetteBoundary p) :
    ℱ.card ≤ 6 * 400 ^ (n - 1) := by
  have hsub : ℱ ⊆ (linkStar ℓ₀).biUnion (fun p => ℱ.filter (fun S => p ∈ S)) := by
    intro S hS
    obtain ⟨_, _, p, hpS, hℓp⟩ := hℱ S hS
    exact Finset.mem_biUnion.mpr ⟨p, (mem_linkStar_iff ℓ₀ p).mpr hℓp,
      Finset.mem_filter.mpr ⟨hS, hpS⟩⟩
  calc
    ℱ.card ≤ ((linkStar ℓ₀).biUnion (fun p => ℱ.filter (fun S => p ∈ S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ linkStar ℓ₀, (ℱ.filter (fun S => p ∈ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ linkStar ℓ₀, 400 ^ (n - 1) := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine plaquette_rooted_connected_card_le p _ fun S hS => ?_
        have ⟨hSℱ, hpS⟩ := Finset.mem_filter.mp hS
        have ⟨hconn, hcard, _⟩ := hℱ S hSℱ
        exact ⟨hconn.isConnectedFrom hpS, hcard⟩
    _ = (linkStar ℓ₀).card * 400 ^ (n - 1) := by simp
    _ = 6 * 400 ^ (n - 1) := by rw [link_plaquette_degree_eq_six]

/-- **Unconditional 4D Incompatibility-Pinned Connected-Cluster Bound (`≤ 21 * 400 ^ (n - 1)`):**
    Every finite family `ℱ` of connected 4D plaquette clusters of size `n` that are
    incompatible with a fixed plaquette `p₀` (`∃ q ∈ S, plaquetteIncompat p₀ q`) has
    cardinality at most `21 * 400 ^ (n - 1)`. -/
theorem plaquette_incompat_pinned_connected_card_le (p₀ : Plaquette4D) {n : ℕ}
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedSubgraph plaquetteNeighbors S ∧ S.card = n ∧
      ∃ q ∈ S, plaquetteIncompat p₀ q) :
    ℱ.card ≤ 21 * 400 ^ (n - 1) := by
  let N₀ : Finset Plaquette4D := insert p₀ (plaquetteNeighbors p₀)
  have hN₀_card : N₀.card = 21 := by
    have hp_not : p₀ ∉ plaquetteNeighbors p₀ := by
      rw [mem_plaquetteNeighbors_iff]
      intro h; exact h.1 rfl
    rw [Finset.card_insert_of_notMem hp_not, plaquette_neighbor_count_eq_twenty]
  have hsub : ℱ ⊆ N₀.biUnion (fun q => ℱ.filter (fun S => q ∈ S)) := by
    intro S hS
    obtain ⟨_, _, q, hqS, hincomp⟩ := hℱ S hS
    have hqN : q ∈ N₀ := by
      dsimp only [N₀]
      rw [Finset.mem_insert]
      rcases hincomp with rfl | hnb
      · exact Or.inl rfl
      · exact Or.inr hnb
    exact Finset.mem_biUnion.mpr ⟨q, hqN, Finset.mem_filter.mpr ⟨hS, hqS⟩⟩
  calc
    ℱ.card ≤ (N₀.biUnion (fun q => ℱ.filter (fun S => q ∈ S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ q ∈ N₀, (ℱ.filter (fun S => q ∈ S)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ N₀, 400 ^ (n - 1) := by
        refine Finset.sum_le_sum fun q _ => ?_
        refine plaquette_rooted_connected_card_le q _ fun S hS => ?_
        have ⟨hSℱ, hqS⟩ := Finset.mem_filter.mp hS
        have ⟨hconn, hcard, _⟩ := hℱ S hSℱ
        exact ⟨hconn.isConnectedFrom hqS, hcard⟩
    _ = N₀.card * 400 ^ (n - 1) := by simp
    _ = 21 * 400 ^ (n - 1) := by rw [hN₀_card]

/-- Elementary finite geometric series identity `(1 - q) * ∑_{k < K} q^k = 1 - q^K`. -/
lemma one_sub_mul_geom_sum_range (q : ℝ) :
    ∀ K : ℕ, (1 - q) * ∑ k ∈ Finset.range K, q ^ k = 1 - q ^ K
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_geom_sum_range q K, pow_succ]
    ring

/-- Finite geometric series upper bound: for `0 ≤ q < 1`, `∑_{k < K} q^k ≤ 1 / (1 - q)`. -/
lemma geom_sum_range_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1 - q) := by
  have hpos : 0 < 1 - q := by linarith
  rw [le_div_iff₀ hpos, mul_comm, one_sub_mul_geom_sum_range]
  have hpow : 0 ≤ q ^ K := pow_nonneg hq0 K
  linarith

/-- **Unconditional Geometric Entropy Sum over Rooted Connected 4D Clusters:**
    For any root plaquette `p₀`, minimum area `m ≥ 1`, decay factor `0 ≤ r` satisfying
    `400 * r < 1`, and ANY finite family `ℱ` of connected 4D plaquette clusters containing `p₀`
    with `m ≤ S.card`:
      `∑ S ∈ ℱ, r ^ S.card ≤ r ^ m * 400 ^ (m - 1) / (1 - 400 * r)`. -/
theorem rooted_connected_geom_sum_le (p₀ : Plaquette4D) {m : ℕ} (hm : 1 ≤ m)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : 400 * r < 1)
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom plaquetteNeighbors S p₀ ∧ m ≤ S.card) :
    ∑ S ∈ ℱ, r ^ S.card ≤ r ^ m * (400 : ℝ) ^ (m - 1) / (1 - 400 * r) := by
  let M : ℕ := ℱ.sup Finset.card
  let K : ℕ := M + 1 - m
  have hpart :
      ∑ S ∈ ℱ, r ^ S.card =
        ∑ k ∈ Finset.range K, ∑ S ∈ ℱ.filter (fun S => S.card = m + k), r ^ S.card := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hS
        have hmS : m ≤ S.card := (hℱ S hS).2
        have hSM : S.card ≤ M := Finset.le_sup (f := Finset.card) hS
        refine ⟨S.card - m, ?_, hS, by omega⟩
        dsimp only [K]; omega
      · rintro ⟨_, _, hS, _⟩
        exact hS
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
  rw [hpart]
  calc
    ∑ k ∈ Finset.range K, ∑ S ∈ ℱ.filter (fun S => S.card = m + k), r ^ S.card
        = ∑ k ∈ Finset.range K,
            ((ℱ.filter (fun S => S.card = m + k)).card : ℝ) * r ^ (m + k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcongr :
              ∑ S ∈ ℱ.filter (fun S => S.card = m + k), r ^ S.card =
                ∑ _S ∈ ℱ.filter (fun S => S.card = m + k), r ^ (m + k) :=
            Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, ((400 : ℝ) ^ (m + k - 1)) * r ^ (m + k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcard : (ℱ.filter (fun S => S.card = m + k)).card ≤ 400 ^ (m + k - 1) :=
            plaquette_rooted_connected_card_le p₀ _ fun S hS => by
              have ⟨hSℱ, hSc⟩ := Finset.mem_filter.mp hS
              exact ⟨(hℱ S hSℱ).1, hSc⟩
          have hcard_r : ((ℱ.filter (fun S => S.card = m + k)).card : ℝ) ≤ (400 : ℝ) ^ (m + k - 1) := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_r (pow_nonneg hr0 _)
    _ = (r ^ m * (400 : ℝ) ^ (m - 1)) * ∑ k ∈ Finset.range K, (400 * r) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hexp : m + k - 1 = (m - 1) + k := by omega
          rw [hexp, pow_add, pow_add, mul_pow]
          ring
    _ ≤ (r ^ m * (400 : ℝ) ^ (m - 1)) * (1 / (1 - 400 * r)) := by
          refine mul_le_mul_of_nonneg_left
            (geom_sum_range_le_inv (by positivity) hr K) (by positivity)
    _ = r ^ m * (400 : ℝ) ^ (m - 1) / (1 - 400 * r) := by ring

/-- **Unconditional 4D Closed-Surface Kotecký–Preiss Entropy Sum Bound:**
    For any root plaquette `p₀ : Plaquette4D`, activity `u ≥ 0`, and KP weight `a : ℝ`
    satisfying `400 * (u * Real.exp a) < 1`, EVERY finite family `ℱ` of connected
    `ℤ₂`-closed 4D surfaces (`IsClosedSurface4D S`) containing `p₀` satisfies:
      `∑ S ∈ ℱ, (u * Real.exp a) ^ S.card ≤
          (u * Real.exp a) ^ 6 * 400 ^ 5 / (1 - 400 * (u * Real.exp a))`. -/
theorem closed_surface_kp_sum_le (p₀ : Plaquette4D) {u a : ℝ}
    (hu : 0 ≤ u) (hsmall : 400 * (u * Real.exp a) < 1)
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom plaquetteNeighbors S p₀ ∧ IsClosedSurface4D S) :
    ∑ S ∈ ℱ, (u * Real.exp a) ^ S.card ≤
      (u * Real.exp a) ^ 6 * (400 : ℝ) ^ 5 / (1 - 400 * (u * Real.exp a)) := by
  have h := rooted_connected_geom_sum_le p₀ (m := 6) (by omega)
    (mul_nonneg hu (Real.exp_pos a).le) hsmall ℱ fun S hS => by
      have ⟨hconn, hclosed⟩ := hℱ S hS
      exact ⟨hconn, closed_surface_4d_card_ge_six ⟨p₀, hconn.1⟩ hclosed⟩
  simpa using h

/-- Elementary bound `Real.exp 1 < 3`, from Mathlib's `Real.exp_one_lt_d9`. -/
lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

/-- Explicit numerical closed-surface KP sum bound at `a = 1` for `0 ≤ u ≤ 1 / 2400`:
    `∑ S ∈ ℱ, (u * exp 1) ^ S.card ≤ 1 / 12800`. -/
theorem closed_surface_kp_sum_le_of_le_crit (p₀ : Plaquette4D) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2400)
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom plaquetteNeighbors S p₀ ∧ IsClosedSurface4D S) :
    ∑ S ∈ ℱ, (u * Real.exp 1) ^ S.card ≤ 1 / 12800 := by
  have hexp3 : Real.exp 1 < 3 := exp_one_lt_three
  have hr0 : 0 ≤ u * Real.exp 1 := mul_nonneg hu0 (Real.exp_pos 1).le
  have hr_le : u * Real.exp 1 ≤ 1 / 800 := by nlinarith
  have h400r : 400 * (u * Real.exp 1) ≤ 1 / 2 := by linarith
  have h400r_lt : 400 * (u * Real.exp 1) < 1 := by linarith
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - 400 * (u * Real.exp 1) := by linarith
  have hsum := closed_surface_kp_sum_le p₀ hu0 h400r_lt ℱ hℱ
  have hpow : (u * Real.exp 1) ^ 6 ≤ (1 / 800 : ℝ) ^ 6 :=
    pow_le_pow_left₀ hr0 hr_le 6
  have hnum : (u * Real.exp 1) ^ 6 * (400 : ℝ) ^ 5 ≤ (1 / 800 : ℝ) ^ 6 * (400 : ℝ) ^ 5 :=
    mul_le_mul_of_nonneg_right hpow (by positivity)
  have hdiv :
      (u * Real.exp 1) ^ 6 * (400 : ℝ) ^ 5 / (1 - 400 * (u * Real.exp 1)) ≤
        (1 / 800 : ℝ) ^ 6 * (400 : ℝ) ^ 5 / (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
    have hnum0 : 0 ≤ (u * Real.exp 1) ^ 6 * (400 : ℝ) ^ 5 := by positivity
    nlinarith
  have hval : (1 / 800 : ℝ) ^ 6 * (400 : ℝ) ^ 5 / (1 / 2 : ℝ) = 1 / 12800 := by norm_num
  linarith

/-- Surface-surface incompatibility on 4D plaquette clusters: two clusters are incompatible
    iff they contain a pair of incompatible plaquettes (equal or sharing a boundary link). -/
def surfaceIncompat (S₁ S₂ : Finset Plaquette4D) : Prop :=
  ∃ p ∈ S₁, ∃ q ∈ S₂, plaquetteIncompat p q

instance instDecidableRelSurfaceIncompat : DecidableRel surfaceIncompat := by
  intro S₁ S₂
  unfold surfaceIncompat
  infer_instance

lemma surfaceIncompat_symm (S₁ S₂ : Finset Plaquette4D) :
    surfaceIncompat S₁ S₂ → surfaceIncompat S₂ S₁ := by
  rintro ⟨p, hp, q, hq, hin⟩
  exact ⟨q, hq, p, hp, plaquetteIncompat_symm p q hin⟩

lemma surfaceIncompat_refl_of_nonempty {S : Finset Plaquette4D} (hne : S.Nonempty) :
    surfaceIncompat S S := by
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hp, p, hp, plaquetteIncompat_refl p⟩

/-- Reflexive closure of `surfaceIncompat` (agrees with `surfaceIncompat` on all nonempty
    surfaces, and is reflexive on every `Finset Plaquette4D` for `KoteckyPreissPolymerConvergence`). -/
def surfaceIncompatRefl (S₁ S₂ : Finset Plaquette4D) : Prop :=
  S₁ = S₂ ∨ surfaceIncompat S₁ S₂

instance instDecidableRelSurfaceIncompatRefl : DecidableRel surfaceIncompatRefl := by
  intro S₁ S₂
  unfold surfaceIncompatRefl
  infer_instance

lemma surfaceIncompatRefl_refl (S : Finset Plaquette4D) : surfaceIncompatRefl S S :=
  Or.inl rfl

lemma surfaceIncompatRefl_symm (S₁ S₂ : Finset Plaquette4D) :
    surfaceIncompatRefl S₁ S₂ → surfaceIncompatRefl S₂ S₁ := by
  rintro (rfl | h)
  · exact Or.inl rfl
  · exact Or.inr (surfaceIncompat_symm S₁ S₂ h)

/-- Subadditivity of sums of nonnegative functions over finite `biUnion`s. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        ∑ x ∈ t a ∪ s.biUnion t, f x ≤
          (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

/-- **Unconditional 4D Closed-Surface Polymer Kotecký–Preiss Theorem (`u ≤ 1 / 2400`):**
    On ANY finite set `Λ_surf` of nonempty connected `ℤ₂`-closed 4D surfaces with activities
    `|w_surf S| ≤ u ^ S.card` where `0 ≤ u ≤ 1 / 2400`, the Kotecký–Preiss condition
    `KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf` holds
    UNCONDITIONALLY (with ZERO assumed entropy constant `μ`), yielding:
      1. `KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf`,
      2. `0 < polymerZ surfaceIncompatRefl w_surf Λ_surf` (strict positivity / zero-freeness),
      3. `∀ S ∈ Λ_surf, |w_surf S * Z(Λ_surf \ N(S)) / Z(Λ_surf)| ≤ |w_surf S| * exp(|S|)`. -/
theorem closed_surface_polymer_kp_unconditional (Λ_surf : Finset (Finset Plaquette4D))
    {w_surf : Finset Plaquette4D → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2400)
    (hvalid : ∀ S ∈ Λ_surf, S.Nonempty ∧ IsConnectedSubgraph plaquetteNeighbors S ∧ IsClosedSurface4D S)
    (hw : ∀ S ∈ Λ_surf, |w_surf S| ≤ u ^ S.card) :
    KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf ∧
    0 < polymerZ surfaceIncompatRefl w_surf Λ_surf ∧
    ∀ S ∈ Λ_surf,
      |w_surf S *
          polymerZ surfaceIncompatRefl w_surf
            (Λ_surf \ incompatNbhd surfaceIncompatRefl Λ_surf S) /
          polymerZ surfaceIncompatRefl w_surf Λ_surf| ≤
        kpWeight w_surf (fun T => (T.card : ℝ)) S := by
  have hkp : KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf := by
    intro S₁ hS₁
    let N_S₁ := incompatNbhd surfaceIncompatRefl Λ_surf S₁
    -- For each `p ∈ S₁`, collect all `S₂ ∈ N_S₁` incompatible with `p`, then split over the 21 neighbors of `p`.
    have hcover : N_S₁ ⊆ S₁.biUnion (fun p =>
        (insert p (plaquetteNeighbors p)).biUnion (fun q => N_S₁.filter (fun S₂ => q ∈ S₂))) := by
      intro S₂ hS₂
      have ⟨hS₂Λ, hin⟩ := Finset.mem_filter.mp hS₂
      have hsurf : surfaceIncompat S₁ S₂ := by
        rcases hin with rfl | h
        · exact surfaceIncompat_refl_of_nonempty (hvalid S₁ hS₁).1
        · exact h
      rcases hsurf with ⟨p, hpS₁, q, hqS₂, hinpq⟩
      refine Finset.mem_biUnion.mpr ⟨p, hpS₁, Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩⟩
      · rw [Finset.mem_insert]
        rcases hinpq with rfl | hnb
        · exact Or.inl rfl
        · exact Or.inr hnb
      · exact Finset.mem_filter.mpr ⟨hS₂, hqS₂⟩
    have hterm_le : ∀ S₂ ∈ N_S₁,
        kpWeight w_surf (fun T => (T.card : ℝ)) S₂ ≤ (u * Real.exp 1) ^ S₂.card := by
      intro S₂ hS₂
      have hS₂Λ : S₂ ∈ Λ_surf := (Finset.mem_filter.mp hS₂).1
      unfold kpWeight
      calc
        |w_surf S₂| * Real.exp (S₂.card : ℝ)
            ≤ u ^ S₂.card * Real.exp (S₂.card : ℝ) :=
              mul_le_mul_of_nonneg_right (hw S₂ hS₂Λ) (Real.exp_pos _).le
        _ = (u * Real.exp 1) ^ S₂.card := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    have hper_q : ∀ p ∈ S₁, ∀ q ∈ insert p (plaquetteNeighbors p),
        ∑ S₂ ∈ N_S₁.filter (fun S₂ => q ∈ S₂), (u * Real.exp 1) ^ S₂.card ≤ 1 / 12800 := by
      intro p _ q _
      refine closed_surface_kp_sum_le_of_le_crit q hu0 hu _ fun S₂ hS₂ => ?_
      have ⟨hS₂N, hqS₂⟩ := Finset.mem_filter.mp hS₂
      have hS₂Λ : S₂ ∈ Λ_surf := (Finset.mem_filter.mp hS₂N).1
      have ⟨_, hconn, hclosed⟩ := hvalid S₂ hS₂Λ
      exact ⟨hconn.isConnectedFrom hqS₂, hclosed⟩
    have hper_p : ∀ p ∈ S₁,
        ∑ q ∈ insert p (plaquetteNeighbors p),
          ∑ S₂ ∈ N_S₁.filter (fun S₂ => q ∈ S₂), (u * Real.exp 1) ^ S₂.card ≤ 1 := by
      intro p hp
      have hp_not : p ∉ plaquetteNeighbors p := by
        rw [mem_plaquetteNeighbors_iff]
        intro h; exact h.1 rfl
      have hcard21 : (insert p (plaquetteNeighbors p)).card = 21 := by
        rw [Finset.card_insert_of_notMem hp_not, plaquette_neighbor_count_eq_twenty]
      calc
        ∑ q ∈ insert p (plaquetteNeighbors p),
            ∑ S₂ ∈ N_S₁.filter (fun S₂ => q ∈ S₂), (u * Real.exp 1) ^ S₂.card
            ≤ ∑ _q ∈ insert p (plaquetteNeighbors p), (1 / 12800 : ℝ) :=
              Finset.sum_le_sum fun q hq => hper_q p hp q hq
        _ = ((insert p (plaquetteNeighbors p)).card : ℝ) * (1 / 12800 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 21 * (1 / 12800 : ℝ) := by rw [hcard21]; norm_num
        _ ≤ 1 := by norm_num
    have hnonneg : ∀ S₂ : Finset Plaquette4D, 0 ≤ (u * Real.exp 1) ^ S₂.card := fun S₂ =>
      pow_nonneg (mul_nonneg hu0 (Real.exp_pos 1).le) _
    calc
      ∑ S₂ ∈ N_S₁, kpWeight w_surf (fun T => (T.card : ℝ)) S₂
          ≤ ∑ S₂ ∈ N_S₁, (u * Real.exp 1) ^ S₂.card := Finset.sum_le_sum hterm_le
      _ ≤ ∑ S₂ ∈ S₁.biUnion (fun p =>
              (insert p (plaquetteNeighbors p)).biUnion
                (fun q => N_S₁.filter (fun S₂ => q ∈ S₂))),
            (u * Real.exp 1) ^ S₂.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun S₂ _ _ => hnonneg S₂)
      _ ≤ ∑ p ∈ S₁, ∑ S₂ ∈ (insert p (plaquetteNeighbors p)).biUnion
              (fun q => N_S₁.filter (fun S₂ => q ∈ S₂)),
            (u * Real.exp 1) ^ S₂.card :=
            sum_biUnion_le_of_nonneg hnonneg
      _ ≤ ∑ p ∈ S₁, ∑ q ∈ insert p (plaquetteNeighbors p),
            ∑ S₂ ∈ N_S₁.filter (fun S₂ => q ∈ S₂), (u * Real.exp 1) ^ S₂.card := by
            refine Finset.sum_le_sum fun p _ =>
              sum_biUnion_le_of_nonneg hnonneg
      _ ≤ ∑ _p ∈ S₁, (1 : ℝ) := Finset.sum_le_sum hper_p
      _ = (S₁.card : ℝ) := by simp
  refine ⟨hkp, kp_partition_pos surfaceIncompatRefl_refl surfaceIncompatRefl_symm hkp, ?_⟩
  intro S hS
  exact kp_pinned_polymer_bound surfaceIncompatRefl_refl surfaceIncompatRefl_symm hkp hS

end Plaquette4DEntropy

-- ============================================================================
-- Section 3: Explicit `SU(2)` Threshold `β₀ = 1 / 600` & Unconditional Gap
-- ============================================================================

section UnconditionalSU2StrongCoupling

/-- Explicit rational strong-coupling threshold `β₀ = 1 / 600 > 0` derived unconditionally
    from `μ_4D = 400`, `u₁(β) ≤ β / 4`, `a = 1`, and `κ = Real.log 800`. -/
noncomputable def betaStrongCouplingThreshold : ℝ := 1 / 600

lemma betaStrongCouplingThreshold_pos : 0 < betaStrongCouplingThreshold := by
  unfold betaStrongCouplingThreshold; norm_num

/-- For `0 ≤ β ≤ 1 / 600`, the continuous `SU(2)` fundamental character ratio satisfies
    `0 ≤ u₁(β) ≤ 1 / 2400`. -/
theorem su2_char_ratio_le_crit_of_le_threshold {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaStrongCouplingThreshold) :
    0 ≤ s3Moment β 1 / s3Moment β 0 ∧ s3Moment β 1 / s3Moment β 0 ≤ 1 / 2400 := by
  have hb := su2_char_ratio_le_beta_div_four hβ0
  unfold betaStrongCouplingThreshold at hβ
  exact ⟨hb.1, by linarith [hb.2]⟩

/-- For `0 < β ≤ 1 / 600`, the strong-coupling smallness parameter with `a = 1`,
    `κ = Real.log 800` satisfies `(β / 4) * Real.exp (1 + Real.log 800) < 1`. -/
theorem su2_strong_coupling_small_param {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ betaStrongCouplingThreshold) :
    (β / 4) * Real.exp (1 + Real.log 800) < 1 := by
  unfold betaStrongCouplingThreshold at hβ
  have hexp_eq : Real.exp (1 + Real.log 800) = Real.exp 1 * 800 := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 800)]
  rw [hexp_eq]
  have hexp3 : Real.exp 1 < 3 := exp_one_lt_three
  nlinarith

/-- For `0 ≤ β ≤ 1 / 600`, the single-plaquette KP condition `21 * (β / 4) * exp 1 ≤ 1` holds. -/
theorem su2_strong_coupling_kp21_of_le_threshold {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaStrongCouplingThreshold) :
    21 * (β / 4) * Real.exp 1 ≤ 1 := by
  unfold betaStrongCouplingThreshold at hβ
  have hexp3 : Real.exp 1 < 3 := exp_one_lt_three
  nlinarith [Real.exp_pos 1]

/-- **Unconditional Entropy Sum Discharge for Rooted Connected 4D Clusters at `κ = Real.log 800`:**
    For ANY root plaquette `p₀` and ANY finite family `ℱ` of connected 4D plaquette clusters
    containing `p₀`:
      `∑ S ∈ ℱ, Real.exp (-(Real.log 800) * (S.card : ℝ)) ≤ 1 / 400`. -/
theorem rooted_connected_entropy_sum_discharge (p₀ : Plaquette4D)
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedFrom plaquetteNeighbors S p₀) :
    ∑ S ∈ ℱ, Real.exp (-(Real.log 800) * (S.card : ℝ)) ≤ 1 / 400 := by
  have hexp_term : ∀ S : Finset Plaquette4D,
      Real.exp (-(Real.log 800) * (S.card : ℝ)) = (1 / 800 : ℝ) ^ S.card := by
    intro S
    rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 800),
      one_div]
  simp_rw [hexp_term]
  have hsum := rooted_connected_geom_sum_le p₀ (m := 1) le_rfl
    (by norm_num : (0 : ℝ) ≤ 1 / 800) (by norm_num : (400 : ℝ) * (1 / 800) < 1)
    ℱ fun S hS => ⟨hℱ S hS, Finset.one_le_card.mpr ⟨p₀, (hℱ S hS).1⟩⟩
  have hval : (1 / 800 : ℝ) ^ 1 * (400 : ℝ) ^ (1 - 1) / (1 - 400 * (1 / 800 : ℝ)) = 1 / 400 := by
    norm_num
  linarith

/-- **Unconditional Entropy Sum Discharge for Link-Pinned Connected 4D Clusters at `κ = Real.log 800`:**
    For ANY link `ℓ₀` and ANY finite family `ℱ` of connected 4D plaquette clusters each
    containing at least one plaquette incident to `ℓ₀`:
      `∑ S ∈ ℱ, Real.exp (-(Real.log 800) * (S.card : ℝ)) ≤ 3 / 200`. -/
theorem link_pinned_connected_entropy_sum_discharge (ℓ₀ : Link4D)
    (ℱ : Finset (Finset Plaquette4D))
    (hℱ : ∀ S ∈ ℱ, IsConnectedSubgraph plaquetteNeighbors S ∧ ∃ p ∈ S, ℓ₀ ∈ plaquetteBoundary p) :
    ∑ S ∈ ℱ, Real.exp (-(Real.log 800) * (S.card : ℝ)) ≤ 3 / 200 := by
  have hsub : ℱ ⊆ (linkStar ℓ₀).biUnion (fun p => ℱ.filter (fun S => p ∈ S)) := by
    intro S hS
    obtain ⟨_, p, hpS, hℓp⟩ := hℱ S hS
    exact Finset.mem_biUnion.mpr ⟨p, (mem_linkStar_iff ℓ₀ p).mpr hℓp,
      Finset.mem_filter.mpr ⟨hS, hpS⟩⟩
  have hnonneg : ∀ S : Finset Plaquette4D, 0 ≤ Real.exp (-(Real.log 800) * (S.card : ℝ)) :=
    fun _ => (Real.exp_pos _).le
  calc
    ∑ S ∈ ℱ, Real.exp (-(Real.log 800) * (S.card : ℝ))
        ≤ ∑ S ∈ (linkStar ℓ₀).biUnion (fun p => ℱ.filter (fun S => p ∈ S)),
            Real.exp (-(Real.log 800) * (S.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => hnonneg S)
    _ ≤ ∑ p ∈ linkStar ℓ₀, ∑ S ∈ ℱ.filter (fun S => p ∈ S),
          Real.exp (-(Real.log 800) * (S.card : ℝ)) :=
          sum_biUnion_le_of_nonneg hnonneg
    _ ≤ ∑ _p ∈ linkStar ℓ₀, (1 / 400 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine rooted_connected_entropy_sum_discharge p _ fun S hS => ?_
          have ⟨hSℱ, hpS⟩ := Finset.mem_filter.mp hS
          exact (hℱ S hSℱ).1.isConnectedFrom hpS
    _ = ((linkStar ℓ₀).card : ℝ) * (1 / 400 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 3 / 200 := by
          rw [link_plaquette_degree_eq_six]
          norm_num

/-- **Unconditional 4D `SU(2)` Closed-Surface Polymer KP Convergence (`0 ≤ β ≤ 1 / 600`):**
    Combines `su2_char_ratio_le_beta_div_four` with `closed_surface_polymer_kp_unconditional`
    to discharge `KPCondition`, strict positivity `0 < polymerZ`, and `kp_pinned_polymer_bound`
    on any finite 4D closed-surface polymer system with ZERO assumed entropy constant `μ`. -/
theorem su2_closed_surface_polymer_kp_unconditional_4d (Λ_surf : Finset (Finset Plaquette4D))
    {w_surf : Finset Plaquette4D → ℝ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ betaStrongCouplingThreshold)
    (hvalid : ∀ S ∈ Λ_surf, S.Nonempty ∧ IsConnectedSubgraph plaquetteNeighbors S ∧ IsClosedSurface4D S)
    (hw : ∀ S ∈ Λ_surf, |w_surf S| ≤ (s3Moment β 1 / s3Moment β 0) ^ S.card) :
    KPCondition surfaceIncompatRefl w_surf (fun S => (S.card : ℝ)) Λ_surf ∧
    0 < polymerZ surfaceIncompatRefl w_surf Λ_surf ∧
    ∀ S ∈ Λ_surf,
      |w_surf S *
          polymerZ surfaceIncompatRefl w_surf
            (Λ_surf \ incompatNbhd surfaceIncompatRefl Λ_surf S) /
          polymerZ surfaceIncompatRefl w_surf Λ_surf| ≤
        kpWeight w_surf (fun T => (T.card : ℝ)) S := by
  have hu := su2_char_ratio_le_crit_of_le_threshold hβ0 hβ
  exact closed_surface_polymer_kp_unconditional Λ_surf hu.1 hu.2 hvalid hw

/-- **Unconditional-Entropy 4D `SU(2)` Strong-Coupling Area Law (`0 < β ≤ 1 / 600`):**
    Plugs our proved 4D lattice-animal entropy bound (`μ_4D = 400`, `κ = Real.log 800`,
    `C_ent = 1 / 400`) directly into `su2_strong_coupling_area_law_4d`, discharging BOTH
    the KP criterion `hkp21` and the surface-entropy sum hypothesis `hent` unconditionally
    for all `0 < β ≤ 1 / 600` and every finite lattice volume `Λ : Finset Plaquette4D`. -/
theorem su2_unconditional_strong_coupling_area_law_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ betaStrongCouplingThreshold)
    (hw : ∀ p ∈ Λ, |w p| ≤ β / 4)
    (p₀ : Plaquette4D)
    (Γ_span : Finset (Finset Plaquette4D)) (w_loop : Finset Plaquette4D → ℝ)
    {A_min : ℕ}
    (hconn : ∀ S ∈ Γ_span, IsConnectedFrom plaquetteNeighbors S p₀)
    (harea : ∀ S ∈ Γ_span, A_min ≤ S.card)
    (hw_loop : ∀ S ∈ Γ_span, |w_loop S| ≤ (s3Moment β 1 / s3Moment β 0) ^ S.card) :
    let σ := -Real.log ((β / 4) * Real.exp (1 + Real.log 800))
    0 < σ ∧
    |(∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S)) /
        polymerZ plaquetteIncompat w Λ| ≤
      (1 / 400 : ℝ) * Real.exp (-σ * (A_min : ℝ)) :=
  su2_strong_coupling_area_law_4d Λ
    (ρ := β / 4) (a := 1) (κ := Real.log 800) (C_ent := 1 / 400)
    (by linarith)
    hw
    (su2_strong_coupling_kp21_of_le_threshold hβ0.le hβ)
    hβ0
    (su2_strong_coupling_small_param hβ0 hβ)
    Γ_span w_loop
    harea
    hw_loop
    (rooted_connected_entropy_sum_discharge p₀ Γ_span hconn)

/-- **Unconditional-Entropy 4D `SU(2)` Link-Pinned Strong-Coupling Area Law (`0 < β ≤ 1 / 600`):**
    Same as `su2_unconditional_strong_coupling_area_law_4d`, with spanning surfaces pinned only
    to a fixed boundary link `ℓ₀` of the Wilson loop (prefactor `3 / 200`, using
    `link_plaquette_degree_eq_six`). -/
theorem su2_unconditional_link_pinned_area_law_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ betaStrongCouplingThreshold)
    (hw : ∀ p ∈ Λ, |w p| ≤ β / 4)
    (ℓ₀ : Link4D)
    (Γ_span : Finset (Finset Plaquette4D)) (w_loop : Finset Plaquette4D → ℝ)
    {A_min : ℕ}
    (hpin : ∀ S ∈ Γ_span, IsConnectedSubgraph plaquetteNeighbors S ∧ ∃ p ∈ S, ℓ₀ ∈ plaquetteBoundary p)
    (harea : ∀ S ∈ Γ_span, A_min ≤ S.card)
    (hw_loop : ∀ S ∈ Γ_span, |w_loop S| ≤ (s3Moment β 1 / s3Moment β 0) ^ S.card) :
    let σ := -Real.log ((β / 4) * Real.exp (1 + Real.log 800))
    0 < σ ∧
    |(∑ S ∈ Γ_span, w_loop S * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ S)) /
        polymerZ plaquetteIncompat w Λ| ≤
      (3 / 200 : ℝ) * Real.exp (-σ * (A_min : ℝ)) :=
  su2_strong_coupling_area_law_4d Λ
    (ρ := β / 4) (a := 1) (κ := Real.log 800) (C_ent := 3 / 200)
    (by linarith)
    hw
    (su2_strong_coupling_kp21_of_le_threshold hβ0.le hβ)
    hβ0
    (su2_strong_coupling_small_param hβ0 hβ)
    Γ_span w_loop
    harea
    hw_loop
    (link_pinned_connected_entropy_sum_discharge ℓ₀ Γ_span hpin)

/-- **Unconditional-Entropy 4D `SU(2)` Strong-Coupling Polymer-Ratio Decay (`0 < β ≤ 1 / 600`)**
    ("lattice mass gap" in the name = exponential decay in `plaqDist4D p₁ p₂` of the
    linking-cluster polymer ratio for the supplied activities `w`, `w_conn`; the
    Wilson-measure identification of these activities is not proved here):
    Plugs our proved 4D lattice-animal entropy bound (`μ_4D = 400`, `κ = Real.log 800`,
    `K = 1 / 400`) directly into `su2_strong_coupling_mass_gap_4d`, discharging BOTH
    the KP criterion `hkp21` and the connected-cluster entropy sum hypothesis `hent`
    unconditionally for all `0 < β ≤ 1 / 600` and every finite volume `Λ : Finset Plaquette4D`. -/
theorem su2_unconditional_strong_coupling_mass_gap_4d (Λ : Finset Plaquette4D)
    {w : Plaquette4D → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ : β ≤ betaStrongCouplingThreshold)
    (hw : ∀ p ∈ Λ, |w p| ≤ β / 4)
    (p₁ p₂ : Plaquette4D)
    (𝒞_link : Finset (Finset Plaquette4D)) (w_conn : Finset Plaquette4D → ℝ)
    (hconn : ∀ C ∈ 𝒞_link, IsConnectedSubgraph plaquetteNeighbors C)
    (hlink : ∀ C ∈ 𝒞_link, ∃ path, IsLinkingChain C p₁ p₂ path)
    (hw_conn : ∀ C ∈ 𝒞_link, |w_conn C| ≤ (s3Moment β 1 / s3Moment β 0) ^ C.card) :
    let m_lat := (-Real.log ((β / 4) * Real.exp (1 + Real.log 800))) / 2
    0 < m_lat ∧
    |(∑ C ∈ 𝒞_link, w_conn C * polymerZ plaquetteIncompat w (Λ \ surfaceIncompatNbhd Λ C)) /
        polymerZ plaquetteIncompat w Λ| ≤
      (1 / 400 : ℝ) * Real.exp (-m_lat * (plaqDist4D p₁ p₂ : ℝ)) := by
  have hroot : ∀ C ∈ 𝒞_link, IsConnectedFrom plaquetteNeighbors C p₁ := by
    intro C hC
    obtain ⟨path, _, hmem, hhead, _, _⟩ := hlink C hC
    have hp₁_path : p₁ ∈ path := List.mem_of_head? hhead
    exact (hconn C hC).isConnectedFrom (hmem p₁ hp₁_path)
  exact su2_strong_coupling_mass_gap_4d Λ
    (ρ := β / 4) (a := 1) (κ := Real.log 800) (K := 1 / 400)
    (by linarith)
    hw
    (su2_strong_coupling_kp21_of_le_threshold hβ0.le hβ)
    hβ0
    (su2_strong_coupling_small_param hβ0 hβ)
    p₁ p₂
    𝒞_link w_conn
    hlink
    hw_conn
    (rooted_connected_entropy_sum_discharge p₁ 𝒞_link hroot)

end UnconditionalSU2StrongCoupling

end MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap

-- Explicit axiom audit for all headline theorems (standard Lean axioms only):
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.exists_peelable_vertex
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.exists_spanning_walk
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.rooted_connected_finset_card_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.plaquette_rooted_connected_card_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.plaquette_link_pinned_connected_card_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.plaquette_incompat_pinned_connected_card_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.rooted_connected_geom_sum_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.closed_surface_kp_sum_le
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.closed_surface_polymer_kp_unconditional
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.su2_closed_surface_polymer_kp_unconditional_4d
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.su2_unconditional_strong_coupling_area_law_4d
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.su2_unconditional_link_pinned_area_law_4d
#print axioms MathIR.YM.Wilson4DSurfaceEntropyAndUnconditionalGap.su2_unconditional_strong_coupling_mass_gap_4d
