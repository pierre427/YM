import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union

/-!
# Link selection for Wilson path readouts

The marked positive plaquettes have axes 0 and 1 and base coordinates in
`{0,3,…,3*(L/3-1)}`. A straight positive link in a marked plaquette must
have a longitudinal base coordinate in that same stride-three grid.
-/

set_option autoImplicit false

namespace MathIR.YM.WilsonReadoutGeometry

/-- Sites in the truncated stride-three grid on an axis of a periodic torus. -/
def OnGrid (L x : ℕ) : Prop := x % 3 = 0 ∧ x < 3 * (L / 3)

instance (L x : ℕ) : Decidable (OnGrid L x) := by unfold OnGrid; infer_instance

/-- In forward cyclic order, two different grid positions cannot occur
less than three links apart. -/
theorem cyclic_separation {L start i j : ℕ} (hstart : start < L) (hi : i < j)
    (hj : j < L) (hclose : j < i + 3)
    (hgi : OnGrid L ((start + i) % L)) (hgj : OnGrid L ((start + j) % L)) : False := by
  unfold OnGrid at hgi hgj
  have pi : (start + i) % L = if start + i < L then start + i else start + i - L := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : L ≤ start + i), Nat.mod_eq_of_lt (by omega)]
  have pj : (start + j) % L = if start + j < L then start + j else start + j - L := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega : L ≤ start + j), Nat.mod_eq_of_lt (by omega)]
  rw [pi] at hgi
  rw [pj] at hgj
  split at hgi <;> split at hgj <;> omega

/-- Any cyclic segment of at most one turn hits at most `⌈ell/3⌉` positions
of the longitudinal grid, uniformly in its offset. -/
theorem grid_hits_card_le {L start ell : ℕ} (hstart : start < L) (hell : ell ≤ L) :
    ((Finset.range ell).filter (fun i => OnGrid L ((start + i) % L))).card ≤
      (ell + 2) / 3 := by
  rw [← Finset.card_range ((ell + 2) / 3)]
  apply Finset.card_le_card_of_injOn (fun i => i / 3)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i hi j hj heq
    change i / 3 = j / 3 at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (cyclic_separation hstart hij (by omega) (by omega) hi.2 hj.2).elim
    · rfl
    · exact (cyclic_separation hstart hji (by omega) (by omega) hj.2 hi.2).elim

/-- Positive edge bases of a plaquette in the 0–1 plane. Each pair gives the
unoriented physical link through its positive base and direction. -/
def PlaquetteLink (L : ℕ) (base x : Fin 3 → ℕ) (axis : Fin 3) : Prop :=
  (axis = 0 ∧ (x = base ∨ x = Function.update base 1 ((base 1 + 1) % L))) ∨
    (axis = 1 ∧ (x = base ∨ x = Function.update base 0 ((base 0 + 1) % L)))

theorem onGrid_of_marked_plaquette_link {L : ℕ} {base x : Fin 3 → ℕ} {axis : Fin 3}
    (hbase : ∀ d, OnGrid L (base d)) (hlink : PlaquetteLink L base x axis) :
    OnGrid L (x axis) := by
  rcases hlink with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hbase 0
  · simpa [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)] using hbase 0
  · exact hbase 1
  · simpa [Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide)] using hbase 1

/-- Bound for the whole union of marked plaquette supports on one path.
The hypothesis identifies the longitudinal coordinate of each counted link. -/
theorem marked_path_hits_card_le {L start ell : ℕ} (hstart : start < L) (hell : ell ≤ L)
    (axis : Fin 3) (site : ℕ → Fin 3 → ℕ)
    (hsite : ∀ i, site i axis = (start + i) % L)
    (hits : Finset ℕ) (hpath : hits ⊆ Finset.range ell)
    (hmarked : ∀ i ∈ hits, ∃ base, (∀ d, OnGrid L (base d)) ∧ PlaquetteLink L base (site i) axis) :
    hits.card ≤ (ell + 2) / 3 := by
  refine (Finset.card_le_card ?_).trans (grid_hits_card_le hstart hell)
  intro i hi
  obtain ⟨base, hbase, hlink⟩ := hmarked i hi
  exact Finset.mem_filter.mpr ⟨hpath hi, hsite i ▸ onGrid_of_marked_plaquette_link hbase hlink⟩

/-- A greedy selection loses at most the maximum closed-neighborhood
size. The neighbors may be defined by sharing a plaquette. -/
theorem select_separated {E : Type*} [DecidableEq E] (closed : E → Finset E) (K : ℕ)
    (hself : ∀ e, e ∈ closed e)
    (hsymm : ∀ e f, e ∈ closed f → f ∈ closed e)
    (hcard : ∀ e, (closed e).card ≤ K) (available : Finset E) :
    ∃ chosen ⊆ available, available.card ≤ K * chosen.card ∧
      ∀ e ∈ chosen, ∀ f ∈ chosen, e ≠ f → f ∉ closed e := by
  induction available using Finset.strongInductionOn with
  | _ available ih =>
    by_cases h : available.Nonempty
    · obtain ⟨e, he⟩ := h
      let rest := available \ closed e
      have hrest : rest ⊂ available := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        have hmem : e ∈ rest := heq.symm ▸ he
        exact (Finset.mem_sdiff.mp hmem).2 (hself e)
      obtain ⟨chosen, hsub, hsize, hsep⟩ := ih rest hrest
      have hen : e ∉ chosen := fun hm => (Finset.mem_sdiff.mp (hsub hm)).2 (hself e)
      refine ⟨insert e chosen, Finset.insert_subset he (hsub.trans Finset.sdiff_subset), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hen, Nat.mul_succ]
        have hcover := Finset.card_sdiff_add_card_inter available (closed e)
        have hin : (available ∩ closed e).card ≤ K :=
          (Finset.card_le_card Finset.inter_subset_right).trans (hcard e)
        change rest.card + (available ∩ closed e).card = available.card at hcover
        omega
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact (Finset.mem_sdiff.mp (hsub hv)).2
        · rcases Finset.mem_insert.mp hv with hve | hv
          · subst v
            exact fun hmem => (Finset.mem_sdiff.mp (hsub hu)).2 (hsymm _ _ hmem)
          · exact hsep u hu v hv huv
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp h
      subst available
      exact ⟨∅, by simp, by simp, by simp⟩

/-- The exposed data may include the pinned links and all preceding
paths. Only physical links traversed exactly once in the next path are
eligible for selection. Encode a reversed traversal by the same link in
the support list. -/
theorem select_ordered_path_links {E : Type*} [DecidableEq E]
    (closed : E → Finset E) (K : ℕ) (hself : ∀ e, e ∈ closed e)
    (hsymm : ∀ e f, e ∈ closed f → f ∈ closed e) (hcard : ∀ e, (closed e).card ≤ K)
    (pins : Finset E) (paths : ℕ → List E) (j : ℕ) :
    let earlier := pins ∪ (Finset.range j).biUnion (fun i => (paths i).toFinset)
    let traversedOnce := (paths j).toFinset.filter fun e => (paths j).count e = 1
    ∃ chosen ⊆ traversedOnce, Disjoint chosen earlier ∧
      (traversedOnce \ earlier).card ≤ K * chosen.card ∧
      ∀ e ∈ chosen, ∀ f ∈ chosen, e ≠ f → f ∉ closed e := by
  dsimp only
  let earlier := pins ∪ (Finset.range j).biUnion (fun i => (paths i).toFinset)
  let traversedOnce := (paths j).toFinset.filter fun e => (paths j).count e = 1
  obtain ⟨chosen, hsub, hsize, hsep⟩ :=
    select_separated closed K hself hsymm hcard (traversedOnce \ earlier)
  exact ⟨chosen, hsub.trans Finset.sdiff_subset,
    Finset.disjoint_left.mpr fun e he hf => (Finset.mem_sdiff.mp (hsub he)).2 hf, hsize, hsep⟩

/-- At most six incident plaquettes of at most four links each give a
closed conflict neighborhood of at most nineteen links. The two incidence
views must describe the same relation. -/
theorem select_ordered_wilson_links {E P : Type*} [DecidableEq E] [DecidableEq P]
    (incident : E → Finset P) (boundary : P → Finset E)
    (hincident : ∀ e p, p ∈ incident e ↔ e ∈ boundary p)
    (hsix : ∀ e, (incident e).card ≤ 6) (hfour : ∀ p, (boundary p).card ≤ 4)
    (pins : Finset E) (paths : ℕ → List E) (j : ℕ) :
    let earlier := pins ∪ (Finset.range j).biUnion (fun i => (paths i).toFinset)
    let traversedOnce := (paths j).toFinset.filter fun e => (paths j).count e = 1
    ∃ chosen ⊆ traversedOnce, Disjoint chosen earlier ∧
      (traversedOnce \ earlier).card ≤ 19 * chosen.card ∧
      ∀ e ∈ chosen, ∀ f ∈ chosen, e ≠ f → ∀ p, e ∈ boundary p → f ∉ boundary p := by
  let closed (e : E) := insert e ((incident e).biUnion fun p => (boundary p).erase e)
  have self (e : E) : e ∈ closed e := Finset.mem_insert_self _ _
  have symmetry (e f : E) (hef : e ∈ closed f) : f ∈ closed e := by
    rcases Finset.mem_insert.mp hef with heq | he
    · subst e
      exact self f
    · obtain ⟨p, hfp, hep⟩ := Finset.mem_biUnion.mp he
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp hep
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨p, (hincident e p).mpr he', Finset.mem_erase.mpr ⟨hne.symm, (hincident f p).mp hfp⟩⟩)
  have size (e : E) : (closed e).card ≤ 19 := by
    have perp (p : P) (hp : p ∈ incident e) : ((boundary p).erase e).card ≤ 3 := by
      rw [Finset.card_erase_of_mem ((hincident e p).mp hp)]
      have := hfour p
      omega
    have hcap : ((incident e).biUnion fun p => (boundary p).erase e).card ≤ 18 := by
      calc
        _ ≤ ∑ p ∈ incident e, ((boundary p).erase e).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ incident e, 3 := Finset.sum_le_sum perp
        _ = (incident e).card * 3 := by simp
        _ ≤ 18 := by have := hsix e; omega
    exact (Finset.card_insert_le e _).trans (by omega)
  obtain ⟨chosen, hsub, hdisj, hcount, hsep⟩ :=
    select_ordered_path_links closed 19 self symmetry size pins paths j
  refine ⟨chosen, hsub, hdisj, hcount, fun e he f hf hne p hep hfp => ?_⟩
  exact hsep e he f hf hne (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨p, (hincident e p).mpr hep, Finset.mem_erase.mpr ⟨hne.symm, hfp⟩⟩))

#print axioms cyclic_separation
#print axioms marked_path_hits_card_le
#print axioms select_ordered_path_links
#print axioms select_ordered_wilson_links

end MathIR.YM.WilsonReadoutGeometry
