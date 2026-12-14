/-
  MathIR/YM/SU2PeriodicKPInstantiationBridge.lean

  Unconditional Periodic & Cylinder 4D SU(2) Kotecký–Preiss Instantiation
  and Volume-Explicit Exponential `R`-Tail Bound (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Directly reuses:
  - `SU2MultiBlockChessboardLargeFieldPolymer.rootedGraphClusters_card_le` (generic
    graph cluster entropy bound `(D ^ 2) ^ (k - 1)` without reprising ℤ⁴ counting),
  - `SU2MultiPlaquetteHaarPolymer.abs_nonAbelianPolymerWeight_le` and
    `su2SpinSummedRho_le_linear`,
  - `ComplexKPCauchyTail.perWilsonZ_log_cauchy_tail_bound`.

  Proves:
  1. Exact finite link-star (`≤ 6` plaquettes per link) and irreflexive plaquette-neighbor
     (`≤ 20` neighbors per plaquette) bounds for any `SpatialSlice` with site-edge degree `≤ 6`
     and edge-plaquette degree `≤ 4`, instantiated unconditionally on `spatialTorus3D L`
     (`∀ L ≥ 1, ∀ R ≥ 1`) for BOTH `PerPlaq` and `CylPlaq`.
  2. Rooted connected cluster counting `≤ 400 ^ (k - 1)` on BOTH `PerPlaq` and `CylPlaq`
     via `rootedGraphClusters_card_le` (`D = 20`).
  3. Unconditional discharge of `ComplexKPCondition` on `PerPlaq S R` for every `1 ≤ r` and
     every `0 ≤ β ≤ perKPBeta0 r := 1 / (3200 * r * Real.exp 6)` (with `0 < perKPBeta0 r`),
     plus linear-in-volume bound `M ≤ (3 / 400) * Λ.card`.
  4. Unconditional volume-explicit exponential `R`-tail bound on `spatialTorus3D L × T_R`
     for every `L ≥ 1`, `R ≥ 1`, `1 < r`, `0 ≤ β ≤ perKPBeta0 r`:
       `|Real.log (Z_per / c₀^(6 L³ R)) - (∑ n ∈ Finset.range ((R - 2) + 1), c n).re|`
       `  ≤ ((9 / 200) * L³ * R) / (r ^ (R - 2) * (r - 1))`,
     and per-period `1 / R` bound `((9 / 200) * L³) / (r ^ (R - 2) * (r - 1))` uniform in `R`.

  Explicit scope boundary:
  - This module discharges `ComplexKPCondition` and proves the unconditional exponential
    `R`-tail bound on `PerPlaq (spatialTorus3D L) R` at strong coupling `0 ≤ β ≤ perKPBeta0 r`.
  - Identifying the finite-order Taylor coefficients `c n` (`n ≤ R - 2`) with the
    cylinder Taylor coefficients (via `SU2PeriodicUrsellFamilyLiftBridge`) and controlling
    intermediate/weak coupling `β` remain separate downstream steps.
-/
import MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymerBridge
import MathIR.YM.ComplexKPCauchyTailBridge

noncomputable section

namespace MathIR.YM.SU2PeriodicKPInstantiation

open scoped BigOperators
open Metric
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2MultiBlockChessboardLargeFieldPolymer
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicReverseClusterLift
open MathIR.YM.SU2PeriodicPolymerPartition
open MathIR.YM.ComplexKPCauchyTail

-- ============================================================================
-- Section 1: Finite Link-Stars and Irreflexive Plaquette Neighbor Sets
-- ============================================================================

/-- Spatial plaquettes of `S` containing spatial edge `e`. -/
def sliceEdgePlaqs (S : SpatialSlice) (e : S.Edge) : Finset S.Plaq :=
  Finset.univ.filter fun p => e = S.p0 p ∨ e = S.p1 p ∨ e = S.p2 p ∨ e = S.p3 p

/-- Spatial edges of `S` incident to site `v`. -/
def sliceSiteEdges (S : SpatialSlice) (v : S.Site) : Finset S.Edge :=
  Finset.univ.filter fun e => S.src e = v ∨ S.dst e = v

/-- Finite link-star on `PerPlaq S R`: all periodic plaquettes whose boundary contains `ℓ`. -/
def perLinkStar (S : SpatialSlice) (R : ℕ) [NeZero R] : PerLink S R → Finset (PerPlaq S R)
  | .spatial t e =>
      ((sliceEdgePlaqs S e).image (PerPlaq.spatial t)) ∪
        ({PerPlaq.temporal t e, PerPlaq.temporal (t - 1) e} : Finset (PerPlaq S R))
  | .temporal t v =>
      (sliceSiteEdges S v).image (PerPlaq.temporal t)

lemma mem_perLinkStar_iff (S : SpatialSlice) (R : ℕ) [NeZero R]
    (ℓ : PerLink S R) (p : PerPlaq S R) :
    p ∈ perLinkStar S R ℓ ↔ ℓ ∈ perPlaqLinks S R p := by
  cases ℓ with
  | spatial t e =>
    cases p with
    | spatial t' q =>
      simp only [perLinkStar, sliceEdgePlaqs, perPlaqLinks, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false]
      constructor
      · rintro ⟨q', hq', h⟩
        injection h with ht hq; subst ht; subst hq
        rcases hq' with h | h | h | h <;> simp [h]
      · rintro (h | h | h | h) <;> injection h with ht he <;> subst ht
        · exact ⟨q, Or.inl he, rfl⟩
        · exact ⟨q, Or.inr (Or.inl he), rfl⟩
        · exact ⟨q, Or.inr (Or.inr (Or.inl he)), rfl⟩
        · exact ⟨q, Or.inr (Or.inr (Or.inr he)), rfl⟩
    | temporal t' e' =>
      simp only [perLinkStar, perPlaqLinks, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        PerPlaq.temporal.injEq, PerLink.spatial.injEq]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩)
        · cases h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by rw [h, sub_add_cancel], rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨by rw [h, add_sub_cancel_right], rfl⟩)
  | temporal t v =>
    cases p with
    | spatial t' q =>
      simp [perLinkStar, perPlaqLinks]
    | temporal t' e' =>
      simp only [perLinkStar, sliceSiteEdges, perPlaqLinks, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or]
      constructor
      · rintro ⟨e, he, h⟩
        injection h with ht heq; subst ht; subst heq
        rcases he with hsrc | hdst
        · right; rw [hsrc]
        · left; rw [hdst]
      · rintro (h | h) <;> injection h with ht hv <;> subst ht
        · exact ⟨e', Or.inr hv.symm, rfl⟩
        · exact ⟨e', Or.inl hv.symm, rfl⟩

lemma perLinkStar_card_le_six {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (ℓ : PerLink S R) :
    (perLinkStar S R ℓ).card ≤ 6 := by
  cases ℓ with
  | spatial t e =>
    dsimp only [perLinkStar]
    have h1 := Finset.card_union_le
      ((sliceEdgePlaqs S e).image (PerPlaq.spatial t))
      ({PerPlaq.temporal t e, PerPlaq.temporal (t - 1) e} : Finset (PerPlaq S R))
    have h2 : ((sliceEdgePlaqs S e).image (PerPlaq.spatial t)).card ≤ 4 :=
      le_trans Finset.card_image_le (hedge e)
    have h3 : ({PerPlaq.temporal t e, PerPlaq.temporal (t - 1) e} : Finset (PerPlaq S R)).card ≤ 2 :=
      Finset.card_le_two
    omega
  | temporal t v =>
    dsimp only [perLinkStar]
    exact le_trans Finset.card_image_le (hsite v)

/-- Finite link-star on `CylPlaq S`: all cylinder plaquettes whose boundary contains `ℓ`. -/
def cylLinkStar (S : SpatialSlice) : CylLink S → Finset (CylPlaq S)
  | .spatial t e =>
      ((sliceEdgePlaqs S e).image (CylPlaq.spatial t)) ∪
        ({CylPlaq.temporal t e, CylPlaq.temporal (t - 1) e} : Finset (CylPlaq S))
  | .temporal t v =>
      (sliceSiteEdges S v).image (CylPlaq.temporal t)

lemma mem_cylLinkStar_iff (S : SpatialSlice) (ℓ : CylLink S) (p : CylPlaq S) :
    p ∈ cylLinkStar S ℓ ↔ ℓ ∈ cylPlaqLinks S p := by
  cases ℓ with
  | spatial t e =>
    cases p with
    | spatial t' q =>
      simp only [cylLinkStar, sliceEdgePlaqs, cylPlaqLinks, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_false]
      constructor
      · rintro ⟨q', hq', h⟩
        injection h with ht hq; subst ht; subst hq
        rcases hq' with h | h | h | h <;> simp [h]
      · rintro (h | h | h | h) <;> injection h with ht he <;> subst ht
        · exact ⟨q, Or.inl he, rfl⟩
        · exact ⟨q, Or.inr (Or.inl he), rfl⟩
        · exact ⟨q, Or.inr (Or.inr (Or.inl he)), rfl⟩
        · exact ⟨q, Or.inr (Or.inr (Or.inr he)), rfl⟩
    | temporal t' e' =>
      simp only [cylLinkStar, cylPlaqLinks, Finset.mem_union, Finset.mem_image,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or, or_false,
        CylPlaq.temporal.injEq, CylLink.spatial.injEq]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩)
        · cases h
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨by rw [h, sub_add_cancel], rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨by rw [h, add_sub_cancel_right], rfl⟩)
  | temporal t v =>
    cases p with
    | spatial t' q =>
      simp [cylLinkStar, cylPlaqLinks]
    | temporal t' e' =>
      simp only [cylLinkStar, sliceSiteEdges, cylPlaqLinks, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or]
      constructor
      · rintro ⟨e, he, h⟩
        injection h with ht heq; subst ht; subst heq
        rcases he with hsrc | hdst
        · right; rw [hsrc]
        · left; rw [hdst]
      · rintro (h | h) <;> injection h with ht hv <;> subst ht
        · exact ⟨e', Or.inr hv.symm, rfl⟩
        · exact ⟨e', Or.inl hv.symm, rfl⟩

lemma cylLinkStar_card_le_six {S : SpatialSlice}
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (ℓ : CylLink S) :
    (cylLinkStar S ℓ).card ≤ 6 := by
  cases ℓ with
  | spatial t e =>
    dsimp only [cylLinkStar]
    have h1 := Finset.card_union_le
      ((sliceEdgePlaqs S e).image (CylPlaq.spatial t))
      ({CylPlaq.temporal t e, CylPlaq.temporal (t - 1) e} : Finset (CylPlaq S))
    have h2 : ((sliceEdgePlaqs S e).image (CylPlaq.spatial t)).card ≤ 4 :=
      le_trans Finset.card_image_le (hedge e)
    have h3 : ({CylPlaq.temporal t e, CylPlaq.temporal (t - 1) e} : Finset (CylPlaq S)).card ≤ 2 :=
      Finset.card_le_two
    omega
  | temporal t v =>
    dsimp only [cylLinkStar]
    exact le_trans Finset.card_image_le (hsite v)

/-- Irreflexive link-sharing neighbor set of a periodic plaquette `p : PerPlaq S R`. -/
def perPlaqNbrs (S : SpatialSlice) (R : ℕ) [NeZero R] (p : PerPlaq S R) : Finset (PerPlaq S R) :=
  ((perPlaqLinks S R p).biUnion (perLinkStar S R)).erase p

/-- Irreflexive link-sharing neighbor set of a cylinder plaquette `p : CylPlaq S`. -/
def cylPlaqNbrs (S : SpatialSlice) (p : CylPlaq S) : Finset (CylPlaq S) :=
  ((cylPlaqLinks S p).biUnion (cylLinkStar S)).erase p

lemma mem_perPlaqNbrs_iff (S : SpatialSlice) (R : ℕ) [NeZero R] (p q : PerPlaq S R) :
    q ∈ perPlaqNbrs S R p ↔ q ≠ p ∧ PerPlaqAdj S R p q := by
  simp only [perPlaqNbrs, PerPlaqAdj, Finset.mem_erase, Finset.mem_biUnion,
    mem_perLinkStar_iff, Finset.not_disjoint_iff]

lemma perPlaqNbrs_symm (S : SpatialSlice) (R : ℕ) [NeZero R] (p q : PerPlaq S R)
    (h : q ∈ perPlaqNbrs S R p) : p ∈ perPlaqNbrs S R q := by
  rw [mem_perPlaqNbrs_iff] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

lemma perPlaqNbrs_irrefl (S : SpatialSlice) (R : ℕ) [NeZero R] (p : PerPlaq S R) :
    p ∉ perPlaqNbrs S R p :=
  Finset.notMem_erase p _

lemma perPlaqLinks_card_le_four (S : SpatialSlice) (R : ℕ) [NeZero R] (p : PerPlaq S R) :
    (perPlaqLinks S R p).card ≤ 4 := by
  cases p <;> unfold perPlaqLinks <;>
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)

lemma perPlaqNbrs_card_le_twenty {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (p : PerPlaq S R) :
    (perPlaqNbrs S R p).card ≤ 20 := by
  have hsub : perPlaqNbrs S R p ⊆
      (perPlaqLinks S R p).biUnion (fun ℓ => (perLinkStar S R ℓ).erase p) := by
    intro q hq
    simp only [perPlaqNbrs, Finset.mem_erase, Finset.mem_biUnion] at hq ⊢
    rcases hq with ⟨hne, ℓ, hℓ, hqℓ⟩
    exact ⟨ℓ, hℓ, hne, hqℓ⟩
  calc
    (perPlaqNbrs S R p).card
      ≤ ((perPlaqLinks S R p).biUnion (fun ℓ => (perLinkStar S R ℓ).erase p)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ perPlaqLinks S R p, ((perLinkStar S R ℓ).erase p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ perPlaqLinks S R p, 5 := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hp_mem : p ∈ perLinkStar S R ℓ := (mem_perLinkStar_iff S R ℓ p).mpr hℓ
        have h6 := perLinkStar_card_le_six hsite hedge ℓ
        rw [Finset.card_erase_of_mem hp_mem]
        omega
    _ = (perPlaqLinks S R p).card * 5 := by simp
    _ ≤ 4 * 5 := Nat.mul_le_mul_right 5 (perPlaqLinks_card_le_four S R p)
    _ = 20 := by norm_num

lemma mem_cylPlaqNbrs_iff (S : SpatialSlice) (p q : CylPlaq S) :
    q ∈ cylPlaqNbrs S p ↔ q ≠ p ∧ ¬ Disjoint (cylPlaqLinks S p) (cylPlaqLinks S q) := by
  simp only [cylPlaqNbrs, Finset.mem_erase, Finset.mem_biUnion,
    mem_cylLinkStar_iff, Finset.not_disjoint_iff]

lemma cylPlaqNbrs_symm (S : SpatialSlice) (p q : CylPlaq S)
    (h : q ∈ cylPlaqNbrs S p) : p ∈ cylPlaqNbrs S q := by
  rw [mem_cylPlaqNbrs_iff] at h ⊢
  exact ⟨h.1.symm, fun hd => h.2 hd.symm⟩

lemma cylPlaqNbrs_irrefl (S : SpatialSlice) (p : CylPlaq S) :
    p ∉ cylPlaqNbrs S p :=
  Finset.notMem_erase p _

lemma cylPlaqLinks_card_le_four (S : SpatialSlice) (p : CylPlaq S) :
    (cylPlaqLinks S p).card ≤ 4 := by
  cases p <;> unfold cylPlaqLinks <;>
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)

lemma cylPlaqNbrs_card_le_twenty {S : SpatialSlice}
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (p : CylPlaq S) :
    (cylPlaqNbrs S p).card ≤ 20 := by
  have hsub : cylPlaqNbrs S p ⊆
      (cylPlaqLinks S p).biUnion (fun ℓ => (cylLinkStar S ℓ).erase p) := by
    intro q hq
    simp only [cylPlaqNbrs, Finset.mem_erase, Finset.mem_biUnion] at hq ⊢
    rcases hq with ⟨hne, ℓ, hℓ, hqℓ⟩
    exact ⟨ℓ, hℓ, hne, hqℓ⟩
  calc
    (cylPlaqNbrs S p).card
      ≤ ((cylPlaqLinks S p).biUnion (fun ℓ => (cylLinkStar S ℓ).erase p)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ cylPlaqLinks S p, ((cylLinkStar S ℓ).erase p).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ cylPlaqLinks S p, 5 := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hp_mem : p ∈ cylLinkStar S ℓ := (mem_cylLinkStar_iff S ℓ p).mpr hℓ
        have h6 := cylLinkStar_card_le_six hsite hedge ℓ
        rw [Finset.card_erase_of_mem hp_mem]
        omega
    _ = (cylPlaqLinks S p).card * 5 := by simp
    _ ≤ 4 * 5 := Nat.mul_le_mul_right 5 (cylPlaqLinks_card_le_four S p)
    _ = 20 := by norm_num

-- ============================================================================
-- Section 2: Unconditional Degree Bounds on `spatialTorus3D L`
-- ============================================================================

/-- Every site of `spatialTorus3D L` (`L ≥ 1`) is incident to at most `6` spatial edges. -/
theorem spatialTorus3D_site_deg_le_six (L : ℕ) [NeZero L]
    (v : (spatialTorus3D L).Site) :
    (sliceSiteEdges (spatialTorus3D L) v).card ≤ 6 := by
  rcases v with ⟨x, y, z⟩
  let S6 : List ((spatialTorus3D L).Edge) :=
    [((x, y, z), (0 : Fin 3)), ((x, y, z), (1 : Fin 3)), ((x, y, z), (2 : Fin 3)),
     ((x - 1, y, z), (0 : Fin 3)), ((x, y - 1, z), (1 : Fin 3)), ((x, y, z - 1), (2 : Fin 3))]
  have hsub : sliceSiteEdges (spatialTorus3D L) (x, y, z) ⊆ S6.toFinset := by
    rintro ⟨⟨a, b, c⟩, d⟩ he
    simp only [sliceSiteEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [List.mem_toFinset]
    fin_cases d <;> simp only [spatialTorus3D, Prod.mk.injEq] at he
    · rcases he with ⟨rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩
      · simp [S6]
      · have : a = x - 1 := eq_sub_of_add_eq hx; subst this; simp [S6]
    · rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hy, rfl⟩
      · simp [S6]
      · have : b = y - 1 := eq_sub_of_add_eq hy; subst this; simp [S6]
    · rcases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hz⟩
      · simp [S6]
      · have : c = z - 1 := eq_sub_of_add_eq hz; subst this; simp [S6]
  exact le_trans (Finset.card_le_card hsub) (le_trans S6.toFinset_card_le (by simp [S6]))

/-- Every spatial edge of `spatialTorus3D L` (`L ≥ 1`) lies in at most `4` spatial plaquettes. -/
theorem spatialTorus3D_edge_plaq_deg_le_four (L : ℕ) [NeZero L]
    (e : (spatialTorus3D L).Edge) :
    (sliceEdgePlaqs (spatialTorus3D L) e).card ≤ 4 := by
  rcases e with ⟨⟨x, y, z⟩, d⟩
  fin_cases d
  · let P4 : List ((spatialTorus3D L).Plaq) :=
      [((x, y, z), (0 : Fin 3)), ((x, y - 1, z), (0 : Fin 3)),
       ((x, y, z - 1), (2 : Fin 3)), ((x, y, z), (2 : Fin 3))]
    have hsub : sliceEdgePlaqs (spatialTorus3D L) ((x, y, z), (0 : Fin 3)) ⊆ P4.toFinset := by
      rintro ⟨⟨a, b, c⟩, dp⟩ hp
      simp only [sliceEdgePlaqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [List.mem_toFinset]
      fin_cases dp <;> simp only [spatialTorus3D, Prod.mk.injEq] at hp
      · rcases hp with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨rfl, hy, rfl⟩, _⟩ | ⟨_, hne⟩
        · simp [P4]
        · exact absurd hne (by decide)
        · have : b = y - 1 := eq_sub_of_add_eq hy.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
      · rcases hp with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact absurd hne (by decide)
      · rcases hp with ⟨_, hne⟩ | ⟨⟨rfl, rfl, hz⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩
        · exact absurd hne (by decide)
        · have : c = z - 1 := eq_sub_of_add_eq hz.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
        · simp [P4]
    exact le_trans (Finset.card_le_card hsub) (le_trans P4.toFinset_card_le (by simp [P4]))
  · let P4 : List ((spatialTorus3D L).Plaq) :=
      [((x, y, z), (1 : Fin 3)), ((x - 1, y, z), (0 : Fin 3)),
       ((x, y, z - 1), (1 : Fin 3)), ((x, y, z), (0 : Fin 3))]
    have hsub : sliceEdgePlaqs (spatialTorus3D L) ((x, y, z), (1 : Fin 3)) ⊆ P4.toFinset := by
      rintro ⟨⟨a, b, c⟩, dp⟩ hp
      simp only [sliceEdgePlaqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [List.mem_toFinset]
      fin_cases dp <;> simp only [spatialTorus3D, Prod.mk.injEq] at hp
      · rcases hp with ⟨_, hne⟩ | ⟨⟨hx, rfl, rfl⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩
        · exact absurd hne (by decide)
        · have : a = x - 1 := eq_sub_of_add_eq hx.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
        · simp [P4]
      · rcases hp with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨rfl, rfl, hz⟩, _⟩ | ⟨_, hne⟩
        · simp [P4]
        · exact absurd hne (by decide)
        · have : c = z - 1 := eq_sub_of_add_eq hz.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
      · rcases hp with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact absurd hne (by decide)
    exact le_trans (Finset.card_le_card hsub) (le_trans P4.toFinset_card_le (by simp [P4]))
  · let P4 : List ((spatialTorus3D L).Plaq) :=
      [((x, y, z), (2 : Fin 3)), ((x, y - 1, z), (1 : Fin 3)),
       ((x - 1, y, z), (2 : Fin 3)), ((x, y, z), (1 : Fin 3))]
    have hsub : sliceEdgePlaqs (spatialTorus3D L) ((x, y, z), (2 : Fin 3)) ⊆ P4.toFinset := by
      rintro ⟨⟨a, b, c⟩, dp⟩ hp
      simp only [sliceEdgePlaqs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [List.mem_toFinset]
      fin_cases dp <;> simp only [spatialTorus3D, Prod.mk.injEq] at hp
      · rcases hp with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact absurd hne (by decide)
      · rcases hp with ⟨_, hne⟩ | ⟨⟨rfl, hy, rfl⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩
        · exact absurd hne (by decide)
        · have : b = y - 1 := eq_sub_of_add_eq hy.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
        · simp [P4]
      · rcases hp with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨_, hne⟩ | ⟨⟨hx, rfl, rfl⟩, _⟩ | ⟨_, hne⟩
        · simp [P4]
        · exact absurd hne (by decide)
        · have : a = x - 1 := eq_sub_of_add_eq hx.symm; subst this; simp [P4]
        · exact absurd hne (by decide)
    exact le_trans (Finset.card_le_card hsub) (le_trans P4.toFinset_card_le (by simp [P4]))

-- ============================================================================
-- Section 3: Rooted Connected Cluster Counting via `rootedGraphClusters_card_le`
-- ============================================================================

/-- Converting a `PerPathIn` walk to an irreflexive `IsGraphPathIn (perPlaqNbrs S R)` walk. -/
lemma perPathIn_to_isGraphPathIn {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} {u v : PerPlaq S R} {L : List (PerPlaq S R)}
    (h : PerPathIn S R Γ u v L) :
    ∃ L', IsGraphPathIn (perPlaqNbrs S R) Γ u v L' := by
  induction L generalizing u with
  | nil =>
    rcases h with ⟨hu, rfl⟩
    exact ⟨[], hu, rfl⟩
  | cons w rest ih =>
    rcases h with ⟨hu, hw, hadj, hrest⟩
    rcases ih hrest with ⟨L', hL'⟩
    by_cases hwu : w = u
    · subst hwu; exact ⟨L', hL'⟩
    · exact ⟨w :: L', hu, hw, (mem_perPlaqNbrs_iff S R u w).mpr ⟨hwu, hadj⟩, hL'⟩

/-- `PerLinkConnected S R Γ` implies `IsGraphConnected (perPlaqNbrs S R) Γ`. -/
lemma perLinkConnected_imp_isGraphConnected {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ) :
    IsGraphConnected (perPlaqNbrs S R) Γ := by
  intro u hu v hv
  have hmem := perLinkConnected_mem_perLinkComponent hconn hu hv
  simp only [perLinkComponent, Finset.mem_filter] at hmem
  rcases hmem with ⟨_, L, hL⟩
  exact perPathIn_to_isGraphPathIn hL

/-- `CylLinkConnected S Γ` implies `IsGraphConnected (cylPlaqNbrs S) Γ`. -/
lemma cylLinkConnected_imp_isGraphConnected {S : SpatialSlice}
    {Γ : Finset (CylPlaq S)} (hconn : CylLinkConnected S Γ) :
    IsGraphConnected (cylPlaqNbrs S) Γ := by
  classical
  intro u hu v hv
  -- Reachable component of `u` inside `Γ` under `cylPlaqNbrs S`
  let C : Finset (CylPlaq S) := Γ.filter fun q => ∃ L, IsGraphPathIn (cylPlaqNbrs S) Γ u q L
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu, [], hu, rfl⟩
  by_contra hnot
  have hvC : v ∉ C := fun hm => hnot (Finset.mem_filter.mp hm).2
  have hshare := hconn C (Finset.filter_subset _ _) ⟨u, huC⟩ ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvC⟩⟩
  rw [Finset.not_disjoint_iff] at hshare
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  rcases Finset.mem_biUnion.mp hℓA with ⟨a, haC, hℓa⟩
  rcases Finset.mem_biUnion.mp hℓB with ⟨b, hbB, hℓb⟩
  rcases Finset.mem_sdiff.mp hbB with ⟨hbΓ, hbNotC⟩
  rcases Finset.mem_filter.mp haC with ⟨haΓ, La, hLa⟩
  have hab : b ≠ a := fun heq => hbNotC (heq ▸ haC)
  have hnbr : b ∈ cylPlaqNbrs S a :=
    (mem_cylPlaqNbrs_iff S a b).mpr ⟨hab, Finset.not_disjoint_iff.mpr ⟨ℓ, hℓa, hℓb⟩⟩
  exact hbNotC (Finset.mem_filter.mpr ⟨hbΓ, La ++ [b], hLa.append ⟨haΓ, hbΓ, hnbr, hbΓ, rfl⟩⟩)

/-- **Rooted Periodic Cluster Entropy Bound (`≤ 400 ^ (k - 1)`):**
Directly reuses `SU2MultiBlockChessboardLargeFieldPolymer.rootedGraphClusters_card_le` (`D = 20`). -/
theorem per_rooted_clusters_card_le {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) (p₀ : PerPlaq S R) {k : ℕ} (hk : 1 ≤ k) :
    ((perPolymers S R Λ).filter fun Γ => p₀ ∈ Γ ∧ Γ.card = k).card ≤ 400 ^ (k - 1) := by
  classical
  have hsub : ((perPolymers S R Λ).filter fun Γ => p₀ ∈ Γ ∧ Γ.card = k) ⊆
      rootedGraphClusters (perPlaqNbrs S R) 20 p₀ k := by
    intro Γ hΓ
    simp only [Finset.mem_filter] at hΓ
    rcases hΓ with ⟨hΓpoly, hp₀, hcard⟩
    rw [mem_rootedGraphClusters_iff (perPlaqNbrs_symm S R) (perPlaqNbrs_irrefl S R)
      (perPlaqNbrs_card_le_twenty hsite hedge) hk]
    exact ⟨perLinkConnected_imp_isGraphConnected ((mem_perPolymers_iff S R Λ Γ).mp hΓpoly).2.1,
      hp₀, hcard⟩
  have hle := rootedGraphClusters_card_le (perPlaqNbrs S R) 20 p₀ k
  have h400 : 20 ^ 2 = 400 := by norm_num
  rw [h400] at hle
  exact le_trans (Finset.card_le_card hsub) hle

/-- **Rooted Cylinder Cluster Entropy Bound (`≤ 400 ^ (k - 1)`):**
Directly reuses `SU2MultiBlockChessboardLargeFieldPolymer.rootedGraphClusters_card_le` (`D = 20`). -/
theorem cyl_rooted_clusters_card_le {S : SpatialSlice}
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (CylPlaq S)) (p₀ : CylPlaq S) {k : ℕ} (hk : 1 ≤ k)
    [DecidablePred fun Γ : Finset (CylPlaq S) => CylLinkConnected S Γ ∧ p₀ ∈ Γ ∧ Γ.card = k] :
    ((Λ.powerset.filter fun Γ => CylLinkConnected S Γ ∧ p₀ ∈ Γ ∧ Γ.card = k)).card ≤
      400 ^ (k - 1) := by
  classical
  have hsub : (Λ.powerset.filter fun Γ => CylLinkConnected S Γ ∧ p₀ ∈ Γ ∧ Γ.card = k) ⊆
      rootedGraphClusters (cylPlaqNbrs S) 20 p₀ k := by
    intro Γ hΓ
    simp only [Finset.mem_filter] at hΓ
    rcases hΓ with ⟨_, hconn, hp₀, hcard⟩
    rw [mem_rootedGraphClusters_iff (cylPlaqNbrs_symm S) (cylPlaqNbrs_irrefl S)
      (cylPlaqNbrs_card_le_twenty hsite hedge) hk]
    exact ⟨cylLinkConnected_imp_isGraphConnected hconn, hp₀, hcard⟩
  have hle := rootedGraphClusters_card_le (cylPlaqNbrs S) 20 p₀ k
  have h400 : 20 ^ 2 = 400 := by norm_num
  rw [h400] at hle
  exact le_trans (Finset.card_le_card hsub) hle

-- ============================================================================
-- Section 4: Unconditional Periodic Complex KP & Exponential `R`-Tail Bound
-- ============================================================================

/-- Explicit strong-coupling threshold `β₀(r) = 1 / (3200 * r * exp 6)` for radius `r ≥ 1`. -/
def perKPBeta0 (r : ℝ) : ℝ := 1 / (3200 * r * Real.exp 6)

theorem perKPBeta0_pos {r : ℝ} (hr : 0 < r) : 0 < perKPBeta0 r := by
  unfold perKPBeta0
  positivity

lemma perKPBeta0_le_one {r : ℝ} (hr : 1 ≤ r) : perKPBeta0 r ≤ 1 := by
  unfold perKPBeta0
  have he : (1 : ℝ) ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  have hden : (1 : ℝ) ≤ 3200 * r * Real.exp 6 := by nlinarith
  exact div_le_one_of_le₀ hden (by positivity)

lemma four_hundred_mul_r_rho_exp_le_half {r β : ℝ} (hr : 1 ≤ r)
    (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    400 * r * su2SpinSummedRho β * Real.exp 1 ≤ 1 / 2 := by
  have hβ1 : β ≤ 1 := le_trans hβle (perKPBeta0_le_one hr)
  have hrho : su2SpinSummedRho β ≤ 4 * β * Real.exp (5 * β) := su2SpinSummedRho_le_linear hβ0
  have hexp : Real.exp (5 * β) * Real.exp 1 ≤ Real.exp 6 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  calc
    400 * r * su2SpinSummedRho β * Real.exp 1
      ≤ 400 * r * (4 * β * Real.exp (5 * β)) * Real.exp 1 := by
        have h1 := mul_le_mul_of_nonneg_left hrho (by positivity : 0 ≤ 400 * r)
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
    _ = 1600 * r * β * (Real.exp (5 * β) * Real.exp 1) := by ring
    _ ≤ 1600 * r * β * Real.exp 6 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ 1600 * r * perKPBeta0 r * Real.exp 6 := by
        have h1 := mul_le_mul_of_nonneg_left hβle (by positivity : 0 ≤ 1600 * r)
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos 6).le
    _ = 1 / 2 := by
        unfold perKPBeta0
        field_simp [hr0.ne', (Real.exp_pos 6).ne']
        norm_num

/-- Activity upper bound on `PerPlaq S R` reusing `abs_nonAbelianPolymerWeight_le`. -/
lemma abs_perPolymerWeight_le (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ) (Γ : Finset (PerPlaq S R)) :
    |perPolymerWeight S R β Γ| ≤ (su2SpinSummedRho β) ^ Γ.card := by
  classical
  unfold perPolymerWeight
  have hcard : (Γ.image (perPlaqToPlaq S R)).card = Γ.card :=
    Finset.card_image_of_injective Γ (perPlaqToPlaq_injective S R hp0)
  rw [← hcard]
  exact abs_nonAbelianPolymerWeight_le β (Γ.image (perPlaqToPlaq S R))

/-- Rooted periodic complex KP sum bound: for every root `p₀`, `1 ≤ r`, and `0 ≤ β ≤ perKPBeta0 r`,
`∑ Γ ∈ (perPolymers S R Λ).filter (p₀ ∈ ·), r^|Γ| * |K(β, Γ)| * exp |Γ| ≤ 1 / 200`. -/
theorem sum_rooted_perComplexKPWeight_le {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) (p₀ : PerPlaq S R) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ),
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ ≤ 1 / 200 := by
  classical
  let q : ℝ := 400 * r * su2SpinSummedRho β * Real.exp 1
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (su2SpinSummedRho_nonneg β))
      (Real.exp_pos 1).le
  have hqle : q ≤ 1 / 2 := four_hundred_mul_r_rho_exp_le_half hr hβ0 hβle
  -- Partition rooted polymers by size `k ∈ Finset.Icc 1 Λ.card`
  let F := (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ)
  have hF_eq : F = (Finset.Icc 1 Λ.card).biUnion
      (fun k => (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)) := by
    ext Γ
    simp only [F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hΓ, hp₀⟩
      have hsub := ((mem_perPolymers_iff S R Λ Γ).mp hΓ).1
      have hne := ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2
      exact ⟨Γ.card, ⟨Finset.one_le_card.mpr hne, Finset.card_le_card hsub⟩, hΓ, hp₀, rfl⟩
    · rintro ⟨k, _, hΓ, hp₀, _⟩
      exact ⟨hΓ, hp₀⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 Λ.card : Set ℕ)
      (fun k => (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Γ h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.2.symm.trans h₂.2.2)
  rw [show ((perPolymers S R Λ).filter fun Γ => p₀ ∈ Γ) = F from rfl, hF_eq,
    Finset.sum_biUnion hdisj]
  -- Bound each size-`k` slice by `(1 / 400) * q ^ k`
  have hslice : ∀ k ∈ Finset.Icc 1 Λ.card,
      ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ ≤ (1 / 400 : ℝ) * q ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hterm : ∀ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ ≤ (r * su2SpinSummedRho β * Real.exp 1) ^ k := by
      intro Γ hΓ
      have hcard : Γ.card = k := (Finset.mem_filter.mp hΓ).2.2
      unfold complexKPWeight
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, hcard]
      have hact := abs_perPolymerWeight_le S R hp0 β Γ
      rw [hcard] at hact
      have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hexp, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hact (pow_nonneg hr0 k)) (pow_nonneg (Real.exp_pos 1).le k)
    have hcnt : (((perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)).card : ℝ) ≤
        (400 : ℝ) ^ (k - 1) := by
      exact_mod_cast per_rooted_clusters_card_le hsite hedge Λ p₀ hk1
    calc
      ∑ Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ
        ≤ ∑ _Γ ∈ (perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k),
            (r * su2SpinSummedRho β * Real.exp 1) ^ k := Finset.sum_le_sum hterm
      _ = (((perPolymers S R Λ).filter (fun Γ => p₀ ∈ Γ ∧ Γ.card = k)).card : ℝ) *
            (r * su2SpinSummedRho β * Real.exp 1) ^ k := by simp
      _ ≤ (400 : ℝ) ^ (k - 1) * (r * su2SpinSummedRho β * Real.exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hcnt
            (pow_nonneg (mul_nonneg (mul_nonneg hr0 (su2SpinSummedRho_nonneg β))
              (Real.exp_pos 1).le) k)
      _ = (1 / 400 : ℝ) * q ^ k := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
          dsimp only [q]
          rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]
          rw [pow_succ, mul_pow, mul_pow, mul_pow]
          ring
  -- Sum the geometric series `∑_{k=1}^{|Λ|} (1 / 400) * q ^ k ≤ (1 / 400) * (2 * q) ≤ 1 / 200`
  have hgeom_sum : ∑ k ∈ Finset.Icc 1 Λ.card, (1 / 400 : ℝ) * q ^ k ≤ 1 / 200 := by
    rw [← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Icc 1 Λ.card, q ^ k = q * ∑ j ∈ Finset.range Λ.card, q ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.1
        rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega, pow_succ, mul_comm]
    rw [hshift]
    have h2 : ∑ j ∈ Finset.range Λ.card, q ^ j ≤ 2 := geom_sum_le_two hq0 hqle Λ.card
    nlinarith
  exact le_trans (Finset.sum_le_sum hslice) hgeom_sum

/-- **MAIN THEOREM 1 (Unconditional Periodic Complex KP Verification):**
For ANY spatial slice `S` with injective `S.p0` and degree bounds `(6, 4)` (in particular
`spatialTorus3D L` for every `L ≥ 1`), EVERY `R ≥ 1`, EVERY `Λ : Finset (PerPlaq S R)`,
EVERY `r ≥ 1`, and EVERY `0 ≤ β ≤ perKPBeta0 r`:
  `ComplexKPCondition (perPolymerIncompat S R) (perPolymerWeight S R β · : ℂ) Finset.card (·.card : ℝ) r (perPolymers S R Λ)`. -/
theorem per_complex_kp_condition {S : SpatialSlice} {R : ℕ} [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    ComplexKPCondition (perPolymerIncompat S R)
      (fun Γ => (perPolymerWeight S R β Γ : ℂ)) Finset.card
      (fun Γ => (Γ.card : ℝ)) r (perPolymers S R Λ) := by
  classical
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  intro Γ _
  -- Every `Γ' ∈ incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ` contains some
  -- `q ∈ Γ.biUnion (fun p => insert p (perPlaqNbrs S R p))`.
  let roots : Finset (PerPlaq S R) := Γ.biUnion fun p => insert p (perPlaqNbrs S R p)
  have hnbhd_sub : incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ ⊆
      roots.biUnion fun q => (perPolymers S R Λ).filter (fun Γ' => q ∈ Γ') := by
    intro Γ' hΓ'
    simp only [incompatNbhd, perPolymerIncompat, Finset.mem_filter, Finset.not_disjoint_iff] at hΓ'
    rcases hΓ' with ⟨hΓ'poly, ℓ, hℓΓ, hℓΓ'⟩
    rcases Finset.mem_biUnion.mp hℓΓ with ⟨p, hpΓ, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓΓ' with ⟨q, hqΓ', hℓq⟩
    refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨hΓ'poly, hqΓ'⟩⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpΓ, ?_⟩
    by_cases hqp : q = p
    · subst hqp; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((mem_perPlaqNbrs_iff S R p q).mpr
        ⟨hqp, Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩⟩)
  have hroots_card : roots.card ≤ 21 * Γ.card := by
    calc
      roots.card ≤ ∑ p ∈ Γ, (insert p (perPlaqNbrs S R p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Γ, 21 := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h20 := perPlaqNbrs_card_le_twenty hsite hedge p
          exact le_trans (Finset.card_insert_le _ _) (by omega)
      _ = 21 * Γ.card := by simp [mul_comm]
  have hsum_biU := sum_biUnion_le roots
    (fun q => (perPolymers S R Λ).filter (fun Γ' => q ∈ Γ'))
    (fun Δ => complexKPWeight_nonneg (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
      (fun Δ => (Δ.card : ℝ)) hr0 Δ)
  calc
    ∑ Γ' ∈ incompatNbhd (perPolymerIncompat S R) (perPolymers S R Λ) Γ,
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ'
      ≤ ∑ Γ' ∈ roots.biUnion (fun q => (perPolymers S R Λ).filter (fun Δ => q ∈ Δ)),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ' :=
        Finset.sum_le_sum_of_subset_of_nonneg hnbhd_sub
          fun Δ _ _ => complexKPWeight_nonneg _ _ _ hr0 Δ
    _ ≤ ∑ q ∈ roots, ∑ Γ' ∈ (perPolymers S R Λ).filter (fun Δ => q ∈ Δ),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ' := hsum_biU
    _ ≤ ∑ _q ∈ roots, (1 / 200 : ℝ) :=
        Finset.sum_le_sum fun q _ => sum_rooted_perComplexKPWeight_le hp0 hsite hedge Λ q hr hβ0 hβle
    _ = (roots.card : ℝ) * (1 / 200 : ℝ) := by simp
    _ ≤ (21 * (Γ.card : ℝ)) * (1 / 200 : ℝ) := by
        have hrc : (roots.card : ℝ) ≤ 21 * (Γ.card : ℝ) := by exact_mod_cast hroots_card
        exact mul_le_mul_of_nonneg_right hrc (by norm_num)
    _ ≤ (Γ.card : ℝ) := by
        have : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
        linarith

/-- Linear-in-volume bound on the total periodic KP weight sum:
`∑ Γ ∈ perPolymers S R Λ, r^|Γ| * |K(β, Γ)| * exp |Γ| ≤ Λ.card / 200`. -/
theorem sum_perComplexKPWeight_le_volume {S : SpatialSlice} {R : ℕ} [NeZero R]
    (hp0 : Function.Injective S.p0)
    (hsite : ∀ v : S.Site, (sliceSiteEdges S v).card ≤ 6)
    (hedge : ∀ e : S.Edge, (sliceEdgePlaqs S e).card ≤ 4)
    (Λ : Finset (PerPlaq S R)) {r β : ℝ}
    (hr : 1 ≤ r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    ∑ Γ ∈ perPolymers S R Λ,
        r ^ Γ.card * |perPolymerWeight S R β Γ| * Real.exp (Γ.card : ℝ) ≤
      (Λ.card : ℝ) / 200 := by
  classical
  have hr0 : 0 ≤ r := le_trans zero_le_one hr
  have hsub : perPolymers S R Λ ⊆
      Λ.biUnion fun p => (perPolymers S R Λ).filter (fun Γ => p ∈ Γ) := by
    intro Γ hΓ
    rcases ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2 with ⟨p, hpΓ⟩
    exact Finset.mem_biUnion.mpr
      ⟨p, ((mem_perPolymers_iff S R Λ Γ).mp hΓ).1 hpΓ, Finset.mem_filter.mpr ⟨hΓ, hpΓ⟩⟩
  have hrewrite : ∀ Γ : Finset (PerPlaq S R),
      r ^ Γ.card * |perPolymerWeight S R β Γ| * Real.exp (Γ.card : ℝ) =
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ := fun Γ => by
    simp [complexKPWeight, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hrewrite]
  have hsum_biU := sum_biUnion_le Λ
    (fun p => (perPolymers S R Λ).filter (fun Γ => p ∈ Γ))
    (fun Δ => complexKPWeight_nonneg (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
      (fun Δ => (Δ.card : ℝ)) hr0 Δ)
  calc
    ∑ Γ ∈ perPolymers S R Λ,
        complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
          (fun Δ => (Δ.card : ℝ)) r Γ
      ≤ ∑ Γ ∈ Λ.biUnion (fun p => (perPolymers S R Λ).filter (fun Δ => p ∈ Δ)),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun Δ _ _ => complexKPWeight_nonneg _ _ _ hr0 Δ
    _ ≤ ∑ p ∈ Λ, ∑ Γ ∈ (perPolymers S R Λ).filter (fun Δ => p ∈ Δ),
          complexKPWeight (fun Δ => (perPolymerWeight S R β Δ : ℂ)) Finset.card
            (fun Δ => (Δ.card : ℝ)) r Γ := hsum_biU
    _ ≤ ∑ _p ∈ Λ, (1 / 200 : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_rooted_perComplexKPWeight_le hp0 hsite hedge Λ p hr hβ0 hβle
    _ = (Λ.card : ℝ) / 200 := by simp [div_eq_mul_inv]

/-- Total number of periodic plaquettes on `spatialTorus3D L × T_R` equals `6 * L ^ 3 * R`. -/
lemma spatialTorus3D_allPerPlaqs_card (L R : ℕ) [NeZero L] [NeZero R] :
    (Finset.univ : Finset (PerPlaq (spatialTorus3D L) R)).card = 6 * L ^ 3 * R := by
  have h3 : Fintype.card ((Fin L × Fin L × Fin L) × Fin 3) = 3 * L ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  rw [Finset.card_univ, Fintype.card_congr (perPlaqEquivSum (spatialTorus3D L) R),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  have hp : Fintype.card (spatialTorus3D L).Plaq = 3 * L ^ 3 :=
    (Fintype.card_congr (Equiv.refl ((Fin L × Fin L × Fin L) × Fin 3))).trans h3
  have he : Fintype.card (spatialTorus3D L).Edge = 3 * L ^ 3 :=
    (Fintype.card_congr (Equiv.refl ((Fin L × Fin L × Fin L) × Fin 3))).trans h3
  rw [hp, he, Fintype.card_fin]
  ring

/-- **MAIN THEOREM 2 (Unconditional Volume-Explicit Exponential `R`-Tail Bound on `spatialTorus3D L × T_R`):**
For EVERY `L ≥ 1`, EVERY `R ≥ 1`, EVERY radius `r > 1`, and EVERY `0 ≤ β ≤ perKPBeta0 r`:
1. `0 < Z_per / c₀^(6 L³ R)`;
2. There exists a holomorphic `g : ℂ → ℂ` on `closedBall 0 r` with
   `Complex.exp (g z) = perComplexPolymerZ (spatialTorus3D L) R β Finset.univ z`, `g 0 = 0`,
   `g 1 = (Real.log (Z_per / c₀^(6 L³ R)) : ℂ)`, and:
   - Total-volume exponential `R`-tail bound:
     `|Real.log (Z_per / c₀^(6 L³ R)) - (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re|`
     `  ≤ ((9 / 200) * (L : ℝ) ^ 3 * (R : ℝ)) / (r ^ (R - 2) * (r - 1))`;
   - Per-temporal-period `1 / R` bound (UNIFORM IN `R`):
     `|(1 / R) * Real.log (Z_per / c₀^(6 L³ R)) - (1 / R) * (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re|`
     `  ≤ ((9 / 200) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1))`. -/
theorem spatialTorus3D_perWilsonZ_unconditional_cauchy_tail
    (L R : ℕ) [NeZero L] [NeZero R]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) R) (perDst (spatialTorus3D L) R))]
    [DecidableRel (perPolymerIncompat (spatialTorus3D L) R)]
    {r β : ℝ} (hr : 1 < r) (hβ0 : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    let Λ := (Finset.univ : Finset (PerPlaq (spatialTorus3D L) R))
    let Zratio := wilsonZ (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
        (Λ.image (perPlaqToPlaq (spatialTorus3D L) R)) / (wilsonCharCoeff β 0) ^ (6 * L ^ 3 * R)
    0 < Zratio ∧
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (closedBall 0 r) ∧
      (∀ z ∈ closedBall 0 r,
        Complex.exp (g z) = perComplexPolymerZ (spatialTorus3D L) R β Λ z) ∧
      g 0 = 0 ∧
      g 1 = (Real.log Zratio : ℂ) ∧
      |Real.log Zratio - (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re| ≤
        ((9 / 200 : ℝ) * (L : ℝ) ^ 3 * (R : ℝ)) / (r ^ (R - 2) * (r - 1)) ∧
      |(1 / (R : ℝ)) * Real.log Zratio -
          (1 / (R : ℝ)) * (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re| ≤
        ((9 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
  intro Λ Zratio
  have hcard : Λ.card = 6 * L ^ 3 * R := spatialTorus3D_allPerPlaqs_card L R
  have hkp := per_complex_kp_condition
    (spatialTorus3D_p0_injective L)
    (spatialTorus3D_site_deg_le_six L)
    (spatialTorus3D_edge_plaq_deg_le_four L)
    Λ hr.le hβ0 hβle
  rcases perWilsonZ_log_cauchy_tail_bound (spatialTorus3D L) R
      (spatialTorus3D_p0_injective L) Λ β (fun Γ => (Γ.card : ℝ)) hr hkp with
    ⟨hZ_pos, g, hg_diff, hg_exp, hg_zero, hg1, htail⟩
  have hvol := sum_perComplexKPWeight_le_volume
    (spatialTorus3D_p0_injective L)
    (spatialTorus3D_site_deg_le_six L)
    (spatialTorus3D_edge_plaq_deg_le_four L)
    Λ hr.le hβ0 hβle
  have hden_pos : 0 < r ^ (R - 2) * (r - 1) :=
    mul_pos (pow_pos (lt_trans zero_lt_one hr) _) (sub_pos.mpr hr)
  have hcard_R : (Λ.card : ℝ) = 6 * (L : ℝ) ^ 3 * (R : ℝ) := by exact_mod_cast hcard
  have hnum_le :
      (3 / 2 : ℝ) * ∑ Γ ∈ perPolymers (spatialTorus3D L) R Λ,
          r ^ Γ.card * |perPolymerWeight (spatialTorus3D L) R β Γ| * Real.exp (Γ.card : ℝ) ≤
        (9 / 200 : ℝ) * (L : ℝ) ^ 3 * (R : ℝ) := by
    have h1 : (3 / 2 : ℝ) * ((Λ.card : ℝ) / 200) = (9 / 200 : ℝ) * (L : ℝ) ^ 3 * (R : ℝ) := by
      rw [hcard_R]; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hvol (by norm_num)
  have htail_vol :
      |Real.log Zratio - (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re| ≤
        ((9 / 200 : ℝ) * (L : ℝ) ^ 3 * (R : ℝ)) / (r ^ (R - 2) * (r - 1)) := by
    have hZeq : Zratio = wilsonZ (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
        (Λ.image (perPlaqToPlaq (spatialTorus3D L) R)) / (wilsonCharCoeff β 0) ^ Λ.card := by
      dsimp only [Zratio]; rw [hcard]
    rw [hZeq]
    exact le_trans htail (div_le_div_of_nonneg_right hnum_le hden_pos.le)
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  have htail_perR :
      |(1 / (R : ℝ)) * Real.log Zratio -
          (1 / (R : ℝ)) * (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re| ≤
        ((9 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
    calc
      (1 / (R : ℝ)) * |Real.log Zratio - (∑ n ∈ Finset.range ((R - 2) + 1), taylorCoeff g n).re|
        ≤ (1 / (R : ℝ)) * (((9 / 200 : ℝ) * (L : ℝ) ^ 3 * (R : ℝ)) / (r ^ (R - 2) * (r - 1))) :=
          mul_le_mul_of_nonneg_left htail_vol (one_div_pos.mpr hR_pos).le
      _ = ((9 / 200 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1)) := by
          field_simp [hR_pos.ne']
  have hZeq : Zratio = wilsonZ (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
      (Λ.image (perPlaqToPlaq (spatialTorus3D L) R)) / (wilsonCharCoeff β 0) ^ Λ.card := by
    dsimp only [Zratio]; rw [hcard]
  rw [← hZeq] at hZ_pos hg1
  exact ⟨hZ_pos, g, hg_diff, hg_exp, hg_zero, hg1, htail_vol, htail_perR⟩

end MathIR.YM.SU2PeriodicKPInstantiation

#print axioms MathIR.YM.SU2PeriodicKPInstantiation.spatialTorus3D_site_deg_le_six
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.spatialTorus3D_edge_plaq_deg_le_four
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.per_rooted_clusters_card_le
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.cyl_rooted_clusters_card_le
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.per_complex_kp_condition
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.sum_perComplexKPWeight_le_volume
#print axioms MathIR.YM.SU2PeriodicKPInstantiation.spatialTorus3D_perWilsonZ_unconditional_cauchy_tail
