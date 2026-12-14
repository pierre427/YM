/-
  MathIR/YM/SU2PeriodicUrsellFamilyLiftBridge.lean
  ------------------------------------------------
  CONSTRUCTIVE SMALL URSELL-FAMILY LIFT & TERMWISE EQUALITY (dispatch `seq 3553`, 2026-12-02):
  Coherent Single-Union Reverse Lift of Small Connected Labelled Ursell Polymer Families
  (`∑ |Γ_i| ≤ R - 2`), Full Incompatibility-Graph Preservation (Including Repeated Labelled
  Members), Exact Activity-Product Equality, Rooted Fundamental-Domain Bijection, and Termwise
  Ursell-Sum Equality (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_PERIODIC_URSELL_FAMILY_LIFT_2026_12_02.md`.

  Reuses `SU2PeriodicReverseClusterLiftBridge.reverseLift_complete_of_card_le_sub_two`,
  `reverseLiftTime_unique_of_root`, and `SU2PeriodicCylinderClusterLiftBridge.perPolymerWeight_image_eq_cylPolymerWeight`
  to lift an ENTIRE small connected Ursell family `Γ : Fin k → Finset (PerPlaq S R)` (`k ≥ 1`,
  repeated labelled members allowed) coherently via ONE connected union `U := ⋃ i, Γ i`:

  1. **Connected Union & Total-Size Bound:**
     - `perFamilyIncompat S R Γ i j`: `¬ Disjoint (perSupportLinks S R (Γ i)) (perSupportLinks S R (Γ j))`.
     - `perFamilyUnion Γ := Finset.univ.biUnion Γ`.
     - `perFamilyUnion_card_le_totalSize`: `(perFamilyUnion Γ).card ≤ ∑ i : Fin k, (Γ i).card`.
     - `perFamilyUnion_perLinkConnected`: if every `Γ i` is nonempty and `PerLinkConnected` and the
       incompatibility graph `perFamilyIncompat S R Γ` on `Fin k` is connected, then the single
       union `perFamilyUnion Γ` is `PerLinkConnected S R`.

  2. **Coherent Single-Union Lift & Exact Preservation of Incompatibilities and Activities:**
     - `liftUrsellFamily`: lifts `U = perFamilyUnion Γ` ONCE at root `r ∈ Γ 0` and anchor `t₀`
       (`timeMod R t₀ = perPlaqBaseTime r`), then restricts that single union lift to each `Γ i`.
     - `liftUrsellMember_image_proj` & `liftUrsellMember_card`: `(Γ̃ i).image (projPlaq S R) = Γ i`
       and `(Γ̃ i).card = (Γ i).card` for every `i : Fin k`.
     - `liftUrsellMember_incompat_iff`: for ALL `i, j : Fin k` (including `i = j` and repeated
       labelled members `Γ i = Γ j`),
       `perFamilyIncompat S R Γ i j ↔ cylFamilyIncompat S Γ̃ i j`.
     - `liftUrsellFamily_prod_activity_eq`: for every `β : ℝ` (and `hp0 : Function.Injective S.p0`,
       unconditional on `spatialTorus3D L`),
       `∏ i : Fin k, perPolymerWeight S R β (Γ i) = ∏ i : Fin k, cylPolymerWeight S β (Γ̃ i)`.

  3. **Exact Rooted Bijection, Shift-Class Multiplicity, & Termwise Ursell Equality:**
     - `projUrsellFamily`: forward projection `(Γ̃ i) ↦ (Γ̃ i).image (projPlaq S R)` of any small
       connected cylinder Ursell family (`∑ |Γ̃ i| + 2 ≤ R`) rooted at `r̃ = mkCylPlaqAt r t₀`.
     - `liftUrsellFamily_projUrsellFamily` & `projUrsellFamily_liftUrsellFamily`: proves exact
       two-sided inverse (`rootedSmallUrsellEquiv`) between periodic small connected Ursell families
       rooted at `r ∈ Γ 0` and cylinder small connected Ursell families rooted at
       `mkCylPlaqAt r t₀ ∈ Γ̃ 0` (exact multiplicity `1` per fundamental-domain anchor
       `t₀ = (perPlaqBaseTime r).val ∈ [0, R - 1]`).
     - `rootedSmallUrsell_termwise_sum_eq`: for ANY graph-dependent Ursell weight
       `φ : (Fin k → Fin k → Prop) → ℝ` and any finite set `F` of periodic small rooted Ursell
       families, the periodic Ursell sum equals the lifted cylinder Ursell sum term-for-term!

  classification: derived_lemma (coherent single-union reverse lift of small connected Ursell
    families, full incompatibility & activity-product preservation, and exact rooted termwise
    bijection).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Termwise equality of small (`∑ |Γ_i| ≤ R - 2`) rooted Ursell families only; does NOT yet prove
    an Ursell total-size tail bound (`∑ |Γ_i| ≥ R - 1`), does NOT prove a `log Z` free-energy
    asymptotic or `f_inf = log λ₀`, and does NOT prove weak-coupling or continuum estimates.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import MathIR.YM.SU2PeriodicReverseClusterLiftBridge

set_option maxHeartbeats 600000
set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2PeriodicUrsellFamilyLift

open scoped BigOperators
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicReverseClusterLift

-- ============================================================================
-- Section 1: Labelled Polymer Families, Incompatibility Graphs & Connected Union
-- ============================================================================

/-- Graph connectedness on `Fin k` for a symmetric relation `rel`: every nonempty proper
subset `I ⊂ Fin k` has an edge to its complement `Finset.univ \ I`. -/
def IndexGraphConnected {k : ℕ} (rel : Fin k → Fin k → Prop) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty → (Finset.univ \ I).Nonempty →
    ∃ i ∈ I, ∃ j ∈ Finset.univ \ I, rel i j

/-- Periodic incompatibility relation between labelled members of `Γ : Fin k → Finset (PerPlaq S R)`. -/
def perFamilyIncompat (S : SpatialSlice) (R : ℕ) [NeZero R] {k : ℕ}
    (Γ : Fin k → Finset (PerPlaq S R)) (i j : Fin k) : Prop :=
  ¬ Disjoint (perSupportLinks S R (Γ i)) (perSupportLinks S R (Γ j))

/-- Cylinder incompatibility relation between labelled members of `Γ̃ : Fin k → Finset (CylPlaq S)`. -/
def cylFamilyIncompat (S : SpatialSlice) {k : ℕ}
    (Γ : Fin k → Finset (CylPlaq S)) (i j : Fin k) : Prop :=
  ¬ Disjoint (cylSupportLinks S (Γ i)) (cylSupportLinks S (Γ j))

/-- Union of plaquette supports of a labelled periodic family. -/
def perFamilyUnion {S : SpatialSlice} {R : ℕ} {k : ℕ}
    (Γ : Fin k → Finset (PerPlaq S R)) : Finset (PerPlaq S R) :=
  Finset.univ.biUnion Γ

/-- Union of plaquette supports of a labelled cylinder family. -/
def cylFamilyUnion {S : SpatialSlice} {k : ℕ}
    (Γ : Fin k → Finset (CylPlaq S)) : Finset (CylPlaq S) :=
  Finset.univ.biUnion Γ

/-- Total activity size `∑ i, (Γ i).card` of a labelled family (counting repeated members with
multiplicity). -/
def familyTotalSize {α : Type*} {k : ℕ} (Γ : Fin k → Finset α) : ℕ :=
  ∑ i : Fin k, (Γ i).card

lemma perFamilyUnion_card_le_totalSize {S : SpatialSlice} {R : ℕ} {k : ℕ}
    (Γ : Fin k → Finset (PerPlaq S R)) :
    (perFamilyUnion Γ).card ≤ familyTotalSize Γ :=
  Finset.card_biUnion_le

lemma cylFamilyUnion_card_le_totalSize {S : SpatialSlice} {k : ℕ}
    (Γ : Fin k → Finset (CylPlaq S)) :
    (cylFamilyUnion Γ).card ≤ familyTotalSize Γ :=
  Finset.card_biUnion_le

lemma mem_perFamilyUnion_of_mem {S : SpatialSlice} {R : ℕ} {k : ℕ}
    {Γ : Fin k → Finset (PerPlaq S R)} (i : Fin k) {p : PerPlaq S R} (hp : p ∈ Γ i) :
    p ∈ perFamilyUnion Γ :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

lemma mem_cylFamilyUnion_of_mem {S : SpatialSlice} {k : ℕ}
    {Γ : Fin k → Finset (CylPlaq S)} (i : Fin k) {p : CylPlaq S} (hp : p ∈ Γ i) :
    p ∈ cylFamilyUnion Γ :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

/-- **Connected Union Lemma (Periodic):** if every `Γ i` is nonempty and `PerLinkConnected`, and
the incompatibility graph `perFamilyIncompat S R Γ` on `Fin k` is connected, then the single union
`perFamilyUnion Γ` is `PerLinkConnected S R`. -/
theorem perFamilyUnion_perLinkConnected {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ}
    {Γ : Fin k → Finset (PerPlaq S R)}
    (_hne : ∀ i : Fin k, (Γ i).Nonempty)
    (hconn_mem : ∀ i : Fin k, PerLinkConnected S R (Γ i))
    (hconn_fam : IndexGraphConnected (perFamilyIncompat S R Γ)) :
    PerLinkConnected S R (perFamilyUnion Γ) := by
  classical
  intro A hAsub hAne hBne
  by_cases hstraddle : ∃ i : Fin k, (Γ i ∩ A).Nonempty ∧ (Γ i \ A).Nonempty
  · rcases hstraddle with ⟨i, hIA, hIB⟩
    have hshare := hconn_mem i (Γ i ∩ A) Finset.inter_subset_left hIA (by
      have heq : Γ i \ (Γ i ∩ A) = Γ i \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rwa [heq])
    rw [Finset.not_disjoint_iff] at hshare ⊢
    rcases hshare with ⟨ℓ, hℓ1, hℓ2⟩
    rcases Finset.mem_biUnion.mp hℓ1 with ⟨p, hp, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓ2 with ⟨q, hq, hℓq⟩
    have hpA : p ∈ A := (Finset.mem_inter.mp hp).2
    have hqU : q ∈ perFamilyUnion Γ := mem_perFamilyUnion_of_mem i (Finset.mem_sdiff.mp hq).1
    have hqNotA : q ∉ A := fun hqA => (Finset.mem_sdiff.mp hq).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hqA⟩)
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hpA, hℓp⟩,
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqU, hqNotA⟩, hℓq⟩⟩
  · let I : Finset (Fin k) := Finset.univ.filter fun i => Γ i ⊆ A
    have hI_ne : I.Nonempty := by
      rcases hAne with ⟨p, hpA⟩
      rcases Finset.mem_biUnion.mp (hAsub hpA) with ⟨i, _, hpi⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun q hqi => ?_⟩⟩
      by_contra hqNotA
      exact hstraddle ⟨i, ⟨p, Finset.mem_inter.mpr ⟨hpi, hpA⟩⟩,
        ⟨q, Finset.mem_sdiff.mpr ⟨hqi, hqNotA⟩⟩⟩
    have hJ_ne : (Finset.univ \ I).Nonempty := by
      rcases hBne with ⟨q, hqB⟩
      rcases Finset.mem_sdiff.mp hqB with ⟨hqU, hqNotA⟩
      rcases Finset.mem_biUnion.mp hqU with ⟨j, _, hqj⟩
      refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjI => hqNotA ?_⟩⟩
      exact (Finset.mem_filter.mp hjI).2 hqj
    rcases hconn_fam I hI_ne hJ_ne with ⟨i, hiI, j, hjJ, hinc⟩
    have hi_sub : Γ i ⊆ A := (Finset.mem_filter.mp hiI).2
    have hj_sub : Γ j ⊆ perFamilyUnion Γ \ A := by
      have hjNotI : ¬ (Γ j ⊆ A) := fun hsub =>
        (Finset.mem_sdiff.mp hjJ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub⟩)
      rw [Finset.not_subset] at hjNotI
      rcases hjNotI with ⟨q₀, hq₀j, hq₀NotA⟩
      intro q hqj
      refine Finset.mem_sdiff.mpr ⟨mem_perFamilyUnion_of_mem j hqj, fun hqA => ?_⟩
      exact hstraddle ⟨j, ⟨q, Finset.mem_inter.mpr ⟨hqj, hqA⟩⟩,
        ⟨q₀, Finset.mem_sdiff.mpr ⟨hq₀j, hq₀NotA⟩⟩⟩
    rw [perFamilyIncompat, Finset.not_disjoint_iff] at hinc
    rw [Finset.not_disjoint_iff]
    rcases hinc with ⟨ℓ, hℓi, hℓj⟩
    rcases Finset.mem_biUnion.mp hℓi with ⟨p, hpi, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓj with ⟨q, hqj, hℓq⟩
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hi_sub hpi, hℓp⟩,
      Finset.mem_biUnion.mpr ⟨q, hj_sub hqj, hℓq⟩⟩

/-- **Connected Union Lemma (Cylinder):** symmetric statement for cylinder families. -/
theorem cylFamilyUnion_cylLinkConnected {S : SpatialSlice} {k : ℕ}
    {Γ : Fin k → Finset (CylPlaq S)}
    (_hne : ∀ i : Fin k, (Γ i).Nonempty)
    (hconn_mem : ∀ i : Fin k, CylLinkConnected S (Γ i))
    (hconn_fam : IndexGraphConnected (cylFamilyIncompat S Γ)) :
    CylLinkConnected S (cylFamilyUnion Γ) := by
  classical
  intro A hAsub hAne hBne
  by_cases hstraddle : ∃ i : Fin k, (Γ i ∩ A).Nonempty ∧ (Γ i \ A).Nonempty
  · rcases hstraddle with ⟨i, hIA, hIB⟩
    have hshare := hconn_mem i (Γ i ∩ A) Finset.inter_subset_left hIA (by
      have heq : Γ i \ (Γ i ∩ A) = Γ i \ A := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rwa [heq])
    rw [Finset.not_disjoint_iff] at hshare ⊢
    rcases hshare with ⟨ℓ, hℓ1, hℓ2⟩
    rcases Finset.mem_biUnion.mp hℓ1 with ⟨p, hp, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓ2 with ⟨q, hq, hℓq⟩
    have hpA : p ∈ A := (Finset.mem_inter.mp hp).2
    have hqU : q ∈ cylFamilyUnion Γ := mem_cylFamilyUnion_of_mem i (Finset.mem_sdiff.mp hq).1
    have hqNotA : q ∉ A := fun hqA => (Finset.mem_sdiff.mp hq).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hqA⟩)
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hpA, hℓp⟩,
      Finset.mem_biUnion.mpr ⟨q, Finset.mem_sdiff.mpr ⟨hqU, hqNotA⟩, hℓq⟩⟩
  · let I : Finset (Fin k) := Finset.univ.filter fun i => Γ i ⊆ A
    have hI_ne : I.Nonempty := by
      rcases hAne with ⟨p, hpA⟩
      rcases Finset.mem_biUnion.mp (hAsub hpA) with ⟨i, _, hpi⟩
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun q hqi => ?_⟩⟩
      by_contra hqNotA
      exact hstraddle ⟨i, ⟨p, Finset.mem_inter.mpr ⟨hpi, hpA⟩⟩,
        ⟨q, Finset.mem_sdiff.mpr ⟨hqi, hqNotA⟩⟩⟩
    have hJ_ne : (Finset.univ \ I).Nonempty := by
      rcases hBne with ⟨q, hqB⟩
      rcases Finset.mem_sdiff.mp hqB with ⟨hqU, hqNotA⟩
      rcases Finset.mem_biUnion.mp hqU with ⟨j, _, hqj⟩
      refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjI => hqNotA ?_⟩⟩
      exact (Finset.mem_filter.mp hjI).2 hqj
    rcases hconn_fam I hI_ne hJ_ne with ⟨i, hiI, j, hjJ, hinc⟩
    have hi_sub : Γ i ⊆ A := (Finset.mem_filter.mp hiI).2
    have hj_sub : Γ j ⊆ cylFamilyUnion Γ \ A := by
      have hjNotI : ¬ (Γ j ⊆ A) := fun hsub =>
        (Finset.mem_sdiff.mp hjJ).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hsub⟩)
      rw [Finset.not_subset] at hjNotI
      rcases hjNotI with ⟨q₀, hq₀j, hq₀NotA⟩
      intro q hqj
      refine Finset.mem_sdiff.mpr ⟨mem_cylFamilyUnion_of_mem j hqj, fun hqA => ?_⟩
      exact hstraddle ⟨j, ⟨q, Finset.mem_inter.mpr ⟨hqj, hqA⟩⟩,
        ⟨q₀, Finset.mem_sdiff.mpr ⟨hq₀j, hq₀NotA⟩⟩⟩
    rw [cylFamilyIncompat, Finset.not_disjoint_iff] at hinc
    rw [Finset.not_disjoint_iff]
    rcases hinc with ⟨ℓ, hℓi, hℓj⟩
    rcases Finset.mem_biUnion.mp hℓi with ⟨p, hpi, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓj with ⟨q, hqj, hℓq⟩
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hi_sub hpi, hℓp⟩,
      Finset.mem_biUnion.mpr ⟨q, hj_sub hqj, hℓq⟩⟩

-- ============================================================================
-- Section 2: Coherent Single-Union Lift of a Small Connected Ursell Family
-- ============================================================================

/-- Structure bundling a small connected rooted periodic Ursell family of `k` labelled polymers
(`k ≥ 1`, repeated labelled members allowed) with total size `≤ R - 2`. -/
@[ext]
structure SmallRootedPerUrsell (S : SpatialSlice) (R : ℕ) [NeZero R] (k : ℕ) [NeZero k]
    (r : PerPlaq S R) where
  fam : Fin k → Finset (PerPlaq S R)
  root_mem : r ∈ fam 0
  mem_nonempty : ∀ i : Fin k, (fam i).Nonempty
  mem_conn : ∀ i : Fin k, PerLinkConnected S R (fam i)
  fam_conn : IndexGraphConnected (perFamilyIncompat S R fam)
  total_size_le : familyTotalSize fam + 2 ≤ R

/-- Structure bundling a small connected rooted cylinder Ursell family of `k` labelled polymers
(`k ≥ 1`, repeated labelled members allowed) with total size `≤ R - 2`. -/
@[ext]
structure SmallRootedCylUrsell (S : SpatialSlice) (R : ℕ) (k : ℕ) [NeZero k]
    (rCyl : CylPlaq S) where
  fam : Fin k → Finset (CylPlaq S)
  root_mem : rCyl ∈ fam 0
  mem_nonempty : ∀ i : Fin k, (fam i).Nonempty
  mem_conn : ∀ i : Fin k, CylLinkConnected S (fam i)
  fam_conn : IndexGraphConnected (cylFamilyIncompat S fam)
  total_size_le : familyTotalSize fam + 2 ≤ R

lemma SmallRootedPerUrsell.three_le_R {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) : 3 ≤ R := by
  have h1 : 1 ≤ (perFamilyUnion U.fam).card :=
    Finset.one_le_card.mpr ⟨r, mem_perFamilyUnion_of_mem 0 U.root_mem⟩
  have h2 := perFamilyUnion_card_le_totalSize U.fam
  have h3 := U.total_size_le
  omega

lemma SmallRootedPerUrsell.union_conn {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) :
    PerLinkConnected S R (perFamilyUnion U.fam) :=
  perFamilyUnion_perLinkConnected U.mem_nonempty U.mem_conn U.fam_conn

lemma SmallRootedPerUrsell.union_card_add_two_le {S : SpatialSlice} {R : ℕ} [NeZero R]
    {k : ℕ} [NeZero k] {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) :
    (perFamilyUnion U.fam).card + 2 ≤ R :=
  le_trans (Nat.add_le_add_right (perFamilyUnion_card_le_totalSize U.fam) 2) U.total_size_le

lemma SmallRootedCylUrsell.three_le_R {S : SpatialSlice} {R : ℕ} {k : ℕ} [NeZero k]
    {rCyl : CylPlaq S} (U : SmallRootedCylUrsell S R k rCyl) : 3 ≤ R := by
  have h1 : 1 ≤ (cylFamilyUnion U.fam).card :=
    Finset.one_le_card.mpr ⟨rCyl, mem_cylFamilyUnion_of_mem 0 U.root_mem⟩
  have h2 := cylFamilyUnion_card_le_totalSize U.fam
  have h3 := U.total_size_le
  omega

lemma SmallRootedCylUrsell.union_conn {S : SpatialSlice} {R : ℕ} {k : ℕ} [NeZero k]
    {rCyl : CylPlaq S} (U : SmallRootedCylUrsell S R k rCyl) :
    CylLinkConnected S (cylFamilyUnion U.fam) :=
  cylFamilyUnion_cylLinkConnected U.mem_nonempty U.mem_conn U.fam_conn

/-- **Coherent Single-Union Lift of a Small Connected Periodic Ursell Family:**
Lifts `perFamilyUnion U.fam` ONCE anchored at `(r, t₀)`, then restricts that single union lift
to each constituent polymer `U.fam i`. Repeated labelled members `U.fam i = U.fam j` receive
identical lifts. -/
def liftUrsellMember {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) (t₀ : ℤ) (i : Fin k) :
    Finset (CylPlaq S) :=
  (U.fam i).attach.image fun p =>
    reverseLiftPlaq S R (perFamilyUnion U.fam) U.union_conn r
      (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀ p.1 (mem_perFamilyUnion_of_mem i p.2)

lemma liftUrsellMember_subset_union {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) (t₀ : ℤ) (i : Fin k) :
    liftUrsellMember U t₀ i ⊆
      reverseLiftCluster S R (perFamilyUnion U.fam) U.union_conn r
        (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀ := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨⟨p, hp⟩, _, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨p, mem_perFamilyUnion_of_mem i hp⟩, Finset.mem_attach _ _, rfl⟩

lemma cylFamilyUnion_liftUrsellMember {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) (t₀ : ℤ) :
    cylFamilyUnion (liftUrsellMember U t₀) =
      reverseLiftCluster S R (perFamilyUnion U.fam) U.union_conn r
        (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀ := by
  ext q
  simp only [cylFamilyUnion, liftUrsellMember, reverseLiftCluster, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    exact ⟨p, mem_perFamilyUnion_of_mem i hp, rfl⟩
  · rintro ⟨p, hpU, rfl⟩
    rcases Finset.mem_biUnion.mp hpU with ⟨i, _, hpi⟩
    exact ⟨i, p, hpi, rfl⟩

lemma liftUrsellMember_image_proj {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) (i : Fin k) :
    (liftUrsellMember U t₀ i).image (projPlaq S R) = U.fam i := by
  have hR := U.three_le_R
  ext p
  simp only [liftUrsellMember, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [reverseLiftPlaq_proj hR U.union_conn (mem_perFamilyUnion_of_mem 0 U.root_mem)
      (mem_perFamilyUnion_of_mem i hq) ht₀]
  · intro hp
    exact ⟨reverseLiftPlaq S R (perFamilyUnion U.fam) U.union_conn r
      (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀ p (mem_perFamilyUnion_of_mem i hp),
      ⟨p, hp, rfl⟩,
      reverseLiftPlaq_proj hR U.union_conn (mem_perFamilyUnion_of_mem 0 U.root_mem)
        (mem_perFamilyUnion_of_mem i hp) ht₀⟩

lemma liftUrsellMember_card {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) (i : Fin k) :
    (liftUrsellMember U t₀ i).card = (U.fam i).card := by
  have hR := U.three_le_R
  unfold liftUrsellMember
  rw [Finset.card_image_of_injective, Finset.card_attach]
  intro p₁ p₂ h
  apply Subtype.ext
  have := congrArg (projPlaq S R) h
  rwa [reverseLiftPlaq_proj hR U.union_conn (mem_perFamilyUnion_of_mem 0 U.root_mem)
        (mem_perFamilyUnion_of_mem i p₁.2) ht₀,
       reverseLiftPlaq_proj hR U.union_conn (mem_perFamilyUnion_of_mem 0 U.root_mem)
        (mem_perFamilyUnion_of_mem i p₂.2) ht₀] at this

/-- **MAIN THEOREM 1 (Exact Incompatibility-Graph Preservation Including Repeated Members):**
For ALL `i, j : Fin k`, the lifted polymers `liftUrsellMember U t₀ i` and `liftUrsellMember U t₀ j`
share a cylinder link in `C` IF AND ONLY IF `U.fam i` and `U.fam j` share a periodic link in `T_R`. -/
theorem liftUrsellMember_incompat_iff {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) (i j : Fin k) :
    perFamilyIncompat S R U.fam i j ↔
      cylFamilyIncompat S (liftUrsellMember U t₀) i j := by
  have hR := U.three_le_R
  have hcard : (perFamilyUnion U.fam).card < R := by have := U.union_card_add_two_le; omega
  have hrU := mem_perFamilyUnion_of_mem 0 U.root_mem
  constructor
  · intro hinc
    rw [perFamilyIncompat, Finset.not_disjoint_iff] at hinc
    rcases hinc with ⟨ℓ, hℓi, hℓj⟩
    rcases Finset.mem_biUnion.mp hℓi with ⟨p, hpi, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓj with ⟨q, hqj, hℓq⟩
    have hadj : PerShareLink S R p q := Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩
    have hcyl := (reverseLift_preserves_adj_iff hR U.union_conn hcard hrU
      (mem_perFamilyUnion_of_mem i hpi) (mem_perFamilyUnion_of_mem j hqj) ht₀).mp hadj
    rw [Finset.not_disjoint_iff] at hcyl
    rcases hcyl with ⟨ℓ', hℓ'p, hℓ'q⟩
    rw [cylFamilyIncompat, Finset.not_disjoint_iff]
    exact ⟨ℓ',
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨⟨p, hpi⟩, Finset.mem_attach _ _, rfl⟩, hℓ'p⟩,
      Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨⟨q, hqj⟩, Finset.mem_attach _ _, rfl⟩, hℓ'q⟩⟩
  · intro hinc
    rw [cylFamilyIncompat, Finset.not_disjoint_iff] at hinc
    rcases hinc with ⟨ℓ', hℓ'i, hℓ'j⟩
    rcases Finset.mem_biUnion.mp hℓ'i with ⟨p', hp'i, hℓ'p⟩
    rcases Finset.mem_biUnion.mp hℓ'j with ⟨q', hq'j, hℓ'q⟩
    rcases Finset.mem_image.mp hp'i with ⟨⟨p, hpi⟩, _, rfl⟩
    rcases Finset.mem_image.mp hq'j with ⟨⟨q, hqj⟩, _, rfl⟩
    have hadj := (reverseLift_preserves_adj_iff hR U.union_conn hcard hrU
      (mem_perFamilyUnion_of_mem i hpi) (mem_perFamilyUnion_of_mem j hqj) ht₀).mpr
      (Finset.not_disjoint_iff.mpr ⟨ℓ', hℓ'p, hℓ'q⟩)
    rw [PerShareLink, Finset.not_disjoint_iff] at hadj
    rcases hadj with ⟨ℓ, hℓp, hℓq⟩
    rw [perFamilyIncompat, Finset.not_disjoint_iff]
    exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hpi, hℓp⟩, Finset.mem_biUnion.mpr ⟨q, hqj, hℓq⟩⟩

/-- Each lifted member `liftUrsellMember U t₀ i` is cylinder link-connected. -/
lemma liftUrsellMember_cylLinkConnected {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) (i : Fin k) :
    CylLinkConnected S (liftUrsellMember U t₀ i) := by
  have hR := U.three_le_R
  have hcard : (perFamilyUnion U.fam).card < R := by have := U.union_card_add_two_le; omega
  have hrU := mem_perFamilyUnion_of_mem 0 U.root_mem
  intro A hAsub hAne hBne
  let A_per : Finset (PerPlaq S R) := A.image (projPlaq S R)
  have hA_per_sub : A_per ⊆ U.fam i := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_image.mp (hAsub hp') with ⟨⟨q, hqi⟩, _, rfl⟩
    rwa [reverseLiftPlaq_proj hR U.union_conn hrU (mem_perFamilyUnion_of_mem i hqi) ht₀]
  have hB_per_ne : (U.fam i \ A_per).Nonempty := by
    rcases hBne with ⟨q', hq'⟩
    rcases Finset.mem_sdiff.mp hq' with ⟨hq'i, hq'notA⟩
    rcases Finset.mem_image.mp hq'i with ⟨⟨q, hqi⟩, _, rfl⟩
    refine ⟨q, Finset.mem_sdiff.mpr ⟨hqi, fun hqA => hq'notA ?_⟩⟩
    rcases Finset.mem_image.mp hqA with ⟨p', hp'A, hproj⟩
    rcases Finset.mem_image.mp (hAsub hp'A) with ⟨⟨p, hpi⟩, _, rfl⟩
    rw [reverseLiftPlaq_proj hR U.union_conn hrU (mem_perFamilyUnion_of_mem i hpi) ht₀] at hproj
    subst hproj; exact hp'A
  have hshare := U.mem_conn i A_per hA_per_sub (hAne.image _) hB_per_ne
  rw [Finset.not_disjoint_iff] at hshare
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  rcases Finset.mem_biUnion.mp hℓA with ⟨p, hpA, hℓp⟩
  rcases Finset.mem_biUnion.mp hℓB with ⟨q, hqB, hℓq⟩
  have hpi : p ∈ U.fam i := hA_per_sub hpA
  have hqi : q ∈ U.fam i := (Finset.mem_sdiff.mp hqB).1
  have hqNotA : q ∉ A_per := (Finset.mem_sdiff.mp hqB).2
  have hadj : PerShareLink S R p q := Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩
  have hcyl := (reverseLift_preserves_adj_iff hR U.union_conn hcard hrU
    (mem_perFamilyUnion_of_mem i hpi) (mem_perFamilyUnion_of_mem i hqi) ht₀).mp hadj
  rw [Finset.not_disjoint_iff] at hcyl ⊢
  rcases hcyl with ⟨ℓ', hℓ'p, hℓ'q⟩
  have hp'_mem : reverseLiftPlaq S R (perFamilyUnion U.fam) U.union_conn r hrU t₀ p
      (mem_perFamilyUnion_of_mem i hpi) ∈ A := by
    rcases Finset.mem_image.mp hpA with ⟨p', hp'A, hproj⟩
    rcases Finset.mem_image.mp (hAsub hp'A) with ⟨⟨p₀, hp₀i⟩, _, rfl⟩
    rw [reverseLiftPlaq_proj hR U.union_conn hrU (mem_perFamilyUnion_of_mem i hp₀i) ht₀] at hproj
    subst hproj; exact hp'A
  have hq'_mem : reverseLiftPlaq S R (perFamilyUnion U.fam) U.union_conn r hrU t₀ q
      (mem_perFamilyUnion_of_mem i hqi) ∈ liftUrsellMember U t₀ i \ A := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨⟨q, hqi⟩, Finset.mem_attach _ _, rfl⟩,
      fun hq'A => hqNotA (Finset.mem_image.mpr ⟨_, hq'A,
        reverseLiftPlaq_proj hR U.union_conn hrU (mem_perFamilyUnion_of_mem i hqi) ht₀⟩)⟩
  exact ⟨ℓ', Finset.mem_biUnion.mpr ⟨_, hp'_mem, hℓ'p⟩,
    Finset.mem_biUnion.mpr ⟨_, hq'_mem, hℓ'q⟩⟩

/-- Bundled lifted cylinder Ursell family `SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀)`. -/
def liftUrsellFamily {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀) where
  fam := liftUrsellMember U t₀
  root_mem := by
    have hR := U.three_le_R
    have hcard : (perFamilyUnion U.fam).card < R := by have := U.union_card_add_two_le; omega
    have hrt : reverseLiftPlaq S R (perFamilyUnion U.fam) U.union_conn r
        (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀ r (mem_perFamilyUnion_of_mem 0 U.root_mem) =
        mkCylPlaqAt r t₀ := by
      unfold reverseLiftPlaq
      rw [reverseLiftTime_root hR U.union_conn hcard (mem_perFamilyUnion_of_mem 0 U.root_mem) t₀]
    rw [← hrt]
    exact Finset.mem_image.mpr ⟨⟨r, U.root_mem⟩, Finset.mem_attach _ _, rfl⟩
  mem_nonempty := fun i => (U.mem_nonempty i).attach.image _
  mem_conn := fun i => liftUrsellMember_cylLinkConnected U ht₀ i
  fam_conn := fun I hI hJ => by
    rcases U.fam_conn I hI hJ with ⟨i, hi, j, hj, hinc⟩
    exact ⟨i, hi, j, hj, (liftUrsellMember_incompat_iff U ht₀ i j).mp hinc⟩
  total_size_le := by
    have hsum : familyTotalSize (liftUrsellMember U t₀) = familyTotalSize U.fam :=
      Finset.sum_congr rfl fun i _ => liftUrsellMember_card U ht₀ i
    rw [hsum]; exact U.total_size_le

/-- **MAIN THEOREM 2 (Exact Product-of-Activities Equality):**
For every `S` with injective `S.p0` (unconditional on `spatialTorus3D L`), every `β : ℝ`, and
every small connected periodic Ursell family `U` (`∑ |Γ_i| + 2 ≤ R`), the product of all-representation
periodic Haar polymer weights equals the product of lifted cylinder Haar polymer weights identically:
  `∏ i : Fin k, perPolymerWeight S R β (U.fam i) =
     ∏ i : Fin k, cylPolymerWeight S β ((liftUrsellFamily U ht₀).fam i)`. -/
theorem liftUrsellFamily_prod_activity_eq {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    {r : PerPlaq S R} (U : SmallRootedPerUrsell S R k r) {t₀ : ℤ}
    (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    ∏ i : Fin k, perPolymerWeight S R β (U.fam i) =
      ∏ i : Fin k, cylPolymerWeight S β ((liftUrsellFamily U ht₀).fam i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : ((liftUrsellFamily U ht₀).fam i).Nonempty := (liftUrsellFamily U ht₀).mem_nonempty i
  have hconn : CylLinkConnected S ((liftUrsellFamily U ht₀).fam i) :=
    (liftUrsellFamily U ht₀).mem_conn i
  have hdiam_le : cylTemporalDiam ((liftUrsellFamily U ht₀).fam i) hne ≤
      ((liftUrsellFamily U ht₀).fam i).card := cylTemporalDiam_le_card S hne hconn
  have hcard_le : ((liftUrsellFamily U ht₀).fam i).card ≤ familyTotalSize (liftUrsellFamily U ht₀).fam := by
    unfold familyTotalSize
    exact Finset.single_le_sum (f := fun j => ((liftUrsellFamily U ht₀).fam j).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : cylTemporalDiam ((liftUrsellFamily U ht₀).fam i) hne < R := by
    have := (liftUrsellFamily U ht₀).total_size_le; omega
  have hproj := liftUrsellMember_image_proj U ht₀ i
  change perPolymerWeight S R β (U.fam i) = cylPolymerWeight S β (liftUrsellMember U t₀ i)
  rw [← hproj]
  exact perPolymerWeight_image_eq_cylPolymerWeight S R hp0 β hne hlt

-- ============================================================================
-- Section 3: Forward Projection, Exact Rooted Bijection & Termwise Ursell Sum
-- ============================================================================

/-- Forward projection of a small connected cylinder Ursell family onto `T_R`. -/
def projUrsellFamily {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r)
    (W : SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀)) :
    SmallRootedPerUrsell S R k r where
  fam := fun i => (W.fam i).image (projPlaq S R)
  root_mem := Finset.mem_image.mpr ⟨mkCylPlaqAt r t₀, W.root_mem, projPlaq_mkCylPlaqAt r t₀ ht₀⟩
  mem_nonempty := fun i => (W.mem_nonempty i).image _
  mem_conn := fun i => by
    intro A hAsub hAne hBne
    have hne_i := W.mem_nonempty i
    have hdiam_i : cylTemporalDiam (W.fam i) hne_i < R := by
      have h1 := cylTemporalDiam_le_card S hne_i (W.mem_conn i)
      have h2 : (W.fam i).card ≤ familyTotalSize W.fam := by
        unfold familyTotalSize
        exact Finset.single_le_sum (f := fun j => (W.fam j).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 := W.total_size_le; omega
    have hinj := projPlaq_injOn_of_diam_lt S R hne_i hdiam_i
    let A_cyl : Finset (CylPlaq S) := (W.fam i).filter fun p => projPlaq S R p ∈ A
    have hA_cyl_ne : A_cyl.Nonempty := by
      rcases hAne with ⟨q, hqA⟩
      rcases Finset.mem_image.mp (hAsub hqA) with ⟨p, hpi, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hpi, hqA⟩⟩
    have hB_cyl_ne : (W.fam i \ A_cyl).Nonempty := by
      rcases hBne with ⟨q, hqB⟩
      rcases Finset.mem_sdiff.mp hqB with ⟨hqim, hqNotA⟩
      rcases Finset.mem_image.mp hqim with ⟨p, hpi, rfl⟩
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hpi, fun hpA => hqNotA (Finset.mem_filter.mp hpA).2⟩⟩
    have hshare := W.mem_conn i A_cyl (Finset.filter_subset _ _) hA_cyl_ne hB_cyl_ne
    rw [Finset.not_disjoint_iff] at hshare ⊢
    rcases hshare with ⟨ℓ, hℓA, hℓB⟩
    rcases Finset.mem_biUnion.mp hℓA with ⟨p, hpA, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓB with ⟨q, hqB, hℓq⟩
    have hp_im : projPlaq S R p ∈ A := (Finset.mem_filter.mp hpA).2
    have hqi : q ∈ W.fam i := (Finset.mem_sdiff.mp hqB).1
    have hq_notA : projPlaq S R q ∉ A := fun hqA =>
      (Finset.mem_sdiff.mp hqB).2 (Finset.mem_filter.mpr ⟨hqi, hqA⟩)
    refine ⟨projLink S R ℓ, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨projPlaq S R p, hp_im, ?_⟩
      rw [perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ, hℓp, rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨projPlaq S R q,
        Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨q, hqi, rfl⟩, hq_notA⟩, ?_⟩
      rw [perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ, hℓq, rfl⟩
  fam_conn := fun I hI hJ => by
    rcases W.fam_conn I hI hJ with ⟨i, hi, j, hj, hinc⟩
    rw [cylFamilyIncompat, Finset.not_disjoint_iff] at hinc
    rcases hinc with ⟨ℓ, hℓi, hℓj⟩
    rcases Finset.mem_biUnion.mp hℓi with ⟨p, hpi, hℓp⟩
    rcases Finset.mem_biUnion.mp hℓj with ⟨q, hqj, hℓq⟩
    refine ⟨i, hi, j, hj, ?_⟩
    rw [perFamilyIncompat, Finset.not_disjoint_iff]
    refine ⟨projLink S R ℓ, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨projPlaq S R p, Finset.mem_image.mpr ⟨p, hpi, rfl⟩, ?_⟩
      rw [perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ, hℓp, rfl⟩
    · refine Finset.mem_biUnion.mpr ⟨projPlaq S R q, Finset.mem_image.mpr ⟨q, hqj, rfl⟩, ?_⟩
      rw [perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ, hℓq, rfl⟩
  total_size_le := by
    have hle : familyTotalSize (fun i => (W.fam i).image (projPlaq S R)) ≤ familyTotalSize W.fam :=
      Finset.sum_le_sum fun i _ => Finset.card_image_le
    exact le_trans (Nat.add_le_add_right hle 2) W.total_size_le

lemma projUrsellFamily_liftUrsellFamily {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r)
    (U : SmallRootedPerUrsell S R k r) :
    projUrsellFamily ht₀ (liftUrsellFamily U ht₀) = U := by
  apply SmallRootedPerUrsell.ext
  funext i
  exact liftUrsellMember_image_proj U ht₀ i

lemma liftUrsellFamily_projUrsellFamily {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    {r : PerPlaq S R} {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r)
    (W : SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀)) :
    liftUrsellFamily (projUrsellFamily ht₀ W) ht₀ = W := by
  classical
  have hR := W.three_le_R
  have hU_ne : (cylFamilyUnion W.fam).Nonempty :=
    ⟨mkCylPlaqAt r t₀, mem_cylFamilyUnion_of_mem 0 W.root_mem⟩
  have hU_diam : cylTemporalDiam (cylFamilyUnion W.fam) hU_ne < R := by
    have h1 := cylTemporalDiam_le_card S hU_ne W.union_conn
    have h2 := cylFamilyUnion_card_le_totalSize W.fam
    have h3 := W.total_size_le; omega
  have hinj_plaq := projPlaq_injOn_of_diam_lt S R hU_ne hU_diam
  have hinj_link := projLink_injOn_of_diam_lt S R hU_ne hU_diam
  -- The periodic union equals `(cylFamilyUnion W.fam).image (projPlaq S R)`
  let U_per := perFamilyUnion (projUrsellFamily ht₀ W).fam
  have hU_per_eq : U_per = (cylFamilyUnion W.fam).image (projPlaq S R) := by
    ext p
    simp only [U_per, perFamilyUnion, projUrsellFamily, cylFamilyUnion, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, q, hqi, rfl⟩; exact ⟨q, ⟨i, hqi⟩, rfl⟩
    · rintro ⟨q, ⟨i, hqi⟩, rfl⟩; exact ⟨i, q, hqi, rfl⟩
  have hU_card_lt : U_per.card < R := by
    have h1 := (projUrsellFamily ht₀ W).union_card_add_two_le
    change U_per.card + 2 ≤ R at h1
    omega
  -- Define `τ p hp` as the unique preimage base time in `cylFamilyUnion W.fam`
  have hex_pre : ∀ p ∈ U_per, ∃ q ∈ cylFamilyUnion W.fam, projPlaq S R q = p := by
    intro p hp; rw [hU_per_eq, Finset.mem_image] at hp; exact hp
  let pre : ∀ p, p ∈ U_per → CylPlaq S := fun p hp => Classical.choose (hex_pre p hp)
  have hpre_mem : ∀ p hp, pre p hp ∈ cylFamilyUnion W.fam := fun p hp =>
    (Classical.choose_spec (hex_pre p hp)).1
  have hpre_proj : ∀ p hp, projPlaq S R (pre p hp) = p := fun p hp =>
    (Classical.choose_spec (hex_pre p hp)).2
  have hpre_eq : ∀ q ∈ cylFamilyUnion W.fam, ∀ hp : projPlaq S R q ∈ U_per,
      pre (projPlaq S R q) hp = q := fun q hq hp =>
    hinj_plaq (hpre_mem _ hp) hq (hpre_proj _ hp)
  let τ : ∀ p, p ∈ U_per → ℤ := fun p hp => cylPlaqBaseTime (pre p hp)
  have hrU : r ∈ U_per := mem_perFamilyUnion_of_mem 0 (projUrsellFamily ht₀ W).root_mem
  have hτ_root : τ r hrU = t₀ := by
    unfold τ
    have hr_pre : pre r hrU = mkCylPlaqAt r t₀ :=
      hinj_plaq (hpre_mem r hrU) (mem_cylFamilyUnion_of_mem 0 W.root_mem)
        ((hpre_proj r hrU).trans (projPlaq_mkCylPlaqAt r t₀ ht₀).symm)
    rw [hr_pre, cylPlaqBaseTime_mkCylPlaqAt]
  have hτ_step : ∀ p hp q hq, PerShareLink S R p q → τ q hq = τ p hp + perAdjStep R p q := by
    intro p hp q hq hadj
    rw [PerShareLink, Finset.not_disjoint_iff] at hadj
    rcases hadj with ⟨ℓ, hℓp, hℓq⟩
    rw [← hpre_proj p hp, perPlaqLinks_projPlaq, Finset.mem_image] at hℓp
    rw [← hpre_proj q hq, perPlaqLinks_projPlaq, Finset.mem_image] at hℓq
    rcases hℓp with ⟨ℓ₁, hℓ₁, hproj₁⟩
    rcases hℓq with ⟨ℓ₂, hℓ₂, hproj₂⟩
    have hℓ_eq : ℓ₁ = ℓ₂ :=
      hinj_link (Finset.mem_biUnion.mpr ⟨_, hpre_mem p hp, hℓ₁⟩)
        (Finset.mem_biUnion.mpr ⟨_, hpre_mem q hq, hℓ₂⟩) (hproj₁.trans hproj₂.symm)
    subst hℓ_eq
    -- Since `pre p hp` and `pre q hq` share cylinder link `ℓ₁`, `|τ q hq - τ p hp| ≤ 1`
    have hlink_b : ∀ (u : CylPlaq S) (ℓu : CylLink S), ℓu ∈ cylPlaqLinks S u →
        cylPlaqBaseTime u ≤ cylLinkTime ℓu ∧ cylLinkTime ℓu ≤ cylPlaqBaseTime u + 1 := by
      intro u ℓu hmem
      cases u with
      | spatial t _ =>
        simp only [cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [cylPlaqBaseTime, cylLinkTime]
      | temporal t _ =>
        simp only [cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl <;> simp [cylPlaqBaseTime, cylLinkTime]
    have hb₁ := hlink_b (pre p hp) ℓ₁ hℓ₁
    have hb₂ := hlink_b (pre q hq) ℓ₁ hℓ₂
    have hdiff_le : |τ q hq - τ p hp| ≤ 1 := by
      dsimp only [τ]; rw [abs_le]; constructor <;> omega
    have hmod_p : timeMod R (τ p hp) = perPlaqBaseTime p := by
      have hproj : projPlaq S R (pre p hp) = p := hpre_proj p hp
      have h : timeMod R (cylPlaqBaseTime (pre p hp)) =
          perPlaqBaseTime (projPlaq S R (pre p hp)) := by
        cases pre p hp <;> rfl
      simpa [τ, hproj] using h
    have hmod_q : timeMod R (τ q hq) = perPlaqBaseTime q := by
      have hproj : projPlaq S R (pre q hq) = q := hpre_proj q hq
      have h : timeMod R (cylPlaqBaseTime (pre q hq)) =
          perPlaqBaseTime (projPlaq S R (pre q hq)) := by
        cases pre q hq <;> rfl
      simpa [τ, hproj] using h
    have hstep_mod : timeMod R (τ p hp + perAdjStep R p q) = perPlaqBaseTime q :=
      timeMod_add_finStep hR (perShareLink_baseTime_step (Finset.not_disjoint_iff.mpr
        ⟨projLink S R ℓ₁,
          by rw [← hpre_proj p hp, perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ₁, hℓ₁, rfl⟩,
          by rw [← hpre_proj q hq, perPlaqLinks_projPlaq]; exact Finset.mem_image.mpr ⟨ℓ₁, hℓ₂, rfl⟩⟩))
        hmod_p
    have habs_lt : |τ q hq - (τ p hp + perAdjStep R p q)| < (R : ℤ) := by
      have h1 : |perAdjStep R p q| ≤ 1 := abs_finStep_le_one R _ _
      rw [abs_lt]; rw [abs_le] at hdiff_le h1; constructor <;> omega
    exact timeMod_injective_of_abs_sub_lt habs_lt (hmod_q.trans hstep_mod.symm)
  -- By `reverseLiftTime_unique_of_root`, `τ = reverseLiftTime` on `U_per`!
  have hτ_eq : ∀ p hp, τ p hp =
      reverseLiftTime S R U_per (projUrsellFamily ht₀ W).union_conn r hrU t₀ p hp :=
    reverseLiftTime_unique_of_root hR (projUrsellFamily ht₀ W).union_conn hU_card_lt hrU t₀
      τ hτ_root hτ_step
  have hmk_pre : ∀ (q : CylPlaq S), mkCylPlaqAt (projPlaq S R q) (cylPlaqBaseTime q) = q := by
    intro q; cases q <;> rfl
  ext i q
  simp only [liftUrsellFamily, liftUrsellMember, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [projUrsellFamily, Finset.mem_image] at hp
    rcases hp with ⟨q₀, hq₀, rfl⟩
    have hpU : projPlaq S R q₀ ∈ U_per :=
      mem_perFamilyUnion_of_mem i (Finset.mem_image.mpr ⟨q₀, hq₀, rfl⟩)
    have htime : reverseLiftTime S R U_per (projUrsellFamily ht₀ W).union_conn r hrU t₀
        (projPlaq S R q₀) hpU = cylPlaqBaseTime q₀ := by
      rw [← hτ_eq (projPlaq S R q₀) hpU]
      dsimp only [τ]
      rw [hpre_eq q₀ (mem_cylFamilyUnion_of_mem i hq₀) hpU]
    unfold reverseLiftPlaq
    rw [htime, hmk_pre q₀]
    exact hq₀
  · intro hqi
    have hpU : projPlaq S R q ∈ U_per :=
      mem_perFamilyUnion_of_mem i (Finset.mem_image.mpr ⟨q, hqi, rfl⟩)
    refine ⟨projPlaq S R q, Finset.mem_image.mpr ⟨q, hqi, rfl⟩, ?_⟩
    have htime : reverseLiftTime S R U_per (projUrsellFamily ht₀ W).union_conn r hrU t₀
        (projPlaq S R q) hpU = cylPlaqBaseTime q := by
      rw [← hτ_eq (projPlaq S R q) hpU]
      dsimp only [τ]
      rw [hpre_eq q (mem_cylFamilyUnion_of_mem i hqi) hpU]
    unfold reverseLiftPlaq
    rw [htime, hmk_pre q]

/-- **MAIN THEOREM 3 (Exact Rooted Bijection — Multiplicity `1` per Fundamental-Domain Anchor):**
For every `S : SpatialSlice`, every `R` (`[NeZero R]`), every `k ≥ 1`, every root `r : PerPlaq S R`,
and every anchor `t₀ : ℤ` with `timeMod R t₀ = perPlaqBaseTime r` (in particular the unique
fundamental-domain anchor `t₀ = (perPlaqBaseTime r).val ∈ [0, R - 1]`):
  `SmallRootedPerUrsell S R k r ≃ SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀)`. -/
def rootedSmallUrsellEquiv {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    (r : PerPlaq S R) {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r) :
    SmallRootedPerUrsell S R k r ≃ SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀) where
  toFun U := liftUrsellFamily U ht₀
  invFun W := projUrsellFamily ht₀ W
  left_inv U := projUrsellFamily_liftUrsellFamily ht₀ U
  right_inv W := liftUrsellFamily_projUrsellFamily ht₀ W

/-- **MAIN THEOREM 4 (Exact Termwise Equality of Rooted Small Ursell Sums):**
For ANY finite set `F` of small connected periodic Ursell families rooted at `r`, ANY coupling `β : ℝ`,
and ANY graph-dependent Ursell function `φ : (Fin k → Fin k → Prop) → ℝ`:
  `∑ U ∈ F, φ (perFamilyIncompat S R U.fam) * ∏ i, perPolymerWeight S R β (U.fam i) =
     ∑ W ∈ F.image (rootedSmallUrsellEquiv r ht₀),
       φ (cylFamilyIncompat S W.fam) * ∏ i, cylPolymerWeight S β (W.fam i)`. -/
theorem rootedSmallUrsell_termwise_sum_eq {S : SpatialSlice} {R : ℕ} [NeZero R] {k : ℕ} [NeZero k]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    (r : PerPlaq S R) {t₀ : ℤ} (ht₀ : timeMod R t₀ = perPlaqBaseTime r)
    (φ : (Fin k → Fin k → Prop) → ℝ)
    [DecidableEq (SmallRootedPerUrsell S R k r)]
    [DecidableEq (SmallRootedCylUrsell S R k (mkCylPlaqAt r t₀))]
    (F : Finset (SmallRootedPerUrsell S R k r)) :
    ∑ U ∈ F, φ (perFamilyIncompat S R U.fam) *
        ∏ i : Fin k, perPolymerWeight S R β (U.fam i) =
      ∑ W ∈ F.image (rootedSmallUrsellEquiv r ht₀),
        φ (cylFamilyIncompat S W.fam) *
          ∏ i : Fin k, cylPolymerWeight S β (W.fam i) := by
  rw [Finset.sum_image (fun U₁ _ U₂ _ h => (rootedSmallUrsellEquiv r ht₀).injective h)]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hgraph : perFamilyIncompat S R U.fam =
      cylFamilyIncompat S (rootedSmallUrsellEquiv r ht₀ U).fam := by
    funext i j
    exact propext (liftUrsellMember_incompat_iff U ht₀ i j)
  rw [hgraph, liftUrsellFamily_prod_activity_eq hp0 β U ht₀]
  rfl

end MathIR.YM.SU2PeriodicUrsellFamilyLift

#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.perFamilyUnion_card_le_totalSize
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.perFamilyUnion_perLinkConnected
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.cylFamilyUnion_cylLinkConnected
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.liftUrsellMember_incompat_iff
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.liftUrsellFamily_prod_activity_eq
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.projUrsellFamily_liftUrsellFamily
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.liftUrsellFamily_projUrsellFamily
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.rootedSmallUrsellEquiv
#print axioms MathIR.YM.SU2PeriodicUrsellFamilyLift.rootedSmallUrsell_termwise_sum_eq
