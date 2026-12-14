/-
  MathIR/YM/SU2PeriodicPolymerPartitionBridge.lean

  Exact Connected-Component Polymer Partition Identity on `PerPlaq S R`
  and Complex Activity-Scaled Polymer Polynomial (`leanprover/lean4:v4.32.0`,
  targeted Mathlib imports only, zero `sorry`, zero `admit`, zero `axiom`,
  zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]`).

  Directly reuses `SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight_factorize_finset`
  and `SU2MultiPlaquetteHaarPolymer.wilsonZ_div_c0_pow_eq_sum_powerset` to prove:
  1. Exact link-disjoint factorization of `perPolymerWeight` on `PerPlaq S R`.
  2. Link-connected component decomposition of any subset `A ⊆ Λ ⊆ PerPlaq S R`
     into pairwise link-disjoint `PerLinkConnected` polymers.
  3. Exact periodic polymer partition function identity:
       `wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R))`
       `  / (wilsonCharCoeff β 0) ^ Λ.card`
       `= polymerZ (perPolymerIncompat S R) (perPolymerWeight S R β) (perPolymers S R Λ)`.
  4. Unconditional specialization to the 4D spatial-torus periodic lattice `spatialTorus3D L`.
  5. Complex activity-scaled polymer polynomial `complexPolymerZ` (entire in `z : ℂ`,
     equal to `1` at `z = 0` and to the exact partition ratio at `z = 1`).

  Explicit scope boundary:
  - This module proves the exact finite-volume partition-function identity and
    complex-scaled polynomial representation ONLY. Any `log Z` expansion,
    Kotecký–Preiss zero-freeness, or Cauchy total-size tail bound is kept in a
    separate downstream module.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathIR.YM.SU2PeriodicReverseClusterLiftBridge

noncomputable section

namespace MathIR.YM.SU2PeriodicPolymerPartition

open scoped BigOperators
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicReverseClusterLift

-- ============================================================================
-- Section 1: Exact Link-Disjoint Factorization on `PerPlaq S R`
-- ============================================================================

/-- `plaqLinks` of `perPlaqToPlaq S R p` coincides identically with `perPlaqLinks S R p`. -/
lemma plaqLinks_perPlaqToPlaq (S : SpatialSlice) (R : ℕ) [NeZero R] (p : PerPlaq S R) :
    plaqLinks (perPlaqToPlaq S R p) = perPlaqLinks S R p := by
  cases p <;> rfl

/-- The support links of `Γ.image (perPlaqToPlaq S R)` equal `perSupportLinks S R Γ`. -/
lemma biUnion_plaqLinks_image_perPlaqToPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    (Γ : Finset (PerPlaq S R)) :
    (Γ.image (perPlaqToPlaq S R)).biUnion plaqLinks = perSupportLinks S R Γ := by
  classical
  ext ℓ
  simp only [perSupportLinks, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hℓ⟩
    exact ⟨p, hp, plaqLinks_perPlaqToPlaq S R p ▸ hℓ⟩
  · rintro ⟨p, hp, hℓ⟩
    exact ⟨perPlaqToPlaq S R p, ⟨p, hp, rfl⟩, (plaqLinks_perPlaqToPlaq S R p).symm ▸ hℓ⟩

/-- Every periodic plaquette has nonempty boundary link set. -/
lemma perPlaqLinks_nonempty (S : SpatialSlice) (R : ℕ) [NeZero R] (p : PerPlaq S R) :
    (perPlaqLinks S R p).Nonempty := by
  cases p with
  | spatial t q => exact ⟨.spatial t (S.p0 q), by simp [perPlaqLinks]⟩
  | temporal t e => exact ⟨.spatial t e, by simp [perPlaqLinks]⟩

/-- Every nonempty periodic plaquette subset has nonempty support link set. -/
lemma perSupportLinks_nonempty {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} (hne : Γ.Nonempty) :
    (perSupportLinks S R Γ).Nonempty := by
  rcases hne with ⟨p, hp⟩
  rcases perPlaqLinks_nonempty S R p with ⟨ℓ, hℓ⟩
  exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨p, hp, hℓ⟩⟩

/-- **Exact Link-Disjoint Factorization on `PerPlaq S R`:**
Directly reuses `SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight_factorize_finset`. -/
theorem perPolymerWeight_factorize_finset (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    (𝒞 : Finset (Finset (PerPlaq S R)))
    (hdisj : ∀ Γ₁ ∈ 𝒞, ∀ Γ₂ ∈ 𝒞, Γ₁ ≠ Γ₂ →
      Disjoint (perSupportLinks S R Γ₁) (perSupportLinks S R Γ₂)) :
    perPolymerWeight S R β (𝒞.biUnion id) =
      ∏ Γ ∈ 𝒞, perPolymerWeight S R β Γ := by
  classical
  have hinj_plaq : Function.Injective (perPlaqToPlaq S R) := perPlaqToPlaq_injective S R hp0
  have hinj_img : Function.Injective (fun Γ : Finset (PerPlaq S R) => Γ.image (perPlaqToPlaq S R)) := by
    intro Γ₁ Γ₂ h
    dsimp only at h
    ext p
    have hmem : perPlaqToPlaq S R p ∈ Γ₁.image (perPlaqToPlaq S R) ↔
        perPlaqToPlaq S R p ∈ Γ₂.image (perPlaqToPlaq S R) := by rw [h]
    simp only [Finset.mem_image] at hmem
    constructor
    · intro hp
      rcases hmem.mp ⟨p, hp, rfl⟩ with ⟨q, hq, hqp⟩
      exact hinj_plaq hqp ▸ hq
    · intro hp
      rcases hmem.mpr ⟨p, hp, rfl⟩ with ⟨q, hq, hqp⟩
      exact hinj_plaq hqp ▸ hq
  let emb : Finset (PerPlaq S R) → Finset (Plaq (perSrc S R) (perDst S R)) :=
    fun Γ => Γ.image (perPlaqToPlaq S R)
  have hbiUnion_eq : (𝒞.biUnion id).image (perPlaqToPlaq S R) = (𝒞.image emb).biUnion id := by
    ext q
    simp only [emb, Finset.mem_image, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨p, ⟨Γ, hΓ, hpΓ⟩, rfl⟩
      exact ⟨Γ.image (perPlaqToPlaq S R), ⟨Γ, hΓ, rfl⟩, Finset.mem_image.mpr ⟨p, hpΓ, rfl⟩⟩
    · rintro ⟨_, ⟨Γ, hΓ, rfl⟩, hq⟩
      rcases Finset.mem_image.mp hq with ⟨p, hpΓ, rfl⟩
      exact ⟨p, ⟨Γ, hΓ, hpΓ⟩, rfl⟩
  have hdisj_emb : ∀ Δ₁ ∈ 𝒞.image emb, ∀ Δ₂ ∈ 𝒞.image emb, Δ₁ ≠ Δ₂ →
      Disjoint (Δ₁.biUnion plaqLinks) (Δ₂.biUnion plaqLinks) := by
    intro Δ₁ h₁ Δ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨Γ₁, hΓ₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨Γ₂, hΓ₂, rfl⟩
    have hneΓ : Γ₁ ≠ Γ₂ := fun heq => hne (heq ▸ rfl)
    rw [biUnion_plaqLinks_image_perPlaqToPlaq, biUnion_plaqLinks_image_perPlaqToPlaq]
    exact hdisj Γ₁ hΓ₁ Γ₂ hΓ₂ hneΓ
  unfold perPolymerWeight
  rw [hbiUnion_eq, nonAbelianPolymerWeight_factorize_finset β (𝒞.image emb) hdisj_emb]
  rw [Finset.prod_image (fun Γ₁ _ Γ₂ _ h => hinj_img h)]

-- ============================================================================
-- Section 2: Link-Connected Components & Polymer Incompatibility on `PerPlaq`
-- ============================================================================

/-- Polymer incompatibility on `PerPlaq S R`: two clusters are incompatible iff their
periodic support link sets intersect. -/
def perPolymerIncompat (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ₁ Γ₂ : Finset (PerPlaq S R)) : Prop :=
  ¬ Disjoint (perSupportLinks S R Γ₁) (perSupportLinks S R Γ₂)

lemma perPolymerIncompat_symm (S : SpatialSlice) (R : ℕ) [NeZero R]
    {Γ₁ Γ₂ : Finset (PerPlaq S R)}
    (h : perPolymerIncompat S R Γ₁ Γ₂) : perPolymerIncompat S R Γ₂ Γ₁ :=
  fun hd => h hd.symm

/-- The finite set of periodic polymers inside a finite plaquette region `Λ : Finset (PerPlaq S R)`:
nonempty, link-connected subsets of `Λ`. -/
def perPolymers (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Λ : Finset (PerPlaq S R)) : Finset (Finset (PerPlaq S R)) := by
  classical
  exact Λ.powerset.filter fun Γ => PerLinkConnected S R Γ ∧ Γ.Nonempty

lemma mem_perPolymers_iff (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Λ Γ : Finset (PerPlaq S R)) :
    Γ ∈ perPolymers S R Λ ↔ Γ ⊆ Λ ∧ PerLinkConnected S R Γ ∧ Γ.Nonempty := by
  classical
  unfold perPolymers
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Link-sharing adjacency between two periodic plaquettes: they share at least one link. -/
def PerPlaqAdj (S : SpatialSlice) (R : ℕ) [NeZero R] (p q : PerPlaq S R) : Prop :=
  ¬ Disjoint (perPlaqLinks S R p) (perPlaqLinks S R q)

lemma PerPlaqAdj.symm {S : SpatialSlice} {R : ℕ} [NeZero R] {p q : PerPlaq S R}
    (h : PerPlaqAdj S R p q) : PerPlaqAdj S R q p :=
  fun hd => h hd.symm

/-- A link-sharing path in `A : Finset (PerPlaq S R)` from `u` to `v` with intermediate/final
vertices `L`. -/
def PerPathIn (S : SpatialSlice) (R : ℕ) [NeZero R] (A : Finset (PerPlaq S R)) :
    PerPlaq S R → PerPlaq S R → List (PerPlaq S R) → Prop
  | u, v, [] => u ∈ A ∧ u = v
  | u, v, w :: rest => u ∈ A ∧ w ∈ A ∧ PerPlaqAdj S R u w ∧ PerPathIn S R A w v rest

lemma PerPathIn.append {S : SpatialSlice} {R : ℕ} [NeZero R] {A : Finset (PerPlaq S R)}
    {u v w : PerPlaq S R} {L₁ L₂ : List (PerPlaq S R)}
    (h₁ : PerPathIn S R A u v L₁) (h₂ : PerPathIn S R A v w L₂) :
    PerPathIn S R A u w (L₁ ++ L₂) := by
  induction L₁ generalizing u with
  | nil =>
    rcases h₁ with ⟨_, rfl⟩
    exact h₂
  | cons x rest ih =>
    rcases h₁ with ⟨hu, hx, hadj, hrest⟩
    exact ⟨hu, hx, hadj, ih hrest⟩

lemma PerPathIn.reverse_exists {S : SpatialSlice} {R : ℕ} [NeZero R] {A : Finset (PerPlaq S R)}
    {u v : PerPlaq S R} {L : List (PerPlaq S R)}
    (h : PerPathIn S R A u v L) : ∃ L', PerPathIn S R A v u L' := by
  induction L generalizing u with
  | nil =>
    rcases h with ⟨hu, rfl⟩
    exact ⟨[], hu, rfl⟩
  | cons x rest ih =>
    rcases h with ⟨hu, hx, hadj, hrest⟩
    rcases ih hrest with ⟨L', hL'⟩
    exact ⟨L' ++ [u], hL'.append ⟨hx, hu, hadj.symm, hu, rfl⟩⟩

lemma PerPathIn.mono {S : SpatialSlice} {R : ℕ} [NeZero R] {A B : Finset (PerPlaq S R)}
    (hAB : A ⊆ B) {u v : PerPlaq S R} {L : List (PerPlaq S R)}
    (h : PerPathIn S R A u v L) : PerPathIn S R B u v L := by
  induction L generalizing u with
  | nil =>
    rcases h with ⟨hu, rfl⟩
    exact ⟨hAB hu, rfl⟩
  | cons x rest ih =>
    rcases h with ⟨hu, hx, hadj, hrest⟩
    exact ⟨hAB hu, hAB hx, hadj, ih hrest⟩

/-- A path in `A` from `u ∈ B` to `v ∈ A \ B` must cross from `B` to `A \ B` across a shared link. -/
lemma PerPathIn.crosses_cut {S : SpatialSlice} {R : ℕ} [NeZero R]
    {A B : Finset (PerPlaq S R)} {u v : PerPlaq S R} {L : List (PerPlaq S R)}
    (h : PerPathIn S R A u v L) (huB : u ∈ B) (hvNotB : v ∉ B) :
    ¬ Disjoint (perSupportLinks S R B) (perSupportLinks S R (A \ B)) := by
  induction L generalizing u with
  | nil =>
    rcases h with ⟨_, rfl⟩
    exact absurd huB hvNotB
  | cons w rest ih =>
    rcases h with ⟨_, hwA, hadj, hrest⟩
    by_cases hwB : w ∈ B
    · exact ih hrest hwB
    · rw [PerPlaqAdj, Finset.not_disjoint_iff] at hadj
      rw [Finset.not_disjoint_iff]
      rcases hadj with ⟨ℓ, hℓu, hℓw⟩
      exact ⟨ℓ, Finset.mem_biUnion.mpr ⟨u, huB, hℓu⟩,
        Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwA, hwB⟩, hℓw⟩⟩

/-- Link-connected component of `p` inside `A : Finset (PerPlaq S R)`. -/
def perLinkComponent (S : SpatialSlice) (R : ℕ) [NeZero R]
    (A : Finset (PerPlaq S R)) (p : PerPlaq S R) : Finset (PerPlaq S R) := by
  classical
  exact A.filter fun q => ∃ L, PerPathIn S R A p q L

/-- The set of all link-connected components of `A : Finset (PerPlaq S R)`. -/
def perLinkComponents (S : SpatialSlice) (R : ℕ) [NeZero R]
    (A : Finset (PerPlaq S R)) : Finset (Finset (PerPlaq S R)) := by
  classical
  exact A.image (perLinkComponent S R A)

lemma mem_perLinkComponent_self {S : SpatialSlice} {R : ℕ} [NeZero R]
    {A : Finset (PerPlaq S R)} {p : PerPlaq S R} (hp : p ∈ A) :
    p ∈ perLinkComponent S R A p := by
  classical
  unfold perLinkComponent
  exact Finset.mem_filter.mpr ⟨hp, [], hp, rfl⟩

lemma perLinkComponent_subset (S : SpatialSlice) (R : ℕ) [NeZero R]
    (A : Finset (PerPlaq S R)) (p : PerPlaq S R) :
    perLinkComponent S R A p ⊆ A := by
  classical
  exact Finset.filter_subset _ A

lemma perLinkComponent_eq_of_mem {S : SpatialSlice} {R : ℕ} [NeZero R]
    {A : Finset (PerPlaq S R)} {p q : PerPlaq S R}
    (hq : q ∈ perLinkComponent S R A p) :
    perLinkComponent S R A q = perLinkComponent S R A p := by
  classical
  simp only [perLinkComponent, Finset.mem_filter] at hq
  rcases hq with ⟨_, Lpq, hLpq⟩
  rcases hLpq.reverse_exists with ⟨Lqp, hLqp⟩
  ext x
  simp only [perLinkComponent, Finset.mem_filter]
  constructor
  · rintro ⟨hxA, Lqx, hLqx⟩
    exact ⟨hxA, Lpq ++ Lqx, hLpq.append hLqx⟩
  · rintro ⟨hxA, Lpx, hLpx⟩
    exact ⟨hxA, Lqp ++ Lpx, hLqp.append hLpx⟩

/-- Every link-connected component is `PerLinkConnected` (cut-connected). -/
lemma perLinkComponent_perLinkConnected {S : SpatialSlice} {R : ℕ} [NeZero R]
    {A : Finset (PerPlaq S R)} {p : PerPlaq S R} :
    PerLinkConnected S R (perLinkComponent S R A p) := by
  classical
  intro B hBsub hBne hCne
  rcases hBne with ⟨x, hxB⟩
  rcases hCne with ⟨y, hyC⟩
  rcases Finset.mem_sdiff.mp hyC with ⟨hyComp, hyNotB⟩
  have hxComp : x ∈ perLinkComponent S R A p := hBsub hxB
  simp only [perLinkComponent, Finset.mem_filter] at hxComp hyComp
  rcases hxComp with ⟨_, Lx, hLx⟩
  rcases hyComp with ⟨_, Ly, hLy⟩
  rcases hLx.reverse_exists with ⟨Lx_rev, hLx_rev⟩
  have hpathA : PerPathIn S R A x y (Lx_rev ++ Ly) := hLx_rev.append hLy
  -- Lift the path in `A` to a path inside `perLinkComponent S R A p`
  have hlift : ∀ (u v : PerPlaq S R) (L : List (PerPlaq S R)),
      PerPathIn S R A u v L → (∃ L₀, PerPathIn S R A p u L₀) →
      PerPathIn S R (perLinkComponent S R A p) u v L := by
    intro u v L
    induction L generalizing u with
    | nil =>
      rintro ⟨huA, rfl⟩ hu_reach
      exact ⟨Finset.mem_filter.mpr ⟨huA, hu_reach⟩, rfl⟩
    | cons w rest ih =>
      rintro ⟨huA, hwA, hadj, hrest⟩ ⟨L₀, hL₀⟩
      have hw_reach : ∃ L₁, PerPathIn S R A p w L₁ :=
        ⟨L₀ ++ [w], hL₀.append ⟨huA, hwA, hadj, hwA, rfl⟩⟩
      exact ⟨Finset.mem_filter.mpr ⟨huA, L₀, hL₀⟩, Finset.mem_filter.mpr ⟨hwA, hw_reach⟩,
        hadj, ih w hrest hw_reach⟩
  exact (hlift x y (Lx_rev ++ Ly) hpathA ⟨Lx, hLx⟩).crosses_cut hxB hyNotB

/-- Cut-connectivity `PerLinkConnected` implies reachability by `PerPathIn`. -/
lemma perLinkConnected_mem_perLinkComponent {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Γ : Finset (PerPlaq S R)} (hconn : PerLinkConnected S R Γ)
    {p q : PerPlaq S R} (hp : p ∈ Γ) (hq : q ∈ Γ) :
    q ∈ perLinkComponent S R Γ p := by
  classical
  by_contra hqNot
  have hsub : perLinkComponent S R Γ p ⊆ Γ := perLinkComponent_subset S R Γ p
  have hAne : (perLinkComponent S R Γ p).Nonempty := ⟨p, mem_perLinkComponent_self hp⟩
  have hBne : (Γ \ perLinkComponent S R Γ p).Nonempty := ⟨q, Finset.mem_sdiff.mpr ⟨hq, hqNot⟩⟩
  have hshare := hconn (perLinkComponent S R Γ p) hsub hAne hBne
  rw [Finset.not_disjoint_iff] at hshare
  rcases hshare with ⟨ℓ, hℓA, hℓB⟩
  rcases Finset.mem_biUnion.mp hℓA with ⟨u, huA, hℓu⟩
  rcases Finset.mem_biUnion.mp hℓB with ⟨v, hvB, hℓv⟩
  rcases Finset.mem_sdiff.mp hvB with ⟨hvΓ, hvNotA⟩
  simp only [perLinkComponent, Finset.mem_filter] at huA
  rcases huA with ⟨huΓ, Lu, hLu⟩
  have hadj : PerPlaqAdj S R u v := Finset.not_disjoint_iff.mpr ⟨ℓ, hℓu, hℓv⟩
  have hvIn : v ∈ perLinkComponent S R Γ p :=
    Finset.mem_filter.mpr ⟨hvΓ, Lu ++ [v], hLu.append ⟨huΓ, hvΓ, hadj, hvΓ, rfl⟩⟩
  exact hvNotA hvIn

lemma perLinkComponents_mem_perPolymers {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Λ A : Finset (PerPlaq S R)} (hA : A ⊆ Λ) :
    perLinkComponents S R A ⊆ perPolymers S R Λ := by
  classical
  intro Γ hΓ
  rcases Finset.mem_image.mp hΓ with ⟨p, hp, rfl⟩
  rw [mem_perPolymers_iff]
  exact ⟨Finset.Subset.trans (perLinkComponent_subset S R A p) hA,
    perLinkComponent_perLinkConnected, ⟨p, mem_perLinkComponent_self hp⟩⟩

lemma perLinkComponents_compatible {S : SpatialSlice} {R : ℕ} [NeZero R]
    (A : Finset (PerPlaq S R)) :
    IsCompatibleSet (perPolymerIncompat S R) (perLinkComponents S R A) := by
  classical
  intro Γ₁ h₁ Γ₂ h₂ hne hinc
  rw [perPolymerIncompat, Finset.not_disjoint_iff] at hinc
  rcases hinc with ⟨ℓ, hℓ₁, hℓ₂⟩
  rcases Finset.mem_biUnion.mp hℓ₁ with ⟨p, hpΓ₁, hℓp⟩
  rcases Finset.mem_biUnion.mp hℓ₂ with ⟨q, hqΓ₂, hℓq⟩
  rcases Finset.mem_image.mp h₁ with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨r₂, _, rfl⟩
  have hpA : p ∈ A := perLinkComponent_subset S R A r₁ hpΓ₁
  have hqA : q ∈ A := perLinkComponent_subset S R A r₂ hqΓ₂
  have hadj : PerPlaqAdj S R p q := Finset.not_disjoint_iff.mpr ⟨ℓ, hℓp, hℓq⟩
  have hq_in_p : q ∈ perLinkComponent S R A p :=
    Finset.mem_filter.mpr ⟨hqA, [q], hpA, hqA, hadj, hqA, rfl⟩
  have heq : perLinkComponent S R A r₁ = perLinkComponent S R A r₂ := by
    rw [← perLinkComponent_eq_of_mem hpΓ₁, ← perLinkComponent_eq_of_mem hqΓ₂,
      perLinkComponent_eq_of_mem hq_in_p]
  exact hne heq

lemma perLinkComponents_biUnion_eq {S : SpatialSlice} {R : ℕ} [NeZero R]
    (A : Finset (PerPlaq S R)) :
    (perLinkComponents S R A).biUnion id = A := by
  classical
  ext p
  simp only [perLinkComponents, Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨r, _, rfl⟩, hp⟩
    exact perLinkComponent_subset S R A r hp
  · intro hp
    exact ⟨perLinkComponent S R A p, ⟨p, hp, rfl⟩, mem_perLinkComponent_self hp⟩

lemma perLinkComponents_of_compatible_biUnion {S : SpatialSlice} {R : ℕ} [NeZero R]
    {Λ : Finset (PerPlaq S R)} {𝒞 : Finset (Finset (PerPlaq S R))}
    (h𝒞_sub : 𝒞 ⊆ perPolymers S R Λ)
    (h𝒞_compat : IsCompatibleSet (perPolymerIncompat S R) 𝒞) :
    perLinkComponents S R (𝒞.biUnion id) = 𝒞 := by
  classical
  let A := 𝒞.biUnion id
  have hcomp_eq : ∀ Γ ∈ 𝒞, ∀ p ∈ Γ, perLinkComponent S R A p = Γ := by
    intro Γ hΓ p hpΓ
    have hΓ_conn : PerLinkConnected S R Γ :=
      ((mem_perPolymers_iff S R Λ Γ).mp (h𝒞_sub hΓ)).2.1
    have hΓ_sub : Γ ⊆ A := fun x hx => Finset.mem_biUnion.mpr ⟨Γ, hΓ, hx⟩
    ext q
    simp only [perLinkComponent, Finset.mem_filter]
    constructor
    · rintro ⟨_, L, hL⟩
      have hstay : ∀ (u v : PerPlaq S R) (L : List (PerPlaq S R)),
          PerPathIn S R A u v L → u ∈ Γ → v ∈ Γ := by
        intro u v L
        induction L generalizing u with
        | nil => rintro ⟨_, rfl⟩ hu; exact hu
        | cons w rest ih =>
          rintro ⟨_, hwA, hadj, hrest⟩ hu
          rcases Finset.mem_biUnion.mp hwA with ⟨Γ', hΓ', hwΓ'⟩
          have hΓ_eq : Γ = Γ' := by
            by_contra hne
            rw [PerPlaqAdj, Finset.not_disjoint_iff] at hadj
            rcases hadj with ⟨ℓ, hℓu, hℓw⟩
            exact h𝒞_compat Γ hΓ Γ' hΓ' hne
              (Finset.not_disjoint_iff.mpr ⟨ℓ, Finset.mem_biUnion.mpr ⟨u, hu, hℓu⟩,
                Finset.mem_biUnion.mpr ⟨w, hwΓ', hℓw⟩⟩)
          subst hΓ_eq
          exact ih w hrest hwΓ'
      exact hstay p q L hL hpΓ
    · intro hqΓ
      have hmem := perLinkConnected_mem_perLinkComponent hΓ_conn hpΓ hqΓ
      simp only [perLinkComponent, Finset.mem_filter] at hmem
      rcases hmem with ⟨_, L, hL⟩
      exact ⟨hΓ_sub hqΓ, L, hL.mono hΓ_sub⟩
  ext Γ
  constructor
  · intro hΓ
    rcases Finset.mem_image.mp hΓ with ⟨p, hpA, rfl⟩
    rcases Finset.mem_biUnion.mp hpA with ⟨Γ', hΓ', hpΓ'⟩
    rw [hcomp_eq Γ' hΓ' p hpΓ']
    exact hΓ'
  · intro hΓ
    obtain ⟨p, hpΓ⟩ := ((mem_perPolymers_iff S R Λ Γ).mp (h𝒞_sub hΓ)).2.2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_biUnion.mpr ⟨Γ, hΓ, hpΓ⟩, hcomp_eq Γ hΓ p hpΓ⟩

-- ============================================================================
-- Section 3: Exact Connected-Component Polymer Partition Identity on `PerPlaq`
-- ============================================================================

/-- Reindex the regional Wilson expansion by its intrinsic periodic faces. -/
theorem perWilsonZ_div_c0_pow_eq_perWeight_sum (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    (hp0 : Function.Injective S.p0) (Λ : Finset (PerPlaq S R)) (β : ℝ) :
    wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R)) /
        (wilsonCharCoeff β 0) ^ Λ.card =
      ∑ A ∈ Λ.powerset, perPolymerWeight S R β A := by
  classical
  have hinj_plaq : Function.Injective (perPlaqToPlaq S R) := perPlaqToPlaq_injective S R hp0
  have hcard : (Λ.image (perPlaqToPlaq S R)).card = Λ.card :=
    Finset.card_image_of_injective Λ hinj_plaq
  rw [← hcard, perWilsonZ_div_c0_pow_eq_sum_powerset]
  -- Step 1: Bijection `A ↦ A.image (perPlaqToPlaq S R)` between `Λ.powerset` and
  -- `(Λ.image (perPlaqToPlaq S R)).powerset`.
  have hstep1 :
      (∑ T ∈ (Λ.image (perPlaqToPlaq S R)).powerset, nonAbelianPolymerWeight β T) =
      ∑ A ∈ Λ.powerset, perPolymerWeight S R β A := by
    symm
    refine Finset.sum_nbij (fun A => A.image (perPlaqToPlaq S R)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powerset] at hA ⊢
      exact Finset.image_subset_image hA
    · intro A₁ _ A₂ _ h
      dsimp only at h
      ext p
      have hmem : perPlaqToPlaq S R p ∈ A₁.image (perPlaqToPlaq S R) ↔
          perPlaqToPlaq S R p ∈ A₂.image (perPlaqToPlaq S R) := by rw [h]
      simp only [Finset.mem_image] at hmem
      constructor
      · intro hp; rcases hmem.mp ⟨p, hp, rfl⟩ with ⟨q, hq, hqp⟩; exact hinj_plaq hqp ▸ hq
      · intro hp; rcases hmem.mpr ⟨p, hp, rfl⟩ with ⟨q, hq, hqp⟩; exact hinj_plaq hqp ▸ hq
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powerset] at hT
      let A := Λ.filter fun p => perPlaqToPlaq S R p ∈ T
      refine ⟨A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
      ext q
      simp only [A, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpT⟩, rfl⟩; exact hpT
      · intro hqT
        rcases Finset.mem_image.mp (hT hqT) with ⟨p, hpΛ, rfl⟩
        exact ⟨p, ⟨hpΛ, hqT⟩, rfl⟩
    · intro A _
      unfold perPolymerWeight
      convert rfl
  exact hstep1

private theorem perComponent_sum {K : Type*} (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)] (Λ : Finset (PerPlaq S R))
    (f : Finset (PerPlaq S R) → K) (g : Finset (Finset (PerPlaq S R)) → K)
    [AddCommMonoid K] (hg : ∀ A, f A = g (perLinkComponents S R A)) :
    (∑ A ∈ Λ.powerset, f A) =
      ∑ C ∈ (perPolymers S R Λ).powerset.filter
        (IsCompatibleSet (perPolymerIncompat S R)), g C := by
  classical
  -- Step 2: Bijection `A ↦ perLinkComponents S R A` between `Λ.powerset` and compatible
  -- polymer collections in `(perPolymers S R Λ).powerset.filter (IsCompatibleSet ...)`.
  refine Finset.sum_nbij (fun A => perLinkComponents S R A) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Finset.mem_powerset] at hA
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (perLinkComponents_mem_perPolymers hA),
        perLinkComponents_compatible A⟩
  · intro A₁ _ A₂ _ h
    dsimp only at h
    rw [← perLinkComponents_biUnion_eq (S := S) (R := R) A₁,
      ← perLinkComponents_biUnion_eq (S := S) (R := R) A₂, h]
  · intro 𝒞 h𝒞
    rw [Finset.mem_coe] at h𝒞
    rcases Finset.mem_filter.mp h𝒞 with ⟨h𝒞_sub, h𝒞_compat⟩
    rw [Finset.mem_powerset] at h𝒞_sub
    refine ⟨𝒞.biUnion id, Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_),
      perLinkComponents_of_compatible_biUnion h𝒞_sub h𝒞_compat⟩
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨Γ, hΓ, hpΓ⟩
    exact ((mem_perPolymers_iff S R Λ Γ).mp (h𝒞_sub hΓ)).1 hpΓ
  · intro A _
    exact hg A

/-- **MAIN THEOREM 1 (Exact Connected-Component Polymer Partition Identity on `PerPlaq S R`):**
For EVERY spatial slice `S` with injective `S.p0`, EVERY temporal period `R` (`[NeZero R]`),
EVERY finite periodic plaquette region `Λ : Finset (PerPlaq S R)`, and EVERY `β : ℝ`:
  `wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R))`
  `  / (wilsonCharCoeff β 0) ^ Λ.card`
  `= polymerZ (perPolymerIncompat S R) (perPolymerWeight S R β) (perPolymers S R Λ)`.

Directly reuses `SU2MultiPlaquetteHaarPolymer.wilsonZ_div_c0_pow_eq_sum_powerset` and
`SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight_factorize_finset`. -/
theorem perWilsonZ_div_c0_pow_eq_polymerZ (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0) (Λ : Finset (PerPlaq S R)) (β : ℝ) :
    wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R)) /
        (wilsonCharCoeff β 0) ^ Λ.card =
      polymerZ (perPolymerIncompat S R) (perPolymerWeight S R β) (perPolymers S R Λ) := by
  classical
  rw [perWilsonZ_div_c0_pow_eq_perWeight_sum S R hp0 Λ β]
  unfold polymerZ
  apply perComponent_sum
  intro A
  have hdisj : ∀ Γ₁ ∈ perLinkComponents S R A, ∀ Γ₂ ∈ perLinkComponents S R A,
      Γ₁ ≠ Γ₂ → Disjoint (perSupportLinks S R Γ₁) (perSupportLinks S R Γ₂) := by
    intro Γ₁ h₁ Γ₂ h₂ hne
    by_contra hnd
    exact perLinkComponents_compatible A Γ₁ h₁ Γ₂ h₂ hne hnd
  have hfact := perPolymerWeight_factorize_finset S R hp0 β (perLinkComponents S R A) hdisj
  rw [perLinkComponents_biUnion_eq] at hfact
  exact hfact

/-- **Corollary (Spatial 3D Torus `spatialTorus3D L × T_R`):**
Unconditional exact connected-component polymer partition identity on all periodic plaquettes
of `spatialTorus3D L × T_R` (every `L ≥ 1`, every `R ≥ 1`, every `β : ℝ`). -/
theorem spatialTorus3D_perWilsonZ_div_c0_pow_eq_polymerZ
    (L R : ℕ) [NeZero L] [NeZero R]
    [DecidableEq (Plaq (perSrc (spatialTorus3D L) R) (perDst (spatialTorus3D L) R))]
    [DecidableRel (perPolymerIncompat (spatialTorus3D L) R)]
    (β : ℝ) :
    wilsonZ (prodHaar (PerLink (spatialTorus3D L) R) su2HaarOnSU2) β
        ((Finset.univ : Finset (PerPlaq (spatialTorus3D L) R)).image
          (perPlaqToPlaq (spatialTorus3D L) R)) /
        (wilsonCharCoeff β 0) ^ (Finset.univ : Finset (PerPlaq (spatialTorus3D L) R)).card =
      polymerZ (perPolymerIncompat (spatialTorus3D L) R)
        (perPolymerWeight (spatialTorus3D L) R β)
        (perPolymers (spatialTorus3D L) R Finset.univ) :=
  perWilsonZ_div_c0_pow_eq_polymerZ (spatialTorus3D L) R (spatialTorus3D_p0_injective L)
    Finset.univ β

-- ============================================================================
-- Section 4: Complex Activity-Scaled Polymer Polynomial `z ↦ Z(z)`
-- ============================================================================

/-- Complex polymer partition function with activity scaling `γ ↦ z^(sz γ) * w γ`.
This is a finite polynomial in `z : ℂ` ready for downstream complex Kotecký–Preiss
zero-freeness and Cauchy coefficient tail bounds. -/
def complexPolymerZ {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (Λ : Finset P) (z : ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset.filter (IsCompatibleSet incompat), ∏ γ ∈ S, (z ^ sz γ * w γ)

/-- At `z = 0`, if every polymer in `Λ` has size `≥ 1`, then `complexPolymerZ = 1`. -/
theorem complexPolymerZ_zero {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (Λ : Finset P)
    (hsz : ∀ γ ∈ Λ, 1 ≤ sz γ) :
    complexPolymerZ incompat w sz Λ 0 = 1 := by
  unfold complexPolymerZ
  have hempty : (∅ : Finset P) ∈ Λ.powerset.filter (IsCompatibleSet incompat) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset Λ),
      isCompatibleSet_empty incompat⟩
  rw [Finset.sum_eq_single (∅ : Finset P)]
  · simp
  · intro S hS hSne
    have hSsub : S ⊆ Λ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    rcases Finset.nonempty_iff_ne_empty.mpr hSne with ⟨γ, hγS⟩
    have hpos : sz γ ≠ 0 := Nat.ne_of_gt (hsz γ (hSsub hγS))
    exact Finset.prod_eq_zero hγS (by simp [zero_pow hpos])
  · intro h; exact absurd hempty h

/-- At `z = 1`, for real-valued weights cast to `ℂ`, `complexPolymerZ` equals `(polymerZ : ℂ)`. -/
theorem complexPolymerZ_one_ofReal {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (sz : P → ℕ) (Λ : Finset P) :
    complexPolymerZ incompat (fun γ => (w γ : ℂ)) sz Λ 1 =
      (polymerZ incompat w Λ : ℂ) := by
  unfold complexPolymerZ polymerZ
  push_cast
  refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun γ _ => ?_
  simp

/-- `z ↦ complexPolymerZ incompat w sz Λ z` is entire (`Differentiable ℂ`). -/
theorem differentiable_complexPolymerZ {P : Type*} [DecidableEq P]
    (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℂ) (sz : P → ℕ) (Λ : Finset P) :
    Differentiable ℂ (complexPolymerZ incompat w sz Λ) := by
  unfold complexPolymerZ
  have hprod : ∀ T : Finset P, Differentiable ℂ fun z => ∏ γ ∈ T, z ^ sz γ * w γ := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const (1 : ℂ)
    | @insert γ S' hγ ih =>
      simp_rw [Finset.prod_insert hγ]
      exact ((differentiable_id.pow (sz γ)).mul (differentiable_const (w γ))).mul ih
  exact Differentiable.fun_sum fun S _ => hprod S

/-- Complex activity-scaled periodic polymer partition polynomial on `PerPlaq S R`
with `sz Γ = Γ.card`. -/
def perComplexPolymerZ (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (β : ℝ) (Λ : Finset (PerPlaq S R)) (z : ℂ) : ℂ :=
  complexPolymerZ (perPolymerIncompat S R) (fun Γ => (perPolymerWeight S R β Γ : ℂ))
    Finset.card (perPolymers S R Λ) z

/-- The activity power counts plaquettes before grouping the exact components. -/
theorem perComplexPolymerZ_eq_weighted_powerset (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)] (hp0 : Function.Injective S.p0)
    (β : ℝ) (Λ : Finset (PerPlaq S R)) (z : ℂ) :
    perComplexPolymerZ S R β Λ z =
      ∑ A ∈ Λ.powerset, z ^ A.card * (perPolymerWeight S R β A : ℂ) := by
  classical
  unfold perComplexPolymerZ complexPolymerZ
  symm
  apply perComponent_sum
  intro A
  let C := perLinkComponents S R A
  have hs : C.biUnion id = A := perLinkComponents_biUnion_eq A
  have hd : ∀ Γ₁ ∈ C, ∀ Γ₂ ∈ C, Γ₁ ≠ Γ₂ →
      Disjoint (perSupportLinks S R Γ₁) (perSupportLinks S R Γ₂) := by
    intro Γ₁ h₁ Γ₂ h₂ hne
    by_contra hnd
    exact perLinkComponents_compatible A Γ₁ h₁ Γ₂ h₂ hne hnd
  have hcard : (∑ Γ ∈ C, Γ.card) = A.card := by
    rw [← hs]
    refine (Finset.card_biUnion ?_).symm
    intro Γ₁ h₁ Γ₂ h₂ hne
    change Disjoint Γ₁ Γ₂
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨e, he⟩ := perPlaqLinks_nonempty S R p
    exact (Finset.disjoint_left.mp (hd Γ₁ h₁ Γ₂ h₂ hne))
      (Finset.mem_biUnion.mpr ⟨p, hp₁, he⟩) (Finset.mem_biUnion.mpr ⟨p, hp₂, he⟩)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard]
  rw [← Complex.ofReal_prod, ← perPolymerWeight_factorize_finset S R hp0 β C hd, hs]

theorem perComplexPolymerZ_zero (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (β : ℝ) (Λ : Finset (PerPlaq S R)) :
    perComplexPolymerZ S R β Λ 0 = 1 :=
  complexPolymerZ_zero _ _ _ _ fun Γ hΓ =>
    Finset.one_le_card.mpr ((mem_perPolymers_iff S R Λ Γ).mp hΓ).2.2

/-- **MAIN THEOREM 2 (Complex-Scaled Periodic Partition Evaluation at `z = 1`):** -/
theorem perComplexPolymerZ_one (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    [DecidableRel (perPolymerIncompat S R)]
    (hp0 : Function.Injective S.p0) (Λ : Finset (PerPlaq S R)) (β : ℝ) :
    perComplexPolymerZ S R β Λ 1 =
      ((wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (Λ.image (perPlaqToPlaq S R)) /
          (wilsonCharCoeff β 0) ^ Λ.card : ℝ) : ℂ) := by
  unfold perComplexPolymerZ
  rw [complexPolymerZ_one_ofReal, perWilsonZ_div_c0_pow_eq_polymerZ S R hp0 Λ β]

theorem differentiable_perComplexPolymerZ (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableRel (perPolymerIncompat S R)]
    (β : ℝ) (Λ : Finset (PerPlaq S R)) :
    Differentiable ℂ (perComplexPolymerZ S R β Λ) :=
  differentiable_complexPolymerZ _ _ _ _

end MathIR.YM.SU2PeriodicPolymerPartition

#print axioms MathIR.YM.SU2PeriodicPolymerPartition.perPolymerWeight_factorize_finset
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.perWilsonZ_div_c0_pow_eq_polymerZ
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.spatialTorus3D_perWilsonZ_div_c0_pow_eq_polymerZ
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.complexPolymerZ_zero
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.complexPolymerZ_one_ofReal
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.differentiable_complexPolymerZ
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.perComplexPolymerZ_zero
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.perComplexPolymerZ_one
#print axioms MathIR.YM.SU2PeriodicPolymerPartition.differentiable_perComplexPolymerZ
