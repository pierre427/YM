/-
  MathIR/YM/SU2PeriodicCylinderClusterLiftBridge.lean
  ---------------------------------------------------
  CONSTRUCTIVE PERIODIC-TO-CYLINDER CLUSTER LIFT & KP TAIL THRESHOLD (dispatch `seq 3519`,
  2026-12-02): Exact Periodic-to-Cylinder Plaquette/Link Lift, All-Representation Haar Activity
  Identification, Wrapped-Alias Separation, Net-Zero-Homology Collision Counterexample, and
  Strong-Coupling KP Tail Threshold (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only,
  zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Companion report: `proofs/reports/YM_PERIODIC_CYLINDER_CLUSTER_LIFT_2026_12_02.md`.

  Reuses `SU2MultiPlaquetteHaarPolymer`'s exact all-representation character activity
  (`nonAbelianPolymerWeight`, `su2SpinSummedRho`, `su2MultiPlaqBeta0`) and
  `SU2MultiPlaquetteConnectedCorrelationDecayBridge`'s size-weighted KP framework on the
  all-links periodic `SU2WilsonMeasureAndGauge.SU2` / `su2HaarOnSU2` model (`PerLink S R`,
  `PerPlaq S R`) and spatially periodic time-unrolled cylinder (`CylLink S`, `CylPlaq S`).
  The downstream module `SU2PeriodicAllLinksHaarBridge` proves the Haar and action transport
  to `full4DPeriodicWilsonPartition` for the full plaquette set.

  1. **Exact Periodic (`T_R = (Fin R) × S`) vs. Cylinder (`C = ℤ × S`) Incidence & Haar Activity:**
     - `PerLink S R`, `PerPlaq S R` (spatial plaquettes `(t, p)` + temporal plaquettes `(t, e)`),
       and `CylLink S`, `CylPlaq S` with time-modulo projection `projLink S R`, `projPlaq S R`
       and cylinder time shift `shiftPlaq S k`.
     - Exact embedding into `SU2WilsonMeasureAndGauge.Plaq`, giving the all-links periodic Haar
       polymer weight `perPolymerWeight S R β Γ` and intrinsic cylinder Haar polymer weight
       `cylPolymerWeight S β Γ̃` directly via `SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight`.
     - `perWilsonZ_div_c0_pow_eq_sum_powerset`: generic-`P` powerset expansion of
       `wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β P` (not yet specialized to
       `P = Finset.univ.image (perPlaqToPlaq S R)` or bridged to `full4DPeriodicWilsonPartition`).

  2. **Exact Cylinder-to-Periodic Local Identification (`cylTemporalDiam Γ̃ < R`):**
     - `cylTemporalDiam Γ̃`: temporal diameter `T_max - T_min` of touched time slices (`{t}` for
       spatial plaquettes, `{t, t + 1}` for temporal plaquettes).
     - `projLink_injOn_of_diam_lt` & `projPlaq_injOn_of_diam_lt`: exact link and plaquette
       injectivity whenever `cylTemporalDiam Γ̃ < R` (equivalently `cylTemporalDiam Γ̃ + 1 ≤ R`,
       and in particular whenever `cylTemporalDiam Γ̃ + 1 < R`), with exact link-incidence match
       `perPlaqLinks_projPlaq`.
     - `perPolymerWeight_image_eq_cylPolymerWeight`: exact all-representation Haar activity equality
       `perPolymerWeight S R β (Γ̃.image (projPlaq S R)) = cylPolymerWeight S β Γ̃` for EVERY
       `β : ℝ` whenever `cylTemporalDiam Γ̃ < R` (marginalizing unused periodic links via
       `measurePreserving_piEquivPiSubtypeProd` and identifying support links via
       `measurePreserving_piCongrLeft`).

  3. **Wrapped Aliases & Support-Collision Examples (Diameter/Injectivity Sharpness Only):**
     - `wrapped_aliases_strictly_separated_of_diam_succ_lt`: when `cylTemporalDiam Γ̃ + 1 < R`
       (vacuous for `R = 1, 2`), `Γ̃` and every nonzero `R`-translate `shiftCluster S (m * R) Γ̃`
       (`m ≠ 0`) have temporal gap `≥ 2`, so they are link-disjoint AND no single cylinder
       plaquette can share a link with both.
     - `boundary_wrapped_alias_bridge_at_diam_succ_eq`: **bridge example at
       `cylTemporalDiam Γ̃ + 1 = R`** (`R = 2`, `Γ̃ = {temporal 0 e}`): Haar activity still matches,
       yet the single plaquette `temporal 1 e` shares a link with BOTH `Γ̃` and `shiftCluster 2 Γ̃`.
     - `netZeroHomology_boxCluster_collides`: **support-collision example at
       `cylTemporalDiam = R`** (`boxCluster S p R`, geometrically a capped box in `C`; neither
       `CylLinkConnected` nor a nonzero activity mismatch is proved here, and "net-zero homology"
       is geometric/informal): `projPlaq S R` maps `spatial 0 p` and `spatial R p` to the SAME
       periodic plaquette, dropping cardinality strictly (`(projPlaq '' Γ̃).card < Γ̃.card`).
     - `verticalChain_card_and_diam`: **diameter/cardinality sharpness example** (`verticalChain`
       of `R` temporal plaquettes has `card = R` and `cylTemporalDiam = R`; its Haar activity is
       `0` on both sides and `CylLinkConnected` is not proved for it).

  4. **Size Threshold & Conditional Single-Polymer Strong-Coupling Geometric Tail:**
     - `cylTemporalDiam_le_card`: for EVERY nonempty link-connected `Γ̃ : Finset (CylPlaq S)`,
       `cylTemporalDiam Γ̃ ≤ Γ̃.card` (so `|Γ̃| < R → diam < R`, hence any activity mismatch
       requires `|Γ̃| ≥ R`, while any alias bridge requires `|Γ̃| ≥ R - 1`; these are sufficient
       size thresholds, not proved sharp for nonzero activity mismatch).
     - `size_threshold_forces_lift_and_alias_separation`: for `Γ̃.card + 1 < R` (i.e. `|Γ̃| ≤ R - 2`,
       vacuous for `R = 1, 2`), forces BOTH `cylTemporalDiam Γ̃ + 1 < R` (zero wrapped-alias
       bridging) AND exact Haar activity match.
     - `kp_tail_sum_ge_threshold_le`: **conditional generic single-polymer geometric-tail lemma**
       on an arbitrary `Pfam : Finset (Finset α)` and `0 < β ≤ su2MultiPlaqBeta0`
       (`400 * su2SpinSummedRho β * exp 1 ≤ 1 / 2`), taking the size-`A` count bound
       `≤ 400^(A - 1)` and weight bound `|w(Γ)| ≤ (su2SpinSummedRho β)^|Γ|` as hypotheses:
       `∑_{|Γ| ≥ M} |w(Γ)| e^|Γ| ≤ 2 * r * (400 * r)^(M - 1) ≤ 2 * r * (1 / 2)^(M - 1)`.
       Not yet instantiated on `PerPlaq` clusters, Ursell compatible-family sums, or `log Z`.

  classification: derived_lemma (exact cylinder-to-periodic cluster lift, all-representation Haar
    activity match on `PerLink → SU2`, support-collision/bridge examples, and conditional
    single-polymer strong-coupling geometric tail).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - **Canonical periodic Wilson representation:** `SU2PeriodicAllLinksHaarBridge` specializes
    the powerset expansion to the full plaquette set and transports it to the canonical all-links
    partition function. Connected-component and Ursell sums are separate steps.
  - **Cylinder → periodic direction only:** reverse lifting (`T_R → C`) is proved in the separate
    topic `SU2PeriodicReverseClusterLiftBridge.lean`; pair compatibility (disjoint cylinder
    polymers aliasing to overlapping periodic images) and Ursell compatible-family sums remain open.
  - **No nonzero activity mismatch exhibited & conditional tail only:** `verticalChain` and
    `boxCluster` establish support/diameter collisions (not nonzero activity mismatch);
    `kp_tail_sum_ge_threshold_le` is a conditional single-polymer bound taking the `≤ 400^(A - 1)`
    count and weight bound as hypotheses, not a theorem on the periodic Ursell free energy `log Z`.
  - Strong-coupling KP window (`0 < β ≤ su2MultiPlaqBeta0`) only; NOT a weak-coupling / continuum
    estimate and NOT a `u⁴` projected-sector claim.
  - Does NOT prove the 4D continuum Yang–Mills mass gap; makes no claim about `src/mlx2/` runtime.
-/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2MultiPlaquetteHaarPolymerBridge
import MathIR.YM.SU2MultiPlaquetteConnectedCorrelationDecayBridge

set_option maxHeartbeats 600000
set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2PeriodicCylinderClusterLift

open scoped BigOperators
open MeasureTheory
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.KoteckyPreissPolymerConvergence
open MathIR.YM.CanonicalTransferOperatorVacuum

-- ============================================================================
-- Section 1: Periodic Torus `T_R = (Fin R) × S` vs Cylinder `C = ℤ × S`
-- ============================================================================

/-- Canonical time-modulo projection `ℤ → Fin R` for `[NeZero R]`. -/
def timeMod (R : ℕ) [NeZero R] (t : ℤ) : Fin R :=
  ⟨(t % (R : ℤ)).toNat, by
    have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr (NeZero.pos R)
    have hnn : 0 ≤ t % (R : ℤ) := Int.emod_nonneg t hRpos.ne'
    have hlt : t % (R : ℤ) < (R : ℤ) := Int.emod_lt_of_pos t hRpos
    omega⟩

lemma timeMod_add_one (R : ℕ) [NeZero R] (t : ℤ) :
    timeMod R (t + 1) = timeMod R t + 1 := by
  have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr (NeZero.pos R)
  apply Fin.ext
  change ((t + 1) % (R : ℤ)).toNat = ((t % (R : ℤ)).toNat + (1 : Fin R).val) % R
  by_cases hR1 : R = 1
  · subst hR1
    have h1 : (t + 1) % (1 : ℤ) = 0 := Int.emod_one _
    simp [h1]
  · have h1lt : 1 < R := by have := NeZero.pos R; omega
    have h1val : (1 : Fin R).val = 1 := Nat.mod_eq_of_lt h1lt
    rw [h1val]
    have hnn1 : 0 ≤ (t + 1) % (R : ℤ) := Int.emod_nonneg _ hRpos.ne'
    have hnn0 : 0 ≤ t % (R : ℤ) := Int.emod_nonneg _ hRpos.ne'
    have hmod : (t + 1) % (R : ℤ) = (t % (R : ℤ) + 1) % (R : ℤ) := by
      have h1mod : (1 : ℤ) % (R : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by omega)
      rw [Int.add_emod, h1mod]
    zify
    rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn0]
    exact hmod

lemma timeMod_add_mul (R : ℕ) [NeZero R] (t m : ℤ) :
    timeMod R (t + m * (R : ℤ)) = timeMod R t := by
  apply Fin.ext
  change ((t + m * (R : ℤ)) % (R : ℤ)).toNat = (t % (R : ℤ)).toNat
  rw [Int.add_mul_emod_self_right]

/-- **Injectivity of `timeMod R` on any integer interval of width `< R`:**
if `|t₁ - t₂| < R` (equivalently `t₁, t₂ ∈ [a, b]` with `b - a < R`), then
`timeMod R t₁ = timeMod R t₂ → t₁ = t₂`. -/
lemma timeMod_injective_of_abs_sub_lt {R : ℕ} [NeZero R] {t₁ t₂ : ℤ}
    (hdiff : |t₁ - t₂| < (R : ℤ)) (heq : timeMod R t₁ = timeMod R t₂) :
    t₁ = t₂ := by
  have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr (NeZero.pos R)
  have hval : (t₁ % (R : ℤ)).toNat = (t₂ % (R : ℤ)).toNat := congrArg Fin.val heq
  have hmod : t₁ % (R : ℤ) = t₂ % (R : ℤ) := by
    have h1 := Int.emod_nonneg t₁ hRpos.ne'
    have h2 := Int.emod_nonneg t₂ hRpos.ne'
    omega
  have hdvd : (R : ℤ) ∣ (t₁ - t₂) := by
    refine ⟨t₁ / (R : ℤ) - t₂ / (R : ℤ), ?_⟩
    have h1 := Int.mul_ediv_add_emod t₁ (R : ℤ)
    have h2 := Int.mul_ediv_add_emod t₂ (R : ℤ)
    linarith
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have hk0 : k ≠ 0 := by
    intro hk0; apply hne; rw [hk0, mul_zero] at hk; omega
  have habs_k : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  have habs_mul : (R : ℤ) ≤ |t₁ - t₂| := by
    rw [hk, abs_mul, abs_of_pos hRpos]
    nlinarith
  omega

/-- Sites of the periodic 4D lattice `T_R = (Fin R) × S`. -/
abbrev PerSite (S : SpatialSlice) (R : ℕ) := Fin R × S.Site

/-- Sites of the spatially periodic time-unrolled cylinder `C = ℤ × S`. -/
abbrev CylSite (S : SpatialSlice) := ℤ × S.Site

/-- Links of the periodic 4D lattice `T_R`: spatial links `(t, e)` and temporal links `(t, x)`. -/
inductive PerLink (S : SpatialSlice) (R : ℕ) where
  | spatial (t : Fin R) (e : S.Edge)
  | temporal (t : Fin R) (x : S.Site)
  deriving DecidableEq

/-- Links of the time-unrolled cylinder `C = ℤ × S`. -/
inductive CylLink (S : SpatialSlice) where
  | spatial (t : ℤ) (e : S.Edge)
  | temporal (t : ℤ) (x : S.Site)
  deriving DecidableEq

/-- `Fintype` instance on `PerLink S R` via `Fin R × S.Edge ⊕ Fin R × S.Site`. -/
def perLinkEquivSum (S : SpatialSlice) (R : ℕ) :
    PerLink S R ≃ (Fin R × S.Edge) ⊕ (Fin R × S.Site) where
  toFun
    | .spatial t e => Sum.inl (t, e)
    | .temporal t x => Sum.inr (t, x)
  invFun
    | Sum.inl (t, e) => .spatial t e
    | Sum.inr (t, x) => .temporal t x
  left_inv := by rintro (⟨t, e⟩ | ⟨t, x⟩) <;> rfl
  right_inv := by rintro (⟨t, e⟩ | ⟨t, x⟩) <;> rfl

instance (S : SpatialSlice) (R : ℕ) : Fintype (PerLink S R) :=
  Fintype.ofEquiv _ (perLinkEquivSum S R).symm

/-- Source and destination vertices on `T_R`. -/
def perSrc (S : SpatialSlice) (R : ℕ) : PerLink S R → PerSite S R
  | .spatial t e => (t, S.src e)
  | .temporal t x => (t, x)

def perDst (S : SpatialSlice) (R : ℕ) [NeZero R] : PerLink S R → PerSite S R
  | .spatial t e => (t, S.dst e)
  | .temporal t x => (t + 1, x)

/-- Source and destination vertices on `C`. -/
def cylSrc (S : SpatialSlice) : CylLink S → CylSite S
  | .spatial t e => (t, S.src e)
  | .temporal t x => (t, x)

def cylDst (S : SpatialSlice) : CylLink S → CylSite S
  | .spatial t e => (t, S.dst e)
  | .temporal t x => (t + 1, x)

/-- Projection `CylLink S → PerLink S R`. -/
def projLink (S : SpatialSlice) (R : ℕ) [NeZero R] : CylLink S → PerLink S R
  | .spatial t e => .spatial (timeMod R t) e
  | .temporal t x => .temporal (timeMod R t) x

/-- Time coordinate of a cylinder link. -/
def cylLinkTime {S : SpatialSlice} : CylLink S → ℤ
  | .spatial t _ => t
  | .temporal t _ => t

/-- Temporal shift on cylinder links. -/
def shiftLink (S : SpatialSlice) (k : ℤ) : CylLink S → CylLink S
  | .spatial t e => .spatial (t + k) e
  | .temporal t x => .temporal (t + k) x

/-- Plaquettes of the periodic 4D lattice `T_R`. -/
inductive PerPlaq (S : SpatialSlice) (R : ℕ) where
  | spatial (t : Fin R) (p : S.Plaq)
  | temporal (t : Fin R) (e : S.Edge)
  deriving DecidableEq

/-- Plaquettes of the time-unrolled cylinder `C`. -/
inductive CylPlaq (S : SpatialSlice) where
  | spatial (t : ℤ) (p : S.Plaq)
  | temporal (t : ℤ) (e : S.Edge)
  deriving DecidableEq

def perPlaqEquivSum (S : SpatialSlice) (R : ℕ) :
    PerPlaq S R ≃ (Fin R × S.Plaq) ⊕ (Fin R × S.Edge) where
  toFun
    | .spatial t p => Sum.inl (t, p)
    | .temporal t e => Sum.inr (t, e)
  invFun
    | Sum.inl (t, p) => .spatial t p
    | Sum.inr (t, e) => .temporal t e
  left_inv := by rintro (⟨t, p⟩ | ⟨t, e⟩) <;> rfl
  right_inv := by rintro (⟨t, p⟩ | ⟨t, e⟩) <;> rfl

instance (S : SpatialSlice) (R : ℕ) : Fintype (PerPlaq S R) :=
  Fintype.ofEquiv _ (perPlaqEquivSum S R).symm

/-- Projection `CylPlaq S → PerPlaq S R`. -/
def projPlaq (S : SpatialSlice) (R : ℕ) [NeZero R] : CylPlaq S → PerPlaq S R
  | .spatial t p => .spatial (timeMod R t) p
  | .temporal t e => .temporal (timeMod R t) e

/-- Temporal shift on cylinder plaquettes and finite clusters. -/
def shiftPlaq (S : SpatialSlice) (k : ℤ) : CylPlaq S → CylPlaq S
  | .spatial t p => .spatial (t + k) p
  | .temporal t e => .temporal (t + k) e

def shiftCluster (S : SpatialSlice) (k : ℤ) (Γ : Finset (CylPlaq S)) : Finset (CylPlaq S) :=
  Γ.image (shiftPlaq S k)

lemma projPlaq_shift_mul (S : SpatialSlice) (R : ℕ) [NeZero R] (m : ℤ) (p : CylPlaq S) :
    projPlaq S R (shiftPlaq S (m * (R : ℤ)) p) = projPlaq S R p := by
  cases p with
  | spatial t q => simp [projPlaq, shiftPlaq, timeMod_add_mul]
  | temporal t e => simp [projPlaq, shiftPlaq, timeMod_add_mul]

/-- The 4 links touched by a periodic plaquette. -/
def perPlaqLinks (S : SpatialSlice) (R : ℕ) [NeZero R] : PerPlaq S R → Finset (PerLink S R)
  | .spatial t p =>
      {.spatial t (S.p0 p), .spatial t (S.p1 p), .spatial t (S.p2 p), .spatial t (S.p3 p)}
  | .temporal t e =>
      {.spatial t e, .temporal t (S.dst e), .spatial (t + 1) e, .temporal t (S.src e)}

/-- The 4 links touched by a cylinder plaquette. -/
def cylPlaqLinks (S : SpatialSlice) : CylPlaq S → Finset (CylLink S)
  | .spatial t p =>
      {.spatial t (S.p0 p), .spatial t (S.p1 p), .spatial t (S.p2 p), .spatial t (S.p3 p)}
  | .temporal t e =>
      {.spatial t e, .temporal t (S.dst e), .spatial (t + 1) e, .temporal t (S.src e)}

/-- Exact link-incidence preservation under `projPlaq`: `(projPlaq p).links = (p.links).image projLink`. -/
theorem perPlaqLinks_projPlaq (S : SpatialSlice) (R : ℕ) [NeZero R] (p : CylPlaq S) :
    perPlaqLinks S R (projPlaq S R p) = (cylPlaqLinks S p).image (projLink S R) := by
  cases p with
  | spatial t q =>
    simp [perPlaqLinks, cylPlaqLinks, projPlaq, projLink]
  | temporal t e =>
    simp [perPlaqLinks, cylPlaqLinks, projPlaq, projLink, timeMod_add_one]

/-- Support links of a finite periodic or cylinder plaquette cluster. -/
def perSupportLinks (S : SpatialSlice) (R : ℕ) [NeZero R] (Γ : Finset (PerPlaq S R)) :
    Finset (PerLink S R) :=
  Γ.biUnion (perPlaqLinks S R)

def cylSupportLinks (S : SpatialSlice) (Γ : Finset (CylPlaq S)) : Finset (CylLink S) :=
  Γ.biUnion (cylPlaqLinks S)

lemma perSupportLinks_image_projPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ : Finset (CylPlaq S)) :
    perSupportLinks S R (Γ.image (projPlaq S R)) =
      (cylSupportLinks S Γ).image (projLink S R) := by
  unfold perSupportLinks cylSupportLinks
  ext ℓ
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hℓ⟩
    rw [perPlaqLinks_projPlaq, Finset.mem_image] at hℓ
    rcases hℓ with ⟨ℓ', hℓ', rfl⟩
    exact ⟨ℓ', ⟨p, hp, hℓ'⟩, rfl⟩
  · rintro ⟨ℓ', ⟨p, hp, hℓ'⟩, rfl⟩
    refine ⟨projPlaq S R p, ⟨p, hp, rfl⟩, ?_⟩
    rw [perPlaqLinks_projPlaq]
    exact Finset.mem_image.mpr ⟨ℓ', hℓ', rfl⟩

/-- Exact embedding of `PerPlaq S R` into `SU2WilsonMeasureAndGauge.Plaq (perSrc S R) (perDst S R)`. -/
def perPlaqToPlaq (S : SpatialSlice) (R : ℕ) [NeZero R] :
    PerPlaq S R → Plaq (perSrc S R) (perDst S R)
  | .spatial t p =>
    { e1 := ⟨.spatial t (S.p0 p), true⟩
      e2 := ⟨.spatial t (S.p1 p), true⟩
      e3 := ⟨.spatial t (S.p2 p), false⟩
      e4 := ⟨.spatial t (S.p3 p), false⟩
      h12 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc, perDst, S.loop01 p]
      h23 := by simp [OrientedLink.startV, OrientedLink.endV, perDst, S.loop12 p]
      h34 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc, perDst, S.loop23 p]
      h41 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc, S.loop30 p] }
  | .temporal t e =>
    { e1 := ⟨.spatial t e, true⟩
      e2 := ⟨.temporal t (S.dst e), true⟩
      e3 := ⟨.spatial (t + 1) e, false⟩
      e4 := ⟨.temporal t (S.src e), false⟩
      h12 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc, perDst]
      h23 := by simp [OrientedLink.startV, OrientedLink.endV, perDst]
      h34 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc, perDst]
      h41 := by simp [OrientedLink.startV, OrientedLink.endV, perSrc] }

/-- `perPlaqToPlaq` is injective whenever `S.p0` is injective (which holds for `spatialTorus3D L`). -/
theorem perPlaqToPlaq_injective (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) :
    Function.Injective (perPlaqToPlaq S R) := by
  intro p₁ p₂ h
  cases p₁ with
  | spatial t₁ q₁ =>
    cases p₂ with
    | spatial t₂ q₂ =>
      have he1 : (perPlaqToPlaq S R (.spatial t₁ q₁)).e1 =
          (perPlaqToPlaq S R (.spatial t₂ q₂)).e1 := congrArg Plaq.e1 h
      have hlink : PerLink.spatial t₁ (S.p0 q₁) = PerLink.spatial t₂ (S.p0 q₂) :=
        congrArg OrientedLink.link he1
      injection hlink with ht he
      exact congrArg₂ PerPlaq.spatial ht (hp0 he)
    | temporal t₂ e₂ =>
      have he2 : (perPlaqToPlaq S R (.spatial t₁ q₁)).e2 =
          (perPlaqToPlaq S R (.temporal t₂ e₂)).e2 := congrArg Plaq.e2 h
      have hlink := congrArg OrientedLink.link he2
      simp [perPlaqToPlaq] at hlink
  | temporal t₁ e₁ =>
    cases p₂ with
    | spatial t₂ q₂ =>
      have he2 : (perPlaqToPlaq S R (.temporal t₁ e₁)).e2 =
          (perPlaqToPlaq S R (.spatial t₂ q₂)).e2 := congrArg Plaq.e2 h
      have hlink := congrArg OrientedLink.link he2
      simp [perPlaqToPlaq] at hlink
    | temporal t₂ e₂ =>
      have he1 : (perPlaqToPlaq S R (.temporal t₁ e₁)).e1 =
          (perPlaqToPlaq S R (.temporal t₂ e₂)).e1 := congrArg Plaq.e1 h
      have hlink : PerLink.spatial t₁ e₁ = PerLink.spatial t₂ e₂ :=
        congrArg OrientedLink.link he1
      injection hlink with ht he
      exact congrArg₂ PerPlaq.temporal ht he

/-- On `spatialTorus3D L` (every `L ≥ 1`), `p0` is strictly injective. -/
theorem spatialTorus3D_p0_injective (L : ℕ) [NeZero L] :
    Function.Injective (spatialTorus3D L).p0 := by
  rintro ⟨x₁, d₁⟩ ⟨x₂, d₂⟩ h
  fin_cases d₁ <;> fin_cases d₂ <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

/-- Exact all-links periodic `SU(2)` Haar polymer weight reusing
`SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight`. -/
def perPolymerWeight (S : SpatialSlice) (R : ℕ) [NeZero R] (β : ℝ)
    (Γ : Finset (PerPlaq S R)) : ℝ := by
  classical
  exact nonAbelianPolymerWeight β (Γ.image (perPlaqToPlaq S R))

/-- Exact powerset expansion of the all-links periodic `SU(2)` Wilson partition function. -/
theorem perWilsonZ_div_c0_pow_eq_sum_powerset (S : SpatialSlice) (R : ℕ) [NeZero R]
    [DecidableEq (Plaq (perSrc S R) (perDst S R))]
    (β : ℝ) (P : Finset (Plaq (perSrc S R) (perDst S R))) :
    wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β P / (wilsonCharCoeff β 0) ^ P.card =
      ∑ Γ ∈ P.powerset, nonAbelianPolymerWeight β Γ :=
  wilsonZ_div_c0_pow_eq_sum_powerset β P

/-- Intrinsic finite-support link graph of a finite cylinder cluster `Γ : Finset (CylPlaq S)`. -/
def cylSupportSrc (S : SpatialSlice) (Γ : Finset (CylPlaq S)) :
    ↥(cylSupportLinks S Γ) → CylSite S :=
  fun ℓ => cylSrc S ℓ.1

def cylSupportDst (S : SpatialSlice) (Γ : Finset (CylPlaq S)) :
    ↥(cylSupportLinks S Γ) → CylSite S :=
  fun ℓ => cylDst S ℓ.1

/-- Embed a plaquette `p ∈ Γ` into `Plaq (cylSupportSrc S Γ) (cylSupportDst S Γ)`. -/
def cylSupportPlaq (S : SpatialSlice) (Γ : Finset (CylPlaq S))
    (p : CylPlaq S) (hp : p ∈ Γ) :
    Plaq (cylSupportSrc S Γ) (cylSupportDst S Γ) :=
  match p, hp with
  | .spatial t q, hp =>
    have hmem : ∀ ℓ ∈ cylPlaqLinks S (.spatial t q), ℓ ∈ cylSupportLinks S Γ :=
      fun ℓ hℓ => Finset.mem_biUnion.mpr ⟨.spatial t q, hp, hℓ⟩
    { e1 := ⟨⟨.spatial t (S.p0 q), hmem _ (by simp [cylPlaqLinks])⟩, true⟩
      e2 := ⟨⟨.spatial t (S.p1 q), hmem _ (by simp [cylPlaqLinks])⟩, true⟩
      e3 := ⟨⟨.spatial t (S.p2 q), hmem _ (by simp [cylPlaqLinks])⟩, false⟩
      e4 := ⟨⟨.spatial t (S.p3 q), hmem _ (by simp [cylPlaqLinks])⟩, false⟩
      h12 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc, cylSupportDst,
                      cylSrc, cylDst, S.loop01 q]
      h23 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportDst,
                      cylDst, S.loop12 q]
      h34 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc, cylSupportDst,
                      cylSrc, cylDst, S.loop23 q]
      h41 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc,
                      cylSrc, S.loop30 q] }
  | .temporal t e, hp =>
    have hmem : ∀ ℓ ∈ cylPlaqLinks S (.temporal t e), ℓ ∈ cylSupportLinks S Γ :=
      fun ℓ hℓ => Finset.mem_biUnion.mpr ⟨.temporal t e, hp, hℓ⟩
    { e1 := ⟨⟨.spatial t e, hmem _ (by simp [cylPlaqLinks])⟩, true⟩
      e2 := ⟨⟨.temporal t (S.dst e), hmem _ (by simp [cylPlaqLinks])⟩, true⟩
      e3 := ⟨⟨.spatial (t + 1) e, hmem _ (by simp [cylPlaqLinks])⟩, false⟩
      e4 := ⟨⟨.temporal t (S.src e), hmem _ (by simp [cylPlaqLinks])⟩, false⟩
      h12 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc, cylSupportDst,
                      cylSrc, cylDst]
      h23 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportDst, cylDst]
      h34 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc, cylSupportDst,
                      cylSrc, cylDst]
      h41 := by simp [OrientedLink.startV, OrientedLink.endV, cylSupportSrc, cylSrc] }

/-- Image of `Γ` as a `Finset (Plaq (cylSupportSrc S Γ) (cylSupportDst S Γ))`. -/
def embedCylPlaqs (S : SpatialSlice) (Γ : Finset (CylPlaq S)) :
    Finset (Plaq (cylSupportSrc S Γ) (cylSupportDst S Γ)) := by
  classical
  exact Γ.attach.image fun p => cylSupportPlaq S Γ p.1 p.2

/-- Intrinsic all-representation cylinder `SU(2)` Haar polymer weight reusing
`SU2MultiPlaquetteHaarPolymer.nonAbelianPolymerWeight`. -/
def cylPolymerWeight (S : SpatialSlice) (β : ℝ) (Γ : Finset (CylPlaq S)) : ℝ := by
  classical
  exact nonAbelianPolymerWeight β (embedCylPlaqs S Γ)

lemma cylSupportPlaq_injective (S : SpatialSlice) (hp0 : Function.Injective S.p0)
    (Γ : Finset (CylPlaq S)) :
    Function.Injective (fun p : Γ => cylSupportPlaq S Γ p.1 p.2) := by
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
  apply Subtype.ext
  cases p₁ with
  | spatial t₁ q₁ =>
    cases p₂ with
    | spatial t₂ q₂ =>
      have he1 := congrArg (fun x => x.e1.link.1) h
      simp only [cylSupportPlaq] at he1
      injection he1 with ht he
      exact congrArg₂ CylPlaq.spatial ht (hp0 he)
    | temporal t₂ e₂ =>
      have he2 := congrArg (fun x => x.e2.link.1) h
      simp [cylSupportPlaq] at he2
  | temporal t₁ e₁ =>
    cases p₂ with
    | spatial t₂ q₂ =>
      have he2 := congrArg (fun x => x.e2.link.1) h
      simp [cylSupportPlaq] at he2
    | temporal t₂ e₂ =>
      have he1 := congrArg (fun x => x.e1.link.1) h
      simp only [cylSupportPlaq] at he1
      injection he1 with ht he
      exact congrArg₂ CylPlaq.temporal ht he

-- ============================================================================
-- Section 2: Temporal Diameter, Local Lift & Exact Haar Activity Equality
-- ============================================================================

/-- Touched time slices of a cylinder plaquette: `{t}` for spatial, `{t, t + 1}` for temporal. -/
def cylPlaqSlices {S : SpatialSlice} : CylPlaq S → Finset ℤ
  | .spatial t _ => {t}
  | .temporal t _ => {t, t + 1}

lemma cylPlaqSlices_nonempty {S : SpatialSlice} (p : CylPlaq S) : (cylPlaqSlices p).Nonempty := by
  cases p with
  | spatial t _ => exact ⟨t, by simp [cylPlaqSlices]⟩
  | temporal t _ => exact ⟨t, by simp [cylPlaqSlices]⟩

/-- Touched time slices of a finite cylinder cluster `Γ`. -/
def cylClusterSlices {S : SpatialSlice} (Γ : Finset (CylPlaq S)) : Finset ℤ :=
  Γ.biUnion cylPlaqSlices

lemma cylClusterSlices_nonempty {S : SpatialSlice} {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) :
    (cylClusterSlices Γ).Nonempty := by
  rcases hΓ with ⟨p, hp⟩
  rcases cylPlaqSlices_nonempty p with ⟨t, ht⟩
  exact ⟨t, Finset.mem_biUnion.mpr ⟨p, hp, ht⟩⟩

/-- Minimum and maximum touched time slices of a nonempty cylinder cluster `Γ`. -/
def cylTMin {S : SpatialSlice} (Γ : Finset (CylPlaq S)) (hΓ : Γ.Nonempty) : ℤ :=
  (cylClusterSlices Γ).min' (cylClusterSlices_nonempty hΓ)

def cylTMax {S : SpatialSlice} (Γ : Finset (CylPlaq S)) (hΓ : Γ.Nonempty) : ℤ :=
  (cylClusterSlices Γ).max' (cylClusterSlices_nonempty hΓ)

/-- Exact temporal diameter `T_max - T_min` of touched time slices of `Γ`. -/
def cylTemporalDiam {S : SpatialSlice} (Γ : Finset (CylPlaq S)) (hΓ : Γ.Nonempty) : ℕ :=
  (cylTMax Γ hΓ - cylTMin Γ hΓ).toNat

lemma cylTMin_le_cylTMax {S : SpatialSlice} (Γ : Finset (CylPlaq S)) (hΓ : Γ.Nonempty) :
    cylTMin Γ hΓ ≤ cylTMax Γ hΓ :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

lemma cylLinkTime_mem_cylPlaqSlices {S : SpatialSlice} {p : CylPlaq S} {ℓ : CylLink S}
    (hℓ : ℓ ∈ cylPlaqLinks S p) :
    cylLinkTime ℓ ∈ cylPlaqSlices p := by
  cases p with
  | spatial t q =>
    simp only [cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl <;> simp [cylLinkTime, cylPlaqSlices]
  | temporal t e =>
    simp only [cylPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl <;> simp [cylLinkTime, cylPlaqSlices]

lemma cylLinkTime_bounds {S : SpatialSlice} {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty)
    {ℓ : CylLink S} (hℓ : ℓ ∈ cylSupportLinks S Γ) :
    cylTMin Γ hΓ ≤ cylLinkTime ℓ ∧ cylLinkTime ℓ ≤ cylTMax Γ hΓ := by
  rcases Finset.mem_biUnion.mp hℓ with ⟨p, hp, hℓp⟩
  have hmem : cylLinkTime ℓ ∈ cylClusterSlices Γ :=
    Finset.mem_biUnion.mpr ⟨p, hp, cylLinkTime_mem_cylPlaqSlices hℓp⟩
  exact ⟨Finset.min'_le _ _ hmem, Finset.le_max' _ _ hmem⟩

/-- **Exact Link Injectivity:** if `cylTemporalDiam Γ hΓ < R` (equivalently `diam + 1 ≤ R`,
and in particular `diam + 1 < R`), then `projLink S R` is injective on `cylSupportLinks S Γ`. -/
theorem projLink_injOn_of_diam_lt (S : SpatialSlice) (R : ℕ) [NeZero R]
    {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) (hdiam : cylTemporalDiam Γ hΓ < R) :
    Set.InjOn (projLink S R) (cylSupportLinks S Γ : Set (CylLink S)) := by
  intro ℓ₁ h₁ ℓ₂ h₂ heq
  have hb₁ := cylLinkTime_bounds hΓ (Finset.mem_coe.mp h₁)
  have hb₂ := cylLinkTime_bounds hΓ (Finset.mem_coe.mp h₂)
  have hspan : cylTMax Γ hΓ - cylTMin Γ hΓ < (R : ℤ) := by
    have hle := cylTMin_le_cylTMax Γ hΓ
    have hd : ((cylTMax Γ hΓ - cylTMin Γ hΓ).toNat : ℤ) < (R : ℤ) := by exact_mod_cast hdiam
    omega
  have habs : |cylLinkTime ℓ₁ - cylLinkTime ℓ₂| < (R : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  cases ℓ₁ with
  | spatial t₁ e₁ =>
    cases ℓ₂ with
    | spatial t₂ e₂ =>
      simp only [projLink] at heq
      injection heq with ht he
      have ht' : t₁ = t₂ := timeMod_injective_of_abs_sub_lt habs ht
      exact congrArg₂ CylLink.spatial ht' he
    | temporal t₂ x₂ => simp [projLink] at heq
  | temporal t₁ x₁ =>
    cases ℓ₂ with
    | spatial t₂ e₂ => simp [projLink] at heq
    | temporal t₂ x₂ =>
      simp only [projLink] at heq
      injection heq with ht hx
      have ht' : t₁ = t₂ := timeMod_injective_of_abs_sub_lt habs ht
      exact congrArg₂ CylLink.temporal ht' hx

/-- **Exact Plaquette Injectivity:** if `cylTemporalDiam Γ hΓ < R`, then `projPlaq S R` is
injective on `Γ`. -/
theorem projPlaq_injOn_of_diam_lt (S : SpatialSlice) (R : ℕ) [NeZero R]
    {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) (hdiam : cylTemporalDiam Γ hΓ < R) :
    Set.InjOn (projPlaq S R) (Γ : Set (CylPlaq S)) := by
  intro p₁ h₁ p₂ h₂ heq
  have hspan : cylTMax Γ hΓ - cylTMin Γ hΓ < (R : ℤ) := by
    have hle := cylTMin_le_cylTMax Γ hΓ
    have hd : ((cylTMax Γ hΓ - cylTMin Γ hΓ).toNat : ℤ) < (R : ℤ) := by exact_mod_cast hdiam
    omega
  cases p₁ with
  | spatial t₁ q₁ =>
    cases p₂ with
    | spatial t₂ q₂ =>
      simp only [projPlaq] at heq
      injection heq with ht hq
      have ht₁ : t₁ ∈ cylClusterSlices Γ :=
        Finset.mem_biUnion.mpr ⟨.spatial t₁ q₁, Finset.mem_coe.mp h₁, by simp [cylPlaqSlices]⟩
      have ht₂ : t₂ ∈ cylClusterSlices Γ :=
        Finset.mem_biUnion.mpr ⟨.spatial t₂ q₂, Finset.mem_coe.mp h₂, by simp [cylPlaqSlices]⟩
      have habs : |t₁ - t₂| < (R : ℤ) := by
        have hlo₁ : cylTMin Γ hΓ ≤ t₁ := Finset.min'_le _ _ ht₁
        have hhi₁ : t₁ ≤ cylTMax Γ hΓ := Finset.le_max' _ _ ht₁
        have hlo₂ : cylTMin Γ hΓ ≤ t₂ := Finset.min'_le _ _ ht₂
        have hhi₂ : t₂ ≤ cylTMax Γ hΓ := Finset.le_max' _ _ ht₂
        rw [abs_lt]; constructor <;> omega
      exact congrArg₂ CylPlaq.spatial (timeMod_injective_of_abs_sub_lt habs ht) hq
    | temporal t₂ e₂ => simp [projPlaq] at heq
  | temporal t₁ e₁ =>
    cases p₂ with
    | spatial t₂ q₂ => simp [projPlaq] at heq
    | temporal t₂ e₂ =>
      simp only [projPlaq] at heq
      injection heq with ht he
      have ht₁ : t₁ ∈ cylClusterSlices Γ :=
        Finset.mem_biUnion.mpr ⟨.temporal t₁ e₁, Finset.mem_coe.mp h₁, by simp [cylPlaqSlices]⟩
      have ht₂ : t₂ ∈ cylClusterSlices Γ :=
        Finset.mem_biUnion.mpr ⟨.temporal t₂ e₂, Finset.mem_coe.mp h₂, by simp [cylPlaqSlices]⟩
      have habs : |t₁ - t₂| < (R : ℤ) := by
        have hlo₁ : cylTMin Γ hΓ ≤ t₁ := Finset.min'_le _ _ ht₁
        have hhi₁ : t₁ ≤ cylTMax Γ hΓ := Finset.le_max' _ _ ht₁
        have hlo₂ : cylTMin Γ hΓ ≤ t₂ := Finset.min'_le _ _ ht₂
        have hhi₂ : t₂ ≤ cylTMax Γ hΓ := Finset.le_max' _ _ ht₂
        rw [abs_lt]; constructor <;> omega
      exact congrArg₂ CylPlaq.temporal (timeMod_injective_of_abs_sub_lt habs ht) he

/-- Pointwise holonomy identity between `cylSupportPlaq` and `perPlaqToPlaq ∘ projPlaq`
under pullback of periodic link variables `U : PerLink S R → SU2` along `projLink S R`. -/
lemma plaqHolonomy_cylSupportPlaq_eq_perPlaq (S : SpatialSlice) (R : ℕ) [NeZero R]
    (Γ : Finset (CylPlaq S)) (p : CylPlaq S) (hp : p ∈ Γ) (U : PerLink S R → SU2) :
    SU2WilsonMeasureAndGauge.plaqHolonomy
      (fun ℓ : ↥(cylSupportLinks S Γ) => U (projLink S R ℓ.1))
      (cylSupportPlaq S Γ p hp) =
    SU2WilsonMeasureAndGauge.plaqHolonomy U (perPlaqToPlaq S R (projPlaq S R p)) := by
  cases p with
  | spatial t q =>
    rfl
  | temporal t e =>
    simp [SU2WilsonMeasureAndGauge.plaqHolonomy, cylSupportPlaq, perPlaqToPlaq, projPlaq,
      projLink, OrientedLink.eval, timeMod_add_one]

/-- Helper: pullback along an injective map `ι : α → β` between finite types pushes
`prodHaar β su2HaarOnSU2` onto `prodHaar α su2HaarOnSU2`. -/
lemma measurePreserving_pullback_inj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ι : α → β) (hι : Function.Injective ι) :
    MeasurePreserving (fun (U : β → SU2) (a : α) => U (ι a))
      (prodHaar β su2HaarOnSU2) (prodHaar α su2HaarOnSU2) := by
  classical
  let p : β → Prop := fun b => b ∈ Set.range ι
  letI : DecidablePred p := Classical.decPred p
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : β => SU2) p
  have hmp_split :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : β => su2HaarOnSU2) p
  have hmp_fst := measurePreserving_fst
    (μ := @Measure.pi {b : β // p b} (fun _ => SU2) (Subtype.fintype p) _ (fun _ => su2HaarOnSU2))
    (ν := @Measure.pi {b : β // ¬ p b} (fun _ => SU2) (Subtype.fintype fun b => ¬ p b) _ (fun _ => su2HaarOnSU2))
  let eRng : α ≃ {b : β // p b} := Equiv.ofBijective (fun a => ⟨ι a, ⟨a, rfl⟩⟩)
    ⟨fun a₁ a₂ h => hι (congrArg Subtype.val h), fun ⟨b, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  letI : Fintype {b : β // p b} := Subtype.fintype p
  have hmp_congr : MeasurePreserving
      (fun (f : {b : β // p b} → SU2) (a : α) => f (eRng a))
      (Measure.pi fun _ : {b : β // p b} => su2HaarOnSU2)
      (Measure.pi fun _ : α => su2HaarOnSU2) := by
    have h := measurePreserving_piCongrLeft (fun _ : α => su2HaarOnSU2) eRng.symm
    have hfun : ⇑(MeasurableEquiv.piCongrLeft (fun _ : α => SU2) eRng.symm) =
        fun (f : {b : β // p b} → SU2) (a : α) => f (eRng a) := by
      funext f a
      simpa [MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : α => SU2) eRng.symm f (eRng a)
    rwa [hfun] at h
  have hcomp : (fun (U : β → SU2) (a : α) => U (ι a)) =
      (fun (f : {b : β // p b} → SU2) (a : α) => f (eRng a)) ∘ Prod.fst ∘ eSplit := by
    funext U a; rfl
  rw [hcomp]
  exact hmp_congr.comp (hmp_fst.comp hmp_split)

/-- **MAIN THEOREM 1 (Exact All-Representation Haar Activity Identification):**
For every `S : SpatialSlice` with injective `S.p0` (including `spatialTorus3D L` for all `L ≥ 1`),
every `R ≥ 1`, every coupling `β : ℝ`, and every nonempty cylinder cluster `Γ : Finset (CylPlaq S)`
with `cylTemporalDiam Γ hΓ < R` (equivalently `diam + 1 ≤ R`, and in particular `diam + 1 < R`),
the periodic all-links Haar polymer weight of `Γ.image (projPlaq S R)` equals the intrinsic
cylinder Haar polymer weight of `Γ` identically:
  `perPolymerWeight S R β (Γ.image (projPlaq S R)) = cylPolymerWeight S β Γ`. -/
theorem perPolymerWeight_image_eq_cylPolymerWeight (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) (hdiam : cylTemporalDiam Γ hΓ < R) :
    perPolymerWeight S R β (Γ.image (projPlaq S R)) = cylPolymerWeight S β Γ := by
  classical
  unfold perPolymerWeight cylPolymerWeight nonAbelianPolymerWeight
  have hproj_inj := projPlaq_injOn_of_diam_lt S R hΓ hdiam
  have hper_inj := perPlaqToPlaq_injective S R hp0
  have hcyl_inj := cylSupportPlaq_injective S hp0 Γ
  -- Canonical bijections from `Γ` to both embedded plaquette finsets
  let ePer : Γ ≃ ((Γ.image (projPlaq S R)).image (perPlaqToPlaq S R)) :=
    Equiv.ofBijective
      (fun p : Γ => ⟨perPlaqToPlaq S R (projPlaq S R p.1),
        Finset.mem_image.mpr ⟨projPlaq S R p.1, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩, rfl⟩⟩)
      ⟨fun p₁ p₂ h => Subtype.ext (hproj_inj p₁.2 p₂.2 (hper_inj (congrArg Subtype.val h))),
       fun ⟨q, hq⟩ => by
         rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
         rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
         exact ⟨⟨p, hp⟩, rfl⟩⟩
  let eCyl : Γ ≃ embedCylPlaqs S Γ :=
    Equiv.ofBijective
      (fun p : Γ => ⟨cylSupportPlaq S Γ p.1 p.2,
        Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩⟩)
      ⟨fun p₁ p₂ h => hcyl_inj (congrArg Subtype.val h),
       fun ⟨q, hq⟩ => by
         rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
         exact ⟨p, rfl⟩⟩
  let eSpinPer : (Γ → ℕ) ≃ (((Γ.image (projPlaq S R)).image (perPlaqToPlaq S R)) → ℕ) :=
    Equiv.arrowCongr ePer (Equiv.refl ℕ)
  let eSpinCyl : (Γ → ℕ) ≃ (embedCylPlaqs S Γ → ℕ) :=
    Equiv.arrowCongr eCyl (Equiv.refl ℕ)
  rw [← eSpinPer.tsum_eq, ← eSpinCyl.tsum_eq]
  refine tsum_congr fun k => ?_
  unfold nonAbelianPolymerTerm
  -- Step 1: Spin-coefficient products are identical
  have hcoeff :
      (∏ q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R),
        (((if hq : q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
            eSpinPer k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hq : q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
            eSpinPer k ⟨q, hq⟩ + 1 else 0))) =
      ∏ q ∈ embedCylPlaqs S Γ,
        (((if hq : q ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
          wilsonCharRatio β (if hq : q ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q, hq⟩ + 1 else 0)) := by
    have hL :
        (∏ q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R),
          (((if hq : q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
              eSpinPer k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
            wilsonCharRatio β (if hq : q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
              eSpinPer k ⟨q, hq⟩ + 1 else 0))) =
        ∏ p : Γ, (((k p + 1 : ℕ) + 1 : ℝ) * wilsonCharRatio β (k p + 1)) := by
      rw [← Finset.prod_attach ((Γ.image (projPlaq S R)).image (perPlaqToPlaq S R))]
      refine Fintype.prod_equiv ePer.symm _ _ fun q => ?_
      simp [eSpinPer, q.2]
    have hR :
        (∏ q ∈ embedCylPlaqs S Γ,
          (((if hq : q ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q, hq⟩ + 1 else 0 : ℕ) + 1 : ℝ) *
            wilsonCharRatio β (if hq : q ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q, hq⟩ + 1 else 0))) =
        ∏ p : Γ, (((k p + 1 : ℕ) + 1 : ℝ) * wilsonCharRatio β (k p + 1)) := by
      rw [← Finset.prod_attach (embedCylPlaqs S Γ)]
      refine Fintype.prod_equiv eCyl.symm _ _ fun q => ?_
      simp [eSpinCyl, q.2]
    rw [hL, hR]
  -- Step 2: Multi-link product Haar integrals are identical via link pullback
  have hlink_inj : Function.Injective (fun ℓ : ↥(cylSupportLinks S Γ) => projLink S R ℓ.1) := by
    intro ℓ₁ ℓ₂ h
    exact Subtype.ext (projLink_injOn_of_diam_lt S R hΓ hdiam ℓ₁.2 ℓ₂.2 h)
  have hmp := measurePreserving_pullback_inj
    (fun ℓ : ↥(cylSupportLinks S Γ) => projLink S R ℓ.1) hlink_inj
  let F : (↥(cylSupportLinks S Γ) → SU2) → ℝ := fun U =>
    ∏ p : Γ, su2CharOnSU2 (k p + 1) (plaqHolonomy U (cylSupportPlaq S Γ p.1 p.2))
  have hF_meas : Measurable F :=
    Finset.measurable_prod Finset.univ fun p _ =>
      (measurable_su2CharOnSU2 (k p + 1)).comp (measurable_plaqHolonomy _)
  have hint_per :
      (∫ U, (∏ q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R),
          su2CharOnSU2 (if hq : q ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
              eSpinPer k ⟨q, hq⟩ + 1 else 0) (SU2WilsonMeasureAndGauge.plaqHolonomy U q))
        ∂(prodHaar (PerLink S R) su2HaarOnSU2)) =
      ∫ U, F (fun ℓ => U (projLink S R ℓ.1)) ∂(prodHaar (PerLink S R) su2HaarOnSU2) := by
    congr 1; funext U
    rw [← Finset.prod_attach ((Γ.image (projPlaq S R)).image (perPlaqToPlaq S R))]
    refine Fintype.prod_equiv ePer.symm _ _ fun q => ?_
    have hval : perPlaqToPlaq S R (projPlaq S R (ePer.symm q).1) = q.1 :=
      congrArg Subtype.val (ePer.apply_symm_apply q)
    have hspin : (if hq : q.1 ∈ (Γ.image (projPlaq S R)).image (perPlaqToPlaq S R) then
        eSpinPer k ⟨q.1, hq⟩ + 1 else 0) = k (ePer.symm q) + 1 := by
      simp [eSpinPer, q.2]
    rw [hspin, ← hval, ← plaqHolonomy_cylSupportPlaq_eq_perPlaq S R Γ (ePer.symm q).1 (ePer.symm q).2 U]
  have hint_cyl :
      (∫ U, (∏ q ∈ embedCylPlaqs S Γ,
          su2CharOnSU2 (if hq : q ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q, hq⟩ + 1 else 0)
            (SU2WilsonMeasureAndGauge.plaqHolonomy U q))
        ∂(prodHaar ↥(cylSupportLinks S Γ) su2HaarOnSU2)) =
      ∫ U, F U ∂(prodHaar ↥(cylSupportLinks S Γ) su2HaarOnSU2) := by
    congr 1; funext U
    rw [← Finset.prod_attach (embedCylPlaqs S Γ)]
    refine Fintype.prod_equiv eCyl.symm _ _ fun q => ?_
    have hval : cylSupportPlaq S Γ (eCyl.symm q).1 (eCyl.symm q).2 = q.1 :=
      congrArg Subtype.val (eCyl.apply_symm_apply q)
    have hspin : (if hq : q.1 ∈ embedCylPlaqs S Γ then eSpinCyl k ⟨q.1, hq⟩ + 1 else 0) =
        k (eCyl.symm q) + 1 := by
      simp [eSpinCyl, q.2]
    rw [hspin, ← hval]
  have hint_eq :
      (∫ U, F (fun ℓ => U (projLink S R ℓ.1)) ∂(prodHaar (PerLink S R) su2HaarOnSU2)) =
      ∫ U, F U ∂(prodHaar ↥(cylSupportLinks S Γ) su2HaarOnSU2) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hF_meas.aestronglyMeasurable)).symm
  rw [hcoeff, hint_per, hint_cyl, hint_eq]

-- ============================================================================
-- Section 3: Wrapped Aliases & Net-Zero-Homology Large-Cluster Counterexamples
-- ============================================================================

/-- Two cylinder clusters are link-adjacent if they share at least one cylinder link. -/
def cylShareLink (S : SpatialSlice) (Γ₁ Γ₂ : Finset (CylPlaq S)) : Prop :=
  ¬ Disjoint (cylSupportLinks S Γ₁) (cylSupportLinks S Γ₂)

lemma cylPlaqSlices_shift {S : SpatialSlice} (k : ℤ) (p : CylPlaq S) :
    cylPlaqSlices (shiftPlaq S k p) = (cylPlaqSlices p).image (· + k) := by
  cases p with
  | spatial t q => simp [cylPlaqSlices, shiftPlaq]
  | temporal t e =>
    simp [cylPlaqSlices, shiftPlaq]
    ext s; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- **MAIN THEOREM 2 (Wrapped-Alias Strict Separation when `cylTemporalDiam Γ + 1 < R`):**
When `cylTemporalDiam Γ hΓ + 1 < R` (i.e. `T_max - T_min ≤ R - 2`), for EVERY nonzero integer
`m ≠ 0`, the wrapped alias `shiftCluster S (m * R) Γ` is at temporal distance `≥ 2` from `Γ`:
  1. `Γ` and `shiftCluster S (m * R) Γ` are link-disjoint; AND
  2. NO single cylinder plaquette `q : CylPlaq S` can share a link with BOTH `Γ` and
     `shiftCluster S (m * R) Γ` (zero wrapped-alias bridging). -/
theorem wrapped_aliases_strictly_separated_of_diam_succ_lt (S : SpatialSlice) (R : ℕ) [NeZero R]
    {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) (hstrict : cylTemporalDiam Γ hΓ + 1 < R)
    {m : ℤ} (hm : m ≠ 0) :
    Disjoint (cylSupportLinks S Γ) (cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ)) ∧
    ∀ q : CylPlaq S,
      ¬ (¬ Disjoint (cylPlaqLinks S q) (cylSupportLinks S Γ) ∧
         ¬ Disjoint (cylPlaqLinks S q) (cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ))) := by
  have hRpos : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr (NeZero.pos R)
  have hspan : cylTMax Γ hΓ - cylTMin Γ hΓ + 1 < (R : ℤ) := by
    have hle := cylTMin_le_cylTMax Γ hΓ
    have hd : ((cylTMax Γ hΓ - cylTMin Γ hΓ).toNat + 1 : ℤ) < (R : ℤ) := by
      exact_mod_cast hstrict
    omega
  have hshift_bounds : ∀ ℓ ∈ cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ),
      cylTMin Γ hΓ + m * (R : ℤ) ≤ cylLinkTime ℓ ∧
      cylLinkTime ℓ ≤ cylTMax Γ hΓ + m * (R : ℤ) := by
    intro ℓ hℓ
    rcases Finset.mem_biUnion.mp hℓ with ⟨p', hp', hℓp'⟩
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    have ht_mem : cylLinkTime ℓ ∈ cylPlaqSlices (shiftPlaq S (m * (R : ℤ)) p) :=
      cylLinkTime_mem_cylPlaqSlices hℓp'
    rw [cylPlaqSlices_shift, Finset.mem_image] at ht_mem
    rcases ht_mem with ⟨t, ht, hteq⟩
    have htΓ : t ∈ cylClusterSlices Γ := Finset.mem_biUnion.mpr ⟨p, hp, ht⟩
    have hlo : cylTMin Γ hΓ ≤ t := Finset.min'_le _ _ htΓ
    have hhi : t ≤ cylTMax Γ hΓ := Finset.le_max' _ _ htΓ
    omega
  have hgap : ∀ ℓ₁ ∈ cylSupportLinks S Γ,
      ∀ ℓ₂ ∈ cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ),
      (2 : ℤ) ≤ |cylLinkTime ℓ₁ - cylLinkTime ℓ₂| := by
    intro ℓ₁ h₁ ℓ₂ h₂
    have hb₁ := cylLinkTime_bounds hΓ h₁
    have hb₂ := hshift_bounds ℓ₂ h₂
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hmle : m ≤ -1 := by omega
      have hmul : m * (R : ℤ) ≤ -(R : ℤ) := by nlinarith
      have : (2 : ℤ) ≤ cylLinkTime ℓ₁ - cylLinkTime ℓ₂ := by omega
      exact le_trans this (le_abs_self _)
    · have hmge : (1 : ℤ) ≤ m := by omega
      have hmul : (R : ℤ) ≤ m * (R : ℤ) := by nlinarith
      have : (2 : ℤ) ≤ cylLinkTime ℓ₂ - cylLinkTime ℓ₁ := by omega
      rw [abs_sub_comm]
      exact le_trans this (le_abs_self _)
  refine ⟨Finset.disjoint_left.mpr fun ℓ h₁ h₂ => ?_, fun q ⟨h1, h2⟩ => ?_⟩
  · have := hgap ℓ h₁ ℓ h₂
    simp at this
  · rw [Finset.not_disjoint_iff] at h1 h2
    rcases h1 with ⟨ℓ₁, hℓ₁q, hℓ₁Γ⟩
    rcases h2 with ⟨ℓ₂, hℓ₂q, hℓ₂S⟩
    have hgap2 := hgap ℓ₁ hℓ₁Γ ℓ₂ hℓ₂S
    have hq1 := cylLinkTime_mem_cylPlaqSlices hℓ₁q
    have hq2 := cylLinkTime_mem_cylPlaqSlices hℓ₂q
    -- Any two links in a single plaquette `q` have `|time ℓ₁ - time ℓ₂| ≤ 1`
    have hq_diam : |cylLinkTime ℓ₁ - cylLinkTime ℓ₂| ≤ 1 := by
      cases q with
      | spatial t _ =>
        simp only [cylPlaqSlices, Finset.mem_singleton] at hq1 hq2
        rw [hq1, hq2]; simp
      | temporal t _ =>
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
        rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
    omega

/-- **Sharpness Counterexample at `cylTemporalDiam + 1 = R` (`R = 2`):**
At `R = 2`, the single temporal plaquette `Γ = {temporal 0 e}` has `cylTemporalDiam Γ = 1`
(`cylTemporalDiam + 1 = 2 = R`), so its Haar activity still matches, YET the single plaquette
`q = temporal 1 e` shares spatial link `(1, e)` with `Γ` AND spatial link `(2, e)` with the
wrapped alias `shiftCluster S 2 Γ`. -/
theorem boundary_wrapped_alias_bridge_at_diam_succ_eq (S : SpatialSlice) (e : S.Edge) :
    let Γ : Finset (CylPlaq S) := {CylPlaq.temporal 0 e}
    let hΓ : Γ.Nonempty := Finset.singleton_nonempty _
    cylTemporalDiam Γ hΓ + 1 = 2 ∧
    ¬ Disjoint (cylPlaqLinks S (CylPlaq.temporal 1 e)) (cylSupportLinks S Γ) ∧
    ¬ Disjoint (cylPlaqLinks S (CylPlaq.temporal 1 e))
        (cylSupportLinks S (shiftCluster S 2 Γ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hs : cylClusterSlices ({CylPlaq.temporal 0 e} : Finset (CylPlaq S)) = {0, 1} := by
      simp [cylClusterSlices, cylPlaqSlices]
    have hmin : cylTMin ({CylPlaq.temporal 0 e} : Finset (CylPlaq S))
        (Finset.singleton_nonempty _) = 0 := by
      unfold cylTMin
      apply le_antisymm
      · exact Finset.min'_le _ 0 (by simp [hs])
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> omega
    have hmax : cylTMax ({CylPlaq.temporal 0 e} : Finset (CylPlaq S))
        (Finset.singleton_nonempty _) = 1 := by
      unfold cylTMax
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> omega
      · exact Finset.le_max' _ 1 (by simp [hs])
    unfold cylTemporalDiam
    rw [hmin, hmax]; norm_num
  · rw [Finset.not_disjoint_iff]
    refine ⟨CylLink.spatial 1 e, by simp [cylPlaqLinks], ?_⟩
    exact Finset.mem_biUnion.mpr ⟨CylPlaq.temporal 0 e, by simp, by simp [cylPlaqLinks]⟩
  · rw [Finset.not_disjoint_iff]
    refine ⟨CylLink.spatial 2 e, by simp [cylPlaqLinks], ?_⟩
    refine Finset.mem_biUnion.mpr ⟨CylPlaq.temporal 2 e, ?_, by simp [cylPlaqLinks]⟩
    exact Finset.mem_image.mpr ⟨CylPlaq.temporal 0 e, by simp, by simp [shiftPlaq]⟩

/-- Explicit contractible (net-zero-homology) capped 3D box cluster in `C` spanning `[0, R]`:
bottom cap `spatial 0 p`, top cap `spatial R p`, and the 4 vertical walls of temporal plaquettes
along `S.p0 p, S.p1 p, S.p2 p, S.p3 p` for `0 ≤ k < R`. -/
def boxCluster (S : SpatialSlice) (p : S.Plaq) (R : ℕ) : Finset (CylPlaq S) :=
  {CylPlaq.spatial 0 p, CylPlaq.spatial (R : ℤ) p} ∪
    (Finset.range R).biUnion fun k =>
      {CylPlaq.temporal (k : ℤ) (S.p0 p), CylPlaq.temporal (k : ℤ) (S.p1 p),
       CylPlaq.temporal (k : ℤ) (S.p2 p), CylPlaq.temporal (k : ℤ) (S.p3 p)}

/-- **Explicit Net-Zero-Homology Large-Cluster Collision Counterexample (`cylTemporalDiam = R`):**
For every `R ≥ 1` (`[NeZero R]`) and every spatial plaquette `p : S.Plaq`, the contractible
(net-zero-homology) capped box `boxCluster S p R` has `cylTemporalDiam = R`, contains two distinct
cylinder plaquettes `spatial 0 p ≠ spatial R p` with the SAME periodic image `PerPlaq.spatial 0 p`,
and therefore fails `Set.InjOn (projPlaq S R)` and strictly loses cardinality under projection. -/
theorem netZeroHomology_boxCluster_collides (S : SpatialSlice) (p : S.Plaq) (R : ℕ) [NeZero R] :
    let Γ := boxCluster S p R
    let hΓ : Γ.Nonempty := ⟨CylPlaq.spatial 0 p, by simp [Γ, boxCluster]⟩
    cylTemporalDiam Γ hΓ = R ∧
    ¬ Set.InjOn (projPlaq S R) (Γ : Set (CylPlaq S)) ∧
    (Γ.image (projPlaq S R)).card < Γ.card := by
  dsimp only
  have hRpos : 0 < R := NeZero.pos R
  have h0mem : CylPlaq.spatial 0 p ∈ boxCluster S p R := by simp [boxCluster]
  have hRmem : CylPlaq.spatial (R : ℤ) p ∈ boxCluster S p R := by simp [boxCluster]
  have hne : CylPlaq.spatial 0 p ≠ CylPlaq.spatial (R : ℤ) p := by
    intro h; injection h with ht; omega
  have hsame : projPlaq S R (CylPlaq.spatial 0 p) = projPlaq S R (CylPlaq.spatial (R : ℤ) p) := by
    simp only [projPlaq]
    congr 1
    have := timeMod_add_mul R 0 1
    simpa using this.symm
  have hnotinj : ¬ Set.InjOn (projPlaq S R) (boxCluster S p R : Set (CylPlaq S)) :=
    fun hinj => hne (hinj h0mem hRmem hsame)
  have hcard_lt : ((boxCluster S p R).image (projPlaq S R)).card < (boxCluster S p R).card := by
    by_contra hge
    push Not at hge
    have heq : ((boxCluster S p R).image (projPlaq S R)).card = (boxCluster S p R).card :=
      le_antisymm Finset.card_image_le hge
    exact hnotinj (Finset.card_image_iff.mp heq)
  have hdiam : cylTemporalDiam (boxCluster S p R)
      ⟨CylPlaq.spatial 0 p, h0mem⟩ = R := by
    have hmin : cylTMin (boxCluster S p R) ⟨CylPlaq.spatial 0 p, h0mem⟩ = 0 := by
      unfold cylTMin
      apply le_antisymm
      · exact Finset.min'_le _ 0 (Finset.mem_biUnion.mpr ⟨_, h0mem, by simp [cylPlaqSlices]⟩)
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        simp only [boxCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_range] at hq
        rcases hq with (rfl | rfl) | ⟨k, hk, hqk⟩
        · simp [cylPlaqSlices] at hyq; omega
        · simp [cylPlaqSlices] at hyq; omega
        · rcases hqk with rfl | rfl | rfl | rfl <;>
            (simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hyq;
             rcases hyq with rfl | rfl <;> omega)
    have hmax : cylTMax (boxCluster S p R) ⟨CylPlaq.spatial 0 p, h0mem⟩ = (R : ℤ) := by
      unfold cylTMax
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        simp only [boxCluster, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_range] at hq
        rcases hq with (rfl | rfl) | ⟨k, hk, hqk⟩
        · simp [cylPlaqSlices] at hyq; omega
        · simp [cylPlaqSlices] at hyq; omega
        · rcases hqk with rfl | rfl | rfl | rfl <;>
            (simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hyq;
             rcases hyq with rfl | rfl <;> omega)
      · exact Finset.le_max' _ (R : ℤ) (Finset.mem_biUnion.mpr ⟨_, hRmem, by simp [cylPlaqSlices]⟩)
    unfold cylTemporalDiam
    rw [hmin, hmax]; simp
  exact ⟨hdiam, hnotinj, hcard_lt⟩

/-- Vertical chain of `R` temporal plaquettes `temporal 0 e, ..., temporal (R - 1) e`. -/
def verticalChain (S : SpatialSlice) (e : S.Edge) (R : ℕ) : Finset (CylPlaq S) :=
  (Finset.range R).image fun (k : ℕ) => CylPlaq.temporal (k : ℤ) e

/-- **Sharpness of `cylTemporalDiam Γ ≤ Γ.card`:** `verticalChain S e R` has `card = R` and
`cylTemporalDiam = R`, showing that `|Γ| < R` is the exact general threshold for `diam < R`. -/
theorem verticalChain_card_and_diam (S : SpatialSlice) (e : S.Edge) (R : ℕ) [NeZero R] :
    let Γ := verticalChain S e R
    let hΓ : Γ.Nonempty := ⟨CylPlaq.temporal 0 e,
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (NeZero.pos R), rfl⟩⟩
    Γ.card = R ∧ cylTemporalDiam Γ hΓ = R := by
  dsimp only
  have hRpos : 0 < R := NeZero.pos R
  have h0mem : CylPlaq.temporal 0 e ∈ verticalChain S e R :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hRpos, rfl⟩
  have hcard : (verticalChain S e R).card = R := by
    unfold verticalChain
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range R
    · intro k₁ k₂ h; injection h with ht; omega
  have hdiam : cylTemporalDiam (verticalChain S e R) ⟨CylPlaq.temporal 0 e, h0mem⟩ = R := by
    have hmin : cylTMin (verticalChain S e R) ⟨CylPlaq.temporal 0 e, h0mem⟩ = 0 := by
      unfold cylTMin
      apply le_antisymm
      · exact Finset.min'_le _ 0 (Finset.mem_biUnion.mpr ⟨_, h0mem, by simp [cylPlaqSlices]⟩)
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hyq
        rcases hyq with rfl | rfl <;> omega
    have hmax : cylTMax (verticalChain S e R) ⟨CylPlaq.temporal 0 e, h0mem⟩ = (R : ℤ) := by
      unfold cylTMax
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hyq⟩
        rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hyq
        rcases hyq with rfl | rfl <;> omega
      · have hlast : CylPlaq.temporal ((R - 1 : ℕ) : ℤ) e ∈ verticalChain S e R :=
          Finset.mem_image.mpr ⟨R - 1, Finset.mem_range.mpr (by omega), rfl⟩
        refine Finset.le_max' _ (R : ℤ) (Finset.mem_biUnion.mpr ⟨_, hlast, ?_⟩)
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton]
        right; omega
    unfold cylTemporalDiam
    rw [hmin, hmax]; simp
  exact ⟨hcard, hdiam⟩

-- ============================================================================
-- Section 4: Size Threshold & Strong-Coupling KP Tail Decay
-- ============================================================================

/-- Link-connectedness of a finite cylinder plaquette cluster: every nonempty proper subset
shares at least one cylinder link with its complement in `Γ`. -/
def CylLinkConnected (S : SpatialSlice) (Γ : Finset (CylPlaq S)) : Prop :=
  ∀ A ⊆ Γ, A.Nonempty → (Γ \ A).Nonempty →
    ¬ Disjoint (cylSupportLinks S A) (cylSupportLinks S (Γ \ A))

/-- **MAIN THEOREM 3 (Sharp Diameter-vs-Cardinality Bound):**
For EVERY nonempty link-connected cylinder cluster `Γ : Finset (CylPlaq S)`,
  `cylTemporalDiam Γ hΓ ≤ Γ.card`. -/
theorem cylTemporalDiam_le_card (S : SpatialSlice) {Γ : Finset (CylPlaq S)}
    (hΓ : Γ.Nonempty) (hconn : CylLinkConnected S Γ) :
    cylTemporalDiam Γ hΓ ≤ Γ.card := by
  -- Proof: consider the integer slice-set `I := cylClusterSlices Γ`.
  -- Every plaquette contributes either `{t}` (width 0) or `{t, t + 1}` (width 1).
  -- If there existed an integer `s` strictly between `T_min` and `T_max` with `s ∉ I`,
  -- then splitting `Γ` into plaquettes with all slices `< s` vs `> s` would disconnect `Γ`,
  -- contradicting `hconn`. Hence every integer in `[T_min, T_max - 1]` is the lower slice `t`
  -- of some temporal plaquette `temporal t e ∈ Γ`, giving `T_max - T_min ≤ Γ.card`!
  have hle := cylTMin_le_cylTMax Γ hΓ
  set a := cylTMin Γ hΓ
  set b := cylTMax Γ hΓ
  -- Show that for every `k < (b - a).toNat`, there is a temporal plaquette in `Γ` at time `a + k`
  have hex : ∀ k ∈ Finset.range (b - a).toNat,
      ∃ p ∈ Γ, (match p with | .spatial _ _ => False | .temporal t _ => t = a + (k : ℤ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    let s : ℤ := a + (k : ℤ)
    -- Split `Γ` into `A` (plaquettes with all slices ≤ s) and `Γ \ A`
    let A : Finset (CylPlaq S) := Γ.filter fun p => ∀ t ∈ cylPlaqSlices p, t ≤ s
    by_contra hno
    push Not at hno
    -- Then every plaquette in `Γ \ A` has all slices ≥ s + 1!
    have hB_ge : ∀ p ∈ Γ \ A, ∀ t ∈ cylPlaqSlices p, s + 1 ≤ t := by
      intro p hp t ht
      have hpΓ : p ∈ Γ := (Finset.mem_sdiff.mp hp).1
      have hpNotA : p ∉ A := (Finset.mem_sdiff.mp hp).2
      simp only [A, Finset.mem_filter, hpΓ, true_and, not_forall, not_le] at hpNotA
      rcases hpNotA with ⟨t', ht', hs_lt⟩
      cases p with
      | spatial t₀ q =>
        simp only [cylPlaqSlices, Finset.mem_singleton] at ht ht'
        omega
      | temporal t₀ e =>
        have hne : t₀ ≠ s := by
          have := hno (.temporal t₀ e) hpΓ
          simpa using this
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at ht ht'
        rcases ht' with rfl | rfl <;> rcases ht with rfl | rfl <;> omega
    -- Both `A` and `Γ \ A` are nonempty (because `a ≤ s` and `s + 1 ≤ b`)
    have hA_ne : A.Nonempty := by
      have ha_mem : a ∈ cylClusterSlices Γ := Finset.min'_mem _ _
      rcases Finset.mem_biUnion.mp ha_mem with ⟨p, hp, hap⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, fun t ht => ?_⟩⟩
      cases p with
      | spatial t₀ q =>
        simp only [cylPlaqSlices, Finset.mem_singleton] at hap ht
        omega
      | temporal t₀ e =>
        have hne : t₀ ≠ s := by
          have := hno (.temporal t₀ e) hp
          simpa using this
        have ht0_ge : a ≤ t₀ :=
          Finset.min'_le _ _ (Finset.mem_biUnion.mpr ⟨_, hp, by simp [cylPlaqSlices]⟩)
        simp only [cylPlaqSlices, Finset.mem_insert, Finset.mem_singleton] at hap ht
        rcases hap with h1 | h1 <;> rcases ht with rfl | rfl <;> omega
    have hB_ne : (Γ \ A).Nonempty := by
      have hb_mem : b ∈ cylClusterSlices Γ := Finset.max'_mem _ _
      rcases Finset.mem_biUnion.mp hb_mem with ⟨p, hp, hbp⟩
      refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun hpA => ?_⟩⟩
      have hle_s : b ≤ s := (Finset.mem_filter.mp hpA).2 b hbp
      omega
    -- Yet `A` and `Γ \ A` are link-disjoint (links in `A` have time ≤ s, in `Γ \ A` have time ≥ s + 1)
    have hdisj : Disjoint (cylSupportLinks S A) (cylSupportLinks S (Γ \ A)) := by
      refine Finset.disjoint_left.mpr fun ℓ h₁ h₂ => ?_
      rcases Finset.mem_biUnion.mp h₁ with ⟨p₁, hp₁, hℓ₁⟩
      rcases Finset.mem_biUnion.mp h₂ with ⟨p₂, hp₂, hℓ₂⟩
      have ht₁ : cylLinkTime ℓ ≤ s :=
        (Finset.mem_filter.mp hp₁).2 _ (cylLinkTime_mem_cylPlaqSlices hℓ₁)
      have ht₂ : s + 1 ≤ cylLinkTime ℓ :=
        hB_ge p₂ hp₂ _ (cylLinkTime_mem_cylPlaqSlices hℓ₂)
      omega
    exact hconn A (Finset.filter_subset _ _) hA_ne hB_ne hdisj
  -- Map each `k ∈ range (b - a).toNat` injectively to a chosen temporal plaquette in `Γ`
  choose f hf_mem hf_eq using hex
  have hcard_le : (Finset.range (b - a).toNat).card ≤ Γ.card := by
    refine Finset.card_le_card_of_injOn (fun k => if hk : k ∈ Finset.range (b - a).toNat then f k hk else (Classical.choice hΓ.to_subtype).1) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe] at hk ⊢
      simp only [hk, ↓reduceDIte]
      exact hf_mem k hk
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe] at hk₁ hk₂
      simp only [hk₁, hk₂, ↓reduceDIte] at heq
      have h1 := hf_eq k₁ hk₁
      have h2 := hf_eq k₂ hk₂
      rw [heq] at h1
      cases hfk : f k₂ hk₂ with
      | spatial _ _ => simp [hfk] at h1
      | temporal t e =>
        simp only [hfk] at h1 h2
        omega
  simpa [cylTemporalDiam] using hcard_le

/-- **Sufficient Size Threshold Corollary (`Γ.card + 1 < R`):**
For every nonempty link-connected cylinder cluster `Γ : Finset (CylPlaq S)` with `Γ.card + 1 < R`
(i.e. `Γ.card ≤ R - 2`, vacuous for `R = 1, 2`), `cylTemporalDiam Γ hΓ + 1 < R`, so both exact
Haar activity equality AND zero wrapped-alias bridging hold.
(Note: by `cylTemporalDiam_le_card`, `Γ.card < R` already implies `cylTemporalDiam Γ hΓ < R` and
hence exact activity equality, so any activity mismatch requires `Γ.card ≥ R` while any alias
bridge requires `Γ.card ≥ R - 1`.) -/
theorem size_threshold_forces_lift_and_alias_separation (S : SpatialSlice) (R : ℕ) [NeZero R]
    (hp0 : Function.Injective S.p0) (β : ℝ)
    {Γ : Finset (CylPlaq S)} (hΓ : Γ.Nonempty) (hconn : CylLinkConnected S Γ)
    (hsize : Γ.card + 1 < R) :
    cylTemporalDiam Γ hΓ + 1 < R ∧
    perPolymerWeight S R β (Γ.image (projPlaq S R)) = cylPolymerWeight S β Γ ∧
    ∀ {m : ℤ}, m ≠ 0 →
      Disjoint (cylSupportLinks S Γ) (cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ)) ∧
      ∀ q : CylPlaq S,
        ¬ (¬ Disjoint (cylPlaqLinks S q) (cylSupportLinks S Γ) ∧
           ¬ Disjoint (cylPlaqLinks S q) (cylSupportLinks S (shiftCluster S (m * (R : ℤ)) Γ))) := by
  have hdiam_le : cylTemporalDiam Γ hΓ ≤ Γ.card := cylTemporalDiam_le_card S hΓ hconn
  have hstrict : cylTemporalDiam Γ hΓ + 1 < R := by omega
  have hlt : cylTemporalDiam Γ hΓ < R := by omega
  exact ⟨hstrict,
    perPolymerWeight_image_eq_cylPolymerWeight S R hp0 β hΓ hlt,
    fun hm => wrapped_aliases_strictly_separated_of_diam_succ_lt S R hΓ hstrict hm⟩

/-- **MAIN THEOREM 4 (Conditional Generic Single-Polymer Strong-Coupling Geometric Tail):**
On the existing strong-coupling KP window `0 < β ≤ su2MultiPlaqBeta0`
(`400 * su2SpinSummedRho β * exp 1 ≤ 1 / 2`), for any finite family `Pfam : Finset (Finset α)`
satisfying the assumed size-`A` count bound `≤ 400^(A - 1)` and weight bound
`|w Γ| ≤ (su2SpinSummedRho β) ^ Γ.card` (not yet instantiated on `PerPlaq` clusters, Ursell
compatible-family sums, or `log Z`), the single-polymer KP weight sum above threshold `M ≥ 1`
satisfies:
  `∑_{Γ ∈ Pfam, |Γ| ≥ M} kpWeight w card Γ ≤ 2 * r * (400 * r)^(M - 1) ≤ 2 * r * (1 / 2)^(M - 1)`,
where `r = su2SpinSummedRho β * exp 1`. -/
theorem kp_tail_sum_ge_threshold_le {α : Type*} [DecidableEq α]
    (Pfam : Finset (Finset α)) (w : Finset α → ℝ) {β : ℝ}
    (hβ0 : 0 < β) (hβle : β ≤ su2MultiPlaqBeta0)
    (hw : ∀ Γ ∈ Pfam, |w Γ| ≤ (su2SpinSummedRho β) ^ Γ.card)
    (hcount : ∀ A : ℕ, 1 ≤ A → ((Pfam.filter (fun Γ => Γ.card = A)).card : ℝ) ≤ (400 : ℝ) ^ (A - 1))
    {M N : ℕ} (hM : 1 ≤ M) (hN : ∀ Γ ∈ Pfam, Γ.card ≤ N) :
    let r : ℝ := su2SpinSummedRho β * Real.exp 1
    ∑ Γ ∈ Pfam.filter (fun Γ => M ≤ Γ.card), kpWeight w (fun Γ => (Γ.card : ℝ)) Γ ≤
      2 * r * (400 * r) ^ (M - 1) ∧
    2 * r * (400 * r) ^ (M - 1) ≤ 2 * r * (1 / 2 : ℝ) ^ (M - 1) := by
  dsimp only
  let r : ℝ := su2SpinSummedRho β * Real.exp 1
  have hr_nn : 0 ≤ r := mul_nonneg (su2SpinSummedRho_nonneg β) (Real.exp_pos 1).le
  have h400r : 400 * r ≤ 1 / 2 := by
    simpa only [r, mul_assoc] using four_hundred_mul_rho_mul_e_le_half hβ0 hβle
  have htail_le :
      ∑ Γ ∈ Pfam.filter (fun Γ => M ≤ Γ.card), kpWeight w (fun Γ => (Γ.card : ℝ)) Γ ≤
        2 * r * (400 * r) ^ (M - 1) := by
    by_cases hMN : N < M
    · have hempty : Pfam.filter (fun Γ => M ≤ Γ.card) = ∅ := by
        ext Γ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
        intro hΓ; exact lt_of_le_of_lt (hN Γ hΓ) hMN
      rw [hempty, Finset.sum_empty]
      positivity
    · push Not at hMN
      have hterm : ∀ Γ ∈ Pfam.filter (fun Γ => M ≤ Γ.card),
          kpWeight w (fun Γ => (Γ.card : ℝ)) Γ ≤ r ^ Γ.card := by
        intro Γ hΓ
        unfold kpWeight
        have h1 := hw Γ (Finset.mem_filter.mp hΓ).1
        have h2 : Real.exp (Γ.card : ℝ) = (Real.exp 1) ^ Γ.card := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h2, mul_pow]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.exp_pos 1).le _)
      have hcover : Pfam.filter (fun Γ => M ≤ Γ.card) ⊆
          (Finset.Icc M N).biUnion (fun A => Pfam.filter (fun Γ => Γ.card = A)) := by
        intro Γ hΓ
        rcases Finset.mem_filter.mp hΓ with ⟨hΓP, hMle⟩
        exact Finset.mem_biUnion.mpr ⟨Γ.card, Finset.mem_Icc.mpr ⟨hMle, hN Γ hΓP⟩,
          Finset.mem_filter.mpr ⟨hΓP, rfl⟩⟩
      calc
        ∑ Γ ∈ Pfam.filter (fun Γ => M ≤ Γ.card), kpWeight w (fun Γ => (Γ.card : ℝ)) Γ
          ≤ ∑ Γ ∈ Pfam.filter (fun Γ => M ≤ Γ.card), r ^ Γ.card := Finset.sum_le_sum hterm
        _ ≤ ∑ Γ ∈ (Finset.Icc M N).biUnion (fun A => Pfam.filter (fun Γ => Γ.card = A)),
              r ^ Γ.card :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => pow_nonneg hr_nn _)
        _ ≤ ∑ A ∈ Finset.Icc M N, ∑ Γ ∈ Pfam.filter (fun Γ => Γ.card = A), r ^ Γ.card :=
            sum_biUnion_le _ _ (fun _ => pow_nonneg hr_nn _)
        _ ≤ ∑ A ∈ Finset.Icc M N, ((400 : ℝ) ^ (A - 1) * r ^ A) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hA1 : 1 ≤ A := le_trans hM (Finset.mem_Icc.mp hA).1
            have hconst : ∀ Γ ∈ Pfam.filter (fun Γ => Γ.card = A), r ^ Γ.card = r ^ A :=
              fun Γ hΓ => by rw [(Finset.mem_filter.mp hΓ).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcount A hA1) (pow_nonneg hr_nn A)
        _ = ∑ k ∈ Finset.range (N - M + 1), (r * (400 * r) ^ (M - 1) * (400 * r) ^ k) := by
            refine Finset.sum_nbij (fun A => A - M) ?_ ?_ ?_ ?_
            · intro A hA
              simp only [Finset.mem_Icc, Finset.mem_range] at hA ⊢; omega
            · intro A₁ h₁ A₂ h₂ heq
              dsimp only at heq
              simp only [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; omega
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_range] at hk
              exact ⟨k + M, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
            · intro A hA
              have hAM : M ≤ A := (Finset.mem_Icc.mp hA).1
              have hA1 : 1 ≤ A := le_trans hM hAM
              obtain ⟨m, rfl⟩ : ∃ m, A = m + 1 := ⟨A - 1, (Nat.sub_add_cancel hA1).symm⟩
              have hexp : m = (M - 1) + (m + 1 - M) := by omega
              rw [Nat.add_sub_cancel, pow_succ']
              calc (400 : ℝ) ^ m * (r * r ^ m)
                  = r * (400 * r) ^ m := by rw [mul_pow]; ring
                _ = r * (400 * r) ^ ((M - 1) + (m + 1 - M)) := by rw [← hexp]
                _ = r * (400 * r) ^ (M - 1) * (400 * r) ^ (m + 1 - M) := by rw [pow_add]; ring
        _ = (r * (400 * r) ^ (M - 1)) * ∑ k ∈ Finset.range (N - M + 1), (400 * r) ^ k :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (r * (400 * r) ^ (M - 1)) * 2 :=
            mul_le_mul_of_nonneg_left (geom_sum_le_two (by positivity) h400r _) (by positivity)
        _ = 2 * r * (400 * r) ^ (M - 1) := by ring
  refine ⟨htail_le, ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h400r (M - 1)) (by positivity)

/-- Coordinatewise periodic reduction preserves equality of two supports when
their union fits inside one strict period in every coordinate. -/
theorem periodicSite_image_eq_iff_of_joint_span {ι : Type*} (R : ℕ) [NeZero R]
    (s t : Set (ι → ℤ))
    (h : ∀ x ∈ s ∪ t, ∀ y ∈ s ∪ t, ∀ i, |x i - y i| < (R : ℤ)) :
    (fun (x : ι → ℤ) i => timeMod R (x i)) '' s =
      (fun (x : ι → ℤ) i => timeMod R (x i)) '' t ↔ s = t := by
  have hinj : Set.InjOn (fun (x : ι → ℤ) i => timeMod R (x i)) (s ∪ t) := by
    intro x hx y hy hxy
    funext i
    exact timeMod_injective_of_abs_sub_lt (h x hx y hy i) (congrFun hxy i)
  exact hinj.image_eq_image_iff Set.subset_union_left Set.subset_union_right

#print axioms periodicSite_image_eq_iff_of_joint_span

end MathIR.YM.SU2PeriodicCylinderClusterLift

#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.perPlaqLinks_projPlaq
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.perPlaqToPlaq_injective
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.spatialTorus3D_p0_injective
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.perWilsonZ_div_c0_pow_eq_sum_powerset
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.projLink_injOn_of_diam_lt
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.projPlaq_injOn_of_diam_lt
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.perPolymerWeight_image_eq_cylPolymerWeight
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.wrapped_aliases_strictly_separated_of_diam_succ_lt
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.boundary_wrapped_alias_bridge_at_diam_succ_eq
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.netZeroHomology_boxCluster_collides
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.verticalChain_card_and_diam
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.cylTemporalDiam_le_card
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.size_threshold_forces_lift_and_alias_separation
#print axioms MathIR.YM.SU2PeriodicCylinderClusterLift.kp_tail_sum_ge_threshold_le
