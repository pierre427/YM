/-
  MathIR/YM/SU2TemporalGaugeDobrushinMassGapWindowBridge.lean
  -----------------------------------------------------------
  Exact 4D Hypercubic Slab Temporal-Gauge Fixing (`U_t = 1`),
  Coordination Reduction (`18 → 14`), Halved Temporal-Gauge `SU(2)` Dobrushin
  Contraction (`7 * |β| < 1`), and Expanded Unconditional 4D Infinite-Volume
  OS Mass-Gap, Unique Vacuum & Exponential Clustering Window (`0 < β < 1/7`)
  on the Actual 4D `SU(2)` Wilson Measure
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports, zero `sorry`, zero
  `admit`, zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  Alignment note (2026-12-03), applies to every "unconditional" / "physical mass gap" phrase
  below. The covariance-decay theorems are proved at the stated strong-coupling window on
  finite lattices (lattice units), uniformly in volume, with no analytic hypotheses beyond
  locality and oscillation/Lipschitz data on the observables. The infinite-volume OS
  headline theorem is NOT hypothesis-free: it quantifies over an abstract observable family
  `obs n : Obs → Cfg → ℝ` with `pair`, shift `θ`, and takes as premises reflection
  positivity of its Gram matrices (`hOS_rp`, `hOS_link_rp`), eventual shift symmetry
  (`hOS_shift_symm`), and factorization/locality of `pair i (θ t j)` (`hobs_sep`), along a
  sequence of complexes satisfying the stated degree bounds. Its "mass gap" is the
  lattice-unit contraction rate of the constructed transfer operator `T_∞` on the
  vacuum-orthogonal complement; no continuum limit, no Wightman/OS reconstruction of a
  continuum theory, and no Clay-type mass gap is claimed. The window is deep strong
  coupling (`β · halfTr` convention, i.e. `(β/2) · ReTr`), where exponential clustering is
  classical (Osterwalder–Seiler); the content here is the formalization and the constant.

  Constructive Yang–Mills Wave (Categories C & D):
  Expands the unconditional 4D infinite-volume `SU(2)` Osterwalder–Schrader
  mass-gap, unique-vacuum, and exponential-clustering window from `0 < β < 1/9`
  (`SU2TuranBesselCovarianceAndDoubledMassGapBridge.lean`) to `0 < β < 1/7`
  (`≈ 0.14286`, a 28.6% jump over `1/9` and 2.57× the original `18 * tanh β < 1`
  threshold) on the actual 4D `SU(2)` Wilson measure by combining:
  - exact temporal-gauge fixing (`U_t = 1` on all temporal links of the 4D
    hypercubic slab `Slab4D Lx Ly Lz Lt`), and
  - the exact continuous `SU(2) ≅ S³` single-link staple-sensitivity bound
    `abs_su2TiltedExpect_sub_le` (`(1/4) * |β| * vec4Norm ΔS`).

  1. **Section 1 — Exact 4D Hypercubic Slab Lattice `Slab4D` & Temporal-Gauge
     Spanning-Forest Equivalence:**
     - Defines `Slab4D Lx Ly Lz Lt` with vertices
       `Fin Lx × Fin Ly × Fin Lz × Fin (Lt + 1)` (periodic spatial directions
       `x, y, z`, open temporal direction `t ∈ {0, ..., Lt}`), spatial links
       `SpatialLink Lx Ly Lz Lt`, temporal links `TimeLink Lx Ly Lz Lt`,
       all 4D spatial and temporal plaquettes `slab4DPlaqs Lx Ly Lz Lt`, and
       the explicit recursive temporal-gauge transformation `tempGaugeTransform`
       with `g(s, 0) = 1`, `g(s, t + 1) = g(s, t) * U_t(s, t)`.
     - Proves `tempGauge_timeLink_eq_one` (every temporal link transforms to
       `SU2.one`), `halfTr_plaqHolonomy_tempGauge_eq`, and
       `wilsonAction_tempGauge_eq` (the full 4D Wilson action is identically
       preserved).
     - Proves by Fubini factorization of `prodHaar (Slab4DLink Lx Ly Lz Lt)` and
       fixed-time-slice left/right Haar invariance of `prodHaar (SpatialLink ...)`
       that for EVERY bounded measurable gauge-invariant observable `f`:
       `wilsonExpect_full4D_eq_temporalGauge`:
         `wilsonExpect (prodHaar (Slab4DLink ...)) β (slab4DPlaqs ...) f`
           `= tempGaugeExpect Lx Ly Lz Lt β (fun Us => f (Sum.elim Us (fun _ => SU2.one)))`.
  2. **Section 2 — General Temporal-Gauge Complex `TempComplex` & Exact 4D
     Neighbor Coordination Bound (`14` instead of `18`):**
     - Defines `TempComplex src dst` on `Fin N → SU2` with 4-link spatial
       plaquettes (`C.spatial`) and 2-link temporal plaquettes (`C.temporal`,
       contributing `SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))`).
     - Proves the exact 4D temporal-gauge coordination bound
       `sum_sharedTempPlaqCount_le_fourteen`:
         `∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) ≤ 14`
       (`4 × 3 = 12` spatial neighbor incidences + `2 × 1 = 2` temporal neighbor
       incidences), strictly beating the un-gauge-fixed 4D bound of `18`.
     - Instantiates `slab4DTempComplex Lx Ly Lz Lt` for all `2 ≤ Lx, 2 ≤ Ly, 2 ≤ Lz`
       and proves every structural hypothesis: simplicity (`PlaqContainsOnce`),
       `≤ 4` incident spatial plaquettes per spatial link, `≤ 2` incident
       temporal pairs per spatial link, distinct endpoints `q.1 ≠ q.2`, and
       exact equality with the temporal-gauge action on `Slab4D Lx Ly Lz Lt`.
  3. **Section 3 — Exact `SU(2)` Temporal-Gauge Dobrushin Contraction (`7 * |β| < 1`):**
     - Proves exact single-link staple factorization
       `tempCondExpect_eq_su2TiltedExpect`, reuses `abs_su2TiltedExpect_sub_le`
       from `SU2TuranBesselCovarianceAndDoubledMassGapBridge`, and proves:
       * `tempCondExpect_su2Haar_single_neighbor_bound`:
           `|tempCondExpect β C i U' f - tempCondExpect β C i U f| ≤ (1 / 2) * |β| * sharedTempPlaqCount C i j`,
       * `su2TempDobrushin_4d_row_sum_le`:
           `∑ j, su2TempDobrushin β C i j ≤ 7 * |β|` (cutting `9 * |β|` down to `7 * |β|`),
       * `hasSiteOsc_tempHeatBathOp_su2TempDobrushin` and exact DLR invariance
         `tempExpect_tempHeatBathOp` / `cov_tempWilsonMeasure_tempHeatBathOp_eq`.
  4. **Section 4 — Expanded Unconditional 4D OS Mass-Gap, Unique Vacuum &
     Exponential Clustering Window (`0 < β < 1 / 7`):**
     - Defines `su2TempWindowMass β := -Real.log (7 * |β|)` and proves strict
       positivity on `0 < |β| < 1 / 7` and strict improvement over the `1 / 9`
       window (`one_ninth_lt_one_seventh`,
       `su2DoubledWindowMass_lt_su2TempWindowMass`,
       `su2TempWindowMass_pos_on_new_interval`,
       `beta_one_eighth_strictly_new_point`).
     - Proves volume-uniform exponential decay of connected covariances on
       `tempWilsonMeasure (prodHaar (Fin N)) β C` for all `0 < |β| < 1 / 7`
       (`wilson_4d_su2_temporal_gauge_covariance_exp_decay`), and transfers it
       directly to gauge-invariant observables on the full 4D `Slab4D` Wilson
       measure (`wilson_4d_slab_full_gauge_invariant_covariance_exp_decay`).
     - Constructs the infinite-volume OS Hilbert space `(H_∞, Ω_∞, T_∞)` with
       strictly positive physical mass gap `su2TempWindowMass β = -Real.log (7 * β)`,
       Dirichlet spectral gap, uniform connected correlator decay, and unique
       vacuum `Ω_∞` for ALL `0 < β < 1 / 7`
       (`su2_temporal_gauge_4d_window_os_mass_gap_and_unique_vacuum`).

  `what_it_does_not_establish`:
  - Extends the unconditional 4D `SU(2)` infinite-volume OS mass-gap and unique-
    vacuum window from `0 < β < 1/9 ≈ 0.11111` to `0 < β < 1/7 ≈ 0.14286`;
    does NOT extend to intermediate/weak coupling (`β → ∞`) or establish the 4D
    continuum limit `a → 0`.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/`
    runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGapBridge

set_option maxHeartbeats 800000

open scoped BigOperators ENNReal RealInnerProductSpace Topology
open MeasureTheory Filter Set Classical

namespace MathIR.YM.SU2TemporalGaugeDobrushinMassGapWindow

noncomputable section

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2TuranBesselCovarianceAndDoubledMassGap
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.ContinuumSchwingerSubsequence
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.SU2InfiniteVolumeOSHamiltonianGap
open MathIR.YM.WilsonTransferClusteringAndCriticalPath

-- ============================================================================
-- Section 1: Exact 4D Hypercubic Slab Lattice `Slab4D` & Temporal-Gauge
--            Spanning-Forest Equivalence (`U_t = 1`)
-- ============================================================================

section Slab4DTemporalGauge

/-- Periodic `+1` step on `Fin L` (requires no `NeZero L` since `x : Fin L` implies `0 < L`). -/
def stepFin {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- Periodic `-1` step on `Fin L`. -/
def predFin {L : ℕ} (x : Fin L) : Fin L :=
  ⟨(x.1 + L - 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

lemma stepFin_predFin {L : ℕ} (x : Fin L) : stepFin (predFin x) = x := by
  ext
  simp only [stepFin, predFin]
  have hx := x.isLt
  have h1 : (x.1 + L - 1) % L + 1 ≡ x.1 + L - 1 + 1 [MOD L] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ _)
  have h2 : x.1 + L - 1 + 1 = x.1 + L := by omega
  rw [Nat.ModEq] at h1
  rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma predFin_stepFin {L : ℕ} (x : Fin L) : predFin (stepFin x) = x := by
  ext
  simp only [stepFin, predFin]
  have hx := x.isLt
  by_cases hlast : x.1 + 1 = L
  · rw [hlast, Nat.mod_self, zero_add]
    have hlt : L - 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hlt : x.1 + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : x.1 + 1 + L - 1 = x.1 + L := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

lemma stepFin_injective {L : ℕ} : Function.Injective (@stepFin L) :=
  Function.LeftInverse.injective predFin_stepFin

lemma stepFin_ne_self {L : ℕ} (hL : 2 ≤ L) (x : Fin L) : stepFin x ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  simp only [stepFin] at hval
  have hx := x.isLt
  by_cases hlast : x.1 + 1 = L
  · rw [hlast, Nat.mod_self] at hval
    omega
  · have hlt : x.1 + 1 < L := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega

/-- 3D periodic spatial site `(x, y, z) ∈ Fin Lx × Fin Ly × Fin Lz`. -/
abbrev SpatialSite (Lx Ly Lz : ℕ) := Fin Lx × Fin Ly × Fin Lz

/-- Vertex `(x, y, z, t)` of the 4D hypercubic slab with periodic spatial directions
    `x, y, z` and open temporal direction `t ∈ {0, ..., Lt}`. -/
abbrev Slab4DVert (Lx Ly Lz Lt : ℕ) := SpatialSite Lx Ly Lz × Fin (Lt + 1)

/-- Spatial link `(μ, s, t)` at direction `μ ∈ {0, 1, 2}`, spatial site `s`, and time `t`. -/
abbrev SpatialLink (Lx Ly Lz Lt : ℕ) := Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1)

/-- Temporal link `(s, t)` connecting `(s, t)` to `(s, t + 1)` for `t : Fin Lt`. -/
abbrev TimeLink (Lx Ly Lz Lt : ℕ) := SpatialSite Lx Ly Lz × Fin Lt

/-- Full link set of the 4D hypercubic slab: spatial links ⊕ temporal links. -/
abbrev Slab4DLink (Lx Ly Lz Lt : ℕ) := SpatialLink Lx Ly Lz Lt ⊕ TimeLink Lx Ly Lz Lt

/-- Shift a 3D spatial site by `+1` along spatial direction `μ ∈ {0, 1, 2}`. -/
def shiftSpatial {Lx Ly Lz : ℕ} (μ : Fin 3) (s : SpatialSite Lx Ly Lz) : SpatialSite Lx Ly Lz :=
  match μ with
  | ⟨0, _⟩ => (stepFin s.1, s.2.1, s.2.2)
  | ⟨1, _⟩ => (s.1, stepFin s.2.1, s.2.2)
  | ⟨2, _⟩ => (s.1, s.2.1, stepFin s.2.2)

/-- Shift a 3D spatial site by `-1` along spatial direction `μ ∈ {0, 1, 2}`. -/
def unshiftSpatial {Lx Ly Lz : ℕ} (μ : Fin 3) (s : SpatialSite Lx Ly Lz) : SpatialSite Lx Ly Lz :=
  match μ with
  | ⟨0, _⟩ => (predFin s.1, s.2.1, s.2.2)
  | ⟨1, _⟩ => (s.1, predFin s.2.1, s.2.2)
  | ⟨2, _⟩ => (s.1, s.2.1, predFin s.2.2)

lemma shiftSpatial_unshiftSpatial {Lx Ly Lz : ℕ} (μ : Fin 3) (s : SpatialSite Lx Ly Lz) :
    shiftSpatial μ (unshiftSpatial μ s) = s := by
  fin_cases μ <;> simp [shiftSpatial, unshiftSpatial, stepFin_predFin]

lemma unshiftSpatial_shiftSpatial {Lx Ly Lz : ℕ} (μ : Fin 3) (s : SpatialSite Lx Ly Lz) :
    unshiftSpatial μ (shiftSpatial μ s) = s := by
  fin_cases μ <;> simp [shiftSpatial, unshiftSpatial, predFin_stepFin]

lemma shiftSpatial_comm {Lx Ly Lz : ℕ} (μ ν : Fin 3) (s : SpatialSite Lx Ly Lz) :
    shiftSpatial μ (shiftSpatial ν s) = shiftSpatial ν (shiftSpatial μ s) := by
  fin_cases μ <;> fin_cases ν <;> simp [shiftSpatial]

lemma shiftSpatial_ne_self {Lx Ly Lz : ℕ}
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (μ : Fin 3) (s : SpatialSite Lx Ly Lz) :
    shiftSpatial μ s ≠ s := by
  rcases s with ⟨x, y, z⟩
  fin_cases μ <;> intro h <;> simp only [shiftSpatial, Prod.mk.injEq] at h
  · exact stepFin_ne_self hLx x h.1
  · exact stepFin_ne_self hLy y h.2.1
  · exact stepFin_ne_self hLz z h.2.2

/-- Source vertex of a spatial link `(μ, s, t)` on `Slab4D Lx Ly Lz Lt`. -/
def spatialSrc (Lx Ly Lz Lt : ℕ) (e : SpatialLink Lx Ly Lz Lt) : Slab4DVert Lx Ly Lz Lt :=
  (e.2.1, e.2.2)

/-- Target vertex of a spatial link `(μ, s, t)` on `Slab4D Lx Ly Lz Lt`. -/
def spatialDst (Lx Ly Lz Lt : ℕ) (e : SpatialLink Lx Ly Lz Lt) : Slab4DVert Lx Ly Lz Lt :=
  (shiftSpatial e.1 e.2.1, e.2.2)

/-- Source vertex of any link (spatial or temporal) on `Slab4D Lx Ly Lz Lt`. -/
def slab4DSrc (Lx Ly Lz Lt : ℕ) : Slab4DLink Lx Ly Lz Lt → Slab4DVert Lx Ly Lz Lt
  | Sum.inl e => spatialSrc Lx Ly Lz Lt e
  | Sum.inr e => (e.1, e.2.castSucc)

/-- Target vertex of any link (spatial or temporal) on `Slab4D Lx Ly Lz Lt`. -/
def slab4DDst (Lx Ly Lz Lt : ℕ) : Slab4DLink Lx Ly Lz Lt → Slab4DVert Lx Ly Lz Lt
  | Sum.inl e => spatialDst Lx Ly Lz Lt e
  | Sum.inr e => (e.1, e.2.succ)

/-- The three ordered spatial plane pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def spatialPlaneDirs : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

lemma spatialPlaneDirs_fst_ne_snd (k : Fin 3) :
    (spatialPlaneDirs k).1 ≠ (spatialPlaneDirs k).2 := by
  fin_cases k <;> decide

/-- Spatial plaquette in plane `k ∈ {xy, xz, yz}` at base site `s` and time slice `t`,
    as a plaquette on the full 4D slab link set `Slab4DLink Lx Ly Lz Lt`. -/
def slabSpatialPlaq (Lx Ly Lz Lt : ℕ) (k : Fin 3)
    (s : SpatialSite Lx Ly Lz) (t : Fin (Lt + 1)) :
    Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) where
  e1 := ⟨Sum.inl ((spatialPlaneDirs k).1, s, t), true⟩
  e2 := ⟨Sum.inl ((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t), true⟩
  e3 := ⟨Sum.inl ((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t), false⟩
  e4 := ⟨Sum.inl ((spatialPlaneDirs k).2, s, t), false⟩
  h12 := rfl
  h23 := by
    simp only [OrientedLink.startV, OrientedLink.endV, slab4DDst, spatialDst, ↓reduceIte,
      Bool.false_eq_true, Prod.mk.injEq, and_true]
    exact shiftSpatial_comm _ _ s
  h34 := rfl
  h41 := rfl

/-- Spatial plaquette in plane `k ∈ {xy, xz, yz}` at base site `s` and time slice `t`,
    living purely on the spatial link set `SpatialLink Lx Ly Lz Lt`. -/
def pureSpatialPlaq (Lx Ly Lz Lt : ℕ) (k : Fin 3)
    (s : SpatialSite Lx Ly Lz) (t : Fin (Lt + 1)) :
    Plaq (spatialSrc Lx Ly Lz Lt) (spatialDst Lx Ly Lz Lt) where
  e1 := ⟨((spatialPlaneDirs k).1, s, t), true⟩
  e2 := ⟨((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t), true⟩
  e3 := ⟨((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t), false⟩
  e4 := ⟨((spatialPlaneDirs k).2, s, t), false⟩
  h12 := rfl
  h23 := by
    simp only [OrientedLink.startV, OrientedLink.endV, spatialDst, ↓reduceIte,
      Bool.false_eq_true, Prod.mk.injEq, and_true]
    exact shiftSpatial_comm _ _ s
  h34 := rfl
  h41 := rfl

/-- Temporal plaquette in the `(μ, t)` plane at spatial site `s` and time step `t : Fin Lt`
    on the full 4D slab `Slab4D Lx Ly Lz Lt`. -/
def slabTemporalPlaq (Lx Ly Lz Lt : ℕ) (μ : Fin 3)
    (s : SpatialSite Lx Ly Lz) (t : Fin Lt) :
    Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) where
  e1 := ⟨Sum.inl (μ, s, t.castSucc), true⟩
  e2 := ⟨Sum.inr (shiftSpatial μ s, t), true⟩
  e3 := ⟨Sum.inl (μ, s, t.succ), false⟩
  e4 := ⟨Sum.inr (s, t), false⟩
  h12 := rfl
  h23 := rfl
  h34 := rfl
  h41 := rfl

/-- Decidable equality on `Plaq src dst` when link equality is decidable. -/
instance instDecidableEqOrientedLink {V L : Type*} [DecidableEq L] {src dst : L → V} :
    DecidableEq (OrientedLink src dst) := fun a b =>
  match a, b with
  | ⟨l1, d1⟩, ⟨l2, d2⟩ =>
    if h : l1 = l2 ∧ d1 = d2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl⟩))

instance instDecidableEqPlaq {V L : Type*} [DecidableEq L] {src dst : L → V} :
    DecidableEq (Plaq src dst) := fun a b =>
  match a, b with
  | ⟨e1, e2, e3, e4, _, _, _, _⟩, ⟨f1, f2, f3, f4, _, _, _, _⟩ =>
    if h : e1 = f1 ∧ e2 = f2 ∧ e3 = f3 ∧ e4 = f4 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (fun heq => h (by cases heq; exact ⟨rfl, rfl, rfl, rfl⟩))

lemma slabSpatialPlaq_injective (Lx Ly Lz Lt : ℕ) :
    Function.Injective (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1) =>
      slabSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2) := by
  rintro ⟨k1, s1, t1⟩ ⟨k2, s2, t2⟩ h
  have h1 := congrArg (fun p => p.e1.link) h
  have h4 := congrArg (fun p => p.e4.link) h
  simp only [slabSpatialPlaq, Sum.inl.injEq, Prod.mk.injEq] at h1 h4
  have hk : k1 = k2 := by
    fin_cases k1 <;> fin_cases k2 <;> simp [spatialPlaneDirs] at h1 h4 ⊢
  subst hk
  exact Prod.ext rfl (Prod.ext h1.2.1 h1.2.2)

lemma pureSpatialPlaq_injective (Lx Ly Lz Lt : ℕ) :
    Function.Injective (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1) =>
      pureSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2) := by
  rintro ⟨k1, s1, t1⟩ ⟨k2, s2, t2⟩ h
  have h1 := congrArg (fun p => p.e1.link) h
  have h4 := congrArg (fun p => p.e4.link) h
  simp only [pureSpatialPlaq, Prod.mk.injEq] at h1 h4
  have hk : k1 = k2 := by
    fin_cases k1 <;> fin_cases k2 <;> simp [spatialPlaneDirs] at h1 h4 ⊢
  subst hk
  exact Prod.ext rfl (Prod.ext h1.2.1 h1.2.2)

lemma slabTemporalPlaq_injective (Lx Ly Lz Lt : ℕ) :
    Function.Injective (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin Lt =>
      slabTemporalPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2) := by
  rintro ⟨μ1, s1, t1⟩ ⟨μ2, s2, t2⟩ h
  have h1 := congrArg (fun p => p.e1.link) h
  have h4 := congrArg (fun p => p.e4.link) h
  simp only [slabTemporalPlaq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h4
  exact Prod.ext h1.1 (Prod.ext h1.2.1 h4.2)

/-- Finset of all spatial plaquettes on `Slab4D Lx Ly Lz Lt`. -/
def slab4DSpatialPlaqs (Lx Ly Lz Lt : ℕ) :
    Finset (Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)) :=
  Finset.univ.image (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1) =>
    slabSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2)

/-- Finset of all temporal plaquettes on `Slab4D Lx Ly Lz Lt`. -/
def slab4DTemporalPlaqs (Lx Ly Lz Lt : ℕ) :
    Finset (Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)) :=
  Finset.univ.image (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin Lt =>
    slabTemporalPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2)

lemma disjoint_slab4DSpatialPlaqs_temporal (Lx Ly Lz Lt : ℕ) :
    Disjoint (slab4DSpatialPlaqs Lx Ly Lz Lt) (slab4DTemporalPlaqs Lx Ly Lz Lt) := by
  rw [Finset.disjoint_left]
  intro p hpS hpT
  rcases Finset.mem_image.mp hpS with ⟨⟨k, s1, t1⟩, _, rfl⟩
  rcases Finset.mem_image.mp hpT with ⟨⟨μ, s2, t2⟩, _, heq⟩
  have h2 := congrArg (fun q => q.e2.link) heq
  simp [slabSpatialPlaq, slabTemporalPlaq] at h2

/-- Full set of 4D plaquettes (spatial ∪ temporal) on `Slab4D Lx Ly Lz Lt`. -/
def slab4DPlaqs (Lx Ly Lz Lt : ℕ) :
    Finset (Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)) :=
  slab4DSpatialPlaqs Lx Ly Lz Lt ∪ slab4DTemporalPlaqs Lx Ly Lz Lt

/-- The finite 4D hypercubic slab lattice `Slab4D Lx Ly Lz Lt` packaged as a `FiniteLattice`. -/
def Slab4D (Lx Ly Lz Lt : ℕ) : FiniteLattice where
  V := Slab4DVert Lx Ly Lz Lt
  L := Slab4DLink Lx Ly Lz Lt
  src := slab4DSrc Lx Ly Lz Lt
  dst := slab4DDst Lx Ly Lz Lt
  plaqs := slab4DPlaqs Lx Ly Lz Lt

/-- Recursive temporal-gauge group element along time:
    `g(s, 0) = 1`, `g(s, t + 1) = g(s, t) * U_t(s, t)`. -/
def tempGaugeRec {Lx Ly Lz Lt : ℕ} (Ut : TimeLink Lx Ly Lz Lt → SU2)
    (s : SpatialSite Lx Ly Lz) : (k : ℕ) → k ≤ Lt → SU2
  | 0, _ => SU2.one
  | k + 1, hk => SU2.mul (tempGaugeRec Ut s k (Nat.le_of_succ_le hk)) (Ut (s, ⟨k, hk⟩))

/-- Temporal-gauge transformation determined purely by the temporal link configuration `Ut`. -/
def tempGaugeOfTime {Lx Ly Lz Lt : ℕ} (Ut : TimeLink Lx Ly Lz Lt → SU2)
    (v : Slab4DVert Lx Ly Lz Lt) : SU2 :=
  tempGaugeRec Ut v.1 v.2.1 (Nat.lt_succ_iff.mp v.2.2)

/-- Explicit temporal-gauge transformation `g : Slab4DVert → SU2` on `Slab4D Lx Ly Lz Lt`. -/
def tempGaugeTransform {Lx Ly Lz Lt : ℕ} (U : Slab4DLink Lx Ly Lz Lt → SU2) :
    Slab4DVert Lx Ly Lz Lt → SU2 :=
  tempGaugeOfTime (U ∘ Sum.inr)

lemma tempGaugeOfTime_succ {Lx Ly Lz Lt : ℕ} (Ut : TimeLink Lx Ly Lz Lt → SU2)
    (s : SpatialSite Lx Ly Lz) (t : Fin Lt) :
    tempGaugeOfTime Ut (s, t.succ) =
      SU2.mul (tempGaugeOfTime Ut (s, t.castSucc)) (Ut (s, t)) := by
  unfold tempGaugeOfTime
  rcases t with ⟨k, hk⟩
  rfl

/-- **Exact Temporal-Gauge Fixing (`U_t = 1` on EVERY temporal link):** -/
theorem tempGauge_timeLink_eq_one {Lx Ly Lz Lt : ℕ}
    (U : Slab4DLink Lx Ly Lz Lt → SU2) (e : TimeLink Lx Ly Lz Lt) :
    gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)
      (tempGaugeTransform U) U (Sum.inr e) = SU2.one := by
  rcases e with ⟨s, t⟩
  unfold gaugeTransform slab4DSrc slab4DDst tempGaugeTransform
  rw [tempGaugeOfTime_succ]
  change SU2.mul (tempGaugeOfTime (U ∘ Sum.inr) (s, t.castSucc))
    (SU2.mul (U (Sum.inr (s, t)))
      (SU2.inv (SU2.mul (tempGaugeOfTime (U ∘ Sum.inr) (s, t.castSucc)) (U (Sum.inr (s, t)))))) =
    SU2.one
  rw [← SU2.mul_assoc, SU2.mul_inv_cancel]

/-- Every plaquette half-trace is identically preserved by `tempGaugeTransform`. -/
theorem halfTr_plaqHolonomy_tempGauge_eq {Lx Ly Lz Lt : ℕ}
    (U : Slab4DLink Lx Ly Lz Lt → SU2)
    (p : Plaq (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)) :
    SU2.halfTr (plaqHolonomy
      (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)
        (tempGaugeTransform U) U) p) =
      SU2.halfTr (plaqHolonomy U p) :=
  halfTr_plaqHolonomy_gaugeTransform (tempGaugeTransform U) U p

/-- The full 4D Wilson action on `Slab4D Lx Ly Lz Lt` is identically preserved by `tempGaugeTransform`. -/
theorem wilsonAction_tempGauge_eq {Lx Ly Lz Lt : ℕ}
    (U : Slab4DLink Lx Ly Lz Lt → SU2) :
    wilsonAction (slab4DPlaqs Lx Ly Lz Lt)
      (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt)
        (tempGaugeTransform U) U) =
      wilsonAction (slab4DPlaqs Lx Ly Lz Lt) U :=
  wilsonAction_gaugeTransform (tempGaugeTransform U) (slab4DPlaqs Lx Ly Lz Lt) U

/-- Pure spatial-link temporal-gauge Wilson action on `SpatialLink Lx Ly Lz Lt → SU2`:
    sum of 4-link spatial plaquettes plus 2-link temporal plaquettes
    `halfTr (Us (μ, s, t) * (Us (μ, s, t+1))⁻¹)`. -/
def tempGaugeAction (Lx Ly Lz Lt : ℕ) (Us : SpatialLink Lx Ly Lz Lt → SU2) : ℝ :=
  (∑ idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1),
      SU2.halfTr (plaqHolonomy Us (pureSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2))) +
  (∑ idx : Fin 3 × SpatialSite Lx Ly Lz × Fin Lt,
      SU2.halfTr (SU2.mul (Us (idx.1, idx.2.1, idx.2.2.castSucc))
        (SU2.inv (Us (idx.1, idx.2.1, idx.2.2.succ)))))

lemma wilsonAction_slab4D_elim_one (Lx Ly Lz Lt : ℕ)
    (Us : SpatialLink Lx Ly Lz Lt → SU2) :
    wilsonAction (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim Us (fun _ => SU2.one)) =
      tempGaugeAction Lx Ly Lz Lt Us := by
  unfold wilsonAction slab4DPlaqs tempGaugeAction
  rw [Finset.sum_union (disjoint_slab4DSpatialPlaqs_temporal Lx Ly Lz Lt)]
  unfold slab4DSpatialPlaqs slab4DTemporalPlaqs
  rw [Finset.sum_image (fun a _ b _ h => slabSpatialPlaq_injective Lx Ly Lz Lt h),
      Finset.sum_image (fun a _ b _ h => slabTemporalPlaq_injective Lx Ly Lz Lt h)]
  congr 1
  refine Finset.sum_congr rfl fun idx _ => ?_
  unfold plaqHolonomy slabTemporalPlaq OrientedLink.eval
  simp only [↓reduceIte, Bool.false_eq_true, Sum.elim_inl, Sum.elim_inr]
  have hone : SU2.inv SU2.one = SU2.one := by ext <;> simp [SU2.inv, SU2.one]
  rw [hone, SU2.mul_one, SU2.one_mul]

/-- Temporal-gauge Boltzmann weight on `SpatialLink Lx Ly Lz Lt → SU2`. -/
def tempGaugeWeight (Lx Ly Lz Lt : ℕ) (β : ℝ) (Us : SpatialLink Lx Ly Lz Lt → SU2) : ℝ :=
  Real.exp (β * tempGaugeAction Lx Ly Lz Lt Us)

/-- Temporal-gauge partition function on `prodHaar (SpatialLink Lx Ly Lz Lt)`. -/
def tempGaugeZ (Lx Ly Lz Lt : ℕ) (β : ℝ) : ℝ :=
  ∫ Us, tempGaugeWeight Lx Ly Lz Lt β Us ∂(prodHaar (SpatialLink Lx Ly Lz Lt))

/-- Temporal-gauge expectation on `prodHaar (SpatialLink Lx Ly Lz Lt)`. -/
def tempGaugeExpect (Lx Ly Lz Lt : ℕ) (β : ℝ)
    (F : (SpatialLink Lx Ly Lz Lt → SU2) → ℝ) : ℝ :=
  (∫ Us, F Us * tempGaugeWeight Lx Ly Lz Lt β Us ∂(prodHaar (SpatialLink Lx Ly Lz Lt))) /
    tempGaugeZ Lx Ly Lz Lt β

-- Product-Haar splitting `(α ⊕ β → SU2) ≃ᵐ (α → SU2) × (β → SU2)`.

private def sumLinkEquiv (α β : Type*) : (α ⊕ β → SU2) ≃ᵐ (α → SU2) × (β → SU2) where
  toFun U := (U ∘ Sum.inl, U ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv U := by funext x; cases x <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (measurable_pi_lambda _ fun a => measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_lambda _ fun b => measurable_pi_apply (Sum.inr b))
  measurable_invFun := by
    refine measurable_pi_lambda _ fun x => ?_
    cases x with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd

private lemma measurePreserving_sumLinkEquiv_symm (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (sumLinkEquiv α β).symm
      ((prodHaar α).prod (prodHaar β)) (prodHaar (α ⊕ β)) := by
  refine ⟨(sumLinkEquiv α β).symm.measurable, ?_⟩
  unfold prodHaar
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sumLinkEquiv α β).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre :
      (sumLinkEquiv α β).symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun a : α => s (Sum.inl a))) ×ˢ (Set.univ.pi (fun b : β => s (Sum.inr b))) := by
    ext ⟨Us, Ut⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, sumLinkEquiv]
    constructor
    · intro h
      exact ⟨fun a => h (Sum.inl a), fun b => h (Sum.inr b)⟩
    · rintro ⟨ha, hb⟩ x
      cases x with
      | inl a => exact ha a
      | inr b => exact hb b
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]

/-- **Exact Spatial-Link Integral Reduction via Temporal-Gauge Fixing:**
    For EVERY bounded measurable gauge-invariant observable `F : (Slab4DLink → SU2) → ℝ`,
    its unnormalized Wilson integral over `prodHaar (Slab4DLink Lx Ly Lz Lt)` equals the
    temporal-gauge spatial-link integral over `prodHaar (SpatialLink Lx Ly Lz Lt)`. -/
theorem integral_full4D_eq_temporalGauge {Lx Ly Lz Lt : ℕ} (β : ℝ)
    {F : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ} {M : ℝ}
    (hF_meas : Measurable F)
    (hF_bd : ∀ U, |F U| ≤ M)
    (hF_inv : ∀ (g : Slab4DVert Lx Ly Lz Lt → SU2) (U : Slab4DLink Lx Ly Lz Lt → SU2),
      F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U) :
    ∫ U, F U * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) U
        ∂(prodHaar (Slab4DLink Lx Ly Lz Lt)) =
      ∫ Us, F (Sum.elim Us (fun _ => SU2.one)) * tempGaugeWeight Lx Ly Lz Lt β Us
        ∂(prodHaar (SpatialLink Lx Ly Lz Lt)) := by
  set α := SpatialLink Lx Ly Lz Lt
  set γ := TimeLink Lx Ly Lz Lt
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hmp := measurePreserving_sumLinkEquiv_symm α γ
  have htrans := hmp.integral_comp (sumLinkEquiv α γ).symm.measurableEmbedding
    (fun U => F U * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) U)
  rw [← htrans]
  have hint_prod :
      Integrable (fun p : (α → SU2) × (γ → SU2) =>
        F (Sum.elim p.1 p.2) * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim p.1 p.2))
        ((prodHaar α).prod (prodHaar γ)) := by
    refine Integrable.of_bound
      ((hF_meas.comp (sumLinkEquiv α γ).symm.measurable).mul
        ((measurable_wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt)).comp
          (sumLinkEquiv α γ).symm.measurable)).aestronglyMeasurable
      (M * Real.exp (|β| * ((slab4DPlaqs Lx Ly Lz Lt).card : ℝ)))
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonWeight_pos β _ _)]
    exact mul_le_mul (hF_bd _) (wilsonWeight_pos_and_bounded β _ _).2
      (wilsonWeight_pos _ _ _).le hM_nn
  change ∫ p : (α → SU2) × (γ → SU2),
      F (Sum.elim p.1 p.2) * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim p.1 p.2)
      ∂((prodHaar α).prod (prodHaar γ)) = _
  rw [integral_prod_symm _ hint_prod]
  have hinner : ∀ Ut : γ → SU2,
      (∫ Us : α → SU2,
        F (Sum.elim Us Ut) * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim Us Ut)
        ∂(prodHaar α)) =
      ∫ Us : α → SU2,
        F (Sum.elim Us (fun _ => SU2.one)) * tempGaugeWeight Lx Ly Lz Lt β Us
        ∂(prodHaar α) := by
    intro Ut
    set g : Slab4DVert Lx Ly Lz Lt → SU2 := tempGaugeOfTime Ut
    have hgt : ∀ Us : α → SU2,
        gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g (Sum.elim Us Ut) =
          Sum.elim (gaugeTransform (spatialSrc Lx Ly Lz Lt) (spatialDst Lx Ly Lz Lt) g Us)
            (fun _ => SU2.one) := by
      intro Us
      funext l
      cases l with
      | inl e => rfl
      | inr e =>
        have h1 := tempGauge_timeLink_eq_one (Sum.elim Us Ut) e
        simpa [tempGaugeTransform, g, Function.comp_def] using h1
    have hpt : ∀ Us : α → SU2,
        F (Sum.elim Us Ut) * wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim Us Ut) =
          (fun W : α → SU2 => F (Sum.elim W (fun _ => SU2.one)) * tempGaugeWeight Lx Ly Lz Lt β W)
            (gaugeTransform (spatialSrc Lx Ly Lz Lt) (spatialDst Lx Ly Lz Lt) g Us) := by
      intro Us
      rw [← hF_inv g (Sum.elim Us Ut)]
      have hw : wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt) (Sum.elim Us Ut) =
          wilsonWeight β (slab4DPlaqs Lx Ly Lz Lt)
            (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g (Sum.elim Us Ut)) := by
        unfold wilsonWeight
        rw [wilsonAction_gaugeTransform]
      rw [hw, hgt Us]
      unfold wilsonWeight tempGaugeWeight
      rw [wilsonAction_slab4D_elim_one]
    simp_rw [hpt]
    exact (measurePreserving_gaugeTransform (src := spatialSrc Lx Ly Lz Lt)
      (dst := spatialDst Lx Ly Lz Lt) g).integral_comp
      (gaugeTransformEquiv (spatialSrc Lx Ly Lz Lt) (spatialDst Lx Ly Lz Lt) g).measurableEmbedding
      (fun W : α → SU2 => F (Sum.elim W (fun _ => SU2.one)) * tempGaugeWeight Lx Ly Lz Lt β W)
  simp_rw [hinner]
  haveI : IsProbabilityMeasure (prodHaar γ) := isProbabilityMeasure_prodHaar γ
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- **Exact Partition Function Equality Between Full 4D `Slab4D` and Temporal Gauge:** -/
theorem wilsonZ_full4D_eq_temporalGauge (Lx Ly Lz Lt : ℕ) (β : ℝ) :
    wilsonZ (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt) =
      tempGaugeZ Lx Ly Lz Lt β := by
  have h := integral_full4D_eq_temporalGauge (Lx := Lx) (Ly := Ly) (Lz := Lz) (Lt := Lt) β
    (F := fun _ => (1 : ℝ)) (M := 1) measurable_const (fun _ => by norm_num) (fun _ _ => rfl)
  simpa [wilsonZ, tempGaugeZ] using h

/-- **HEADLINE THEOREM 1 — EXACT 4D TEMPORAL-GAUGE SPANNING-FOREST EQUIVALENCE:**
    For EVERY bounded measurable gauge-invariant observable `f` on `Slab4D Lx Ly Lz Lt`
    (in particular every Wilson loop and plaquette correlator), its expectation under
    the full 4D `SU(2)` Wilson measure equals its expectation under the temporal-gauge
    spatial-link Wilson measure on `SpatialLink Lx Ly Lz Lt → SU2` (`U_t = 1`). -/
theorem wilsonExpect_full4D_eq_temporalGauge {Lx Ly Lz Lt : ℕ} (β : ℝ)
    {f : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ} {M : ℝ}
    (hf_meas : Measurable f)
    (hf_bd : ∀ U, |f U| ≤ M)
    (hf_inv : ∀ (g : Slab4DVert Lx Ly Lz Lt → SU2) (U : Slab4DLink Lx Ly Lz Lt → SU2),
      f (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = f U) :
    wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt) f =
      tempGaugeExpect Lx Ly Lz Lt β (fun Us => f (Sum.elim Us (fun _ => SU2.one))) := by
  unfold wilsonExpect tempGaugeExpect
  rw [integral_full4D_eq_temporalGauge β hf_meas hf_bd hf_inv,
      wilsonZ_full4D_eq_temporalGauge Lx Ly Lz Lt β, div_eq_inv_mul]

end Slab4DTemporalGauge

-- ============================================================================
-- Section 2: General Temporal-Gauge Complex `TempComplex` & Exact 4D Neighbor
--            Coordination Bound (`14` instead of `18`)
-- ============================================================================

section TemporalGaugeComplex

/-- A temporal-gauge Wilson complex on `Fin N → SU2`:
    - `spatial`: 4-link spatial plaquettes contributing `halfTr (plaqHolonomy U p)`,
    - `temporal`: 2-link temporal plaquettes `(e1, e2)` contributing `halfTr (U e1 * (U e2)⁻¹)`. -/
structure TempComplex {V : Type*} {N : ℕ} (src dst : Fin N → V) where
  spatial : Finset (Plaq src dst)
  temporal : Finset (Fin N × Fin N)

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Temporal-gauge Wilson action on `TempComplex src dst`. -/
def tempAction (C : TempComplex src dst) (U : Fin N → SU2) : ℝ :=
  wilsonAction C.spatial U +
    ∑ q ∈ C.temporal, SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))

/-- Temporal-gauge Boltzmann weight `exp(β * tempAction C U)`. -/
def tempWeight (β : ℝ) (C : TempComplex src dst) (U : Fin N → SU2) : ℝ :=
  Real.exp (β * tempAction C U)

/-- Temporal-gauge partition function `Z(β, C) = ∫ exp(β * tempAction C U) dμ₀`. -/
def tempZ (μ₀ : Measure (Fin N → SU2)) (β : ℝ) (C : TempComplex src dst) : ℝ :=
  ∫ U, tempWeight β C U ∂μ₀

/-- Temporal-gauge probability measure `dμ_{β, C} = (1 / Z) exp(β * tempAction C U) dμ₀`. -/
def tempWilsonMeasure (μ₀ : Measure (Fin N → SU2)) (β : ℝ) (C : TempComplex src dst) :
    Measure (Fin N → SU2) :=
  (ENNReal.ofReal (tempZ μ₀ β C))⁻¹ •
    μ₀.withDensity (fun U => ENNReal.ofReal (tempWeight β C U))

/-- Temporal-gauge expectation `E_{β, C}[F] = (∫ F * tempWeight dμ₀) / tempZ`. -/
def tempExpect (μ₀ : Measure (Fin N → SU2)) (β : ℝ) (C : TempComplex src dst)
    (F : (Fin N → SU2) → ℝ) : ℝ :=
  (∫ U, F U * tempWeight β C U ∂μ₀) / tempZ μ₀ β C

lemma measurable_tempAction (C : TempComplex src dst) :
    Measurable (tempAction C) := by
  unfold tempAction
  refine (measurable_wilsonAction C.spatial).add ?_
  refine Finset.measurable_sum C.temporal fun q _ => ?_
  have hpair : Measurable (fun U : Fin N → SU2 => (U q.1, SU2.inv (U q.2))) :=
    (measurable_pi_apply q.1).prodMk (SU2.measurable_inv.comp (measurable_pi_apply q.2))
  exact SU2.measurable_halfTr.comp (SU2.measurable_mul.comp hpair)

lemma measurable_tempWeight (β : ℝ) (C : TempComplex src dst) :
    Measurable (tempWeight β C) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_tempAction C))

lemma abs_tempAction_le (C : TempComplex src dst) (U : Fin N → SU2) :
    |tempAction C U| ≤ (C.spatial.card : ℝ) + (C.temporal.card : ℝ) := by
  unfold tempAction
  have h1 := abs_wilsonAction_le C.spatial U
  have h2 : |∑ q ∈ C.temporal, SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))| ≤
      (C.temporal.card : ℝ) := by
    calc
      |∑ q ∈ C.temporal, SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))|
          ≤ ∑ q ∈ C.temporal, |SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ C.temporal, (1 : ℝ) := Finset.sum_le_sum fun _ _ => SU2.abs_halfTr_le_one _
      _ = (C.temporal.card : ℝ) := by simp
  linarith [abs_add_le (wilsonAction C.spatial U)
    (∑ q ∈ C.temporal, SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2))))]

lemma tempWeight_pos (β : ℝ) (C : TempComplex src dst) (U : Fin N → SU2) :
    0 < tempWeight β C U :=
  Real.exp_pos _

lemma tempWeight_le (β : ℝ) (C : TempComplex src dst) (U : Fin N → SU2) :
    tempWeight β C U ≤ Real.exp (|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ))) := by
  unfold tempWeight
  refine Real.exp_le_exp.mpr ?_
  calc
    β * tempAction C U ≤ |β * tempAction C U| := le_abs_self _
    _ = |β| * |tempAction C U| := abs_mul _ _
    _ ≤ |β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (abs_tempAction_le C U) (abs_nonneg β)

lemma integrable_tempWeight (μ₀ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (C : TempComplex src dst) :
    Integrable (tempWeight β C) μ₀ :=
  Integrable.of_bound (measurable_tempWeight β C).aestronglyMeasurable
    (Real.exp (|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ))))
    (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_pos (tempWeight_pos β C U)]
      exact tempWeight_le β C U)

lemma tempZ_pos (μ₀ : Measure (Fin N → SU2)) [IsProbabilityMeasure μ₀]
    (β : ℝ) (C : TempComplex src dst) :
    0 < tempZ μ₀ β C := by
  have hlo : Real.exp (-(|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ)))) ≤
      tempZ μ₀ β C := by
    unfold tempZ
    have hc : ∫ _U : Fin N → SU2,
        Real.exp (-(|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ)))) ∂μ₀ =
        Real.exp (-(|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ)))) := by simp
    rw [← hc]
    refine integral_mono (integrable_const _) (integrable_tempWeight μ₀ β C) fun U => ?_
    refine Real.exp_le_exp.mpr ?_
    have habs : |β * tempAction C U| ≤ |β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_tempAction_le C U) (abs_nonneg β)
    exact (abs_le.mp habs).1
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

lemma isProbabilityMeasure_tempWilsonMeasure (μ₀ : Measure (Fin N → SU2))
    [IsProbabilityMeasure μ₀] (β : ℝ) (C : TempComplex src dst) :
    IsProbabilityMeasure (tempWilsonMeasure μ₀ β C) := by
  refine ⟨?_⟩
  unfold tempWilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ U, ENNReal.ofReal (tempWeight β C U) ∂μ₀ = ENNReal.ofReal (tempZ μ₀ β C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_tempWeight μ₀ β C)
      (Eventually.of_forall fun U => (tempWeight_pos β C U).le)]
    rfl
  rw [hlint]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tempZ_pos μ₀ β C)).ne'
    ENNReal.ofReal_ne_top

theorem integral_tempWilsonMeasure_eq_tempExpect (μ₀ : Measure (Fin N → SU2))
    [IsProbabilityMeasure μ₀] (β : ℝ) (C : TempComplex src dst)
    (F : (Fin N → SU2) → ℝ) :
    ∫ U, F U ∂(tempWilsonMeasure μ₀ β C) = tempExpect μ₀ β C F := by
  unfold tempWilsonMeasure tempExpect
  rw [integral_smul_measure]
  have hwd :
      ∫ U, F U ∂(μ₀.withDensity (fun U => ENNReal.ofReal (tempWeight β C U))) =
        ∫ U, (ENNReal.ofReal (tempWeight β C U)).toReal • F U ∂μ₀ :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (measurable_tempWeight β C))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F
  rw [hwd]
  have hZpos := tempZ_pos μ₀ β C
  rw [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (tempWeight_pos β C U).le, mul_comm]

-- Incident & shared temporal pairs and exact `14` neighbor-incidence bound.

/-- Temporal plaquettes incident to dynamical spatial link `i`. -/
def incidentTempPairs (T : Finset (Fin N × Fin N)) (i : Fin N) : Finset (Fin N × Fin N) :=
  T.filter (fun q => q.1 = i ∨ q.2 = i)

/-- Temporal plaquettes NOT incident to dynamical spatial link `i`. -/
def nonIncidentTempPairs (T : Finset (Fin N × Fin N)) (i : Fin N) : Finset (Fin N × Fin N) :=
  T.filter (fun q => ¬(q.1 = i ∨ q.2 = i))

/-- Temporal plaquettes shared by dynamical spatial links `i` and `j`. -/
def sharedTempPairs (T : Finset (Fin N × Fin N)) (i j : Fin N) : Finset (Fin N × Fin N) :=
  T.filter (fun q => (q.1 = i ∨ q.2 = i) ∧ (q.1 = j ∨ q.2 = j))

/-- Total number of temporal-gauge plaquettes (spatial + temporal) shared by `i` and `j`. -/
def sharedTempPlaqCount (C : TempComplex src dst) (i j : Fin N) : ℕ :=
  (sharedPlaqs C.spatial i j).card + (sharedTempPairs C.temporal i j).card

lemma sharedTempPairs_comm (T : Finset (Fin N × Fin N)) (i j : Fin N) :
    sharedTempPairs T i j = sharedTempPairs T j i := by
  ext q
  simp only [sharedTempPairs, Finset.mem_filter]
  tauto

lemma sharedTempPairs_eq_filter_incident (T : Finset (Fin N × Fin N)) (i j : Fin N) :
    sharedTempPairs T i j = (incidentTempPairs T i).filter (fun q => q.1 = j ∨ q.2 = j) := by
  ext q
  simp only [sharedTempPairs, incidentTempPairs, Finset.mem_filter]
  tauto

lemma sharedTempPlaqCount_comm (C : TempComplex src dst) (i j : Fin N) :
    sharedTempPlaqCount C i j = sharedTempPlaqCount C j i := by
  unfold sharedTempPlaqCount
  rw [sharedPlaqs_comm, sharedTempPairs_comm]

/-- For every temporal pair set `T` with distinct endpoints `q.1 ≠ q.2`, each incident
    temporal pair contributes **EXACTLY `1`** dynamical neighbor `j ≠ i`. -/
theorem sum_sharedTempPairs_card_eq_incident (T : Finset (Fin N × Fin N))
    (hdistinct : ∀ q ∈ T, q.1 ≠ q.2) (i : Fin N) :
    ∑ j : Fin N, (if i = j then 0 else (sharedTempPairs T i j).card) =
      (incidentTempPairs T i).card := by
  have hrew :
      ∑ j : Fin N, (if i = j then 0 else (sharedTempPairs T i j).card) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j),
          ∑ q ∈ incidentTempPairs T i, (if q.1 = j ∨ q.2 = j then (1 : ℕ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h, if_pos h, sharedTempPairs_eq_filter_incident, Finset.card_filter]
  rw [hrew, Finset.sum_comm]
  have hinner : ∀ q ∈ incidentTempPairs T i,
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => i ≠ j),
        (if q.1 = j ∨ q.2 = j then (1 : ℕ) else 0) = 1 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqT, hqi⟩
    have hne := hdistinct q hqT
    rcases hqi with hq1 | hq2
    · have hfilt :
          (Finset.univ.filter (fun j : Fin N => i ≠ j)).filter (fun j => q.1 = j ∨ q.2 = j) =
            {q.2} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hij, rfl | rfl⟩
          · exact absurd hq1.symm hij
          · rfl
        · rintro rfl
          exact ⟨by rw [← hq1]; exact hne, Or.inr rfl⟩
      rw [← Finset.card_filter, hfilt, Finset.card_singleton]
    · have hfilt :
          (Finset.univ.filter (fun j : Fin N => i ≠ j)).filter (fun j => q.1 = j ∨ q.2 = j) =
            {q.1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hij, rfl | rfl⟩
          · rfl
          · exact absurd hq2.symm hij
        · rintro rfl
          exact ⟨by rw [← hq2]; exact hne.symm, Or.inl rfl⟩
      rw [← Finset.card_filter, hfilt, Finset.card_singleton]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- **HEADLINE THEOREM 2 — EXACT TEMPORAL-GAUGE 4D NEIGHBOR COORDINATION BOUND (`14` instead of `18`):**
    In temporal gauge on a 4D hypercubic lattice, every dynamical spatial link `i`
    belongs to at most `4` spatial plaquettes (`4 × 3 = 12` neighbor incidences)
    and at most `2` temporal plaquettes (`2 × 1 = 2` neighbor incidences), giving
    total dynamical neighbor-plaquette incidence sum **AT MOST `14`** (strictly
    beating the un-gauge-fixed 4D bound of `18`). -/
theorem sum_sharedTempPlaqCount_le_fourteen (C : TempComplex src dst)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (i : Fin N) :
    ∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) ≤ 14 := by
  have hsplit :
      ∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) =
        (∑ j : Fin N, (if i = j then 0 else (sharedPlaqs C.spatial i j).card)) +
        (∑ j : Fin N, (if i = j then 0 else (sharedTempPairs C.temporal i j).card)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold sharedTempPlaqCount
    split_ifs <;> simp
  rw [hsplit]
  have h1 : ∑ j : Fin N, (if i = j then 0 else (sharedPlaqs C.spatial i j).card) ≤ 12 := by
    have h := le_trans (sum_sharedPlaqs_card_le_three_mul_incident C.spatial i)
      (Nat.mul_le_mul_left 3 (hsp i))
    omega
  have h2 : ∑ j : Fin N, (if i = j then 0 else (sharedTempPairs C.temporal i j).card) ≤ 2 := by
    rw [sum_sharedTempPairs_card_eq_incident C.temporal hdistinct i]
    exact htm i
  omega

-- ============================================================================
-- Concrete Instantiation on `Slab4D Lx Ly Lz Lt` (`2 ≤ Lx, 2 ≤ Ly, 2 ≤ Lz`)
-- ============================================================================

section Slab4DInstantiation

/-- Number of dynamical spatial links on `Slab4D Lx Ly Lz Lt`. -/
abbrev slab4DSpatialCard (Lx Ly Lz Lt : ℕ) : ℕ :=
  Fintype.card (SpatialLink Lx Ly Lz Lt)

/-- Canonical numbering `SpatialLink Lx Ly Lz Lt ≃ Fin (slab4DSpatialCard Lx Ly Lz Lt)`. -/
def slab4DSpatialEquiv (Lx Ly Lz Lt : ℕ) :
    SpatialLink Lx Ly Lz Lt ≃ Fin (slab4DSpatialCard Lx Ly Lz Lt) :=
  Fintype.equivFin (SpatialLink Lx Ly Lz Lt)

/-- Indexed spatial source map on `Fin (slab4DSpatialCard Lx Ly Lz Lt)`. -/
def slab4DFinSrc (Lx Ly Lz Lt : ℕ) (i : Fin (slab4DSpatialCard Lx Ly Lz Lt)) :
    Slab4DVert Lx Ly Lz Lt :=
  spatialSrc Lx Ly Lz Lt ((slab4DSpatialEquiv Lx Ly Lz Lt).symm i)

/-- Indexed spatial target map on `Fin (slab4DSpatialCard Lx Ly Lz Lt)`. -/
def slab4DFinDst (Lx Ly Lz Lt : ℕ) (i : Fin (slab4DSpatialCard Lx Ly Lz Lt)) :
    Slab4DVert Lx Ly Lz Lt :=
  spatialDst Lx Ly Lz Lt ((slab4DSpatialEquiv Lx Ly Lz Lt).symm i)

/-- Indexed spatial plaquette on `Fin (slab4DSpatialCard Lx Ly Lz Lt)`. -/
def slab4DFinSpatialPlaq (Lx Ly Lz Lt : ℕ) (k : Fin 3)
    (s : SpatialSite Lx Ly Lz) (t : Fin (Lt + 1)) :
    Plaq (slab4DFinSrc Lx Ly Lz Lt) (slab4DFinDst Lx Ly Lz Lt) where
  e1 := ⟨slab4DSpatialEquiv Lx Ly Lz Lt ((spatialPlaneDirs k).1, s, t), true⟩
  e2 := ⟨slab4DSpatialEquiv Lx Ly Lz Lt
          ((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t), true⟩
  e3 := ⟨slab4DSpatialEquiv Lx Ly Lz Lt
          ((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t), false⟩
  e4 := ⟨slab4DSpatialEquiv Lx Ly Lz Lt ((spatialPlaneDirs k).2, s, t), false⟩
  h12 := by simp [OrientedLink.startV, OrientedLink.endV, slab4DFinSrc, slab4DFinDst,
    spatialSrc, spatialDst]
  h23 := by
    simp only [OrientedLink.startV, OrientedLink.endV, slab4DFinDst, spatialDst,
      Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true]
    exact shiftSpatial_comm _ _ s
  h34 := by simp [OrientedLink.startV, OrientedLink.endV, slab4DFinSrc, slab4DFinDst,
    spatialSrc, spatialDst]
  h41 := by simp [OrientedLink.startV, OrientedLink.endV, slab4DFinSrc, spatialSrc]

lemma slab4DFinSpatialPlaq_injective (Lx Ly Lz Lt : ℕ) :
    Function.Injective (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1) =>
      slab4DFinSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2) := by
  rintro ⟨k1, s1, t1⟩ ⟨k2, s2, t2⟩ h
  have h1 := (slab4DSpatialEquiv Lx Ly Lz Lt).injective (congrArg (fun p => p.e1.link) h)
  have h4 := (slab4DSpatialEquiv Lx Ly Lz Lt).injective (congrArg (fun p => p.e4.link) h)
  simp only [Prod.mk.injEq] at h1 h4
  have hk : k1 = k2 := by
    fin_cases k1 <;> fin_cases k2 <;> simp [spatialPlaneDirs] at h1 h4 ⊢
  subst hk
  exact Prod.ext rfl (Prod.ext h1.2.1 h1.2.2)

/-- Indexed temporal pair `(e(μ, s, t), e(μ, s, t+1))` on `Fin (slab4DSpatialCard Lx Ly Lz Lt)`. -/
def slab4DFinTempPair (Lx Ly Lz Lt : ℕ) (μ : Fin 3)
    (s : SpatialSite Lx Ly Lz) (t : Fin Lt) :
    Fin (slab4DSpatialCard Lx Ly Lz Lt) × Fin (slab4DSpatialCard Lx Ly Lz Lt) :=
  (slab4DSpatialEquiv Lx Ly Lz Lt (μ, s, t.castSucc),
   slab4DSpatialEquiv Lx Ly Lz Lt (μ, s, t.succ))

lemma slab4DFinTempPair_injective (Lx Ly Lz Lt : ℕ) :
    Function.Injective (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin Lt =>
      slab4DFinTempPair Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2) := by
  rintro ⟨μ1, s1, t1⟩ ⟨μ2, s2, t2⟩ h
  have h1 := (slab4DSpatialEquiv Lx Ly Lz Lt).injective (congrArg Prod.fst h)
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext h1.1 (Prod.ext h1.2.1 (Fin.castSucc_injective Lt h1.2.2))

/-- The concrete temporal-gauge `TempComplex` of the 4D hypercubic slab `Slab4D Lx Ly Lz Lt`. -/
def slab4DTempComplex (Lx Ly Lz Lt : ℕ) :
    TempComplex (slab4DFinSrc Lx Ly Lz Lt) (slab4DFinDst Lx Ly Lz Lt) where
  spatial := Finset.univ.image (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin (Lt + 1) =>
    slab4DFinSpatialPlaq Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2)
  temporal := Finset.univ.image (fun idx : Fin 3 × SpatialSite Lx Ly Lz × Fin Lt =>
    slab4DFinTempPair Lx Ly Lz Lt idx.1 idx.2.1 idx.2.2)

/-- Exact identification of `tempAction (slab4DTempComplex Lx Ly Lz Lt)` with
    `tempGaugeAction Lx Ly Lz Lt`. -/
theorem tempAction_slab4DTempComplex_eq (Lx Ly Lz Lt : ℕ)
    (U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) :
    tempAction (slab4DTempComplex Lx Ly Lz Lt) U =
      tempGaugeAction Lx Ly Lz Lt (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) := by
  unfold tempAction wilsonAction tempGaugeAction slab4DTempComplex
  rw [Finset.sum_image (fun a _ b _ h => slab4DFinSpatialPlaq_injective Lx Ly Lz Lt h),
      Finset.sum_image (fun a _ b _ h => slab4DFinTempPair_injective Lx Ly Lz Lt h)]
  rfl

/-- Every temporal pair in `slab4DTempComplex Lx Ly Lz Lt` has distinct endpoints (`q.1 ≠ q.2`). -/
theorem slab4DTempComplex_temporal_distinct (Lx Ly Lz Lt : ℕ) :
    ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal, q.1 ≠ q.2 := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨⟨μ, s, t⟩, _, rfl⟩
  intro heq
  have h1 := (slab4DSpatialEquiv Lx Ly Lz Lt).injective heq
  simp only [Prod.mk.injEq] at h1
  have hval := congrArg Fin.val h1.2.2
  simp at hval

/-- Every spatial plaquette in `slab4DTempComplex Lx Ly Lz Lt` is simple (`PlaqContainsOnce`)
    whenever `2 ≤ Lx, 2 ≤ Ly, 2 ≤ Lz`. -/
theorem slab4DTempComplex_spatial_simple {Lx Ly Lz Lt : ℕ}
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial,
      ∀ i : Fin (slab4DSpatialCard Lx Ly Lz Lt),
        plaqHasLink i p = true → PlaqContainsOnce i p := by
  intro p hp i hhas
  rcases Finset.mem_image.mp hp with ⟨⟨k, s, t⟩, _, rfl⟩
  set e := slab4DSpatialEquiv Lx Ly Lz Lt
  have hμν : (spatialPlaneDirs k).1 ≠ (spatialPlaneDirs k).2 := spatialPlaneDirs_fst_ne_snd k
  have hsh1 : shiftSpatial (spatialPlaneDirs k).1 s ≠ s :=
    shiftSpatial_ne_self hLx hLy hLz _ s
  have hsh2 : shiftSpatial (spatialPlaneDirs k).2 s ≠ s :=
    shiftSpatial_ne_self hLx hLy hLz _ s
  have h12 : e ((spatialPlaneDirs k).1, s, t) ≠
      e ((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t) :=
    fun h => hμν (congrArg Prod.fst (e.injective h))
  have h13 : e ((spatialPlaneDirs k).1, s, t) ≠
      e ((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t) :=
    fun h => hsh2 (congrArg (fun x => x.2.1) (e.injective h)).symm
  have h14 : e ((spatialPlaneDirs k).1, s, t) ≠ e ((spatialPlaneDirs k).2, s, t) :=
    fun h => hμν (congrArg Prod.fst (e.injective h))
  have h23 : e ((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t) ≠
      e ((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t) :=
    fun h => hμν (congrArg Prod.fst (e.injective h)).symm
  have h24 : e ((spatialPlaneDirs k).2, shiftSpatial (spatialPlaneDirs k).1 s, t) ≠
      e ((spatialPlaneDirs k).2, s, t) :=
    fun h => hsh1 (congrArg (fun x => x.2.1) (e.injective h))
  have h34 : e ((spatialPlaneDirs k).1, shiftSpatial (spatialPlaneDirs k).2 s, t) ≠
      e ((spatialPlaneDirs k).2, s, t) :=
    fun h => hμν (congrArg Prod.fst (e.injective h))
  unfold plaqHasLink at hhas
  simp only [decide_eq_true_eq, slab4DFinSpatialPlaq] at hhas
  unfold PlaqContainsOnce
  rcases hhas with h1 | h2 | h3 | h4
  · subst h1; exact Or.inl ⟨rfl, h12.symm, h13.symm, h14.symm⟩
  · subst h2; exact Or.inr (Or.inl ⟨h12, rfl, h23.symm, h24.symm⟩)
  · subst h3; exact Or.inr (Or.inr (Or.inl ⟨h13, h23, rfl, h34.symm⟩))
  · subst h4; exact Or.inr (Or.inr (Or.inr ⟨h14, h24, h34, rfl⟩))

/-- Every spatial link on `Slab4D Lx Ly Lz Lt` belongs to **AT MOST `4`** spatial plaquettes! -/
theorem slab4DTempComplex_spatial_degree_le_four (Lx Ly Lz Lt : ℕ)
    (i : Fin (slab4DSpatialCard Lx Ly Lz Lt)) :
    (incidentPlaqs (slab4DTempComplex Lx Ly Lz Lt).spatial i).card ≤ 4 := by
  set e := slab4DSpatialEquiv Lx Ly Lz Lt
  rcases hlink : e.symm i with ⟨μ, s, t⟩
  have hi : i = e (μ, s, t) := by rw [← hlink, Equiv.apply_symm_apply]
  -- Each spatial link `(μ, s, t)` lies in at most 2 spatial planes × 2 offsets = 4 plaquettes.
  let cands : Finset (Plaq (slab4DFinSrc Lx Ly Lz Lt) (slab4DFinDst Lx Ly Lz Lt)) :=
    match μ with
    | ⟨0, _⟩ =>
        {slab4DFinSpatialPlaq Lx Ly Lz Lt 0 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 0 (unshiftSpatial 1 s) t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 1 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 1 (unshiftSpatial 2 s) t}
    | ⟨1, _⟩ =>
        {slab4DFinSpatialPlaq Lx Ly Lz Lt 0 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 0 (unshiftSpatial 0 s) t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 2 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 2 (unshiftSpatial 2 s) t}
    | ⟨2, _⟩ =>
        {slab4DFinSpatialPlaq Lx Ly Lz Lt 1 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 1 (unshiftSpatial 0 s) t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 2 s t,
         slab4DFinSpatialPlaq Lx Ly Lz Lt 2 (unshiftSpatial 1 s) t}
  have hsub : incidentPlaqs (slab4DTempComplex Lx Ly Lz Lt).spatial i ⊆ cands := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hhas⟩
    rcases Finset.mem_image.mp hpS with ⟨⟨k, s', t'⟩, _, rfl⟩
    unfold plaqHasLink at hhas
    simp only [decide_eq_true_eq, slab4DFinSpatialPlaq, hi] at hhas
    rcases hhas with h1 | h2 | h3 | h4
    · have h := e.injective h1
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hμ, rfl, rfl⟩
      fin_cases k <;> simp [spatialPlaneDirs] at hμ <;> subst hμ <;> simp [cands]
    · have h := e.injective h2
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hμ, hs, rfl⟩
      have hs' : s' = unshiftSpatial (spatialPlaneDirs k).1 s := by
        rw [← hs, unshiftSpatial_shiftSpatial]
      subst hs'
      fin_cases k <;> simp [spatialPlaneDirs] at hμ ⊢ <;> subst hμ <;> simp [cands]
    · have h := e.injective h3
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hμ, hs, rfl⟩
      have hs' : s' = unshiftSpatial (spatialPlaneDirs k).2 s := by
        rw [← hs, unshiftSpatial_shiftSpatial]
      subst hs'
      fin_cases k <;> simp [spatialPlaneDirs] at hμ ⊢ <;> subst hμ <;> simp [cands]
    · have h := e.injective h4
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨hμ, rfl, rfl⟩
      fin_cases k <;> simp [spatialPlaneDirs] at hμ <;> subst hμ <;> simp [cands]
  have hcard : cands.card ≤ 4 := by
    fin_cases μ <;> simp only [cands] <;>
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (by simp))))))
  exact le_trans (Finset.card_le_card hsub) hcard

/-- Every spatial link on `Slab4D Lx Ly Lz Lt` belongs to **AT MOST `2`** temporal plaquettes! -/
theorem slab4DTempComplex_temporal_degree_le_two (Lx Ly Lz Lt : ℕ)
    (i : Fin (slab4DSpatialCard Lx Ly Lz Lt)) :
    (incidentTempPairs (slab4DTempComplex Lx Ly Lz Lt).temporal i).card ≤ 2 := by
  set e := slab4DSpatialEquiv Lx Ly Lz Lt
  rcases hlink : e.symm i with ⟨μ, s, t⟩
  have hi : i = e (μ, s, t) := by rw [← hlink, Equiv.apply_symm_apply]
  have hsub :
      incidentTempPairs (slab4DTempComplex Lx Ly Lz Lt).temporal i ⊆
        (Finset.univ.filter (fun u : Fin Lt => u.castSucc = t ∨ u.succ = t)).image
          (fun u => slab4DFinTempPair Lx Ly Lz Lt μ s u) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqT, hqi⟩
    rcases Finset.mem_image.mp hqT with ⟨⟨μ', s', u⟩, _, rfl⟩
    refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hqi with h1 | h2
      · have h := e.injective (h1.trans hi)
        simp only [Prod.mk.injEq] at h
        exact Or.inl h.2.2
      · have h := e.injective (h2.trans hi)
        simp only [Prod.mk.injEq] at h
        exact Or.inr h.2.2
    · rcases hqi with h1 | h2
      · have h := e.injective (h1.trans hi)
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2.1]
      · have h := e.injective (h2.trans hi)
        simp only [Prod.mk.injEq] at h
        rw [h.1, h.2.1]
  have hfilt_card :
      (Finset.univ.filter (fun u : Fin Lt => u.castSucc = t ∨ u.succ = t)).card ≤ 2 := by
    have hunion :
        Finset.univ.filter (fun u : Fin Lt => u.castSucc = t ∨ u.succ = t) =
          (Finset.univ.filter (fun u : Fin Lt => u.castSucc = t)) ∪
          (Finset.univ.filter (fun u : Fin Lt => u.succ = t)) := by
      ext u; simp
    rw [hunion]
    have hc1 : (Finset.univ.filter (fun u : Fin Lt => u.castSucc = t)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.castSucc_injective Lt (ha.trans hb.symm)
    have hc2 : (Finset.univ.filter (fun u : Fin Lt => u.succ = t)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.succ_injective Lt (ha.trans hb.symm)
    exact le_trans (Finset.card_union_le _ _) (by omega)
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hfilt_card)

/-- **Exact `14`-Neighbor Coordination on the Concrete 4D Slab `Slab4D Lx Ly Lz Lt`:** -/
theorem slab4DTempComplex_sum_shared_le_fourteen (Lx Ly Lz Lt : ℕ)
    (i : Fin (slab4DSpatialCard Lx Ly Lz Lt)) :
    ∑ j : Fin (slab4DSpatialCard Lx Ly Lz Lt),
      (if i = j then 0 else sharedTempPlaqCount (slab4DTempComplex Lx Ly Lz Lt) i j) ≤ 14 :=
  sum_sharedTempPlaqCount_le_fourteen (slab4DTempComplex Lx Ly Lz Lt)
    (slab4DTempComplex_spatial_degree_le_four Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_degree_le_two Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_distinct Lx Ly Lz Lt) i

end Slab4DInstantiation

end TemporalGaugeComplex

-- ============================================================================
-- Section 3: Exact `SU(2)` Temporal-Gauge Dobrushin Contraction (`7 * |β| < 1`)
--            & Heat-Bath Oscillation Contraction
-- ============================================================================

section TemporalGaugeDobrushin

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- Single-link conditional temporal-gauge action at dynamical spatial link `i`. -/
def tempCondAction (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) (u : SU2) : ℝ :=
  condWilsonAction C.spatial i U u +
    ∑ q ∈ incidentTempPairs C.temporal i,
      SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2)))

/-- Single-link conditional temporal-gauge Boltzmann weight. -/
def tempCondWeight (β : ℝ) (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) (u : SU2) : ℝ :=
  Real.exp (β * tempCondAction C i U u)

/-- Single-link conditional temporal-gauge partition function on `su2Haar`. -/
def tempCondZ (β : ℝ) (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) : ℝ :=
  ∫ u, tempCondWeight β C i U u ∂su2Haar

/-- Single-link conditional temporal-gauge expectation on `su2Haar`. -/
def tempCondExpect (β : ℝ) (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2)
    (f : SU2 → ℝ) : ℝ :=
  (∫ u, f u * tempCondWeight β C i U u ∂su2Haar) / tempCondZ β C i U

/-- Single-link temporal-gauge conditional probability measure on `SU(2)`. -/
def tempCondMeasure (β : ℝ) (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) :
    Measure SU2 :=
  (ENNReal.ofReal (tempCondZ β C i U))⁻¹ •
    su2Haar.withDensity (fun u => ENNReal.ofReal (tempCondWeight β C i U u))

/-- Single-link temporal-gauge heat-bath operator `(P_i F)(U)`. -/
def tempHeatBathOp (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) : ℝ :=
  tempCondExpect β C i U (fun u => F (Function.update U i u))

/-- Staple 4-vector contributed to link `i` by a temporal plaquette `q = (e1, e2)`. -/
def tempPairStapleVec (i : Fin N) (U : Fin N → SU2) (q : Fin N × Fin N) : Fin 4 → ℝ :=
  if q.1 = i then SU2.toVec4 (U q.2)
  else if q.2 = i then SU2.toVec4 (U q.1)
  else fun _ => 0

/-- Total temporal-gauge staple 4-vector at link `i` (spatial staples + temporal staples). -/
def tempStapleSum (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) : Fin 4 → ℝ :=
  fun k =>
    stapleSum i (incidentPlaqs C.spatial i) U k +
      ∑ q ∈ incidentTempPairs C.temporal i, tempPairStapleVec i U q k

lemma vec4Norm_tempPairStapleVec_le_one (i : Fin N) (U : Fin N → SU2) (q : Fin N × Fin N) :
    vec4Norm (tempPairStapleVec i U q) ≤ 1 := by
  unfold tempPairStapleVec
  split_ifs
  · exact le_of_eq (vec4Norm_toVec4 _)
  · exact le_of_eq (vec4Norm_toVec4 _)
  · rw [vec4Norm_zero]; norm_num

lemma tempPairStapleVec_eq_of_not_incident (i j : Fin N) {U U' : Fin N → SU2}
    (hagree : ∀ k, k ≠ j → U' k = U k) (q : Fin N × Fin N)
    (hnot : ¬(q.1 = j ∨ q.2 = j)) :
    tempPairStapleVec i U' q = tempPairStapleVec i U q := by
  push Not at hnot
  rcases hnot with ⟨h1, h2⟩
  unfold tempPairStapleVec
  rw [hagree q.2 h2, hagree q.1 h1]

/-- Exact single-link inner-product identity for a temporal pair `q = (e1, e2)` with `e1 ≠ e2`. -/
lemma halfTr_tempPair_update_eq_inner4 (i : Fin N) (U : Fin N → SU2) (u : SU2)
    (q : Fin N × Fin N) (hqi : q.1 = i ∨ q.2 = i) (hneq : q.1 ≠ q.2) :
    SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2))) =
      SU2.inner4 u (tempPairStapleVec i U q) := by
  rcases hqi with h1 | h2
  · have h2ne : q.2 ≠ i := fun h => hneq (h1.trans h.symm)
    rw [h1, Function.update_self, Function.update_of_ne h2ne, SU2.halfTr_mul_inv_eq_inner4]
    unfold tempPairStapleVec
    simp [h1]
  · have h1ne : q.1 ≠ i := fun h => hneq (h.trans h2.symm)
    rw [h2, Function.update_self, Function.update_of_ne h1ne]
    rw [← SU2.halfTr_inv, SU2.inv_mul_rev, SU2.inv_inv, SU2.halfTr_mul_inv_eq_inner4]
    unfold tempPairStapleVec
    simp [h1ne, h2]

/-- **Exact Single-Link Staple Factorization of `tempCondAction`:** -/
lemma tempCondAction_eq_inner4_tempStapleSum (C : TempComplex src dst) (i : Fin N)
    (hsimple : ∀ p ∈ C.spatial, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (U : Fin N → SU2) (u : SU2) :
    tempCondAction C i U u = SU2.inner4 u (tempStapleSum C i U) := by
  unfold tempCondAction
  rw [condWilsonAction_eq_inner4_stapleSum C.spatial i hsimple U u]
  have hsum :
      ∑ q ∈ incidentTempPairs C.temporal i,
          SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2))) =
        ∑ q ∈ incidentTempPairs C.temporal i, SU2.inner4 u (tempPairStapleVec i U q) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨hqT, hqi⟩
    exact halfTr_tempPair_update_eq_inner4 i U u q hqi (hdistinct q hqT)
  rw [hsum]
  unfold SU2.inner4 tempStapleSum
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- **Exact Identification `tempCondExpect β C i U f = su2TiltedExpect β (tempStapleSum C i U) f`:**
    Directly unlocks the Turán–Bessel universal `S³` covariance cap and
    `abs_su2TiltedExpect_sub_le` on the temporal-gauge 4D Wilson measure! -/
theorem tempCondExpect_eq_su2TiltedExpect (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (hsimple : ∀ p ∈ C.spatial, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (U : Fin N → SU2) (f : SU2 → ℝ) :
    tempCondExpect β C i U f = su2TiltedExpect β (tempStapleSum C i U) f := by
  unfold tempCondExpect tempCondZ tempCondWeight su2TiltedExpect su2TiltedZ
  simp_rw [tempCondAction_eq_inner4_tempStapleSum C i hsimple hdistinct U]

/-- **HALVED `SU(2)` TEMPORAL-GAUGE SINGLE-NEIGHBOR SENSITIVITY BOUND:**
    For every temporal-gauge complex `C`, every coupling `β : ℝ`, every pair of
    dynamical spatial links `i, j`, every `U, U'` agreeing off `j`, and every
    measurable `0 ≤ f ≤ 1`:
      `|tempCondExpect β C i U' f - tempCondExpect β C i U f|`
        `≤ (1 / 2) * |β| * sharedTempPlaqCount C i j`. -/
theorem tempCondExpect_su2Haar_single_neighbor_bound
    (β : ℝ) (C : TempComplex src dst) (i j : Fin N)
    (hsimple : ∀ p ∈ C.spatial, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    {U U' : Fin N → SU2} (hagree : ∀ k, k ≠ j → U' k = U k)
    {f : SU2 → ℝ} (hf_meas : Measurable f)
    (hf_lo : ∀ u, 0 ≤ f u) (hf_hi : ∀ u, f u ≤ 1) :
    |tempCondExpect β C i U' f - tempCondExpect β C i U f| ≤
      (1 / 2 : ℝ) * |β| * (sharedTempPlaqCount C i j : ℝ) := by
  rw [tempCondExpect_eq_su2TiltedExpect β C i hsimple hdistinct U' f,
      tempCondExpect_eq_su2TiltedExpect β C i hsimple hdistinct U f]
  set S₀ := tempStapleSum C i U
  set S₁ := tempStapleSum C i U'
  have hbase := abs_su2TiltedExpect_sub_le β S₀ S₁ hf_meas hf_lo hf_hi
  set Δsp : Fin 4 → ℝ := fun k =>
    ∑ p ∈ sharedPlaqs C.spatial i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k)
  set Δtm : Fin 4 → ℝ := fun k =>
    ∑ q ∈ sharedTempPairs C.temporal i j,
      (tempPairStapleVec i U' q k - tempPairStapleVec i U q k)
  have hΔ_eq : subVec4 S₁ S₀ = fun k => Δsp k + Δtm k := by
    funext k
    unfold subVec4 S₁ S₀ tempStapleSum Δsp Δtm stapleSum
    have hsp_eq :
        (∑ p ∈ incidentPlaqs C.spatial i, plaqStapleVec i U' p k) -
          (∑ p ∈ incidentPlaqs C.spatial i, plaqStapleVec i U p k) =
        ∑ p ∈ sharedPlaqs C.spatial i j, (plaqStapleVec i U' p k - plaqStapleVec i U p k) := by
      rw [← Finset.sum_sub_distrib, sharedPlaqs_eq_filter_incident]
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      cases h : plaqHasLink j p
      · exfalso
        have heq := plaqStapleVec_eq_of_not_plaqHasLink i j hagree p h
        exact hne (by rw [heq, sub_self])
      · rfl
    have htm_eq :
        (∑ q ∈ incidentTempPairs C.temporal i, tempPairStapleVec i U' q k) -
          (∑ q ∈ incidentTempPairs C.temporal i, tempPairStapleVec i U q k) =
        ∑ q ∈ sharedTempPairs C.temporal i j,
          (tempPairStapleVec i U' q k - tempPairStapleVec i U q k) := by
      rw [← Finset.sum_sub_distrib, sharedTempPairs_eq_filter_incident]
      symm
      refine Finset.sum_filter_of_ne fun q _ hne => ?_
      by_contra hnot
      have heq := tempPairStapleVec_eq_of_not_incident i j hagree q hnot
      exact hne (by rw [heq, sub_self])
    linarith
  have hΔsp_norm : vec4Norm Δsp ≤ 2 * ((sharedPlaqs C.spatial i j).card : ℝ) := by
    calc
      vec4Norm Δsp
          ≤ ∑ p ∈ sharedPlaqs C.spatial i j,
              vec4Norm (fun k => plaqStapleVec i U' p k - plaqStapleVec i U p k) :=
            vec4Norm_finset_sum_le _ _
      _ ≤ ∑ _p ∈ sharedPlaqs C.spatial i j, (2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hsub : (fun k => plaqStapleVec i U' p k - plaqStapleVec i U p k) =
                fun k => plaqStapleVec i U' p k + (-plaqStapleVec i U p k) := by
              funext k; ring
            rw [hsub]
            calc
              vec4Norm (fun k => plaqStapleVec i U' p k + (-plaqStapleVec i U p k))
                  ≤ vec4Norm (plaqStapleVec i U' p) + vec4Norm (fun k => -plaqStapleVec i U p k) :=
                    vec4Norm_add_le _ _
              _ = vec4Norm (plaqStapleVec i U' p) + vec4Norm (plaqStapleVec i U p) := by
                    rw [vec4Norm_neg]
              _ ≤ 1 + 1 := add_le_add (vec4Norm_plaqStapleVec_le_one i U' p)
                    (vec4Norm_plaqStapleVec_le_one i U p)
              _ = 2 := by norm_num
      _ = 2 * ((sharedPlaqs C.spatial i j).card : ℝ) := by simp [mul_comm]
  have hΔtm_norm : vec4Norm Δtm ≤ 2 * ((sharedTempPairs C.temporal i j).card : ℝ) := by
    calc
      vec4Norm Δtm
          ≤ ∑ q ∈ sharedTempPairs C.temporal i j,
              vec4Norm (fun k => tempPairStapleVec i U' q k - tempPairStapleVec i U q k) :=
            vec4Norm_finset_sum_le _ _
      _ ≤ ∑ _q ∈ sharedTempPairs C.temporal i j, (2 : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            have hsub : (fun k => tempPairStapleVec i U' q k - tempPairStapleVec i U q k) =
                fun k => tempPairStapleVec i U' q k + (-tempPairStapleVec i U q k) := by
              funext k; ring
            rw [hsub]
            calc
              vec4Norm (fun k => tempPairStapleVec i U' q k + (-tempPairStapleVec i U q k))
                  ≤ vec4Norm (tempPairStapleVec i U' q) +
                      vec4Norm (fun k => -tempPairStapleVec i U q k) :=
                    vec4Norm_add_le _ _
              _ = vec4Norm (tempPairStapleVec i U' q) + vec4Norm (tempPairStapleVec i U q) := by
                    rw [vec4Norm_neg]
              _ ≤ 1 + 1 := add_le_add (vec4Norm_tempPairStapleVec_le_one i U' q)
                    (vec4Norm_tempPairStapleVec_le_one i U q)
              _ = 2 := by norm_num
      _ = 2 * ((sharedTempPairs C.temporal i j).card : ℝ) := by simp [mul_comm]
  have hΔ_norm : vec4Norm (subVec4 S₁ S₀) ≤ 2 * (sharedTempPlaqCount C i j : ℝ) := by
    rw [hΔ_eq]
    calc
      vec4Norm (fun k => Δsp k + Δtm k) ≤ vec4Norm Δsp + vec4Norm Δtm := vec4Norm_add_le Δsp Δtm
      _ ≤ 2 * ((sharedPlaqs C.spatial i j).card : ℝ) +
            2 * ((sharedTempPairs C.temporal i j).card : ℝ) := add_le_add hΔsp_norm hΔtm_norm
      _ = 2 * (sharedTempPlaqCount C i j : ℝ) := by
            unfold sharedTempPlaqCount; push_cast; ring
  calc
    |su2TiltedExpect β S₁ f - su2TiltedExpect β S₀ f|
        ≤ (1 / 4 : ℝ) * |β| * vec4Norm (subVec4 S₁ S₀) := hbase
    _ ≤ (1 / 4 : ℝ) * |β| * (2 * (sharedTempPlaqCount C i j : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔ_norm (by positivity)
    _ = (1 / 2 : ℝ) * |β| * (sharedTempPlaqCount C i j : ℝ) := by ring

/-- **Temporal-Gauge `SU(2)` Dobrushin Interdependence Matrix:**
    `su2TempDobrushin β C i j = 0` for `i = j` and
    `(1 / 2) * |β| * sharedTempPlaqCount C i j` for `i ≠ j`. -/
def su2TempDobrushin (β : ℝ) (C : TempComplex src dst) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then 0 else (1 / 2 : ℝ) * |β| * (sharedTempPlaqCount C i j : ℝ)

lemma su2TempDobrushin_nonneg (β : ℝ) (C : TempComplex src dst) (i j : Fin N) :
    0 ≤ su2TempDobrushin β C i j := by
  unfold su2TempDobrushin
  split_ifs
  · exact le_rfl
  · positivity

lemma su2TempDobrushin_diag (β : ℝ) (C : TempComplex src dst) (i : Fin N) :
    su2TempDobrushin β C i i = 0 := by
  simp [su2TempDobrushin]

lemma su2TempDobrushin_symm (β : ℝ) (C : TempComplex src dst) (i j : Fin N) :
    su2TempDobrushin β C i j = su2TempDobrushin β C j i := by
  unfold su2TempDobrushin
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h, sharedTempPlaqCount_comm]

/-- **HEADLINE THEOREM 3 — TEMPORAL-GAUGE 4D `SU(2)` DOBRUSHIN ROW-SUM BOUND (`7 * |β|`):**
    Cuts the un-gauge-fixed 4D row sum `9 * |β|` down to `7 * |β|`! -/
theorem su2TempDobrushin_4d_row_sum_le (β : ℝ) (C : TempComplex src dst)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (i : Fin N) :
    ∑ j : Fin N, su2TempDobrushin β C i j ≤ 7 * |β| := by
  have hnat := sum_sharedTempPlaqCount_le_fourteen C hsp htm hdistinct i
  have hreal : ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ) ≤ 14 := by
    exact_mod_cast hnat
  have hrew :
      ∑ j : Fin N, su2TempDobrushin β C i j =
        ((1 / 2 : ℝ) * |β|) *
          ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold su2TempDobrushin
    by_cases h : i = j
    · simp [h]
    · simp [h]
  rw [hrew]
  calc
    ((1 / 2 : ℝ) * |β|) *
        ((∑ j : Fin N, (if i = j then 0 else sharedTempPlaqCount C i j) : ℕ) : ℝ)
        ≤ ((1 / 2 : ℝ) * |β|) * 14 := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = 7 * |β| := by ring

lemma su2TempDobrushin_eq_zero_of_dist_gt {R : ℕ}
    (dist : Fin N → Fin N → ℕ) (β : ℝ) (C : TempComplex src dst)
    (hsp_range : ∀ p ∈ C.spatial, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ R)
    (htm_range : ∀ q ∈ C.temporal, dist q.1 q.2 ≤ R ∧ dist q.2 q.1 ≤ R)
    (i j : Fin N) (hgt : R < dist i j) :
    su2TempDobrushin β C i j = 0 := by
  unfold su2TempDobrushin
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    have hsp0 : sharedPlaqs C.spatial i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hboth⟩
      rcases Bool.and_eq_true_iff.mp hboth with ⟨hi, hj⟩
      have hle := hsp_range p hpP i j hi hj
      omega
    have htm0 : sharedTempPairs C.temporal i j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqT, hqi, hqj⟩
      rcases htm_range q hqT with ⟨h12, h21⟩
      rcases hqi with rfl | rfl <;> rcases hqj with h | h
      · exact hij h
      · rw [← h] at hgt; omega
      · rw [← h] at hgt; omega
      · exact hij h
    unfold sharedTempPlaqCount
    simp [hsp0, htm0]

-- Basic properties and DLR invariance of `tempHeatBathOp` and `tempHeatBathSweepOff`.

private lemma tempCondAction_update_self (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (v u : SU2) :
    tempCondAction C i (Function.update U i v) u = tempCondAction C i U u := by
  unfold tempCondAction condWilsonAction
  simp only [Function.update_idem]

private lemma tempCondWeight_update_self (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (v u : SU2) :
    tempCondWeight β C i (Function.update U i v) u = tempCondWeight β C i U u := by
  unfold tempCondWeight
  rw [tempCondAction_update_self]

private lemma tempCondZ_update_self (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (v : SU2) :
    tempCondZ β C i (Function.update U i v) = tempCondZ β C i U := by
  unfold tempCondZ
  simp_rw [tempCondWeight_update_self]

lemma tempHeatBathOp_update_self (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (F : (Fin N → SU2) → ℝ) (U : Fin N → SU2) (v : SU2) :
    tempHeatBathOp β C i F (Function.update U i v) = tempHeatBathOp β C i F U := by
  unfold tempHeatBathOp tempCondExpect
  simp_rw [Function.update_idem, tempCondWeight_update_self, tempCondZ_update_self]

private lemma measurable_tempCondWeight_pair (β : ℝ) (C : TempComplex src dst) (i : Fin N) :
    Measurable (fun p : (Fin N → SU2) × SU2 => tempCondWeight β C i p.1 p.2) := by
  unfold tempCondWeight tempCondAction condWilsonAction
  have hupd : Measurable (fun p : (Fin N → SU2) × SU2 => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using measurable_snd
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  have h1 : Measurable (fun p : (Fin N → SU2) × SU2 =>
      wilsonAction (incidentPlaqs C.spatial i) (Function.update p.1 i p.2)) :=
    (measurable_wilsonAction (incidentPlaqs C.spatial i)).comp hupd
  have h2 : Measurable (fun p : (Fin N → SU2) × SU2 =>
      ∑ q ∈ incidentTempPairs C.temporal i,
        SU2.halfTr (SU2.mul (Function.update p.1 i p.2 q.1)
          (SU2.inv (Function.update p.1 i p.2 q.2)))) := by
    refine Finset.measurable_sum _ fun q _ => ?_
    exact SU2.measurable_halfTr.comp
      (SU2.measurable_mul.comp
        (((measurable_pi_apply q.1).comp hupd).prodMk
          (SU2.measurable_inv.comp ((measurable_pi_apply q.2).comp hupd))))
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (h1.add h2))

private lemma abs_tempCondAction_le (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) :
    |tempCondAction C i U u| ≤
      ((incidentPlaqs C.spatial i).card : ℝ) + ((incidentTempPairs C.temporal i).card : ℝ) := by
  unfold tempCondAction condWilsonAction
  have h1 := abs_wilsonAction_le (incidentPlaqs C.spatial i) (Function.update U i u)
  have h2 :
      |∑ q ∈ incidentTempPairs C.temporal i,
          SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2)))| ≤
        ((incidentTempPairs C.temporal i).card : ℝ) := by
    calc
      |∑ q ∈ incidentTempPairs C.temporal i,
          SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2)))|
          ≤ ∑ q ∈ incidentTempPairs C.temporal i,
              |SU2.halfTr (SU2.mul (Function.update U i u q.1)
                (SU2.inv (Function.update U i u q.2)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ incidentTempPairs C.temporal i, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => SU2.abs_halfTr_le_one _
      _ = ((incidentTempPairs C.temporal i).card : ℝ) := by simp
  linarith [abs_add_le (wilsonAction (incidentPlaqs C.spatial i) (Function.update U i u))
    (∑ q ∈ incidentTempPairs C.temporal i,
      SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2))))]

private lemma tempCondWeight_pos (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) : 0 < tempCondWeight β C i U u :=
  Real.exp_pos _

private lemma tempCondWeight_le (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) :
    tempCondWeight β C i U u ≤
      Real.exp (|β| * (((incidentPlaqs C.spatial i).card : ℝ) +
        ((incidentTempPairs C.temporal i).card : ℝ))) := by
  unfold tempCondWeight
  refine Real.exp_le_exp.mpr ?_
  calc
    β * tempCondAction C i U u ≤ |β * tempCondAction C i U u| := le_abs_self _
    _ = |β| * |tempCondAction C i U u| := abs_mul _ _
    _ ≤ |β| * (((incidentPlaqs C.spatial i).card : ℝ) +
          ((incidentTempPairs C.temporal i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (abs_tempCondAction_le C i U u) (abs_nonneg β)

private lemma integrable_tempCondWeight (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) :
    Integrable (fun u => tempCondWeight β C i U u) su2Haar :=
  Integrable.of_bound
    ((measurable_tempCondWeight_pair β C i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Real.exp (|β| * (((incidentPlaqs C.spatial i).card : ℝ) +
      ((incidentTempPairs C.temporal i).card : ℝ))))
    (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_pos (tempCondWeight_pos β C i U u)]
      exact tempCondWeight_le β C i U u)

private lemma tempCondZ_pos (β : ℝ) (C : TempComplex src dst) (i : Fin N) (U : Fin N → SU2) :
    0 < tempCondZ β C i U := by
  set B : ℝ := |β| * (((incidentPlaqs C.spatial i).card : ℝ) +
    ((incidentTempPairs C.temporal i).card : ℝ))
  have hlo : Real.exp (-B) ≤ tempCondZ β C i U := by
    unfold tempCondZ
    have hc : ∫ _u : SU2, Real.exp (-B) ∂su2Haar = Real.exp (-B) := by simp
    rw [← hc]
    refine integral_mono (integrable_const _) (integrable_tempCondWeight β C i U) fun u => ?_
    refine Real.exp_le_exp.mpr ?_
    have habs : |β * tempCondAction C i U u| ≤ B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_tempCondAction_le C i U u) (abs_nonneg β)
    exact (abs_le.mp habs).1
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

private lemma isProbabilityMeasure_tempCondMeasure (β : ℝ) (C : TempComplex src dst)
    (i : Fin N) (U : Fin N → SU2) :
    IsProbabilityMeasure (tempCondMeasure β C i U) := by
  refine ⟨?_⟩
  unfold tempCondMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlint :
      ∫⁻ u, ENNReal.ofReal (tempCondWeight β C i U u) ∂su2Haar =
        ENNReal.ofReal (tempCondZ β C i U) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_tempCondWeight β C i U)
      (Eventually.of_forall fun u => (tempCondWeight_pos β C i U u).le)]
    rfl
  rw [hlint]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (tempCondZ_pos β C i U)).ne'
    ENNReal.ofReal_ne_top

private lemma integral_tempCondMeasure_eq (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (f : SU2 → ℝ) :
    ∫ u, f u ∂(tempCondMeasure β C i U) = tempCondExpect β C i U f := by
  unfold tempCondMeasure tempCondExpect
  rw [integral_smul_measure]
  have hwd :
      ∫ u, f u ∂(su2Haar.withDensity (fun u => ENNReal.ofReal (tempCondWeight β C i U u))) =
        ∫ u, (ENNReal.ofReal (tempCondWeight β C i U u)).toReal • f u ∂su2Haar :=
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp ((measurable_tempCondWeight_pair β C i).comp
        (measurable_const.prodMk measurable_id)))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
  rw [hwd]
  have hZpos := tempCondZ_pos β C i U
  rw [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (tempCondWeight_pos β C i U u).le, mul_comm]

private lemma integrable_tempCondMeasure_of_bound (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) {f : SU2 → ℝ} {M : ℝ}
    (hf : Measurable f) (hf_bd : ∀ u, |f u| ≤ M) :
    Integrable f (tempCondMeasure β C i U) := by
  haveI := isProbabilityMeasure_tempCondMeasure β C i U
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hf_bd u)

lemma measurable_tempHeatBathOp (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    Measurable (tempHeatBathOp β C i F) := by
  unfold tempHeatBathOp tempCondExpect tempCondZ
  have hupd : Measurable (fun p : (Fin N → SU2) × SU2 => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa using measurable_snd
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  have hnum : Measurable (fun U => ∫ u, F (Function.update U i u) * tempCondWeight β C i U u ∂su2Haar) :=
    ((hF.comp hupd).mul (measurable_tempCondWeight_pair β C i)).stronglyMeasurable.integral_prod_right.measurable
  have hden : Measurable (fun U => ∫ u, tempCondWeight β C i U u ∂su2Haar) :=
    (measurable_tempCondWeight_pair β C i).stronglyMeasurable.integral_prod_right.measurable
  exact hnum.div hden

lemma abs_tempHeatBathOp_le (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) (U : Fin N → SU2) :
    |tempHeatBathOp β C i F U| ≤ M := by
  haveI := isProbabilityMeasure_tempCondMeasure β C i U
  unfold tempHeatBathOp
  rw [← integral_tempCondMeasure_eq]
  have hi := integrable_tempCondMeasure_of_bound β C i U
    (hF.comp (measurable_update_link i U)) (fun u => hF_bd _)
  calc
    |∫ u, F (Function.update U i u) ∂(tempCondMeasure β C i U)|
        ≤ ∫ u, |F (Function.update U i u)| ∂(tempCondMeasure β C i U) :=
          abs_integral_le_integral_abs
    _ ≤ ∫ _u, M ∂(tempCondMeasure β C i U) :=
          integral_mono hi.abs (integrable_const M) (fun u => hF_bd _)
    _ = M := by simp

private lemma tempWeight_split_link (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (U : Fin N → SU2) (u : SU2) :
    tempWeight β C (Function.update U i u) =
      tempCondWeight β C i U u *
        Real.exp (β * (wilsonAction (nonIncidentPlaqs C.spatial i) U +
          ∑ q ∈ nonIncidentTempPairs C.temporal i,
            SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2))))) := by
  unfold tempWeight tempCondWeight tempAction tempCondAction condWilsonAction
  rw [← Real.exp_add, ← mul_add]
  congr 2
  have hsp :
      wilsonAction C.spatial (Function.update U i u) =
        wilsonAction (incidentPlaqs C.spatial i) (Function.update U i u) +
          wilsonAction (nonIncidentPlaqs C.spatial i) U := by
    have hdisj : Disjoint (incidentPlaqs C.spatial i) (nonIncidentPlaqs C.spatial i) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_filter.mp hp1 with ⟨_, h1⟩
      rcases Finset.mem_filter.mp hp2 with ⟨_, h2⟩
      simp [h1] at h2
    have hunion : incidentPlaqs C.spatial i ∪ nonIncidentPlaqs C.spatial i = C.spatial := by
      ext p
      simp only [Finset.mem_union, incidentPlaqs, nonIncidentPlaqs, Finset.mem_filter]
      cases plaqHasLink i p <;> simp
    unfold wilsonAction
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨_, hnot⟩
    have hfalse : plaqHasLink i p = false := by simpa using hnot
    rcases (plaqHasLink_eq_false_iff i p).mp hfalse with ⟨h1, h2, h3, h4⟩
    have hev : ∀ e : OrientedLink src dst, e.link ≠ i →
        e.eval (Function.update U i u) = e.eval U := fun e hne => by
      unfold OrientedLink.eval; rw [Function.update_of_ne hne]
    unfold plaqHolonomy
    rw [hev _ h1, hev _ h2, hev _ h3, hev _ h4]
  have htm :
      ∑ q ∈ C.temporal,
          SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2))) =
        (∑ q ∈ incidentTempPairs C.temporal i,
          SU2.halfTr (SU2.mul (Function.update U i u q.1) (SU2.inv (Function.update U i u q.2)))) +
        (∑ q ∈ nonIncidentTempPairs C.temporal i,
          SU2.halfTr (SU2.mul (U q.1) (SU2.inv (U q.2)))) := by
    have hdisj : Disjoint (incidentTempPairs C.temporal i) (nonIncidentTempPairs C.temporal i) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases Finset.mem_filter.mp h1 with ⟨_, ha⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hb⟩
      exact hb ha
    have hunion : incidentTempPairs C.temporal i ∪ nonIncidentTempPairs C.temporal i = C.temporal := by
      ext q
      simp only [Finset.mem_union, incidentTempPairs, nonIncidentTempPairs, Finset.mem_filter]
      tauto
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨_, hnot⟩
    push Not at hnot
    rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
  rw [hsp, htm]
  ring

private def splitFinLinkEquiv (i : Fin N) :
    (Fin N → SU2) ≃ᵐ SU2 × ({k : Fin N // k ≠ i} → SU2) := by
  letI : Unique {k : Fin N // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, hk⟩ => Subtype.ext hk⟩
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => SU2) (fun k => k = i)).trans
    ((MeasurableEquiv.piUnique (fun _ : {k : Fin N // k = i} => SU2)).prodCongr
      (MeasurableEquiv.refl _))

private lemma splitFinLinkEquiv_measurePreserving (i : Fin N) :
    MeasurePreserving (splitFinLinkEquiv i)
      (prodHaar (Fin N))
      (su2Haar.prod (prodHaar {k : Fin N // k ≠ i})) := by
  letI : Unique {k : Fin N // k = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun ⟨_, hk⟩ => Subtype.ext hk⟩
  unfold prodHaar
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => su2Haar) (fun k => k = i)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {k : Fin N // k = i} => SU2))
      (@Measure.pi {k : Fin N // k = i} (fun _ => SU2) (Subtype.fintype (fun k => k = i))
        _ (fun _ => su2Haar)) su2Haar :=
    @MeasureTheory.measurePreserving_piUnique {k : Fin N // k = i} (Subtype.fintype (fun k => k = i))
      (fun _ => SU2) _ _ (fun _ => su2Haar)
  have h3 := h2.prod (MeasurePreserving.id (Measure.pi (fun _ : {k : Fin N // k ≠ i} => su2Haar)))
  exact h3.comp h1

private lemma splitFinLinkEquiv_symm_update (i : Fin N)
    (u v : SU2) (V : {k : Fin N // k ≠ i} → SU2) :
    Function.update ((splitFinLinkEquiv i).symm (u, V)) i v = (splitFinLinkEquiv i).symm (v, V) := by
  apply (splitFinLinkEquiv i).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change Function.update ((splitFinLinkEquiv i).symm (u, V)) i v i = v
    simp
  · funext ⟨k, hk⟩
    change Function.update ((splitFinLinkEquiv i).symm (u, V)) i v k = V ⟨k, hk⟩
    rw [Function.update_of_ne hk]
    exact congrFun (congrArg Prod.snd ((splitFinLinkEquiv i).apply_symm_apply (u, V))) ⟨k, hk⟩

/-- **Exact DLR Invariance of `tempHeatBathOp` under `tempExpect (prodHaar (Fin N))`:** -/
theorem tempExpect_tempHeatBathOp (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    tempExpect (prodHaar (Fin N)) β C (tempHeatBathOp β C i F) =
      tempExpect (prodHaar (Fin N)) β C F := by
  set μ₀ := prodHaar (Fin N)
  set μ_rest := prodHaar {k : Fin N // k ≠ i}
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  unfold tempExpect
  congr 1
  have hmp := splitFinLinkEquiv_measurePreserving i
  have hmeas_PF := measurable_tempHeatBathOp β C i hF
  have hbd_PF : ∀ U, |tempHeatBathOp β C i F U| ≤ M :=
    fun U => abs_tempHeatBathOp_le β C i hF hF_bd U
  have htrans : ∀ (G : (Fin N → SU2) → ℝ),
      ∫ U, G U * tempWeight β C U ∂μ₀ =
        ∫ p : SU2 × ({k : Fin N // k ≠ i} → SU2),
          G ((splitFinLinkEquiv i).symm p) * tempWeight β C ((splitFinLinkEquiv i).symm p)
          ∂(su2Haar.prod μ_rest) := fun G => by
    have h := hmp.integral_comp (splitFinLinkEquiv i).measurableEmbedding
      (fun p => G ((splitFinLinkEquiv i).symm p) * tempWeight β C ((splitFinLinkEquiv i).symm p))
    simpa [Function.comp_def] using h
  rw [htrans (tempHeatBathOp β C i F), htrans F]
  have hint_prod : ∀ (G : (Fin N → SU2) → ℝ), Measurable G → (∀ U, |G U| ≤ M) →
      Integrable (fun p : SU2 × ({k : Fin N // k ≠ i} → SU2) =>
        G ((splitFinLinkEquiv i).symm p) * tempWeight β C ((splitFinLinkEquiv i).symm p))
        (su2Haar.prod μ_rest) := fun G hG hG_bd => by
    refine Integrable.of_bound
      ((hG.comp (splitFinLinkEquiv i).symm.measurable).mul
        ((measurable_tempWeight β C).comp (splitFinLinkEquiv i).symm.measurable)).aestronglyMeasurable
      (M * Real.exp (|β| * ((C.spatial.card : ℝ) + (C.temporal.card : ℝ))))
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (tempWeight_pos β C _)]
    exact mul_le_mul (hG_bd _) (tempWeight_le β C _) (tempWeight_pos _ _ _).le hM_nn
  rw [integral_prod_symm _ (hint_prod (tempHeatBathOp β C i F) hmeas_PF hbd_PF),
      integral_prod_symm _ (hint_prod F hF hF_bd)]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  set U₀ : Fin N → SU2 := (splitFinLinkEquiv i).symm (SU2.one, V)
  set Wrest : ℝ := Real.exp (β * (wilsonAction (nonIncidentPlaqs C.spatial i) U₀ +
    ∑ q ∈ nonIncidentTempPairs C.temporal i, SU2.halfTr (SU2.mul (U₀ q.1) (SU2.inv (U₀ q.2)))))
  have hU_eq : ∀ u : SU2, (splitFinLinkEquiv i).symm (u, V) = Function.update U₀ i u := fun u =>
    (splitFinLinkEquiv_symm_update i SU2.one u V).symm
  have hlhs :
      ∫ u, tempHeatBathOp β C i F ((splitFinLinkEquiv i).symm (u, V)) *
          tempWeight β C ((splitFinLinkEquiv i).symm (u, V)) ∂su2Haar =
        (tempHeatBathOp β C i F U₀ * Wrest) * tempCondZ β C i U₀ := by
    have hfun :
        (fun u => tempHeatBathOp β C i F ((splitFinLinkEquiv i).symm (u, V)) *
          tempWeight β C ((splitFinLinkEquiv i).symm (u, V))) =
        fun u => (tempHeatBathOp β C i F U₀ * Wrest) * tempCondWeight β C i U₀ u := by
      funext u
      rw [hU_eq u, tempHeatBathOp_update_self, tempWeight_split_link]
      ring
    rw [hfun, integral_const_mul]
    rfl
  have hrhs :
      ∫ u, F ((splitFinLinkEquiv i).symm (u, V)) *
          tempWeight β C ((splitFinLinkEquiv i).symm (u, V)) ∂su2Haar =
        (∫ u, F (Function.update U₀ i u) * tempCondWeight β C i U₀ u ∂su2Haar) * Wrest := by
    have hfun :
        (fun u => F ((splitFinLinkEquiv i).symm (u, V)) *
          tempWeight β C ((splitFinLinkEquiv i).symm (u, V))) =
        fun u => (F (Function.update U₀ i u) * tempCondWeight β C i U₀ u) * Wrest := by
      funext u
      rw [hU_eq u, tempWeight_split_link]
      ring
    rw [hfun, integral_mul_const]
  dsimp only
  rw [hlhs, hrhs]
  unfold tempHeatBathOp tempCondExpect
  have hZne : tempCondZ β C i U₀ ≠ 0 := (tempCondZ_pos β C i U₀).ne'
  field_simp [hZne]

theorem cov_tempWilsonMeasure_tempHeatBathOp_eq (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hG_indep : ∀ U u, G (Function.update U i u) = G U) :
    cov (tempWilsonMeasure (prodHaar (Fin N)) β C) (tempHeatBathOp β C i F) G =
      cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G := by
  set μ_W := tempWilsonMeasure (prodHaar (Fin N)) β C
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_tempWilsonMeasure _ β C
  have hMF : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hMG : 0 ≤ MG := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hPF_meas := measurable_tempHeatBathOp β C i hF
  have hPF_bd : ∀ U, |tempHeatBathOp β C i F U| ≤ MF :=
    fun U => abs_tempHeatBathOp_le β C i hF hF_bd U
  have hF_int : Integrable F μ_W :=
    Integrable.of_bound hF.aestronglyMeasurable MF
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hF_bd U)
  have hG_int : Integrable G μ_W :=
    Integrable.of_bound hG.aestronglyMeasurable MG
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd U)
  have hPF_int : Integrable (tempHeatBathOp β C i F) μ_W :=
    Integrable.of_bound hPF_meas.aestronglyMeasurable MF
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hPF_bd U)
  have hFG_int : Integrable (fun U => F U * G U) μ_W :=
    Integrable.of_bound (hF.mul hG).aestronglyMeasurable (MF * MG)
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  have hPFG_int : Integrable (fun U => tempHeatBathOp β C i F U * G U) μ_W :=
    Integrable.of_bound (hPF_meas.mul hG).aestronglyMeasurable (MF * MG)
      (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hPF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  rw [cov_eq_expect_mul_sub μ_W hPFG_int hG_int, cov_eq_expect_mul_sub μ_W hFG_int hG_int]
  unfold expect
  have hE1 : ∫ U, tempHeatBathOp β C i F U ∂μ_W = ∫ U, F U ∂μ_W := by
    rw [integral_tempWilsonMeasure_eq_tempExpect, integral_tempWilsonMeasure_eq_tempExpect]
    exact tempExpect_tempHeatBathOp β C i hF hF_bd
  have hmul_eq : (fun U => tempHeatBathOp β C i F U * G U) =
      tempHeatBathOp β C i (fun U => F U * G U) := by
    funext U
    unfold tempHeatBathOp tempCondExpect
    have hfun : (fun u => F (Function.update U i u) * G (Function.update U i u) *
        tempCondWeight β C i U u) =
        fun u => (F (Function.update U i u) * tempCondWeight β C i U u) * G U := by
      funext u; rw [hG_indep U u]; ring
    rw [hfun, integral_mul_const, mul_div_right_comm]
  have hE2 : ∫ U, tempHeatBathOp β C i F U * G U ∂μ_W = ∫ U, F U * G U ∂μ_W := by
    rw [hmul_eq, integral_tempWilsonMeasure_eq_tempExpect, integral_tempWilsonMeasure_eq_tempExpect]
    exact tempExpect_tempHeatBathOp β C i (hF.mul hG) (fun U => by
      rw [abs_mul]; exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF)
  rw [hE1, hE2]

/-- **Temporal-Gauge Single-Link Oscillation Update for `tempHeatBathOp`:** -/
theorem hasSiteOsc_tempHeatBathOp_su2TempDobrushin
    (β : ℝ) (C : TempComplex src dst) (i : Fin N)
    (hsimple : ∀ p ∈ C.spatial, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc) :
    HasSiteOsc (tempHeatBathOp β C i F) (oscUpdate (su2TempDobrushin β C) i osc) := by
  intro j U U' hagree
  unfold oscUpdate
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    have hU' : U' = Function.update U j (U' j) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk, (hagree k hk).symm]
    rw [hU', tempHeatBathOp_update_self, sub_self, abs_zero]
  · simp only [hji, ↓reduceIte]
    have hij : i ≠ j := Ne.symm hji
    set gU : SU2 → ℝ := fun u => F (Function.update U i u)
    set gU' : SU2 → ℝ := fun u => F (Function.update U' i u)
    have hsplit :
        tempHeatBathOp β C i F U - tempHeatBathOp β C i F U' =
          (tempCondExpect β C i U' gU - tempCondExpect β C i U' gU') +
          (tempCondExpect β C i U gU - tempCondExpect β C i U' gU) := by
      unfold tempHeatBathOp; ring
    have hgU_meas : Measurable gU := hF.comp (measurable_update_link i U)
    have hgU'_meas : Measurable gU' := hF.comp (measurable_update_link i U')
    have hosc_i_nn : 0 ≤ osc i := hasSiteOsc_nonneg hOsc U i
    have hgU_osc : ∀ u v : SU2, |gU u - gU v| ≤ osc i := fun u v =>
      hOsc i (Function.update U i u) (Function.update U i v) fun k hk => by
        simp [Function.update_of_ne hk]
    have hgU'_osc : ∀ u v : SU2, |gU' u - gU' v| ≤ osc i := fun u v =>
      hOsc i (Function.update U' i u) (Function.update U' i v) fun k hk => by
        simp [Function.update_of_ne hk]
    have hgU_bd : ∀ u, |gU u| ≤ |gU SU2.one| + osc i := fun u => by
      linarith [hgU_osc u SU2.one, abs_sub_abs_le_abs_sub (gU u) (gU SU2.one)]
    have hgU'_bd : ∀ u, |gU' u| ≤ |gU' SU2.one| + osc i := fun u => by
      linarith [hgU'_osc u SU2.one, abs_sub_abs_le_abs_sub (gU' u) (gU' SU2.one)]
    have hterm1 :
        |tempCondExpect β C i U' gU - tempCondExpect β C i U' gU'| ≤ osc j := by
      haveI := isProbabilityMeasure_tempCondMeasure β C i U'
      rw [← integral_tempCondMeasure_eq, ← integral_tempCondMeasure_eq]
      have hi1 := integrable_tempCondMeasure_of_bound β C i U' hgU_meas hgU_bd
      have hi2 := integrable_tempCondMeasure_of_bound β C i U' hgU'_meas hgU'_bd
      rw [← integral_sub hi1 hi2]
      calc
        |∫ u, (gU u - gU' u) ∂(tempCondMeasure β C i U')|
            ≤ ∫ u, |gU u - gU' u| ∂(tempCondMeasure β C i U') :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _u, osc j ∂(tempCondMeasure β C i U') := by
              refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun u => ?_
              refine hOsc j (Function.update U i u) (Function.update U' i u) fun k hk => ?_
              by_cases hki : k = i
              · subst hki; simp
              · simp [Function.update_of_ne hki, hagree k hk]
        _ = osc j := by simp
    have hterm2 :
        |tempCondExpect β C i U gU - tempCondExpect β C i U' gU| ≤
          su2TempDobrushin β C i j * osc i := by
      rcases eq_or_lt_of_le hosc_i_nn with hzero | hpos
      · have hconst : ∀ u, gU u = gU SU2.one := fun u => by
          have h := hgU_osc u SU2.one; rw [← hzero] at h; linarith [abs_nonpos_iff.mp h]
        haveI := isProbabilityMeasure_tempCondMeasure β C i U
        haveI := isProbabilityMeasure_tempCondMeasure β C i U'
        rw [← integral_tempCondMeasure_eq, ← integral_tempCondMeasure_eq]
        simp [hconst, ← hzero]
      · have hbdd : BddBelow (Set.range gU) := by
          refine ⟨gU SU2.one - osc i, ?_⟩
          rintro _ ⟨u, rfl⟩
          linarith [(abs_le.mp (hgU_osc u SU2.one)).1]
        have hne : (Set.range gU).Nonempty := ⟨gU SU2.one, SU2.one, rfl⟩
        set m : ℝ := sInf (Set.range gU)
        have hm_le : ∀ u, m ≤ gU u := fun u => csInf_le hbdd ⟨u, rfl⟩
        have hle_m : ∀ u, gU u ≤ m + osc i := fun u => by
          have hlb : gU u - osc i ≤ m := by
            refine le_csInf hne ?_
            rintro _ ⟨v, rfl⟩
            linarith [(abs_le.mp (hgU_osc u v)).2]
          linarith
        set h : SU2 → ℝ := fun u => (gU u - m) / osc i
        have hh_meas : Measurable h := (hgU_meas.sub measurable_const).div_const (osc i)
        have hh_lo : ∀ u, 0 ≤ h u := fun u => div_nonneg (by linarith [hm_le u]) hpos.le
        have hh_hi : ∀ u, h u ≤ 1 := fun u => (div_le_one hpos).mpr (by linarith [hle_m u])
        have hg_rew : ∀ u, gU u = m + osc i * h u := fun u => by
          dsimp [h]; field_simp [hpos.ne']; ring
        have hkappa_rew : ∀ W : Fin N → SU2,
            tempCondExpect β C i W gU = m + osc i * tempCondExpect β C i W h := fun W => by
          haveI := isProbabilityMeasure_tempCondMeasure β C i W
          have hhi_int : Integrable h (tempCondMeasure β C i W) :=
            integrable_tempCondMeasure_of_bound β C i W hh_meas
              (fun u => abs_le.mpr ⟨by linarith [hh_lo u], hh_hi u⟩)
          rw [← integral_tempCondMeasure_eq, ← integral_tempCondMeasure_eq]
          simp_rw [hg_rew]
          rw [integral_add (integrable_const m) (hhi_int.const_mul (osc i)), integral_const_mul]
          simp
        rw [hkappa_rew U, hkappa_rew U']
        have hdiff_eq :
            (m + osc i * tempCondExpect β C i U h) - (m + osc i * tempCondExpect β C i U' h) =
              osc i * (tempCondExpect β C i U h - tempCondExpect β C i U' h) := by ring
        rw [hdiff_eq, abs_mul, abs_of_pos hpos, abs_sub_comm]
        have htv := tempCondExpect_su2Haar_single_neighbor_bound β C i j hsimple hdistinct
          (fun k hk => (hagree k hk).symm) hh_meas hh_lo hh_hi
        have hC_eq : su2TempDobrushin β C i j =
            (1 / 2 : ℝ) * |β| * (sharedTempPlaqCount C i j : ℝ) := by
          unfold su2TempDobrushin; simp [hij]
        rw [hC_eq, mul_comm]
        exact mul_le_mul_of_nonneg_right htv hpos.le
    calc
      |tempHeatBathOp β C i F U - tempHeatBathOp β C i F U'|
          = |(tempCondExpect β C i U' gU - tempCondExpect β C i U' gU') +
              (tempCondExpect β C i U gU - tempCondExpect β C i U' gU)| := by
            rw [hsplit]
      _ ≤ |tempCondExpect β C i U' gU - tempCondExpect β C i U' gU'| +
            |tempCondExpect β C i U gU - tempCondExpect β C i U' gU| :=
            abs_add_le _ _
      _ ≤ osc j + su2TempDobrushin β C i j * osc i := add_le_add hterm1 hterm2

-- Sweep operators off a support set `S` for `tempHeatBathOp`.

/-- Single step of a temporal-gauge heat-bath sweep off `S`. -/
def tempHeatBathStepOff (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (k : ℕ) (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  if h : k < N then
    if (⟨k, h⟩ : Fin N) ∈ S then F else tempHeatBathOp β C ⟨k, h⟩ F
  else F

/-- Prefix of `k` steps of a temporal-gauge heat-bath sweep off `S`. -/
def tempHeatBathPrefixOff (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N)) :
    ℕ → ((Fin N → SU2) → ℝ) → (Fin N → SU2) → ℝ
  | 0, F => F
  | k + 1, F => tempHeatBathStepOff β C S k (tempHeatBathPrefixOff β C S k F)

/-- Full temporal-gauge heat-bath sweep over all links outside `S`. -/
def tempHeatBathSweepOff (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (F : (Fin N → SU2) → ℝ) : (Fin N → SU2) → ℝ :=
  tempHeatBathPrefixOff β C S N F

private lemma measurable_tempHeatBathPrefixOff (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F : (Fin N → SU2) → ℝ} (hF : Measurable F) :
    ∀ k, Measurable (tempHeatBathPrefixOff β C S k F)
  | 0 => hF
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs
      · exact measurable_tempHeatBathPrefixOff β C S hF k
      · exact measurable_tempHeatBathOp β C _ (measurable_tempHeatBathPrefixOff β C S hF k)
      · exact measurable_tempHeatBathPrefixOff β C S hF k

private lemma abs_tempHeatBathPrefixOff_le (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F : (Fin N → SU2) → ℝ} {M : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ M) :
    ∀ k U, |tempHeatBathPrefixOff β C S k F U| ≤ M
  | 0, U => hF_bd U
  | k + 1, U => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs
      · exact abs_tempHeatBathPrefixOff_le β C S hF hF_bd k U
      · exact abs_tempHeatBathOp_le β C _
          (measurable_tempHeatBathPrefixOff β C S hF k)
          (abs_tempHeatBathPrefixOff_le β C S hF hF_bd k) U
      · exact abs_tempHeatBathPrefixOff_le β C S hF hF_bd k U

private lemma hasSiteOsc_tempHeatBathPrefixOff
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ}
    (hF : Measurable F) (hOsc : HasSiteOsc F osc) :
    ∀ k, HasSiteOsc (tempHeatBathPrefixOff β C S k F)
      (oscPrefixOff (su2TempDobrushin β C) S k osc)
  | 0 => hOsc
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff, oscPrefixOff, oscStepOff]
      split_ifs
      · exact hasSiteOsc_tempHeatBathPrefixOff β C S hsimple hdistinct hF hOsc k
      · exact hasSiteOsc_tempHeatBathOp_su2TempDobrushin β C _
          (fun p hp hpi => hsimple p hp _ hpi) hdistinct
          (measurable_tempHeatBathPrefixOff β C S hF k)
          (hasSiteOsc_tempHeatBathPrefixOff β C S hsimple hdistinct hF hOsc k)
      · exact hasSiteOsc_tempHeatBathPrefixOff β C S hsimple hdistinct hF hOsc k

private lemma cov_tempHeatBathPrefixOff_eq (β : ℝ) (C : TempComplex src dst)
    (S : Finset (Fin N)) {F G : (Fin N → SU2) → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ k, cov (tempWilsonMeasure (prodHaar (Fin N)) β C) (tempHeatBathPrefixOff β C S k F) G =
      cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G
  | 0 => rfl
  | k + 1 => by
      dsimp [tempHeatBathPrefixOff, tempHeatBathStepOff]
      split_ifs with hlt hmem
      · exact cov_tempHeatBathPrefixOff_eq β C S hF hG hF_bd hG_bd hG_supp k
      · rw [cov_tempWilsonMeasure_tempHeatBathOp_eq β C ⟨k, hlt⟩
              (measurable_tempHeatBathPrefixOff β C S hF k) hG
              (abs_tempHeatBathPrefixOff_le β C S hF hF_bd k) hG_bd
              (hG_supp ⟨k, hlt⟩ hmem)]
        exact cov_tempHeatBathPrefixOff_eq β C S hF hG hF_bd hG_bd hG_supp k
      · exact cov_tempHeatBathPrefixOff_eq β C S hF hG hF_bd hG_bd hG_supp k

private lemma iter_tempHeatBathSweepOff_props
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    {F : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {MF : ℝ}
    (hF : Measurable F) (hF_bd : ∀ U, |F U| ≤ MF) (hOsc : HasSiteOsc F osc) :
    ∀ m : ℕ,
      Measurable ((tempHeatBathSweepOff β C S)^[m] F) ∧
      (∀ U, |((tempHeatBathSweepOff β C S)^[m] F) U| ≤ MF) ∧
      HasSiteOsc ((tempHeatBathSweepOff β C S)^[m] F)
        ((oscSweepOff (su2TempDobrushin β C) S)^[m] osc)
  | 0 => ⟨hF, hF_bd, hOsc⟩
  | m + 1 => by
      rcases iter_tempHeatBathSweepOff_props β C S hsimple hdistinct hF hF_bd hOsc m with
        ⟨hm, hbd, hosc⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨measurable_tempHeatBathPrefixOff β C S hm N,
        abs_tempHeatBathPrefixOff_le β C S hm hbd N,
        hasSiteOsc_tempHeatBathPrefixOff β C S hsimple hdistinct hm hosc N⟩

private lemma cov_iter_tempHeatBathSweepOff_eq
    (β : ℝ) (C : TempComplex src dst) (S : Finset (Fin N))
    (hsimple : ∀ p ∈ C.spatial, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    {F G : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {MF MG : ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ MF) (hG_bd : ∀ U, |G U| ≤ MG)
    (hOsc : HasSiteOsc F osc)
    (hG_supp : ∀ i : Fin N, i ∉ S → ∀ U u, G (Function.update U i u) = G U) :
    ∀ m : ℕ,
      cov (tempWilsonMeasure (prodHaar (Fin N)) β C)
          ((tempHeatBathSweepOff β C S)^[m] F) G =
        cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G
  | 0 => rfl
  | m + 1 => by
      rcases iter_tempHeatBathSweepOff_props β C S hsimple hdistinct hF hF_bd hOsc m with
        ⟨hm, hbd, _⟩
      rw [Function.iterate_succ_apply']
      change cov (tempWilsonMeasure (prodHaar (Fin N)) β C)
          (tempHeatBathPrefixOff β C S N ((tempHeatBathSweepOff β C S)^[m] F)) G = _
      rw [cov_tempHeatBathPrefixOff_eq β C S hm hG hbd hG_bd hG_supp N]
      exact cov_iter_tempHeatBathSweepOff_eq β C S hsimple hdistinct hF hG hF_bd hG_bd hOsc hG_supp m

end TemporalGaugeDobrushin

-- ============================================================================
-- Section 4: Expanded Unconditional 4D OS Mass-Gap, Unique Vacuum & Exponential
--            Clustering Window (`0 < β < 1 / 7`)
-- ============================================================================

section TemporalWindowOSMassGap

/-- Temporal-gauge 4D `SU(2)` Wilson lattice mass: `m_temp(β) = -Real.log (7 * |β|)`.
    Strictly positive on the expanded window `0 < |β| < 1 / 7` (`≈ 0.14286`). -/
def su2TempWindowMass (β : ℝ) : ℝ :=
  -Real.log (7 * |β|)

theorem su2TempWindowMass_pos {β : ℝ} (hβ0 : β ≠ 0) (hβ_lt : 7 * |β| < 1) :
    0 < su2TempWindowMass β := by
  unfold su2TempWindowMass
  have hpos : 0 < 7 * |β| := mul_pos (by norm_num) (abs_pos.mpr hβ0)
  exact neg_pos.mpr (Real.log_neg hpos hβ_lt)

/-- Strictly wider coupling window: `1 / 9 < 1 / 7` (+28.6%). -/
theorem one_ninth_lt_one_seventh : (1 / 9 : ℝ) < 1 / 7 := by norm_num

/-- Strictly larger proved mass gap everywhere on `β ≠ 0`:
    `su2DoubledWindowMass β < su2TempWindowMass β`. -/
theorem su2DoubledWindowMass_lt_su2TempWindowMass {β : ℝ} (hβ0 : β ≠ 0) :
    su2DoubledWindowMass β < su2TempWindowMass β := by
  unfold su2DoubledWindowMass su2TempWindowMass
  have hpos : 0 < 7 * |β| := mul_pos (by norm_num) (abs_pos.mpr hβ0)
  have hlt : 7 * |β| < 9 * |β| := by linarith [abs_pos.mpr hβ0]
  linarith [Real.log_lt_log hpos hlt]

/-- On the entire newly unlocked interval `1 / 9 ≤ |β| < 1 / 7`, the temporal-gauge
    mass gap `su2TempWindowMass β` is strictly positive while the un-gauge-fixed
    `9 * |β| < 1` criterion fails (`1 ≤ 9 * |β|`). -/
theorem su2TempWindowMass_pos_on_new_interval {β : ℝ}
    (hlo : (1 / 9 : ℝ) ≤ |β|) (hhi : |β| < 1 / 7) :
    0 < su2TempWindowMass β ∧ 1 ≤ 9 * |β| := by
  have hβ0 : β ≠ 0 := by
    intro h; rw [h, abs_zero] at hlo; norm_num at hlo
  have h7 : 7 * |β| < 1 := by linarith
  exact ⟨su2TempWindowMass_pos hβ0 h7, by linarith⟩

/-- **Concrete Strictly New Unconditional Point (`β = 1 / 8`):**
    `β = 1 / 8 = 0.125` lies strictly inside `0 < β < 1 / 7` while lying strictly
    OUTSIDE `0 < β < 1 / 9`. -/
theorem beta_one_eighth_strictly_new_point :
    7 * (1 / 8 : ℝ) < 1 ∧ 1 < 9 * (1 / 8 : ℝ) := by
  norm_num

section TemporalCovarianceDecay

variable {V : Type*} {N : ℕ} {src dst : Fin N → V}

/-- **HEADLINE THEOREM 4 — EXPANDED-WINDOW (`0 < |β| < 1 / 7`) UNCONDITIONAL
    VOLUME-UNIFORM EXPONENTIAL DECAY OF CONNECTED COVARIANCES ON THE ACTUAL 4D
    TEMPORAL-GAUGE `SU(2)` WILSON MEASURE:** -/
theorem wilson_4d_su2_temporal_gauge_covariance_exp_decay
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {β M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : 7 * |β| < 1)
    (C : TempComplex src dst)
    (hsimple : ∀ p ∈ C.spatial, ∀ i : Fin N, plaqHasLink i p = true → PlaqContainsOnce i p)
    (hsp : ∀ i : Fin N, (incidentPlaqs C.spatial i).card ≤ 4)
    (htm : ∀ i : Fin N, (incidentTempPairs C.temporal i).card ≤ 2)
    (hdistinct : ∀ q ∈ C.temporal, q.1 ≠ q.2)
    (hsp_range : ∀ p ∈ C.spatial, ∀ i j : Fin N,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ C.temporal, dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {F G : (Fin N → SU2) → ℝ} {osc : Fin N → ℝ} {S_G : Finset (Fin N)}
    (hF : Measurable F) (hG : Measurable G)
    (hOsc : HasSiteOsc F osc)
    (hG_bd : ∀ U, |G U| ≤ M_G)
    (hG_supp : ∀ i : Fin N, i ∉ S_G → ∀ U u, G (Function.update U i u) = G U)
    (hsep : ∀ i : Fin N, osc i ≠ 0 → D ≤ distSet dist i S_G) :
    0 < su2TempWindowMass β ∧
    |cov (tempWilsonMeasure (prodHaar (Fin N)) β C) F G| ≤
      M_G * (∑ i : Fin N, osc i) * Real.exp (-su2TempWindowMass β * (D : ℝ)) := by
  set ρ : ℝ := 7 * |β|
  have hρ_pos : 0 < ρ := mul_pos (by norm_num) (abs_pos.mpr hβ0)
  have hρ1 : ρ < 1 := hβ_lt
  have hexp : Real.exp (-su2TempWindowMass β * (D : ℝ)) = ρ ^ D := by
    unfold su2TempWindowMass
    rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
  refine ⟨su2TempWindowMass_pos hβ0 hβ_lt, ?_⟩
  rw [hexp]
  set μ_W : Measure (Fin N → SU2) := tempWilsonMeasure (prodHaar (Fin N)) β C
  haveI : IsProbabilityMeasure μ_W := isProbabilityMeasure_tempWilsonMeasure _ β C
  have hMG_nn : 0 ≤ M_G := le_trans (abs_nonneg _) (hG_bd (fun _ => SU2.one))
  have hosc_nn : ∀ i, 0 ≤ osc i := fun i => hasSiteOsc_nonneg hOsc (fun _ => SU2.one) i
  have hsum_osc_nn : 0 ≤ ∑ i : Fin N, osc i := Finset.sum_nonneg fun i _ => hosc_nn i
  have hrow := su2TempDobrushin_4d_row_sum_le β C hsp htm hdistinct
  have hrange := su2TempDobrushin_eq_zero_of_dist_gt dist β C hsp_range htm_range
  by_cases hSG : S_G.Nonempty
  · set U₀ : Fin N → SU2 := fun _ => SU2.one
    set MF : ℝ := |F U₀| + ∑ i : Fin N, osc i
    have hF_bd : ∀ W, |F W| ≤ MF := fun W => by
      have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
        (telescoping_diff_le_sum_osc hOsc W U₀).2
      linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
    have hMF_nn : 0 ≤ MF := le_trans (abs_nonneg _) (hF_bd U₀)
    have hbound_m : ∀ m : ℕ,
        |cov μ_W F G| ≤ M_G * (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m) := by
      intro m
      set F_m := (tempHeatBathSweepOff β C S_G)^[m] F
      set osc_m := (oscSweepOff (su2TempDobrushin β C) S_G)^[m] osc
      rcases iter_tempHeatBathSweepOff_props β C S_G hsimple hdistinct hF hF_bd hOsc m with
        ⟨hFm_meas, hFm_bd, hFm_osc⟩
      have hcov_eq : cov μ_W F G = cov μ_W F_m G :=
        (cov_iter_tempHeatBathSweepOff_eq β C S_G hsimple hdistinct
          hF hG hF_bd hG_bd hOsc hG_supp m).symm
      have hSG_osc : ∑ j ∈ S_G, osc_m j ≤ (∑ i : Fin N, osc i) * ρ ^ D := by
        have hosc_m_nn : ∀ j, 0 ≤ osc_m j :=
          (sum_iter_oscSweepOff_compl_le (su2TempDobrushin_nonneg β C)
            hρ_pos.le hρ1.le hrow S_G hosc_nn m).1
        have hmon := weighted_sum_iter_oscSweepOff_le dist hdist_tri
          (su2TempDobrushin_nonneg β C) (su2TempDobrushin_diag β C) hρ_pos hρ1.le hrow hrange
          hSG hosc_nn m
        have hdist_zero : ∀ j ∈ S_G, distSet dist j S_G = 0 := fun j hj =>
          Nat.eq_zero_of_le_zero (by
            have hle := distSet_le_of_mem (dist := dist) (e := j) hj
            rwa [hdist_self j] at hle)
        calc
          ∑ j ∈ S_G, osc_m j
              = ∑ j ∈ S_G, ρ ^ (distSet dist j S_G) * osc_m j :=
                Finset.sum_congr rfl fun j hj => by rw [hdist_zero j hj, pow_zero, one_mul]
          _ ≤ ∑ j : Fin N, ρ ^ (distSet dist j S_G) * osc_m j :=
                Finset.sum_le_univ_sum_of_nonneg fun j =>
                  mul_nonneg (pow_nonneg hρ_pos.le _) (hosc_m_nn j)
          _ ≤ ∑ i : Fin N, ρ ^ (distSet dist i S_G) * osc i := hmon
          _ ≤ ∑ i : Fin N, ρ ^ D * osc i := by
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases h0 : osc i = 0
                · simp [h0]
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hρ_pos.le hρ1.le (hsep i h0)) (hosc_nn i)
          _ = (∑ i : Fin N, osc i) * ρ ^ D := by rw [← Finset.mul_sum]; ring
      have hcompl_osc : ∑ j ∈ S_Gᶜ, osc_m j ≤ (∑ i : Fin N, osc i) * ρ ^ m := by
        have hc := (sum_iter_oscSweepOff_compl_le (su2TempDobrushin_nonneg β C)
          hρ_pos.le hρ1.le hrow S_G hosc_nn m).2
        have hle : ∑ j ∈ S_Gᶜ, osc j ≤ ∑ i : Fin N, osc i :=
          Finset.sum_le_univ_sum_of_nonneg hosc_nn
        calc
          ∑ j ∈ S_Gᶜ, osc_m j ≤ ρ ^ m * ∑ j ∈ S_Gᶜ, osc j := hc
          _ ≤ ρ ^ m * ∑ i : Fin N, osc i := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le m)
          _ = (∑ i : Fin N, osc i) * ρ ^ m := by ring
      have htot_osc : ∑ i : Fin N, osc_m i ≤ (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m) := by
        rw [(Finset.sum_add_sum_compl S_G osc_m).symm]; linarith
      have hFm_int : Integrable F_m μ_W :=
        Integrable.of_bound hFm_meas.aestronglyMeasurable MF
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hFm_bd W)
      have hG_int : Integrable G μ_W :=
        Integrable.of_bound hG.aestronglyMeasurable M_G
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hG_bd W)
      have hFmG_int : Integrable (fun W => F_m W * G W) μ_W :=
        Integrable.of_bound (hFm_meas.mul hG).aestronglyMeasurable (MF * M_G)
          (Eventually.of_forall fun W => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hFm_bd W) (hG_bd W) (abs_nonneg _) hMF_nn)
      rw [hcov_eq, cov_eq_half_symmetrized μ_W hFm_int hG_int hFmG_int,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hprod_int : Integrable
          (fun p : (Fin N → SU2) × (Fin N → SU2) => (F_m p.1 - F_m p.2) * (G p.1 - G p.2))
          (μ_W.prod μ_W) := by
        have hm1 := (hFm_meas.comp measurable_fst).sub (hFm_meas.comp measurable_snd)
        have hm2 := (hG.comp measurable_fst).sub (hG.comp measurable_snd)
        refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable ((2 * MF) * (2 * M_G))
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul
          (by linarith [abs_sub (F_m p.1) (F_m p.2), hFm_bd p.1, hFm_bd p.2])
          (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
          (abs_nonneg _) (by linarith)
      have hint_le :
          |∫ p : (Fin N → SU2) × (Fin N → SU2),
              (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)| ≤
            ((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by
        calc
          |∫ p, (F_m p.1 - F_m p.2) * (G p.1 - G p.2) ∂(μ_W.prod μ_W)|
              ≤ ∫ p, |(F_m p.1 - F_m p.2) * (G p.1 - G p.2)| ∂(μ_W.prod μ_W) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _p, (((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G)) ∂(μ_W.prod μ_W) := by
                refine integral_mono hprod_int.abs (integrable_const _) fun p => ?_
                rw [abs_mul]
                exact mul_le_mul
                  (le_trans (le_trans (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).1
                    (telescoping_diff_le_sum_osc hFm_osc p.1 p.2).2) htot_osc)
                  (by linarith [abs_sub (G p.1) (G p.2), hG_bd p.1, hG_bd p.2])
                  (abs_nonneg _)
                  (mul_nonneg hsum_osc_nn (add_nonneg (pow_nonneg hρ_pos.le D) (pow_nonneg hρ_pos.le m)))
          _ = ((∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m)) * (2 * M_G) := by simp
      linarith
    have htend : Tendsto (fun m : ℕ => M_G * (∑ i : Fin N, osc i) * (ρ ^ D + ρ ^ m))
        atTop (𝓝 (M_G * (∑ i : Fin N, osc i) * ρ ^ D)) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ1)).const_mul (M_G * ∑ i : Fin N, osc i)
    exact ge_of_tendsto htend (Eventually.of_forall hbound_m)
  · have hemp : S_G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSG
    have hG_osc : HasSiteOsc G (fun _ => 0) := by
      intro i U U' hagree
      have hU' : U' = Function.update U i (U' i) := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, (hagree k hk).symm]
      rw [hU', hG_supp i (by simp [hemp]) U (U' i), sub_self, abs_zero]
    have hG_const : ∀ U, G U = G (fun _ => SU2.one) := fun U => by
      have h := le_trans (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).1
        (telescoping_diff_le_sum_osc hG_osc U (fun _ => SU2.one)).2
      simp only [Finset.sum_const_zero] at h
      linarith [abs_nonpos_iff.mp h]
    have hcov0 : cov μ_W F G = 0 := by
      unfold cov expect
      have hfun : (fun U => (F U - ∫ W, F W ∂μ_W) * G U) =
          fun U => (F U - ∫ W, F W ∂μ_W) * G (fun _ => SU2.one) := by
        funext U; rw [hG_const U]
      rw [hfun, integral_mul_const]
      set U₀ : Fin N → SU2 := fun _ => SU2.one
      have hF_bd : ∀ W, |F W| ≤ |F U₀| + ∑ i : Fin N, osc i := fun W => by
        have hdiff := le_trans (telescoping_diff_le_sum_osc hOsc W U₀).1
          (telescoping_diff_le_sum_osc hOsc W U₀).2
        linarith [abs_sub_abs_le_abs_sub (F W) (F U₀)]
      have hF_int : Integrable F μ_W :=
        Integrable.of_bound hF.aestronglyMeasurable (|F U₀| + ∑ i : Fin N, osc i)
          (Eventually.of_forall fun W => by rw [Real.norm_eq_abs]; exact hF_bd W)
      rw [integral_sub hF_int (integrable_const _)]
      simp
    rw [hcov0, abs_zero]
    exact mul_nonneg (mul_nonneg hMG_nn hsum_osc_nn) (pow_nonneg hρ_pos.le D)

end TemporalCovarianceDecay

-- Direct transfer of `0 < |β| < 1 / 7` exponential clustering to gauge-invariant
-- observables on the FULL 4D `Slab4D Lx Ly Lz Lt` Wilson measure.

private def slab4DFinEquiv (Lx Ly Lz Lt : ℕ) :
    (Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) ≃ᵐ (SpatialLink Lx Ly Lz Lt → SU2) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU2) (slab4DSpatialEquiv Lx Ly Lz Lt).symm

private lemma measurePreserving_slab4DFinEquiv (Lx Ly Lz Lt : ℕ) :
    MeasurePreserving (slab4DFinEquiv Lx Ly Lz Lt)
      (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt)))
      (prodHaar (SpatialLink Lx Ly Lz Lt)) := by
  unfold slab4DFinEquiv prodHaar
  exact MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : SpatialLink Lx Ly Lz Lt => su2Haar)
    (slab4DSpatialEquiv Lx Ly Lz Lt).symm

/-- Exact transport of `tempGaugeExpect` on `SpatialLink Lx Ly Lz Lt → SU2` to
    `tempExpect` on `Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2`. -/
theorem tempGaugeExpect_eq_slab4DTempExpect (Lx Ly Lz Lt : ℕ) (β : ℝ)
    (F : (SpatialLink Lx Ly Lz Lt → SU2) → ℝ) :
    tempGaugeExpect Lx Ly Lz Lt β F =
      tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
        (slab4DTempComplex Lx Ly Lz Lt)
        (fun U => F (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt)) := by
  have hmp := measurePreserving_slab4DFinEquiv Lx Ly Lz Lt
  have hcoe : ∀ U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2,
      slab4DFinEquiv Lx Ly Lz Lt U = U ∘ slab4DSpatialEquiv Lx Ly Lz Lt := fun U => by
    funext e
    change (Equiv.piCongrLeft (fun _ => SU2) (slab4DSpatialEquiv Lx Ly Lz Lt).symm) U e =
      U (slab4DSpatialEquiv Lx Ly Lz Lt e)
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hwt : ∀ U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2,
      tempGaugeWeight Lx Ly Lz Lt β (slab4DFinEquiv Lx Ly Lz Lt U) =
        tempWeight β (slab4DTempComplex Lx Ly Lz Lt) U := fun U => by
    unfold tempGaugeWeight tempWeight
    rw [hcoe U, tempAction_slab4DTempComplex_eq]
  unfold tempGaugeExpect tempGaugeZ tempExpect tempZ
  have hnum := hmp.integral_comp (slab4DFinEquiv Lx Ly Lz Lt).measurableEmbedding
    (fun Us => F Us * tempGaugeWeight Lx Ly Lz Lt β Us)
  have hden := hmp.integral_comp (slab4DFinEquiv Lx Ly Lz Lt).measurableEmbedding
    (fun Us => tempGaugeWeight Lx Ly Lz Lt β Us)
  rw [← hnum, ← hden]
  have hnum' :
      (∫ U, F ((slab4DFinEquiv Lx Ly Lz Lt) U) * tempGaugeWeight Lx Ly Lz Lt β ((slab4DFinEquiv Lx Ly Lz Lt) U)
        ∂prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) =
      ∫ U, F (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) * tempWeight β (slab4DTempComplex Lx Ly Lz Lt) U
        ∂prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt)) :=
    integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hwt U, hcoe U])
  have hden' :
      (∫ U, tempGaugeWeight Lx Ly Lz Lt β ((slab4DFinEquiv Lx Ly Lz Lt) U)
        ∂prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) =
      ∫ U, tempWeight β (slab4DTempComplex Lx Ly Lz Lt) U
        ∂prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt)) :=
    integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hwt U])
  exact congrArg₂ (· / ·) hnum' hden'

/-- **HEADLINE COROLLARY — FULL 4D `Slab4D` GAUGE-INVARIANT CONNECTED CORRELATOR
    EXPONENTIAL DECAY AT `m_temp(β) = -Real.log (7 * |β|)` (`0 < |β| < 1 / 7`):**
    Combines Part 1 (exact temporal-gauge equivalence on `Slab4D Lx Ly Lz Lt`),
    Part 2 (exact `14`-neighbor coordination on `slab4DTempComplex Lx Ly Lz Lt`),
    and Part 3 (`7 * |β| < 1` Dobrushin contraction) into a single end-to-end
    theorem for gauge-invariant observables on the actual full 4D `SU(2)` Wilson
    measure `wilsonMeasure (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)`! -/
theorem wilson_4d_slab_full_gauge_invariant_covariance_exp_decay
    {Lx Ly Lz Lt : ℕ} (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {β M_F M_G : ℝ} {D : ℕ}
    (hβ0 : β ≠ 0) (hβ_lt : 7 * |β| < 1)
    {F G : (Slab4DLink Lx Ly Lz Lt → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∀ U, |F U| ≤ M_F) (hG_bd : ∀ U, |G U| ≤ M_G)
    (hF_inv : ∀ g U, F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = F U)
    (hG_inv : ∀ g U, G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) = G U)
    (dist : Fin (slab4DSpatialCard Lx Ly Lz Lt) → Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hsp_range : ∀ p ∈ (slab4DTempComplex Lx Ly Lz Lt).spatial, ∀ i j,
      plaqHasLink i p = true → plaqHasLink j p = true → dist i j ≤ 1)
    (htm_range : ∀ q ∈ (slab4DTempComplex Lx Ly Lz Lt).temporal,
      dist q.1 q.2 ≤ 1 ∧ dist q.2 q.1 ≤ 1)
    {osc : Fin (slab4DSpatialCard Lx Ly Lz Lt) → ℝ}
    {S_G : Finset (Fin (slab4DSpatialCard Lx Ly Lz Lt))}
    (hOsc : HasSiteOsc
      (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
        F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))) osc)
    (hG_supp : ∀ i, i ∉ S_G → ∀ U u,
      G (Sum.elim ((Function.update U i u) ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)) =
        G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one)))
    (hsep : ∀ i, osc i ≠ 0 → D ≤ distSet dist i S_G) :
    let E_full := wilsonExpect (prodHaar (Slab4DLink Lx Ly Lz Lt)) β (slab4DPlaqs Lx Ly Lz Lt)
    0 < su2TempWindowMass β ∧
    |E_full (fun U => F U * G U) - E_full F * E_full G| ≤
      M_G * (∑ i, osc i) * Real.exp (-su2TempWindowMass β * (D : ℝ)) := by
  intro E_full
  have hMF : 0 ≤ M_F := le_trans (abs_nonneg _) (hF_bd (fun _ => SU2.one))
  have hFG_bd : ∀ U, |F U * G U| ≤ M_F * M_G := fun U => by
    rw [abs_mul]; exact mul_le_mul (hF_bd U) (hG_bd U) (abs_nonneg _) hMF
  have hFG_inv : ∀ g U,
      (F (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U) *
        G (gaugeTransform (slab4DSrc Lx Ly Lz Lt) (slab4DDst Lx Ly Lz Lt) g U)) =
      F U * G U := fun g U => by rw [hF_inv g U, hG_inv g U]
  set fT : (Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) → ℝ :=
    fun U => F (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))
  set gT : (Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2) → ℝ :=
    fun U => G (Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ => SU2.one))
  have hmap_meas : Measurable (fun U : Fin (slab4DSpatialCard Lx Ly Lz Lt) → SU2 =>
      Sum.elim (U ∘ slab4DSpatialEquiv Lx Ly Lz Lt) (fun _ : TimeLink Lx Ly Lz Lt => SU2.one)) := by
    refine measurable_pi_lambda _ fun x => ?_
    cases x with
    | inl e => exact measurable_pi_apply (slab4DSpatialEquiv Lx Ly Lz Lt e)
    | inr _ => exact measurable_const
  have hfT_meas : Measurable fT := hF_meas.comp hmap_meas
  have hgT_meas : Measurable gT := hG_meas.comp hmap_meas
  have hEF : E_full F = tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
      (slab4DTempComplex Lx Ly Lz Lt) fT := by
    dsimp [E_full]
    rw [wilsonExpect_full4D_eq_temporalGauge β hF_meas hF_bd hF_inv,
        tempGaugeExpect_eq_slab4DTempExpect]
  have hEG : E_full G = tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
      (slab4DTempComplex Lx Ly Lz Lt) gT := by
    dsimp [E_full]
    rw [wilsonExpect_full4D_eq_temporalGauge β hG_meas hG_bd hG_inv,
        tempGaugeExpect_eq_slab4DTempExpect]
  have hEFG : E_full (fun U => F U * G U) =
      tempExpect (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
        (slab4DTempComplex Lx Ly Lz Lt) (fun U => fT U * gT U) := by
    dsimp [E_full]
    have h1 := wilsonExpect_full4D_eq_temporalGauge (f := fun U => F U * G U) β
      (hF_meas.mul hG_meas) hFG_bd hFG_inv
    have h2 := tempGaugeExpect_eq_slab4DTempExpect Lx Ly Lz Lt β
      (fun Us => F (Sum.elim Us (fun _ => SU2.one)) * G (Sum.elim Us (fun _ => SU2.one)))
    exact h1.trans h2
  set μ_T := tempWilsonMeasure (prodHaar (Fin (slab4DSpatialCard Lx Ly Lz Lt))) β
    (slab4DTempComplex Lx Ly Lz Lt)
  haveI : IsProbabilityMeasure μ_T := isProbabilityMeasure_tempWilsonMeasure _ β _
  have hcov_eq : E_full (fun U => F U * G U) - E_full F * E_full G = cov μ_T fT gT := by
    rw [hEFG, hEF, hEG]
    have hgT_int : Integrable gT μ_T :=
      Integrable.of_bound hgT_meas.aestronglyMeasurable M_G
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hG_bd _)
    have hfgT_int : Integrable (fun U => fT U * gT U) μ_T :=
      Integrable.of_bound (hfT_meas.mul hgT_meas).aestronglyMeasurable (M_F * M_G)
        (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hFG_bd _)
    rw [cov_eq_expect_mul_sub μ_T hfgT_int hgT_int]
    unfold expect
    rw [integral_tempWilsonMeasure_eq_tempExpect, integral_tempWilsonMeasure_eq_tempExpect,
        integral_tempWilsonMeasure_eq_tempExpect]
  rw [hcov_eq]
  exact wilson_4d_su2_temporal_gauge_covariance_exp_decay dist hdist_self hdist_tri
    hβ0 hβ_lt (slab4DTempComplex Lx Ly Lz Lt)
    (slab4DTempComplex_spatial_simple hLx hLy hLz)
    (slab4DTempComplex_spatial_degree_le_four Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_degree_le_two Lx Ly Lz Lt)
    (slab4DTempComplex_temporal_distinct Lx Ly Lz Lt)
    hsp_range htm_range hfT_meas hgT_meas hOsc (fun U => hG_bd _) hG_supp hsep

-- Downstream Infinite-Volume OS Hilbert Space `(H_∞, Ω_∞, T_∞)` on `0 < β < 1 / 7`.

private lemma eventually_expect_pair_one_shift_temp {Obs : Type*}
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (E : ℕ → Obs → ℝ)
    (hE_shift_symm : ∀ i j, ∀ᶠ n in atTop, E n (pair (θ 1 i) j) = E n (pair i (θ 1 j))) :
    ∀ (t : ℕ) (j : Obs), ∀ᶠ n in atTop, E n (pair one (θ t j)) = E n (pair one j)
  | 0, j => Eventually.of_forall fun n => by rw [hθ0 j]
  | t + 1, j => by
      have ih := eventually_expect_pair_one_shift_temp one pair θ hθ0 hθadd hθ1_one E hE_shift_symm t j
      have hstep := hE_shift_symm one (θ t j)
      filter_upwards [ih, hstep] with n hn_ih hn_step
      rw [show t + 1 = 1 + t by omega, hθadd 1 t j, ← hn_step, hθ1_one, hn_ih]

/-- **HEADLINE THEOREM 5 — EXPANDED-WINDOW (`0 < β < 1 / 7`) UNCONDITIONAL 4D
    INFINITE-VOLUME OS HILBERT SPACE `(H_∞, Ω_∞, T_∞)`, STRICTLY POSITIVE PHYSICAL
    MASS GAP `m_temp(β) = -Real.log (7 * β)`, DIRICHLET SPECTRAL GAP, EXPONENTIAL
    CLUSTERING, AND UNIQUE VACUUM:**
    Directly discharges the expanded temporal-gauge window `0 < β < 1 / 7` (`7 * β < 1`)
    on the actual 4D temporal-gauge `SU(2)` Wilson measure
    `tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)` with ZERO coupling or
    clustering hypotheses.
    Premises (not discharged here): reflection positivity `hOS_rp`, `hOS_link_rp`, eventual
    shift symmetry `hOS_shift_symm` and factorization/locality `hobs_sep` of the abstract
    observable family `obs`. "Zero coupling or clustering hypotheses" means only that the
    coupling window and the decay are proved, not assumed. The mass is a lattice-unit
    transfer-operator rate; no continuum statement is made. -/
theorem su2_temporal_gauge_4d_window_os_mass_gap_and_unique_vacuum
    {Obs : Type*} [Countable Obs]
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 7 * β < 1)
    (V : ℕ → Type*) (N : ℕ → ℕ)
    (src dst : ∀ n, Fin (N n) → V n)
    (C : ∀ n, TempComplex (src n) (dst n))
    (hsimple : ∀ n, ∀ p ∈ (C n).spatial, ∀ i : Fin (N n),
      plaqHasLink i p = true → PlaqContainsOnce i p)
    (hsp : ∀ n (i : Fin (N n)), (incidentPlaqs (C n).spatial i).card ≤ 4)
    (htm : ∀ n (i : Fin (N n)), (incidentTempPairs (C n).temporal i).card ≤ 2)
    (hdistinct : ∀ n, ∀ q ∈ (C n).temporal, q.1 ≠ q.2)
    (dist : ∀ n, Fin (N n) → Fin (N n) → ℕ)
    (hdist_self : ∀ n (i : Fin (N n)), dist n i i = 0)
    (hdist_tri : ∀ n (a b c : Fin (N n)), dist n a c ≤ dist n a b + dist n b c)
    (hsp_range : ∀ n, ∀ p ∈ (C n).spatial, ∀ i j : Fin (N n),
      plaqHasLink i p = true → plaqHasLink j p = true → dist n i j ≤ 1)
    (htm_range : ∀ n, ∀ q ∈ (C n).temporal, dist n q.1 q.2 ≤ 1 ∧ dist n q.2 q.1 ≤ 1)
    (one : Obs) (pair : Obs → Obs → Obs) (θ : ℕ → Obs → Obs)
    (hθ0 : ∀ i, θ 0 i = i)
    (hθadd : ∀ s t i, θ (s + t) i = θ s (θ t i))
    (hθ1_one : θ 1 one = one)
    (obs : ∀ n, Obs → (Fin (N n) → SU2) → ℝ)
    (hobs_meas : ∀ n i, Measurable (obs n i))
    (hobs_bdd : ∀ n i U, |obs n i U| ≤ 1)
    (hobs_norm : ∀ᶠ n in atTop, ∀ U, obs n (pair one one) U = 1)
    (hobs_symm : ∀ n i j U, obs n (pair i j) U = obs n (pair j i) U)
    (hOS_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i j) U ∂(tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)))
    (hOS_link_rp : ∀ n (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        ∫ U, obs n (pair i (θ 1 j)) U ∂(tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)))
    (hOS_shift_symm : ∀ i j, ∀ᶠ n in atTop,
      ∫ U, obs n (pair (θ 1 i) j) U ∂(tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)) =
        ∫ U, obs n (pair i (θ 1 j)) U ∂(tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)))
    (Osc : Obs → ℝ)
    (hobs_sep : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      (∀ U, obs n (pair i (θ t j)) U = obs n (pair one i) U * obs n (pair one (θ t j)) U) ∧
      ∃ (osc : Fin (N n) → ℝ) (S_G : Finset (Fin (N n))),
        HasSiteOsc (obs n (pair one i)) osc ∧
        (∑ l : Fin (N n), osc l ≤ Osc i) ∧
        (∀ l : Fin (N n), l ∉ S_G → ∀ U u,
          obs n (pair one (θ t j)) (Function.update U l u) = obs n (pair one (θ t j)) U) ∧
        (∀ l : Fin (N n), osc l ≠ 0 → t ≤ distSet (dist n) l S_G)) :
    let μ : ∀ n, Measure (Fin (N n) → SU2) :=
      fun n => tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)
    let E : ℕ → Obs → ℝ := fun n i => ∫ U, obs n i U ∂(μ n)
    0 < su2TempWindowMass β ∧
    ∃ (φ : ℕ → ℕ) (D : InfiniteVolumeOSData Obs),
      StrictMono φ ∧
      D.one = one ∧ D.pair = pair ∧ D.θ = θ ∧
      (∀ i, Tendsto (fun k => E (φ k) i) atTop (𝓝 (D.E_inf i))) ∧
      ‖infVolVac D‖ = 1 ∧
      ‖infVolTransfer D‖ ≤ 1 ∧
      (∀ ψ φ' : InfVolOSHilbert D, ⟪infVolTransfer D ψ, φ'⟫ = ⟪ψ, infVolTransfer D φ'⟫) ∧
      (∀ ψ : InfVolOSHilbert D, 0 ≤ ⟪ψ, infVolTransfer D ψ⟫) ∧
      infVolTransfer D (infVolVac D) = infVolVac D ∧
      (∀ s t : ℕ, (infVolTransfer D) ^ (s + t) = (infVolTransfer D) ^ s * (infVolTransfer D) ^ t) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        ‖infVolTransfer D ψ‖ ≤ Real.exp (-su2TempWindowMass β) * ‖ψ‖) ∧
      (∀ (t : ℕ), ∀ ψ ∈ vacOrtho (infVolVac D),
        ‖((infVolTransfer D) ^ t) ψ‖ ≤ Real.exp (-su2TempWindowMass β * (t : ℝ)) * ‖ψ‖) ∧
      (∀ ψ ∈ vacOrtho (infVolVac D),
        (1 - Real.exp (-su2TempWindowMass β)) * ‖ψ‖ ^ 2 ≤
          ⟪ψ, (ContinuousLinearMap.id ℝ (InfVolOSHilbert D) - infVolTransfer D) ψ⟫) ∧
      (∀ (t : ℕ) (ψ φ' : InfVolOSHilbert D),
        |⟪ψ, ((infVolTransfer D) ^ t) φ'⟫ - ⟪infVolVac D, ψ⟫ * ⟪infVolVac D, φ'⟫| ≤
          Real.exp (-su2TempWindowMass β * (t : ℝ)) *
            ‖vacSubtract (infVolVac D) ψ‖ * ‖vacSubtract (infVolVac D) φ'‖) ∧
      (∀ ψ : InfVolOSHilbert D,
        infVolTransfer D ψ = ψ → ψ = ⟪infVolVac D, ψ⟫ • infVolVac D) := by
  intro μ E
  have hprob : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => isProbabilityMeasure_tempWilsonMeasure (prodHaar (Fin (N n))) β (C n)
  have hint : ∀ n i, Integrable (obs n i) (μ n) := fun n i => by
    haveI := hprob n
    exact Integrable.of_bound (hobs_meas n i).aestronglyMeasurable 1
      (Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hobs_bdd n i U)
  have hE_bdd : ∀ n i, |E n i| ≤ 1 := fun n i => by
    haveI := hprob n
    dsimp [E]
    calc
      |∫ U, obs n i U ∂(μ n)| ≤ ∫ U, |obs n i U| ∂(μ n) := abs_integral_le_integral_abs
      _ ≤ ∫ _U, (1 : ℝ) ∂(μ n) := integral_mono (hint n i).abs (integrable_const 1) (hobs_bdd n i)
      _ = 1 := by simp
  have hE_norm : ∀ᶠ n in atTop, E n (pair one one) = 1 :=
    hobs_norm.mono fun n hn => by haveI := hprob n; dsimp [E]; simp [hn]
  have hE_symm : ∀ n i j, E n (pair i j) = E n (pair j i) := fun n i j =>
    integral_congr_ae (Eventually.of_forall fun U => hobs_symm n i j U)
  have hβ_abs_lt : 7 * |β| < 1 := by rwa [abs_of_pos hβ_pos]
  have hm_pos : 0 < su2TempWindowMass β := su2TempWindowMass_pos hβ_pos.ne' hβ_abs_lt
  have h1pt_shift := eventually_expect_pair_one_shift_temp one pair θ hθ0 hθadd hθ1_one E hOS_shift_symm
  have hE_clust : ∀ (i j : Obs) (t : ℕ), ∀ᶠ n in atTop,
      |E n (pair i (θ t j)) - E n (pair one i) * E n (pair one j)| ≤
        Osc i * Real.exp (-su2TempWindowMass β * (t : ℝ)) := by
    intro i j t
    filter_upwards [hobs_sep i j t, h1pt_shift t j] with n hn_sep hn_1pt
    rcases hn_sep with ⟨hprod_eq, osc, S_G, hOsc, hsum_le, hG_supp, hsep⟩
    haveI := hprob n
    rw [← hn_1pt]
    have hcov_id :
        E n (pair i (θ t j)) - E n (pair one i) * E n (pair one (θ t j)) =
          cov (μ n) (obs n (pair one i)) (obs n (pair one (θ t j))) := by
      have hFG_int : Integrable (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) (μ n) := by
        have hrew : (fun U => obs n (pair one i) U * obs n (pair one (θ t j)) U) =
            obs n (pair i (θ t j)) := funext fun U => (hprod_eq U).symm
        rw [hrew]; exact hint n (pair i (θ t j))
      rw [cov_eq_expect_mul_sub (μ n) hFG_int (hint n (pair one (θ t j)))]
      dsimp [E, expect]
      simp_rw [hprod_eq]
    rw [hcov_id]
    have hdec := (wilson_4d_su2_temporal_gauge_covariance_exp_decay
      (dist n) (hdist_self n) (hdist_tri n) hβ_pos.ne' hβ_abs_lt (C n)
      (hsimple n) (hsp n) (htm n) (hdistinct n) (hsp_range n) (htm_range n)
      (hobs_meas n (pair one i)) (hobs_meas n (pair one (θ t j)))
      hOsc (hobs_bdd n (pair one (θ t j))) hG_supp hsep).2
    rw [one_mul] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le)
  obtain ⟨φ, E_inf, hφ_mono, hEinf_bdd, hConv⟩ :=
    extract_continuum_schwinger_subsequence E (fun _ => (1 : ℝ)) hE_bdd
  obtain ⟨hSymm_inf, hRP_inf⟩ :=
    continuum_limit_preserves_os_reflection_positivity pair hConv hE_symm hOS_rp
  have hNorm_inf : E_inf (pair one one) = 1 := by
    have hev : ∀ᶠ k in atTop, E (φ k) (pair one one) = 1 :=
      hφ_mono.tendsto_atTop.eventually hE_norm
    exact tendsto_nhds_unique (hConv (pair one one))
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hShiftSymm_inf : ∀ i j, E_inf (pair (θ 1 i) j) = E_inf (pair i (θ 1 j)) := by
    intro i j
    have hev : ∀ᶠ k in atTop, E (φ k) (pair (θ 1 i) j) = E (φ k) (pair i (θ 1 j)) :=
      hφ_mono.tendsto_atTop.eventually (hOS_shift_symm i j)
    exact tendsto_nhds_unique (hConv (pair (θ 1 i) j))
      ((hConv (pair i (θ 1 j))).congr' (hev.mono fun _ h => h.symm))
  have hLinkRP_inf : ∀ (s : Finset Obs) (c : Obs → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i (θ 1 j)) := by
    intro s c
    have hlim :
        Tendsto (fun k => ∑ i ∈ s, ∑ j ∈ s, c i * c j * E (φ k) (pair i (θ 1 j)))
          atTop (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * c j * E_inf (pair i (θ 1 j)))) := by
      refine tendsto_finsetSum s fun i _ => ?_
      refine tendsto_finsetSum s fun j _ => ?_
      exact (hConv (pair i (θ 1 j))).const_mul (c i * c j)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k => hOS_link_rp (φ k) s c)
  have hClust_inf : ∀ (i j : Obs) (t : ℕ),
      |E_inf (pair i (θ t j)) - E_inf (pair one i) * E_inf (pair one j)| ≤
        Osc i * Real.exp (-su2TempWindowMass β * (t : ℝ)) := by
    intro i j t
    have hlim :
        Tendsto (fun k => |E (φ k) (pair i (θ t j)) - E (φ k) (pair one i) * E (φ k) (pair one j)|)
          atTop (𝓝 |E_inf (pair i (θ t j)) - E_inf (pair one i) * E_inf (pair one j)|) :=
      ((hConv (pair i (θ t j))).sub ((hConv (pair one i)).mul (hConv (pair one j)))).abs
    exact le_of_tendsto hlim (hφ_mono.tendsto_atTop.eventually (hE_clust i j t))
  let D : InfiniteVolumeOSData Obs :=
    { one := one
      pair := pair
      θ := θ
      E_inf := E_inf
      θ_zero := hθ0
      θ_add := hθadd
      θ_one_fix := hθ1_one
      E_bdd := hEinf_bdd
      E_norm := hNorm_inf
      E_symm := hSymm_inf
      E_rp := hRP_inf
      E_shift_symm := hShiftSymm_inf }
  have hGap := infVol_uniform_mass_gap_on_vacOrtho D (C := fun i _ => Osc i) hClust_inf
  refine ⟨hm_pos, φ, D, hφ_mono, rfl, rfl, rfl, hConv,
    infVolVac_norm D,
    infVolTransfer_opNorm_le_one D,
    infVolTransfer_selfAdjoint D,
    infVolTransfer_pos D hLinkRP_inf,
    infVolTransfer_fix_vac D,
    infVolTransfer_semigroup_add D,
    hGap,
    fun t ψ hψ => infVol_uniform_pow_decay_on_vacOrtho D (C := fun i _ => Osc i) hClust_inf t hψ,
    fun ψ hψ => infVol_dirichlet_spectral_gap D (C := fun i _ => Osc i) hClust_inf hψ,
    fun t ψ φ' => ?_,
    fun ψ hfix => infVol_vacuum_unique D hm_pos (C := fun i _ => Osc i) hClust_inf hfix⟩
  rw [← connected_correlator_eq (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) t ψ φ']
  exact connected_correlator_exp_decay hm_pos (infVolVac_norm D) (infVolTransfer_selfAdjoint D)
    (infVolTransfer_fix_vac D) hGap t ψ φ'

end TemporalWindowOSMassGap

end

-- ============================================================================
-- Kernel Axiom Audits (Standard Lean Axioms Only)
-- ============================================================================

#print axioms tempGauge_timeLink_eq_one
#print axioms halfTr_plaqHolonomy_tempGauge_eq
#print axioms wilsonAction_tempGauge_eq
#print axioms wilsonZ_full4D_eq_temporalGauge
#print axioms wilsonExpect_full4D_eq_temporalGauge
#print axioms sum_sharedTempPairs_card_eq_incident
#print axioms sum_sharedTempPlaqCount_le_fourteen
#print axioms slab4DTempComplex_sum_shared_le_fourteen
#print axioms tempCondExpect_eq_su2TiltedExpect
#print axioms tempCondExpect_su2Haar_single_neighbor_bound
#print axioms su2TempDobrushin_4d_row_sum_le
#print axioms hasSiteOsc_tempHeatBathOp_su2TempDobrushin
#print axioms wilson_4d_su2_temporal_gauge_covariance_exp_decay
#print axioms wilson_4d_slab_full_gauge_invariant_covariance_exp_decay
#print axioms su2_temporal_gauge_4d_window_os_mass_gap_and_unique_vacuum
#print axioms one_ninth_lt_one_seventh
#print axioms su2DoubledWindowMass_lt_su2TempWindowMass
#print axioms su2TempWindowMass_pos_on_new_interval
#print axioms beta_one_eighth_strictly_new_point

end MathIR.YM.SU2TemporalGaugeDobrushinMassGapWindow
