import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import YM.Wilson.Symmetry
import NovemberBridge.WilsonLawCorrespondence
import MathIR.YM.SU2TwoSliceMarkedZeroSepEndpointBridge

/-!
# Exact Marked-Transfer & Integrated Polyakov-Seam Trace Bridge for November's 4D `SU(2)` Wilson Law

This module composes `NovemberBridge.WilsonLawCorrespondence` with MLX2's canonical finite-volume
4D periodic `SU(2)` Wilson marked-transfer and integrated Polyakov-seam trace theorems
(`MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward`, `MathIR.YM.SU2PhysicalTransferOperatorTrace`,
`MathIR.YM.SU2PhysicalTransferEigenbasis`, `MathIR.YM.SU2MarkedSliceMulPeriodicTrace`,
`MathIR.YM.SU2TwoSliceMarkedPeriodicTrace`, and `MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint`)
on the **same literal isotropic 4D torus** `(ZMod l)^4 ≃ (Fin l)^4` (`3 ≤ l.val`, and `4 ≤ l.val`
for two-slice `d = 1` marks), with **zero phase, spectral-gap, simplicity, or seam-free premises**:

1. **Section 1 — Explicit Torus Geometry, Legal Slice Indices, Positive Directions, & Cyclic Ordering:**
   - Identifies the temporal axis `μ = 0` and positive spatial axes `d.succ ∈ {1, 2, 3}` on
     `CanonicalSU2Wilson.Site l.val` and `YM.Lattice.Site l`.
   - Defines `siteSplitEquiv l : Site l.val ≃ Fin l.val × (spatialTorus3D l.val).Site`,
     `linkSplitEquiv l`, `plaqSplitEquiv l`, and the exact product-Haar-preserving measurable
     equivalence
     `torusSplitEquiv l : GaugeConfig l.val ≃ᵐ (Fin l.val → SpatialConfig S) × PeriodicTemporalConfig S l.val`
     for `S := spatialTorus3D l.val`.
   - Proves exact pointwise action equality
     `wilsonAction l.val hl β W = β * full4DPeriodicWilsonAction S l.val (torusSplitEquiv l W).1 (torusSplitEquiv l W).2`,
     exact partition-function equality
     `wilsonZ l.val hl β = full4DPeriodicWilsonPartition S β l.val`,
     and the exact master integral pullback `wilsonLaw_integral_eq_full4DPeriodic_div_partition`.
   - Defines the spatial-slice restriction `novSliceCfg l t U` and temporal-link slice
     `novTemporalSliceCfg l t U` directly on November's `YM.Wilson.Config NovSUtwo l`, with
     explicit cyclic-ordered separation `Δt = t₂.val - t₁.val` (`1 ≤ Δt ≤ l.val - 1`) and
     wrap-around `l.val - Δt`.

2. **Section 2 — Gauge-Invariant Bounded Slice Marks & Pullback onto `YM.Wilson.law` / `YangMills.wilsonLaw`:**
   - Defines `novSliceMark l t f U := f (novSliceCfg l t U)` for single-slice bounded measurable
     marks `f : BoundedMeasurableObs (SpatialConfig S)` and
     `novTwoSliceMark l t F U := F.toFun (novSliceCfg l t U) (novTemporalSliceCfg l t U) (novSliceCfg l (t + 1) U)`
     for two-slice (`d = 1`) bounded measurable marks `F : BoundedTwoSliceMark S`.
   - Proves exact 4D gauge equivariance under November's `YM.Lattice.gauge`, exact 4D gauge
     invariance (`YM.Lattice.GaugeInvariant`), exact time-translation equivariance under
     `YM.Lattice.translate`, and exact measurability / boundedness / integrability on
     `YM.Wilson.law NovSUtwo l β`.

3. **Section 3 — Exact Composition with Canonical MLX2 Marked-Transfer & Integrated Polyakov-Seam Trace Theorems:**
   - **Partition trace (`L ≥ 3`, all `β : ℝ`):** proves `wilsonZ_eq_physTrace` and
     `novPartition_eq_exp_mul_physTrace`, exposing the integrated Polyakov seam / gauge-invariant
     projection `gaugeProjL2 S` (`P_phys`) and transfer power `(transferOpL2 S β) ^ l.val` (`T^L`).
   - **Single-slice 2-point marked-transfer trace ratios (`L ≥ 3`, arbitrary cyclic-ordered `t₁ < t₂`):**
     proves exact seam-gauge cyclic kernel ratio (`all β`), exact physical eigenbasis & `P_phys`
     trace-ratio (`0 ≤ β`), and exact normalized `perNum / Z_th` ratio directly for BOTH
     `YM.Wilson.law NovSUtwo l β` and `YangMills.wilsonLaw g l β g.core.probHaar` (via
     `YangMills.law_eq`), plus the exact zero-separation (`t₁ = t₂`) endpoint identity with
     nonnegative `ker(T)` Parseval remainder.
   - **Two-slice (`d = 1`, one temporal step) marked-transfer trace ratios (`L ≥ 4`, `0 ≤ β`):**
     proves the exact reflected-adjoint `(θ F, F)` marked-transfer `perNum / Z_th` identity at
     every legal separation `1 ≤ t`, `t + 2 < l.val` (`R = l.val - 2 ≥ 2`) and at zero separation
     `t = 0` (with exact nonnegative `ker(T)` Parseval remainder), directly for BOTH
     `YM.Wilson.law NovSUtwo l β` and `YangMills.wilsonLaw`, plus the concrete bare temporal
     plaquette instantiation (`bareTemporalPlaquetteMark`, `F.bound = 1`).

4. **Section 4 — Explicit Reflected-Mark & Geometry Scope Report (Kernel-Checked Lemmas + Honest Boundaries):**
   - Records kernel-checked consistency and reflection-reversal lemmas (`novSliceMark_const_twoPoint`,
     `novTwoSliceMark_reversed_eq_reflect`), and documents the exact remaining geometric/operator
     gaps for later `Family.O` multi-slice (`d ≥ 2`) and multi-point (`k ≥ 3`) wiring.

`what_it_does_not_establish`:
  - **Covered:**
    - Single-slice (`d = 0`) bounded measurable gauge-invariant marks at any cyclic-ordered pair
      `0 ≤ t₁ < t₂ < L` and at zero separation `t₁ = t₂`, for all `L ≥ 3`, with explicit
      integrated Polyakov seam / `P_phys` projection.
    - Two-slice (`d = 1`, one temporal step) bounded measurable gauge-invariant marks (including
      bare temporal plaquettes) in the reflected adjoint order `(θ F, F)` at legal separation
      `1 ≤ t`, `t + 2 < L` and at zero separation `t = 0`, for all `L ≥ 4`, with explicit
      integrated Polyakov seam / `P_phys` projection.
  - **Not yet covered (remaining for later `Family.O` marked-transfer wiring):**
    - Multi-slice (`d ≥ 2`) slab marks (general `Family.O` local words supported on `d + 1`
      consecutive time slices or temporal Wilson loops of height `d ≥ 2`).
    - Multi-point (`k ≥ 3` distinct cyclic-ordered slices) marked-transfer trace-ratio identities.
    - Half-integer / bond-plane vs site-plane time-reflection conventions for arbitrary `Family.O`
      slabs, and positive-time slab insertions crossing the Polyakov seam (`t + 2 ≥ L`).
    - Cutoff-uniform (`a → 0`) mark-norm bounds for renormalized source words, volume-uniform
      weak-coupling spectral gap, or continuum limit (`scope: "exploratory_research"`).
  - Uses ZERO phase, spectral-gap, simplicity, or seam-free assumptions anywhere in this file.
-/

set_option maxHeartbeats 800000
set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set
open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint
open MathIR.YM

-- ============================================================================
-- Section 1: Explicit Torus Geometry, Legal Slice Indices, Positive Directions,
--            Cyclic Ordering, & Exact `GaugeConfig ↔ (Spatial, Temporal)` Split
-- ============================================================================

/-- Abbrev for the 3D spatial torus `T³_L` associated with a side length `l : ℕ+`. -/
abbrev NovSpatialTorus (l : ℕ+) : SpatialSlice :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  spatialTorus3D l.val

/-- The canonical temporal axis on the 4D isotropic torus is `μ = 0`. -/
def timeAxis : Fin 4 := 0

/-- The three positive spatial axes on the 4D isotropic torus are `d.succ ∈ {1, 2, 3}`. -/
def spatialAxis (d : Fin 3) : Fin 4 := d.succ

/-- Legal temporal slice coordinate extracted from a November 4D torus site. -/
def novTimeCoord (l : ℕ+) (x : YM.Lattice.Site l) : Fin l.val :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  (ZMod.finEquiv l.val).symm (x timeAxis)

/-- 3D spatial site coordinate extracted from a November 4D torus site. -/
def novSpatialSite (l : ℕ+) (x : YM.Lattice.Site l) : (NovSpatialTorus l).Site :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  ((ZMod.finEquiv l.val).symm (x 1),
   (ZMod.finEquiv l.val).symm (x 2),
   (ZMod.finEquiv l.val).symm (x 3))

/-- Split an MLX2 4D torus site `Fin 4 → Fin l.val` into `(time, space)`. -/
def siteSplitEquiv (l : ℕ+) :
    MathIR.YM.CanonicalSU2Wilson.Site l.val ≃ Fin l.val × (NovSpatialTorus l).Site where
  toFun x := (x 0, (x 1, x 2, x 3))
  invFun p μ :=
    match μ with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2.1
    | ⟨2, _⟩ => p.2.2.1
    | ⟨3, _⟩ => p.2.2.2
  left_inv x := by
    funext μ
    fin_cases μ <;> rfl
  right_inv p := by
    rcases p with ⟨t, ⟨x, y, z⟩⟩
    rfl

@[simp] theorem siteSplitEquiv_siteEquiv (l : ℕ+) (x : YM.Lattice.Site l) :
    siteSplitEquiv l (siteEquiv l x) = (novTimeCoord l x, novSpatialSite l x) := rfl

private lemma fin_add_one_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) (a : Fin L) :
    (⟨(a.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a + 1 := by
  ext
  have h1 : (1 : Fin L).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]

/-- Temporal forward shift (`μ = 0`) increments the `Fin l.val` time coordinate by `+ 1`
and fixes the 3D spatial coordinate. -/
theorem siteSplitEquiv_shiftSite_time (l : ℕ+) (hl : 3 ≤ l.val)
    (x : MathIR.YM.CanonicalSU2Wilson.Site l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    siteSplitEquiv l (shiftSite l.val hl x timeAxis) =
      ((siteSplitEquiv l x).1 + 1, (siteSplitEquiv l x).2) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply Prod.ext
  · change (⟨((x 0).val + 1) % l.val, _⟩ : Fin l.val) = x 0 + 1
    exact fin_add_one_eq hl (x 0)
  · rfl

/-- Positive spatial forward shift (`μ = d.succ`) fixes the time coordinate and moves
the 3D spatial site along `(spatialTorus3D l.val).dst`. -/
theorem siteSplitEquiv_shiftSite_spatial (l : ℕ+) (hl : 3 ≤ l.val)
    (x : MathIR.YM.CanonicalSU2Wilson.Site l.val) (d : Fin 3) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    siteSplitEquiv l (shiftSite l.val hl x (spatialAxis d)) =
      ((siteSplitEquiv l x).1, (NovSpatialTorus l).dst ((siteSplitEquiv l x).2, d)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  fin_cases d
  · refine Prod.ext rfl (Prod.ext (fin_add_one_eq hl (x 1)) (Prod.ext rfl rfl))
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext (fin_add_one_eq hl (x 2)) rfl))
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (fin_add_one_eq hl (x 3))))

/-- Split 4D torus links into spatial links `(time, (space, d))` and temporal links `(time, space)`. -/
def linkSplitEquiv (l : ℕ+) :
    MathIR.YM.CanonicalSU2Wilson.Link l.val ≃
      (Fin l.val × (NovSpatialTorus l).Edge) ⊕ (Fin l.val × (NovSpatialTorus l).Site) where
  toFun e :=
    let ts := siteSplitEquiv l e.1
    match e.2 with
    | ⟨0, _⟩ => Sum.inr (ts.1, ts.2)
    | ⟨1, _⟩ => Sum.inl (ts.1, (ts.2, 0))
    | ⟨2, _⟩ => Sum.inl (ts.1, (ts.2, 1))
    | ⟨3, _⟩ => Sum.inl (ts.1, (ts.2, 2))
  invFun
    | Sum.inl (t, (s, d)) => ((siteSplitEquiv l).symm (t, s), spatialAxis d)
    | Sum.inr (t, s) => ((siteSplitEquiv l).symm (t, s), timeAxis)
  left_inv e := by
    rcases e with ⟨x, μ⟩
    fin_cases μ <;> exact Prod.ext ((siteSplitEquiv l).left_inv x) rfl
  right_inv q := by
    rcases q with ⟨t, ⟨s, d⟩⟩ | ⟨t, s⟩
    · fin_cases d <;> simp [spatialAxis, siteSplitEquiv]
    · simp [timeAxis, siteSplitEquiv]

private def piCurryMeasurableEquiv (A B X : Type*) [MeasurableSpace X] :
    (A × B → X) ≃ᵐ (A → B → X) where
  toEquiv := Equiv.curry A B X
  measurable_toFun :=
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => measurable_pi_apply (a, b)
  measurable_invFun :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma measurePreserving_piCurry {A B X : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (piCurryMeasurableEquiv A B X)
      (Measure.pi fun _ : A × B => μ)
      (Measure.pi fun _ : A => Measure.pi fun _ : B => μ) := by
  have hsymm : MeasurePreserving (piCurryMeasurableEquiv A B X).symm
      (Measure.pi fun _ : A => Measure.pi fun _ : B => μ)
      (Measure.pi fun _ : A × B => μ) := by
    refine ⟨(piCurryMeasurableEquiv A B X).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (piCurryMeasurableEquiv A B X).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre :
        (piCurryMeasurableEquiv A B X).symm ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun a : A => Set.univ.pi fun b : B => s (a, b) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi, piCurryMeasurableEquiv]
      constructor
      · intro h a b; exact h (a, b)
      · intro h p; exact h p.1 p.2
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : A × B => μ (s p))).symm
  exact hsymm.symm (piCurryMeasurableEquiv A B X).symm

/-- Exact measurable equivalence between MLX2's 4D `GaugeConfig l.val` and the `(spatial, temporal)`
split configuration space `(Fin l.val → SpatialConfig S) × PeriodicTemporalConfig S l.val`. -/
def torusSplitEquiv (l : ℕ+) :
    MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val ≃ᵐ
      (Fin l.val → SpatialConfig (NovSpatialTorus l)) ×
        PeriodicTemporalConfig (NovSpatialTorus l) l.val :=
  ((MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) (linkSplitEquiv l)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2Mat))).trans
    ((piCurryMeasurableEquiv (Fin l.val) (NovSpatialTorus l).Edge SU2Mat).prodCongr
      (piCurryMeasurableEquiv (Fin l.val) (NovSpatialTorus l).Site SU2Mat))

theorem torusSplitEquiv_fst_apply (l : ℕ+)
    (W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val)
    (t : Fin l.val) (e : (NovSpatialTorus l).Edge) :
    (torusSplitEquiv l W).1 t e = W ((siteSplitEquiv l).symm (t, e.1), spatialAxis e.2) := by
  rcases e with ⟨s, d⟩
  change Equiv.piCongrLeft (fun _ => SU2Mat) (linkSplitEquiv l) W (Sum.inl (t, (s, d))) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem torusSplitEquiv_snd_apply (l : ℕ+)
    (W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    (torusSplitEquiv l W).2 t s = W ((siteSplitEquiv l).symm (t, s), timeAxis) := by
  change Equiv.piCongrLeft (fun _ => SU2Mat) (linkSplitEquiv l) W (Sum.inr (t, s)) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- `torusSplitEquiv l` transports MLX2's `prodHaar l.val` identically to `full4DPeriodicHaar`. -/
theorem measurePreserving_torusSplitEquiv (l : ℕ+) :
    MeasurePreserving (torusSplitEquiv l)
      (MathIR.YM.CanonicalSU2Wilson.prodHaar l.val)
      (full4DPeriodicHaar (NovSpatialTorus l) l.val) := by
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) (linkSplitEquiv l))
        (MathIR.YM.CanonicalSU2Wilson.prodHaar l.val)
        (Measure.pi fun _ => su2Haar) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => su2Haar) (linkSplitEquiv l)
  have h2 :
      MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => SU2Mat))
        (Measure.pi fun _ => su2Haar)
        ((Measure.pi fun _ : Fin l.val × (NovSpatialTorus l).Edge => su2Haar).prod
          (Measure.pi fun _ : Fin l.val × (NovSpatialTorus l).Site => su2Haar)) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => su2Haar)
  have h3a :
      MeasurePreserving
        (piCurryMeasurableEquiv (Fin l.val) (NovSpatialTorus l).Edge SU2Mat)
        (Measure.pi fun _ : Fin l.val × (NovSpatialTorus l).Edge => su2Haar)
        (periodicSliceHaar (NovSpatialTorus l) l.val) :=
    measurePreserving_piCurry su2Haar
  have h3b :
      MeasurePreserving
        (piCurryMeasurableEquiv (Fin l.val) (NovSpatialTorus l).Site SU2Mat)
        (Measure.pi fun _ : Fin l.val × (NovSpatialTorus l).Site => su2Haar)
        (periodicTemporalHaar (NovSpatialTorus l) l.val) :=
    measurePreserving_piCurry su2Haar
  exact (h3a.prod h3b).comp (h2.comp h1)

/-- Split the `6 * L⁴` oriented 4D plaquettes into `3 * L⁴` spatial plaquettes `(t, p)` and
`3 * L⁴` temporal plaquettes `(t, e)`. -/
def plaqSplitEquiv (l : ℕ+) :
    MathIR.YM.CanonicalSU2Wilson.Plaq l.val ≃
      (Fin l.val × (NovSpatialTorus l).Plaq) ⊕ (Fin l.val × (NovSpatialTorus l).Edge) where
  toFun p :=
    let ts := siteSplitEquiv l p.1
    match p.2.1.1.val, p.2.1.2.val with
    | 0, 1 => Sum.inr (ts.1, (ts.2, 0))
    | 0, 2 => Sum.inr (ts.1, (ts.2, 1))
    | 0, 3 => Sum.inr (ts.1, (ts.2, 2))
    | 1, 2 => Sum.inl (ts.1, (ts.2, 0))
    | 2, 3 => Sum.inl (ts.1, (ts.2, 1))
    | 1, 3 => Sum.inl (ts.1, (ts.2, 2))
    | _, _ => Sum.inl (ts.1, (ts.2, 0))
  invFun
    | Sum.inl (t, (s, ⟨0, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(1, 2), by decide⟩)
    | Sum.inl (t, (s, ⟨1, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(2, 3), by decide⟩)
    | Sum.inl (t, (s, ⟨2, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(1, 3), by decide⟩)
    | Sum.inr (t, (s, ⟨0, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(0, 1), by decide⟩)
    | Sum.inr (t, (s, ⟨1, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(0, 2), by decide⟩)
    | Sum.inr (t, (s, ⟨2, _⟩)) => ((siteSplitEquiv l).symm (t, s), ⟨(0, 3), by decide⟩)
  left_inv p := by
    rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    fin_cases μ <;> fin_cases ν
    all_goals first
      | exact absurd hμν (by decide)
      | exact Prod.ext ((siteSplitEquiv l).left_inv x) rfl
  right_inv q := by
    rcases q with ⟨t, ⟨s, d⟩⟩ | ⟨t, ⟨s, d⟩⟩ <;> fin_cases d <;> simp [siteSplitEquiv]

lemma spatial_plaq_halfReTr_eq (l : ℕ+) (hl : 3 ≤ l.val)
    (W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val)
    (t : Fin l.val) (p : (NovSpatialTorus l).Plaq) :
    halfReTr
        (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl W
          ((plaqSplitEquiv l).symm (Sum.inl (t, p)))) =
      halfReTr
        (MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy (NovSpatialTorus l)
          ((torusSplitEquiv l W).1 t) p) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rcases p with ⟨⟨x, y, z⟩, d⟩
  have hs1 : shiftSite l.val hl ((siteSplitEquiv l).symm (t, (x, y, z))) 1 =
      (siteSplitEquiv l).symm (t, (x + 1, y, z)) := by
    apply (siteSplitEquiv l).injective
    have h := siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, (x, y, z))) 0
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hs2 : shiftSite l.val hl ((siteSplitEquiv l).symm (t, (x, y, z))) 2 =
      (siteSplitEquiv l).symm (t, (x, y + 1, z)) := by
    apply (siteSplitEquiv l).injective
    have h := siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, (x, y, z))) 1
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hs3 : shiftSite l.val hl ((siteSplitEquiv l).symm (t, (x, y, z))) 3 =
      (siteSplitEquiv l).symm (t, (x, y, z + 1)) := by
    apply (siteSplitEquiv l).injective
    have h := siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, (x, y, z))) 2
    rw [Equiv.apply_symm_apply] at h
    exact h
  fin_cases d <;> dsimp only
  · -- xy plane `(1, 2)` — exact orientation match
    unfold MathIR.YM.CanonicalSU2Wilson.plaqHolonomy
      MathIR.YM.CanonicalSU2Wilson.plaqLink1 MathIR.YM.CanonicalSU2Wilson.plaqLink2
      MathIR.YM.CanonicalSU2Wilson.plaqLink3 MathIR.YM.CanonicalSU2Wilson.plaqLink4
      MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy
    simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply]
    rw [hs1, hs2]
    rfl
  · -- yz plane `(2, 3)` — exact orientation match
    unfold MathIR.YM.CanonicalSU2Wilson.plaqHolonomy
      MathIR.YM.CanonicalSU2Wilson.plaqLink1 MathIR.YM.CanonicalSU2Wilson.plaqLink2
      MathIR.YM.CanonicalSU2Wilson.plaqLink3 MathIR.YM.CanonicalSU2Wilson.plaqLink4
      MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy
    simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply]
    rw [hs2, hs3]
    rfl
  · -- zx plane `(3, 1)` vs `(1, 3)` — exact reversed orientation, invariant under `halfReTr_inv`
    rw [← halfReTr_plaqHolonomy_rev l.val hl W ((plaqSplitEquiv l).symm (Sum.inl (t, ((x, y, z), ⟨2, by decide⟩))))]
    unfold MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy
    simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply]
    rw [hs1, hs3]
    rfl

lemma temporal_plaq_halfReTr_eq (l : ℕ+) (hl : 3 ≤ l.val)
    (W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val)
    (t : Fin l.val) (e : (NovSpatialTorus l).Edge) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    halfReTr
        (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl W
          ((plaqSplitEquiv l).symm (Sum.inr (t, e)))) =
      halfReTr
        (temporalPlaqHolonomy (NovSpatialTorus l) l.val
          (torusSplitEquiv l W).1 (torusSplitEquiv l W).2 t e) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rcases e with ⟨s, d⟩
  have hst : shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) timeAxis =
      (siteSplitEquiv l).symm (t + 1, s) := by
    apply (siteSplitEquiv l).injective
    have h := siteSplitEquiv_shiftSite_time l hl ((siteSplitEquiv l).symm (t, s))
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hsd : shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) (spatialAxis d) =
      (siteSplitEquiv l).symm (t, (NovSpatialTorus l).dst (s, d)) := by
    apply (siteSplitEquiv l).injective
    have h := siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, s)) d
    rw [Equiv.apply_symm_apply] at h
    exact h
  rw [← halfReTr_plaqHolonomy_rev l.val hl W ((plaqSplitEquiv l).symm (Sum.inr (t, (s, d))))]
  unfold temporalPlaqHolonomy
  fin_cases d <;> dsimp only at hsd ⊢
  · simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply,
      torusSplitEquiv_snd_apply]
    change halfReTr (W ((siteSplitEquiv l).symm (t, s), spatialAxis ⟨0, by decide⟩) *
      W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) (spatialAxis ⟨0, by decide⟩), timeAxis) *
      (W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) timeAxis, spatialAxis ⟨0, by decide⟩))⁻¹ *
      (W ((siteSplitEquiv l).symm (t, s), timeAxis))⁻¹) = _
    rw [hst, hsd]; rfl
  · simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply,
      torusSplitEquiv_snd_apply]
    change halfReTr (W ((siteSplitEquiv l).symm (t, s), spatialAxis ⟨1, by decide⟩) *
      W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) (spatialAxis ⟨1, by decide⟩), timeAxis) *
      (W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) timeAxis, spatialAxis ⟨1, by decide⟩))⁻¹ *
      (W ((siteSplitEquiv l).symm (t, s), timeAxis))⁻¹) = _
    rw [hst, hsd]; rfl
  · simp only [plaqSplitEquiv, Equiv.coe_fn_symm_mk, torusSplitEquiv_fst_apply,
      torusSplitEquiv_snd_apply]
    change halfReTr (W ((siteSplitEquiv l).symm (t, s), spatialAxis ⟨2, by decide⟩) *
      W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) (spatialAxis ⟨2, by decide⟩), timeAxis) *
      (W (shiftSite l.val hl ((siteSplitEquiv l).symm (t, s)) timeAxis, spatialAxis ⟨2, by decide⟩))⁻¹ *
      (W ((siteSplitEquiv l).symm (t, s), timeAxis))⁻¹) = _
    rw [hst, hsd]; rfl

private lemma sum_equiv_sum_prod {α T P E : Type*} [Fintype α] [Fintype T] [Fintype P] [Fintype E]
    (e : (T × P) ⊕ (T × E) ≃ α) (f : α → ℝ) :
    ∑ a : α, f a = ∑ t : T, ((∑ p : P, f (e (Sum.inl (t, p)))) + ∑ q : E, f (e (Sum.inr (t, q)))) := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]

private lemma fintype_sum_congr_inst {α : Type*} (i₁ i₂ : Fintype α) (f g : α → ℝ)
    (h : ∀ x, f x = g x) :
    @Finset.sum α ℝ _ (@Finset.univ α i₁) f = @Finset.sum α ℝ _ (@Finset.univ α i₂) g := by
  cases Subsingleton.elim i₁ i₂
  exact Finset.sum_congr rfl fun x _ => h x

/-- **Exact 4D Action Identity (`CanonicalSU2Wilson` = `SU2PeriodicTemporalGaugeHaarPushforward`):**
on the literal isotropic 4D torus (`L ≥ 3`), MLX2's `wilsonAction` equals `β` times
`full4DPeriodicWilsonAction (spatialTorus3D L) L` under `torusSplitEquiv`. -/
theorem wilsonAction_eq_full4DPeriodicWilsonAction (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    MathIR.YM.CanonicalSU2Wilson.wilsonAction l.val hl β W =
      β * full4DPeriodicWilsonAction (NovSpatialTorus l) l.val
        (torusSplitEquiv l W).1 (torusSplitEquiv l W).2 := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  unfold MathIR.YM.CanonicalSU2Wilson.wilsonAction full4DPeriodicWilsonAction spatialWilsonAction
  congr 1
  calc
    _ = ∑ p : MathIR.YM.CanonicalSU2Wilson.Plaq l.val,
          halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl W p) :=
      fintype_sum_congr_inst _ _ _ _ fun _ => rfl
    _ = ∑ t : Fin l.val,
          ((∑ p : (NovSpatialTorus l).Plaq,
              halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl W
                ((plaqSplitEquiv l).symm (Sum.inl (t, p))))) +
           (∑ e : (NovSpatialTorus l).Edge,
              halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl W
                ((plaqSplitEquiv l).symm (Sum.inr (t, e)))))) :=
      @sum_equiv_sum_prod _ _ _ _ _ _
        (SpatialSlice.finPlaq (NovSpatialTorus l)) (SpatialSlice.finEdge (NovSpatialTorus l))
        (plaqSplitEquiv l).symm _
    _ = _ := by
      refine fintype_sum_congr_inst _ _ _ _ fun t => ?_
      exact congrArg₂ (· + ·)
        (fintype_sum_congr_inst _ _ _ _ fun p => spatial_plaq_halfReTr_eq l hl W t p)
        (fintype_sum_congr_inst _ _ _ _ fun e => temporal_plaq_halfReTr_eq l hl W t e)

/-- **Exact Partition Function Identity (`wilsonZ` = `full4DPeriodicWilsonPartition`):**
for every `l : ℕ+` with `3 ≤ l.val` and every real `β : ℝ`. -/
theorem wilsonZ_eq_full4DPeriodicWilsonPartition (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β =
      full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  unfold MathIR.YM.CanonicalSU2Wilson.wilsonZ MathIR.YM.CanonicalSU2Wilson.wilsonWeight
    full4DPeriodicWilsonPartition
  simp_rw [wilsonAction_eq_full4DPeriodicWilsonAction l hl β]
  exact (measurePreserving_torusSplitEquiv l).integral_comp'
    (fun p : (Fin l.val → SpatialConfig (NovSpatialTorus l)) ×
        PeriodicTemporalConfig (NovSpatialTorus l) l.val =>
      Real.exp (β * full4DPeriodicWilsonAction (NovSpatialTorus l) l.val p.1 p.2))

/-- **Master Pullback Identity (`YM.Wilson.law` → all-links `full4DPeriodicHaar` ratio):**
for EVERY observable `Φ` on `(Fin l.val → SpatialConfig S) × PeriodicTemporalConfig S l.val`,
its expectation under November's `YM.Wilson.law NovSUtwo l β` equals the exact Boltzmann-weighted
all-links integral divided by `full4DPeriodicWilsonPartition`. -/
theorem wilsonLaw_integral_eq_full4DPeriodic_div_partition (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (Φ : (Fin l.val → SpatialConfig (NovSpatialTorus l)) ×
        PeriodicTemporalConfig (NovSpatialTorus l) l.val → ℝ) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, Φ (torusSplitEquiv l (cfgEquiv l U)) ∂(YM.Wilson.law NovSUtwo l β) =
      (∫ p, Φ p * Real.exp (β * full4DPeriodicWilsonAction (NovSpatialTorus l) l.val p.1 p.2)
        ∂(full4DPeriodicHaar (NovSpatialTorus l) l.val)) /
      full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [← wilson_integral_eq l hl β (fun W => Φ (torusSplitEquiv l W))]
  unfold MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure
  have hmeas : Measurable (fun W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val =>
      ENNReal.ofReal (wilsonWeight l.val hl β W / wilsonZ l.val hl β)) :=
    (((continuous_wilsonWeight l.val hl β).div_const _).measurable).ennreal_ofReal
  have hfin : ∀ᵐ W ∂(prodHaar l.val),
      ENNReal.ofReal (wilsonWeight l.val hl β W / wilsonZ l.val hl β) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hfin]
  have hpt : ∀ W : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val,
      (ENNReal.ofReal (wilsonWeight l.val hl β W / wilsonZ l.val hl β)).toReal •
          Φ (torusSplitEquiv l W) =
        (Φ (torusSplitEquiv l W) *
          Real.exp (β * full4DPeriodicWilsonAction (NovSpatialTorus l) l.val
            (torusSplitEquiv l W).1 (torusSplitEquiv l W).2)) /
        full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val := by
    intro W
    have hnn : 0 ≤ wilsonWeight l.val hl β W / wilsonZ l.val hl β :=
      div_nonneg (wilsonWeight_pos l.val hl β W).le (wilsonZ_pos l.val hl β).le
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, wilsonZ_eq_full4DPeriodicWilsonPartition l hl β]
    unfold wilsonWeight
    rw [wilsonAction_eq_full4DPeriodicWilsonAction l hl β W]
    ring
  simp_rw [hpt]
  rw [integral_div]
  congr 1
  exact (measurePreserving_torusSplitEquiv l).integral_comp'
    (fun p : (Fin l.val → SpatialConfig (NovSpatialTorus l)) ×
        PeriodicTemporalConfig (NovSpatialTorus l) l.val =>
      Φ p * Real.exp (β * full4DPeriodicWilsonAction (NovSpatialTorus l) l.val p.1 p.2))

/-- Exact spatial-slice restriction map on November's 4D configuration space at legal slice `t`. -/
def novSliceCfg (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l) :
    SpatialConfig (NovSpatialTorus l) :=
  (torusSplitEquiv l (cfgEquiv l U)).1 t

/-- Exact temporal-link slice restriction map on November's 4D configuration space at legal slice `t`
(links from `(t, s)` to `(t + 1, s)`). -/
def novTemporalSliceCfg (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l) :
    GaugeGroup (NovSpatialTorus l) :=
  (torusSplitEquiv l (cfgEquiv l U)).2 t

/-- Lift a `(time, space)` pair `(t, s)` to November's 4D torus site `Fin 4 → ZMod l.val`. -/
def novSiteOfTimeSpace (l : ℕ+) (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    YM.Lattice.Site l :=
  (siteEquiv l).symm ((siteSplitEquiv l).symm (t, s))

theorem novSliceCfg_apply (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l)
    (e : (NovSpatialTorus l).Edge) :
    novSliceCfg l t U e =
      suTwoEquivSU2Mat (U (novSiteOfTimeSpace l t e.1, spatialAxis e.2)) := by
  unfold novSliceCfg novSiteOfTimeSpace
  rw [torusSplitEquiv_fst_apply, cfgEquiv_apply]
  rfl

theorem novTemporalSliceCfg_apply (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l)
    (s : (NovSpatialTorus l).Site) :
    novTemporalSliceCfg l t U s =
      suTwoEquivSU2Mat (U (novSiteOfTimeSpace l t s, timeAxis)) := by
  unfold novTemporalSliceCfg novSiteOfTimeSpace
  rw [torusSplitEquiv_snd_apply, cfgEquiv_apply]
  rfl

/-- Explicit cyclic-ordered step separation and wrap-around on `Fin l.val`:
for `0 ≤ t₁ < t₂ < l.val`, `Δt := t₂.val - t₁.val` satisfies `1 ≤ Δt ≤ l.val - 1`
and `Δt + (l.val - Δt) = l.val`. -/
theorem cyclic_separation_bounds {L : ℕ} {t₁ t₂ : Fin L} (h : t₁ < t₂) :
    1 ≤ t₂.val - t₁.val ∧ t₂.val - t₁.val ≤ L - 1 ∧
      (t₂.val - t₁.val) + (L - (t₂.val - t₁.val)) = L := by
  have hlt : t₁.val < t₂.val := h
  have h2 : t₂.val < L := t₂.isLt
  omega

-- ============================================================================
-- Section 2: Gauge-Invariant Bounded Slice Marks, Time Translation, & Pullback
-- ============================================================================

/-- Pullback of a single-slice bounded measurable observable `f` placed at legal time slice `t`
onto November's 4D configuration space `YM.Wilson.Config NovSUtwo l`. -/
def novSliceMark (l : ℕ+) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  f (novSliceCfg l t U)

/-- Pullback of a two-slice (`d = 1`, one temporal step) bounded measurable mark `F` placed on
step `t → t + 1` onto November's 4D configuration space `YM.Wilson.Config NovSUtwo l`. -/
def novTwoSliceMark (l : ℕ+) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  F.toFun (novSliceCfg l t U) (novTemporalSliceCfg l t U) (novSliceCfg l (t + 1) U)

/-- Restriction of a 4D November gauge transformation `g : YM.Lattice.Site l → NovSUtwo.El`
to time slice `t`, transported to `SU2Mat`. -/
def novSliceGauge (l : ℕ+) (t : Fin l.val) (g : YM.Lattice.Site l → NovSUtwo.El) :
    GaugeGroup (NovSpatialTorus l) :=
  fun s => suTwoEquivSU2Mat (g (novSiteOfTimeSpace l t s))

private lemma novSiteOfTimeSpace_add_spatial (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (d : Fin 3) :
    novSiteOfTimeSpace l t s + YM.Lattice.step (spatialAxis d) =
      novSiteOfTimeSpace l t ((NovSpatialTorus l).dst (s, d)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (siteEquiv l).injective
  rw [siteEquiv_add_step l hl]
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (siteSplitEquiv l).injective
  simpa using siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, s)) d

private lemma novSiteOfTimeSpace_add_time (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace l t s + YM.Lattice.step timeAxis =
      novSiteOfTimeSpace l (t + 1) s := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (siteEquiv l).injective
  rw [siteEquiv_add_step l hl]
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (siteSplitEquiv l).injective
  simpa using siteSplitEquiv_shiftSite_time l hl ((siteSplitEquiv l).symm (t, s))

/-- Exact 4D gauge equivariance of `novSliceCfg` under November's `YM.Lattice.gauge`. -/
theorem novSliceCfg_gauge (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (g : YM.Lattice.Site l → NovSUtwo.El) (U : YM.Wilson.Config NovSUtwo l) :
    novSliceCfg l t (YM.Lattice.gauge g U) =
      gaugeAct (NovSpatialTorus l) (novSliceGauge l t g) (novSliceCfg l t U) := by
  funext e
  rcases e with ⟨s, d⟩
  rw [novSliceCfg_apply]
  unfold YM.Lattice.gauge gaugeAct novSliceGauge
  simp only [map_mul, map_inv]
  rw [novSiteOfTimeSpace_add_spatial l hl t s d, ← novSliceCfg_apply l t U (s, d)]
  rfl

/-- Exact 4D gauge equivariance of `novTemporalSliceCfg` under November's `YM.Lattice.gauge`. -/
theorem novTemporalSliceCfg_gauge (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (g : YM.Lattice.Site l → NovSUtwo.El) (U : YM.Wilson.Config NovSUtwo l)
    (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTemporalSliceCfg l t (YM.Lattice.gauge g U) s =
      novSliceGauge l t g s * novTemporalSliceCfg l t U s * (novSliceGauge l (t + 1) g s)⁻¹ := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [novTemporalSliceCfg_apply]
  unfold YM.Lattice.gauge novSliceGauge
  simp only [map_mul, map_inv]
  rw [novSiteOfTimeSpace_add_time l hl t s, ← novTemporalSliceCfg_apply l t U s]

/-- **4D Gauge Invariance of `novSliceMark`:** if `f` is gauge-invariant on the 3D spatial slice,
then `novSliceMark l t f` is invariant under every 4D lattice gauge transformation in November. -/
theorem novSliceMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) :
    YM.Lattice.GaugeInvariant (novSliceMark l t f) := by
  intro g U
  unfold novSliceMark
  rw [novSliceCfg_gauge l hl t g U]
  exact hf (novSliceGauge l t g) (novSliceCfg l t U)

/-- **4D Gauge Invariance of `novTwoSliceMark`:** if `F` is a two-slice gauge-invariant mark,
then `novTwoSliceMark l t F` is invariant under every 4D lattice gauge transformation in November. -/
theorem novTwoSliceMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F) :
    YM.Lattice.GaugeInvariant (novTwoSliceMark l t F) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  intro g U
  unfold novTwoSliceMark
  rw [novSliceCfg_gauge l hl t g U, novSliceCfg_gauge l hl (t + 1) g U]
  have hv : novTemporalSliceCfg l t (YM.Lattice.gauge g U) =
      fun s => novSliceGauge l t g s * novTemporalSliceCfg l t U s *
        (novSliceGauge l (t + 1) g s)⁻¹ :=
    funext (novTemporalSliceCfg_gauge l hl t g U)
  rw [hv]
  exact hF (novSliceGauge l t g) (novSliceGauge l (t + 1) g)
    (novSliceCfg l t U) (novTemporalSliceCfg l t U) (novSliceCfg l (t + 1) U)

/-- Measurability of `novSliceCfg l t` on November's configuration space. -/
theorem measurable_novSliceCfg (l : ℕ+) (t : Fin l.val) :
    Measurable (novSliceCfg l t) :=
  (measurable_pi_apply t).comp (measurable_fst.comp ((torusSplitEquiv l).measurable.comp (cfgEquiv l).measurable))

/-- Measurability of `novTemporalSliceCfg l t` on November's configuration space. -/
theorem measurable_novTemporalSliceCfg (l : ℕ+) (t : Fin l.val) :
    Measurable (novTemporalSliceCfg l t) :=
  (measurable_pi_apply t).comp (measurable_snd.comp ((torusSplitEquiv l).measurable.comp (cfgEquiv l).measurable))

/-- Measurability of `novSliceMark l t f` on November's configuration space. -/
theorem measurable_novSliceMark (l : ℕ+) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l))) :
    Measurable (novSliceMark l t f) :=
  f.measurable'.comp (measurable_novSliceCfg l t)

/-- Measurability of `novTwoSliceMark l t F` on November's configuration space. -/
theorem measurable_novTwoSliceMark (l : ℕ+) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l)) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    Measurable (novTwoSliceMark l t F) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  exact F.measurable'.comp
    (((measurable_novSliceCfg l t).prodMk (measurable_novTemporalSliceCfg l t)).prodMk
      (measurable_novSliceCfg l (t + 1)))

/-- Integrability of `novSliceMark l t f` under November's `YM.Wilson.law NovSUtwo l β`. -/
theorem integrable_novSliceMark (l : ℕ+) (t : Fin l.val) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l))) :
    Integrable (novSliceMark l t f) (YM.Wilson.law NovSUtwo l β) := by
  obtain ⟨B, hB⟩ := f.bounded'
  refine Integrable.of_bound (measurable_novSliceMark l t f).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]
  exact hB (novSliceCfg l t U)

/-- Integrability of `novTwoSliceMark l t F` under November's `YM.Wilson.law NovSUtwo l β`. -/
theorem integrable_novTwoSliceMark (l : ℕ+) (t : Fin l.val) (β : ℝ)
    (F : BoundedTwoSliceMark (NovSpatialTorus l)) :
    Integrable (novTwoSliceMark l t F) (YM.Wilson.law NovSUtwo l β) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  refine Integrable.of_bound (measurable_novTwoSliceMark l t F).aestronglyMeasurable F.bound
    (Filter.Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs]
  exact F.abs_le _ _ _

/-- Pure temporal shift vector `(k, 0, 0, 0)` on November's 4D torus `YM.Lattice.Site l`. -/
def timeShiftSite (l : ℕ+) (k : Fin l.val) : YM.Lattice.Site l :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  fun μ => if μ = timeAxis then ZMod.finEquiv l.val k else 0

private lemma novSiteOfTimeSpace_add_timeShift (l : ℕ+) (t k : Fin l.val)
    (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace l t s + timeShiftSite l k = novSiteOfTimeSpace l (t + k) s := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (siteEquiv l).injective
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply]
  funext μ
  have h1 : siteEquiv l ((siteEquiv l).symm ((siteSplitEquiv l).symm (t, s)) + timeShiftSite l k) μ =
      (ZMod.finEquiv l.val).symm
        (((siteEquiv l).symm ((siteSplitEquiv l).symm (t, s)) μ) + timeShiftSite l k μ) := rfl
  have h2 : (siteEquiv l).symm ((siteSplitEquiv l).symm (t, s)) μ =
      ZMod.finEquiv l.val ((siteSplitEquiv l).symm (t, s) μ) := rfl
  rw [h1, h2]
  fin_cases μ <;> dsimp only
  · change (ZMod.finEquiv l.val).symm ((ZMod.finEquiv l.val) t + (ZMod.finEquiv l.val) k) = t + k
    rw [← map_add, RingEquiv.symm_apply_apply]
  · have hne : (⟨1, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [timeShiftSite, hne, ↓reduceIte, add_zero, RingEquiv.symm_apply_apply]
    rfl
  · have hne : (⟨2, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [timeShiftSite, hne, ↓reduceIte, add_zero, RingEquiv.symm_apply_apply]
    rfl
  · have hne : (⟨3, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [timeShiftSite, hne, ↓reduceIte, add_zero, RingEquiv.symm_apply_apply]
    rfl

/-- Time translation shifts `novSliceCfg` by `+ k` on `Fin l.val`. -/
theorem novSliceCfg_translate (l : ℕ+) (t k : Fin l.val) (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSliceCfg l t (YM.Lattice.translate (timeShiftSite l k) U) = novSliceCfg l (t + k) U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext e
  rw [novSliceCfg_apply, novSliceCfg_apply]
  change suTwoEquivSU2Mat (U (novSiteOfTimeSpace l t e.1 + timeShiftSite l k, spatialAxis e.2)) = _
  rw [novSiteOfTimeSpace_add_timeShift]

/-- Time translation shifts `novTemporalSliceCfg` by `+ k` on `Fin l.val`. -/
theorem novTemporalSliceCfg_translate (l : ℕ+) (t k : Fin l.val)
    (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTemporalSliceCfg l t (YM.Lattice.translate (timeShiftSite l k) U) =
      novTemporalSliceCfg l (t + k) U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext s
  rw [novTemporalSliceCfg_apply, novTemporalSliceCfg_apply]
  change suTwoEquivSU2Mat (U (novSiteOfTimeSpace l t s + timeShiftSite l k, timeAxis)) = _
  rw [novSiteOfTimeSpace_add_timeShift]

-- ============================================================================
-- Section 3: Exact Composition with Canonical MLX2 Marked-Transfer &
--            Integrated Polyakov-Seam Trace Theorems
-- ============================================================================

/-- **Partition Function = Physical Gauge-Projected Trace `Tr(P_phys T^L)` (`L ≥ 3`, all `β : ℝ`):**
for ANY Hilbert basis `b` of `L²(sliceHaar (spatialTorus3D l.val))`,
`wilsonZ l.val hl β = ∑' i, ⟪b i, (gaugeProjL2 S ∘L (transferOpL2 S β) ^ l.val) (b i)⟫`. -/
theorem wilsonZ_eq_physTrace (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))) :
    Summable (fun i =>
      |⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
        (transferOpL2 (NovSpatialTorus l) β) ^ l.val) (b i)⟫|) ∧
    MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β =
      ∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
        (transferOpL2 (NovSpatialTorus l) β) ^ l.val) (b i)⟫ := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have htr := phys_transferOp_pow_trace_eq_seamGauge (NovSpatialTorus l) β l.val (by omega) b
  refine ⟨htr.1, ?_⟩
  rw [wilsonZ_eq_full4DPeriodicWilsonPartition l hl β,
    full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral, htr.2]

/-- **November Partition Function = `exp(-6 β L⁴) · Tr(P_phys T^L)` (`L ≥ 3`, all `β : ℝ`).** -/
theorem novPartition_eq_exp_mul_physTrace (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))) :
    YM.Wilson.partition NovSUtwo l β =
      Real.exp (-(6 * β * (l.val : ℝ) ^ 4)) *
        ∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
          (transferOpL2 (NovSpatialTorus l) β) ^ l.val) (b i)⟫ := by
  rw [partition_eq_exp_mul_wilsonZ l hl β, (wilsonZ_eq_physTrace l hl β b).2]

/-- **Normalized Partition Function = `∑' i, exp(-L · E_i)` (`L ≥ 3`, `0 ≤ β`).** -/
theorem wilsonZ_div_r0_eq_tsum_exp (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β) :
    MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β / E.r0 ^ l.val =
      ∑' i : physPosIdx (NovSpatialTorus l) hβ,
        Real.exp (-((l.val : ℝ) * physExcitationEnergy (NovSpatialTorus l) hβ E i)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [wilsonZ_eq_full4DPeriodicWilsonPartition l hl β,
    full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral,
    (normalized_seamGauge_eq_tsum_exp_neg_energy (NovSpatialTorus l) hβ E l.val (by omega)).2]
  refine tsum_congr fun i => ?_
  rw [neg_mul]

private lemma integral_law_translate (l : ℕ+) (β : ℝ) (k : Fin l.val)
    (g : YM.Wilson.Config NovSUtwo l → ℝ) (hg : Measurable g) :
    ∫ U, g (YM.Lattice.translate (timeShiftSite l k) U) ∂(YM.Wilson.law NovSUtwo l β) =
      ∫ U, g U ∂(YM.Wilson.law NovSUtwo l β) := by
  have hmp := YM.Wilson.law_translate (G := NovSUtwo) (n := l) β (timeShiftSite l k)
  rw [← integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable, hmp.map_eq]

/-- **Single-Slice 2-Point Correlator = All-Links Marked Integral / Partition (`t₁ < t₂`, all `β`):**
valid for every cyclic-ordered pair `t₁ < t₂` on `Fin l.val` (`3 ≤ l.val`) by exact
time-translation invariance of `YM.Wilson.law`. -/
theorem novWilsonLaw_twoPoint_sliceMark_eq_markedSeam_div_partition (l : ℕ+) (hl : 3 ≤ l.val)
    (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novSliceMark l t₁ f U * novSliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) =
      markedSeamCyclicKernelIntegral (NovSpatialTorus l) β f l.val (t₂.val - t₁.val) /
        full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hsep := cyclic_separation_bounds ht
  let Δt : Fin l.val := ⟨t₂.val - t₁.val, by omega⟩
  have hshift :
      ∫ U, novSliceMark l t₁ f U * novSliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) =
        ∫ U, novSliceMark l 0 f U * novSliceMark l Δt f U ∂(YM.Wilson.law NovSUtwo l β) := by
    rw [← integral_law_translate l β t₁ (fun U => novSliceMark l 0 f U * novSliceMark l Δt f U)
      ((measurable_novSliceMark l 0 f).mul (measurable_novSliceMark l Δt f))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold novSliceMark
    rw [novSliceCfg_translate l 0 t₁ U, novSliceCfg_translate l Δt t₁ U, zero_add]
    have hΔ : Δt + t₁ = t₂ := by
      ext
      have hlt : t₁.val < t₂.val := ht
      have h2 : t₂.val < l.val := t₂.isLt
      rw [Fin.val_add]
      change ((t₂.val - t₁.val) + t₁.val) % l.val = t₂.val
      rw [Nat.sub_add_cancel (le_of_lt hlt), Nat.mod_eq_of_lt h2]
    rw [hΔ]
  rw [hshift]
  have hmaster := wilsonLaw_integral_eq_full4DPeriodic_div_partition l hl β
    (fun p => f (p.1 0) * f (p.1 Δt))
  change ∫ U, f ((torusSplitEquiv l (cfgEquiv l U)).1 0) *
      f ((torusSplitEquiv l (cfgEquiv l U)).1 Δt) ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hmaster]
  congr 1
  change full4DMarkedPeriodicWilsonIntegral (NovSpatialTorus l) β f l.val Δt = _
  rw [full4DMarkedPeriodicWilsonIntegral_eq_markedSeamRSliceIntegral (NovSpatialTorus l) β f hf l.val Δt]
  exact markedSeamRSliceIntegral_eq_markedSeamCyclicKernelIntegral
    (NovSpatialTorus l) β f hsep.1 hsep.2.1

/-- **MAIN THEOREM 1 (Single-Slice 2-Point Correlator = Explicit `P_phys` Eigenbasis Trace Ratio):**
for `3 ≤ l.val`, `0 ≤ β`, any bounded measurable gauge-invariant spatial-slice mark `f`, any
cyclic-ordered pair `0 ≤ t₁ < t₂ < l.val` (`Δt = t₂ - t₁`, wrap-around `L - Δt`), and any
Hilbert basis `b` of `L²(sliceHaar (spatialTorus3D l.val))`, with integrated Polyakov seam
`gaugeProjL2 S` (`P_phys`) explicit in the denominator and physical eigenbasis weights
`sliceMulWeights` in the numerator. -/
theorem novWilsonLaw_twoPoint_sliceMark_eq_physTrace_ratio (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂)
    {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (sliceHaar (NovSpatialTorus l)))) :
    ∫ U, novSliceMark l t₁ f U * novSliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) =
      (∑' i : physPosIdx (NovSpatialTorus l) hβ,
        (physEigenval (NovSpatialTorus l) hβ i.1) ^ (l.val - (t₂.val - t₁.val)) *
          ∑' j : physPosIdx (NovSpatialTorus l) hβ,
            (physEigenval (NovSpatialTorus l) hβ j.1) ^ (t₂.val - t₁.val) *
              sliceMulWeights (NovSpatialTorus l) hβ f hf j i) /
      (∑' i, ⟪b i, (gaugeProjL2 (NovSpatialTorus l) ∘L
        (transferOpL2 (NovSpatialTorus l) β) ^ l.val) (b i)⟫) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hsep := cyclic_separation_bounds ht
  rw [novWilsonLaw_twoPoint_sliceMark_eq_markedSeam_div_partition l hl β f hf ht,
    markedSeamCyclicKernelIntegral_eq_physTrace (NovSpatialTorus l) hβ f hf hsep.1 hsep.2.1,
    ← wilsonZ_eq_full4DPeriodicWilsonPartition l hl β,
    (wilsonZ_eq_physTrace l hl β b).2]

/-- **MAIN THEOREM 2 (Single-Slice 2-Point Correlator = `perNum / Z_th` on `YM.Wilson.law`):**
exact normalized marked-transfer ratio `perNum (physExcitationEnergy E) (sliceMulWeights f) L Δt / (Z_L / r0^L)`
for arbitrary cyclic-ordered `0 ≤ t₁ < t₂ < L` (`3 ≤ L`, `0 ≤ β`). -/
theorem novWilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novSliceMark l t₁ f U * novSliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (sliceMulWeights (NovSpatialTorus l) hβ f hf)
        (l.val : ℝ) ((t₂.val - t₁.val : ℕ) : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hsep := cyclic_separation_bounds ht
  rw [novWilsonLaw_twoPoint_sliceMark_eq_markedSeam_div_partition l hl β f hf ht,
    ← markedSeamCyclicKernelIntegral_div_r0_eq_perNum (NovSpatialTorus l) hβ E f hf hsep.1 hsep.2.1,
    div_div_div_cancel_right₀ (pow_ne_zero l.val E.r0_pos.ne')]

/-- **Public `YangMills.wilsonLaw` Single-Slice 2-Point Marked-Transfer Identity:**
for any `g : YangMills.GaugeGroup` with `g.core = NovSUtwo`, `3 ≤ l.val`, `0 ≤ β`, and
cyclic-ordered `t₁ < t₂`. -/
theorem yangMills_wilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novSliceMark l t₁ f (hg ▸ U) * novSliceMark l t₂ f (hg ▸ U)
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (sliceMulWeights (NovSpatialTorus l) hβ f hf)
        (l.val : ℝ) ((t₂.val - t₁.val : ℕ) : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  let Φ : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → ℝ :=
    fun W => f ((torusSplitEquiv l W).1 t₁) * f ((torusSplitEquiv l W).1 t₂)
  change ∫ U, Φ (cfgEquiv l (hg ▸ U)) ∂(YangMills.wilsonLaw g l β g.core.probHaar) = _
  rw [← yangMills_wilsonLaw_integral_eq g hg l hl β Φ, wilson_integral_eq l hl β Φ]
  exact novWilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth l hl hβ E f hf ht

/-- **Zero-Separation (`t₁ = t₂`) Single-Slice Endpoint Identity (All `β`, `L ≥ 3`):**
`∫ U, (novSliceMark l t f U)² ∂(YM.Wilson.law) = markedSeamEndpointKernelIntegral / Z_L`. -/
theorem novWilsonLaw_sameSlice_sliceMark_eq_endpoint_div_partition (l : ℕ+) (hl : 3 ≤ l.val)
    (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) (t : Fin l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, (novSliceMark l t f U) ^ 2 ∂(YM.Wilson.law NovSUtwo l β) =
      markedSeamEndpointKernelIntegral (NovSpatialTorus l) β f l.val /
        full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hshift :
      ∫ U, (novSliceMark l t f U) ^ 2 ∂(YM.Wilson.law NovSUtwo l β) =
        ∫ U, novSliceMark l 0 f U * novSliceMark l 0 f U ∂(YM.Wilson.law NovSUtwo l β) := by
    rw [← integral_law_translate l β t (fun U => novSliceMark l 0 f U * novSliceMark l 0 f U)
      ((measurable_novSliceMark l 0 f).mul (measurable_novSliceMark l 0 f))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold novSliceMark
    rw [novSliceCfg_translate l 0 t U, zero_add, sq]
  rw [hshift]
  have hmaster := wilsonLaw_integral_eq_full4DPeriodic_div_partition l hl β
    (fun p => f (p.1 0) * f (p.1 0))
  change ∫ U, f ((torusSplitEquiv l (cfgEquiv l U)).1 0) *
      f ((torusSplitEquiv l (cfgEquiv l U)).1 0) ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hmaster]
  congr 1
  exact full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint (NovSpatialTorus l) β f hf l.val (by omega)

/-- **MAIN THEOREM 3 (Zero-Separation `t₁ = t₂` Single-Slice Endpoint & Nonnegative `ker(T)` Split):**
for `3 ≤ l.val`, `0 ≤ β`, and any bounded measurable gauge-invariant slice mark `f`,
`∫ U, (novSliceMark l t f U)² ∂(YM.Wilson.law)` equals `(perNum E w L 0 + ker_remainder) / Z_th`. -/
theorem novWilsonLaw_sameSlice_sliceMark_eq_perNum_add_ker_div_Zth (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) (t : Fin l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    let w := sliceMulWeights (NovSpatialTorus l) hβ f hf
    let M := sliceMulPhysOp (NovSpatialTorus l) f hf
    ∫ U, (novSliceMark l t f U) ^ 2 ∂(YM.Wilson.law NovSUtwo l β) =
      (BridgeTwoMarkedThermalToVacuum.perNum
          (physExcitationEnergy (NovSpatialTorus l) hβ E) w (l.val : ℝ) 0 +
        ∑' i : physPosIdx (NovSpatialTorus l) hβ,
          Real.exp (-((l.val : ℝ) * physExcitationEnergy (NovSpatialTorus l) hβ E i)) *
            (‖M (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ^ 2 -
              BridgeTwoMarkedThermalToVacuum.col w i)) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  have hend := markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker
    (NovSpatialTorus l) hβ E f hf hB0 hB l.val (by omega)
  dsimp only
  rw [novWilsonLaw_sameSlice_sliceMark_eq_endpoint_div_partition l hl β f hf t,
    ← hend.2.1, div_div_div_cancel_right₀ (pow_ne_zero l.val E.r0_pos.ne')]

/-- **MAIN THEOREM 4 (Two-Slice `d = 1` Reflected-Adjoint Marked-Transfer Identity, `L ≥ 4`, `0 ≤ β`):**
for any bounded measurable two-slice gauge-invariant mark `F` (which may depend on temporal links),
any base slice `t₁ : Fin l.val`, and any interior separation `1 ≤ t`, `t + 2 < l.val`
(`R = l.val - 2 ≥ 2`), inserting `reflectTwoSliceMark S F` at step `t₁ → t₁ + 1` and `F` at step
`(t₁ + t + 1) → (t₁ + t + 2)` yields the exact `perNum / Z_th` trace ratio on `YM.Wilson.law`. -/
theorem novWilsonLaw_twoSliceMark_eq_perNum_div_Zth (l : ℕ+) (hl : 4 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F)
    (t₁ : Fin l.val) {t : ℕ} (ht : 1 ≤ t) (htL : t + 2 < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F U
        ∂(YM.Wilson.law NovSUtwo l β) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF)
        ((l.val - 2 : ℕ) : ℝ) (t : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hl3 : 3 ≤ l.val := by omega
  have h1_eq : (1 : Fin l.val) = ⟨1, by omega⟩ := by
    ext
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have ht1_succ : (⟨t + 1, by omega⟩ : Fin l.val) + 1 = ⟨t + 2, htL⟩ := by
    ext
    rw [Fin.val_add, h1_eq]
    exact Nat.mod_eq_of_lt htL
  have hshift :
      ∫ U, novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
            novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F U
          ∂(YM.Wilson.law NovSUtwo l β) =
        ∫ U, novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
            novTwoSliceMark l ⟨t + 1, by omega⟩ F U
          ∂(YM.Wilson.law NovSUtwo l β) := by
    rw [← integral_law_translate l β t₁ (fun U =>
      novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
        novTwoSliceMark l ⟨t + 1, by omega⟩ F U)
      ((measurable_novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F)).mul
        (measurable_novTwoSliceMark l ⟨t + 1, by omega⟩ F))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold novTwoSliceMark
    rw [novSliceCfg_translate l 0 t₁ U, novTemporalSliceCfg_translate l 0 t₁ U,
      novSliceCfg_translate l (0 + 1) t₁ U,
      novSliceCfg_translate l ⟨t + 1, by omega⟩ t₁ U,
      novTemporalSliceCfg_translate l ⟨t + 1, by omega⟩ t₁ U,
      novSliceCfg_translate l (⟨t + 1, by omega⟩ + 1) t₁ U,
      zero_add, show (0 : Fin l.val) + 1 + t₁ = t₁ + 1 by abel,
      add_comm (⟨t + 1, by omega⟩ : Fin l.val) t₁,
      show (⟨t + 1, by omega⟩ : Fin l.val) + 1 + t₁ = t₁ + ⟨t + 1, by omega⟩ + 1 by abel]
  rw [hshift]
  have hmaster := wilsonLaw_integral_eq_full4DPeriodic_div_partition l hl3 β
    (fun p =>
      (reflectTwoSliceMark (NovSpatialTorus l) F).toFun (p.1 0) (p.2 0) (p.1 ⟨1, by omega⟩) *
      F.toFun (p.1 ⟨t + 1, by omega⟩) (p.2 ⟨t + 1, by omega⟩) (p.1 ⟨t + 2, htL⟩))
  have hrew :
      (fun U : YM.Wilson.Config NovSUtwo l =>
        novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTwoSliceMark l ⟨t + 1, by omega⟩ F U) =
      (fun U : YM.Wilson.Config NovSUtwo l =>
        (reflectTwoSliceMark (NovSpatialTorus l) F).toFun
          ((torusSplitEquiv l (cfgEquiv l U)).1 0)
          ((torusSplitEquiv l (cfgEquiv l U)).2 0)
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨1, by omega⟩) *
        F.toFun
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨t + 1, by omega⟩)
          ((torusSplitEquiv l (cfgEquiv l U)).2 ⟨t + 1, by omega⟩)
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨t + 2, htL⟩)) := by
    funext U
    unfold novTwoSliceMark novSliceCfg novTemporalSliceCfg
    rw [zero_add, ht1_succ, h1_eq]
  rw [hrew, hmaster]
  change full4DTwoSliceMarkedIntegral (NovSpatialTorus l) β F l.val t htL /
      full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val = _
  rw [← full4DTwoSliceMarkedIntegral_div_r0_eq_perNum (NovSpatialTorus l) hβ E F hF ht htL,
    div_div_div_cancel_right₀ (pow_ne_zero l.val E.r0_pos.ne')]

/-- **Public `YangMills.wilsonLaw` Two-Slice (`d = 1`) Marked-Transfer Identity (`L ≥ 4`, `0 ≤ β`).** -/
theorem yangMills_wilsonLaw_twoSliceMark_eq_perNum_div_Zth
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 4 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F)
    (t₁ : Fin l.val) {t : ℕ} (ht : 1 ≤ t) (htL : t + 2 < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (hg ▸ U) *
          novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F (hg ▸ U)
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF)
        ((l.val - 2 : ℕ) : ℝ) (t : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hl3 : 3 ≤ l.val := by omega
  let Φ : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → ℝ := fun W =>
    (reflectTwoSliceMark (NovSpatialTorus l) F).toFun
      ((torusSplitEquiv l W).1 t₁) ((torusSplitEquiv l W).2 t₁) ((torusSplitEquiv l W).1 (t₁ + 1)) *
    F.toFun
      ((torusSplitEquiv l W).1 (t₁ + ⟨t + 1, by omega⟩))
      ((torusSplitEquiv l W).2 (t₁ + ⟨t + 1, by omega⟩))
      ((torusSplitEquiv l W).1 (t₁ + ⟨t + 1, by omega⟩ + 1))
  change ∫ U, Φ (cfgEquiv l (hg ▸ U)) ∂(YangMills.wilsonLaw g l β g.core.probHaar) = _
  rw [← yangMills_wilsonLaw_integral_eq g hg l hl3 β Φ, wilson_integral_eq l hl3 β Φ]
  exact novWilsonLaw_twoSliceMark_eq_perNum_div_Zth l hl hβ E F hF t₁ ht htL

/-- **MAIN THEOREM 5 (Zero-Separation `t = 0` Two-Slice `d = 1` Endpoint & `ker(T)` Parseval Split):**
for `4 ≤ l.val`, `0 ≤ β`, and any bounded measurable two-slice gauge-invariant mark `F`,
adjacent reflected/forward insertions `(θ F)` on `t₁ → t₁ + 1` and `F` on `t₁ + 1 → t₁ + 2`
satisfy the exact `(perNum E w_F (L - 2) 0 + ker_remainder) / Z_th` identity on `YM.Wilson.law`. -/
theorem novWilsonLaw_twoSliceMark_zeroSep_eq_perNum_add_ker_div_Zth (l : ℕ+) (hl : 4 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F) (t₁ : Fin l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    let w := twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF
    let A_norm := markedStepNormPhysOp (NovSpatialTorus l) β E F hF
    ∫ U, novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTwoSliceMark l (t₁ + 1) F U
        ∂(YM.Wilson.law NovSUtwo l β) =
      (BridgeTwoMarkedThermalToVacuum.perNum
          (physExcitationEnergy (NovSpatialTorus l) hβ E) w ((l.val - 2 : ℕ) : ℝ) 0 +
        ∑' i : physPosIdx (NovSpatialTorus l) hβ,
          Real.exp (-(((l.val - 2 : ℕ) : ℝ) * physExcitationEnergy (NovSpatialTorus l) hβ E i)) *
            (‖A_norm (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ^ 2 -
              BridgeTwoMarkedThermalToVacuum.col w i)) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hl3 : 3 ≤ l.val := by omega
  have htL : 0 + 2 < l.val := by omega
  have h1_eq : (1 : Fin l.val) = ⟨1, by omega⟩ := by
    ext
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have h2_eq : (1 : Fin l.val) + 1 = ⟨2, by omega⟩ := by
    ext
    rw [Fin.val_add, h1_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hshift :
      ∫ U, novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
            novTwoSliceMark l (t₁ + 1) F U
          ∂(YM.Wilson.law NovSUtwo l β) =
        ∫ U, novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
            novTwoSliceMark l 1 F U
          ∂(YM.Wilson.law NovSUtwo l β) := by
    rw [← integral_law_translate l β t₁ (fun U =>
      novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
        novTwoSliceMark l 1 F U)
      ((measurable_novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F)).mul
        (measurable_novTwoSliceMark l 1 F))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    unfold novTwoSliceMark
    rw [novSliceCfg_translate l 0 t₁ U, novTemporalSliceCfg_translate l 0 t₁ U,
      novSliceCfg_translate l (0 + 1) t₁ U,
      novSliceCfg_translate l 1 t₁ U, novTemporalSliceCfg_translate l 1 t₁ U,
      novSliceCfg_translate l (1 + 1) t₁ U,
      zero_add, add_comm (1 : Fin l.val) t₁,
      show (0 : Fin l.val) + 1 + t₁ = t₁ + 1 by abel,
      show (1 : Fin l.val) + 1 + t₁ = t₁ + 1 + 1 by abel]
  dsimp only
  rw [hshift]
  have hmaster := wilsonLaw_integral_eq_full4DPeriodic_div_partition l hl3 β
    (fun p =>
      (reflectTwoSliceMark (NovSpatialTorus l) F).toFun (p.1 0) (p.2 0) (p.1 ⟨1, by omega⟩) *
      F.toFun (p.1 ⟨1, by omega⟩) (p.2 ⟨1, by omega⟩) (p.1 ⟨2, htL⟩))
  have hrew :
      (fun U : YM.Wilson.Config NovSUtwo l =>
        novTwoSliceMark l 0 (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTwoSliceMark l 1 F U) =
      (fun U : YM.Wilson.Config NovSUtwo l =>
        (reflectTwoSliceMark (NovSpatialTorus l) F).toFun
          ((torusSplitEquiv l (cfgEquiv l U)).1 0)
          ((torusSplitEquiv l (cfgEquiv l U)).2 0)
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨1, by omega⟩) *
        F.toFun
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨1, by omega⟩)
          ((torusSplitEquiv l (cfgEquiv l U)).2 ⟨1, by omega⟩)
          ((torusSplitEquiv l (cfgEquiv l U)).1 ⟨2, htL⟩)) := by
    funext U
    unfold novTwoSliceMark novSliceCfg novTemporalSliceCfg
    rw [zero_add, h2_eq, h1_eq]
  rw [hrew, hmaster]
  change full4DTwoSliceMarkedIntegral (NovSpatialTorus l) β F l.val 0 htL /
      full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val = _
  have hend := full4DTwoSliceMarkedIntegral_zero_div_r0_eq_perNum_add_ker
    (NovSpatialTorus l) hβ E F hF hl
  rw [← hend.2.1, div_div_div_cancel_right₀ (pow_ne_zero l.val E.r0_pos.ne')]

/-- **Concrete Bare Temporal Plaquette Instantiation on `YM.Wilson.law` (`L ≥ 4`, `0 ≤ β`, `B = 1`):**
directly instantiates `novWilsonLaw_twoSliceMark_eq_perNum_div_Zth` on `bareTemporalPlaquetteMark`. -/
theorem novWilsonLaw_bareTemporalPlaquette_eq_perNum_div_Zth (l : ℕ+) (hl : 4 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (e : (NovSpatialTorus l).Edge) (t₁ : Fin l.val) {t : ℕ} (ht : 1 ≤ t) (htL : t + 2 < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTwoSliceMark l t₁
            (reflectTwoSliceMark (NovSpatialTorus l) (bareTemporalPlaquetteMark (NovSpatialTorus l) e)) U *
          novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩)
            (bareTemporalPlaquetteMark (NovSpatialTorus l) e) U
        ∂(YM.Wilson.law NovSUtwo l β) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (twoSliceMarkWeights (NovSpatialTorus l) hβ E
          (bareTemporalPlaquetteMark (NovSpatialTorus l) e)
          (bareTemporalPlaquetteMark_gaugeInvariant (NovSpatialTorus l) e))
        ((l.val - 2 : ℕ) : ℝ) (t : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) :=
  novWilsonLaw_twoSliceMark_eq_perNum_div_Zth l hl hβ E
    (bareTemporalPlaquetteMark (NovSpatialTorus l) e)
    (bareTemporalPlaquetteMark_gaugeInvariant (NovSpatialTorus l) e) t₁ ht htL

-- ============================================================================
-- Section 4: Reflected-Mark & Consistency Checks
-- ============================================================================

/-- Reversing the insertion order of a two-slice mark `(F, θ F)` is literally replacing `F` by
`reflectTwoSliceMark S F` (hence transposing `twoSliceMarkWeights` to `adjW`). -/
theorem novTwoSliceMark_reversed_eq_reflect (l : ℕ+) (t₁ t₂ : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l)) (U : YM.Wilson.Config NovSUtwo l) :
    novTwoSliceMark l t₁ F U *
        novTwoSliceMark l t₂ (reflectTwoSliceMark (NovSpatialTorus l) F) U =
      novTwoSliceMark l t₁
        (reflectTwoSliceMark (NovSpatialTorus l) (reflectTwoSliceMark (NovSpatialTorus l) F)) U *
        novTwoSliceMark l t₂ (reflectTwoSliceMark (NovSpatialTorus l) F) U := by
  rw [reflectTwoSliceMark_involutive]

/-- Consistency check: a constant single-slice mark `c` has exact 2-point expectation `c ^ 2`
under November's normalized probability law `YM.Wilson.law NovSUtwo l β`. -/
theorem novSliceMark_const_twoPoint (l : ℕ+) (t₁ t₂ : Fin l.val) (β c : ℝ) :
    let f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)) :=
      ⟨fun _ => c, measurable_const, ⟨|c|, fun _ => le_rfl⟩⟩
    ∫ U, novSliceMark l t₁ f U * novSliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) = c ^ 2 := by
  intro f
  have hconst : ∀ U : YM.Wilson.Config NovSUtwo l,
      novSliceMark l t₁ f U * novSliceMark l t₂ f U = c ^ 2 := fun _ => by
    change c * c = c ^ 2
    ring
  simp_rw [hconst]
  simp [integral_const, probReal_univ]

end NovemberBridge

#print axioms NovemberBridge.siteSplitEquiv_shiftSite_time
#print axioms NovemberBridge.siteSplitEquiv_shiftSite_spatial
#print axioms NovemberBridge.measurePreserving_torusSplitEquiv
#print axioms NovemberBridge.wilsonAction_eq_full4DPeriodicWilsonAction
#print axioms NovemberBridge.wilsonZ_eq_full4DPeriodicWilsonPartition
#print axioms NovemberBridge.wilsonLaw_integral_eq_full4DPeriodic_div_partition
#print axioms NovemberBridge.novSliceMark_gaugeInvariant
#print axioms NovemberBridge.novTwoSliceMark_gaugeInvariant
#print axioms NovemberBridge.wilsonZ_eq_physTrace
#print axioms NovemberBridge.novPartition_eq_exp_mul_physTrace
#print axioms NovemberBridge.wilsonZ_div_r0_eq_tsum_exp
#print axioms NovemberBridge.novWilsonLaw_twoPoint_sliceMark_eq_markedSeam_div_partition
#print axioms NovemberBridge.novWilsonLaw_twoPoint_sliceMark_eq_physTrace_ratio
#print axioms NovemberBridge.novWilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.yangMills_wilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.novWilsonLaw_sameSlice_sliceMark_eq_endpoint_div_partition
#print axioms NovemberBridge.novWilsonLaw_sameSlice_sliceMark_eq_perNum_add_ker_div_Zth
#print axioms NovemberBridge.novWilsonLaw_twoSliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.yangMills_wilsonLaw_twoSliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.novWilsonLaw_twoSliceMark_zeroSep_eq_perNum_add_ker_div_Zth
#print axioms NovemberBridge.novWilsonLaw_bareTemporalPlaquette_eq_perNum_div_Zth
#print axioms NovemberBridge.novTwoSliceMark_reversed_eq_reflect
#print axioms NovemberBridge.novSliceMark_const_twoPoint
