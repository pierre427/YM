/-
  MathIR/YM/SU2WilsonTemporalGaugeUnconditionalDecayBridge.lean
  -------------------------------------------------------------
  Exact Temporal-Gauge Reduction on 4D `SU(2)` Lattice Slabs `slab4D N T` &
  Unconditional Gauge-Invariant Exponential Covariance Decay and `ℓ²` Efron–Stein
  Variance Bound for `|β| < 1 / 7 ≈ 0.14286` (`leanprover/lean4:v4.32.0`, targeted
  Mathlib submodules, zero `sorryAx`, zero `native_decide`, zero custom axioms,
  zero warnings).

  Constructive Yang–Mills Directive (Categories C & D — Priorities A, B & C):
  Pushes the completely unconditional 4D `SU(2)` Wilson exponential covariance decay
  and `ℓ²` interacting Efron–Stein variance threshold for gauge-invariant observables
  from `|β| < 1 / 9 ≈ 0.11111` to `|β| < 1 / 7 ≈ 0.14286` directly on the canonical
  product-Haar 4D spatial-torus × temporal-slab lattice `slab4D N hN T hT`
  (`(ℤ/Nℤ)³ × {0, ..., T}`, `N ≥ 3`, `T ≥ 1`), with ZERO global mixing, oscillation,
  variance, or energy hypotheses.

  Key Mathematical Mechanism (Exact Temporal-Gauge Elimination):
  1. On `slab4D N hN T hT`, every temporal link configuration `U_t` defines an explicit
     local gauge transformation `temporalGauge U_t` (`g(x, 0) = 1`, `g(x, t+1) = g(x, t) U_t(x, t)`)
     that sets EVERY temporal link to `1 ∈ SU(2)`.
  2. By Fubini splitting of the product Haar measure `prodHaarMeasure` into spatial and
     temporal links together with bi-invariance of `canonicalHaarSU2` on the spatial links
     at fixed `U_t`, EVERY gauge-invariant continuous observable `H` satisfies
       `∫ U, H U ∂prodHaar = ∫ U_sp, H (embedSpatial U_sp) ∂prodHaar_sp`.
     Hence `wilsonZ`, `wilsonExpect`, and `wilsonCovCan` on `slab4D N hN T hT` equal
     those on the reduced temporal-gauge-fixed `FiniteLattice` `slab4DTemporalFixed N hN T hT`,
     whose temporal plaquettes collapse to 2-link nearest-slice interactions
     `halfTr (U_{x,t,μ} * U_{x,t+1,μ}⁻¹)`.
  3. On `slab4DTemporalFixed N hN T hT`, every spatial link `i = (x, t, μ)` participates
     in at most `4` spatial plaquettes (`3` other links each → `12`) and at most `2`
     temporal 2-link plaquettes (`1` other link each → `2`), giving a uniform neighbor
     sum `∑_{j ≠ i} sharedPlaqCount i j ≤ 14` (vs. `18` before gauge fixing).
  4. Combined with the exact `S³` covariance ceiling (`su2_tiltedExpect_linear_shift_le_quarter_norm`),
     the single-link Dobrushin contraction constant drops to `(14 / 2) * |β| = 7 * |β| < 1`
     for all `|β| < 1 / 7`.

  Reuses existing verified physical primitives with zero duplication:
  - `MathIR.YM.SU2PhysicalWilsonMeasure`: `SU2`, `FiniteLattice`, `GaugeConfig`,
    `GaugeTransform`, `applyGauge`, `wilsonAction`, `wilsonBoltzmann`, `wilsonZ`,
    `wilsonExpect`, `prodHaarMeasure`, `canonicalHaarSU2`, `wilsonBoltzmann_gauge_invariant`,
    `measurePreserving_mul_left_mul_right`
  - `MathIR.YM.SU2TiltedS3CovarianceMatrixBridge`: `tiltedExpect`, `tiltedZ`,
    `su2_tiltedExpect_linear_shift_le_quarter_norm`
  - `MathIR.YM.SU2WilsonConditionalExpectationOperator`: `condExpectLink`,
    `condExpectLink_continuous`, `wilsonCovCan`, `linkOsc`, `linkOsc_condExpectLink_self`,
    `abs_sub_update_le_linkOsc`
  - `MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge`: `plaqHasLink`, `sharedPlaqCount`,
    `plaqSetDist`, `plaqBlockDist`, `stepCoord`, `stepBackCoord`, `stepBackCoord_stepCoord`,
    `stepCoord_ne_self`
  - `MathIR.YM.SU2WilsonUnconditionalCovarianceDecay`: `globalOsc`,
    `globalOsc_le_sum_linkOsc`, `abs_wilsonCovCan_le_quarter_osc`, `sweepOff`,
    `wilsonCovCan_sweepOff_iter`, `distWeight`, `weightedOsc`
  - `MathIR.YM.SU2WilsonUnconditionalPoincareBridge`: `fullSweep`,
    `wilson_fullSweep_iterate_variance_decomp`, `wilsonCovCan_le_quarter_totalOsc_sq`,
    `sweepCondVarSum`, `schur_l2_contraction`, `sweepDropVec`, `cumDrop`, `dobMatrix`
  - `MathIR.YM.SU2WilsonS3SharpUnconditionalDecayBridge`: `plaqStaple`

  `what_it_does_not_establish`:
  - Applies strictly to the strong-coupling Dobrushin regime `|β| < 1 / 7` on finite 4D
    open-time slabs `slab4D N hN T hT` (`N ≥ 3`, `T ≥ 1`) for gauge-invariant observables;
    periodic-time tori (where Polyakov loops prevent setting the last temporal link slice to `1`),
    intermediate and weak coupling (`|β| ≥ 1 / 7`), infinite-volume thermodynamic limit
    construction, continuum scaling `a → 0`, replacing `(linkOsc f j)^2` by the `L²`
    Riemannian gradient energy, and Osterwalder–Schrader continuum mass-gap reconstruction
    remain open.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2TiltedS3CovarianceMatrixBridge
import MathIR.YM.SU2WilsonConditionalExpectationOperator
import MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge
import MathIR.YM.SU2WilsonUnconditionalCovarianceDecay
import MathIR.YM.SU2WilsonUnconditionalPoincareBridge
import MathIR.YM.SU2WilsonS3SharpUnconditionalDecayBridge

set_option maxHeartbeats 400000

open scoped BigOperators
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2TiltedS3CovarianceMatrix
open MathIR.YM.SU2WilsonConditionalExpectationOperator
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge hiding sharedPlaqCount
open MathIR.YM.SU2WilsonUnconditionalCovarianceDecay hiding sweepList sweepDrop sweepList_continuous
open MathIR.YM.SU2WilsonUnconditionalPoincareBridge hiding sweepList sweepDrop sweepList_continuous
open MathIR.YM.SU2WilsonS3SharpUnconditionalDecay

namespace MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay

noncomputable section

-- ============================================================================
-- Section 1: 4D Slab `slab4D N hN T hT` & Reduced `slab4DTemporalFixed N hN T hT`
-- ============================================================================

/-- 3D periodic spatial lattice site `(x₀, x₁, x₂) ∈ (ℤ/Nℤ)³`. -/
abbrev Site3 (N : ℕ) := Fin N × Fin N × Fin N

/-- Explicit bijection `Site3 N ≃ Fin (N ^ 3)`. -/
def site3Equiv (N : ℕ) : Site3 N ≃ Fin (N ^ 3) :=
  ((Equiv.prodAssoc (Fin N) (Fin N) (Fin N)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin N))).trans
      (finProdFinEquiv.trans (finCongr (by ring)))))

/-- Explicit bijection `Site3 N × Fin (T + 1) ≃ Fin (N ^ 3 * (T + 1))` for 4D slab sites. -/
def slabSiteEquiv (N T : ℕ) : Site3 N × Fin (T + 1) ≃ Fin (N ^ 3 * (T + 1)) :=
  ((site3Equiv N).prodCongr (Equiv.refl (Fin (T + 1)))).trans finProdFinEquiv

/-- Explicit bijection `Site3 N × Fin (T + 1) × Fin 3 ≃ Fin (3 * N ^ 3 * (T + 1))`
    for spatial links `((x, t), μ)` on the 4D slab. -/
def spatialLinkEquiv (N T : ℕ) :
    Site3 N × Fin (T + 1) × Fin 3 ≃ Fin (3 * N ^ 3 * (T + 1)) :=
  (Equiv.prodAssoc (Site3 N) (Fin (T + 1)) (Fin 3)).symm.trans
    (((slabSiteEquiv N T).prodCongr (Equiv.refl (Fin 3))).trans
      ((Equiv.prodComm _ (Fin 3)).trans
        (finProdFinEquiv.trans (finCongr (by ring)))))

/-- Explicit bijection `Site3 N × Fin T ≃ Fin (N ^ 3 * T)` for temporal links `(x, t)`. -/
def temporalLinkEquiv (N T : ℕ) : Site3 N × Fin T ≃ Fin (N ^ 3 * T) :=
  ((site3Equiv N).prodCongr (Equiv.refl (Fin T))).trans finProdFinEquiv

/-- Explicit bijection for all links of `slab4D N T`: spatial links on the left,
    temporal links on the right. -/
def slabLinkEquiv (N T : ℕ) :
    (Site3 N × Fin (T + 1) × Fin 3) ⊕ (Site3 N × Fin T) ≃
      Fin (3 * N ^ 3 * (T + 1) + N ^ 3 * T) :=
  ((spatialLinkEquiv N T).sumCongr (temporalLinkEquiv N T)).trans finSumFinEquiv

/-- Explicit bijection for temporal plaquettes `Site3 N × Fin T × Fin 3 ≃ Fin (3 * N ^ 3 * T)`. -/
def temporalPlaqEquiv (N T : ℕ) : Site3 N × Fin T × Fin 3 ≃ Fin (3 * N ^ 3 * T) :=
  (Equiv.prodAssoc (Site3 N) (Fin T) (Fin 3)).symm.trans
    (((temporalLinkEquiv N T).prodCongr (Equiv.refl (Fin 3))).trans
      ((Equiv.prodComm _ (Fin 3)).trans
        (finProdFinEquiv.trans (finCongr (by ring)))))

/-- Explicit bijection for all plaquettes of `slab4D N T` and `slab4DTemporalFixed N T`:
    spatial plaquettes `((x, t), q)` on the left, temporal plaquettes `((x, t), μ)` on the right. -/
def slabPlaqEquiv (N T : ℕ) :
    (Site3 N × Fin (T + 1) × Fin 3) ⊕ (Site3 N × Fin T × Fin 3) ≃
      Fin (3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T) :=
  ((spatialLinkEquiv N T).sumCongr (temporalPlaqEquiv N T)).trans finSumFinEquiv

/-- Shift a 3D spatial site `x` by `+e_μ` modulo `N`. -/
def shift3 {N : ℕ} (hN : 0 < N) (x : Site3 N) (μ : Fin 3) : Site3 N :=
  match μ with
  | ⟨0, _⟩ => (stepCoord hN x.1, x.2.1, x.2.2)
  | ⟨1, _⟩ => (x.1, stepCoord hN x.2.1, x.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, stepCoord hN x.2.2)

/-- Shift a 3D spatial site `x` by `-e_μ` modulo `N`. -/
def shift3Back {N : ℕ} (hN : 0 < N) (x : Site3 N) (μ : Fin 3) : Site3 N :=
  match μ with
  | ⟨0, _⟩ => (stepBackCoord hN x.1, x.2.1, x.2.2)
  | ⟨1, _⟩ => (x.1, stepBackCoord hN x.2.1, x.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, stepBackCoord hN x.2.2)

lemma shift3_comm {N : ℕ} (hN : 0 < N) (x : Site3 N) (μ ν : Fin 3) :
    shift3 hN (shift3 hN x μ) ν = shift3 hN (shift3 hN x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma shift3Back_shift3 {N : ℕ} (hN : 0 < N) (x : Site3 N) (μ : Fin 3) :
    shift3Back hN (shift3 hN x μ) μ = x := by
  fin_cases μ <;> simp [shift3, shift3Back, stepBackCoord_stepCoord]

lemma shift3_ne_self {N : ℕ} (hN : 2 ≤ N) (x : Site3 N) (μ : Fin 3) :
    shift3 (by omega) x μ ≠ x := by
  fin_cases μ
  · intro h; exact stepCoord_ne_self hN x.1 (congrArg Prod.fst h)
  · intro h; exact stepCoord_ne_self hN x.2.1 (congrArg (fun s : Site3 N => s.2.1) h)
  · intro h; exact stepCoord_ne_self hN x.2.2 (congrArg (fun s : Site3 N => s.2.2) h)

/-- The 3 ordered spatial coordinate planes `(μ, ν)` with `μ < ν` in 3D. -/
def planeDirs3 : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

lemma planeDirs3_fst_ne_snd (q : Fin 3) : (planeDirs3 q).1 ≠ (planeDirs3 q).2 := by
  fin_cases q <;> decide

/-- **Actual Concrete 4D Spatial-Torus × Temporal-Slab `FiniteLattice` (`slab4D N hN T hT`):**
    - Vertices `(ℤ/Nℤ)³ × {0, ..., T}` (`V = N³ (T + 1)`),
    - Spatial links `((x, t), μ) : (x, t) → (x + e_μ, t)` and
      temporal links `(x, t) : (x, t) → (x, t + 1)` (`E = 3 N³ (T + 1) + N³ T`),
    - Spatial plaquettes `((x, t), q)` and temporal plaquettes `((x, t), μ)`
      (`P = 3 N³ (T + 1) + 3 N³ T`). -/
def slab4D (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (_hT : 1 ≤ T) : FiniteLattice where
  V := N ^ 3 * (T + 1)
  E := 3 * N ^ 3 * (T + 1) + N ^ 3 * T
  P := 3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T
  src := fun e =>
    match (slabLinkEquiv N T).symm e with
    | Sum.inl (x, t, _) => slabSiteEquiv N T (x, t)
    | Sum.inr (x, t) => slabSiteEquiv N T (x, t.castSucc)
  dst := fun e =>
    match (slabLinkEquiv N T).symm e with
    | Sum.inl (x, t, μ) => slabSiteEquiv N T (shift3 (by omega) x μ, t)
    | Sum.inr (x, t) => slabSiteEquiv N T (x, t.succ)
  plaqEdges := fun p r =>
    match (slabPlaqEquiv N T).symm p with
    | Sum.inl (x, t, q) =>
      let μ := (planeDirs3 q).1
      let ν := (planeDirs3 q).2
      match r with
      | ⟨0, _⟩ => slabLinkEquiv N T (Sum.inl (x, t, μ))
      | ⟨1, _⟩ => slabLinkEquiv N T (Sum.inl (shift3 (by omega) x μ, t, ν))
      | ⟨2, _⟩ => slabLinkEquiv N T (Sum.inl (shift3 (by omega) x ν, t, μ))
      | ⟨3, _⟩ => slabLinkEquiv N T (Sum.inl (x, t, ν))
    | Sum.inr (x, t, μ) =>
      match r with
      | ⟨0, _⟩ => slabLinkEquiv N T (Sum.inl (x, t.castSucc, μ))
      | ⟨1, _⟩ => slabLinkEquiv N T (Sum.inr (shift3 (by omega) x μ, t))
      | ⟨2, _⟩ => slabLinkEquiv N T (Sum.inl (x, t.succ, μ))
      | ⟨3, _⟩ => slabLinkEquiv N T (Sum.inr (x, t))
  plaqSigns := fun _ r =>
    match r with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  plaqClosed := by
    intro p
    cases hp : (slabPlaqEquiv N T).symm p with
    | inl xtq =>
      rcases xtq with ⟨x, t, q⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp only [↓reduceIte, Equiv.symm_apply_apply]
        exact congrArg (fun y => slabSiteEquiv N T (y, t))
          (shift3_comm (by omega) x (planeDirs3 q).1 (planeDirs3 q).2)
      · simp
      · simp
    | inr xtμ =>
      rcases xtμ with ⟨x, t, μ⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- **Exact Temporal-Gauge-Fixed 4D Lattice `slab4DTemporalFixed N hN T hT`:**
    Retains ONLY the `3 N³ (T + 1)` spatial links (with vertices collapsed to `(ℤ/Nℤ)³`).
    Each spatial plaquette is identical to `slab4D`, while each temporal plaquette
    `(x, t, μ)` has edges `(e_bot⁺, e_top⁻, e_bot⁺, e_bot⁻)` whose exact holonomy is
    `U_{x,t,μ} * U_{x,t+1,μ}⁻¹ * U_{x,t,μ} * U_{x,t,μ}⁻¹ = U_{x,t,μ} * U_{x,t+1,μ}⁻¹`,
    matching `slab4D` at `U_time ≡ 1` identically on every plaquette while involving ONLY
    the two adjacent spatial links `(x, t, μ)` and `(x, t + 1, μ)`. -/
def slab4DTemporalFixed (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (_hT : 1 ≤ T) : FiniteLattice where
  V := N ^ 3
  E := 3 * N ^ 3 * (T + 1)
  P := 3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T
  src := fun e => site3Equiv N ((spatialLinkEquiv N T).symm e).1
  dst := fun e =>
    let xtμ := (spatialLinkEquiv N T).symm e
    site3Equiv N (shift3 (by omega) xtμ.1 xtμ.2.2)
  plaqEdges := fun p r =>
    match (slabPlaqEquiv N T).symm p with
    | Sum.inl (x, t, q) =>
      let μ := (planeDirs3 q).1
      let ν := (planeDirs3 q).2
      match r with
      | ⟨0, _⟩ => spatialLinkEquiv N T (x, t, μ)
      | ⟨1, _⟩ => spatialLinkEquiv N T (shift3 (by omega) x μ, t, ν)
      | ⟨2, _⟩ => spatialLinkEquiv N T (shift3 (by omega) x ν, t, μ)
      | ⟨3, _⟩ => spatialLinkEquiv N T (x, t, ν)
    | Sum.inr (x, t, μ) =>
      match r with
      | ⟨0, _⟩ => spatialLinkEquiv N T (x, t.castSucc, μ)
      | ⟨1, _⟩ => spatialLinkEquiv N T (x, t.succ, μ)
      | ⟨2, _⟩ => spatialLinkEquiv N T (x, t.castSucc, μ)
      | ⟨3, _⟩ => spatialLinkEquiv N T (x, t.castSucc, μ)
  plaqSigns := fun p r =>
    match (slabPlaqEquiv N T).symm p with
    | Sum.inl _ =>
      match r with
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => true
      | ⟨2, _⟩ => false
      | ⟨3, _⟩ => false
    | Sum.inr _ =>
      match r with
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => false
      | ⟨2, _⟩ => true
      | ⟨3, _⟩ => false
  plaqClosed := by
    intro p
    cases hp : (slabPlaqEquiv N T).symm p with
    | inl xtq =>
      rcases xtq with ⟨x, t, q⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · simp only [↓reduceIte, Equiv.symm_apply_apply]
        exact congrArg (site3Equiv N)
          (shift3_comm (by omega) x (planeDirs3 q).1 (planeDirs3 q).2)
      · simp
      · simp
    | inr xtμ =>
      rcases xtμ with ⟨x, t, μ⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Combine a spatial link configuration `U_sp` and a temporal link configuration `U_t`
    into a full configuration on `Fin (E₁ + E₂)`. -/
def combineConfig (E₁ E₂ : ℕ) (U₁ : GaugeConfig E₁) (U₂ : GaugeConfig E₂) :
    GaugeConfig (E₁ + E₂) :=
  fun e => Sum.elim U₁ U₂ (finSumFinEquiv.symm e)

/-- Embed a temporal-gauge-fixed spatial configuration `U_sp` into `slab4D N T` by setting
    every temporal link to `1 ∈ SU(2)`. -/
def embedSpatial (N T : ℕ) (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1))) :
    GaugeConfig (3 * N ^ 3 * (T + 1) + N ^ 3 * T) :=
  combineConfig (3 * N ^ 3 * (T + 1)) (N ^ 3 * T) U_sp (fun _ => 1)

lemma continuous_combineConfig (E₁ E₂ : ℕ) :
    Continuous (fun p : GaugeConfig E₁ × GaugeConfig E₂ => combineConfig E₁ E₂ p.1 p.2) := by
  rw [continuous_pi_iff]
  intro e
  cases h : finSumFinEquiv.symm e with
  | inl e₁ =>
    have hfun : (fun p : GaugeConfig E₁ × GaugeConfig E₂ => combineConfig E₁ E₂ p.1 p.2 e) =
        (fun U : GaugeConfig E₁ => U e₁) ∘ Prod.fst := by
      funext p; simp [combineConfig, h]
    rw [hfun]
    exact (continuous_apply e₁).comp continuous_fst
  | inr e₂ =>
    have hfun : (fun p : GaugeConfig E₁ × GaugeConfig E₂ => combineConfig E₁ E₂ p.1 p.2 e) =
        (fun U : GaugeConfig E₂ => U e₂) ∘ Prod.snd := by
      funext p; simp [combineConfig, h]
    rw [hfun]
    exact (continuous_apply e₂).comp continuous_snd

lemma continuous_embedSpatial (N T : ℕ) :
    Continuous (embedSpatial N T) :=
  (continuous_combineConfig (3 * N ^ 3 * (T + 1)) (N ^ 3 * T)).comp
    (continuous_id.prodMk continuous_const)

lemma combineConfig_inl (N T : ℕ) (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1)))
    (U_t : GaugeConfig (N ^ 3 * T)) (xtμ : Site3 N × Fin (T + 1) × Fin 3) :
    combineConfig (3 * N ^ 3 * (T + 1)) (N ^ 3 * T) U_sp U_t
      (slabLinkEquiv N T (Sum.inl xtμ)) = U_sp (spatialLinkEquiv N T xtμ) := by
  simp [combineConfig, slabLinkEquiv]

lemma combineConfig_inr (N T : ℕ) (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1)))
    (U_t : GaugeConfig (N ^ 3 * T)) (xt : Site3 N × Fin T) :
    combineConfig (3 * N ^ 3 * (T + 1)) (N ^ 3 * T) U_sp U_t
      (slabLinkEquiv N T (Sum.inr xt)) = U_t (temporalLinkEquiv N T xt) := by
  simp [combineConfig, slabLinkEquiv]

lemma embedSpatial_inl (N T : ℕ) (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1)))
    (xtμ : Site3 N × Fin (T + 1) × Fin 3) :
    embedSpatial N T U_sp (slabLinkEquiv N T (Sum.inl xtμ)) =
      U_sp (spatialLinkEquiv N T xtμ) :=
  combineConfig_inl N T U_sp (fun _ => 1) xtμ

lemma embedSpatial_inr (N T : ℕ) (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1)))
    (xt : Site3 N × Fin T) :
    embedSpatial N T U_sp (slabLinkEquiv N T (Sum.inr xt)) = 1 :=
  combineConfig_inr N T U_sp (fun _ => 1) xt

/-- **Exact Plaquette-Holonomy Agreement:** every plaquette of `slab4D` at `embedSpatial U_sp`
    has the EXACT same `SU(2)` holonomy as the corresponding plaquette of `slab4DTemporalFixed`
    at `U_sp`. -/
theorem plaqHolonomy_slab4D_embedSpatial (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1)))
    (p : Fin (3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T)) :
    plaqHolonomy (slab4D N hN T hT) (embedSpatial N T U_sp) p =
      plaqHolonomy (slab4DTemporalFixed N hN T hT) U_sp p := by
  obtain ⟨s, rfl⟩ := (slabPlaqEquiv N T).surjective p
  cases s with
  | inl xtq =>
    rcases xtq with ⟨x, t, q⟩
    simp [plaqHolonomy, slab4D, slab4DTemporalFixed, orientedLink, embedSpatial_inl]
  | inr xtμ =>
    rcases xtμ with ⟨x, t, μ⟩
    simp only [plaqHolonomy, slab4D, slab4DTemporalFixed, orientedLink,
      Equiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true,
      embedSpatial_inl, embedSpatial_inr, mul_one, inv_one]
    group

theorem wilsonAction_slab4D_embedSpatial (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1))) :
    wilsonAction β (slab4D N hN T hT) (embedSpatial N T U_sp) =
      wilsonAction β (slab4DTemporalFixed N hN T hT) U_sp := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaqHolonomy_slab4D_embedSpatial]

theorem wilsonBoltzmann_slab4D_embedSpatial (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1))) :
    wilsonBoltzmann β (slab4D N hN T hT) (embedSpatial N T U_sp) =
      wilsonBoltzmann β (slab4DTemporalFixed N hN T hT) U_sp := by
  unfold wilsonBoltzmann
  rw [wilsonAction_slab4D_embedSpatial]

-- ============================================================================
-- Section 2: Exact Temporal-Gauge Reduction on `slab4D N hN T hT`
-- ============================================================================

/-- Splitting `Fin (E₁ + E₂) → SU2` into `(Fin E₁ → SU2) × (Fin E₂ → SU2)` preserves
    the product Haar measure `prodHaarMeasure`. -/
lemma measurePreserving_combineConfig (E₁ E₂ : ℕ) :
    MeasurePreserving (fun p : GaugeConfig E₁ × GaugeConfig E₂ => combineConfig E₁ E₂ p.1 p.2)
      ((prodHaarMeasure E₁ canonicalHaarSU2).prod (prodHaarMeasure E₂ canonicalHaarSU2))
      (prodHaarMeasure (E₁ + E₂) canonicalHaarSU2) := by
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin E₁ ⊕ Fin E₂ => SU2)).symm
        ((Measure.pi fun _ : Fin E₁ => canonicalHaarSU2).prod
          (Measure.pi fun _ : Fin E₂ => canonicalHaarSU2))
        (Measure.pi fun _ : Fin E₁ ⊕ Fin E₂ => canonicalHaarSU2) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin E₁ ⊕ Fin E₂ => canonicalHaarSU2)).symm
  have h2 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (E₁ + E₂) => SU2) finSumFinEquiv)
        (Measure.pi fun _ : Fin E₁ ⊕ Fin E₂ => canonicalHaarSU2)
        (Measure.pi fun _ : Fin (E₁ + E₂) => canonicalHaarSU2) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (E₁ + E₂) => canonicalHaarSU2) finSumFinEquiv
  have hcomp := h2.comp h1
  unfold prodHaarMeasure
  convert hcomp using 1
  funext ⟨U₁, U₂⟩
  funext e
  change Sum.elim U₁ U₂ (finSumFinEquiv.symm e) = _
  simp [MeasurableEquiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.piCongrLeft]
  cases finSumFinEquiv.symm e <;> rfl

/-- Temporal-gauge parallel transporter `g(x, t) = U_t(x, 0) * U_t(x, 1) * ⋯ * U_t(x, t - 1)`. -/
def temporalGaugePath (N T : ℕ) (U_t : GaugeConfig (N ^ 3 * T)) (x : Site3 N) :
    ∀ t : ℕ, t ≤ T → SU2
  | 0, _ => 1
  | t + 1, ht =>
      temporalGaugePath N T U_t x t (Nat.le_of_succ_le ht) *
        U_t (temporalLinkEquiv N T (x, ⟨t, Nat.lt_of_succ_le ht⟩))

/-- Explicit local gauge transformation `temporalGauge N hN T hT U_t` on `slab4D N hN T hT`
    sending every temporal link of `(U_sp, U_t)` to `1 ∈ SU(2)`. -/
def temporalGauge (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (U_t : GaugeConfig (N ^ 3 * T)) : GaugeTransform (slab4D N hN T hT).V :=
  fun v =>
    let xt := (slabSiteEquiv N T).symm v
    temporalGaugePath N T U_t xt.1 xt.2.val (Nat.le_of_lt_succ xt.2.isLt)

/-- Induced gauge action on the spatial links alone by a vertex gauge transformation `g`. -/
def spatialGaugeAction (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (g : GaugeTransform (slab4D N hN T hT).V)
    (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1))) : GaugeConfig (3 * N ^ 3 * (T + 1)) :=
  fun e =>
    let xtμ := (spatialLinkEquiv N T).symm e
    g (slabSiteEquiv N T (xtμ.1, xtμ.2.1)) * U_sp e *
      (g (slabSiteEquiv N T (shift3 (by omega) xtμ.1 xtμ.2.2, xtμ.2.1)))⁻¹

lemma measurePreserving_spatialGaugeAction (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (g : GaugeTransform (slab4D N hN T hT).V) :
    MeasurePreserving (spatialGaugeAction N hN T hT g)
      (prodHaarMeasure (3 * N ^ 3 * (T + 1)) canonicalHaarSU2)
      (prodHaarMeasure (3 * N ^ 3 * (T + 1)) canonicalHaarSU2) := by
  unfold spatialGaugeAction prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ => canonicalHaarSU2) (fun _ => canonicalHaarSU2)
    (fun e => measurePreserving_mul_left_mul_right canonicalHaarSU2 _ _)

/-- **Exact Temporal-Gauge Fixing Identity:** applying `temporalGauge U_t` to
    `combineConfig U_sp U_t` sets every temporal link identically to `1` and acts on the
    spatial links by `spatialGaugeAction (temporalGauge U_t)`. -/
theorem applyGauge_temporalGauge_combineConfig (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (U_sp : GaugeConfig (3 * N ^ 3 * (T + 1))) (U_t : GaugeConfig (N ^ 3 * T)) :
    applyGauge (slab4D N hN T hT) (temporalGauge N hN T hT U_t)
      (combineConfig (3 * N ^ 3 * (T + 1)) (N ^ 3 * T) U_sp U_t) =
      embedSpatial N T (spatialGaugeAction N hN T hT (temporalGauge N hN T hT U_t) U_sp) := by
  funext e
  obtain ⟨s, rfl⟩ := (slabLinkEquiv N T).surjective e
  cases s with
  | inl xtμ =>
    rcases xtμ with ⟨x, t, μ⟩
    simp only [applyGauge, slab4D, Equiv.symm_apply_apply, combineConfig_inl,
      embedSpatial_inl, spatialGaugeAction]
  | inr xt =>
    rcases xt with ⟨x, t⟩
    simp only [applyGauge, slab4D, Equiv.symm_apply_apply, combineConfig_inr, embedSpatial_inr,
      temporalGauge]
    have hsucc :
        temporalGaugePath N T U_t x t.succ.val (Nat.le_of_lt_succ t.succ.isLt) =
          temporalGaugePath N T U_t x t.castSucc.val (Nat.le_of_lt_succ t.castSucc.isLt) *
            U_t (temporalLinkEquiv N T (x, t)) := by
      change temporalGaugePath N T U_t x (t.val + 1) _ =
        temporalGaugePath N T U_t x t.val _ * U_t (temporalLinkEquiv N T (x, t))
      rfl
    rw [hsucc]
    group

/-- **EXACT TEMPORAL-GAUGE REDUCTION INTEGRAL THEOREM:**
    For ANY continuous gauge-invariant observable `H` on `slab4D N hN T hT`, integrating `H`
    against the full 4D product Haar measure equals integrating `H ∘ embedSpatial` against
    the spatial product Haar measure alone. -/
theorem integral_gauge_invariant_slab4D_eq_spatial
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    {H : GaugeConfig (slab4D N hN T hT).E → ℝ} (hH : Continuous H)
    (hInv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      H (applyGauge (slab4D N hN T hT) g U) = H U) :
    ∫ U, H U ∂(prodHaarMeasure (slab4D N hN T hT).E canonicalHaarSU2) =
      ∫ U_sp, H (embedSpatial N T U_sp)
        ∂(prodHaarMeasure (slab4DTemporalFixed N hN T hT).E canonicalHaarSU2) := by
  set E_sp := 3 * N ^ 3 * (T + 1)
  set E_t := N ^ 3 * T
  set μ_sp := prodHaarMeasure E_sp canonicalHaarSU2
  set μ_t := prodHaarMeasure E_t canonicalHaarSU2
  have hmp := measurePreserving_combineConfig E_sp E_t
  have hcomp_cont : Continuous (fun p : GaugeConfig E_sp × GaugeConfig E_t =>
      H (combineConfig E_sp E_t p.1 p.2)) :=
    hH.comp (continuous_combineConfig E_sp E_t)
  have hcomp_int : Integrable (fun p : GaugeConfig E_sp × GaugeConfig E_t =>
      H (combineConfig E_sp E_t p.1 p.2)) (μ_sp.prod μ_t) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcomp_cont.continuousOn
    refine Integrable.of_bound hcomp_cont.measurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => hC p (Set.mem_univ p))
  have h1 :
      ∫ U, H U ∂(prodHaarMeasure (E_sp + E_t) canonicalHaarSU2) =
        ∫ p, H (combineConfig E_sp E_t p.1 p.2) ∂(μ_sp.prod μ_t) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hH.measurable.aestronglyMeasurable
  have h2 :
      ∫ p, H (combineConfig E_sp E_t p.1 p.2) ∂(μ_sp.prod μ_t) =
        ∫ U_t, (∫ U_sp, H (combineConfig E_sp E_t U_sp U_t) ∂μ_sp) ∂μ_t :=
    integral_prod_symm _ hcomp_int
  have hinner : ∀ U_t : GaugeConfig E_t,
      ∫ U_sp, H (combineConfig E_sp E_t U_sp U_t) ∂μ_sp =
        ∫ U_sp, H (embedSpatial N T U_sp) ∂μ_sp := by
    intro U_t
    set g := temporalGauge N hN T hT U_t
    have hpt :
        (fun U_sp : GaugeConfig E_sp => H (combineConfig E_sp E_t U_sp U_t)) =
        fun U_sp => H (embedSpatial N T (spatialGaugeAction N hN T hT g U_sp)) := by
      funext U_sp
      rw [← hInv g (combineConfig E_sp E_t U_sp U_t),
        applyGauge_temporalGauge_combineConfig N hN T hT U_sp U_t]
    rw [hpt]
    have hmp_sp := measurePreserving_spatialGaugeAction N hN T hT g
    have hcont_emb : Continuous (fun U_sp => H (embedSpatial N T U_sp)) :=
      hH.comp (continuous_embedSpatial N T)
    symm
    change ∫ U_sp, H (embedSpatial N T U_sp) ∂(prodHaarMeasure (3 * N ^ 3 * (T + 1)) canonicalHaarSU2) =
      ∫ U_sp, H (embedSpatial N T (spatialGaugeAction N hN T hT g U_sp))
        ∂(prodHaarMeasure (3 * N ^ 3 * (T + 1)) canonicalHaarSU2)
    conv_lhs => rw [← hmp_sp.map_eq]
    exact integral_map hmp_sp.measurable.aemeasurable hcont_emb.measurable.aestronglyMeasurable
  change ∫ U, H U ∂(prodHaarMeasure (E_sp + E_t) canonicalHaarSU2) =
    ∫ U_sp, H (embedSpatial N T U_sp) ∂μ_sp
  rw [h1, h2]
  simp_rw [hinner]
  simp [μ_t]

/-- **Exact Temporal-Gauge Partition Function Equality:**
    `wilsonZ β (slab4D N hN T hT) = wilsonZ β (slab4DTemporalFixed N hN T hT)`. -/
theorem wilsonZ_slab4D_eq_temporalFixed (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T) :
    wilsonZ β (slab4D N hN T hT)
      (prodHaarMeasure (slab4D N hN T hT).E canonicalHaarSU2) =
    wilsonZ β (slab4DTemporalFixed N hN T hT)
      (prodHaarMeasure (slab4DTemporalFixed N hN T hT).E canonicalHaarSU2) := by
  unfold wilsonZ
  rw [integral_gauge_invariant_slab4D_eq_spatial N hN T hT
    (continuous_wilsonBoltzmann β (slab4D N hN T hT))
    (fun g U => wilsonBoltzmann_gauge_invariant β (slab4D N hN T hT) g U)]
  congr 1
  funext U_sp
  exact wilsonBoltzmann_slab4D_embedSpatial β N hN T hT U_sp

/-- **Exact Temporal-Gauge Expectation Equality** for every continuous gauge-invariant observable `F`. -/
theorem wilsonExpect_slab4D_eq_temporalFixed (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    {F : GaugeConfig (slab4D N hN T hT).E → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      F (applyGauge (slab4D N hN T hT) g U) = F U) :
    wilsonExpect β (slab4D N hN T hT)
      (prodHaarMeasure (slab4D N hN T hT).E canonicalHaarSU2) F =
    wilsonExpect β (slab4DTemporalFixed N hN T hT)
      (prodHaarMeasure (slab4DTemporalFixed N hN T hT).E canonicalHaarSU2)
      (F ∘ embedSpatial N T) := by
  unfold wilsonExpect
  rw [wilsonZ_slab4D_eq_temporalFixed β N hN T hT]
  congr 1
  have hred := integral_gauge_invariant_slab4D_eq_spatial N hN T hT
    (H := fun U => F U * wilsonBoltzmann β (slab4D N hN T hT) U)
    (hF.mul (continuous_wilsonBoltzmann β (slab4D N hN T hT)))
    (fun g U => by simp only [hF_inv g U, wilsonBoltzmann_gauge_invariant])
  rw [hred]
  congr 1
  funext U_sp
  simp only [Function.comp_apply, wilsonBoltzmann_slab4D_embedSpatial]

/-- **Exact Temporal-Gauge Covariance Equality** for all continuous gauge-invariant `F, G`:
    `wilsonCovCan β (slab4D N hN T hT) F G = wilsonCovCan β (slab4DTemporalFixed N hN T hT) (F ∘ embedSpatial) (G ∘ embedSpatial)`. -/
theorem wilsonCovCan_slab4D_eq_temporalFixed (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    {F G : GaugeConfig (slab4D N hN T hT).E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      F (applyGauge (slab4D N hN T hT) g U) = F U)
    (hG_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      G (applyGauge (slab4D N hN T hT) g U) = G U) :
    wilsonCovCan β (slab4D N hN T hT) F G =
      wilsonCovCan β (slab4DTemporalFixed N hN T hT)
        (F ∘ embedSpatial N T) (G ∘ embedSpatial N T) := by
  unfold wilsonCovCan
  have hFG := wilsonExpect_slab4D_eq_temporalFixed β N hN T hT
    (F := fun U => F U * G U) (hF.mul hG)
    (fun g U => by simp only [hF_inv g U, hG_inv g U])
  rw [hFG,
      wilsonExpect_slab4D_eq_temporalFixed β N hN T hT hF hF_inv,
      wilsonExpect_slab4D_eq_temporalFixed β N hN T hT hG hG_inv]
  rfl

-- ============================================================================
-- Section 3: Uniform Combinatorial Neighbor Sum Bound `≤ 14` on `slab4DTemporalFixed`
-- ============================================================================

/-- For each spatial direction `μ : Fin 3`, the 2 pairs `(planeIndex, orthogonalDirection)`
    of 3D spatial planes containing `μ`. -/
def incidentPlanes3 : Fin 3 → Fin 2 → Fin 3 × Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => (0, 1)
  | ⟨0, _⟩, ⟨1, _⟩ => (1, 2)
  | ⟨1, _⟩, ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩, ⟨1, _⟩ => (2, 2)
  | ⟨2, _⟩, ⟨0, _⟩ => (1, 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (2, 1)

private lemma exists_incidentPlane3_of_fst (μ : Fin 3) (q : Fin 3) (h : (planeDirs3 q).1 = μ) :
    ∃ k : Fin 2, (incidentPlanes3 μ k).1 = q ∧ (incidentPlanes3 μ k).2 = (planeDirs3 q).2 := by
  fin_cases μ <;> fin_cases q <;> simp [planeDirs3] at h
  all_goals first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩

private lemma exists_incidentPlane3_of_snd (μ : Fin 3) (q : Fin 3) (h : (planeDirs3 q).2 = μ) :
    ∃ k : Fin 2, (incidentPlanes3 μ k).1 = q ∧ (incidentPlanes3 μ k).2 = (planeDirs3 q).1 := by
  fin_cases μ <;> fin_cases q <;> simp [planeDirs3] at h
  all_goals first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩

/-- Explicit 4-element cover of all spatial plaquettes incident to `(x, t, μ)`. -/
def incidentSpatialPlaqMap (N : ℕ) (hN : 3 ≤ N) (T : ℕ)
    (x : Site3 N) (t : Fin (T + 1)) (μ : Fin 3) (kb : Fin 2 × Bool) :
    Fin (3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T) :=
  let qν := incidentPlanes3 μ kb.1
  let y := if kb.2 then x else shift3Back (by omega) x qν.2
  slabPlaqEquiv N T (Sum.inl (y, t, qν.1))

private def isSpatialPlaq (N T : ℕ)
    (p : Fin (3 * N ^ 3 * (T + 1) + 3 * N ^ 3 * T)) : Bool :=
  match (slabPlaqEquiv N T).symm p with
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- **Uniform 4D Temporal-Gauge Neighbor Sum Bound (`≤ 14`):**
    On `slab4DTemporalFixed N hN T hT` (`N ≥ 3`, `T ≥ 1`), every spatial link `i = (x, t, μ)`
    has `∑ j ∈ Finset.univ.erase i, sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j ≤ 14`:
    at most `4` spatial plaquettes × `3` other links (`≤ 12`) plus at most `2` temporal
    2-link plaquettes × `1` other link (`≤ 2`). -/
theorem slab4DTemporalFixed_sum_sharedPlaqCount_le_14
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (i : Fin (slab4DTemporalFixed N hN T hT).E) :
    ∑ j ∈ Finset.univ.erase i, sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j ≤ 14 := by
  let L := slab4DTemporalFixed N hN T hT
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
            rw [SU2WilsonConditionalExpectationOperator.sharedPlaqCount, Finset.card_filter]
            rfl
      _ = ∑ p : Fin L.P,
            ∑ j ∈ Finset.univ.erase i,
              if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0 :=
            Finset.sum_comm
  rw [hrew]
  -- Bound each plaquette's contribution: ≤ 3 if spatial, ≤ 1 if temporal
  have hterm :
      ∀ p : Fin L.P,
        (∑ j ∈ Finset.univ.erase i,
            if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0) ≤
          if plaqHasLink L p i = true then (if isSpatialPlaq N T p then 3 else 1) else 0 := by
    intro p
    cases hpi : plaqHasLink L p i
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      have hcard_eq :
          (∑ j ∈ Finset.univ.erase i, if plaqHasLink L p j = true then 1 else 0) =
            ((Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true)).card := by
        rw [Finset.card_filter]
      rw [hcard_eq]
      cases hp : (slabPlaqEquiv N T).symm p with
      | inl xtq =>
        have hsp : isSpatialPlaq N T p = true := by simp [isSpatialPlaq, hp]
        rw [hsp, if_pos rfl]
        let edgeSet : Finset (Fin L.E) :=
          (Finset.univ : Finset (Fin 4)).image (fun r => L.plaqEdges p r)
        have hsub :
            (Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true) ⊆
              edgeSet.erase i := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hj_er, hj_has⟩
          rcases (plaqHasLink_iff_exists L p j).mp hj_has with ⟨r, hr⟩
          exact Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hj_er).1, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩⟩
        have hi_mem : i ∈ edgeSet := by
          rcases (plaqHasLink_iff_exists L p i).mp hpi with ⟨r, hr⟩
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
        have hcard : edgeSet.card ≤ 4 := le_trans Finset.card_image_le (by simp)
        calc
          ((Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true)).card
              ≤ (edgeSet.erase i).card := Finset.card_le_card hsub
          _ = edgeSet.card - 1 := Finset.card_erase_of_mem hi_mem
          _ ≤ 3 := by omega
      | inr xtμ =>
        rcases xtμ with ⟨y, s, ν⟩
        have hsp : isSpatialPlaq N T p = false := by simp [isSpatialPlaq, hp]
        rw [hsp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        let e0 : Fin L.E := spatialLinkEquiv N T (y, s.castSucc, ν)
        let e1 : Fin L.E := spatialLinkEquiv N T (y, s.succ, ν)
        let edgeSet : Finset (Fin L.E) := {e0, e1}
        have hedges : ∀ r : Fin 4, L.plaqEdges p r ∈ edgeSet := by
          intro r
          fin_cases r
          · simp only [L, slab4DTemporalFixed, hp, edgeSet, e0, e1]
            exact Finset.mem_insert_self _ _
          · simp only [L, slab4DTemporalFixed, hp, edgeSet, e0, e1]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · simp only [L, slab4DTemporalFixed, hp, edgeSet, e0, e1]
            exact Finset.mem_insert_self _ _
          · simp only [L, slab4DTemporalFixed, hp, edgeSet, e0, e1]
            exact Finset.mem_insert_self _ _
        have hsub :
            (Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true) ⊆
              edgeSet.erase i := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hj_er, hj_has⟩
          rcases (plaqHasLink_iff_exists L p j).mp hj_has with ⟨r, hr⟩
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj_er).1, hr ▸ hedges r⟩
        have hi_mem : i ∈ edgeSet := by
          rcases (plaqHasLink_iff_exists L p i).mp hpi with ⟨r, hr⟩
          exact hr ▸ hedges r
        have hcard : edgeSet.card ≤ 2 := Finset.card_le_two
        calc
          ((Finset.univ.erase i).filter (fun j => plaqHasLink L p j = true)).card
              ≤ (edgeSet.erase i).card := Finset.card_le_card hsub
          _ = edgeSet.card - 1 := Finset.card_erase_of_mem hi_mem
          _ ≤ 1 := by omega
  have hsum_le :
      (∑ p : Fin L.P,
          ∑ j ∈ Finset.univ.erase i,
            if (plaqHasLink L p i && plaqHasLink L p j) = true then 1 else 0) ≤
        ∑ p : Fin L.P,
          if plaqHasLink L p i = true then (if isSpatialPlaq N T p then 3 else 1) else 0 :=
    Finset.sum_le_sum fun p _ => hterm p
  -- Split into spatial plaquettes (≤ 4) and temporal plaquettes (≤ 2)
  set x : Site3 N := ((spatialLinkEquiv N T).symm i).1
  set t : Fin (T + 1) := ((spatialLinkEquiv N T).symm i).2.1
  set μ : Fin 3 := ((spatialLinkEquiv N T).symm i).2.2
  have hi_eq : i = spatialLinkEquiv N T (x, t, μ) := ((spatialLinkEquiv N T).apply_symm_apply i).symm
  have hsplit :
      (∑ p : Fin L.P,
          if plaqHasLink L p i = true then (if isSpatialPlaq N T p then 3 else 1) else 0) =
        3 * (Finset.univ.filter (fun p : Fin L.P =>
              plaqHasLink L p i = true ∧ isSpatialPlaq N T p = true)).card +
          (Finset.univ.filter (fun p : Fin L.P =>
              plaqHasLink L p i = true ∧ isSpatialPlaq N T p = false)).card := by
    have hpt : ∀ p : Fin L.P,
        (if plaqHasLink L p i = true then (if isSpatialPlaq N T p then 3 else 1) else 0) =
          3 * (if plaqHasLink L p i = true ∧ isSpatialPlaq N T p = true then 1 else 0) +
            (if plaqHasLink L p i = true ∧ isSpatialPlaq N T p = false then 1 else 0) := by
      intro p
      cases plaqHasLink L p i <;> cases isSpatialPlaq N T p <;> simp
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.card_filter, Finset.card_filter]
  -- Count spatial plaquettes incident to `i`: ≤ 4
  have hsp_card :
      (Finset.univ.filter (fun p : Fin L.P =>
        plaqHasLink L p i = true ∧ isSpatialPlaq N T p = true)).card ≤ 4 := by
    let cover : Finset (Fin L.P) :=
      (Finset.univ : Finset (Fin 2 × Bool)).image (incidentSpatialPlaqMap N hN T x t μ)
    have hsub :
        Finset.univ.filter (fun p : Fin L.P =>
          plaqHasLink L p i = true ∧ isSpatialPlaq N T p = true) ⊆ cover := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hhas, hsp⟩
      cases hpeq : (slabPlaqEquiv N T).symm p with
      | inr _ => simp [isSpatialPlaq, hpeq] at hsp
      | inl ytq =>
        rcases ytq with ⟨y, s, q⟩
        have hp_eq : p = slabPlaqEquiv N T (Sum.inl (y, s, q)) := by
          rw [← hpeq, Equiv.apply_symm_apply]
        have hcases :
            (y, s, (planeDirs3 q).1) = (x, t, μ) ∨
            (shift3 (by omega) y (planeDirs3 q).1, s, (planeDirs3 q).2) = (x, t, μ) ∨
            (shift3 (by omega) y (planeDirs3 q).2, s, (planeDirs3 q).1) = (x, t, μ) ∨
            (y, s, (planeDirs3 q).2) = (x, t, μ) := by
          rw [plaqHasLink_eq_true_iff, hi_eq] at hhas
          simp only [L, slab4DTemporalFixed, hpeq] at hhas
          rcases hhas with h0 | h1 | h2 | h3
          · exact Or.inl ((spatialLinkEquiv N T).injective h0)
          · exact Or.inr (Or.inl ((spatialLinkEquiv N T).injective h1))
          · exact Or.inr (Or.inr (Or.inl ((spatialLinkEquiv N T).injective h2)))
          · exact Or.inr (Or.inr (Or.inr ((spatialLinkEquiv N T).injective h3)))
        have hmem_of :
            ∀ (k : Fin 2) (b : Bool),
              (incidentPlanes3 μ k).1 = q → s = t →
              (if b then x else shift3Back (by omega) x (incidentPlanes3 μ k).2) = y →
              p ∈ cover := by
          intro k b hq hst hy
          refine Finset.mem_image.mpr ⟨(k, b), Finset.mem_univ _, ?_⟩
          simp only [incidentSpatialPlaqMap, hq, hy, ← hst, ← hp_eq]
        rcases hcases with h0 | h1 | h2 | h3
        · rcases Prod.mk.inj h0 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hdir⟩
          rcases exists_incidentPlane3_of_fst μ q hdir with ⟨k, hq, _⟩
          exact hmem_of k true hq hst hyx.symm
        · rcases Prod.mk.inj h1 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hdir⟩
          rcases exists_incidentPlane3_of_snd μ q hdir with ⟨k, hq, hν⟩
          refine hmem_of k false hq hst ?_
          simp only [Bool.false_eq_true, ↓reduceIte, hν, ← hyx]
          exact shift3Back_shift3 (by omega) y (planeDirs3 q).1
        · rcases Prod.mk.inj h2 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hdir⟩
          rcases exists_incidentPlane3_of_fst μ q hdir with ⟨k, hq, hν⟩
          refine hmem_of k false hq hst ?_
          simp only [Bool.false_eq_true, ↓reduceIte, hν, ← hyx]
          exact shift3Back_shift3 (by omega) y (planeDirs3 q).2
        · rcases Prod.mk.inj h3 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hdir⟩
          rcases exists_incidentPlane3_of_snd μ q hdir with ⟨k, hq, _⟩
          exact hmem_of k true hq hst hyx.symm
    calc
      (Finset.univ.filter (fun p : Fin L.P =>
        plaqHasLink L p i = true ∧ isSpatialPlaq N T p = true)).card
          ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 2 × Bool)).card := Finset.card_image_le
      _ = 4 := by simp
  -- Count temporal plaquettes incident to `i`: ≤ 2
  have htmp_card :
      (Finset.univ.filter (fun p : Fin L.P =>
        plaqHasLink L p i = true ∧ isSpatialPlaq N T p = false)).card ≤ 2 := by
    let p_up : Fin L.P :=
      slabPlaqEquiv N T (Sum.inr (x, ⟨min t.val (T - 1), by omega⟩, μ))
    let p_dn : Fin L.P :=
      slabPlaqEquiv N T (Sum.inr (x, ⟨min (t.val - 1) (T - 1), by omega⟩, μ))
    let cover : Finset (Fin L.P) := {p_up, p_dn}
    have hsub :
        Finset.univ.filter (fun p : Fin L.P =>
          plaqHasLink L p i = true ∧ isSpatialPlaq N T p = false) ⊆ cover := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hhas, hsp⟩
      cases hpeq : (slabPlaqEquiv N T).symm p with
      | inl _ => simp [isSpatialPlaq, hpeq] at hsp
      | inr ysν =>
        rcases ysν with ⟨y, s, ν⟩
        have hp_eq : p = slabPlaqEquiv N T (Sum.inr (y, s, ν)) := by
          rw [← hpeq, Equiv.apply_symm_apply]
        rw [plaqHasLink_eq_true_iff, hi_eq] at hhas
        simp only [L, slab4DTemporalFixed, hpeq] at hhas
        have hcases : (y, s.castSucc, ν) = (x, t, μ) ∨ (y, s.succ, ν) = (x, t, μ) := by
          rcases hhas with h0 | h1 | h2 | h3
          · exact Or.inl ((spatialLinkEquiv N T).injective h0)
          · exact Or.inr ((spatialLinkEquiv N T).injective h1)
          · exact Or.inl ((spatialLinkEquiv N T).injective h2)
          · exact Or.inl ((spatialLinkEquiv N T).injective h3)
        rcases hcases with h0 | h1
        · rcases Prod.mk.inj h0 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hνμ⟩
          have hs_val : s.val = min t.val (T - 1) := by
            have hs_eq : s.val = t.val := congrArg Fin.val hst
            have hs_lt : s.val < T := s.isLt
            omega
          have hs_fin : s = ⟨min t.val (T - 1), by omega⟩ := Fin.ext hs_val
          have hp_up : p = p_up := by rw [hp_eq, hyx, hνμ, hs_fin]
          simp [cover, hp_up]
        · rcases Prod.mk.inj h1 with ⟨hyx, h2⟩
          rcases Prod.mk.inj h2 with ⟨hst, hνμ⟩
          have hs_val : s.val = min (t.val - 1) (T - 1) := by
            have hs_eq : s.val + 1 = t.val := congrArg Fin.val hst
            have hs_lt : s.val < T := s.isLt
            omega
          have hs_fin : s = ⟨min (t.val - 1) (T - 1), by omega⟩ := Fin.ext hs_val
          have hp_dn : p = p_dn := by rw [hp_eq, hyx, hνμ, hs_fin]
          simp [cover, hp_dn]
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  omega

-- ============================================================================
-- Section 4: Exact Staple-Sum & `2×` Sharper `S³` Single-Link Contraction on `slab4DTemporalFixed`
-- ============================================================================

/-- Oriented unit-quaternion staple of plaquette `p` relative to spatial link `i` on
    `slab4DTemporalFixed N hN T hT`. -/
def tempPlaqStaple (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (p : Fin (slab4DTemporalFixed N hN T hT).P)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) : SU2 :=
  match (slabPlaqEquiv N T).symm p with
  | Sum.inl _ => plaqStaple (slab4DTemporalFixed N hN T hT) p i U
  | Sum.inr (x, t, μ) =>
    if spatialLinkEquiv N T (x, t.castSucc, μ) = i then
      (U (spatialLinkEquiv N T (x, t.succ, μ)))⁻¹
    else if spatialLinkEquiv N T (x, t.succ, μ) = i then
      (U (spatialLinkEquiv N T (x, t.castSucc, μ)))⁻¹
    else 1

private lemma spatialPlaq_edges_injective (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (p : Fin (slab4DTemporalFixed N hN T hT).P)
    (xtq : Site3 N × Fin (T + 1) × Fin 3)
    (hp : (slabPlaqEquiv N T).symm p = Sum.inl xtq) :
    Function.Injective ((slab4DTemporalFixed N hN T hT).plaqEdges p) := by
  rcases xtq with ⟨x, t, q⟩
  set μ := (planeDirs3 q).1
  set ν := (planeDirs3 q).2
  have hμν : μ ≠ ν := planeDirs3_fst_ne_snd q
  have hshift_μ : shift3 (by omega) x μ ≠ x := shift3_ne_self (by omega) x μ
  have hshift_ν : shift3 (by omega) x ν ≠ x := shift3_ne_self (by omega) x ν
  intro r₁ r₂ h
  simp only [slab4DTemporalFixed, hp] at h
  fin_cases r₁ <;> fin_cases r₂
  · rfl
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h))
  · exfalso; exact hshift_ν (congrArg Prod.fst ((spatialLinkEquiv N T).injective h)).symm
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h))
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h)).symm
  · rfl
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h)).symm
  · exfalso; exact hshift_μ (congrArg Prod.fst ((spatialLinkEquiv N T).injective h))
  · exfalso; exact hshift_ν (congrArg Prod.fst ((spatialLinkEquiv N T).injective h))
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h))
  · rfl
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h))
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h)).symm
  · exfalso; exact hshift_μ (congrArg Prod.fst ((spatialLinkEquiv N T).injective h)).symm
  · exfalso; exact hμν (congrArg (fun a => a.2.2) ((spatialLinkEquiv N T).injective h)).symm
  · rfl

private lemma halfTr_oriented_mul_aux (u s : SU2) (sign : Bool) :
    halfTr ((if sign then u else u⁻¹) * s) =
      (u.val * (if sign then s else s⁻¹).val).re := by
  cases sign with
  | true => simp [halfTr]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← halfTr_inv (u⁻¹ * s), mul_inv_rev, inv_inv, halfTr_mul_comm]
    simp [halfTr]

/-- Exact staple factorization of every plaquette (both 4-link spatial and 2-link temporal)
    on `slab4DTemporalFixed N hN T hT`. -/
theorem halfTr_plaqHolonomy_slab4DTemporalFixed_update
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (p : Fin (slab4DTemporalFixed N hN T hT).P)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    (hp : plaqHasLink (slab4DTemporalFixed N hN T hT) p i = true)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (u : SU2) :
    halfTr (plaqHolonomy (slab4DTemporalFixed N hN T hT) (Function.update U i u) p) =
      (u.val * (tempPlaqStaple N hN T hT p i U).val).re := by
  let L := slab4DTemporalFixed N hN T hT
  cases hpeq : (slabPlaqEquiv N T).symm p with
  | inl xtq =>
    have hinj := spatialPlaq_edges_injective N hN T hT p xtq hpeq
    have h01 : L.plaqEdges p 0 ≠ L.plaqEdges p 1 := fun h => absurd (hinj h) (by decide)
    have h02 : L.plaqEdges p 0 ≠ L.plaqEdges p 2 := fun h => absurd (hinj h) (by decide)
    have h03 : L.plaqEdges p 0 ≠ L.plaqEdges p 3 := fun h => absurd (hinj h) (by decide)
    have h12 : L.plaqEdges p 1 ≠ L.plaqEdges p 2 := fun h => absurd (hinj h) (by decide)
    have h13 : L.plaqEdges p 1 ≠ L.plaqEdges p 3 := fun h => absurd (hinj h) (by decide)
    have h23 : L.plaqEdges p 2 ≠ L.plaqEdges p 3 := fun h => absurd (hinj h) (by decide)
    have horient_ne : ∀ (e : Fin L.E) (s : Bool), e ≠ i →
        orientedLink (Function.update U i u) e s = orientedLink U e s := by
      intro e s hne; simp [orientedLink, Function.update_of_ne hne]
    have horient_eq : ∀ (s : Bool),
        orientedLink (Function.update U i u) i s = if s then u else u⁻¹ := by
      intro s; simp [orientedLink]
    have hstaple : tempPlaqStaple N hN T hT p i U = plaqStaple L p i U := by
      simp [tempPlaqStaple, hpeq, L]
    rw [hstaple]
    rcases (plaqHasLink_eq_true_iff L p i).mp hp with h0 | h1 | h2 | h3
    · have h1' : L.plaqEdges p 1 ≠ i := by rw [← h0]; exact h01.symm
      have h2' : L.plaqEdges p 2 ≠ i := by rw [← h0]; exact h02.symm
      have h3' : L.plaqEdges p 3 ≠ i := by rw [← h0]; exact h03.symm
      unfold plaqHolonomy plaqStaple
      rw [if_pos h0, horient_ne _ _ h1', horient_ne _ _ h2', horient_ne _ _ h3', h0, horient_eq]
      rw [mul_assoc, mul_assoc, ← mul_assoc (orientedLink U (L.plaqEdges p 1) _)]
      exact halfTr_oriented_mul_aux u _ (L.plaqSigns p 0)
    · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h1]; exact h01
      have h2' : L.plaqEdges p 2 ≠ i := by rw [← h1]; exact h12.symm
      have h3' : L.plaqEdges p 3 ≠ i := by rw [← h1]; exact h13.symm
      unfold plaqHolonomy plaqStaple
      rw [if_neg h0', if_pos h1, horient_ne _ _ h0', horient_ne _ _ h2', horient_ne _ _ h3', h1,
        horient_eq]
      have hcyc :
          orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
            (if L.plaqSigns p 1 then u else u⁻¹) *
            orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2) *
            orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3) =
          orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
            ((if L.plaqSigns p 1 then u else u⁻¹) *
              (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2) *
                orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))) := by
        simp [mul_assoc]
      rw [hcyc, halfTr_mul_comm, mul_assoc]
      exact halfTr_oriented_mul_aux u _ (L.plaqSigns p 1)
    · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h2]; exact h02
      have h1' : L.plaqEdges p 1 ≠ i := by rw [← h2]; exact h12
      have h3' : L.plaqEdges p 3 ≠ i := by rw [← h2]; exact h23.symm
      unfold plaqHolonomy plaqStaple
      rw [if_neg h0', if_neg h1', if_pos h2, horient_ne _ _ h0', horient_ne _ _ h1',
        horient_ne _ _ h3', h2, horient_eq]
      have hcyc :
          orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
            orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1) *
            (if L.plaqSigns p 2 then u else u⁻¹) *
            orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3) =
          (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
            orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1)) *
            ((if L.plaqSigns p 2 then u else u⁻¹) *
              orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)) := by
        simp [mul_assoc]
      rw [hcyc, halfTr_mul_comm, mul_assoc, ← mul_assoc (orientedLink U (L.plaqEdges p 3) _)]
      exact halfTr_oriented_mul_aux u _ (L.plaqSigns p 2)
    · have h0' : L.plaqEdges p 0 ≠ i := by rw [← h3]; exact h03
      have h1' : L.plaqEdges p 1 ≠ i := by rw [← h3]; exact h13
      have h2' : L.plaqEdges p 2 ≠ i := by rw [← h3]; exact h23
      unfold plaqHolonomy plaqStaple
      rw [if_neg h0', if_neg h1', if_neg h2', if_pos h3, horient_ne _ _ h0', horient_ne _ _ h1',
        horient_ne _ _ h2', h3, horient_eq]
      rw [halfTr_mul_comm]
      exact halfTr_oriented_mul_aux u _ (L.plaqSigns p 3)
  | inr xtμ =>
    rcases xtμ with ⟨x, t, μ⟩
    let e0 : Fin (slab4DTemporalFixed N hN T hT).E := spatialLinkEquiv N T (x, t.castSucc, μ)
    let e1 : Fin (slab4DTemporalFixed N hN T hT).E := spatialLinkEquiv N T (x, t.succ, μ)
    have h01 : e0 ≠ e1 := by
      intro h
      have hpair := (spatialLinkEquiv N T).injective h
      have ht : t.castSucc = t.succ := congrArg (fun a => a.2.1) hpair
      have hval := congrArg Fin.val ht
      simp at hval
    have hhol :
        plaqHolonomy L (Function.update U i u) p =
          Function.update U i u e0 * (Function.update U i u e1)⁻¹ := by
      unfold plaqHolonomy orientedLink
      simp only [L, slab4DTemporalFixed, hpeq, ↓reduceIte, Bool.false_eq_true, e0, e1]
      group
    rw [hhol]
    rw [plaqHasLink_eq_true_iff] at hp
    simp only [slab4DTemporalFixed, hpeq] at hp
    have hor : e0 = i ∨ e1 = i := by
      rcases hp with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr h1
      · exact Or.inl h2
      · exact Or.inl h3
    rcases hor with rfl | rfl
    · have hupd1 : Function.update U e0 u e1 = U e1 := Function.update_of_ne h01.symm u U
      rw [Function.update_self, hupd1]
      simp only [tempPlaqStaple, hpeq, e0, e1, ↓reduceIte, halfTr, SU2.val_mul]
    · have hupd0 : Function.update U e1 u e0 = U e0 := Function.update_of_ne h01 u U
      have htne : t.castSucc ≠ t.succ := fun h => by have := congrArg Fin.val h; simp at this
      rw [Function.update_self, hupd0]
      simp only [tempPlaqStaple, hpeq, e0, e1, ↓reduceIte]
      rw [← halfTr_inv (U e0 * u⁻¹), mul_inv_rev, inv_inv]
      simp [halfTr, e0, htne]

private lemma tempPlaqStaple_update_of_not_uses
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (p : Fin (slab4DTemporalFixed N hN T hT).P)
    (i j : Fin (slab4DTemporalFixed N hN T hT).E)
    (hno : plaqHasLink (slab4DTemporalFixed N hN T hT) p j = false)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (v : SU2) :
    tempPlaqStaple N hN T hT p i (Function.update U j v) =
      tempPlaqStaple N hN T hT p i U := by
  have hne := (plaqUsesLink_eq_false_iff (slab4DTemporalFixed N hN T hT) p j).mp hno
  cases hpeq : (slabPlaqEquiv N T).symm p with
  | inl _ =>
    simp only [tempPlaqStaple, hpeq]
    rcases hne with ⟨h0, h1, h2, h3⟩
    unfold plaqStaple orientedLink
    simp only [Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3]
  | inr xtμ =>
    rcases xtμ with ⟨x, t, μ⟩
    simp only [slab4DTemporalFixed, hpeq] at hne
    rcases hne with ⟨h0, h1, _, _⟩
    simp only [tempPlaqStaple, hpeq]
    split_ifs
    · exact congrArg Inv.inv (Function.update_of_ne (f := U) h1 v)
    · exact congrArg Inv.inv (Function.update_of_ne (f := U) h0 v)
    · rfl

/-- Total quaternion staple sum `W_i(U)` on `slab4DTemporalFixed N hN T hT`. -/
def tempLinkStapleSum (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) : Quaternion ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink (slab4DTemporalFixed N hN T hT) p i),
    β • (tempPlaqStaple N hN T hT p i U).val

private lemma quaternion_re_sum_aux {α : Type*} (s : Finset α) (f : α → Quaternion ℝ) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.re_add, ih]

private lemma plaqHolonomy_update_of_not_has_aux (L : FiniteLattice) (p : Fin L.P) (i : Fin L.E)
    (hno : plaqHasLink L p i = false) (U : GaugeConfig L.E) (u : SU2) :
    plaqHolonomy L (Function.update U i u) p = plaqHolonomy L U p := by
  rcases (plaqUsesLink_eq_false_iff L p i).mp hno with ⟨h0, h1, h2, h3⟩
  unfold plaqHolonomy orientedLink
  simp [Function.update_of_ne h0, Function.update_of_ne h1,
    Function.update_of_ne h2, Function.update_of_ne h3]

/-- Exact `tiltedExpect` representation of `condExpectLink` on `slab4DTemporalFixed`. -/
theorem condExpectLink_slab4DTemporalFixed_eq_tiltedExpect
    (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (i : Fin (slab4DTemporalFixed N hN T hT).E)
    (f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) :
    condExpectLink β (slab4DTemporalFixed N hN T hT) i f U =
      tiltedExpect (tempLinkStapleSum β N hN T hT i U) (fun u => f (Function.update U i u)) := by
  let L := slab4DTemporalFixed N hN T hT
  have hmul_re : ∀ u : SU2,
      (u.val * tempLinkStapleSum β N hN T hT i U).re =
        β * ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
          halfTr (plaqHolonomy L (Function.update U i u) p) := by
    intro u
    unfold tempLinkStapleSum
    rw [Finset.mul_sum, quaternion_re_sum_aux, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hhas : plaqHasLink L p i = true := (Finset.mem_filter.mp hp).2
    rw [mul_smul_comm, Quaternion.re_smul, smul_eq_mul,
      halfTr_plaqHolonomy_slab4DTemporalFixed_update N hN T hT p i hhas U u]
  set C_off : ℝ :=
    β * ∑ p ∈ Finset.univ.filter (fun p => ¬plaqHasLink L p i = true),
      halfTr (plaqHolonomy L U p)
  have hboltz : ∀ u : SU2,
      wilsonBoltzmann β L (Function.update U i u) =
        Real.exp C_off * Real.exp ((u.val * tempLinkStapleSum β N hN T hT i U).re) := by
    intro u
    unfold wilsonBoltzmann wilsonAction
    rw [← Real.exp_add]
    congr 1
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.P)))
      (p := fun p => plaqHasLink L p i = true)
      (f := fun p => halfTr (plaqHolonomy L (Function.update U i u) p))).symm
    rw [hsplit, mul_add, add_comm]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hfalse : plaqHasLink L p i = false :=
        Bool.eq_false_iff.mpr (Finset.mem_filter.mp hp).2
      rw [plaqHolonomy_update_of_not_has_aux L p i hfalse U u]
    · exact (hmul_re u).symm
  unfold condExpectLink condZLink tiltedExpect tiltedZ
  have hnum :
      (∫ u, f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) =
        Real.exp C_off *
          ∫ u, f (Function.update U i u) *
            Real.exp ((u.val * tempLinkStapleSum β N hN T hT i U).re) ∂canonicalHaarSU2 := by
    have hpt :
        (fun u : SU2 => f (Function.update U i u) * wilsonBoltzmann β L (Function.update U i u)) =
        fun u => Real.exp C_off *
          (f (Function.update U i u) *
            Real.exp ((u.val * tempLinkStapleSum β N hN T hT i U).re)) := by
      funext u; rw [hboltz u]; ring
    rw [hpt, integral_const_mul]
  have hden :
      (∫ u, wilsonBoltzmann β L (Function.update U i u) ∂canonicalHaarSU2) =
        Real.exp C_off *
          ∫ u, Real.exp ((u.val * tempLinkStapleSum β N hN T hT i U).re) ∂canonicalHaarSU2 := by
    have hpt :
        (fun u : SU2 => wilsonBoltzmann β L (Function.update U i u)) =
        fun u => Real.exp C_off * Real.exp ((u.val * tempLinkStapleSum β N hN T hT i U).re) := by
      funext u; exact hboltz u
    rw [hpt, integral_const_mul]
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (Real.exp_pos C_off).ne'

private lemma abs_tiltedExpect_le_aux (W : Quaternion ℝ) {h : SU2 → ℝ} (hh : Continuous h)
    {C : ℝ} (hC : ∀ u : SU2, |h u| ≤ C) :
    |tiltedExpect W h| ≤ C := by
  have hZpos : 0 < tiltedZ W := tiltedZ_pos W
  unfold tiltedExpect
  rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
  have hint_abs : Integrable (fun u : SU2 => |h u * Real.exp ((u.val * W).re)|) canonicalHaarSU2 :=
    ((hh.mul (continuous_tiltedWeight W)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun u : SU2 => C * Real.exp ((u.val * W).re)) canonicalHaarSU2 :=
    (continuous_const.mul (continuous_tiltedWeight W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    |∫ u, h u * Real.exp ((u.val * W).re) ∂canonicalHaarSU2|
        ≤ ∫ u, |h u * Real.exp ((u.val * W).re)| ∂canonicalHaarSU2 := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm
              (f := fun u : SU2 => h u * Real.exp ((u.val * W).re)) (μ := canonicalHaarSU2))
    _ ≤ ∫ u, C * Real.exp ((u.val * W).re) ∂canonicalHaarSU2 := by
          refine integral_mono hint_abs hint_rhs fun u => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le
    _ = C * tiltedZ W := by rw [integral_const_mul]; rfl

/-- **Exact `2×` Sharper `S³` Single-Link Dobrushin Contraction on `slab4DTemporalFixed`:**
    for every `i ≠ j` and continuous `f`:
      `linkOsc (condExpectLink β (slab4DTemporalFixed N hN T hT) i f) j ≤ linkOsc f j + ((|β| / 2) * (sharedPlaqCount ... i j : ℝ)) * linkOsc f i`. -/
theorem linkOsc_condExpectLink_ne_slab4DTemporalFixed
    (β : ℝ) (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    {i j : Fin (slab4DTemporalFixed N hN T hT).E} (hij : i ≠ j)
    {f : GaugeConfig (slab4DTemporalFixed N hN T hT).E → ℝ} (hf : Continuous f) :
    linkOsc (condExpectLink β (slab4DTemporalFixed N hN T hT) i f) j ≤
      linkOsc f j +
        ((|β| / 2) * (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ)) * linkOsc f i := by
  let L := slab4DTemporalFixed N hN T hT
  refine linkOsc_le_of_forall j fun U u v => ?_
  set U₁ := Function.update U j u
  set U₂ := Function.update U j v
  set W₁ := tempLinkStapleSum β N hN T hT i U₁
  set W₂ := tempLinkStapleSum β N hN T hT i U₂
  set g₁ : SU2 → ℝ := fun w => f (Function.update U₁ i w)
  set g₂ : SU2 → ℝ := fun w => f (Function.update U₂ i w)
  have hg₁_cont : Continuous g₁ := hf.comp (continuous_update_link i U₁)
  have hg₂_cont : Continuous g₂ := hf.comp (continuous_update_link i U₂)
  rw [condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₁,
      condExpectLink_slab4DTemporalFixed_eq_tiltedExpect β N hN T hT i f U₂]
  have htri :
      |tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂| ≤
        |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| + |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| := by
    have hsplit : tiltedExpect W₁ g₁ - tiltedExpect W₂ g₂ =
        (tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂) + (tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂) := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  have hterm1 : |tiltedExpect W₁ g₁ - tiltedExpect W₁ g₂| ≤ linkOsc f j := by
    rw [← tiltedExpect_sub W₁ hg₁_cont hg₂_cont]
    refine abs_tiltedExpect_le_aux W₁ (hg₁_cont.sub hg₂_cont) fun w => ?_
    change |g₁ w - g₂ w| ≤ linkOsc f j
    dsimp only [g₁, g₂, U₁, U₂]
    rw [Function.update_comm hij.symm u w U, Function.update_comm hij.symm v w U]
    exact abs_sub_update_le_linkOsc hf j (Function.update U i w) u v
  have hnorm : Real.sqrt (W₁ - W₂).normSq ≤ 2 * |β| * (sharedPlaqCount L i j : ℝ) := by
    have hsqrt : Real.sqrt (W₁ - W₂).normSq = ‖W₁ - W₂‖ := by
      rw [Quaternion.normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg _)]
    rw [hsqrt]
    have hdiff :
        W₁ - W₂ =
          ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
            β • ((tempPlaqStaple N hN T hT p i U₁).val - (tempPlaqStaple N hN T hT p i U₂).val) := by
      unfold W₁ W₂ tempLinkStapleSum
      rw [← Finset.sum_sub_distrib]
      have hfilt :
          Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i && plaqHasLink L p j) =
            (Finset.univ.filter (fun p : Fin L.P => plaqHasLink L p i = true)).filter
              (fun p : Fin L.P => plaqHasLink L p j = true) := by
        ext p; simp [Bool.and_eq_true]
      have hsub_smul :
          ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
            (β • (tempPlaqStaple N hN T hT p i U₁).val -
              β • (tempPlaqStaple N hN T hT p i U₂).val) =
          ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i),
            β • ((tempPlaqStaple N hN T hT p i U₁).val -
              (tempPlaqStaple N hN T hT p i U₂).val) :=
        Finset.sum_congr rfl fun p _ => (smul_sub β _ _).symm
      rw [hsub_smul, hfilt]
      symm
      refine Finset.sum_filter_of_ne fun p _ hne => ?_
      by_contra hnot
      have hfalse : plaqHasLink L p j = false := Bool.eq_false_iff.mpr hnot
      have h1 := tempPlaqStaple_update_of_not_uses N hN T hT p i j hfalse U u
      have h2 := tempPlaqStaple_update_of_not_uses N hN T hT p i j hfalse U v
      exact hne (by simp [U₁, U₂, h1, h2])
    rw [hdiff]
    calc
      ‖∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
          β • ((tempPlaqStaple N hN T hT p i U₁).val -
            (tempPlaqStaple N hN T hT p i U₂).val)‖
          ≤ ∑ p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
              ‖β • ((tempPlaqStaple N hN T hT p i U₁).val -
                (tempPlaqStaple N hN T hT p i U₂).val)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j),
              (2 * |β|) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hsub : ‖(tempPlaqStaple N hN T hT p i U₁).val -
                (tempPlaqStaple N hN T hT p i U₂).val‖ ≤ 2 := by
              calc
                ‖(tempPlaqStaple N hN T hT p i U₁).val -
                    (tempPlaqStaple N hN T hT p i U₂).val‖
                    ≤ ‖(tempPlaqStaple N hN T hT p i U₁).val‖ +
                        ‖(tempPlaqStaple N hN T hT p i U₂).val‖ := norm_sub_le _ _
                _ = 1 + 1 := by rw [SU2.norm_val, SU2.norm_val]
                _ = 2 := by norm_num
            have hmul := mul_le_mul_of_nonneg_left hsub (abs_nonneg β)
            linarith
      _ = ((Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card : ℝ) *
            (2 * |β|) := by simp
      _ = 2 * |β| * (sharedPlaqCount L i j : ℝ) := by
            have hcard :
                (Finset.univ.filter (fun p => plaqHasLink L p i && plaqHasLink L p j)).card =
                  sharedPlaqCount L i j := rfl
            rw [hcard]; ring
  have hosc_g₂ : ∀ w₁ w₂ : SU2, |g₂ w₁ - g₂ w₂| ≤ linkOsc f i := fun w₁ w₂ =>
    abs_sub_update_le_linkOsc hf i U₂ w₁ w₂
  have hterm2 :
      |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂| ≤
        ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
    have hshift := su2_tiltedExpect_linear_shift_le_quarter_norm W₁ W₂ hg₂_cont hosc_g₂
    have hosc_nn : 0 ≤ linkOsc f i := linkOsc_nonneg hf i
    calc
      |tiltedExpect W₁ g₂ - tiltedExpect W₂ g₂|
          ≤ (1 / 4 : ℝ) * Real.sqrt (W₁ - W₂).normSq * linkOsc f i := hshift
      _ ≤ (1 / 4 : ℝ) * (2 * |β| * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by gcongr
      _ = ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by ring
  linarith

-- ============================================================================
-- Section 5: Generic Half-Coupling Sweep Engine & Headline 4D `|β| < 1 / 7` Theorems
-- ============================================================================

private lemma sum_sharedPlaq_half_distWeight_le_gen (β : ℝ) (L : FiniteLattice)
    (B : Finset (Fin L.E)) {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {i : Fin L.E}
    (hρ_i : (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (T : Finset (Fin L.E)) (hT : T ⊆ Finset.univ.erase i) :
    ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
      (ρ / r) * distWeight L B r i := by
  have hterm : ∀ j ∈ T,
      ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j ≤
        ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) := by
    intro j _
    by_cases h0 : sharedPlaqCount L i j = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left
        (distWeight_le_inv_mul_of_sharedPlaq L B hr0 hr1 (Nat.pos_of_ne_zero h0))
        (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  calc
    ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j
        ≤ ∑ j ∈ T, ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.univ.erase i,
          ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * (r⁻¹ * distWeight L B r i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hT fun j _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
              (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) *
          (r⁻¹ * distWeight L B r i) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ρ * (r⁻¹ * distWeight L B r i) :=
          mul_le_mul_of_nonneg_right hρ_i
            (mul_nonneg (inv_pos.mpr hr0).le (distWeight_pos L B hr0 i).le)
    _ = (ρ / r) * distWeight L B r i := by rw [div_eq_mul_inv, mul_assoc]

private lemma weightedOsc_condExpectLink_le_gen (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (B : Finset (Fin L.E)) {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (i : Fin L.E) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (condExpectLink β L i f) +
        (1 - ρ / r) * (linkOsc f i * distWeight L B r i) ≤
      weightedOsc L B r f := by
  unfold weightedOsc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      linkOsc_condExpectLink_self, zero_mul, zero_add]
  have hsum_er :
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
        (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
          (ρ / r) * (linkOsc f i * distWeight L B r i) := by
    calc
      ∑ j ∈ Finset.univ.erase i,
          linkOsc (condExpectLink β L i f) j * distWeight L B r j
          ≤ ∑ j ∈ Finset.univ.erase i,
              (linkOsc f j * distWeight L B r j +
                (((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hosc := hStep (Finset.mem_erase.mp hj).1.symm hf
            have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
            linarith
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (∑ j ∈ Finset.univ.erase i,
              ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            ((ρ / r) * distWeight L B r i) * linkOsc f i :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_right
                (sum_sharedPlaq_half_distWeight_le_gen β L B hr0 hr1 (hρ i)
                  (Finset.univ.erase i) Finset.Subset.rfl)
                (linkOsc_nonneg hf i))
      _ = (∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
  have hsplit_f :
      ∑ j : Fin L.E, linkOsc f j * distWeight L B r j =
        linkOsc f i * distWeight L B r i +
          ∑ j ∈ Finset.univ.erase i, linkOsc f j * distWeight L B r j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  linarith

private lemma weightedOsc_sweepList_le_gen (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (B : Finset (Fin L.E)) {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    weightedOsc L B r (SU2WilsonUnconditionalCovarianceDecay.sweepList β L ls f) +
        (1 - ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls f ≤
      weightedOsc L B r f := by
  induction ls generalizing f with
  | nil => simp [SU2WilsonUnconditionalCovarianceDecay.sweepList,
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop]
  | cons i is ih =>
    unfold SU2WilsonUnconditionalCovarianceDecay.sweepList
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop
    have h1 := ih (condExpectLink_continuous β L i hf)
    have h2 := weightedOsc_condExpectLink_le_gen β L hStep B hr0 hr1 hρ i hf
    linarith

private lemma subset_weightedOsc_sweepList_le_gen (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (B : Finset (Fin L.E)) {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    (ls : List (Fin L.E)) (S : Finset (Fin L.E))
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    ∑ j ∈ S, linkOsc (SU2WilsonUnconditionalCovarianceDecay.sweepList β L ls f) j *
        distWeight L B r j ≤
      (∑ j ∈ S.filter (fun j => j ∉ ls), linkOsc f j * distWeight L B r j) +
        (ρ / r) * SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls f := by
  induction ls generalizing f with
  | nil => simp [SU2WilsonUnconditionalCovarianceDecay.sweepList,
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop]
  | cons i is ih =>
    unfold SU2WilsonUnconditionalCovarianceDecay.sweepList
      SU2WilsonUnconditionalCovarianceDecay.sweepDrop
    have hih := ih (condExpectLink_continuous β L i hf)
    set T : Finset (Fin L.E) := S.filter (fun j => j ∉ is)
    have hT_er : T.erase i = S.filter (fun j => j ∉ i :: is) := by
      ext j; simp [T, and_left_comm]
    have hT_sub : T.erase i ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    have hT_eq :
        ∑ j ∈ T, linkOsc (condExpectLink β L i f) j * distWeight L B r j =
          ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j := by
      by_cases hi : i ∈ T
      · rw [← Finset.add_sum_erase _ _ hi, linkOsc_condExpectLink_self, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem hi]
    have hT_bd :
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j ≤
          (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
            (ρ / r) * (linkOsc f i * distWeight L B r i) := by
      calc
        ∑ j ∈ T.erase i, linkOsc (condExpectLink β L i f) j * distWeight L B r j
            ≤ ∑ j ∈ T.erase i,
                (linkOsc f j * distWeight L B r j +
                  (((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) *
                    linkOsc f i) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hosc := hStep (Finset.mem_erase.mp hj).1.symm hf
              have hmul := mul_le_mul_of_nonneg_right hosc (distWeight_pos L B hr0 j).le
              linarith
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (∑ j ∈ T.erase i,
                ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * distWeight L B r j) * linkOsc f i := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              ((ρ / r) * distWeight L B r i) * linkOsc f i :=
              add_le_add le_rfl
                (mul_le_mul_of_nonneg_right
                  (sum_sharedPlaq_half_distWeight_le_gen β L B hr0 hr1 (hρ i) (T.erase i) hT_sub)
                  (linkOsc_nonneg hf i))
        _ = (∑ j ∈ T.erase i, linkOsc f j * distWeight L B r j) +
              (ρ / r) * (linkOsc f i * distWeight L B r i) := by ring
    rw [hT_eq, hT_er] at hih
    rw [hT_er] at hT_bd
    linarith

private lemma wilson_covariance_exp_decay_of_step
    (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (A B : Finset (Fin L.E)) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {F G : GaugeConfig L.E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_supp : ∀ j, j ∉ A → linkOsc F j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u, G (Function.update U i u) = G U) :
    0 < Real.log (1 / ρ) ∧
      |wilsonCovCan β L F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) *
          Real.exp (-Real.log (1 / ρ) * (plaqBlockDist L A B : ℝ)) := by
  have hof_r : ∀ r : ℝ, ρ < r → r ≤ 1 →
      |wilsonCovCan β L F G| ≤
        (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
    intro r hρr hr1
    have hr0 : 0 < r := lt_trans hρ_pos hρr
    have hα_lt : ρ / r < 1 := (div_lt_one hr0).mpr hρr
    have h1α_pos : 0 < 1 - ρ / r := sub_pos.mpr hα_lt
    have hG_nn : 0 ≤ globalOsc G := globalOsc_nonneg hG
    have hF_weighted :
        weightedOsc L B r F ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) := by
      unfold weightedOsc
      have hrestrict :
          ∑ j : Fin L.E, linkOsc F j * distWeight L B r j =
            ∑ j ∈ A, linkOsc F j * distWeight L B r j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA => ?_
        rw [hF_supp j hjA, zero_mul]
      rw [hrestrict, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hjA => ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr0.le hr1 (plaqBlockDist_le_plaqSetDist L A B hjA))
        (linkOsc_nonneg hF j)
    by_cases hG0 : globalOsc G = 0
    · have hcov := abs_wilsonCovCan_le_quarter_osc β L hF hG
      rw [hG0, mul_zero] at hcov ⊢
      simpa using hcov
    · have hG_pos : 0 < globalOsc G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      refine le_of_forall_pos_le_add fun η hη => ?_
      set ε : ℝ := 4 * η / globalOsc G
      have hε : 0 < ε := by positivity
      set ls : List (Fin L.E) := (Finset.univ.filter (fun i => i ∉ B)).toList
      let h : ℕ → GaugeConfig L.E → ℝ := fun k => (sweepOff β L B)^[k] F
      let d : ℕ → ℝ := fun k => SU2WilsonUnconditionalCovarianceDecay.sweepDrop β L B r ls (h k)
      have hh_cont : ∀ k, Continuous (h k) := fun k => sweepOff_iter_continuous β L B hF k
      have hd_nn : ∀ k, 0 ≤ d k := fun k =>
        SU2WilsonUnconditionalCovarianceDecay.sweepDrop_nonneg β L B hr0 ls (hh_cont k)
      have htel : ∀ M : ℕ,
          weightedOsc L B r (h M) + (1 - ρ / r) * (∑ k ∈ Finset.range M, d k) ≤
            weightedOsc L B r F := by
        intro M
        induction M with
        | zero => simp [h]
        | succ M ih =>
          have h1 := weightedOsc_sweepList_le_gen β L hStep B hr0 hr1 hρ ls (hh_cont M)
          have hsucc : h (M + 1) = sweepOff β L B (h M) := Function.iterate_succ_apply' ..
          rw [hsucc, Finset.sum_range_succ, mul_add]
          change weightedOsc L B r (SU2WilsonUnconditionalCovarianceDecay.sweepList β L ls (h M)) + _ ≤ _
          linarith
      have hmon : ∀ M : ℕ, weightedOsc L B r (h M) ≤ weightedOsc L B r F := fun M => by
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, d k := Finset.sum_nonneg fun k _ => hd_nn k
        have h1 := htel M
        nlinarith
      set wmin : ℝ := r ^ (L.E + 1)
      have hwmin_pos : 0 < wmin := pow_pos hr0 _
      set δ : ℝ := wmin * ε
      have hδ_pos : 0 < δ := mul_pos hwmin_pos hε
      have hex_k : ∃ k : ℕ, d k < δ := by
        by_contra hno
        have hge : ∀ k : ℕ, δ ≤ d k := fun k => le_of_not_gt fun hk => hno ⟨k, hk⟩
        obtain ⟨M, hM⟩ := exists_nat_gt ((weightedOsc L B r F / (1 - ρ / r)) / δ)
        have hsum_ge : (M : ℝ) * δ ≤ ∑ k ∈ Finset.range M, d k := by
          calc
            (M : ℝ) * δ = ∑ _k ∈ Finset.range M, δ := by simp
            _ ≤ ∑ k ∈ Finset.range M, d k := Finset.sum_le_sum fun k _ => hge k
        have hsum_le : ∑ k ∈ Finset.range M, d k ≤ weightedOsc L B r F / (1 - ρ / r) := by
          rw [le_div_iff₀' h1α_pos]
          have h1 := htel M
          have h2 := weightedOsc_nonneg L B hr0 (hh_cont M)
          linarith
        have hM_mul : weightedOsc L B r F / (1 - ρ / r) < (M : ℝ) * δ :=
          (div_lt_iff₀ hδ_pos).mp hM
        linarith
      obtain ⟨k, hk⟩ := hex_k
      set H : GaugeConfig L.E → ℝ := h (k + 1)
      have hH_cont : Continuous H := hh_cont (k + 1)
      have hstep2 :
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc H i * distWeight L B r i ≤
            (ρ / r) * d k := by
        have hsub := subset_weightedOsc_sweepList_le_gen β L hStep B hr0 hr1 hρ ls
          (Finset.univ.filter (fun i => i ∉ B)) (hh_cont k)
        have hempty :
            (Finset.univ.filter (fun i => i ∉ B)).filter (fun j => j ∉ ls) = ∅ := by
          ext j; simp [ls]
        rw [hempty] at hsub
        have hsucc : H = sweepOff β L B (h k) := Function.iterate_succ_apply' ..
        rw [hsucc]
        simpa [sweepOff, d] using hsub
      have hoff : ∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc H i < ε := by
        have hw_le :
            wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc H i) ≤
              ∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc H i * distWeight L B r i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hw_ge : wmin ≤ distWeight L B r i :=
            pow_le_pow_of_le_one hr0.le hr1 (plaqSetDist_le_edges_succ L i B)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hw_ge (linkOsc_nonneg hH_cont i)
        have hα_le : (ρ / r) * d k ≤ 1 * d k :=
          mul_le_mul_of_nonneg_right hα_lt.le (hd_nn k)
        have hbound :
            wmin * (∑ i ∈ Finset.univ.filter (fun i => i ∉ B), linkOsc H i) < wmin * ε := by
          dsimp [δ] at hk
          linarith
        exact lt_of_mul_lt_mul_left hbound hwmin_pos.le
      have hcov_eq : wilsonCovCan β L F G = wilsonCovCan β L H G :=
        (wilsonCovCan_sweepOff_iter β L B hF hG hG_supp (k + 1)).symm
      have hpop := abs_wilsonCovCan_le_quarter_osc β L hH_cont hG
      have hosc_sum := globalOsc_le_sum_linkOsc hH_cont
      have hsplit :
          ∑ j : Fin L.E, linkOsc H j =
            (∑ j ∈ B, linkOsc H j) + ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), linkOsc H j := by
        have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L.E)))
          (p := fun j => j ∈ B) (f := fun j => linkOsc H j)).symm
        have hB : Finset.univ.filter (fun j : Fin L.E => j ∈ B) = B := by ext j; simp
        rw [hB] at h1; exact h1
      have honB : ∑ j ∈ B, linkOsc H j ≤ weightedOsc L B r H := by
        have heq : ∑ j ∈ B, linkOsc H j = ∑ j ∈ B, linkOsc H j * distWeight L B r j :=
          Finset.sum_congr rfl fun j hj => by rw [distWeight_eq_one_of_mem L r hj, mul_one]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun j _ _ =>
          mul_nonneg (linkOsc_nonneg hH_cont j) (distWeight_pos L B hr0 j).le
      have hmon_k := hmon (k + 1)
      have hosc_H :
          globalOsc H ≤ (∑ j ∈ A, linkOsc F j) * r ^ (plaqBlockDist L A B) + ε := by linarith
      have hmul := mul_le_mul_of_nonneg_right hosc_H hG_pos.le
      have hq_eps : (1 / 4) * ε * globalOsc G = η := by
        dsimp [ε]; field_simp [hG_pos.ne']
      rw [hcov_eq]
      linarith
  constructor
  · exact Real.log_pos ((one_lt_div hρ_pos).mpr hρ_lt)
  · have hexp : Real.exp (-Real.log (1 / ρ) * (plaqBlockDist L A B : ℝ)) =
        ρ ^ (plaqBlockDist L A B) := by
      rw [one_div, Real.log_inv, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hρ_pos]
    rw [hexp]
    set C : ℝ := (1 / 4) * globalOsc G * (∑ j ∈ A, linkOsc F j)
    set d : ℕ := plaqBlockDist L A B
    let seq : ℕ → ℝ := fun n => ρ + (1 - ρ) / ((n : ℝ) + 2)
    have hseq_gt : ∀ n : ℕ, ρ < seq n := fun n => by
      have hpos : 0 < (1 - ρ) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hρ_lt) (by positivity)
      dsimp [seq]; linarith
    have hseq_le : ∀ n : ℕ, seq n ≤ 1 := fun n => by
      have hdiv : (1 - ρ) / ((n : ℝ) + 2) ≤ 1 - ρ :=
        div_le_self (sub_pos.mpr hρ_lt).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [seq]; linarith
    have htend_inv : Filter.Tendsto (fun n : ℕ => (1 - ρ) / ((n : ℝ) + 2))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have htend_seq : Filter.Tendsto seq Filter.atTop (nhds ρ) := by
      simpa [seq] using tendsto_const_nhds.add htend_inv
    have htend_rhs : Filter.Tendsto (fun n : ℕ => C * (seq n) ^ d)
        Filter.atTop (nhds (C * ρ ^ d)) :=
      tendsto_const_nhds.mul (htend_seq.pow d)
    exact ge_of_tendsto htend_rhs
      (Filter.Eventually.of_forall fun n => hof_r (seq n) (hseq_gt n) (hseq_le n))

private def sweepInflowListGen (β : ℝ) (L : FiniteLattice) (j : Fin L.E) :
    List (Fin L.E) → (GaugeConfig L.E → ℝ) → ℝ
  | [], _ => 0
  | i :: is, f =>
      (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) +
        sweepInflowListGen β L j is (condExpectLink β L i f)

private lemma linkOsc_sweepList_le_inflow_gen (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (j : Fin L.E) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f → j ∈ l →
      linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) j ≤
        sweepInflowListGen β L j l f
  | [], _, _, hmem => absurd hmem (List.not_mem_nil)
  | i :: is, f, hf, hmem => by
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListGen]
      by_cases hjis : j ∈ is
      · have hih := linkOsc_sweepList_le_inflow_gen β L hStep j is
          (condExpectLink_continuous β L i hf) hjis
        have hterm : 0 ≤ (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (linkOsc_nonneg hf i)
        linarith
      · have hij : i = j := by
          rcases List.mem_cons.mp hmem with rfl | h'
          · rfl
          · exact absurd h' hjis
        subst hij
        have hstep_rec : ∀ (l' : List (Fin L.E)) {g : GaugeConfig L.E → ℝ}, Continuous g →
            linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l' g) i ≤
              linkOsc g i + sweepInflowListGen β L i l' g := by
          intro l'
          induction l' with
          | nil => intro g _; simp [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListGen]
          | cons k ks ih =>
            intro g hg
            dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepInflowListGen]
            have hih := ih (condExpectLink_continuous β L k hg)
            by_cases hki : k = i
            · subst hki
              rw [if_pos rfl, zero_add]
              rw [linkOsc_condExpectLink_self] at hih
              have hnn := linkOsc_nonneg hg k
              linarith
            · rw [if_neg hki]
              have h1 := hStep hki hg
              linarith
        have hrec := hstep_rec is (condExpectLink_continuous β L i hf)
        rw [linkOsc_condExpectLink_self, zero_add] at hrec
        rw [if_pos rfl, zero_add]
        exact hrec

private lemma sum_sweepInflowListGen_le (β : ℝ) (L : FiniteLattice) (ρ : ℝ)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ) :
    ∀ (l : List (Fin L.E)) {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∑ j : Fin L.E, sweepInflowListGen β L j l f ≤ ρ * sweepDropList β L l f
  | [], _, _ => by simp [sweepInflowListGen, sweepDropList]
  | i :: is, f, hf => by
      dsimp only [sweepInflowListGen, sweepDropList]
      rw [Finset.sum_add_distrib, mul_add]
      have hhead :
          ∑ j : Fin L.E,
              (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) ≤
            ρ * linkOsc f i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, zero_add]
        have her :
            ∑ j ∈ Finset.univ.erase i,
                (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) =
              ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
          calc
            ∑ j ∈ Finset.univ.erase i,
                (if i = j then 0 else ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
              = ∑ j ∈ Finset.univ.erase i,
                  ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [if_neg (Finset.mem_erase.mp hj).1.symm]
            _ = ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) * linkOsc f i := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [her]
        exact mul_le_mul_of_nonneg_right (hρ i) (linkOsc_nonneg hf i)
      exact add_le_add hhead (sum_sweepInflowListGen_le β L ρ hρ is (condExpectLink_continuous β L i hf))

private lemma fin_sum_mul_sq_le_gen {n : ℕ} (u v : Fin n → ℝ) :
    (∑ j : Fin n, u j * v j) ^ 2 ≤ (∑ j : Fin n, (u j) ^ 2) * (∑ j : Fin n, (v j) ^ 2) := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid :
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
        2 * ((∑ i : Fin n, (u i) ^ 2) * (∑ j : Fin n, (v j) ^ 2) -
          (∑ i : Fin n, u i * v i) ^ 2) := by
    have hexp : ∀ i : Fin n,
        ∑ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          (u i) ^ 2 * (∑ j : Fin n, (v j) ^ 2) -
            2 * (u i * v i) * (∑ j : Fin n, u j * v j) +
            (v i) ^ 2 * (∑ j : Fin n, (u j) ^ 2) := fun i => by
      have hterm : ∀ j : Fin n, (u i * v j - u j * v i) ^ 2 =
          ((u i) ^ 2 * (v j) ^ 2 - (2 * (u i * v i)) * (u j * v j)) + (v i) ^ 2 * (u j) ^ 2 :=
        fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmul : ∑ i : Fin n, 2 * (u i * v i) = 2 * ∑ i : Fin n, u i * v i := by rw [← Finset.mul_sum]
    rw [hmul]; ring
  linarith

private lemma sqrt_sum_sq_le_add_gen {n : ℕ} (s a b : Fin n → ℝ)
    (hs_nn : ∀ j, 0 ≤ s j) (hle : ∀ j, s j ≤ a j + b j) :
    Real.sqrt (∑ j : Fin n, (s j) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
  have hA_nn : 0 ≤ ∑ j : Fin n, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hB_nn : 0 ≤ ∑ j : Fin n, (b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcross_le : ∑ j : Fin n, a j * b j ≤
      Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2) := by
    rw [← Real.sqrt_mul hA_nn]
    exact Real.le_sqrt_of_sq_le (fin_sum_mul_sq_le_gen a b)
  have hsum_le :
      ∑ j : Fin n, (s j) ^ 2 ≤
        (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
    calc
      ∑ j : Fin n, (s j) ^ 2
        ≤ ∑ j : Fin n, (a j + b j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hs_nn j) (hle j) 2
      _ = (∑ j : Fin n, (a j) ^ 2) + 2 * (∑ j : Fin n, a j * b j) +
            (∑ j : Fin n, (b j) ^ 2) := by
          have hexp : ∀ j : Fin n, (a j + b j) ^ 2 = ((a j) ^ 2 + 2 * (a j * b j)) + (b j) ^ 2 :=
            fun j => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ j : Fin n, (a j) ^ 2) +
            2 * (Real.sqrt (∑ j : Fin n, (a j) ^ 2) * Real.sqrt (∑ j : Fin n, (b j) ^ 2)) +
            (∑ j : Fin n, (b j) ^ 2) := by linarith
      _ = (Real.sqrt (∑ j : Fin n, (a j) ^ 2) + Real.sqrt (∑ j : Fin n, (b j) ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]; ring
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsum_le⟩

private lemma sweepDropVecList_eq_zero_of_not_mem_gen (β : ℝ) (L : FiniteLattice) :
    ∀ (l : List (Fin L.E)) (f : GaugeConfig L.E → ℝ) {j : Fin L.E},
      j ∉ l → sweepDropVecList β L l f j = 0
  | [], _, _, _ => rfl
  | i :: is, f, j, hmem => by
      have hji : j ≠ i := fun h => hmem (by simp [h])
      have hnot : j ∉ is := fun h => hmem (List.mem_cons_of_mem i h)
      simp [sweepDropVecList, hji, sweepDropVecList_eq_zero_of_not_mem_gen β L is _ hnot]

private lemma sweepDropVecList_add_linkOsc_le_gen (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i) :
    ∀ (l : List (Fin L.E)), l.Nodup → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      ∀ j : Fin L.E,
        sweepDropVecList β L l f j +
            linkOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l f) j ≤
          linkOsc f j + ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVecList β L l f i
  | [], _, _, _, _ => by simp [sweepDropVecList, SU2WilsonUnconditionalPoincareBridge.sweepList]
  | k :: is, hnodup, f, hf, j => by
      rcases List.nodup_cons.mp hnodup with ⟨hk_notin, his_nodup⟩
      have ih := sweepDropVecList_add_linkOsc_le_gen β L hStep is his_nodup
        (condExpectLink_continuous β L k hf) j
      have hdk : sweepDropVecList β L is (condExpectLink β L k f) k = 0 :=
        sweepDropVecList_eq_zero_of_not_mem_gen β L is _ hk_notin
      have hsum_rhs :
          ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVecList β L (k :: is) f i =
            dobMatrix (β / 2) L k j * linkOsc f k +
              ∑ i : Fin L.E,
                dobMatrix (β / 2) L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
        have hpt : ∀ i : Fin L.E,
            dobMatrix (β / 2) L i j * sweepDropVecList β L (k :: is) f i =
              (if i = k then dobMatrix (β / 2) L k j * linkOsc f k else 0) +
                dobMatrix (β / 2) L i j * sweepDropVecList β L is (condExpectLink β L k f) i := by
          intro i; dsimp only [sweepDropVecList]
          by_cases hik : i = k
          · subst hik; simp [mul_add]
          · simp [hik]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
      dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList]
      rw [hsum_rhs]
      by_cases hjk : j = k
      · subst hjk
        have hdrop_j : sweepDropVecList β L (j :: is) f j = linkOsc f j := by
          simp [sweepDropVecList, hdk]
        rw [hdrop_j, dobMatrix_self, zero_mul, zero_add]
        rw [hdk, zero_add, linkOsc_condExpectLink_self] at ih
        linarith
      · have hdrop_j : sweepDropVecList β L (k :: is) f j =
            sweepDropVecList β L is (condExpectLink β L k f) j := by
          simp [sweepDropVecList, hjk]
        rw [hdrop_j]
        have hkj : k ≠ j := Ne.symm hjk
        have habs : |β / 2| = |β| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hstep : linkOsc (condExpectLink β L k f) j ≤
            linkOsc f j + dobMatrix (β / 2) L k j * linkOsc f k := by
          simpa [dobMatrix, hkj, habs] using hStep hkj hf
        linarith

private lemma sum_sq_le_sq_sum_range_gen (M : ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    ∑ n ∈ Finset.range M, (a n) ^ 2 ≤ (∑ n ∈ Finset.range M, a n) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsum_nn : 0 ≤ ∑ n ∈ Finset.range M, a n := Finset.sum_nonneg fun n _ => ha n
      have haM : 0 ≤ a M := ha M
      nlinarith

private lemma wilson_l2_variance_bound_of_step
    (β : ℝ) (L : FiniteLattice)
    (hStep : ∀ {i j : Fin L.E}, i ≠ j → ∀ {f : GaugeConfig L.E → ℝ}, Continuous f →
      linkOsc (condExpectLink β L i f) j ≤
        linkOsc f j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc f i)
    (ρ : ℝ) (hρ_lt : ρ < 1)
    (hρ : ∀ i : Fin L.E, (|β| / 2) * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ)
    {f : GaugeConfig L.E → ℝ} (hf : Continuous f) :
    wilsonCovCan β L f f ≤
      (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
  by_cases hE : L.E = 0
  · haveI : IsEmpty (Fin L.E) := by rw [hE]; infer_instance
    have hle := wilsonCovCan_le_quarter_totalOsc_sq β L hf
    have hosc : totalOsc f = 0 := by unfold totalOsc; simp
    rw [hosc] at hle; simpa using hle
  · have hE_pos : 0 < L.E := Nat.pos_of_ne_zero hE
    have hρ_nn : 0 ≤ ρ := by
      have h0 := hρ ⟨0, hE_pos⟩
      have hsum_nn : 0 ≤ (|β| / 2) * (∑ j ∈ Finset.univ.erase (⟨0, hE_pos⟩ : Fin L.E),
          (sharedPlaqCount L ⟨0, hE_pos⟩ j : ℝ)) := by positivity
      linarith
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    -- Total-oscillation contraction per full sweep
    have htot_step : ∀ {g : GaugeConfig L.E → ℝ}, Continuous g →
        totalOsc (fullSweep β L g) ≤ ρ * totalOsc g := by
      intro g hg
      have hcontr_list : ∀ (l : List (Fin L.E)) {h : GaugeConfig L.E → ℝ}, Continuous h →
          totalOsc (SU2WilsonUnconditionalPoincareBridge.sweepList β L l h) +
            (1 - ρ) * sweepDropList β L l h ≤ totalOsc h := by
        intro l
        induction l with
        | nil => intro h _; simp [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepDropList]
        | cons i is ih =>
          intro h hh
          have h1 : totalOsc (condExpectLink β L i h) + (1 - ρ) * linkOsc h i ≤ totalOsc h := by
            have hsplit_Eh : totalOsc (condExpectLink β L i h) =
                linkOsc (condExpectLink β L i h) i +
                  ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i h) j :=
              (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
            have hsplit_h : totalOsc h =
                linkOsc h i + ∑ j ∈ Finset.univ.erase i, linkOsc h j :=
              (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
            have hsum :
                ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i h) j ≤
                  (∑ j ∈ Finset.univ.erase i, linkOsc h j) +
                    ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) *
                      linkOsc h i := by
              calc
                ∑ j ∈ Finset.univ.erase i, linkOsc (condExpectLink β L i h) j
                  ≤ ∑ j ∈ Finset.univ.erase i,
                      (linkOsc h j + ((|β| / 2) * (sharedPlaqCount L i j : ℝ)) * linkOsc h i) :=
                    Finset.sum_le_sum fun j hj => hStep (Finset.mem_erase.mp hj).1.symm hh
                _ = (∑ j ∈ Finset.univ.erase i, linkOsc h j) +
                      ((|β| / 2) * ∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) *
                        linkOsc h i := by
                    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            have hρ_mul := mul_le_mul_of_nonneg_right (hρ i) (linkOsc_nonneg hh i)
            rw [hsplit_Eh, linkOsc_condExpectLink_self, zero_add, hsplit_h]
            linarith
          have h2 := ih (condExpectLink_continuous β L i hh)
          dsimp only [SU2WilsonUnconditionalPoincareBridge.sweepList, sweepDropList]
          linarith
      have hcontr : totalOsc (fullSweep β L g) +
          (1 - ρ) * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L g ≤ totalOsc g :=
        hcontr_list (Finset.univ : Finset (Fin L.E)).toList hg
      have hinflow : totalOsc (fullSweep β L g) ≤ ρ * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L g := by
        calc
          totalOsc (fullSweep β L g)
            ≤ ∑ j : Fin L.E, sweepInflowListGen β L j (Finset.univ : Finset (Fin L.E)).toList g :=
              Finset.sum_le_sum fun j _ =>
                linkOsc_sweepList_le_inflow_gen β L hStep j _ hg (Finset.mem_toList.mpr (Finset.mem_univ j))
          _ ≤ ρ * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L g :=
              sum_sweepInflowListGen_le β L ρ hρ (Finset.univ : Finset (Fin L.E)).toList hg
      have hdrop_nn : 0 ≤ SU2WilsonUnconditionalPoincareBridge.sweepDrop β L g := sweepDrop_nonneg β L hg
      have hmul : (1 - ρ) * totalOsc (fullSweep β L g) ≤ (1 - ρ) * (ρ * SU2WilsonUnconditionalPoincareBridge.sweepDrop β L g) :=
        mul_le_mul_of_nonneg_left hinflow h1mρ_pos.le
      have htot_ge : 0 ≤ totalOsc (fullSweep β L g) :=
        totalOsc_nonneg (fullSweep_continuous β L hg)
      have hlin : totalOsc (fullSweep β L g) ≤ ρ * totalOsc g := by nlinarith
      exact hlin
    have htot_iter : ∀ M : ℕ, totalOsc ((fullSweep β L)^[M] f) ≤ ρ ^ M * totalOsc f := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        have h1 := htot_step (fullSweep_iterate_continuous β L hf M)
        have h2 := mul_le_mul_of_nonneg_left ih hρ_nn
        linarith
    have htend :
        Filter.Tendsto
          (fun M : ℕ => wilsonCovCan β L ((fullSweep β L)^[M] f) ((fullSweep β L)^[M] f))
          Filter.atTop (nhds 0) := by
      refine squeeze_zero
        (g := fun M : ℕ => (1 / 4 : ℝ) * (ρ ^ M * totalOsc f) ^ 2)
        (fun M => wilsonCovCan_nonneg β L (fullSweep_iterate_continuous β L hf M))
        (fun M => le_trans
          (wilsonCovCan_le_quarter_totalOsc_sq β L (fullSweep_iterate_continuous β L hf M))
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (totalOsc_nonneg (fullSweep_iterate_continuous β L hf M))
              (htot_iter M) 2)
            (by positivity)))
        ?_
      have hpow : Filter.Tendsto (fun M : ℕ => ρ ^ M) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt
      simpa using (((hpow.mul_const (totalOsc f)).pow 2).const_mul (1 / 4 : ℝ))
    -- Cumulative drop ℓ² bound via Schur contraction
    have hcum_add : ∀ (M : ℕ) (j : Fin L.E),
        cumDrop β L f M j + linkOsc ((fullSweep β L)^[M] f) j ≤
          linkOsc f j + ∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f M i := by
      intro M
      induction M with
      | zero => intro j; simp [cumDrop]
      | succ M ih =>
        intro j
        have hih := ih j
        have hstep := sweepDropVecList_add_linkOsc_le_gen β L hStep
          (Finset.univ : Finset (Fin L.E)).toList (Finset.nodup_toList _)
          (fullSweep_iterate_continuous β L hf M) j
        have hcum : cumDrop β L f (M + 1) j =
            cumDrop β L f M j + sweepDropVec β L ((fullSweep β L)^[M] f) j := by
          unfold cumDrop; rw [Finset.sum_range_succ]
        have hsum_rhs :
            ∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f (M + 1) i =
              (∑ i : Fin L.E, dobMatrix (β / 2) L i j * cumDrop β L f M i) +
                ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[M] f) i := by
          have hpt : ∀ i : Fin L.E,
              dobMatrix (β / 2) L i j * cumDrop β L f (M + 1) i =
                dobMatrix (β / 2) L i j * cumDrop β L f M i +
                  dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[M] f) i := by
            intro i; unfold cumDrop; rw [Finset.sum_range_succ, mul_add]
          simp_rw [hpt, Finset.sum_add_distrib]
        rw [hcum, hsum_rhs, Function.iterate_succ_apply']
        change (cumDrop β L f M j + sweepDropVec β L ((fullSweep β L)^[M] f) j) +
            linkOsc (fullSweep β L ((fullSweep β L)^[M] f)) j ≤ _
        change sweepDropVec β L ((fullSweep β L)^[M] f) j +
            linkOsc (fullSweep β L ((fullSweep β L)^[M] f)) j ≤
            linkOsc ((fullSweep β L)^[M] f) j +
              ∑ i : Fin L.E, dobMatrix (β / 2) L i j * sweepDropVec β L ((fullSweep β L)^[M] f) i
            at hstep
        linarith
    have hfinite : ∀ M : ℕ,
        wilsonCovCan β L f f ≤
          (1 / (4 * (1 - ρ) ^ 2)) * (∑ j : Fin L.E, (linkOsc f j) ^ 2) +
            wilsonCovCan β L ((fullSweep β L)^[M] f) ((fullSweep β L)^[M] f) := by
      intro M
      have hdecomp := wilson_fullSweep_iterate_variance_decomp β L hf M
      have hsum_var :
          ∑ n ∈ Finset.range M, sweepCondVarSum β L ((fullSweep β L)^[n] f) ≤
            (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f M j) ^ 2 := by
        calc
          ∑ n ∈ Finset.range M, sweepCondVarSum β L ((fullSweep β L)^[n] f)
            ≤ ∑ n ∈ Finset.range M,
                (1 / 4 : ℝ) * ∑ j : Fin L.E, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 :=
              Finset.sum_le_sum fun n _ =>
                sweepCondVarSum_le_sum_sq β L (fullSweep_iterate_continuous β L hf n)
          _ = (1 / 4 : ℝ) *
                ∑ j : Fin L.E,
                  ∑ n ∈ Finset.range M, (sweepDropVec β L ((fullSweep β L)^[n] f) j) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ ≤ (1 / 4 : ℝ) * ∑ j : Fin L.E, (cumDrop β L f M j) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
                sum_sq_le_sq_sum_range_gen M
                  (fun n => sweepDropVec β L ((fullSweep β L)^[n] f) j)
                  (fun n => sweepDropVec_nonneg β L (fullSweep_iterate_continuous β L hf n) j))
                (by positivity)
      set s : Fin L.E → ℝ := cumDrop β L f M
      set a : Fin L.E → ℝ := linkOsc f
      set b : Fin L.E → ℝ := fun j => ∑ i : Fin L.E, dobMatrix (β / 2) L i j * s i
      have htri := sqrt_sum_sq_le_add_gen s a b
        (fun j => cumDrop_nonneg β L hf M j)
        (fun j => by
          have h1 := hcum_add M j
          have h2 := linkOsc_nonneg (fullSweep_iterate_continuous β L hf M) j
          linarith)
      have hρ_half : ∀ i : Fin L.E,
          |β / 2| * (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount L i j : ℝ)) ≤ ρ := fun i => by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact hρ i
      have hschur : ∑ j : Fin L.E, (b j) ^ 2 ≤ ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2 := by
        have hsymm : ∀ j : Fin L.E, b j = ∑ i : Fin L.E, dobMatrix (β / 2) L j i * s i := fun j =>
          Finset.sum_congr rfl fun i _ => by rw [dobMatrix_symm]
        simp_rw [hsymm]
        exact schur_l2_contraction (β / 2) L ρ hρ_nn hρ_half s
      have hS_nn : 0 ≤ ∑ j : Fin L.E, (s j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hA_nn : 0 ≤ ∑ j : Fin L.E, (a j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have hsqrt_b : Real.sqrt (∑ j : Fin L.E, (b j) ^ 2) ≤ ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by
        calc
          Real.sqrt (∑ j : Fin L.E, (b j) ^ 2)
            ≤ Real.sqrt (ρ ^ 2 * ∑ j : Fin L.E, (s j) ^ 2) := Real.sqrt_le_sqrt hschur
          _ = ρ * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ_nn]
      have hlin : (1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2) ≤
          Real.sqrt (∑ j : Fin L.E, (a j) ^ 2) := by linarith
      have hsq : ((1 - ρ) * Real.sqrt (∑ j : Fin L.E, (s j) ^ 2)) ^ 2 ≤
          (Real.sqrt (∑ j : Fin L.E, (a j) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1mρ_pos.le (Real.sqrt_nonneg _)) hlin 2
      rw [mul_pow, Real.sq_sqrt hS_nn, Real.sq_sqrt hA_nn] at hsq
      have hcum_l2 : ∑ j : Fin L.E, (s j) ^ 2 ≤
          (1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (a j) ^ 2 := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos h1mρ_pos)]; linarith
      have hcomb :
          (1 / 4 : ℝ) * ((1 / (1 - ρ) ^ 2) * ∑ j : Fin L.E, (linkOsc f j) ^ 2) =
            (1 / (4 * (1 - ρ) ^ 2)) * ∑ j : Fin L.E, (linkOsc f j) ^ 2 := by
        field_simp [h1mρ_pos.ne']
      have h1 := mul_le_mul_of_nonneg_left hcum_l2 (by positivity : (0 : ℝ) ≤ 1 / 4)
      linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    have hdist : dist (wilsonCovCan β L ((fullSweep β L)^[M] f) ((fullSweep β L)^[M] f)) 0 < ε :=
      hM M le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hrem_lt : wilsonCovCan β L ((fullSweep β L)^[M] f) ((fullSweep β L)^[M] f) < ε :=
      lt_of_le_of_lt (le_abs_self _) hdist
    have hfin := hfinite M
    linarith

/-- Temporal-gauge-fixed plaquette-graph block distance between spatial link sets `A, B`. -/
abbrev tempBlockDist (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (A B : Finset (Fin (slab4DTemporalFixed N hN T hT).E)) : ℕ :=
  plaqBlockDist (slab4DTemporalFixed N hN T hT) A B

/-- **HEADLINE THEOREM 1 — Completely Unconditional 4D `SU(2)` Gauge-Invariant Exponential
    Covariance Decay for `|β| < 1 / 7` (`wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay`):**
    For ALL spatial sizes `N ≥ 3`, ALL temporal slab depths `T ≥ 1`, ALL couplings `β : ℝ`
    with `0 < |β|` and `7 * |β| < 1`, and ALL continuous gauge-invariant observables
    `F, G : GaugeConfig (slab4D N hN T hT).E → ℝ` whose temporal-gauge restrictions
    `F ∘ embedSpatial N T`, `G ∘ embedSpatial N T` are supported on `A, B`:
    - strictly positive volume-uniform decay rate `m(β) = Real.log (1 / (7 * |β|)) > 0`, AND
    - `|wilsonCovCan β (slab4D N hN T hT) F G| ≤ (1 / 4) * globalOsc (G ∘ embedSpatial N T) * (∑ j ∈ A, linkOsc (F ∘ embedSpatial N T) j) * Real.exp (-Real.log (1 / (7 * |β|)) * (tempBlockDist N hN T hT A B : ℝ))`.
    ZERO global hypotheses; strictly uniform in 4D lattice volume `(N, T)`. -/
theorem wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (β : ℝ) (hβ_pos : 0 < |β|) (hβ_lt : 7 * |β| < 1)
    (A B : Finset (Fin (slab4DTemporalFixed N hN T hT).E))
    {F G : GaugeConfig (slab4D N hN T hT).E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hF_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      F (applyGauge (slab4D N hN T hT) g U) = F U)
    (hG_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      G (applyGauge (slab4D N hN T hT) g U) = G U)
    (hF_supp : ∀ j, j ∉ A → linkOsc (F ∘ embedSpatial N T) j = 0)
    (hG_supp : ∀ i, i ∉ B → ∀ U u,
      (G ∘ embedSpatial N T) (Function.update U i u) = (G ∘ embedSpatial N T) U) :
    0 < Real.log (1 / (7 * |β|)) ∧
      |wilsonCovCan β (slab4D N hN T hT) F G| ≤
        (1 / 4) * globalOsc (G ∘ embedSpatial N T) *
          (∑ j ∈ A, linkOsc (F ∘ embedSpatial N T) j) *
          Real.exp (-Real.log (1 / (7 * |β|)) * (tempBlockDist N hN T hT A B : ℝ)) := by
  rw [wilsonCovCan_slab4D_eq_temporalFixed β N hN T hT hF hG hF_inv hG_inv]
  have hρ_pos : 0 < 7 * |β| := by positivity
  have hρ_row : ∀ i : Fin (slab4DTemporalFixed N hN T hT).E,
      (|β| / 2) *
        (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ)) ≤
        7 * |β| := by
    intro i
    have hnat := slab4DTemporalFixed_sum_sharedPlaqCount_le_14 N hN T hT i
    have hreal :
        (∑ j ∈ Finset.univ.erase i,
          (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ)) ≤ (14 : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ |β| / 2)
    linarith
  exact wilson_covariance_exp_decay_of_step β (slab4DTemporalFixed N hN T hT)
    (fun {_ _} hij {_} hf => linkOsc_condExpectLink_ne_slab4DTemporalFixed β N hN T hT hij hf)
    A B hρ_pos hβ_lt hρ_row
    (hF.comp (continuous_embedSpatial N T)) (hG.comp (continuous_embedSpatial N T))
    hF_supp hG_supp

/-- **HEADLINE THEOREM 2 — Completely Unconditional 4D `SU(2)` Gauge-Invariant `ℓ²`
    Interacting Efron–Stein Variance Bound for `|β| < 1 / 7`
    (`wilson_4d_slab_gauge_invariant_unconditional_l2_variance_bound`):**
    For ALL spatial sizes `N ≥ 3`, ALL temporal slab depths `T ≥ 1`, ALL couplings `β : ℝ`
    with `7 * |β| < 1`, and ALL continuous gauge-invariant observables
    `F : GaugeConfig (slab4D N hN T hT).E → ℝ`:
      `wilsonCovCan β (slab4D N hN T hT) F F ≤ (1 / (4 * (1 - 7 * |β|) ^ 2)) * ∑ j : Fin (slab4DTemporalFixed N hN T hT).E, (linkOsc (F ∘ embedSpatial N T) j) ^ 2`.
    ZERO global hypotheses; strictly uniform in 4D lattice volume `(N, T)`. -/
theorem wilson_4d_slab_gauge_invariant_unconditional_l2_variance_bound
    (N : ℕ) (hN : 3 ≤ N) (T : ℕ) (hT : 1 ≤ T)
    (β : ℝ) (hβ_lt : 7 * |β| < 1)
    {F : GaugeConfig (slab4D N hN T hT).E → ℝ} (hF : Continuous F)
    (hF_inv : ∀ (g : GaugeTransform (slab4D N hN T hT).V) (U : GaugeConfig (slab4D N hN T hT).E),
      F (applyGauge (slab4D N hN T hT) g U) = F U) :
    wilsonCovCan β (slab4D N hN T hT) F F ≤
      (1 / (4 * (1 - 7 * |β|) ^ 2)) *
        ∑ j : Fin (slab4DTemporalFixed N hN T hT).E, (linkOsc (F ∘ embedSpatial N T) j) ^ 2 := by
  rw [wilsonCovCan_slab4D_eq_temporalFixed β N hN T hT hF hF hF_inv hF_inv]
  have hρ_row : ∀ i : Fin (slab4DTemporalFixed N hN T hT).E,
      (|β| / 2) *
        (∑ j ∈ Finset.univ.erase i, (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ)) ≤
        7 * |β| := by
    intro i
    have hnat := slab4DTemporalFixed_sum_sharedPlaqCount_le_14 N hN T hT i
    have hreal :
        (∑ j ∈ Finset.univ.erase i,
          (sharedPlaqCount (slab4DTemporalFixed N hN T hT) i j : ℝ)) ≤ (14 : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ |β| / 2)
    linarith
  exact wilson_l2_variance_bound_of_step β (slab4DTemporalFixed N hN T hT)
    (fun {_ _} hij {_} hf => linkOsc_condExpectLink_ne_slab4DTemporalFixed β N hN T hT hij hf)
    (7 * |β|) hβ_lt hρ_row (hF.comp (continuous_embedSpatial N T))

end

end MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.plaqHolonomy_slab4D_embedSpatial
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.applyGauge_temporalGauge_combineConfig
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.integral_gauge_invariant_slab4D_eq_spatial
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.wilsonZ_slab4D_eq_temporalFixed
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.wilsonExpect_slab4D_eq_temporalFixed
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.wilsonCovCan_slab4D_eq_temporalFixed
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.slab4DTemporalFixed_sum_sharedPlaqCount_le_14
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.condExpectLink_slab4DTemporalFixed_eq_tiltedExpect
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.linkOsc_condExpectLink_ne_slab4DTemporalFixed
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay
#print axioms MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay.wilson_4d_slab_gauge_invariant_unconditional_l2_variance_bound
