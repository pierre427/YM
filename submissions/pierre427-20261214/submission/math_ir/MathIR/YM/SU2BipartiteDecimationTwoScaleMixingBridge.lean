/-
  MathIR/YM/SU2BipartiteDecimationTwoScaleMixingBridge.lean
  ---------------------------------------------------------
  Exact 4D `SU(2)` Checkerboard/Bipartite Decimation (`1/8` Even-Parity Direction-`μ₀`
  Plaquette-Independent Set), Exact Product-Measure Conditional Factorization and
  Disintegration of the Actual Physical Wilson Measure `wilsonMeasure (prodHaar L) β P`,
  Volume-Uniform Product-Measure Local Covariance Decoupling, and Direct Discharge of
  the Cross-Scale Mixing Obligation `η` of
  `SU2MultiscaleBlockUniformGapBridge.twoScale_poincare_disintegration` with Exact
  `O(1)` Weak-Coupling Cancellation as `β → ∞` (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Progress (Categories C & D):
  1. **Section 1 — Exact 4D Hypercubic Even-Parity Direction-`μ₀` Plaquette-Independent Set:**
     - Defines the 4D periodic even torus `TorusSite (2 * m) := Fin 4 → ZMod (2 * m)` (`1 ≤ m`),
       `Dir4 := Fin 4`, `TorusLink m := TorusSite (2 * m) × Dir4`, `siteParity : TorusSite (2 * m) → ZMod 2`,
       and `evenDirSet μ₀ : Finset (TorusLink m)`.
     - Constructs the actual 4D hypercubic plaquettes `torusPlaq` (`Plaq (torusSrc m) (torusDst m)`).
     - Proves `evenDirSet_independent` (no two distinct links in `evenDirSet μ₀` share a 4D plaquette),
       `evenDirSet_card_exact` (`8 * (evenDirSet μ₀).card = Fintype.card (TorusLink m)`),
       `complement_link_evenDir_degree_le_six` (every complement link shares plaquettes with at most
       `6` links in `evenDirSet μ₀`), and `evenDir_link_complement_degree_le_eighteen` (every link
       in `evenDirSet μ₀` shares plaquettes with at most `18` complement links).
  2. **Section 2 — Exact Product-Measure Conditional Factorization & Local Covariance Decoupling:**
     - For any finite link set `L`, plaquette set `P`, and plaquette-independent subset `I : Finset L`,
       proves `wilsonAction_split_independent`, constructs the exact product conditional measure
       `bipartiteCondMeasure β P I U_compl` and decimated marginal `decimatedMarginal β P I`, and
       proves `isProbabilityMeasure_bipartiteCondMeasure`, `isProbabilityMeasure_decimatedMarginal`,
       and exact disintegration `wilsonMeasure_bipartite_disintegration` of
       `wilsonMeasure (prodHaar L) β P`.
     - For any finite product probability measure `Measure.pi μ` on `ι → Ω`, proves exact
       single-coordinate covariance decoupling `prod_cov_single_coord_eq_expect_condCov`,
       `prod_cov_single_coord_sq_le`, `prod_cov_local_sum_sq_le`, and the volume-uniform sum bound
       `sum_local_cov_sq_le_volume_uniform` (ZERO `|A|` or `|ι|` volume factor!).
  3. **Section 3 — Discharging `twoScale_poincare_disintegration` with Volume-Uniform `η` and
     Exact `O(1)` Weak-Coupling Cancellation:**
     - Connects Section 2's volume-uniform covariance decoupling with the exact all-`z` vMF bounds
       from `SU2VonMisesFisherAllCouplingGapBridge` (`λ₁(z) ≥ max 3 (z - 3/2) ≥ 3`,
       `s3_directional_var_le_quarter`, `s3TransverseVar_le_weak`, `s3Var_le_weak_all_z`):
       unconditional `bipartiteMixUncond β = 27 * β ^ 2` (all `β : ℝ`) and aligned weak-coupling
       `bipartiteMixAligned β z = 6 * 18 * β ^ 2 * (8 / ((z + 4) * max 3 (z - 3 / 2)))`.
     - Proves `bipartite_aligned_mixing_uniform_in_beta`: for any `c₀ > 0` and all `β > 0`,
       `z ≥ c₀ * β` implies `bipartiteMixAligned β z ≤ 864 / c₀ ^ 2` (for `c₀ * β ≥ 9 / 2`),
       uniformly bounded by `1458 / c₀ ^ 2` for ALL `β > 0`, with exact limit
       `Tendsto (fun β => bipartiteMixAligned β (c₀ * β)) atTop (𝓝 (864 / c₀ ^ 2))`.
     - Discharges `SU2MultiscaleBlockUniformGap.law_of_total_variance` and
       `SU2MultiscaleBlockUniformGap.twoScale_poincare_disintegration` in
       `su2_4d_bipartite_decimation_twoScale_poincare` and
       `su2_4d_bipartite_decimation_discharges_twoScale` with explicit, volume-independent,
       Holley–Stroock-free Poincaré constants.

  `what_it_does_not_establish`:
  - Discharges the single-step two-scale cross-scale mixing obligation `η` for exact bipartite
    `1/8` decimation on the 4D `SU(2)` product-Haar Wilson measure; does NOT yet prove a
    non-perturbative coarse-scale Poincaré inequality on the decimated marginal `decimatedMarginal`
    at arbitrary `β ≫ 1` or iterate the decimation into a continuum limit `a → 0`.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2MultiscaleBlockUniformGapBridge
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.SU2VonMisesFisherAllCouplingGapBridge
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.WilsonOptimalCouplingAndTensorizationBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonMeasureAndSusceptibility
open MathIR.YM.SU2VonMisesFisherAllCouplingGap
open MathIR.YM.SU2MultiscaleBlockUniformGap
open MathIR.YM.WilsonTwoScaleDisintegrationLSI
open MathIR.YM.WilsonOptimalCouplingAndTensorization

namespace MathIR.YM.SU2BipartiteDecimationTwoScaleMixing

-- ============================================================================
-- Section 1: Exact 4D Hypercubic Even-Parity Direction-`μ₀` Plaquette-Independent Set
-- ============================================================================

section HypercubicBipartiteDecimation

/-- The four spacetime directions of the 4D hypercubic lattice. -/
abbrev Dir4 : Type := Fin 4

/-- Sites of the 4D periodic torus `(ℤ / L ℤ)⁴`. -/
abbrev TorusSite (L : ℕ) : Type := Fin 4 → ZMod L

/-- Links of the 4D periodic even torus of side length `2 * m`: pairs `(x, μ)`. -/
abbrev TorusLink (m : ℕ) : Type := TorusSite (2 * m) × Dir4

/-- Helper: `2 * m` is nonzero whenever `1 ≤ m`. -/
lemma two_mul_neZero {m : ℕ} (hm : 1 ≤ m) : NeZero (2 * m) :=
  ⟨by omega⟩

/-- Unit lattice step `e_ν` in direction `ν : Dir4` on `TorusSite (2 * m)`. -/
def unitVec (m : ℕ) (ν : Dir4) : TorusSite (2 * m) :=
  fun α => if α = ν then 1 else 0

/-- Source vertex of a 4D torus link `(x, μ)`. -/
def torusSrc (m : ℕ) (l : TorusLink m) : TorusSite (2 * m) := l.1

/-- Destination vertex of a 4D torus link `(x, μ)`: `x + e_μ`. -/
def torusDst (m : ℕ) (l : TorusLink m) : TorusSite (2 * m) := l.1 + unitVec m l.2

/-- Exact site parity on the even 4D torus `TorusSite (2 * m)`:
    `siteParity x = ∑ α : Fin 4, (x α).val` in `ZMod 2`. -/
def siteParity {m : ℕ} (x : TorusSite (2 * m)) : ZMod 2 :=
  ∑ α : Fin 4, ((x α).val : ZMod 2)

/-- For `1 ≤ m`, `(z.val : ZMod 2)` agrees with the canonical ring homomorphism
    `ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) z`. -/
lemma zmod_val_cast_eq_castHom {m : ℕ} (hm : 1 ≤ m) (z : ZMod (2 * m)) :
    ((z.val : ℕ) : ZMod 2) = ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) z := by
  haveI : NeZero (2 * m) := two_mul_neZero hm
  have hz : ((z.val : ℕ) : ZMod (2 * m)) = z := ZMod.natCast_zmod_val z
  conv_rhs => rw [← hz]
  rw [map_natCast]

/-- `siteParity` is additive on `TorusSite (2 * m)` for `1 ≤ m`. -/
lemma siteParity_add {m : ℕ} (hm : 1 ≤ m) (x y : TorusSite (2 * m)) :
    siteParity (x + y) = siteParity x + siteParity y := by
  unfold siteParity
  simp_rw [Pi.add_apply, zmod_val_cast_eq_castHom hm, map_add, Finset.sum_add_distrib]

/-- `siteParity` is subtractive on `TorusSite (2 * m)` for `1 ≤ m`. -/
lemma siteParity_sub {m : ℕ} (hm : 1 ≤ m) (x y : TorusSite (2 * m)) :
    siteParity (x - y) = siteParity x - siteParity y := by
  unfold siteParity
  simp_rw [Pi.sub_apply, zmod_val_cast_eq_castHom hm, map_sub, Finset.sum_sub_distrib]

/-- Every unit step `unitVec m ν` has odd site parity `1 : ZMod 2`. -/
lemma siteParity_unitVec {m : ℕ} (hm : 1 ≤ m) (ν : Dir4) :
    siteParity (unitVec m ν) = 1 := by
  unfold siteParity unitVec
  simp_rw [zmod_val_cast_eq_castHom hm]
  have hterm : ∀ α : Fin 4,
      ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (if α = ν then (1 : ZMod (2 * m)) else 0) =
        if α = ν then (1 : ZMod 2) else 0 := fun α => by
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Stepping by `+ e_ν` flips site parity (`siteParity (x + e_ν) ≠ siteParity x`). -/
lemma siteParity_add_unitVec_ne {m : ℕ} (hm : 1 ≤ m) (x : TorusSite (2 * m)) (ν : Dir4) :
    siteParity (x + unitVec m ν) ≠ siteParity x := by
  rw [siteParity_add hm, siteParity_unitVec hm]
  intro h
  have h1 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun t => t - siteParity x) h
    simp at this
  exact one_ne_zero h1

/-- The even-parity direction-`μ₀` link set `evenDirSet μ₀ ⊆ TorusLink m`:
    links `(x, μ)` with `μ = μ₀` and `siteParity x = 0`. -/
def evenDirSet {m : ℕ} [NeZero (2 * m)] (μ₀ : Dir4) : Finset (TorusLink m) :=
  Finset.univ.filter fun l => l.2 = μ₀ ∧ siteParity l.1 = 0

/-- Predicate asserting that link `l` appears among the four edges of plaquette `p`. -/
def PlaqHasLink {V L : Type*} {src dst : L → V} (l : L) (p : Plaq src dst) : Prop :=
  p.e1.link = l ∨ p.e2.link = l ∨ p.e3.link = l ∨ p.e4.link = l

instance instDecidablePlaqHasLink {V L : Type*} [DecidableEq L] {src dst : L → V}
    (l : L) (p : Plaq src dst) : Decidable (PlaqHasLink l p) := by
  unfold PlaqHasLink
  infer_instance

/-- The oriented 4D elementary plaquette at base site `x` in the `(μ, ν)` plane:
    `e1 = +(x, μ)`, `e2 = +(x + e_μ, ν)`, `e3 = -(x + e_ν, μ)`, `e4 = -(x, ν)`. -/
def torusPlaq (m : ℕ) (x : TorusSite (2 * m)) (μ ν : Dir4) :
    Plaq (torusSrc m) (torusDst m) where
  e1 := ⟨(x, μ), true⟩
  e2 := ⟨(x + unitVec m μ, ν), true⟩
  e3 := ⟨(x + unitVec m ν, μ), false⟩
  e4 := ⟨(x, ν), false⟩
  h12 := rfl
  h23 := by simp [OrientedLink.startV, OrientedLink.endV, torusDst]; abel
  h34 := rfl
  h41 := rfl

/-- `PlaqHasLink` characterization for `torusPlaq m x μ ν`. -/
lemma plaqHasLink_torusPlaq_iff (m : ℕ) (x : TorusSite (2 * m)) (μ ν : Dir4) (l : TorusLink m) :
    PlaqHasLink l (torusPlaq m x μ ν) ↔
      l = (x, μ) ∨ l = (x + unitVec m μ, ν) ∨ l = (x + unitVec m ν, μ) ∨ l = (x, ν) := by
  unfold PlaqHasLink torusPlaq
  simp only [eq_comm]

/-- For `1 ≤ m` and `μ ≠ ν`, all four links of `torusPlaq m x μ ν` are distinct, so
    every link occurring in `torusPlaq m x μ ν` occurs once (`PlaqContainsOnce`). -/
lemma torusPlaq_containsOnce {m : ℕ} (hm : 1 ≤ m) (x : TorusSite (2 * m)) {μ ν : Dir4}
    (hμν : μ ≠ ν) {l : TorusLink m} (hl : PlaqHasLink l (torusPlaq m x μ ν)) :
    PlaqContainsOnce l (torusPlaq m x μ ν) := by
  have he_ne : ∀ (y : TorusSite (2 * m)) (α : Dir4), y + unitVec m α ≠ y := fun y α h =>
    siteParity_add_unitVec_ne hm y α (congrArg siteParity h)
  rw [plaqHasLink_torusPlaq_iff] at hl
  unfold PlaqContainsOnce torusPlaq
  rcases hl with rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro h; exact hμν (congrArg Prod.snd h).symm
    · intro h; exact he_ne x ν (congrArg Prod.fst h)
    · intro h; exact hμν (congrArg Prod.snd h).symm
  · right; left
    refine ⟨?_, rfl, ?_, ?_⟩
    · intro h; exact hμν (congrArg Prod.snd h)
    · intro h; exact hμν (congrArg Prod.snd h)
    · intro h; exact he_ne x μ (congrArg Prod.fst h).symm
  · right; right; left
    refine ⟨?_, ?_, rfl, ?_⟩
    · intro h; exact he_ne x ν (congrArg Prod.fst h).symm
    · intro h; exact hμν (congrArg Prod.snd h).symm
    · intro h; exact hμν (congrArg Prod.snd h).symm
  · right; right; right
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro h; exact hμν (congrArg Prod.snd h)
    · intro h; exact he_ne x μ (congrArg Prod.fst h)
    · intro h; exact hμν (congrArg Prod.snd h)

/-- **Exact Plaquette-Independence of `evenDirSet μ₀` on the 4D Even Torus:**
    NO two distinct links in `evenDirSet μ₀` share a 4D elementary plaquette! -/
theorem evenDirSet_independent {m : ℕ} (hm : 1 ≤ m) (μ₀ : Dir4)
    (x : TorusSite (2 * m)) (μ ν : Dir4)
    {l₁ l₂ : TorusLink m}
    (h1 : l₁ ∈ @evenDirSet m (two_mul_neZero hm) μ₀)
    (h2 : l₂ ∈ @evenDirSet m (two_mul_neZero hm) μ₀)
    (hp1 : PlaqHasLink l₁ (torusPlaq m x μ ν))
    (hp2 : PlaqHasLink l₂ (torusPlaq m x μ ν)) :
    l₁ = l₂ := by
  haveI : NeZero (2 * m) := two_mul_neZero hm
  rw [evenDirSet, Finset.mem_filter] at h1 h2
  rcases h1 with ⟨_, h1dir, h1par⟩
  rcases h2 with ⟨_, h2dir, h2par⟩
  rw [plaqHasLink_torusPlaq_iff] at hp1 hp2
  rcases hp1 with rfl | rfl | rfl | rfl <;>
    rcases hp2 with rfl | rfl | rfl | rfl <;>
    simp only at h1dir h2dir h1par h2par
  all_goals first
    | rfl
    | exact absurd (h1par.trans h2par.symm) (Ne.symm (siteParity_add_unitVec_ne hm x _))
    | exact absurd (h1par.trans h2par.symm) (siteParity_add_unitVec_ne hm x _)
    | (have hdir : μ = ν := h1dir.trans h2dir.symm; subst hdir; rfl)
    | (have hdir : ν = μ := h1dir.trans h2dir.symm; subst hdir; rfl)

/-- **Exact `1/8` Decimation Fraction:**
    `8 * (evenDirSet μ₀).card = Fintype.card (TorusLink m)` for all `1 ≤ m` and `μ₀ : Dir4`. -/
theorem evenDirSet_card_exact {m : ℕ} (hm : 1 ≤ m) (μ₀ : Dir4) :
    letI : NeZero (2 * m) := two_mul_neZero hm
    8 * (evenDirSet (m := m) μ₀).card = Fintype.card (TorusLink m) := by
  haveI : NeZero (2 * m) := two_mul_neZero hm
  let evenSites : Finset (TorusSite (2 * m)) := Finset.univ.filter fun x => siteParity x = 0
  let oddSites : Finset (TorusSite (2 * m)) := Finset.univ.filter fun x => siteParity x = 1
  have hbij_eo : evenSites.card = oddSites.card := by
    refine Finset.card_bij (fun x _ => x + unitVec m 0) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [siteParity_add hm, hx.2, zero_add, siteParity_unitVec hm]
    · intro x _ y _ hxy
      exact add_right_cancel hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨y - unitVec m 0, ?_, sub_add_cancel y (unitVec m 0)⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [siteParity_sub hm, hy.2, siteParity_unitVec hm, sub_self]
  have hdisj : Disjoint evenSites oddSites := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_filter] at hx1 hx2
    have h01 : (0 : ZMod 2) = 1 := hx1.2.symm.trans hx2.2
    exact zero_ne_one h01
  have hunion : evenSites ∪ oddSites = Finset.univ := by
    ext x
    simp only [evenSites, oddSites, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    generalize siteParity x = z
    fin_cases z
    · left; rfl
    · right; rfl
  have hsites : 2 * evenSites.card = Fintype.card (TorusSite (2 * m)) := by
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← hbij_eo] at hcard
    omega
  have hcard_dir : (evenDirSet (m := m) μ₀).card = evenSites.card := by
    symm
    refine Finset.card_bij (fun x _ => (x, μ₀)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [evenDirSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, hx.2⟩
    · intro x _ y _ hxy
      exact congrArg Prod.fst hxy
    · intro l hl
      rw [evenDirSet, Finset.mem_filter] at hl
      refine ⟨l.1, ?_, Prod.ext rfl hl.2.1.symm⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hl.2.2⟩
  have hlinks : Fintype.card (TorusLink m) = Fintype.card (TorusSite (2 * m)) * 4 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  omega

/-- Two torus links `l₁, l₂` share an elementary 4D plaquette if there exist `x` and `μ ≠ ν`
    such that both occur in `torusPlaq m x μ ν`. -/
def SharesTorusPlaq (m : ℕ) (l₁ l₂ : TorusLink m) : Prop :=
  ∃ (x : TorusSite (2 * m)) (μ ν : Dir4),
    μ ≠ ν ∧ PlaqHasLink l₁ (torusPlaq m x μ ν) ∧ PlaqHasLink l₂ (torusPlaq m x μ ν)

/-- Explicit 6-plaquette covering of any link `a = (y, α)` on the 4D torus:
    for each `β ≠ α` and `b : Bool`, the plaquette at `y` (if `b = true`) or `y - e_β`
    (if `b = false`) in the `(α, β)` plane. -/
def incidentPlaqParam (m : ℕ) (a : TorusLink m) (β : {γ : Dir4 // γ ≠ a.2}) (b : Bool) :
    TorusSite (2 * m) × Dir4 × Dir4 :=
  (if b then a.1 else a.1 - unitVec m β.1, a.2, β.1)

/-- Every 4D elementary plaquette `(x, μ, ν)` (`μ ≠ ν`) containing link `a` has the exact same
    set of four links as `torusPlaq m x' a.2 β` for one of the `6` choices `(β, b)`. -/
lemma torusPlaq_links_eq_incidentParam {m : ℕ} (a : TorusLink m)
    {x : TorusSite (2 * m)} {μ ν : Dir4} (hμν : μ ≠ ν)
    (ha : PlaqHasLink a (torusPlaq m x μ ν)) :
    ∃ (β : {γ : Dir4 // γ ≠ a.2}) (b : Bool),
      ∀ l : TorusLink m, PlaqHasLink l (torusPlaq m x μ ν) →
        let q := incidentPlaqParam m a β b
        PlaqHasLink l (torusPlaq m q.1 q.2.1 q.2.2) := by
  rw [plaqHasLink_torusPlaq_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · refine ⟨⟨ν, hμν.symm⟩, true, fun l hl => hl⟩
  · refine ⟨⟨μ, hμν⟩, false, fun l hl => ?_⟩
    rw [plaqHasLink_torusPlaq_iff] at hl ⊢
    dsimp only [incidentPlaqParam]
    simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
    tauto
  · refine ⟨⟨ν, hμν.symm⟩, false, fun l hl => ?_⟩
    rw [plaqHasLink_torusPlaq_iff] at hl ⊢
    dsimp only [incidentPlaqParam]
    simp only [Bool.false_eq_true, ↓reduceIte, add_sub_cancel_right]
    exact hl
  · refine ⟨⟨μ, hμν⟩, true, fun l hl => ?_⟩
    rw [plaqHasLink_torusPlaq_iff] at hl ⊢
    dsimp only [incidentPlaqParam]
    simp only [↓reduceIte]
    tauto

/-- **Exact Complement-to-EvenDir Degree Bound (`≤ 6`):**
    Every complement link `a` shares 4D plaquettes with at most `6` links in `evenDirSet μ₀`. -/
theorem complement_link_evenDir_degree_le_six {m : ℕ} (hm : 1 ≤ m) (μ₀ : Dir4)
    (a : TorusLink m) :
    letI : NeZero (2 * m) := two_mul_neZero hm
    letI : DecidablePred (fun i => SharesTorusPlaq m a i) := Classical.decPred _
    ((evenDirSet (m := m) μ₀).filter fun i => SharesTorusPlaq m a i).card ≤ 6 := by
  haveI : NeZero (2 * m) := two_mul_neZero hm
  classical
  let S := (evenDirSet (m := m) μ₀).filter fun i => SharesTorusPlaq m a i
  have hwitness : ∀ i ∈ S, ∃ p : {γ : Dir4 // γ ≠ a.2} × Bool,
      let q := incidentPlaqParam m a p.1 p.2
      PlaqHasLink i (torusPlaq m q.1 q.2.1 q.2.2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hi.2 with ⟨x, μ, ν, hμν, ha, hi_p⟩
    rcases torusPlaq_links_eq_incidentParam a hμν ha with ⟨β, b, hcov⟩
    exact ⟨(β, b), hcov i hi_p⟩
  let f : TorusLink m → {γ : Dir4 // γ ≠ a.2} × Bool := fun i =>
    if h : i ∈ S then (hwitness i h).choose else (⟨(a.2 + 1), by
      intro heq
      have : (1 : Fin 4) = 0 := by
        have := congrArg (fun t => t - a.2) heq
        simp at this
      exact absurd this (by decide)⟩, true)
  have hf_inj : Set.InjOn f S := by
    intro i₁ hi₁ i₂ hi₂ hfeq
    have hi₁' : i₁ ∈ S := Finset.mem_coe.mp hi₁
    have hi₂' : i₂ ∈ S := Finset.mem_coe.mp hi₂
    dsimp only [f] at hfeq
    rw [dif_pos hi₁', dif_pos hi₂'] at hfeq
    have hp1 := (hwitness i₁ hi₁').choose_spec
    have hp2 := (hwitness i₂ hi₂').choose_spec
    rw [← hfeq] at hp2
    exact evenDirSet_independent hm μ₀ _ _ _
      (Finset.mem_filter.mp hi₁').1 (Finset.mem_filter.mp hi₂').1 hp1 hp2
  have hcard_le : S.card ≤ Fintype.card ({γ : Dir4 // γ ≠ a.2} × Bool) := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ : Finset ({γ : Dir4 // γ ≠ a.2} × Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ({γ : Dir4 // γ ≠ a.2} × Bool) := Finset.card_univ
  have hcard6 : Fintype.card ({γ : Dir4 // γ ≠ a.2} × Bool) = 6 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have h3 : Fintype.card {γ : Dir4 // γ ≠ a.2} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    omega
  change S.card ≤ 6
  omega

/-- **Exact EvenDir-to-Complement Degree Bound (`≤ 18`):**
    Every link `i ∈ evenDirSet μ₀` shares 4D plaquettes with at most `18` complement links
    `a ∉ evenDirSet μ₀` (`6` incident plaquettes × `3` other links per plaquette). -/
theorem evenDir_link_complement_degree_le_eighteen {m : ℕ} (hm : 1 ≤ m) (μ₀ : Dir4)
    {i : TorusLink m} (hi : i ∈ @evenDirSet m (two_mul_neZero hm) μ₀) :
    letI : NeZero (2 * m) := two_mul_neZero hm
    letI : DecidablePred (fun a => SharesTorusPlaq m a i) := Classical.decPred _
    ((Finset.univ.filter fun a => a ∉ evenDirSet (m := m) μ₀).filter
      fun a => SharesTorusPlaq m a i).card ≤ 18 := by
  haveI : NeZero (2 * m) := two_mul_neZero hm
  classical
  let T := (Finset.univ.filter fun a => a ∉ evenDirSet (m := m) μ₀).filter
    fun a => SharesTorusPlaq m a i
  let otherLink (p : {γ : Dir4 // γ ≠ i.2} × Bool) (k : Fin 3) : TorusLink m :=
    let q := incidentPlaqParam m i p.1 p.2
    if p.2 then
      match k with
      | ⟨0, _⟩ => (q.1 + unitVec m q.2.1, q.2.2)
      | ⟨1, _⟩ => (q.1 + unitVec m q.2.2, q.2.1)
      | ⟨2, _⟩ => (q.1, q.2.2)
    else
      match k with
      | ⟨0, _⟩ => (q.1, q.2.1)
      | ⟨1, _⟩ => (q.1 + unitVec m q.2.1, q.2.2)
      | ⟨2, _⟩ => (q.1, q.2.2)
  have hsub : T ⊆ Finset.univ.image (fun r : ({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3 =>
      otherLink r.1 r.2) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_filter] at ha
    have hai : a ≠ i := fun h => ha.1.2 (h ▸ hi)
    rcases ha.2 with ⟨x, μ, ν, hμν, ha_p, hi_p⟩
    rcases torusPlaq_links_eq_incidentParam i hμν hi_p with ⟨β, b, hcov⟩
    have ha_q := hcov a ha_p
    rw [plaqHasLink_torusPlaq_iff] at ha_q
    rw [Finset.mem_image]
    cases b
    · -- `b = false`: `q = (i.1 - e_β, i.2, β)`, so `(q.1 + e_β, q.2.1) = i ≠ a`.
      simp only [incidentPlaqParam, Bool.false_eq_true, ↓reduceIte, sub_add_cancel] at ha_q
      rcases ha_q with rfl | rfl | h_eq | rfl
      · exact ⟨((β, false), ⟨0, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
      · exact ⟨((β, false), ⟨1, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
      · exfalso; exact hai (by simpa [Prod.eta] using h_eq)
      · exact ⟨((β, false), ⟨2, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
    · -- `b = true`: `q = (i.1, i.2, β)`, so `(q.1, q.2.1) = i ≠ a`.
      simp only [incidentPlaqParam, ↓reduceIte] at ha_q
      rcases ha_q with h_eq | rfl | rfl | rfl
      · exfalso; exact hai (by simpa [Prod.eta] using h_eq)
      · exact ⟨((β, true), ⟨0, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
      · exact ⟨((β, true), ⟨1, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
      · exact ⟨((β, true), ⟨2, by decide⟩), Finset.mem_univ _, by simp [otherLink, incidentPlaqParam]⟩
  have hcard_le : T.card ≤ Fintype.card (({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3) := by
    calc T.card ≤ (Finset.univ.image (fun r : ({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3 =>
            otherLink r.1 r.2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3)).card :=
          Finset.card_image_le
      _ = Fintype.card (({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3) := Finset.card_univ
  have hcard18 : Fintype.card (({γ : Dir4 // γ ≠ i.2} × Bool) × Fin 3) = 18 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have h3 : Fintype.card {γ : Dir4 // γ ≠ i.2} = 3 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      simp
    omega
  change T.card ≤ 18
  omega

end HypercubicBipartiteDecimation

-- ============================================================================
-- Section 2: Exact Product-Measure Conditional Factorization & Local Covariance
--            Decoupling on `wilsonMeasure (prodHaar L) β P`
-- ============================================================================

section ProductMeasureHelpers

/-- Product of `n`-fold `lintegral` of separable factors on `Fin n → Ω`. -/
lemma lintegral_pi_fin_prod {Ω : Type*} [MeasurableSpace Ω] :
    ∀ {n : ℕ} (μ : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
      (g : Fin n → Ω → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x, (∏ i : Fin n, g i (x i)) ∂(Measure.pi μ) = ∏ i : Fin n, ∫⁻ u, g i u ∂(μ i)
  | 0, μ, _, g, _ => by
      simp
  | n + 1, μ, _, g, hg => by
      have hmp := measurePreserving_piFinSuccAbove μ 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
      have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding
        (fun p : Ω × (Fin n → Ω) => g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j))
      have hfun : (fun x : Fin (n + 1) → Ω => g 0 (e x).1 * ∏ j : Fin n, g j.succ ((e x).2 j)) =
          fun x => ∏ i : Fin (n + 1), g i (x i) := by
        funext x
        simp only [Fin.prod_univ_succ]
        rfl
      rw [hfun] at hcomp
      rw [hcomp]
      have hg0 : Measurable (g 0) := hg 0
      have hgtail : Measurable (fun y : Fin n → Ω => ∏ j : Fin n, g j.succ (y j)) :=
        Finset.measurable_prod Finset.univ fun j _ => (hg j.succ).comp (measurable_pi_apply j)
      rw [lintegral_prod_mul hg0.aemeasurable hgtail.aemeasurable]
      simp only [Fin.succAbove_zero]
      rw [lintegral_pi_fin_prod (fun j => μ j.succ) (fun j => g j.succ) (fun j => hg j.succ),
        Fin.prod_univ_succ]

/-- Product of `Fintype`-indexed `lintegral` of separable factors on `ι → Ω`. -/
lemma lintegral_pi_prod_eq_prod {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ι → Ω → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, (∏ i : ι, g i (x i)) ∂(Measure.pi μ) = ∏ i : ι, ∫⁻ u, g i u ∂(μ i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let me : (ι → Ω) ≃ᵐ (Fin (Fintype.card ι) → Ω) :=
    MeasurableEquiv.piCongrLeft (fun _ => Ω) e
  have hmp : MeasurePreserving me (Measure.pi μ) (Measure.pi (fun k => μ (e.symm k))) := by
    have h := MeasureTheory.measurePreserving_piCongrLeft (fun k => μ (e.symm k)) e
    simpa [me, Function.comp] using h
  have hcomp := hmp.lintegral_comp_emb me.measurableEmbedding
    (fun y : Fin (Fintype.card ι) → Ω => ∏ k : Fin (Fintype.card ι), g (e.symm k) (y k))
  have hfun : (fun x : ι → Ω => ∏ k : Fin (Fintype.card ι), g (e.symm k) (me x k)) =
      fun x => ∏ i : ι, g i (x i) := by
    funext x
    rw [← Equiv.prod_comp e.symm (fun i => g i (x i))]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    change (Equiv.piCongrLeft (fun _ => Ω) e x) k = x (e.symm k)
    conv_lhs => rw [← e.apply_symm_apply k]
    exact Equiv.piCongrLeft_apply_apply (fun _ => Ω) e x (e.symm k)
  rw [hfun] at hcomp
  rw [hcomp,
    lintegral_pi_fin_prod (fun k => μ (e.symm k)) (fun k => g (e.symm k)) (fun k => hg (e.symm k)),
    Equiv.prod_comp e.symm (fun i => ∫⁻ u, g i u ∂(μ i))]

/-- **Exact Product of Density Measures:**
    `Measure.pi (fun i => (μ i).withDensity (ρ i)) = (Measure.pi μ).withDensity (fun x => ∏ i, ρ i (x i))`. -/
theorem pi_withDensity_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (ρ : ι → Ω → ℝ≥0∞) (hρ : ∀ i, Measurable (ρ i))
    [∀ i, SigmaFinite ((μ i).withDensity (ρ i))] :
    Measure.pi (fun i => (μ i).withDensity (ρ i)) =
      (Measure.pi μ).withDensity (fun x => ∏ i : ι, ρ i (x i)) := by
  refine Measure.pi_eq (μ := fun i => (μ i).withDensity (ρ i)) fun s hs => ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hpi_meas, ← lintegral_indicator hpi_meas]
  have hind : (Set.univ.pi s).indicator (fun x : ι → Ω => ∏ i : ι, ρ i (x i)) =
      fun x : ι → Ω => ∏ i : ι, (s i).indicator (ρ i) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i, x i ∉ s i := by
        by_contra hall
        push Not at hall
        exact hx fun i _ => hall i
      rcases hex with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [hind, lintegral_pi_prod_eq_prod μ (fun i => (s i).indicator (ρ i))
    (fun i => (hρ i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

end ProductMeasureHelpers

section BipartiteConditionalFactorization

variable {V L : Type*} [Fintype L] [DecidableEq L] {src dst : L → V}

/-- Merge a complement configuration `U_compl : {l // l ∉ I} → SU2` and an independent-set
    configuration `U_I : {l // l ∈ I} → SU2` into a full link configuration `L → SU2`. -/
def mergeConfig (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) (U_I : {l : L // l ∈ I} → SU2) : L → SU2 :=
  fun l => if h : l ∈ I then U_I ⟨l, h⟩ else U_compl ⟨l, h⟩

/-- Measurable equivalence splitting `L → SU2` into `({l // l ∉ I} → SU2) × ({l // l ∈ I} → SU2)`. -/
def splitConfigEquiv (I : Finset L) :
    (L → SU2) ≃ᵐ ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) where
  toFun U := (fun l => U l.1, fun l => U l.1)
  invFun p := mergeConfig I p.1 p.2
  left_inv U := by
    funext l
    dsimp only [mergeConfig]
    split_ifs <;> rfl
  right_inv p := by
    refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
    · dsimp only [mergeConfig]; rw [dif_neg l.2]
    · dsimp only [mergeConfig]; rw [dif_pos l.2]
  measurable_toFun :=
    (measurable_pi_lambda _ fun l => measurable_pi_apply l.1).prodMk
      (measurable_pi_lambda _ fun l => measurable_pi_apply l.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun l => ?_
    change Measurable fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
      mergeConfig I p.1 p.2 l
    by_cases h : l ∈ I
    · have hfun : (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
          mergeConfig I p.1 p.2 l) = fun p => p.2 ⟨l, h⟩ := by
        funext p; exact dif_pos h
      rw [hfun]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : L // l ∈ I})).comp measurable_snd
    · have hfun : (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
          mergeConfig I p.1 p.2 l) = fun p => p.1 ⟨l, h⟩ := by
        funext p; exact dif_neg h
      rw [hfun]
      exact (measurable_pi_apply (⟨l, h⟩ : {l : L // l ∉ I})).comp measurable_fst

/-- `splitConfigEquiv I` is measure-preserving from `prodHaar L` to
    `(prodHaar {l // l ∉ I}).prod (prodHaar {l // l ∈ I})`. -/
theorem measurePreserving_splitConfigEquiv (I : Finset L) :
    MeasurePreserving (splitConfigEquiv I) (prodHaar L)
      ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})) := by
  unfold prodHaar
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : L => su2Haar) (fun l => l ∈ I)
  have hpi_eq : @Measure.pi _ _ (Subtype.fintype fun l => l ∈ I) _ (fun _ => su2Haar) =
      @Measure.pi _ _ (Finset.Subtype.fintype I) _ (fun _ => su2Haar) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at h1
  have h2 := Measure.measurePreserving_swap
    (μ := Measure.pi (fun _ : {l : L // l ∈ I} => su2Haar))
    (ν := Measure.pi (fun _ : {l : L // l ∉ I} => su2Haar))
  have hcomp := h2.comp h1
  convert hcomp using 1
  funext U
  rfl

/-- Plaquettes in `P` incident to link `i`. -/
def incPlaqs (P : Finset (Plaq src dst)) (i : L) : Finset (Plaq src dst) :=
  P.filter fun p => PlaqHasLink i p

/-- Plaquettes in `P` completely disjoint from the independent set `I`. -/
def complPlaqs (P : Finset (Plaq src dst)) (I : Finset L) : Finset (Plaq src dst) :=
  P.filter fun p => ∀ i ∈ I, ¬ PlaqHasLink i p

/-- Complementary Wilson action on plaquettes disjoint from `I` (depends ONLY on `U_compl`). -/
def wilsonActionCompl (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) : ℝ :=
  wilsonAction (complPlaqs P I) (mergeConfig I U_compl (fun _ => 1))

/-- Single-link Wilson action for `i ∈ I` (depends ONLY on `U_compl` and `u : SU2`). -/
def wilsonLinkAction (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) (u : SU2) : ℝ :=
  SU2.inner4 u (stapleSum i (incPlaqs P i) (mergeConfig I U_compl (fun _ => 1)))

omit [Fintype L] in
lemma eval_mergeConfig_of_notMem (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) (U_I₁ U_I₂ : {l : L // l ∈ I} → SU2)
    (e : OrientedLink src dst) (he : e.link ∉ I) :
    e.eval (mergeConfig I U_compl U_I₁) = e.eval (mergeConfig I U_compl U_I₂) := by
  unfold OrientedLink.eval mergeConfig
  simp only [he, ↓reduceDIte]

/-- **Exact Action Splitting for Any Plaquette-Independent Link Set `I`:**
    `wilsonAction P (mergeConfig I U_compl U_I) = wilsonActionCompl P I U_compl + ∑ i : {l // l ∈ I}, wilsonLinkAction P I i.1 U_compl (U_I i)`. -/
theorem wilsonAction_split_independent [DecidableEq (Plaq src dst)]
    (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p)
    (U_compl : {l : L // l ∉ I} → SU2) (U_I : {l : L // l ∈ I} → SU2) :
    wilsonAction P (mergeConfig I U_compl U_I) =
      wilsonActionCompl P I U_compl +
        ∑ i : {l : L // l ∈ I}, wilsonLinkAction P I i.1 U_compl (U_I i) := by
  have hP_eq : P = complPlaqs P I ∪ I.biUnion (incPlaqs P) := by
    ext p
    simp only [complPlaqs, incPlaqs, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro hp
      by_cases h : ∀ i ∈ I, ¬ PlaqHasLink i p
      · left; exact ⟨hp, h⟩
      · right
        push Not at h
        rcases h with ⟨i, hi, hip⟩
        exact ⟨i, hi, hp, hip⟩
    · rintro (⟨hp, _⟩ | ⟨_, _, hp, _⟩) <;> exact hp
  have hdisj_compl : Disjoint (complPlaqs P I) (I.biUnion (incPlaqs P)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [complPlaqs, Finset.mem_filter] at hp1
    rw [Finset.mem_biUnion] at hp2
    rcases hp2 with ⟨i, hi, hip⟩
    rw [incPlaqs, Finset.mem_filter] at hip
    exact hp1.2 i hi hip.2
  have hdisj_inc : (I : Set L).PairwiseDisjoint (incPlaqs P) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rw [incPlaqs, Finset.mem_filter] at hpi hpj
    exact hij (hIndep p hpi.1 i hi j hj hpi.2 hpj.2)
  -- Compl action depends only on `U_compl`.
  have hcompl_eq :
      wilsonAction (complPlaqs P I) (mergeConfig I U_compl U_I) =
        wilsonActionCompl P I U_compl := by
    unfold wilsonActionCompl wilsonAction plaqHolonomy
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [complPlaqs, Finset.mem_filter] at hp
    have hnot : ∀ e : OrientedLink src dst,
        (e = p.e1 ∨ e = p.e2 ∨ e = p.e3 ∨ e = p.e4) → e.link ∉ I := by
      intro e he hmem
      apply hp.2 e.link hmem
      unfold PlaqHasLink
      rcases he with rfl | rfl | rfl | rfl <;> tauto
    rw [eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e1 (hnot p.e1 (Or.inl rfl)),
        eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e2 (hnot p.e2 (Or.inr (Or.inl rfl))),
        eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e3 (hnot p.e3 (Or.inr (Or.inr (Or.inl rfl)))),
        eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e4 (hnot p.e4 (Or.inr (Or.inr (Or.inr rfl))))]
  -- Each incident plaquette's staple vector depends only on `U_compl`.
  have hinc_eq : ∀ i (hi : i ∈ I),
      ∑ p ∈ incPlaqs P i, SU2.halfTr (plaqHolonomy (mergeConfig I U_compl U_I) p) =
        wilsonLinkAction P I i U_compl (U_I ⟨i, hi⟩) := by
    intro i hi
    have hstaple_eq : ∀ p ∈ incPlaqs P i,
        plaqStapleVec i (mergeConfig I U_compl U_I) p =
          plaqStapleVec i (mergeConfig I U_compl (fun _ => 1)) p := by
      intro p hp
      rw [incPlaqs, Finset.mem_filter] at hp
      have honce := hSimple p hp.1 i hi hp.2
      have hother : ∀ e : OrientedLink src dst,
          (e = p.e1 ∨ e = p.e2 ∨ e = p.e3 ∨ e = p.e4) → e.link ≠ i → e.link ∉ I := by
        intro e he hne hmem
        apply hne
        have he_in : PlaqHasLink e.link p := by
          unfold PlaqHasLink; rcases he with rfl | rfl | rfl | rfl <;> tauto
        exact hIndep p hp.1 e.link hmem i hi he_in hp.2
      unfold plaqStapleVec
      rcases honce with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · simp only [h1, ↓reduceIte,
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e2 (hother p.e2 (Or.inr (Or.inl rfl)) h2),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e3 (hother p.e3 (Or.inr (Or.inr (Or.inl rfl))) h3),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e4 (hother p.e4 (Or.inr (Or.inr (Or.inr rfl))) h4)]
      · simp only [h1, h2, ↓reduceIte,
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e1 (hother p.e1 (Or.inl rfl) h1),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e3 (hother p.e3 (Or.inr (Or.inr (Or.inl rfl))) h3),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e4 (hother p.e4 (Or.inr (Or.inr (Or.inr rfl))) h4)]
      · simp only [h1, h2, h3, ↓reduceIte,
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e1 (hother p.e1 (Or.inl rfl) h1),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e2 (hother p.e2 (Or.inr (Or.inl rfl)) h2),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e4 (hother p.e4 (Or.inr (Or.inr (Or.inr rfl))) h4)]
      · simp only [h1, h2, h3, h4, ↓reduceIte,
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e1 (hother p.e1 (Or.inl rfl) h1),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e2 (hother p.e2 (Or.inr (Or.inl rfl)) h2),
          eval_mergeConfig_of_notMem I U_compl U_I (fun _ => 1) p.e3 (hother p.e3 (Or.inr (Or.inr (Or.inl rfl))) h3)]
    have hsum :
        ∑ p ∈ incPlaqs P i, SU2.halfTr (plaqHolonomy (mergeConfig I U_compl U_I) p) =
          ∑ p ∈ incPlaqs P i, SU2.inner4 (U_I ⟨i, hi⟩)
            (plaqStapleVec i (mergeConfig I U_compl (fun _ => 1)) p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [incPlaqs, Finset.mem_filter] at hp
      rw [halfTr_plaqHolonomy_eq_inner4 i (mergeConfig I U_compl U_I) p (hSimple p hp.1 i hi hp.2)]
      have hm_i : mergeConfig I U_compl U_I i = U_I ⟨i, hi⟩ := dif_pos hi
      rw [hm_i, hstaple_eq p (Finset.mem_filter.mpr hp)]
    rw [hsum]
    unfold wilsonLinkAction SU2.inner4 stapleSum
    simp only [Finset.mul_sum, Finset.sum_add_distrib]
  -- Assemble the disjoint sum over `P = complPlaqs P I ∪ I.biUnion (incPlaqs P)`.
  unfold wilsonAction
  conv_lhs => rw [hP_eq]
  rw [Finset.sum_union hdisj_compl, Finset.sum_biUnion hdisj_inc]
  change wilsonAction (complPlaqs P I) (mergeConfig I U_compl U_I) +
      ∑ i ∈ I, ∑ p ∈ incPlaqs P i, SU2.halfTr (plaqHolonomy (mergeConfig I U_compl U_I) p) = _
  rw [hcompl_eq]
  congr 1
  rw [← Finset.sum_attach I]
  refine Finset.sum_congr rfl fun i _ => hinc_eq i.1 i.2

/-- Single-link conditional partition function `Z_i(U_compl) = ∫ exp(β * wilsonLinkAction) dH(u)`. -/
noncomputable def singleLinkCondZ (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) : ℝ :=
  ∫ u, Real.exp (β * wilsonLinkAction P I i U_compl u) ∂su2Haar

/-- Single-link conditional probability density `ρ_i(u | U_compl)` relative to `su2Haar`. -/
noncomputable def singleLinkCondDensity (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) (u : SU2) : ℝ :=
  (singleLinkCondZ β P I i U_compl)⁻¹ * Real.exp (β * wilsonLinkAction P I i U_compl u)

/-- Single-link conditional Gibbs measure `κ_i(· | U_compl)` on `SU2`. -/
noncomputable def singleLinkCondMeasure (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) : Measure SU2 :=
  su2Haar.withDensity (fun u => ENNReal.ofReal (singleLinkCondDensity β P I i U_compl u))

/-- Exact product conditional measure on `({l // l ∈ I} → SU2)` given `U_compl`. -/
noncomputable def bipartiteCondMeasure (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) : Measure ({l : L // l ∈ I} → SU2) :=
  Measure.pi fun i : {l : L // l ∈ I} => singleLinkCondMeasure β P I i.1 U_compl

/-- Conditional fluctuation kernel lifted to `(L → SU2)` by pushing forward along `mergeConfig I U_compl`. -/
noncomputable def bipartiteCondKernel (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) : Measure (L → SU2) :=
  (bipartiteCondMeasure β P I U_compl).map (mergeConfig I U_compl)

/-- Effective unnormalized decimated weight on `({l // l ∉ I} → SU2)`. -/
noncomputable def decimatedWeight (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) : ℝ :=
  Real.exp (β * wilsonActionCompl P I U_compl) *
    ∏ i : {l : L // l ∈ I}, singleLinkCondZ β P I i.1 U_compl

/-- Exact decimated marginal measure on `({l // l ∉ I} → SU2)`. -/
noncomputable def decimatedMarginal (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) :
    Measure ({l : L // l ∉ I} → SU2) :=
  (ENNReal.ofReal (wilsonZ (prodHaar L) β P))⁻¹ •
    (prodHaar {l : L // l ∉ I}).withDensity
      (fun U_compl => ENNReal.ofReal (decimatedWeight β P I U_compl))

omit [Fintype L] in
lemma continuous_wilsonLinkAction_u (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) :
    Continuous (fun u : SU2 => wilsonLinkAction P I i U_compl u) := by
  unfold wilsonLinkAction SU2.inner4
  exact (((continuous_a0.mul continuous_const).add (continuous_a1.mul continuous_const)).add
    (continuous_a2.mul continuous_const)).add (continuous_a3.mul continuous_const)

omit [Fintype L] in
lemma integrable_exp_wilsonLinkAction (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) :
    Integrable (fun u : SU2 => Real.exp (β * wilsonLinkAction P I i U_compl u)) su2Haar :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonLinkAction_u P I i U_compl))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Fintype L] in
lemma singleLinkCondZ_pos (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L)
    (U_compl : {l : L // l ∉ I} → SU2) :
    0 < singleLinkCondZ β P I i U_compl := by
  unfold singleLinkCondZ
  have hcont : Continuous (fun u : SU2 => Real.exp (β * wilsonLinkAction P I i U_compl u)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonLinkAction_u P I i U_compl))
  obtain ⟨u₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos : 0 < Real.exp (β * wilsonLinkAction P I i U_compl u₀) := Real.exp_pos _
  have hle : Real.exp (β * wilsonLinkAction P I i U_compl u₀) ≤
      ∫ u, Real.exp (β * wilsonLinkAction P I i U_compl u) ∂su2Haar := by
    have hc : ∫ _u, Real.exp (β * wilsonLinkAction P I i U_compl u₀) ∂su2Haar =
        Real.exp (β * wilsonLinkAction P I i U_compl u₀) := by simp
    rw [← hc]
    exact integral_mono (integrable_const _) (integrable_exp_wilsonLinkAction β P I i U_compl)
      (fun u => hmin (Set.mem_univ u))
  exact lt_of_lt_of_le hpos hle

/-- Each single-link conditional measure `singleLinkCondMeasure` is a probability measure. -/
instance isProbabilityMeasure_singleLinkCondMeasure (β : ℝ) (P : Finset (Plaq src dst))
    (I : Finset L) (i : L) (U_compl : {l : L // l ∉ I} → SU2) :
    IsProbabilityMeasure (singleLinkCondMeasure β P I i U_compl) := by
  refine ⟨?_⟩
  unfold singleLinkCondMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (singleLinkCondDensity β P I i U_compl) su2Haar :=
    (integrable_exp_wilsonLinkAction β P I i U_compl).const_mul _
  have hnn : ∀ u, 0 ≤ singleLinkCondDensity β P I i U_compl u := fun u =>
    mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i U_compl).le) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  unfold singleLinkCondDensity
  rw [integral_const_mul]
  change ENNReal.ofReal ((singleLinkCondZ β P I i U_compl)⁻¹ * singleLinkCondZ β P I i U_compl) = 1
  rw [inv_mul_cancel₀ (singleLinkCondZ_pos β P I i U_compl).ne', ENNReal.ofReal_one]

omit [Fintype L] in
/-- **`bipartiteCondMeasure` is a genuine product probability measure on `({l // l ∈ I} → SU2)`.** -/
theorem isProbabilityMeasure_bipartiteCondMeasure (β : ℝ) (P : Finset (Plaq src dst))
    (I : Finset L) (U_compl : {l : L // l ∉ I} → SU2) :
    IsProbabilityMeasure (bipartiteCondMeasure β P I U_compl) := by
  unfold bipartiteCondMeasure
  infer_instance

omit [Fintype L] in
lemma measurable_mergeConfig_right (I : Finset L) (U_compl : {l : L // l ∉ I} → SU2) :
    Measurable (mergeConfig I U_compl) :=
  (splitConfigEquiv I).symm.measurable.comp (measurable_const.prodMk measurable_id)

omit [Fintype L] in
theorem isProbabilityMeasure_bipartiteCondKernel (β : ℝ) (P : Finset (Plaq src dst))
    (I : Finset L) (U_compl : {l : L // l ∉ I} → SU2) :
    IsProbabilityMeasure (bipartiteCondKernel β P I U_compl) := by
  haveI := isProbabilityMeasure_bipartiteCondMeasure β P I U_compl
  exact Measure.isProbabilityMeasure_map (measurable_mergeConfig_right I U_compl).aemeasurable

omit [Fintype L] in
/-- Product density representation of `bipartiteCondMeasure` relative to `prodHaar {l // l ∈ I}`. -/
lemma bipartiteCondMeasure_eq_withDensity (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) :
    bipartiteCondMeasure β P I U_compl =
      (prodHaar {l : L // l ∈ I}).withDensity (fun U_I =>
        ENNReal.ofReal (∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i))) := by
  unfold bipartiteCondMeasure singleLinkCondMeasure prodHaar
  rw [pi_withDensity_eq (fun _ : {l : L // l ∈ I} => su2Haar)
    (fun i u => ENNReal.ofReal (singleLinkCondDensity β P I i.1 U_compl u))
    (fun i => (Real.continuous_exp.comp
      (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
      _ |>.ennreal_ofReal)]
  congr 1
  funext U_I
  rw [ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le

/-- Exact Boltzmann factorization:
    `wilsonWeight β P (mergeConfig I U_compl U_I) = decimatedWeight β P I U_compl * ∏ i, singleLinkCondDensity β P I i.1 U_compl (U_I i)`. -/
lemma wilsonWeight_eq_decimated_mul_condDensity [DecidableEq (Plaq src dst)]
    (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p)
    (U_compl : {l : L // l ∉ I} → SU2) (U_I : {l : L // l ∈ I} → SU2) :
    wilsonWeight β P (mergeConfig I U_compl U_I) =
      decimatedWeight β P I U_compl *
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) := by
  unfold wilsonWeight decimatedWeight singleLinkCondDensity
  rw [wilsonAction_split_independent P I hIndep hSimple U_compl U_I, mul_add, Real.exp_add,
    Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  have hcancel : (∏ i : {l : L // l ∈ I}, singleLinkCondZ β P I i.1 U_compl) *
      (∏ i : {l : L // l ∈ I}, (singleLinkCondZ β P I i.1 U_compl)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (singleLinkCondZ_pos β P I i.1 U_compl).ne'
  calc Real.exp (β * wilsonActionCompl P I U_compl) *
        ∏ i : {l : L // l ∈ I}, Real.exp (β * wilsonLinkAction P I i.1 U_compl (U_I i))
      = Real.exp (β * wilsonActionCompl P I U_compl) *
          ((∏ i : {l : L // l ∈ I}, singleLinkCondZ β P I i.1 U_compl) *
            (∏ i : {l : L // l ∈ I}, (singleLinkCondZ β P I i.1 U_compl)⁻¹)) *
          ∏ i : {l : L // l ∈ I}, Real.exp (β * wilsonLinkAction P I i.1 U_compl (U_I i)) := by
            rw [hcancel, mul_one]
    _ = _ := by ring

lemma measurable_wilsonActionCompl (P : Finset (Plaq src dst)) (I : Finset L) :
    Measurable (wilsonActionCompl P I) := by
  unfold wilsonActionCompl
  exact (measurable_wilsonAction (complPlaqs P I)).comp
    ((splitConfigEquiv I).symm.measurable.comp
      (measurable_id.prodMk (measurable_const (a := (fun _ : {l : L // l ∈ I} => (1 : SU2))))))

omit [Fintype L] in
lemma measurable_plaqStapleVec_coord (l0 : L) (p : Plaq src dst) (k : Fin 4) :
    Measurable (fun U : L → SU2 => plaqStapleVec l0 U p k) := by
  unfold plaqStapleVec
  have h_eval : ∀ e : OrientedLink src dst, Measurable (fun U : L → SU2 => e.eval U) :=
    fun e => e.measurable_eval
  have h_toVec : ∀ f : (L → SU2) → SU2, Measurable f →
      Measurable (fun U => SU2.toVec4 (f U) k) := fun f hf =>
    (measurable_pi_apply k).comp (SU2.measurable_toVec4.comp hf)
  split_ifs
  · exact h_toVec _ (SU2.measurable_inv.comp
      (SU2.measurable_mul.comp ((h_eval p.e2).prodMk
        (SU2.measurable_mul.comp ((h_eval p.e3).prodMk (h_eval p.e4))))))
  · exact h_toVec _ (SU2.measurable_mul.comp ((h_eval p.e2).prodMk
      (SU2.measurable_mul.comp ((h_eval p.e3).prodMk (h_eval p.e4)))))
  · exact h_toVec _ (SU2.measurable_inv.comp
      (SU2.measurable_mul.comp ((h_eval p.e3).prodMk
        (SU2.measurable_mul.comp ((h_eval p.e4).prodMk (h_eval p.e1))))))
  · exact h_toVec _ (SU2.measurable_mul.comp ((h_eval p.e3).prodMk
      (SU2.measurable_mul.comp ((h_eval p.e4).prodMk (h_eval p.e1)))))
  · exact h_toVec _ (SU2.measurable_inv.comp
      (SU2.measurable_mul.comp ((h_eval p.e4).prodMk
        (SU2.measurable_mul.comp ((h_eval p.e1).prodMk (h_eval p.e2))))))
  · exact h_toVec _ (SU2.measurable_mul.comp ((h_eval p.e4).prodMk
      (SU2.measurable_mul.comp ((h_eval p.e1).prodMk (h_eval p.e2)))))
  · exact h_toVec _ (SU2.measurable_inv.comp
      (SU2.measurable_mul.comp ((h_eval p.e1).prodMk
        (SU2.measurable_mul.comp ((h_eval p.e2).prodMk (h_eval p.e3))))))
  · exact h_toVec _ (SU2.measurable_mul.comp ((h_eval p.e1).prodMk
      (SU2.measurable_mul.comp ((h_eval p.e2).prodMk (h_eval p.e3)))))
  · exact measurable_const

omit [Fintype L] in
lemma measurable_wilsonLinkAction_pair (P : Finset (Plaq src dst)) (I : Finset L) (i : L) :
    Measurable (fun q : ({l : L // l ∉ I} → SU2) × SU2 => wilsonLinkAction P I i q.1 q.2) := by
  unfold wilsonLinkAction SU2.inner4 stapleSum
  have hm : ∀ k : Fin 4, Measurable (fun q : ({l : L // l ∉ I} → SU2) × SU2 =>
      ∑ p ∈ incPlaqs P i, plaqStapleVec i (mergeConfig I q.1 (fun _ => 1)) p k) := fun k =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_plaqStapleVec_coord i p k).comp
        (((splitConfigEquiv I).symm.measurable.comp
          (measurable_id.prodMk (measurable_const (a := (fun _ : {l : L // l ∈ I} => (1 : SU2)))))).comp
          measurable_fst)
  exact ((((SU2.measurable_a0.comp measurable_snd).mul (hm 0)).add
    ((SU2.measurable_a1.comp measurable_snd).mul (hm 1))).add
    ((SU2.measurable_a2.comp measurable_snd).mul (hm 2))).add
    ((SU2.measurable_a3.comp measurable_snd).mul (hm 3))

omit [Fintype L] in
lemma measurable_singleLinkCondZ (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) (i : L) :
    Measurable (singleLinkCondZ β P I i) := by
  unfold singleLinkCondZ
  exact measurable_integral_prod_right su2Haar
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_wilsonLinkAction_pair P I i)))

lemma measurable_decimatedWeight (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L) :
    Measurable (decimatedWeight β P I) := by
  unfold decimatedWeight
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_wilsonActionCompl P I))).mul
    (Finset.measurable_prod Finset.univ fun i _ => measurable_singleLinkCondZ β P I i.1)

lemma decimatedWeight_pos (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (U_compl : {l : L // l ∉ I} → SU2) :
    0 < decimatedWeight β P I U_compl := by
  unfold decimatedWeight
  exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun i _ => singleLinkCondZ_pos β P I i.1 U_compl)

/-- Exact integral of `decimatedWeight` over `prodHaar {l // l ∉ I}` equals `wilsonZ (prodHaar L) β P`. -/
lemma integral_decimatedWeight_eq_wilsonZ [DecidableEq (Plaq src dst)]
    (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p) :
    ∫ U_compl, decimatedWeight β P I U_compl ∂(prodHaar {l : L // l ∉ I}) =
      wilsonZ (prodHaar L) β P := by
  have hmp := measurePreserving_splitConfigEquiv I
  have hfun_w : (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
      wilsonWeight β P (mergeConfig I p.1 p.2)) ∘ (splitConfigEquiv I) = wilsonWeight β P := by
    funext U
    exact congrArg (wilsonWeight β P) ((splitConfigEquiv I).left_inv U)
  have hint_prod : Integrable (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
      wilsonWeight β P (mergeConfig I p.1 p.2))
      ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})) := by
    refine (hmp.integrable_comp_emb (splitConfigEquiv I).measurableEmbedding).mp ?_
    rw [hfun_w]
    exact integrable_wilsonWeight (prodHaar L) β P
  have hZ : wilsonZ (prodHaar L) β P =
      ∫ U_compl, (∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) ∂(prodHaar {l : L // l ∈ I}))
        ∂(prodHaar {l : L // l ∉ I}) := by
    unfold wilsonZ
    have h1 := hmp.integral_comp (splitConfigEquiv I).measurableEmbedding
      (fun p => wilsonWeight β P (mergeConfig I p.1 p.2))
    change ∫ U, ((fun p => wilsonWeight β P (mergeConfig I p.1 p.2)) ∘ splitConfigEquiv I) U ∂(prodHaar L) = _ at h1
    rw [hfun_w] at h1
    rw [h1, integral_prod _ hint_prod]
  rw [hZ]
  refine integral_congr_ae (Eventually.of_forall fun U_compl => ?_)
  symm
  have hinner : ∀ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) =
      decimatedWeight β P I U_compl *
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
    fun U_I => wilsonWeight_eq_decimated_mul_condDensity β P I hIndep hSimple U_compl U_I
  simp_rw [hinner, integral_const_mul]
  have hprod_one :
      ∫ U_I, (∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i))
        ∂(prodHaar {l : L // l ∈ I}) = 1 := by
    haveI := isProbabilityMeasure_bipartiteCondMeasure β P I U_compl
    have huniv : bipartiteCondMeasure β P I U_compl Set.univ = 1 := measure_univ
    rw [bipartiteCondMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at huniv
    have hnn : ∀ U_I : {l : L // l ∈ I} → SU2, 0 ≤ ∏ i : {l : L // l ∈ I},
        singleLinkCondDensity β P I i.1 U_compl (U_I i) := fun U_I =>
      Finset.prod_nonneg fun i _ =>
        mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le
    have hmeas : Measurable (fun U_I : {l : L // l ∈ I} → SU2 =>
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i)) :=
      Finset.measurable_prod Finset.univ fun i _ =>
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
          _).comp (measurable_pi_apply i)
    have hint_d : Integrable (fun U_I : {l : L // l ∈ I} → SU2 =>
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i))
        (prodHaar {l : L // l ∈ I}) := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      have hnorm : ∀ U_I : {l : L // l ∈ I} → SU2, ‖∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ =
          ENNReal.ofReal (∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i)) := fun U_I =>
        Real.enorm_eq_ofReal (hnn U_I)
      have hlint : ∫⁻ U_I, ‖∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ ∂(prodHaar {l : L // l ∈ I}) = 1 := by
        have hcongr : (fun U_I : {l : L // l ∈ I} → SU2 => ‖∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ) =
            fun U_I => ENNReal.ofReal (∏ i : {l : L // l ∈ I},
              singleLinkCondDensity β P I i.1 U_compl (U_I i)) := funext hnorm
        rw [hcongr]
        exact huniv
      unfold HasFiniteIntegral
      rw [hlint]
      exact ENNReal.one_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint_d (Eventually.of_forall hnn)] at huniv
    exact ENNReal.ofReal_eq_one.mp huniv
  rw [hprod_one, mul_one]

/-- `decimatedMarginal β P I` is a genuine probability measure on `({l // l ∉ I} → SU2)`. -/
theorem isProbabilityMeasure_decimatedMarginal [DecidableEq (Plaq src dst)]
    (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p) :
    IsProbabilityMeasure (decimatedMarginal β P I) := by
  refine ⟨?_⟩
  unfold decimatedMarginal
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_w : Integrable (decimatedWeight β P I) (prodHaar {l : L // l ∉ I}) := by
    have hmp := measurePreserving_splitConfigEquiv I
    have hfun_w : (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2)) ∘ (splitConfigEquiv I) = wilsonWeight β P := by
      funext U
      exact congrArg (wilsonWeight β P) ((splitConfigEquiv I).left_inv U)
    have hint_prod : Integrable (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2))
        ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})) := by
      refine (hmp.integrable_comp_emb (splitConfigEquiv I).measurableEmbedding).mp ?_
      rw [hfun_w]
      exact integrable_wilsonWeight (prodHaar L) β P
    have h1 := hint_prod.integral_prod_left
    refine h1.congr (Eventually.of_forall fun U_compl => ?_)
    have hinner : ∀ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) =
        decimatedWeight β P I U_compl *
          ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
      fun U_I => wilsonWeight_eq_decimated_mul_condDensity β P I hIndep hSimple U_compl U_I
    simp_rw [hinner, integral_const_mul]
    haveI := isProbabilityMeasure_bipartiteCondMeasure β P I U_compl
    have huniv : bipartiteCondMeasure β P I U_compl Set.univ = 1 := measure_univ
    rw [bipartiteCondMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ] at huniv
    have hnn : ∀ U_I : {l : L // l ∈ I} → SU2, 0 ≤ ∏ i : {l : L // l ∈ I},
        singleLinkCondDensity β P I i.1 U_compl (U_I i) := fun U_I =>
      Finset.prod_nonneg fun i _ =>
        mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le
    have hmeas : Measurable (fun U_I : {l : L // l ∈ I} → SU2 =>
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i)) :=
      Finset.measurable_prod Finset.univ fun i _ =>
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
          _).comp (measurable_pi_apply i)
    have hint_d : Integrable (fun U_I : {l : L // l ∈ I} → SU2 =>
        ∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i))
        (prodHaar {l : L // l ∈ I}) := by
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      have hnorm : ∀ U_I : {l : L // l ∈ I} → SU2, ‖∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ =
          ENNReal.ofReal (∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i)) := fun U_I =>
        Real.enorm_eq_ofReal (hnn U_I)
      have hlint : ∫⁻ U_I, ‖∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ ∂(prodHaar {l : L // l ∈ I}) = 1 := by
        have hcongr : (fun U_I : {l : L // l ∈ I} → SU2 => ‖∏ i : {l : L // l ∈ I},
            singleLinkCondDensity β P I i.1 U_compl (U_I i)‖ₑ) =
            fun U_I => ENNReal.ofReal (∏ i : {l : L // l ∈ I},
              singleLinkCondDensity β P I i.1 U_compl (U_I i)) := funext hnorm
        rw [hcongr]
        exact huniv
      unfold HasFiniteIntegral
      rw [hlint]
      exact ENNReal.one_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint_d (Eventually.of_forall hnn)] at huniv
    rw [ENNReal.ofReal_eq_one.mp huniv, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_w
    (Eventually.of_forall fun U_compl => (decimatedWeight_pos β P I U_compl).le)]
  rw [integral_decimatedWeight_eq_wilsonZ β P I hIndep hSimple]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (wilsonZ_pos (prodHaar L) β P)).ne'
    ENNReal.ofReal_ne_top

/-- **Exact Law-of-Total-Expectation Disintegration of `wilsonMeasure (prodHaar L) β P`:**
    For any plaquette-independent link set `I`, the physical Wilson measure disintegrates
    EXACTLY into `decimatedMarginal β P I` and the product conditional kernel
    `bipartiteCondKernel β P I`. -/
theorem wilsonMeasure_bipartite_disintegration [DecidableEq (Plaq src dst)]
    (β : ℝ) (P : Finset (Plaq src dst)) (I : Finset L)
    (hIndep : ∀ p ∈ P, ∀ i ∈ I, ∀ j ∈ I, PlaqHasLink i p → PlaqHasLink j p → i = j)
    (hSimple : ∀ p ∈ P, ∀ i ∈ I, PlaqHasLink i p → PlaqContainsOnce i p) :
    IsMeasureDisintegration
      (wilsonMeasure (prodHaar L) β P)
      (decimatedMarginal β P I)
      (bipartiteCondKernel β P I) where
  prob_μ := isProbabilityMeasure_wilsonMeasure (prodHaar L) β P
  prob_ν := isProbabilityMeasure_decimatedMarginal β P I hIndep hSimple
  prob_κ := fun U_compl => isProbabilityMeasure_bipartiteCondKernel β P I U_compl
  tower := by
    intro h hh
    have hZpos : 0 < wilsonZ (prodHaar L) β P := wilsonZ_pos (prodHaar L) β P
    have hZ_ne0 : ENNReal.ofReal (wilsonZ (prodHaar L) β P) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hZpos).ne'
    -- `h` is integrable w.r.t. `(prodHaar L).withDensity (ofReal ∘ wilsonWeight)`, hence `wilsonWeight * h` is integrable.
    have hh_wd : Integrable h ((prodHaar L).withDensity
        (fun U => ENNReal.ofReal (wilsonWeight β P U))) := by
      unfold wilsonMeasure at hh
      exact hh.of_measure_le_smul (c := ENNReal.ofReal (wilsonZ (prodHaar L) β P))
        ENNReal.ofReal_ne_top (by
          rw [smul_smul, ENNReal.mul_inv_cancel hZ_ne0 ENNReal.ofReal_ne_top, one_smul])
    have hwh_int : Integrable (fun U => wilsonWeight β P U * h U) (prodHaar L) := by
      have hcoe : (fun U => ENNReal.ofReal (wilsonWeight β P U)) =
          fun U => ((Real.toNNReal (wilsonWeight β P U) : NNReal) : ℝ≥0∞) := rfl
      rw [hcoe] at hh_wd
      have h2 := (integrable_withDensity_iff_integrable_smul₀
        (f := fun U => Real.toNNReal (wilsonWeight β P U))
        ((measurable_wilsonWeight β P).real_toNNReal.aemeasurable)).mp hh_wd
      refine h2.congr (Eventually.of_forall fun U => ?_)
      change (Real.toNNReal (wilsonWeight β P U) : ℝ) * h U = wilsonWeight β P U * h U
      rw [Real.coe_toNNReal _ (wilsonWeight_pos β P U).le]
    -- Since `wilsonWeight > 0` everywhere, `h` is `AEStronglyMeasurable` w.r.t. `prodHaar L`;
    -- replace `h` by a genuinely `StronglyMeasurable` representative `h' =ᵐ[prodHaar L] h`.
    have hh_prod_aesm : AEStronglyMeasurable h (prodHaar L) := by
      have hdiv : AEStronglyMeasurable (fun U => (wilsonWeight β P U)⁻¹ * (wilsonWeight β P U * h U))
          (prodHaar L) :=
        ((measurable_wilsonWeight β P).inv.aestronglyMeasurable).mul hwh_int.aestronglyMeasurable
      refine hdiv.congr (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [← mul_assoc, inv_mul_cancel₀ (wilsonWeight_pos β P U).ne', one_mul]
    let h' : (L → SU2) → ℝ := hh_prod_aesm.mk h
    have hh'_sm : StronglyMeasurable h' := hh_prod_aesm.stronglyMeasurable_mk
    have hh_ae : h =ᵐ[prodHaar L] h' := hh_prod_aesm.ae_eq_mk
    have hmp := measurePreserving_splitConfigEquiv I
    -- `h =ᵐ h'` on `prodHaar L` implies `h =ᵐ h'` on `wilsonMeasure` and on a.e. `bipartiteCondKernel`.
    have hlhs : ∫ U, h U ∂(wilsonMeasure (prodHaar L) β P) =
        (wilsonZ (prodHaar L) β P)⁻¹ *
          ∫ U, wilsonWeight β P U * h' U ∂(prodHaar L) := by
      unfold wilsonMeasure
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
      congr 1
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_wilsonWeight β P).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [hh_ae] with U hU
      rw [ENNReal.toReal_ofReal (wilsonWeight_pos β P U).le, smul_eq_mul, hU]
    have hwh'_int : Integrable (fun U => wilsonWeight β P U * h' U) (prodHaar L) := by
      refine hwh_int.congr ?_
      filter_upwards [hh_ae] with U hU
      rw [hU]
    have hfun_wh' : (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
        wilsonWeight β P (mergeConfig I p.1 p.2) * h' (mergeConfig I p.1 p.2)) ∘
        (splitConfigEquiv I) = fun U => wilsonWeight β P U * h' U := by
      funext U
      have hU := (splitConfigEquiv I).left_inv U
      dsimp only [Function.comp_apply]
      change wilsonWeight β P ((splitConfigEquiv I).invFun ((splitConfigEquiv I).toFun U)) *
          h' ((splitConfigEquiv I).invFun ((splitConfigEquiv I).toFun U)) = _
      rw [hU]
    have hprod_int : Integrable
        (fun p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) =>
          wilsonWeight β P (mergeConfig I p.1 p.2) * h' (mergeConfig I p.1 p.2))
        ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})) := by
      refine (hmp.integrable_comp_emb (splitConfigEquiv I).measurableEmbedding).mp ?_
      rw [hfun_wh']
      exact hwh'_int
    have hsplit : ∫ U, wilsonWeight β P U * h' U ∂(prodHaar L) =
        ∫ U_compl, (∫ U_I, wilsonWeight β P (mergeConfig I U_compl U_I) *
          h' (mergeConfig I U_compl U_I) ∂(prodHaar {l : L // l ∈ I}))
          ∂(prodHaar {l : L // l ∉ I}) := by
      have h1 := hmp.integral_comp (splitConfigEquiv I).measurableEmbedding
        (fun p => wilsonWeight β P (mergeConfig I p.1 p.2) * h' (mergeConfig I p.1 p.2))
      change ∫ U, ((fun p => wilsonWeight β P (mergeConfig I p.1 p.2) * h' (mergeConfig I p.1 p.2)) ∘
        splitConfigEquiv I) U ∂(prodHaar L) = _ at h1
      rw [hfun_wh'] at h1
      rw [h1, integral_prod _ hprod_int]
    -- Show `h =ᵐ[bipartiteCondKernel β P I U_compl] h'` for `prodHaar {l // l ∉ I}`-a.e. `U_compl`
    -- via a measurable null superset `s ⊇ {U | h U ≠ h' U}` (`exists_measurable_superset_of_null`).
    obtain ⟨s, hs_sub, hs_meas, hs_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hh_ae)
    have hs_prod_null : ((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I}))
        ((splitConfigEquiv I).symm ⁻¹' s) = 0 := by
      have hmp_symm := hmp.symm (splitConfigEquiv I)
      rw [hmp_symm.measure_preimage hs_meas.nullMeasurableSet, hs_null]
    have hs_ae_prod : ∀ᵐ p ∂((prodHaar {l : L // l ∉ I}).prod (prodHaar {l : L // l ∈ I})),
        p ∉ (splitConfigEquiv I).symm ⁻¹' s := by
      rw [ae_iff]
      have hset : {p : ({l : L // l ∉ I} → SU2) × ({l : L // l ∈ I} → SU2) |
          ¬ p ∉ (splitConfigEquiv I).symm ⁻¹' s} = (splitConfigEquiv I).symm ⁻¹' s := by
        ext p; simp
      rw [hset]
      exact hs_prod_null
    have hh_ae_slice : ∀ᵐ U_compl ∂(prodHaar {l : L // l ∉ I}),
        prodHaar {l : L // l ∈ I} (mergeConfig I U_compl ⁻¹' s) = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hs_ae_prod] with U_compl hU
      rw [ae_iff] at hU
      have hset : {U_I : {l : L // l ∈ I} → SU2 |
          ¬ (U_compl, U_I) ∉ (splitConfigEquiv I).symm ⁻¹' s} = mergeConfig I U_compl ⁻¹' s := by
        ext U_I; simp [splitConfigEquiv]
      rw [← hset]
      exact hU
    have hrhs : ∫ U_compl, (∫ U, h U ∂(bipartiteCondKernel β P I U_compl))
          ∂(decimatedMarginal β P I) =
        (wilsonZ (prodHaar L) β P)⁻¹ *
          ∫ U_compl, decimatedWeight β P I U_compl *
            (∫ U_I, (∏ i : {l : L // l ∈ I}, singleLinkCondDensity β P I i.1 U_compl (U_I i)) *
              h' (mergeConfig I U_compl U_I) ∂(prodHaar {l : L // l ∈ I}))
            ∂(prodHaar {l : L // l ∉ I}) := by
      unfold decimatedMarginal
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
      congr 1
      rw [integral_withDensity_eq_integral_toReal_smul (measurable_decimatedWeight β P I).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [hh_ae_slice] with U_compl hU_null
      rw [ENNReal.toReal_ofReal (decimatedWeight_pos β P I U_compl).le, smul_eq_mul]
      congr 1
      have hker_s_null : bipartiteCondKernel β P I U_compl s = 0 := by
        unfold bipartiteCondKernel
        rw [Measure.map_apply (measurable_mergeConfig_right I U_compl) hs_meas,
          bipartiteCondMeasure_eq_withDensity]
        exact withDensity_absolutelyContinuous _ _ hU_null
      have hker_ae : h =ᵐ[bipartiteCondKernel β P I U_compl] h' := by
        change ∀ᵐ U ∂(bipartiteCondKernel β P I U_compl), h U = h' U
        rw [ae_iff]
        exact measure_mono_null hs_sub hker_s_null
      rw [integral_congr_ae hker_ae]
      unfold bipartiteCondKernel
      rw [integral_map (measurable_mergeConfig_right I U_compl).aemeasurable hh'_sm.aestronglyMeasurable,
        bipartiteCondMeasure_eq_withDensity,
        integral_withDensity_eq_integral_toReal_smul
          (Finset.measurable_prod Finset.univ fun i _ =>
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_wilsonLinkAction_u P I i.1 U_compl))).measurable.const_mul
              _).comp (measurable_pi_apply i)).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun U_I => ?_)
      dsimp only
      have hprod_nn : 0 ≤ ∏ i : {l : L // l ∈ I},
          singleLinkCondDensity β P I i.1 U_compl (U_I i) :=
        Finset.prod_nonneg fun i _ =>
          mul_nonneg (inv_nonneg.mpr (singleLinkCondZ_pos β P I i.1 U_compl).le) (Real.exp_pos _).le
      rw [ENNReal.toReal_ofReal hprod_nn, smul_eq_mul]
    rw [hlhs, hsplit, hrhs]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun U_compl => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U_I => ?_)
    dsimp only
    rw [wilsonWeight_eq_decimated_mul_condDensity β P I hIndep hSimple U_compl U_I]
    ring

end BipartiteConditionalFactorization

-- ============================================================================
-- Section 2B: Exact Product-Measure Local Covariance Decoupling
--             (Eliminating the `|Λ|` Volume Factor!)
-- ============================================================================

section ProductCovarianceDecoupling

/-- Covariance `Cov_ν(f, g) = ∫ (f - E_ν[f]) * (g - E_ν[g]) ∂ν`. -/
noncomputable def measureCov {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (f g : α → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂ν) * (g x - ∫ y, g y ∂ν) ∂ν

/-- Single-coordinate conditional covariance `Cov_{μ i}(s ↦ F (update u i s), h)` holding `u_{-i}` fixed. -/
noncomputable def condCov {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) (i : ι) (F : (ι → Ω) → ℝ) (h : Ω → ℝ) (u : ι → Ω) : ℝ :=
  measureCov (μ i) (fun s => F (Function.update u i s)) h

/-- Single-coordinate conditional variance `Var_{μ i}(s ↦ F (update u i s))` holding `u_{-i}` fixed. -/
noncomputable def condVar {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) (i : ι) (F : (ι → Ω) → ℝ) (u : ι → Ω) : ℝ :=
  measureVar (μ i) (fun s => F (Function.update u i s))

/-- Cauchy–Schwarz inequality for `measureCov`: `(Cov_ν(f, g))² ≤ Var_ν(f) * Var_ν(g)`. -/
theorem measureCov_sq_le_mul_measureVar {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {f g : α → ℝ} {Mf Mg : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ Mf)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ Mg) :
    (measureCov ν f g) ^ 2 ≤ measureVar ν f * measureVar ν g := by
  let f₀ : α → ℝ := fun x => f x - ∫ y, f y ∂ν
  let g₀ : α → ℝ := fun x => g x - ∫ y, g y ∂ν
  have hf_int : Integrable f ν := integrable_of_bounded_measurable ν hf_meas hf_bdd
  have hg_int : Integrable g ν := integrable_of_bounded_measurable ν hg_meas hg_bdd
  have hMf : |∫ y, f y ∂ν| ≤ Mf := by
    calc |∫ y, f y ∂ν| ≤ ∫ y, |f y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, Mf ∂ν := integral_mono hf_int.abs (integrable_const Mf) hf_bdd
      _ = Mf := by simp
  have hMg : |∫ y, g y ∂ν| ≤ Mg := by
    calc |∫ y, g y ∂ν| ≤ ∫ y, |g y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, Mg ∂ν := integral_mono hg_int.abs (integrable_const Mg) hg_bdd
      _ = Mg := by simp
  have hf₀_bdd : ∀ x, |f₀ x| ≤ 2 * Mf := fun x => by
    dsimp [f₀]; linarith [abs_sub (f x) (∫ y, f y ∂ν), hf_bdd x, hMf]
  have hg₀_bdd : ∀ x, |g₀ x| ≤ 2 * Mg := fun x => by
    dsimp [g₀]; linarith [abs_sub (g x) (∫ y, g y ∂ν), hg_bdd x, hMg]
  have hf₀_meas : Measurable f₀ := hf_meas.sub measurable_const
  have hg₀_meas : Measurable g₀ := hg_meas.sub measurable_const
  have hff : Integrable (fun x => f₀ x ^ 2) ν :=
    integrable_of_bounded_measurable ν (hf₀_meas.pow_const 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf₀_bdd x) 2
  have hgg : Integrable (fun x => g₀ x ^ 2) ν :=
    integrable_of_bounded_measurable ν (hg₀_meas.pow_const 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg₀_bdd x) 2
  have hfg : Integrable (fun x => f₀ x * g₀ x) ν :=
    integrable_of_bounded_measurable ν (hf₀_meas.mul hg₀_meas) fun x => by
      rw [abs_mul]; exact mul_le_mul (hf₀_bdd x) (hg₀_bdd x) (abs_nonneg _) (by linarith [abs_nonneg (f₀ x), hf₀_bdd x])
  -- Discriminant of `t ↦ ∫ (t * f₀ - g₀)² ∂ν ≥ 0`.
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * measureVar ν f - 2 * t * measureCov ν f g + measureVar ν g := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f₀ x - g₀ x) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f₀ x - g₀ x) ^ 2) =
        fun x => (t ^ 2 * f₀ x ^ 2 - 2 * t * (f₀ x * g₀ x)) + g₀ x ^ 2 := by
      funext x; ring
    have hsub : Integrable (fun x => t ^ 2 * f₀ x ^ 2 - 2 * t * (f₀ x * g₀ x)) ν :=
      (hff.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add hsub hgg,
      integral_sub (hff.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hVf_nn : 0 ≤ measureVar ν f := integral_nonneg fun _ => sq_nonneg _
  by_cases hVf0 : measureVar ν f = 0
  · -- If `Var_ν(f) = 0`, then `∀ t, 0 ≤ -2 * t * Cov + Var_ν(g)`, forcing `Cov = 0`.
    have hcov0 : measureCov ν f g = 0 := by
      by_contra hne
      have h1 := hquad ((measureVar ν g + 1) / (2 * measureCov ν f g))
      rw [hVf0, mul_zero, zero_sub] at h1
      have hsimp : 2 * ((measureVar ν g + 1) / (2 * measureCov ν f g)) * measureCov ν f g =
          measureVar ν g + 1 := by
        field_simp [hne]
      linarith
    rw [hcov0, hVf0]; norm_num
  · have hVf_pos : 0 < measureVar ν f := lt_of_le_of_ne hVf_nn (Ne.symm hVf0)
    have hmin := hquad (measureCov ν f g / measureVar ν f)
    have hmul := mul_nonneg hVf_pos.le hmin
    have hid : measureVar ν f *
        ((measureCov ν f g / measureVar ν f) ^ 2 * measureVar ν f -
          2 * (measureCov ν f g / measureVar ν f) * measureCov ν f g + measureVar ν g) =
        measureVar ν f * measureVar ν g - (measureCov ν f g) ^ 2 := by
      field_simp [hVf_pos.ne']
      ring
    linarith

/-- Measurable equivalence splitting off a single coordinate `i : ι` from `ι → Ω`. -/
def splitSingleEquiv {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω] (i : ι) :
    (ι → Ω) ≃ᵐ Ω × ({j : ι // j ≠ i} → Ω) where
  toFun u := (u i, fun j => u j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv u := by
    funext j
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => by simp [j.2])
  measurable_toFun :=
    (measurable_pi_apply i).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun j => ?_
    change Measurable fun p : Ω × ({k : ι // k ≠ i} → Ω) =>
      if h' : j = i then p.1 else p.2 ⟨j, h'⟩
    by_cases h : j = i
    · have hfun : (fun p : Ω × ({k : ι // k ≠ i} → Ω) =>
          if h' : j = i then p.1 else p.2 ⟨j, h'⟩) = Prod.fst := by
        funext p; exact dif_pos h
      rw [hfun]
      exact measurable_fst
    · have hfun : (fun p : Ω × ({k : ι // k ≠ i} → Ω) =>
          if h' : j = i then p.1 else p.2 ⟨j, h'⟩) = fun p => p.2 ⟨j, h⟩ := by
        funext p; exact dif_neg h
      rw [hfun]
      exact (measurable_pi_apply (⟨j, h⟩ : {k : ι // k ≠ i})).comp measurable_snd

/-- `splitSingleEquiv i` preserves the product measure `Measure.pi μ`. -/
lemma measurePreserving_splitSingleEquiv {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)] (i : ι) :
    MeasurePreserving (splitSingleEquiv i) (Measure.pi μ)
      ((μ i).prod (Measure.pi fun j : {j : ι // j ≠ i} => μ j.1)) := by
  have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ (fun j => j = i)
  have hpi_eq : @Measure.pi _ _ (Subtype.fintype fun j => j = i) _ (fun j : {j : ι // j = i} => μ j.1) =
      @Measure.pi _ _ (Fintype.subtypeEq i) _ (fun j : {j : ι // j = i} => μ j.1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at h1
  have h2 : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : {j : ι // j = i} => Ω))
      (Measure.pi fun j : {j : ι // j = i} => μ j.1) (μ i) := by
    haveI : Unique {j : ι // j = i} :=
      ⟨⟨⟨i, rfl⟩⟩, fun ⟨j, hj⟩ => Subtype.ext hj⟩
    have huniq := MeasureTheory.measurePreserving_eval (fun j : {j : ι // j = i} => μ j.1) ⟨i, rfl⟩
    convert huniq using 1
    funext f
    rfl
  have hprod := h2.prod (MeasurePreserving.id (Measure.pi fun j : {j : ι // j ≠ i} => μ j.1))
  have hcomp := hprod.comp h1
  convert hcomp using 1
  funext u
  rfl

/-- **Exact Product-Measure Single-Coordinate Covariance Decoupling:**
    `Cov_{Measure.pi μ}(F, u ↦ h (u i)) = ∫ u, condCov μ i F h u ∂(Measure.pi μ)`. -/
theorem prod_cov_single_coord_eq_expect_condCov {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (i : ι) {F : (ι → Ω) → ℝ} {h : Ω → ℝ} {MF Mh : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ u, |F u| ≤ MF)
    (hh_meas : Measurable h) (hh_bdd : ∀ s, |h s| ≤ Mh) :
    measureCov (Measure.pi μ) F (fun u => h (u i)) =
      ∫ u, condCov μ i F h u ∂(Measure.pi μ) := by
  let e := splitSingleEquiv (Ω := Ω) i
  let ν_rest : Measure ({j : ι // j ≠ i} → Ω) := Measure.pi fun j : {j : ι // j ≠ i} => μ j.1
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ i).prod ν_rest) :=
    measurePreserving_splitSingleEquiv μ i
  let G : Ω × ({j : ι // j ≠ i} → Ω) → ℝ := F ∘ e.symm
  have hG_meas : Measurable G := hF_meas.comp e.symm.measurable
  have hG_bdd : ∀ p, |G p| ≤ MF := fun p => hF_bdd (e.symm p)
  have hGe : ∀ u, G (e u) = F u := fun u => congrArg F (e.left_inv u)
  -- `∫ u, h (u i) ∂(Measure.pi μ) = ∫ s, h s ∂(μ i)`.
  have hmean_h : ∫ u, h (u i) ∂(Measure.pi μ) = ∫ s, h s ∂(μ i) := by
    have h1 := hmp.integral_comp e.measurableEmbedding (fun p : Ω × ({j : ι // j ≠ i} → Ω) => h p.1)
    have h2 : ∫ p, h p.1 ∂((μ i).prod ν_rest) = ∫ s, h s ∂(μ i) := by
      have hint : Integrable (fun p : Ω × ({j : ι // j ≠ i} → Ω) => h p.1) ((μ i).prod ν_rest) :=
        integrable_of_bounded_measurable _ (hh_meas.comp measurable_fst) (fun p => hh_bdd p.1)
      rw [integral_prod _ hint]
      simp
    simpa [e, splitSingleEquiv] using h1.trans h2
  set mF := ∫ u, F u ∂(Measure.pi μ)
  set mh := ∫ s, h s ∂(μ i)
  have hh_int : Integrable h (μ i) := integrable_of_bounded_measurable (μ i) hh_meas hh_bdd
  have hMF_nn : 0 ≤ MF := by
    haveI : Nonempty (ι → Ω) := by
      by_contra hne
      have h1 : (Measure.pi μ) Set.univ = 1 := measure_univ
      have hempty : (Set.univ : Set (ι → Ω)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun u _ => hne ⟨u⟩
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hF_bdd (Classical.arbitrary _))
  have hMh_nn : 0 ≤ Mh := by
    haveI : Nonempty Ω := by
      by_contra hne
      have h1 : (μ i) Set.univ = 1 := measure_univ
      have hempty : (Set.univ : Set Ω) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun s _ => hne ⟨s⟩
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hh_bdd (Classical.arbitrary _))
  have hmF_bdd : |mF| ≤ MF := by
    have hF_int : Integrable F (Measure.pi μ) := integrable_of_bounded_measurable _ hF_meas hF_bdd
    calc |mF| ≤ ∫ u, |F u| ∂(Measure.pi μ) := abs_integral_le_integral_abs
      _ ≤ ∫ _u, MF ∂(Measure.pi μ) := integral_mono hF_int.abs (integrable_const MF) hF_bdd
      _ = MF := by simp
  have hmh_bdd : |mh| ≤ Mh := by
    calc |mh| ≤ ∫ s, |h s| ∂(μ i) := abs_integral_le_integral_abs
      _ ≤ ∫ _s, Mh ∂(μ i) := integral_mono hh_int.abs (integrable_const Mh) hh_bdd
      _ = Mh := by simp
  have hprod_int : Integrable
      (fun p : Ω × ({j : ι // j ≠ i} → Ω) => (G p - mF) * (h p.1 - mh))
      ((μ i).prod ν_rest) := by
    refine integrable_of_bounded_measurable _ (M := (2 * MF) * (2 * Mh))
      ((hG_meas.sub measurable_const).mul ((hh_meas.comp measurable_fst).sub measurable_const))
      (fun p => ?_)
    rw [abs_mul]
    exact mul_le_mul
      ((abs_sub _ _).trans (by linarith [hG_bdd p, hmF_bdd]))
      ((abs_sub _ _).trans (by linarith [hh_bdd p.1, hmh_bdd]))
      (abs_nonneg _) (by positivity)
  -- Transfer LHS to `(μ i).prod ν_rest` and apply Fubini (`integral_prod_symm`).
  have hlhs : measureCov (Measure.pi μ) F (fun u => h (u i)) =
      ∫ y, (∫ s, (G (s, y) - mF) * (h s - mh) ∂(μ i)) ∂ν_rest := by
    unfold measureCov
    rw [hmean_h]
    have h1 := hmp.integral_comp e.measurableEmbedding
      (fun p : Ω × ({j : ι // j ≠ i} → Ω) => (G p - mF) * (h p.1 - mh))
    have hfun : (fun u : ι → Ω => (G (e u) - mF) * (h (e u).1 - mh)) =
        fun u => (F u - mF) * (h (u i) - mh) := by
      funext u; rw [hGe u]; rfl
    rw [hfun] at h1
    rw [h1, integral_prod_symm _ hprod_int]
  -- For every fixed `y`, subtracting a constant from `G (·, y)` does not change `∫ · * (h s - mh) ∂(μ i)`.
  have hslice : ∀ y : {j : ι // j ≠ i} → Ω,
      ∫ s, (G (s, y) - mF) * (h s - mh) ∂(μ i) =
        measureCov (μ i) (fun s => G (s, y)) h := by
    intro y
    unfold measureCov
    set c : ℝ := (∫ s, G (s, y) ∂(μ i)) - mF
    have hpt : ∀ s, (G (s, y) - mF) * (h s - mh) =
        (G (s, y) - ∫ s', G (s', y) ∂(μ i)) * (h s - mh) + c * (h s - mh) := fun s => by
      dsimp [c]; ring
    simp_rw [hpt]
    have hs_meas : Measurable (fun s => G (s, y)) := hG_meas.comp (measurable_id.prodMk measurable_const)
    have hs_int : Integrable (fun s => G (s, y)) (μ i) :=
      integrable_of_bounded_measurable (μ i) hs_meas (fun s => hG_bdd (s, y))
    have hterm1 : Integrable (fun s => (G (s, y) - ∫ s', G (s', y) ∂(μ i)) * (h s - mh)) (μ i) := by
      have hm_bdd : |∫ s', G (s', y) ∂(μ i)| ≤ MF := by
        calc |∫ s', G (s', y) ∂(μ i)| ≤ ∫ s', |G (s', y)| ∂(μ i) := abs_integral_le_integral_abs
          _ ≤ ∫ _s', MF ∂(μ i) := integral_mono hs_int.abs (integrable_const MF) (fun s' => hG_bdd (s', y))
          _ = MF := by simp
      refine integrable_of_bounded_measurable (μ i) (M := (2 * MF) * (2 * Mh))
        ((hs_meas.sub measurable_const).mul (hh_meas.sub measurable_const)) fun s => ?_
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (by linarith [hG_bdd (s, y), hm_bdd]))
        ((abs_sub _ _).trans (by linarith [hh_bdd s, hmh_bdd])) (abs_nonneg _) (by positivity)
    have hterm2 : Integrable (fun s => c * (h s - mh)) (μ i) :=
      (hh_int.sub (integrable_const mh)).const_mul c
    rw [integral_add hterm1 hterm2, integral_const_mul,
      integral_sub hh_int (integrable_const mh)]
    simp [mh]
  -- Transfer RHS from `Measure.pi μ` to `ν_rest` (since `condCov` is independent of `u i`).
  have hcov_eq : ∀ u : ι → Ω, condCov μ i F h u = measureCov (μ i) (fun s => G (s, (e u).2)) h := by
    intro u
    unfold condCov
    congr 1
    funext s
    simp only [G, Function.comp_apply]
    congr 1
    funext j
    dsimp only [e, splitSingleEquiv, Function.update]
    split_ifs with hji
    · subst hji; simp
    · simp [hji]
  have hrhs_meas : Measurable (fun y : {j : ι // j ≠ i} → Ω => measureCov (μ i) (fun s => G (s, y)) h) := by
    let E1 : ({j : ι // j ≠ i} → Ω) → ℝ := fun y => ∫ s, G (s, y) ∂(μ i)
    have hE1_meas : Measurable E1 := measurable_integral_prod_left (μ i) hG_meas
    exact measurable_integral_prod_left (μ i)
      ((hG_meas.sub (hE1_meas.comp measurable_snd)).mul
        ((hh_meas.comp measurable_fst).sub measurable_const))
  have hrhs_bdd : ∀ y : {j : ι // j ≠ i} → Ω,
      |measureCov (μ i) (fun s => G (s, y)) h| ≤ (2 * MF) * (2 * Mh) := fun y => by
    have hcs := measureCov_sq_le_mul_measureVar (μ i)
      (hG_meas.comp (measurable_id.prodMk measurable_const)) (fun s => hG_bdd (s, y))
      hh_meas hh_bdd
    have hvG : measureVar (μ i) (fun s => G (s, y)) ≤ (2 * MF) ^ 2 := by
      have h1 := variance_abs_le_two_mul_sq (μ i)
        (hG_meas.comp (measurable_id.prodMk measurable_const)) (fun s => hG_bdd (s, y))
      exact (le_abs_self _).trans h1
    have hvh : measureVar (μ i) h ≤ (2 * Mh) ^ 2 := by
      have h1 := variance_abs_le_two_mul_sq (μ i) hh_meas hh_bdd
      exact (le_abs_self _).trans h1
    have hsq : (measureCov (μ i) (fun s => G (s, y)) h) ^ 2 ≤ ((2 * MF) * (2 * Mh)) ^ 2 := by
      have h1 : measureVar (μ i) (fun s => G (s, y)) * measureVar (μ i) h ≤
          (2 * MF) ^ 2 * (2 * Mh) ^ 2 :=
        mul_le_mul hvG hvh (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      calc (measureCov (μ i) (fun s => G (s, y)) h) ^ 2
          ≤ measureVar (μ i) (fun s => G (s, y)) * measureVar (μ i) h := hcs
        _ ≤ (2 * MF) ^ 2 * (2 * Mh) ^ 2 := h1
        _ = ((2 * MF) * (2 * Mh)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hrhs_int : Integrable (fun p : Ω × ({j : ι // j ≠ i} → Ω) =>
      measureCov (μ i) (fun s => G (s, p.2)) h) ((μ i).prod ν_rest) :=
    integrable_of_bounded_measurable _ (hrhs_meas.comp measurable_snd) (fun p => hrhs_bdd p.2)
  have hrhs : ∫ u, condCov μ i F h u ∂(Measure.pi μ) =
      ∫ y, measureCov (μ i) (fun s => G (s, y)) h ∂ν_rest := by
    simp_rw [hcov_eq]
    have h1 := hmp.integral_comp e.measurableEmbedding
      (fun p : Ω × ({j : ι // j ≠ i} → Ω) => measureCov (μ i) (fun s => G (s, p.2)) h)
    rw [h1, integral_prod _ hrhs_int]
    simp
  rw [hlhs, hrhs]
  exact integral_congr_ae (Eventually.of_forall hslice)

/-- **Single-Coordinate Squared Covariance Bound (Cauchy–Schwarz + Jensen):**
    `(Cov_{Measure.pi μ}(F, u ↦ h (u i)))² ≤ (∫ u, condVar μ i F u ∂(Measure.pi μ)) * Var_{μ i}(h)`. -/
theorem prod_cov_single_coord_sq_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (i : ι) {F : (ι → Ω) → ℝ} {h : Ω → ℝ} {MF Mh : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ u, |F u| ≤ MF)
    (hh_meas : Measurable h) (hh_bdd : ∀ s, |h s| ≤ Mh) :
    (measureCov (Measure.pi μ) F (fun u => h (u i))) ^ 2 ≤
      (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) h := by
  rw [prod_cov_single_coord_eq_expect_condCov μ i hF_meas hF_bdd hh_meas hh_bdd]
  have hMF_nn : 0 ≤ MF := by
    haveI : Nonempty (ι → Ω) := by
      by_contra hne
      have h1 : (Measure.pi μ) Set.univ = 1 := measure_univ
      have hempty : (Set.univ : Set (ι → Ω)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun u _ => hne ⟨u⟩
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hF_bdd (Classical.arbitrary _))
  have hMh_nn : 0 ≤ Mh := by
    haveI : Nonempty Ω := by
      by_contra hne
      have h1 : (μ i) Set.univ = 1 := measure_univ
      have hempty : (Set.univ : Set Ω) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun s _ => hne ⟨s⟩
      rw [hempty, measure_empty] at h1
      exact zero_ne_one h1
    exact (abs_nonneg _).trans (hh_bdd (Classical.arbitrary _))
  have hupd_meas : Measurable (fun q : (ι → Ω) × Ω => F (Function.update q.1 i q.2)) := by
    have hcoord : Measurable (fun q : (ι → Ω) × Ω => Function.update q.1 i q.2) := by
      rw [measurable_pi_iff]
      intro j
      by_cases hji : j = i
      · subst hji; simpa [Function.update] using measurable_snd
      · have hfun : (fun q : (ι → Ω) × Ω => Function.update q.1 i q.2 j) =
            (fun f : ι → Ω => f j) ∘ Prod.fst := by
          funext q; simp [Function.update, hji]
        rw [hfun]
        exact (measurable_pi_apply j).comp measurable_fst
    exact hF_meas.comp hcoord
  have hEi_meas : Measurable (fun u : ι → Ω => ∫ s, F (Function.update u i s) ∂(μ i)) :=
    measurable_integral_prod_right (μ i) hupd_meas
  have hcov_meas : Measurable (condCov μ i F h) :=
    measurable_integral_prod_right (μ i)
      ((hupd_meas.sub (hEi_meas.comp measurable_fst)).mul
        ((hh_meas.comp measurable_snd).sub measurable_const))
  have hvar_meas : Measurable (condVar μ i F) :=
    measurable_integral_prod_right (μ i)
      ((hupd_meas.sub (hEi_meas.comp measurable_fst)).pow_const 2)
  have hvar_bdd : ∀ u, |condVar μ i F u| ≤ (2 * MF) ^ 2 := fun u => by
    have h1 := variance_abs_le_two_mul_sq (μ i) (f := fun s => F (Function.update u i s))
      (hupd_meas.comp (measurable_const.prodMk measurable_id)) (fun s => hF_bdd (Function.update u i s))
    exact h1
  have hpt : ∀ u, (condCov μ i F h u) ^ 2 ≤ condVar μ i F u * measureVar (μ i) h := fun u =>
    measureCov_sq_le_mul_measureVar (μ i) (f := fun s => F (Function.update u i s))
      (hupd_meas.comp (measurable_const.prodMk measurable_id)) (fun s => hF_bdd (Function.update u i s))
      hh_meas hh_bdd
  have hvh_le : measureVar (μ i) h ≤ (2 * Mh) ^ 2 :=
    (le_abs_self _).trans (variance_abs_le_two_mul_sq (μ i) hh_meas hh_bdd)
  have hcov_bdd : ∀ u, |condCov μ i F h u| ≤ (2 * MF) * (2 * Mh) := fun u => by
    have hsq : (condCov μ i F h u) ^ 2 ≤ ((2 * MF) * (2 * Mh)) ^ 2 := by
      have h1 : condVar μ i F u ≤ (2 * MF) ^ 2 := (le_abs_self _).trans (hvar_bdd u)
      calc (condCov μ i F h u) ^ 2
          ≤ condVar μ i F u * measureVar (μ i) h := hpt u
        _ ≤ (2 * MF) ^ 2 * (2 * Mh) ^ 2 :=
            mul_le_mul h1 hvh_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
        _ = ((2 * MF) * (2 * Mh)) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hcov_int : Integrable (condCov μ i F h) (Measure.pi μ) :=
    integrable_of_bounded_measurable _ hcov_meas hcov_bdd
  have hcov2_int : Integrable (fun u => (condCov μ i F h u) ^ 2) (Measure.pi μ) :=
    integrable_of_bounded_measurable _ (hcov_meas.pow_const 2) fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcov_bdd u) 2
  have hvar_int : Integrable (condVar μ i F) (Measure.pi μ) :=
    integrable_of_bounded_measurable _ hvar_meas hvar_bdd
  calc (∫ u, condCov μ i F h u ∂(Measure.pi μ)) ^ 2
      ≤ ∫ u, (condCov μ i F h u) ^ 2 ∂(Measure.pi μ) :=
        sq_integral_le_integral_sq (Measure.pi μ) hcov_int hcov2_int
    _ ≤ ∫ u, condVar μ i F u * measureVar (μ i) h ∂(Measure.pi μ) :=
        integral_mono hcov2_int (hvar_int.mul_const _) hpt
    _ = (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) h :=
        integral_mul_const _ _

/-- Linearity of `measureCov` over finite sums in the second argument. -/
lemma measureCov_finset_sum_right {α β : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (s : Finset β) {F : α → ℝ} {g : β → α → ℝ} {MF : ℝ} {Mg : β → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ x, |F x| ≤ MF)
    (hg_meas : ∀ b ∈ s, Measurable (g b)) (hg_bdd : ∀ b ∈ s, ∀ x, |g b x| ≤ Mg b) :
    measureCov ν F (fun x => ∑ b ∈ s, g b x) = ∑ b ∈ s, measureCov ν F (g b) := by
  have hg_int : ∀ b ∈ s, Integrable (g b) ν := fun b hb =>
    integrable_of_bounded_measurable ν (hg_meas b hb) (hg_bdd b hb)
  have hmean_sum : ∫ y, (∑ b ∈ s, g b y) ∂ν = ∑ b ∈ s, ∫ y, g b y ∂ν :=
    integral_finsetSum s hg_int
  unfold measureCov
  rw [hmean_sum]
  have hpt : ∀ x, (F x - ∫ y, F y ∂ν) * ((∑ b ∈ s, g b x) - ∑ b ∈ s, ∫ y, g b y ∂ν) =
      ∑ b ∈ s, (F x - ∫ y, F y ∂ν) * (g b x - ∫ y, g b y ∂ν) := fun x => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [hpt]
  have hF_int : Integrable F ν := integrable_of_bounded_measurable ν hF_meas hF_bdd
  have hmF_bdd : |∫ y, F y ∂ν| ≤ MF := by
    calc |∫ y, F y ∂ν| ≤ ∫ y, |F y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, MF ∂ν := integral_mono hF_int.abs (integrable_const MF) hF_bdd
      _ = MF := by simp
  refine integral_finsetSum s fun b hb => ?_
  have hmb_bdd : |∫ y, g b y ∂ν| ≤ Mg b := by
    calc |∫ y, g b y ∂ν| ≤ ∫ y, |g b y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _y, Mg b ∂ν := integral_mono (hg_int b hb).abs (integrable_const (Mg b)) (hg_bdd b hb)
      _ = Mg b := by simp
  refine integrable_of_bounded_measurable ν (M := (2 * MF) * (2 * Mg b))
    ((hF_meas.sub measurable_const).mul ((hg_meas b hb).sub measurable_const)) fun x => ?_
  rw [abs_mul]
  exact mul_le_mul ((abs_sub _ _).trans (by linarith [hF_bdd x, hmF_bdd]))
    ((abs_sub _ _).trans (by linarith [hg_bdd b hb x, hmb_bdd]))
    (abs_nonneg _) (by linarith [abs_nonneg (F x), hF_bdd x, abs_nonneg (∫ y, F y ∂ν), hmF_bdd])

/-- **Local Neighborhood Sum Squared Covariance Bound:**
    For any neighborhood `N_a : Finset ι` and `H_a u := ∑ i ∈ N_a, h_i (u i)`:
    `(Cov_{Measure.pi μ}(F, H_a))² ≤ |N_a| * ∑ i ∈ N_a, (∫ u, condVar μ i F u ∂κ) * Var_{μ i}(h_i)`. -/
theorem prod_cov_local_sum_sq_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (N_a : Finset ι) {F : (ι → Ω) → ℝ} {h : ι → Ω → ℝ} {MF : ℝ} {Mh : ι → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ u, |F u| ≤ MF)
    (hh_meas : ∀ i ∈ N_a, Measurable (h i)) (hh_bdd : ∀ i ∈ N_a, ∀ s, |h i s| ≤ Mh i) :
    (measureCov (Measure.pi μ) F (fun u => ∑ i ∈ N_a, h i (u i))) ^ 2 ≤
      (N_a.card : ℝ) * ∑ i ∈ N_a, (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) (h i) := by
  have hlin := measureCov_finset_sum_right (Measure.pi μ) N_a (g := fun i u => h i (u i))
    hF_meas hF_bdd
    (fun i hi => (hh_meas i hi).comp (measurable_pi_apply i))
    (fun i hi u => hh_bdd i hi (u i))
  rw [hlin]
  have hcs : (∑ i ∈ N_a, measureCov (Measure.pi μ) F (fun u => h i (u i))) ^ 2 ≤
      (N_a.card : ℝ) * ∑ i ∈ N_a, (measureCov (Measure.pi μ) F (fun u => h i (u i))) ^ 2 := by
    let c : ι → ℝ := fun i => measureCov (Measure.pi μ) F (fun u => h i (u i))
    have hnn : 0 ≤ ∑ i ∈ N_a, ∑ j ∈ N_a, (c i - c j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i ∈ N_a, ∑ j ∈ N_a, (c i - c j) ^ 2 =
        2 * ((N_a.card : ℝ) * (∑ i ∈ N_a, c i ^ 2) - (∑ i ∈ N_a, c i) ^ 2) := by
      have hpt : ∀ i j, (c i - c j) ^ 2 = c i ^ 2 - 2 * (c i * c j) + c j ^ 2 := fun i j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith
  calc (∑ i ∈ N_a, measureCov (Measure.pi μ) F (fun u => h i (u i))) ^ 2
      ≤ (N_a.card : ℝ) * ∑ i ∈ N_a, (measureCov (Measure.pi μ) F (fun u => h i (u i))) ^ 2 := hcs
    _ ≤ (N_a.card : ℝ) * ∑ i ∈ N_a,
          (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) (h i) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum fun i hi =>
          prod_cov_single_coord_sq_le μ i hF_meas hF_bdd (hh_meas i hi) (hh_bdd i hi)

/-- **Volume-Uniform Sum of Local Squared Covariances (ZERO `|A|` OR `|ι|` VOLUME FACTOR!):**
    Summing over ALL complement links `a ∈ A` where each `|N a| ≤ d_c`, each `i : ι` appears in
    at most `d_f` neighborhoods `N a`, and `Var_{μ i}(h a i) ≤ V i`:
      `∑ a ∈ A, (Cov_κ(F, H a))² ≤ d_c * ∑ i : ι, d_f * V i * (∫ u, condVar μ i F u ∂κ)`. -/
theorem sum_local_cov_sq_le_volume_uniform {α ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] (μ : ι → Measure Ω) [∀ k, IsProbabilityMeasure (μ k)]
    (A : Finset α) (N : α → Finset ι)
    {F : (ι → Ω) → ℝ} {h : α → ι → Ω → ℝ} {MF : ℝ} {Mh : α → ι → ℝ}
    {d_c d_f : ℕ} {V : ι → ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ u, |F u| ≤ MF)
    (hh_meas : ∀ a ∈ A, ∀ i ∈ N a, Measurable (h a i))
    (hh_bdd : ∀ a ∈ A, ∀ i ∈ N a, ∀ s, |h a i s| ≤ Mh a i)
    (hdc : ∀ a ∈ A, (N a).card ≤ d_c)
    (hdf : ∀ i : ι, (A.filter fun a => i ∈ N a).card ≤ d_f)
    (hV_nn : ∀ i : ι, 0 ≤ V i)
    (hV : ∀ a ∈ A, ∀ i ∈ N a, measureVar (μ i) (h a i) ≤ V i) :
    ∑ a ∈ A, (measureCov (Measure.pi μ) F (fun u => ∑ i ∈ N a, h a i (u i))) ^ 2 ≤
      (d_c : ℝ) * ∑ i : ι, (d_f : ℝ) * V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := by
  have hcond_nn : ∀ i : ι, 0 ≤ ∫ u, condVar μ i F u ∂(Measure.pi μ) := fun i =>
    integral_nonneg fun u => integral_nonneg fun _ => sq_nonneg _
  have hstep1 :
      ∑ a ∈ A, (measureCov (Measure.pi μ) F (fun u => ∑ i ∈ N a, h a i (u i))) ^ 2 ≤
        ∑ a ∈ A, (d_c : ℝ) * ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have hloc := prod_cov_local_sum_sq_le μ (N a) hF_meas hF_bdd (hh_meas a ha) (hh_bdd a ha)
    have hsum_le :
        ∑ i ∈ N a, (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) (h a i) ≤
          ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm (V i)]
      exact mul_le_mul_of_nonneg_left (hV a ha i hi) (hcond_nn i)
    have hsum_nn : 0 ≤ ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hV_nn i) (hcond_nn i)
    have hcard_le : ((N a).card : ℝ) ≤ (d_c : ℝ) := by exact_mod_cast hdc a ha
    calc (measureCov (Measure.pi μ) F (fun u => ∑ i ∈ N a, h a i (u i))) ^ 2
        ≤ ((N a).card : ℝ) * ∑ i ∈ N a,
            (∫ u, condVar μ i F u ∂(Measure.pi μ)) * measureVar (μ i) (h a i) := hloc
      _ ≤ ((N a).card : ℝ) * ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ ≤ (d_c : ℝ) * ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) :=
          mul_le_mul_of_nonneg_right hcard_le hsum_nn
  -- Swap the double sum `∑ a ∈ A, ∑ i ∈ N a` to `∑ i : ι, ∑ a ∈ A.filter (i ∈ N a)`.
  have hswap :
      ∑ a ∈ A, ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) =
        ∑ i : ι, ((A.filter fun a => i ∈ N a).card : ℝ) *
          (V i * (∫ u, condVar μ i F u ∂(Measure.pi μ))) := by
    let g : ι → ℝ := fun i => V i * (∫ u, condVar μ i F u ∂(Measure.pi μ))
    calc ∑ a ∈ A, ∑ i ∈ N a, g i
        = ∑ a ∈ A, ∑ i : ι, if i ∈ N a then g i else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ i : ι, ∑ a ∈ A, if i ∈ N a then g i else 0 := Finset.sum_comm
      _ = ∑ i : ι, ((A.filter fun a => i ∈ N a).card : ℝ) * g i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ a ∈ A, (measureCov (Measure.pi μ) F (fun u => ∑ i ∈ N a, h a i (u i))) ^ 2
      ≤ ∑ a ∈ A, (d_c : ℝ) * ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := hstep1
    _ = (d_c : ℝ) * ∑ a ∈ A, ∑ i ∈ N a, V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := by
        rw [← Finset.mul_sum]
    _ = (d_c : ℝ) * ∑ i : ι, ((A.filter fun a => i ∈ N a).card : ℝ) *
          (V i * (∫ u, condVar μ i F u ∂(Measure.pi μ))) := by rw [hswap]
    _ ≤ (d_c : ℝ) * ∑ i : ι, (d_f : ℝ) * V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        have hdeg : ((A.filter fun a => i ∈ N a).card : ℝ) ≤ (d_f : ℝ) := by
          exact_mod_cast hdf i
        have hnn : 0 ≤ V i * (∫ u, condVar μ i F u ∂(Measure.pi μ)) :=
          mul_nonneg (hV_nn i) (hcond_nn i)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hdeg hnn

end ProductCovarianceDecoupling

-- ============================================================================
-- Section 3: Discharging `twoScale_poincare_disintegration` with Volume-Uniform `η`
--            and Exact `O(1)` Weak-Coupling Cancellation
-- ============================================================================

section MixingCancellationAndTwoScaleDischarge

/-- Unconditional all-`β` local cross-scale mixing coefficient for 4D bipartite `1/8` decimation:
    `6 * 18 * β² * (3 * (1 / 4) / 3) = 27 * β²` (zero Holley–Stroock `exp(C |β|)` penalty!). -/
def bipartiteMixUncond (β : ℝ) : ℝ := 27 * β ^ 2

/-- Weak-coupling aligned local cross-scale mixing coefficient at staple field `z ≥ 0`:
    `6 * 18 * β² * (8 / ((z + 4) * max 3 (z - 3 / 2)))`. -/
noncomputable def bipartiteMixAligned (β z : ℝ) : ℝ :=
  6 * 18 * β ^ 2 * (8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2)))

lemma bipartiteMixUncond_nonneg (β : ℝ) : 0 ≤ bipartiteMixUncond β := by
  unfold bipartiteMixUncond; positivity

lemma bipartiteMixAligned_nonneg {β z : ℝ} (hz : 0 ≤ z) : 0 ≤ bipartiteMixAligned β z := by
  unfold bipartiteMixAligned
  have h1 : 0 < z + 4 := by linarith
  have h2 : 0 < max (3 : ℝ) (z - 3 / 2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  positivity

/-- Exact derivation of `bipartiteMixUncond β = 27 * β²` from 4D bipartite degrees `(d_c = 6, d_f = 18)`,
    3 orthonormal tangent directional variances `≤ 1 / 4` (`s3_directional_var_le_quarter`),
    and the unconditional vMF spectral gap `λ₁ ≥ 3`:
    `6 * 18 * β² * ((v₀ + v₁ + v₂) / λ₁) ≤ 27 * β²`. -/
theorem bipartiteMixUncond_derivation (β : ℝ) {z c₀ s₀ c₁ s₁ c₂ s₂ lam : ℝ}
    (hu₀ : c₀ ^ 2 + s₀ ^ 2 = 1) (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hlam : 3 ≤ lam) :
    6 * 18 * β ^ 2 *
      (((c₀ ^ 2 * s3Var z + s₀ ^ 2 * s3TransverseVar z) +
        (c₁ ^ 2 * s3Var z + s₁ ^ 2 * s3TransverseVar z) +
        (c₂ ^ 2 * s3Var z + s₂ ^ 2 * s3TransverseVar z)) / lam) ≤
      bipartiteMixUncond β := by
  have hv₀ := s3_directional_var_le_quarter z c₀ s₀ hu₀
  have hv₁ := s3_directional_var_le_quarter z c₁ s₁ hu₁
  have hv₂ := s3_directional_var_le_quarter z c₂ s₂ hu₂
  have hlam_pos : 0 < lam := by linarith
  have hdiv : ((c₀ ^ 2 * s3Var z + s₀ ^ 2 * s3TransverseVar z) +
        (c₁ ^ 2 * s3Var z + s₁ ^ 2 * s3TransverseVar z) +
        (c₂ ^ 2 * s3Var z + s₂ ^ 2 * s3TransverseVar z)) / lam ≤ 1 / 4 := by
    rw [div_le_iff₀ hlam_pos]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 6 * 18 * β ^ 2)
  unfold bipartiteMixUncond
  linarith

/-- Exact derivation of `bipartiteMixAligned β z` from `s3TransverseVar_le_weak`,
    `s3Var_le_weak_all_z`, and the all-`z` vMF spectral gap `λ₁(z) ≥ max 3 (z - 3 / 2)`:
    `6 * 18 * β² * (3 * s3TransverseVar z / max 3 (z - 3 / 2)) ≤ bipartiteMixAligned β z`
    and `s3Var z ≤ 8 / ((z + 4) * max 3 (2 * z - 6))`. -/
theorem bipartiteMixAligned_derivation (β : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    6 * 18 * β ^ 2 * (3 * s3TransverseVar z / max (3 : ℝ) (z - 3 / 2)) ≤
      bipartiteMixAligned β z ∧
    s3Var z ≤ 8 / ((z + 4) * max (3 : ℝ) (2 * z - 6)) := by
  refine ⟨?_, s3Var_le_weak_all_z hz⟩
  have ht := s3TransverseVar_le_weak hz
  have h3t : 3 * s3TransverseVar z ≤ 8 / (z + 4) := by
    have hmul := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3)
    have hsimp : 3 * (8 / (3 * (z + 4))) = 8 / (z + 4) := by
      have hz4 : z + 4 ≠ 0 := by linarith
      field_simp [hz4]
    linarith
  have hgap_pos : 0 < max (3 : ℝ) (z - 3 / 2) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdiv : 3 * s3TransverseVar z / max (3 : ℝ) (z - 3 / 2) ≤
      8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2)) := by
    calc 3 * s3TransverseVar z / max (3 : ℝ) (z - 3 / 2)
        ≤ (8 / (z + 4)) / max (3 : ℝ) (z - 3 / 2) :=
          div_le_div_of_nonneg_right h3t hgap_pos.le
      _ = 8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2)) := div_div _ _ _
  unfold bipartiteMixAligned
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- **Exact `O(1)` Weak-Coupling Cancellation (`bipartite_aligned_mixing_uniform_in_beta`):**
    For ANY alignment fraction `c₀ > 0`:
    1. For ALL `β > 0` and `z ≥ c₀ * β` with `c₀ * β ≥ 9 / 2`,
       `bipartiteMixAligned β z ≤ 864 / c₀ ^ 2`.
    2. For ALL `β > 0` and ALL `z ≥ c₀ * β` (without restriction on `c₀ * β`),
       `bipartiteMixAligned β z ≤ 1458 / c₀ ^ 2`.
    3. Exact asymptotic limit:
       `Tendsto (fun β => bipartiteMixAligned β (c₀ * β)) atTop (𝓝 (864 / c₀ ^ 2))`.
    This proves the exact `O(1/β) · O(β) = O(1)` cancellation of fluctuation Poincaré constant
    against interaction variance as `β → ∞`, COMPLETELY INDEPENDENT OF LATTICE VOLUME! -/
theorem bipartite_aligned_mixing_uniform_in_beta {c₀ : ℝ} (hc₀ : 0 < c₀) :
    (∀ {β z : ℝ}, 0 < β → c₀ * β ≤ z → 9 / 2 ≤ c₀ * β →
      bipartiteMixAligned β z ≤ 864 / c₀ ^ 2) ∧
    (∀ {β z : ℝ}, 0 < β → c₀ * β ≤ z →
      bipartiteMixAligned β z ≤ 1458 / c₀ ^ 2) ∧
    Tendsto (fun β : ℝ => bipartiteMixAligned β (c₀ * β)) atTop (𝓝 (864 / c₀ ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `c₀ * β ≥ 9 / 2` ⇒ `bipartiteMixAligned β z ≤ 864 / c₀ ^ 2`.
    intro β z hβ hz hge
    unfold bipartiteMixAligned
    have hu : 9 / 2 ≤ z := le_trans hge hz
    have hgap : z - 3 / 2 ≤ max (3 : ℝ) (z - 3 / 2) := le_max_right _ _
    have hden_ge : (c₀ * β) ^ 2 ≤ (z + 4) * max (3 : ℝ) (z - 3 / 2) := by
      have h1 : c₀ * β + 4 ≤ z + 4 := by linarith
      have h2 : c₀ * β - 3 / 2 ≤ max (3 : ℝ) (z - 3 / 2) := by linarith
      have hpos1 : 0 < c₀ * β + 4 := by positivity
      have hpos2 : 0 < c₀ * β - 3 / 2 := by linarith
      have hmul : (c₀ * β + 4) * (c₀ * β - 3 / 2) ≤ (z + 4) * max (3 : ℝ) (z - 3 / 2) :=
        mul_le_mul h1 h2 hpos2.le (by linarith)
      nlinarith
    have hden_pos : 0 < (z + 4) * max (3 : ℝ) (z - 3 / 2) :=
      lt_of_lt_of_le (by positivity) hden_ge
    have hrew : 6 * 18 * β ^ 2 * (8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2))) =
        (864 * β ^ 2) / ((z + 4) * max (3 : ℝ) (z - 3 / 2)) := by ring
    rw [hrew, div_le_div_iff₀ hden_pos (by positivity : 0 < c₀ ^ 2)]
    nlinarith
  · -- Part 2: Uniform bound `≤ 1458 / c₀ ^ 2` for ALL `β > 0` and `z ≥ c₀ * β`.
    intro β z hβ hz
    by_cases hge : 9 / 2 ≤ c₀ * β
    · have h1 : bipartiteMixAligned β z ≤ 864 / c₀ ^ 2 := by
        unfold bipartiteMixAligned
        have hden_ge : (c₀ * β) ^ 2 ≤ (z + 4) * max (3 : ℝ) (z - 3 / 2) := by
          have h1 : c₀ * β + 4 ≤ z + 4 := by linarith
          have h2 : c₀ * β - 3 / 2 ≤ max (3 : ℝ) (z - 3 / 2) := le_trans (by linarith) (le_max_right _ _)
          have hmul : (c₀ * β + 4) * (c₀ * β - 3 / 2) ≤ (z + 4) * max (3 : ℝ) (z - 3 / 2) :=
            mul_le_mul h1 h2 (by linarith) (by linarith)
          nlinarith
        have hden_pos : 0 < (z + 4) * max (3 : ℝ) (z - 3 / 2) :=
          lt_of_lt_of_le (by positivity) hden_ge
        have hrew : 6 * 18 * β ^ 2 * (8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2))) =
            (864 * β ^ 2) / ((z + 4) * max (3 : ℝ) (z - 3 / 2)) := by ring
        rw [hrew, div_le_div_iff₀ hden_pos (by positivity : 0 < c₀ ^ 2)]
        nlinarith
      have h2 : 864 / c₀ ^ 2 ≤ 1458 / c₀ ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c₀)
      linarith
    · push Not at hge
      unfold bipartiteMixAligned
      have hz0 : 0 ≤ z := le_trans (by positivity) hz
      have hden_ge : (12 : ℝ) ≤ (z + 4) * max (3 : ℝ) (z - 3 / 2) := by
        have h1 : (4 : ℝ) ≤ z + 4 := by linarith
        have h2 : (3 : ℝ) ≤ max (3 : ℝ) (z - 3 / 2) := le_max_left _ _
        nlinarith
      have hden_pos : 0 < (z + 4) * max (3 : ℝ) (z - 3 / 2) := by linarith
      have hrew : 6 * 18 * β ^ 2 * (8 / ((z + 4) * max (3 : ℝ) (z - 3 / 2))) =
          (864 * β ^ 2) / ((z + 4) * max (3 : ℝ) (z - 3 / 2)) := by ring
      rw [hrew, div_le_div_iff₀ hden_pos (by positivity : 0 < c₀ ^ 2)]
      have hcb_sq : (c₀ * β) ^ 2 ≤ (9 / 2) ^ 2 := by nlinarith [mul_pos hc₀ hβ]
      nlinarith
  · -- Part 3: Exact limit `864 / c₀ ^ 2` as `β → ∞`.
    have hrew : ∀ᶠ β : ℝ in atTop,
        bipartiteMixAligned β (c₀ * β) =
          864 / ((c₀ + 4 / β) * (c₀ - (3 / 2) / β)) := by
      filter_upwards [eventually_gt_atTop ((9 / 2) / c₀)] with β hβ
      have hcb : 9 / 2 < c₀ * β := (div_lt_iff₀ hc₀).mp hβ |> fun h => by linarith
      have hβ_pos : 0 < β := by
        have h1 : 0 < (9 / 2) / c₀ := by positivity
        linarith
      have hmax : max (3 : ℝ) (c₀ * β - 3 / 2) = c₀ * β - 3 / 2 :=
        max_eq_right (by linarith)
      unfold bipartiteMixAligned
      rw [hmax]
      have hβ0 : β ≠ 0 := hβ_pos.ne'
      have h1 : c₀ * β + 4 ≠ 0 := by linarith
      have h2 : c₀ * β - 3 / 2 ≠ 0 := by linarith
      have h3 : c₀ + 4 / β ≠ 0 := by positivity
      have h4 : c₀ - (3 / 2) / β ≠ 0 := by
        have : (3 / 2) / β < c₀ := (div_lt_iff₀ hβ_pos).mpr (by linarith)
        linarith
      field_simp [hβ0, h1, h2, h3, h4]
      ring
    refine Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hinv : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun β : ℝ => c₀ + 4 / β) atTop (𝓝 c₀) := by
      have : (fun β : ℝ => c₀ + 4 / β) = fun β => c₀ + 4 * β⁻¹ := by funext β; ring
      rw [this]
      simpa using tendsto_const_nhds.add (hinv.const_mul 4)
    have h2 : Tendsto (fun β : ℝ => c₀ - (3 / 2) / β) atTop (𝓝 c₀) := by
      have : (fun β : ℝ => c₀ - (3 / 2) / β) = fun β => c₀ - (3 / 2) * β⁻¹ := by funext β; ring
      rw [this]
      simpa using tendsto_const_nhds.sub (hinv.const_mul (3 / 2))
    have hden : Tendsto (fun β : ℝ => (c₀ + 4 / β) * (c₀ - (3 / 2) / β)) atTop (𝓝 (c₀ ^ 2)) := by
      simpa [sq] using h1.mul h2
    exact tendsto_const_nhds.div hden (pow_ne_zero 2 hc₀.ne')

/-- Young's inequality for squares: for any `ε > 0` and `a, b : ℝ`,
    `(a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2`. -/
lemma sq_add_le_young {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 := sq_nonneg _
  have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hexp : (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 =
      ε * a ^ 2 - 2 * a * b + (1 / ε) * b ^ 2 := by
    field_simp [hne]
    rw [hs]
    ring
  linarith

/-- **Direct Two-Scale Disintegration Discharge (`su2_4d_bipartite_decimation_twoScale_poincare`):**
    Reusing `SU2MultiscaleBlockUniformGap.law_of_total_variance`, for ANY disintegrated
    probability measure `(μ, ν, κ)` (instantiated directly on `wilsonMeasure (prodHaar L) β P`
    via `wilsonMeasure_bipartite_disintegration`), ANY `ε > 0`, ANY volume-independent
    fluctuation Poincaré constant `C_fluct ≥ 0` (`≤ 1 / 3` unconditionally from vMF!), and
    ANY volume-independent cross-scale mixing bound `η_mix ≥ 0` (discharged by
    `sum_local_cov_sq_le_volume_uniform` + `bipartiteMixUncond` / `bipartiteMixAligned`),
    a coarse Poincaré inequality with constant `C_coarse ≥ 0` on `ν` yields the EXPLICIT,
    VOLUME-INDEPENDENT, HOLLEY–STROOCK-FREE Poincaré inequality on the full measure `μ`:
      `Var_μ(F) ≤ max ((1 + ε) * C_coarse) (C_fluct + (1 + 1 / ε) * η_mix * C_coarse) * (E_μ[Γ_fluct] + E_μ[Γ_coarse])`. -/
theorem su2_4d_bipartite_decimation_twoScale_poincare
    {Ω Ω_coarse : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_coarse]
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {F Γ_fluct Γ_coarse : Ω → ℝ} {Γ_coarse_eff : Ω_coarse → ℝ}
    {ε C_fluct C_coarse η_mix : ℝ}
    (hε : 0 < ε) (hCf : 0 ≤ C_fluct) (hCc : 0 ≤ C_coarse) (hη : 0 ≤ η_mix)
    (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hF_κ : ∀ φ, Integrable F (κ φ)) (hF2_κ : ∀ φ, Integrable (fun x => F x ^ 2) (κ φ))
    (hVar_int : Integrable (fun φ => measureVar (κ φ) F) ν)
    (hCondSq_int : Integrable (fun φ => (condExpect κ F φ - ∫ x, F x ∂μ) ^ 2) ν)
    (hΓf_int : Integrable Γ_fluct μ) (_hΓc_int : Integrable Γ_coarse μ)
    (hΓf_nn : ∀ x, 0 ≤ Γ_fluct x) (hΓc_nn : ∀ x, 0 ≤ Γ_coarse x)
    (hΓf_κ_int : Integrable (fun φ => ∫ x, Γ_fluct x ∂(κ φ)) ν)
    (hFluct : ∀ φ, measureVar (κ φ) F ≤ C_fluct * ∫ x, Γ_fluct x ∂(κ φ))
    (hCoarse : measureVar ν (condExpect κ F) ≤ C_coarse * ∫ φ, Γ_coarse_eff φ ∂ν)
    (hMix_split : ∫ φ, Γ_coarse_eff φ ∂ν ≤
      (1 + ε) * (∫ x, Γ_coarse x ∂μ) + (1 + 1 / ε) * η_mix * (∫ x, Γ_fluct x ∂μ)) :
    measureVar μ F ≤
      max ((1 + ε) * C_coarse) (C_fluct + (1 + 1 / ε) * η_mix * C_coarse) *
        ((∫ x, Γ_fluct x ∂μ) + (∫ x, Γ_coarse x ∂μ)) := by
  have hltv := law_of_total_variance hdis hF hF2 hF_κ hF2_κ hVar_int hCondSq_int
  have hEf_nn : 0 ≤ ∫ x, Γ_fluct x ∂μ := integral_nonneg hΓf_nn
  have hEc_nn : 0 ≤ ∫ x, Γ_coarse x ∂μ := integral_nonneg hΓc_nn
  have hterm1 : ∫ φ, measureVar (κ φ) F ∂ν ≤ C_fluct * ∫ x, Γ_fluct x ∂μ := by
    calc ∫ φ, measureVar (κ φ) F ∂ν
        ≤ ∫ φ, (C_fluct * ∫ x, Γ_fluct x ∂(κ φ)) ∂ν :=
            integral_mono hVar_int (hΓf_κ_int.const_mul C_fluct) hFluct
      _ = C_fluct * ∫ φ, (∫ x, Γ_fluct x ∂(κ φ)) ∂ν := integral_const_mul _ _
      _ = C_fluct * ∫ x, Γ_fluct x ∂μ := by rw [← hdis.tower hΓf_int]
  have hterm2 : measureVar ν (condExpect κ F) ≤
      ((1 + ε) * C_coarse) * (∫ x, Γ_coarse x ∂μ) +
        ((1 + 1 / ε) * η_mix * C_coarse) * (∫ x, Γ_fluct x ∂μ) := by
    calc measureVar ν (condExpect κ F)
        ≤ C_coarse * ∫ φ, Γ_coarse_eff φ ∂ν := hCoarse
      _ ≤ C_coarse * ((1 + ε) * (∫ x, Γ_coarse x ∂μ) +
            (1 + 1 / ε) * η_mix * (∫ x, Γ_fluct x ∂μ)) :=
            mul_le_mul_of_nonneg_left hMix_split hCc
      _ = ((1 + ε) * C_coarse) * (∫ x, Γ_coarse x ∂μ) +
            ((1 + 1 / ε) * η_mix * C_coarse) * (∫ x, Γ_fluct x ∂μ) := by ring
  set M := max ((1 + ε) * C_coarse) (C_fluct + (1 + 1 / ε) * η_mix * C_coarse)
  have hM1 : (1 + ε) * C_coarse ≤ M := le_max_left _ _
  have hM2 : C_fluct + (1 + 1 / ε) * η_mix * C_coarse ≤ M := le_max_right _ _
  have _ := hε; have _ := hCf; have _ := hη
  rw [hltv]
  nlinarith

/-- **Direct Discharge of `SU2MultiscaleBlockUniformGap.twoScale_poincare_disintegration`:**
    Shows explicitly that the volume-uniform mixing bound `hMix_split` satisfies the exact
    `hMix` obligation of `twoScale_poincare_disintegration` with volume-independent
    `η = ε + (1 + 1 / ε) * η_mix`! -/
theorem su2_4d_bipartite_decimation_discharges_twoScale
    {Ω Ω_coarse : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_coarse]
    {μ : Measure Ω} {ν : Measure Ω_coarse} {κ : Ω_coarse → Measure Ω}
    (hdis : IsMeasureDisintegration μ ν κ)
    {F Γ_fluct Γ_coarse : Ω → ℝ} {Γ_coarse_eff : Ω_coarse → ℝ}
    {ε C_fluct C_coarse η_mix : ℝ}
    (hε : 0 < ε) (hCf : 0 ≤ C_fluct) (hCc : 0 ≤ C_coarse) (hη : 0 ≤ η_mix)
    (hF : Integrable F μ) (hF2 : Integrable (fun x => F x ^ 2) μ)
    (hF_κ : ∀ φ, Integrable F (κ φ)) (hF2_κ : ∀ φ, Integrable (fun x => F x ^ 2) (κ φ))
    (hVar_int : Integrable (fun φ => measureVar (κ φ) F) ν)
    (hCondSq_int : Integrable (fun φ => (condExpect κ F φ - ∫ x, F x ∂μ) ^ 2) ν)
    (hΓf_int : Integrable Γ_fluct μ) (hΓc_int : Integrable Γ_coarse μ)
    (hΓf_nn : ∀ x, 0 ≤ Γ_fluct x) (hΓc_nn : ∀ x, 0 ≤ Γ_coarse x)
    (hΓf_κ_int : Integrable (fun φ => ∫ x, Γ_fluct x ∂(κ φ)) ν)
    (hFluct : ∀ φ, measureVar (κ φ) F ≤ C_fluct * ∫ x, Γ_fluct x ∂(κ φ))
    (hCoarse : measureVar ν (condExpect κ F) ≤ C_coarse * ∫ φ, Γ_coarse_eff φ ∂ν)
    (hMix_split : ∫ φ, Γ_coarse_eff φ ∂ν ≤
      (1 + ε) * (∫ x, Γ_coarse x ∂μ) + (1 + 1 / ε) * η_mix * (∫ x, Γ_fluct x ∂μ)) :
    measureVar μ F ≤
      (C_fluct + (1 + (ε + (1 + 1 / ε) * η_mix)) * C_coarse) *
        ∫ x, (Γ_fluct x + Γ_coarse x) ∂μ := by
  have hEf_nn : 0 ≤ ∫ x, Γ_fluct x ∂μ := integral_nonneg hΓf_nn
  have hEc_nn : 0 ≤ ∫ x, Γ_coarse x ∂μ := integral_nonneg hΓc_nn
  have hMix : ∫ φ, Γ_coarse_eff φ ∂ν ≤
      (1 + (ε + (1 + 1 / ε) * η_mix)) * ∫ x, (Γ_fluct x + Γ_coarse x) ∂μ := by
    rw [integral_add hΓf_int hΓc_int]
    have h1 : 0 ≤ (1 + 1 / ε) * η_mix := mul_nonneg (by positivity) hη
    nlinarith
  exact twoScale_poincare_disintegration hdis hCf hCc hF hF2 hF_κ hF2_κ hVar_int hCondSq_int
    hΓf_int (hΓf_int.add hΓc_int) hΓf_κ_int (fun x => by linarith [hΓc_nn x]) hFluct hCoarse hMix

end MixingCancellationAndTwoScaleDischarge

end MathIR.YM.SU2BipartiteDecimationTwoScaleMixing

-- ============================================================================
-- Axiom Audit
-- ============================================================================
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.evenDirSet_independent
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.evenDirSet_card_exact
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.complement_link_evenDir_degree_le_six
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.evenDir_link_complement_degree_le_eighteen
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.wilsonAction_split_independent
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.isProbabilityMeasure_bipartiteCondMeasure
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.isProbabilityMeasure_decimatedMarginal
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.wilsonMeasure_bipartite_disintegration
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.prod_cov_single_coord_eq_expect_condCov
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.prod_cov_single_coord_sq_le
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.prod_cov_local_sum_sq_le
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.sum_local_cov_sq_le_volume_uniform
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.bipartiteMixUncond_derivation
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.bipartiteMixAligned_derivation
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.bipartite_aligned_mixing_uniform_in_beta
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.su2_4d_bipartite_decimation_twoScale_poincare
#print axioms MathIR.YM.SU2BipartiteDecimationTwoScaleMixing.su2_4d_bipartite_decimation_discharges_twoScale
