/-
  MathIR/YM/SU2Exact2DLinkToPlaquetteBridge.lean
  ----------------------------------------------
  Exact Link-Based 2D Open-Boundary `SU(2)` Wilson Measure, Axial-Gauge Comb Tree,
  Haar-Measure-Preserving Link-to-Plaquette Bijection, Exact Link-Measure Area Law,
  and 2D Continuum Scaling Benchmark Validation (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Categories C & D (Priorities A + E) of
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` by discharging the exact 2D link-based
  `SU(2)` Wilson measure acceptance test without assuming plaquette independence:

  1. **Concrete Open-Boundary 2D Rectangular Lattice & Axial-Gauge Comb Tree:**
     - `rectLattice2D Nx Ny : FiniteLattice`: concrete open-boundary 2D rectangular lattice
       with `(Nx + 1) * (Ny + 1)` vertices (`Fin (Nx + 1) × Fin (Ny + 1)`),
       `Nx * (Ny + 1)` horizontal links (`Fin Nx × Fin (Ny + 1)`),
       `(Nx + 1) * Ny` vertical links (`Fin (Nx + 1) × Fin Ny`), and
       `Nx * Ny` counter-clockwise elementary plaquettes (`Fin Nx × Fin Ny`).
     - `combTree2D Nx Ny : RootedForest (rectLattice2D Nx Ny) (isCombTreeEdge Nx Ny)`:
       explicit axial-gauge spanning comb tree consisting of all vertical links and all
       bottom-row (`j = 0`) horizontal links.
     - `nonTreeEquivPlaq Nx Ny`: canonical bijection between non-tree links and
       `Fin Nx × Fin Ny` (horizontal links `(i, j + 1)`).
     - `plaqHolonomy_combFixedConfig`: after fixing all comb-tree links to `1 : SU2`,
       the `(i, j)`-th plaquette holonomy reduces identically to `U_{i, j-1} * U_{i, j}⁻¹`
       (with `U_{i, -1} = 1`).

  2. **Exact Haar-Measure-Preserving Link-to-Plaquette Change of Variables & Area Law:**
     - `linkToPlaq2D` / `plaqToLink2D`: explicit column-by-column cumulative-product
       bijection between non-tree horizontal links `(Fin Nx × Fin Ny → SU2)` and
       elementary plaquette holonomies `(Fin Nx × Fin Ny → SU2)`.
     - `measurePreserving_linkToPlaq2D` & `map_linkToPlaq2D_prodHaar`: proved by induction
       on `Ny` using Fubini's theorem (`Measure.prod_apply_symm`) and bi-invariant Haar
       measure on `SU2` (`Measure.map linkToPlaq2D (Measure.pi fun _ => μH) = Measure.pi fun _ => μH`).
     - **Headline Acceptance Test Theorems (Actual Link-Based 2D `SU(2)` Wilson Measure):**
       * `wilson2D_linkZ_eq_pow`:
         `wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) = ((2 / Real.pi) * s3Moment β 0) ^ (Nx * Ny)`.
       * `wilson2D_linkExpect_rectLoop_eq_s3Moment_ratio_pow`:
         for all `w ≤ Nx`, `h ≤ Ny`, and all `β : ℝ`,
         `wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) (rectLoopHalfTr Nx Ny w h hw hh) = (s3Moment β 1 / s3Moment β 0) ^ (w * h)`.
       * `wilson2D_linkExpect_rectLoop_eq_area_law`:
         for all `β > 0`, `w ≤ Nx`, `h ≤ Ny`,
         `wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) (rectLoopHalfTr Nx Ny w h hw hh) = Real.exp (-stringTension2D β * ((w * h : ℕ) : ℝ))`.

  3. **2D Continuum Scaling Benchmark Validation:**
     - `stringTension2D_two_sided_bounds`: for all `β > 0`,
       `3 / (2 * β + 3) < stringTension2D β ∧ stringTension2D β ≤ 4 / β`.
     - `wilson2D_continuum_string_tension_scaling`: along the 2D continuum scaling
       trajectory `β(a) = c / a²` (`c > 0`, `a > 0`),
       `3 / (2 * c + 3 * a ^ 2) < stringTension2D (c / a ^ 2) / a ^ 2 ∧ stringTension2D (c / a ^ 2) / a ^ 2 ≤ 4 / c`.
     - `wilson2D_continuum_string_tension_uniform_pos`: uniform `a`-independent strictly
       positive two-sided scaling window `3 / (5 * c) < σ_{2D}(c / a²) / a² ≤ 4 / c` for
       all `0 < a` with `a² ≤ c`.

  `what_it_does_not_establish`:
  - Applies to open-boundary 2D `SU(2)` Wilson lattice gauge theory (`rectLattice2D Nx Ny`),
    where the axial-gauge comb tree eliminates all closed plaquette-holonomy constraints
    (zero Bianchi identities); it does NOT prove the 4D area law, 4D continuum scaling,
    or 4D Yang–Mills mass gap.
  - Uses `HasWeylSemicircleLaw μH` as a hypothesis on the bi-invariant Haar measure `μH`
    (matching `SU2MaximalTreeAndExact2DWilsonBridge`; full identification of
    `s3HypersphericalMeasure` with `canonicalHaarSU2` is tracked separately).
  - `scope: "exploratory_research"`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.WilsonWeakCouplingLargeFieldSuppression

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2WilsonMeasureAndSusceptibility
open MathIR.YM.WilsonWeakCouplingLargeFieldSuppression

namespace MathIR.YM.SU2Exact2DLinkToPlaquette

noncomputable section

-- ============================================================================
-- Section 1: Concrete Open-Boundary 2D Rectangular Lattice & Axial Comb Tree
-- ============================================================================

/-- Canonical vertex index equivalence `Fin (Nx + 1) × Fin (Ny + 1) ≃ Fin ((Nx + 1) * (Ny + 1))`. -/
def vIdx (Nx Ny : ℕ) : Fin (Nx + 1) × Fin (Ny + 1) ≃ Fin ((Nx + 1) * (Ny + 1)) :=
  finProdFinEquiv

/-- Canonical plaquette index equivalence `Fin Nx × Fin Ny ≃ Fin (Nx * Ny)`. -/
def pIdx (Nx Ny : ℕ) : Fin Nx × Fin Ny ≃ Fin (Nx * Ny) :=
  finProdFinEquiv

/-- Canonical edge index equivalence partitioning edges into horizontal links
    `Fin Nx × Fin (Ny + 1)` and vertical links `Fin (Nx + 1) × Fin Ny`. -/
def edgeEquiv2D (Nx Ny : ℕ) :
    (Fin Nx × Fin (Ny + 1)) ⊕ (Fin (Nx + 1) × Fin Ny) ≃
      Fin (Nx * (Ny + 1) + (Nx + 1) * Ny) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

/-- Horizontal link `(i, j) → (i + 1, j)` on the `Nx × Ny` rectangular lattice. -/
def hEdge (Nx Ny : ℕ) (i : Fin Nx) (j : Fin (Ny + 1)) :
    Fin (Nx * (Ny + 1) + (Nx + 1) * Ny) :=
  edgeEquiv2D Nx Ny (Sum.inl (i, j))

/-- Vertical link `(i, j) → (i, j + 1)` on the `Nx × Ny` rectangular lattice. -/
def vEdge (Nx Ny : ℕ) (i : Fin (Nx + 1)) (j : Fin Ny) :
    Fin (Nx * (Ny + 1) + (Nx + 1) * Ny) :=
  edgeEquiv2D Nx Ny (Sum.inr (i, j))

@[simp] lemma edgeEquiv2D_symm_hEdge (Nx Ny : ℕ) (i : Fin Nx) (j : Fin (Ny + 1)) :
    (edgeEquiv2D Nx Ny).symm (hEdge Nx Ny i j) = Sum.inl (i, j) := by
  simp [hEdge]

@[simp] lemma edgeEquiv2D_symm_vEdge (Nx Ny : ℕ) (i : Fin (Nx + 1)) (j : Fin Ny) :
    (edgeEquiv2D Nx Ny).symm (vEdge Nx Ny i j) = Sum.inr (i, j) := by
  simp [vEdge]

/-- Concrete open-boundary 2D rectangular `Nx × Ny` lattice (`FiniteLattice`).
    Each elementary plaquette `(i, j)` is oriented counter-clockwise:
    - edge 0: bottom horizontal `(i, j) → (i + 1, j)` (sign `true`)
    - edge 1: right vertical `(i + 1, j) → (i + 1, j + 1)` (sign `true`)
    - edge 2: top horizontal `(i + 1, j + 1) → (i, j + 1)` (sign `false`)
    - edge 3: left vertical `(i, j + 1) → (i, j)` (sign `false`). -/
def rectLattice2D (Nx Ny : ℕ) : FiniteLattice where
  V := (Nx + 1) * (Ny + 1)
  E := Nx * (Ny + 1) + (Nx + 1) * Ny
  P := Nx * Ny
  src e :=
    match (edgeEquiv2D Nx Ny).symm e with
    | Sum.inl (i, j) => vIdx Nx Ny (i.castSucc, j)
    | Sum.inr (i, j) => vIdx Nx Ny (i, j.castSucc)
  dst e :=
    match (edgeEquiv2D Nx Ny).symm e with
    | Sum.inl (i, j) => vIdx Nx Ny (i.succ, j)
    | Sum.inr (i, j) => vIdx Nx Ny (i, j.succ)
  plaqEdges p k :=
    let ij := (pIdx Nx Ny).symm p
    match k with
    | ⟨0, _⟩ => hEdge Nx Ny ij.1 ij.2.castSucc
    | ⟨1, _⟩ => vEdge Nx Ny ij.1.succ ij.2
    | ⟨2, _⟩ => hEdge Nx Ny ij.1 ij.2.succ
    | ⟨3, _⟩ => vEdge Nx Ny ij.1.castSucc ij.2
  plaqSigns _ k :=
    match k with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  plaqClosed p := by
    simp

@[simp] lemma rectLattice2D_src_hEdge (Nx Ny : ℕ) (i : Fin Nx) (j : Fin (Ny + 1)) :
    (rectLattice2D Nx Ny).src (hEdge Nx Ny i j) = vIdx Nx Ny (i.castSucc, j) := by
  simp [rectLattice2D]

@[simp] lemma rectLattice2D_dst_hEdge (Nx Ny : ℕ) (i : Fin Nx) (j : Fin (Ny + 1)) :
    (rectLattice2D Nx Ny).dst (hEdge Nx Ny i j) = vIdx Nx Ny (i.succ, j) := by
  simp [rectLattice2D]

@[simp] lemma rectLattice2D_src_vEdge (Nx Ny : ℕ) (i : Fin (Nx + 1)) (j : Fin Ny) :
    (rectLattice2D Nx Ny).src (vEdge Nx Ny i j) = vIdx Nx Ny (i, j.castSucc) := by
  simp [rectLattice2D]

@[simp] lemma rectLattice2D_dst_vEdge (Nx Ny : ℕ) (i : Fin (Nx + 1)) (j : Fin Ny) :
    (rectLattice2D Nx Ny).dst (vEdge Nx Ny i j) = vIdx Nx Ny (i, j.succ) := by
  simp [rectLattice2D]

/-- Axial-gauge spanning comb-tree predicate on `rectLattice2D Nx Ny`:
    all vertical links and all bottom-row (`j = 0`) horizontal links. -/
def isCombTreeEdge (Nx Ny : ℕ) (e : Fin (rectLattice2D Nx Ny).E) : Prop :=
  match (edgeEquiv2D Nx Ny).symm e with
  | Sum.inl (_, j) => j.1 = 0
  | Sum.inr _ => True

instance decidablePred_isCombTreeEdge (Nx Ny : ℕ) :
    DecidablePred (isCombTreeEdge Nx Ny) := fun e => by
  unfold isCombTreeEdge
  cases (edgeEquiv2D Nx Ny).symm e with
  | inl ij => exact inferInstanceAs (Decidable (ij.2.1 = 0))
  | inr _ => exact inferInstanceAs (Decidable True)

@[simp] lemma isCombTreeEdge_hEdge (Nx Ny : ℕ) (i : Fin Nx) (j : Fin (Ny + 1)) :
    isCombTreeEdge Nx Ny (hEdge Nx Ny i j) ↔ j.1 = 0 := by
  simp [isCombTreeEdge]

@[simp] lemma isCombTreeEdge_vEdge (Nx Ny : ℕ) (i : Fin (Nx + 1)) (j : Fin Ny) :
    isCombTreeEdge Nx Ny (vEdge Nx Ny i j) := by
  simp [isCombTreeEdge]

/-- Parent tree edge of vertex `v` in `combTree2D Nx Ny`. -/
def combParentEdge (Nx Ny : ℕ) (v : Fin (rectLattice2D Nx Ny).V) :
    Option {e : Fin (rectLattice2D Nx Ny).E // isCombTreeEdge Nx Ny e} :=
  let xy := (vIdx Nx Ny).symm v
  if hy : xy.2.1 = 0 then
    if hx : xy.1.1 = 0 then
      none
    else
      some ⟨hEdge Nx Ny ⟨xy.1.1 - 1, by omega⟩ ⟨0, Nat.zero_lt_succ Ny⟩, by simp⟩
  else
    some ⟨vEdge Nx Ny xy.1 ⟨xy.2.1 - 1, by omega⟩, by simp⟩

/-- **Explicit Axial-Gauge Spanning Comb Tree on `rectLattice2D Nx Ny`:**
    Rooted at `(0, 0)`, with vertex depth `x + y`, parent edge vertical when `y > 0`
    and bottom-row horizontal when `y = 0, x > 0`. -/
def combTree2D (Nx Ny : ℕ) :
    RootedForest (rectLattice2D Nx Ny) (isCombTreeEdge Nx Ny) where
  depth v :=
    let xy := (vIdx Nx Ny).symm v
    xy.1.1 + xy.2.1
  parentEdge := combParentEdge Nx Ny
  parentEdge_spec v e := by
    rcases e with ⟨e, he⟩
    constructor
    · intro h
      unfold combParentEdge at h
      dsimp only at h ⊢
      by_cases hy : ((vIdx Nx Ny).symm v).2.1 = 0
      · simp only [hy, ↓reduceDIte] at h
        by_cases hx : ((vIdx Nx Ny).symm v).1.1 = 0
        · simp only [hx, ↓reduceDIte] at h
          cases h
        · simp only [hx, ↓reduceDIte] at h
          injection h with heq
          have heq' : hEdge Nx Ny ⟨((vIdx Nx Ny).symm v).1.1 - 1, by omega⟩
              ⟨0, Nat.zero_lt_succ Ny⟩ = e := congrArg Subtype.val heq
          rw [← heq', rectLattice2D_dst_hEdge]
          have hpair : ((⟨((vIdx Nx Ny).symm v).1.1 - 1, by omega⟩ : Fin Nx).succ,
              (⟨0, Nat.zero_lt_succ Ny⟩ : Fin (Ny + 1))) = (vIdx Nx Ny).symm v := by
            ext
            · simp [Fin.succ]; omega
            · exact hy.symm
          rw [hpair, Equiv.apply_symm_apply]
      · simp only [hy, ↓reduceDIte] at h
        injection h with heq
        have heq' : vEdge Nx Ny ((vIdx Nx Ny).symm v).1
            ⟨((vIdx Nx Ny).symm v).2.1 - 1, by omega⟩ = e := congrArg Subtype.val heq
        rw [← heq', rectLattice2D_dst_vEdge]
        have hpair : (((vIdx Nx Ny).symm v).1,
            (⟨((vIdx Nx Ny).symm v).2.1 - 1, by omega⟩ : Fin Ny).succ) = (vIdx Nx Ny).symm v := by
          ext
          · rfl
          · simp [Fin.succ]; omega
        rw [hpair, Equiv.apply_symm_apply]
    · intro hdst
      dsimp only at hdst ⊢
      subst hdst
      unfold combParentEdge
      obtain ⟨x, rfl⟩ := (edgeEquiv2D Nx Ny).surjective e
      cases x with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        have hj0 : j.1 = 0 := (isCombTreeEdge_hEdge Nx Ny i j).mp he
        have hj_eq : j = ⟨0, Nat.zero_lt_succ Ny⟩ := by ext; exact hj0
        subst hj_eq
        simp only [show edgeEquiv2D Nx Ny (Sum.inl (i, ⟨0, Nat.zero_lt_succ Ny⟩)) =
            hEdge Nx Ny i ⟨0, Nat.zero_lt_succ Ny⟩ from rfl,
          rectLattice2D_dst_hEdge, Equiv.symm_apply_apply, ↓reduceDIte, Fin.val_succ,
          Nat.succ_ne_zero, Nat.add_sub_cancel]
      | inr ij =>
        rcases ij with ⟨i, j⟩
        simp only [show edgeEquiv2D Nx Ny (Sum.inr (i, j)) = vEdge Nx Ny i j from rfl,
          rectLattice2D_dst_vEdge, Equiv.symm_apply_apply, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  depth_lt e := by
    rcases e with ⟨e, he⟩
    obtain ⟨x, rfl⟩ := (edgeEquiv2D Nx Ny).surjective e
    cases x with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      change ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).src (hEdge Nx Ny i j))).1.1 +
          ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).src (hEdge Nx Ny i j))).2.1 <
        ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).dst (hEdge Nx Ny i j))).1.1 +
          ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).dst (hEdge Nx Ny i j))).2.1
      simp [Fin.castSucc, Fin.succ]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      change ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).src (vEdge Nx Ny i j))).1.1 +
          ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).src (vEdge Nx Ny i j))).2.1 <
        ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).dst (vEdge Nx Ny i j))).1.1 +
          ((vIdx Nx Ny).symm ((rectLattice2D Nx Ny).dst (vEdge Nx Ny i j))).2.1
      simp [Fin.castSucc, Fin.succ]

/-- Helper for `nonTreeEquivPlaq` acting directly on the sum decomposition of edges. -/
private def nonTreeToPlaqAux (Nx Ny : ℕ) :
    ∀ x : (Fin Nx × Fin (Ny + 1)) ⊕ (Fin (Nx + 1) × Fin Ny),
      ¬ isCombTreeEdge Nx Ny (edgeEquiv2D Nx Ny x) → Fin Nx × Fin Ny
  | Sum.inl (i, j), h =>
    have hj : j.1 ≠ 0 := fun h0 => h (by simpa [isCombTreeEdge] using h0)
    (i, ⟨j.1 - 1, by omega⟩)
  | Sum.inr _, h =>
    False.elim (h (by simp [isCombTreeEdge]))

private lemma nonTreeToPlaqAux_eq_inl {Nx Ny : ℕ}
    {x : (Fin Nx × Fin (Ny + 1)) ⊕ (Fin (Nx + 1) × Fin Ny)}
    {i : Fin Nx} {j : Fin (Ny + 1)} (hx : x = Sum.inl (i, j))
    (h : ¬ isCombTreeEdge Nx Ny (edgeEquiv2D Nx Ny x)) (hj : j.1 ≠ 0) :
    nonTreeToPlaqAux Nx Ny x h = (i, ⟨j.1 - 1, by omega⟩) := by
  subst hx
  rfl

/-- Canonical bijection between non-tree links of `combTree2D Nx Ny` and plaquette
    coordinates `Fin Nx × Fin Ny`, sending `(i, j)` to the horizontal link `(i, j + 1)`. -/
def nonTreeEquivPlaq (Nx Ny : ℕ) :
    {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e} ≃ (Fin Nx × Fin Ny) where
  toFun e :=
    nonTreeToPlaqAux Nx Ny ((edgeEquiv2D Nx Ny).symm e.1) (by simpa using e.2)
  invFun ij :=
    ⟨hEdge Nx Ny ij.1 ij.2.succ, by simp [Fin.succ]⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    apply Subtype.ext
    obtain ⟨x, rfl⟩ := (edgeEquiv2D Nx Ny).surjective e
    cases x with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      have hj : j.1 ≠ 0 := fun h0 => he (by simpa [isCombTreeEdge] using h0)
      have haux := nonTreeToPlaqAux_eq_inl
        ((edgeEquiv2D Nx Ny).symm_apply_apply (Sum.inl (i, j)))
        (by simpa using he) hj
      change hEdge Nx Ny
          (nonTreeToPlaqAux Nx Ny ((edgeEquiv2D Nx Ny).symm (edgeEquiv2D Nx Ny (Sum.inl (i, j))))
            (by simpa using he)).1
          (nonTreeToPlaqAux Nx Ny ((edgeEquiv2D Nx Ny).symm (edgeEquiv2D Nx Ny (Sum.inl (i, j))))
            (by simpa using he)).2.succ =
        edgeEquiv2D Nx Ny (Sum.inl (i, j))
      rw [haux]
      have hsucc : (⟨j.1 - 1, by omega⟩ : Fin Ny).succ = j := by
        ext; simp [Fin.succ]; omega
      rw [hsucc]
      rfl
    | inr ij =>
      exact False.elim (he (by simp [isCombTreeEdge]))
  right_inv ij := by
    rcases ij with ⟨i, j⟩
    change nonTreeToPlaqAux Nx Ny ((edgeEquiv2D Nx Ny).symm (hEdge Nx Ny i j.succ)) _ = (i, j)
    rw [nonTreeToPlaqAux_eq_inl (edgeEquiv2D_symm_hEdge Nx Ny i j.succ) _ (by simp [Fin.succ])]
    ext <;> simp [Fin.succ]

/-- Comb-gauge link configuration on `rectLattice2D Nx Ny` determined by non-tree
    horizontal links `U : Fin Nx × Fin Ny → SU2` (all vertical links and bottom-row
    horizontal links set to `1 : SU2`). -/
def combFixedConfig (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2) :
    GaugeConfig (rectLattice2D Nx Ny).E :=
  combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1)
    (fun e => U (nonTreeEquivPlaq Nx Ny e))

@[simp] lemma combFixedConfig_vEdge (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2)
    (i : Fin (Nx + 1)) (j : Fin Ny) :
    combFixedConfig Nx Ny U (vEdge Nx Ny i j) = 1 := by
  simp [combFixedConfig, combineTreeNonTree]

@[simp] lemma combFixedConfig_hEdge_zero (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2)
    (i : Fin Nx) :
    combFixedConfig Nx Ny U (hEdge Nx Ny i ⟨0, Nat.zero_lt_succ Ny⟩) = 1 := by
  simp [combFixedConfig, combineTreeNonTree]

@[simp] lemma combFixedConfig_hEdge_succ (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2)
    (i : Fin Nx) (j : Fin Ny) :
    combFixedConfig Nx Ny U (hEdge Nx Ny i j.succ) = U (i, j) := by
  have hnt : ¬ isCombTreeEdge Nx Ny (hEdge Nx Ny i j.succ) := by simp [Fin.succ]
  simp only [combFixedConfig, combineTreeNonTree, hnt, ↓reduceDIte]
  have heq : nonTreeEquivPlaq Nx Ny ⟨hEdge Nx Ny i j.succ, hnt⟩ = (i, j) := by
    exact (nonTreeEquivPlaq Nx Ny).right_inv (i, j)
  rw [heq]

-- ============================================================================
-- Section 2: Exact Haar-Measure-Preserving Link-to-Plaquette Bijection
-- ============================================================================

/-- Column-level link-to-plaquette map `Fin Ny → SU2 → Fin Ny → SU2`:
    - `j = 0`: `V_0 = U_0⁻¹`
    - `j > 0`: `V_j = U_{j-1} * U_j⁻¹`. -/
def colLinkToPlaq (Ny : ℕ) (u : Fin Ny → SU2) (j : Fin Ny) : SU2 :=
  if h : j.1 = 0 then (u j)⁻¹ else u ⟨j.1 - 1, by omega⟩ * (u j)⁻¹

/-- Recursive helper for the inverse column map `U_k = V_k⁻¹ * ... * V_0⁻¹`. -/
def colPlaqToLinkAux {Ny : ℕ} (v : Fin Ny → SU2) : ∀ (k : ℕ), k < Ny → SU2
  | 0, hk => (v ⟨0, hk⟩)⁻¹
  | k + 1, hk => (v ⟨k + 1, hk⟩)⁻¹ * colPlaqToLinkAux v k (by omega)

/-- Inverse column map `colPlaqToLink Ny : (Fin Ny → SU2) → (Fin Ny → SU2)`. -/
def colPlaqToLink (Ny : ℕ) (v : Fin Ny → SU2) (j : Fin Ny) : SU2 :=
  colPlaqToLinkAux v j.1 j.2

lemma colLinkToPlaq_colPlaqToLink (Ny : ℕ) (v : Fin Ny → SU2) :
    colLinkToPlaq Ny (colPlaqToLink Ny v) = v := by
  funext j
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    simp [colLinkToPlaq, colPlaqToLink, colPlaqToLinkAux]
  | succ k =>
    simp [colLinkToPlaq, colPlaqToLink, colPlaqToLinkAux]

lemma colPlaqToLink_colLinkToPlaq (Ny : ℕ) (u : Fin Ny → SU2) :
    colPlaqToLink Ny (colLinkToPlaq Ny u) = u := by
  funext j
  rcases j with ⟨k, hk⟩
  change colPlaqToLinkAux (colLinkToPlaq Ny u) k hk = u ⟨k, hk⟩
  induction k with
  | zero =>
    simp [colPlaqToLinkAux, colLinkToPlaq]
  | succ k ih =>
    simp only [colPlaqToLinkAux, ih (by omega)]
    simp [colLinkToPlaq]

/-- 2D link-to-plaquette map on `(Fin Nx × Fin Ny) → SU2`, acting column-by-column
    via `colLinkToPlaq Ny`. -/
def linkToPlaq2D (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2) (ij : Fin Nx × Fin Ny) : SU2 :=
  colLinkToPlaq Ny (fun j => U (ij.1, j)) ij.2

/-- 2D inverse plaquette-to-link map on `(Fin Nx × Fin Ny) → SU2`. -/
def plaqToLink2D (Nx Ny : ℕ) (V : Fin Nx × Fin Ny → SU2) (ij : Fin Nx × Fin Ny) : SU2 :=
  colPlaqToLink Ny (fun j => V (ij.1, j)) ij.2

lemma linkToPlaq2D_plaqToLink2D (Nx Ny : ℕ) (V : Fin Nx × Fin Ny → SU2) :
    linkToPlaq2D Nx Ny (plaqToLink2D Nx Ny V) = V := by
  funext ⟨i, j⟩
  exact congrFun (colLinkToPlaq_colPlaqToLink Ny (fun k => V (i, k))) j

lemma plaqToLink2D_linkToPlaq2D (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2) :
    plaqToLink2D Nx Ny (linkToPlaq2D Nx Ny U) = U := by
  funext ⟨i, j⟩
  exact congrFun (colPlaqToLink_colLinkToPlaq Ny (fun k => U (i, k))) j

/-- **Exact Plaquette Holonomy Reduction in Axial Comb Gauge:**
    After setting all comb-tree links to `1 : SU2`, the `(i, j)`-th plaquette holonomy
    of `rectLattice2D Nx Ny` equals `linkToPlaq2D Nx Ny U (i, j)` identically. -/
theorem plaqHolonomy_combFixedConfig (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2)
    (i : Fin Nx) (j : Fin Ny) :
    plaqHolonomy (rectLattice2D Nx Ny) (combFixedConfig Nx Ny U) (pIdx Nx Ny (i, j)) =
      linkToPlaq2D Nx Ny U (i, j) := by
  unfold plaqHolonomy
  simp only [rectLattice2D, Equiv.symm_apply_apply, orientedLink, ↓reduceIte, Bool.false_eq_true,
    combFixedConfig_vEdge, inv_one, mul_one, combFixedConfig_hEdge_succ]
  unfold linkToPlaq2D colLinkToPlaq
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin Ny).castSucc = ⟨0, Nat.zero_lt_succ Ny⟩ := rfl
    rw [h0, combFixedConfig_hEdge_zero]
    simp
  | succ k =>
    have hs : (⟨k + 1, hk⟩ : Fin Ny).castSucc = (⟨k, by omega⟩ : Fin Ny).succ := by
      ext; simp [Fin.castSucc, Fin.succ]
    rw [hs, combFixedConfig_hEdge_succ]
    simp

/-- Continuity of `colLinkToPlaq Ny`. -/
lemma continuous_colLinkToPlaq (Ny : ℕ) : Continuous (colLinkToPlaq Ny) := by
  rw [continuous_pi_iff]
  intro j
  unfold colLinkToPlaq
  split_ifs with h
  · exact (continuous_apply j).inv
  · exact (continuous_apply (⟨j.1 - 1, by omega⟩ : Fin Ny)).mul (continuous_apply j).inv

/-- Continuity of `linkToPlaq2D Nx Ny`. -/
lemma continuous_linkToPlaq2D (Nx Ny : ℕ) : Continuous (linkToPlaq2D Nx Ny) := by
  rw [continuous_pi_iff]
  intro ⟨i, j⟩
  unfold linkToPlaq2D colLinkToPlaq
  split_ifs with h
  · exact (continuous_apply (i, j)).inv
  · exact (continuous_apply (i, (⟨j.1 - 1, by omega⟩ : Fin Ny))).mul
      (continuous_apply (i, j)).inv

/-- Any left- and right-invariant probability measure `μH` on compact `SU2` is
    automatically inversion-invariant (`MeasurePreserving Inv.inv μH μH`). -/
lemma measurePreserving_inv_of_biInvariant (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    MeasurePreserving (Inv.inv : SU2 → SU2) μH μH := by
  have hmeas_inv : Measurable (Inv.inv : SU2 → SU2) := continuous_inv.measurable
  refine ⟨hmeas_inv, ?_⟩
  set ν : Measure SU2 := Measure.map Inv.inv μH
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas_inv.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro g
    have hmeas_l : Measurable (fun u : SU2 => g * u) := (continuous_const_mul g).measurable
    have hmeas_r : Measurable (fun u : SU2 => u * g⁻¹) := (continuous_mul_const g⁻¹).measurable
    change Measure.map (fun u : SU2 => g * u) (Measure.map Inv.inv μH) = Measure.map Inv.inv μH
    rw [Measure.map_map hmeas_l hmeas_inv]
    have hcomp : (fun u : SU2 => g * u) ∘ Inv.inv = Inv.inv ∘ (fun u : SU2 => u * g⁻¹) := by
      funext u
      simp
    rw [hcomp, ← Measure.map_map hmeas_inv hmeas_r,
      (measurePreserving_mul_right μH g⁻¹).map_eq]
  have hμH : canonicalHaarSU2 = μH :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv μH).mpr (by simp [su2PositiveCompactUniv])
  have hν : canonicalHaarSU2 = ν :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv ν).mpr (by simp [su2PositiveCompactUniv])
  exact hν.symm.trans hμH

/-- **Fubini Shear Lemma on `SU2 × W`:**
    For any bi-invariant probability Haar measure `μH` on `SU2`, any probability space
    `(W, ν)`, and any measurable `g : W → SU2`, the shear map `(u, w) ↦ (g w * u⁻¹, w)`
    preserves the product measure `μH.prod ν`. -/
private lemma measurePreserving_shear_mul_inv {W : Type*} [MeasurableSpace W]
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (ν : Measure W) [IsProbabilityMeasure ν]
    (g : W → SU2) (hg : Measurable g) :
    MeasurePreserving (fun p : SU2 × W => (g p.2 * p.1⁻¹, p.2)) (μH.prod ν) (μH.prod ν) := by
  let Φ : SU2 × W → SU2 × W := fun p => (g p.2 * p.1⁻¹, p.2)
  have hΦ_meas : Measurable Φ :=
    ((hg.comp measurable_snd).mul (continuous_inv.measurable.comp measurable_fst)).prodMk
      measurable_snd
  refine ⟨hΦ_meas, ?_⟩
  ext s hs
  rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply_symm (hΦ_meas hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun w => ?_
  have hmp_w : MeasurePreserving (fun u : SU2 => g w * u⁻¹) μH μH :=
    (measurePreserving_mul_left μH (g w)).comp (measurePreserving_inv_of_biInvariant μH)
  have hslice_meas : MeasurableSet ((fun u : SU2 => (u, w)) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  have hpre : (fun u : SU2 => (u, w)) ⁻¹' (Φ ⁻¹' s) =
      (fun u : SU2 => g w * u⁻¹) ⁻¹' ((fun u : SU2 => (u, w)) ⁻¹' s) := rfl
  rw [hpre, hmp_w.measure_preimage hslice_meas.nullMeasurableSet]

/-- **Column Haar-Measure Preservation (`colLinkToPlaq Ny`):**
    Proved by induction on `Ny` via `piFinSuccAbove (Fin.last Ny)` and the Fubini shear
    lemma `measurePreserving_shear_mul_inv`. -/
theorem measurePreserving_colLinkToPlaq (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    ∀ Ny : ℕ,
      MeasurePreserving (colLinkToPlaq Ny)
        (prodHaarMeasure Ny μH) (prodHaarMeasure Ny μH)
  | 0 => by
    have hfun : colLinkToPlaq 0 = id := by
      funext u j
      exact Fin.elim0 j
    rw [hfun]
    exact MeasurePreserving.id _
  | Ny + 1 => by
    have ih := measurePreserving_colLinkToPlaq μH Ny
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Ny + 1) => SU2) (Fin.last Ny)
    have hmp_e : MeasurePreserving e (prodHaarMeasure (Ny + 1) μH)
        (μH.prod (prodHaarMeasure Ny μH)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (Ny + 1) => μH) (Fin.last Ny)
    let g : (Fin Ny → SU2) → SU2 :=
      fun u => if h : Ny = 0 then 1 else u ⟨Ny - 1, by omega⟩
    have hg_meas : Measurable g := by
      unfold g
      split_ifs
      · exact measurable_const
      · exact measurable_pi_apply _
    let Φ₁ : SU2 × (Fin Ny → SU2) → SU2 × (Fin Ny → SU2) := fun p => (g p.2 * p.1⁻¹, p.2)
    let Φ₂ : SU2 × (Fin Ny → SU2) → SU2 × (Fin Ny → SU2) := fun p => (p.1, colLinkToPlaq Ny p.2)
    have hmp₁ : MeasurePreserving Φ₁
        (μH.prod (prodHaarMeasure Ny μH)) (μH.prod (prodHaarMeasure Ny μH)) :=
      measurePreserving_shear_mul_inv μH (prodHaarMeasure Ny μH) g hg_meas
    have hmp₂ : MeasurePreserving Φ₂
        (μH.prod (prodHaarMeasure Ny μH)) (μH.prod (prodHaarMeasure Ny μH)) :=
      (MeasurePreserving.id μH).prod ih
    have hcomp_eq : colLinkToPlaq (Ny + 1) = e.symm ∘ Φ₂ ∘ Φ₁ ∘ e := by
      funext u j
      simp only [Function.comp_apply, Φ₁, Φ₂]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have hlast : e.symm (g (e u).2 * (e u).1⁻¹, colLinkToPlaq Ny (e u).2) (Fin.last Ny) =
            g (e u).2 * (e u).1⁻¹ := by
          simp [e]
        rw [hlast]
        have he1 : (e u).1 = u (Fin.last Ny) := by simp [e]
        rw [he1]
        cases Ny with
        | zero =>
          simp [colLinkToPlaq, g]
        | succ k =>
          have he2 : (e u).2 (Fin.last k) = u (Fin.last k).castSucc := by
            simp [e, Fin.init]
          simp only [colLinkToPlaq, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, g,
            Nat.add_sub_cancel]
          exact congrArg (· * (u (Fin.last (k + 1)))⁻¹) he2.symm
      · have hsucc : (Fin.last Ny).succAbove i = i.castSucc :=
          congrFun Fin.succAbove_last i
        have hi_eq : e.symm (g (e u).2 * (e u).1⁻¹, colLinkToPlaq Ny (e u).2) i.castSucc =
            colLinkToPlaq Ny (e u).2 i := by
          rw [← hsucc]
          simp [e]
        rw [hi_eq]
        have he2 : (e u).2 = fun k : Fin Ny => u k.castSucc := by
          funext k
          simp [e, Fin.init]
        rw [he2]
        rcases i with ⟨m, hm⟩
        cases m with
        | zero =>
          simp [colLinkToPlaq]
        | succ m =>
          simp [colLinkToPlaq]
    rw [hcomp_eq]
    exact hmp_e.symm.comp (hmp₂.comp (hmp₁.comp hmp_e))

/-- Currying equivalence `((Fin Nx × Fin Ny) → SU2) ≃ᵐ (Fin Nx → Fin Ny → SU2)` preserves
    product Haar measure. -/
private lemma measurePreserving_curry_prodHaar (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] :
    MeasurePreserving (Function.curry : (Fin Nx × Fin Ny → SU2) → Fin Nx → Fin Ny → SU2)
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (Measure.pi fun _ : Fin Nx => prodHaarMeasure Ny μH) := by
  have hmeas_curry : Measurable (Function.curry : (Fin Nx × Fin Ny → SU2) → Fin Nx → Fin Ny → SU2) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply (i, j)
  refine ⟨hmeas_curry, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_curry (MeasurableSet.univ_pi hs)]
  -- Use induction via Measure.pi_eq on the target by showing the reverse map preserves rectangles
  -- Wait: simpler — prove MeasurePreserving Function.uncurry directly via Measure.pi_eq!
  have hmeas_uncurry :
      Measurable (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2) := by
    rw [measurable_pi_iff]
    intro ⟨i, j⟩
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hmp_uncurry :
      Measure.map (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2)
        (Measure.pi fun _ : Fin Nx => prodHaarMeasure Ny μH) =
        Measure.pi fun _ : Fin Nx × Fin Ny => μH := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply hmeas_uncurry (MeasurableSet.univ_pi ht)]
    have hpre :
        (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2) ⁻¹'
          Set.univ.pi t =
        Set.univ.pi (fun i : Fin Nx => Set.univ.pi (fun j : Fin Ny => t (i, j))) := by
      ext f
      simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    have hprod :
        ∏ i : Fin Nx, prodHaarMeasure Ny μH (Set.univ.pi fun j : Fin Ny => t (i, j)) =
          ∏ i : Fin Nx, ∏ j : Fin Ny, μH (t (i, j)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Measure.pi_pi (fun _ : Fin Ny => μH) (fun j => t (i, j))
    rw [hprod]
    exact (Fintype.prod_prod_type (fun p : Fin Nx × Fin Ny => μH (t p))).symm
  rw [← hmp_uncurry, Measure.map_apply hmeas_uncurry (hmeas_curry (MeasurableSet.univ_pi hs))]
  have hpre2 :
      (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2) ⁻¹'
        (Function.curry ⁻¹' Set.univ.pi s) = Set.univ.pi s := by
    ext f
    simp
  rw [hpre2, Measure.pi_pi]

/-- **2D Exact Haar-Measure-Preserving Change of Variables (`linkToPlaq2D`):**
    The bijection `linkToPlaq2D Nx Ny` from non-tree horizontal links to elementary
    plaquette holonomies preserves the product Haar measure on `Fin Nx × Fin Ny → SU2`. -/
theorem measurePreserving_linkToPlaq2D (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    MeasurePreserving (linkToPlaq2D Nx Ny)
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH) := by
  let eCurry := measurePreserving_curry_prodHaar Nx Ny μH
  have hmeas_uncurry :
      Measurable (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2) := by
    rw [measurable_pi_iff]
    intro ⟨i, j⟩
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hmp_uncurry :
      MeasurePreserving (Function.uncurry : (Fin Nx → Fin Ny → SU2) → Fin Nx × Fin Ny → SU2)
        (Measure.pi fun _ : Fin Nx => prodHaarMeasure Ny μH)
        (Measure.pi fun _ : Fin Nx × Fin Ny => μH) := by
    refine ⟨hmeas_uncurry, ?_⟩
    rw [← eCurry.map_eq, Measure.map_map hmeas_uncurry eCurry.measurable]
    have hid : (Function.uncurry ∘ Function.curry :
        (Fin Nx × Fin Ny → SU2) → Fin Nx × Fin Ny → SU2) = id := by
      funext f ⟨i, j⟩; rfl
    rw [hid, Measure.map_id]
  have hmp_cols :
      MeasurePreserving (fun F : Fin Nx → Fin Ny → SU2 => fun i => colLinkToPlaq Ny (F i))
        (Measure.pi fun _ : Fin Nx => prodHaarMeasure Ny μH)
        (Measure.pi fun _ : Fin Nx => prodHaarMeasure Ny μH) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin Nx => prodHaarMeasure Ny μH)
      (fun _ : Fin Nx => prodHaarMeasure Ny μH)
      (fun _ => measurePreserving_colLinkToPlaq μH Ny)
  have hcomp :
      linkToPlaq2D Nx Ny =
        Function.uncurry ∘ (fun F : Fin Nx → Fin Ny → SU2 => fun i => colLinkToPlaq Ny (F i)) ∘
          Function.curry := by
    funext U ⟨i, j⟩
    rfl
  rw [hcomp]
  exact hmp_uncurry.comp (hmp_cols.comp eCurry)

/-- Explicit pushforward-measure form of `measurePreserving_linkToPlaq2D`. -/
theorem map_linkToPlaq2D_prodHaar (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    Measure.map (linkToPlaq2D Nx Ny) (Measure.pi fun _ : Fin Nx × Fin Ny => μH) =
      Measure.pi fun _ : Fin Nx × Fin Ny => μH :=
  (measurePreserving_linkToPlaq2D Nx Ny μH).map_eq

-- ============================================================================
-- Section 3: Rectangular Wilson Loops & Exact Link-Measure Area Law
-- ============================================================================

/-- Horizontal forward path product `(0, y) → (1, y) → ... → (k, y)`. -/
def hPathFwd (Nx Ny : ℕ) (U : GaugeConfig (rectLattice2D Nx Ny).E)
    (y : Fin (Ny + 1)) : ∀ (k : ℕ), k ≤ Nx → SU2
  | 0, _ => 1
  | k + 1, hk => hPathFwd Nx Ny U y k (by omega) * U (hEdge Nx Ny ⟨k, by omega⟩ y)

/-- Vertical forward path product `(x, 0) → (x, 1) → ... → (x, l)`. -/
def vPathFwd (Nx Ny : ℕ) (U : GaugeConfig (rectLattice2D Nx Ny).E)
    (x : Fin (Nx + 1)) : ∀ (l : ℕ), l ≤ Ny → SU2
  | 0, _ => 1
  | l + 1, hl => vPathFwd Nx Ny U x l (by omega) * U (vEdge Nx Ny x ⟨l, by omega⟩)

lemma continuous_hPathFwd (Nx Ny : ℕ) (y : Fin (Ny + 1)) :
    ∀ (k : ℕ) (hk : k ≤ Nx), Continuous (fun U => hPathFwd Nx Ny U y k hk)
  | 0, _ => continuous_const
  | k + 1, hk => (continuous_hPathFwd Nx Ny y k (by omega)).mul (continuous_apply _)

lemma continuous_vPathFwd (Nx Ny : ℕ) (x : Fin (Nx + 1)) :
    ∀ (l : ℕ) (hl : l ≤ Ny), Continuous (fun U => vPathFwd Nx Ny U x l hl)
  | 0, _ => continuous_const
  | l + 1, hl => (continuous_vPathFwd Nx Ny x l (by omega)).mul (continuous_apply _)

lemma hPathFwd_applyGauge (Nx Ny : ℕ) (g : GaugeTransform (rectLattice2D Nx Ny).V)
    (U : GaugeConfig (rectLattice2D Nx Ny).E) (y : Fin (Ny + 1)) :
    ∀ (k : ℕ) (hk : k ≤ Nx),
      hPathFwd Nx Ny (applyGauge (rectLattice2D Nx Ny) g U) y k hk =
        g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, y)) *
          hPathFwd Nx Ny U y k hk *
          (g (vIdx Nx Ny (⟨k, Nat.lt_succ_of_le hk⟩, y)))⁻¹
  | 0, _ => by
    simp [hPathFwd]
  | k + 1, hk => by
    have ih := hPathFwd_applyGauge Nx Ny g U y k (by omega)
    unfold hPathFwd
    rw [ih]
    simp only [applyGauge, rectLattice2D_src_hEdge, rectLattice2D_dst_hEdge]
    have hcs : (⟨k, by omega⟩ : Fin Nx).castSucc = ⟨k, by omega⟩ := rfl
    have hsc : (⟨k, by omega⟩ : Fin Nx).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
    rw [hcs, hsc]
    group

lemma vPathFwd_applyGauge (Nx Ny : ℕ) (g : GaugeTransform (rectLattice2D Nx Ny).V)
    (U : GaugeConfig (rectLattice2D Nx Ny).E) (x : Fin (Nx + 1)) :
    ∀ (l : ℕ) (hl : l ≤ Ny),
      vPathFwd Nx Ny (applyGauge (rectLattice2D Nx Ny) g U) x l hl =
        g (vIdx Nx Ny (x, ⟨0, Nat.zero_lt_succ Ny⟩)) *
          vPathFwd Nx Ny U x l hl *
          (g (vIdx Nx Ny (x, ⟨l, Nat.lt_succ_of_le hl⟩)))⁻¹
  | 0, _ => by
    simp [vPathFwd]
  | l + 1, hl => by
    have ih := vPathFwd_applyGauge Nx Ny g U x l (by omega)
    unfold vPathFwd
    rw [ih]
    simp only [applyGauge, rectLattice2D_src_vEdge, rectLattice2D_dst_vEdge]
    have hcs : (⟨l, by omega⟩ : Fin Ny).castSucc = ⟨l, by omega⟩ := rfl
    have hsc : (⟨l, by omega⟩ : Fin Ny).succ = ⟨l + 1, Nat.lt_succ_of_le hl⟩ := rfl
    rw [hcs, hsc]
    group

/-- Counter-clockwise rectangular Wilson loop holonomy of width `w ≤ Nx` and height
    `h ≤ Ny` based at `(0, 0)` on the link-based lattice `rectLattice2D Nx Ny`. -/
def rectLoopHolonomy (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny)
    (U : GaugeConfig (rectLattice2D Nx Ny).E) : SU2 :=
  hPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Ny⟩ w hw *
    vPathFwd Nx Ny U ⟨w, Nat.lt_succ_of_le hw⟩ h hh *
    (hPathFwd Nx Ny U ⟨h, Nat.lt_succ_of_le hh⟩ w hw)⁻¹ *
    (vPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Nx⟩ h hh)⁻¹

/-- Gauge-invariant rectangular Wilson loop half-trace observable
    `(1/2) ReTr(W_{w × h})` on `rectLattice2D Nx Ny`. -/
def rectLoopHalfTr (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny)
    (U : GaugeConfig (rectLattice2D Nx Ny).E) : ℝ :=
  halfTr (rectLoopHolonomy Nx Ny w h hw hh U)

lemma continuous_rectLoopHalfTr (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) :
    Continuous (rectLoopHalfTr Nx Ny w h hw hh) :=
  continuous_halfTr.comp
    ((((continuous_hPathFwd Nx Ny _ w hw).mul (continuous_vPathFwd Nx Ny _ h hh)).mul
      (continuous_hPathFwd Nx Ny _ w hw).inv).mul
      (continuous_vPathFwd Nx Ny _ h hh).inv)

/-- Exact local gauge invariance of the rectangular Wilson loop `rectLoopHalfTr`. -/
theorem isGaugeInvariant_rectLoopHalfTr (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) :
    IsGaugeInvariant (rectLattice2D Nx Ny) (rectLoopHalfTr Nx Ny w h hw hh) := by
  intro g U
  unfold rectLoopHalfTr rectLoopHolonomy
  rw [hPathFwd_applyGauge, vPathFwd_applyGauge, hPathFwd_applyGauge, vPathFwd_applyGauge]
  have hconj :
      g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨0, Nat.zero_lt_succ Ny⟩)) *
          hPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Ny⟩ w hw *
          (g (vIdx Nx Ny (⟨w, Nat.lt_succ_of_le hw⟩, ⟨0, Nat.zero_lt_succ Ny⟩)))⁻¹ *
        (g (vIdx Nx Ny (⟨w, Nat.lt_succ_of_le hw⟩, ⟨0, Nat.zero_lt_succ Ny⟩)) *
          vPathFwd Nx Ny U ⟨w, Nat.lt_succ_of_le hw⟩ h hh *
          (g (vIdx Nx Ny (⟨w, Nat.lt_succ_of_le hw⟩, ⟨h, Nat.lt_succ_of_le hh⟩)))⁻¹) *
        (g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨h, Nat.lt_succ_of_le hh⟩)) *
          hPathFwd Nx Ny U ⟨h, Nat.lt_succ_of_le hh⟩ w hw *
          (g (vIdx Nx Ny (⟨w, Nat.lt_succ_of_le hw⟩, ⟨h, Nat.lt_succ_of_le hh⟩)))⁻¹)⁻¹ *
        (g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨0, Nat.zero_lt_succ Ny⟩)) *
          vPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Nx⟩ h hh *
          (g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨h, Nat.lt_succ_of_le hh⟩)))⁻¹)⁻¹ =
      g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨0, Nat.zero_lt_succ Ny⟩)) *
        (hPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Ny⟩ w hw *
          vPathFwd Nx Ny U ⟨w, Nat.lt_succ_of_le hw⟩ h hh *
          (hPathFwd Nx Ny U ⟨h, Nat.lt_succ_of_le hh⟩ w hw)⁻¹ *
          (vPathFwd Nx Ny U ⟨0, Nat.zero_lt_succ Nx⟩ h hh)⁻¹) *
        (g (vIdx Nx Ny (⟨0, Nat.zero_lt_succ Nx⟩, ⟨0, Nat.zero_lt_succ Ny⟩)))⁻¹ := by
    group
  rw [hconj, halfTr_conj]

-- Evaluating `rectLoopHolonomy` in comb gauge in terms of plaquette holonomies `V`

private lemma hPathFwd_combFixedConfig_zero (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2) :
    ∀ (k : ℕ) (hk : k ≤ Nx),
      hPathFwd Nx Ny (combFixedConfig Nx Ny U) ⟨0, Nat.zero_lt_succ Ny⟩ k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by
    unfold hPathFwd
    rw [hPathFwd_combFixedConfig_zero Nx Ny U k (by omega), combFixedConfig_hEdge_zero, mul_one]

private lemma vPathFwd_combFixedConfig (Nx Ny : ℕ) (U : Fin Nx × Fin Ny → SU2)
    (x : Fin (Nx + 1)) :
    ∀ (l : ℕ) (hl : l ≤ Ny),
      vPathFwd Nx Ny (combFixedConfig Nx Ny U) x l hl = 1
  | 0, _ => rfl
  | l + 1, hl => by
    simp [vPathFwd, vPathFwd_combFixedConfig Nx Ny U x l (by omega)]

/-- Column plaquette product `V(i, 0) * V(i, 1) * ... * V(i, l - 1)`. -/
def colPlaqProd {Nx Ny : ℕ} (V : Fin Nx × Fin Ny → SU2) (i : Fin Nx) :
    ∀ (l : ℕ), l ≤ Ny → SU2
  | 0, _ => 1
  | l + 1, hl => colPlaqProd V i l (by omega) * V (i, ⟨l, by omega⟩)

/-- Rectangular plaquette product over `[0, w) × [0, h)` in reverse-column order:
    `colPlaqProd(w-1, h) * ... * colPlaqProd(0, h)`. -/
def rectPlaqProd {Nx Ny : ℕ} (V : Fin Nx × Fin Ny → SU2) :
    ∀ (w h : ℕ), w ≤ Nx → h ≤ Ny → SU2
  | 0, _, _, _ => 1
  | w + 1, h, hw, hh =>
    colPlaqProd V ⟨w, by omega⟩ h hh * rectPlaqProd V w h (by omega) hh

private lemma colPlaqProd_linkToPlaq2D {Nx Ny : ℕ} (U : Fin Nx × Fin Ny → SU2) (i : Fin Nx) :
    ∀ (k : ℕ) (hk : k < Ny),
      colPlaqProd (linkToPlaq2D Nx Ny U) i (k + 1) hk = (U (i, ⟨k, hk⟩))⁻¹
  | 0, hk => by
    simp [colPlaqProd, linkToPlaq2D, colLinkToPlaq]
  | k + 1, hk => by
    unfold colPlaqProd
    rw [colPlaqProd_linkToPlaq2D U i k (by omega)]
    simp [linkToPlaq2D, colLinkToPlaq]

private lemma rectPlaqProd_zero_right {Nx Ny : ℕ} (V : Fin Nx × Fin Ny → SU2) :
    ∀ (w : ℕ) (hw : w ≤ Nx), rectPlaqProd V w 0 hw (Nat.zero_le Ny) = 1
  | 0, _ => rfl
  | w + 1, hw => by
    simp [rectPlaqProd, colPlaqProd, rectPlaqProd_zero_right V w (by omega)]

private lemma inv_hPathFwd_combFixedConfig_succ {Nx Ny : ℕ} (U : Fin Nx × Fin Ny → SU2)
    (h' : ℕ) (hh' : h' < Ny) :
    ∀ (w : ℕ) (hw : w ≤ Nx),
      (hPathFwd Nx Ny (combFixedConfig Nx Ny U) ⟨h' + 1, Nat.succ_lt_succ hh'⟩ w hw)⁻¹ =
        rectPlaqProd (linkToPlaq2D Nx Ny U) w (h' + 1) hw hh'
  | 0, _ => by
    simp [hPathFwd, rectPlaqProd]
  | w + 1, hw => by
    unfold hPathFwd rectPlaqProd
    rw [mul_inv_rev, inv_hPathFwd_combFixedConfig_succ U h' hh' w (by omega)]
    have hs : (⟨h' + 1, Nat.succ_lt_succ hh'⟩ : Fin (Ny + 1)) = (⟨h', hh'⟩ : Fin Ny).succ := rfl
    rw [hs, combFixedConfig_hEdge_succ, colPlaqProd_linkToPlaq2D U ⟨w, by omega⟩ h' hh']

/-- In axial comb gauge, `rectLoopHolonomy w h` equals `rectPlaqProd (linkToPlaq2D U) w h`. -/
theorem rectLoopHolonomy_combFixedConfig (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny)
    (U : Fin Nx × Fin Ny → SU2) :
    rectLoopHolonomy Nx Ny w h hw hh (combFixedConfig Nx Ny U) =
      rectPlaqProd (linkToPlaq2D Nx Ny U) w h hw hh := by
  unfold rectLoopHolonomy
  rw [hPathFwd_combFixedConfig_zero, vPathFwd_combFixedConfig, vPathFwd_combFixedConfig]
  simp only [one_mul, inv_one, mul_one]
  cases h with
  | zero =>
    rw [hPathFwd_combFixedConfig_zero, inv_one, rectPlaqProd_zero_right]
  | succ h' =>
    exact inv_hPathFwd_combFixedConfig_succ U h' hh w hw

-- Relating `rectPlaqProd` to `orderedProd (w * h)` via an explicit embedding

private lemma orderedProd_congr_eq {m n : ℕ} (hmn : m = n) (W : Fin m → SU2) :
    orderedProd m W = orderedProd n (fun i => W (Fin.cast hmn.symm i)) := by
  subst hmn
  rfl

private lemma orderedProd_add (a : ℕ) :
    ∀ (b : ℕ) (W : Fin (a + b) → SU2),
      orderedProd (a + b) W =
        orderedProd a (fun i => W (Fin.castAdd b i)) *
          orderedProd b (fun j => W (Fin.natAdd a j))
  | 0, W => by
    simp [orderedProd]
  | b + 1, W => by
    change orderedProd (a + b) (fun i => W i.castSucc) * W (Fin.last (a + b)) =
      orderedProd a (fun i => W (Fin.castAdd (b + 1) i)) *
        (orderedProd b (fun j => W (Fin.natAdd a j.castSucc)) * W (Fin.natAdd a (Fin.last b)))
    rw [orderedProd_add a b (fun i => W i.castSucc)]
    have h1 : (fun i : Fin a => W (Fin.castAdd b i).castSucc) =
        fun i : Fin a => W (Fin.castAdd (b + 1) i) := by
      funext i; congr 1
    have h2 : (fun j : Fin b => W (Fin.natAdd a j).castSucc) =
        fun j : Fin b => W (Fin.natAdd a j.castSucc) := by
      funext j; congr 1
    have hlast : W (Fin.last (a + b)) = W (Fin.natAdd a (Fin.last b)) :=
      congrArg W (Fin.ext rfl)
    rw [h1, h2, hlast, mul_assoc]

/-- Explicit embedding of `Fin (w * h)` into `Fin Nx × Fin Ny` enumerating the
    `w × h` rectangle in the exact order of `rectPlaqProd`. -/
def rectLoopCell (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) :
    Fin (w * h) ↪ Fin Nx × Fin Ny where
  toFun t :=
    have hh_pos : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ t.2
    have hq : t.1 / h < w := Nat.div_lt_of_lt_mul (mul_comm w h ▸ t.2)
    have hw_pos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
    have hlt : w - 1 - t.1 / h < Nx :=
      lt_of_le_of_lt (Nat.sub_le (w - 1) _) (lt_of_lt_of_le (Nat.sub_lt hw_pos Nat.zero_lt_one) hw)
    (⟨w - 1 - t.1 / h, hlt⟩, ⟨t.1 % h, lt_of_lt_of_le (Nat.mod_lt _ hh_pos) hh⟩)
  inj' := by
    intro t₁ t₂ heq
    have hh_pos : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this
      exact Nat.not_lt_zero _ t₁.2
    have hq₁ : t₁.1 / h < w := Nat.div_lt_of_lt_mul (mul_comm w h ▸ t₁.2)
    have hq₂ : t₂.1 / h < w := Nat.div_lt_of_lt_mul (mul_comm w h ▸ t₂.2)
    have hfst : w - 1 - t₁.1 / h = w - 1 - t₂.1 / h :=
      congrArg (fun p : Fin Nx × Fin Ny => p.1.1) heq
    have hsnd : t₁.1 % h = t₂.1 % h :=
      congrArg (fun p : Fin Nx × Fin Ny => p.2.1) heq
    have hdiv : t₁.1 / h = t₂.1 / h := by omega
    ext
    rw [← Nat.div_add_mod t₁.1 h, ← Nat.div_add_mod t₂.1 h, hdiv, hsnd]

private lemma orderedProd_colPlaqProd {Nx Ny : ℕ} (V : Fin Nx × Fin Ny → SU2)
    (i : Fin Nx) :
    ∀ (h : ℕ) (hh : h ≤ Ny),
      orderedProd h (fun r => V (i, ⟨r.1, by omega⟩)) = colPlaqProd V i h hh
  | 0, _ => rfl
  | h + 1, hh => by
    unfold orderedProd colPlaqProd
    have ih := orderedProd_colPlaqProd V i h (by omega)
    exact congrArg (· * V (i, ⟨h, by omega⟩)) ih

private lemma orderedProd_rectLoopCell {Nx Ny : ℕ} (V : Fin Nx × Fin Ny → SU2)
    (h : ℕ) (hh : h ≤ Ny) :
    ∀ (w : ℕ) (hw : w ≤ Nx),
      orderedProd (w * h) (fun t => V (rectLoopCell Nx Ny w h hw hh t)) =
        rectPlaqProd V w h hw hh
  | 0, _ => by
    rw [orderedProd_congr_eq (Nat.zero_mul h)]
    rfl
  | w + 1, hw => by
    have hmul : (w + 1) * h = h + w * h := by ring
    rw [orderedProd_congr_eq hmul, orderedProd_add h (w * h)]
    unfold rectPlaqProd
    congr 1
    · rw [← orderedProd_colPlaqProd V ⟨w, by omega⟩ h hh]
      congr 1
      funext r
      congr 1
      have hdiv : r.1 / h = 0 := Nat.div_eq_of_lt r.2
      have hmod : r.1 % h = r.1 := Nat.mod_eq_of_lt r.2
      ext
      · simp [rectLoopCell, hdiv]
      · simp [rectLoopCell, hmod]
    · rw [← orderedProd_rectLoopCell V h hh w (by omega)]
      congr 1
      funext t
      congr 1
      have hh_pos : 0 < h := by
        by_contra h0
        have : h = 0 := by omega
        subst this
        exact Nat.not_lt_zero _ t.2
      have hdiv : (h + t.1) / h = t.1 / h + 1 := by
        rw [Nat.add_div_left _ hh_pos, Nat.add_comm]
      have hmod : (h + t.1) % h = t.1 % h := by
        rw [Nat.add_mod_left]
      ext
      · simp only [rectLoopCell, Function.Embedding.coeFn_mk, Fin.val_cast, Fin.val_natAdd, hdiv]
        omega
      · simp only [rectLoopCell, Function.Embedding.coeFn_mk, Fin.val_cast, Fin.val_natAdd, hmod]

/-- Extending any embedding `f : Fin A ↪ ι` (with `Fintype.card ι = P` and `A ≤ P`)
    to a bijection `e : Fin P ≃ ι` agreeing with `f` on the first `A` indices. -/
private def extendEmbeddingToEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A : ℕ} (hcard : Fintype.card ι = P) (hA : A ≤ P) (f : Fin A ↪ ι) :
    { e : Fin P ≃ ι // ∀ i : Fin A, e (Fin.castLE hA i) = f i } := by
  let S : Finset ι := Finset.univ.map f
  let eIn : Fin A ≃ {x : ι // x ∈ S} :=
    { toFun := fun i => ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun x =>
        Classical.choose (Finset.mem_map.mp x.2)
      left_inv := fun i => by
        have hx : f i ∈ S := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hspec := (Classical.choose_spec (Finset.mem_map.mp hx)).2
        exact f.injective hspec
      right_inv := fun x => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_map.mp x.2)).2 }
  have hcardIn : Fintype.card {x : ι // x ∈ S} = A := by
    rw [← Fintype.card_congr eIn, Fintype.card_fin]
  have hcardOut : Fintype.card {x : ι // x ∉ S} = P - A := by
    have hsum := Fintype.card_subtype_compl (fun x : ι => x ∈ S)
    rw [hcard, hcardIn] at hsum
    omega
  let eOut : Fin (P - A) ≃ {x : ι // x ∉ S} := (Fintype.equivFinOfCardEq hcardOut).symm
  let eFin : Fin P ≃ Fin A ⊕ Fin (P - A) :=
    (finCongr (Nat.add_sub_of_le hA).symm).trans finSumFinEquiv.symm
  let eSub : {x : ι // x ∈ S} ⊕ {x : ι // x ∉ S} ≃ ι :=
    Equiv.sumCompl (fun x : ι => x ∈ S)
  refine ⟨eFin.trans ((Equiv.sumCongr eIn eOut).trans eSub), ?_⟩
  intro i
  have hcast : eFin (Fin.castLE hA i) = Sum.inl i := by
    have h1 : (finCongr (Nat.add_sub_of_le hA).symm) (Fin.castLE hA i) =
        finSumFinEquiv (Sum.inl i) := by
      ext
      simp [finSumFinEquiv]
    simp only [eFin, Equiv.trans_apply, h1, Equiv.symm_apply_apply]
  simp [hcast, eIn, eSub]

/-- **Exact Bridge from Link-Based `wilsonZ` on `rectLattice2D Nx Ny` to `wilson2DZ`:** -/
theorem wilson2D_linkZ_eq_wilson2DZ (β : ℝ) (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH) =
      wilson2DZ β (Nx * Ny) μH := by
  rw [wilsonZ_maximalTree_reduction β (rectLattice2D Nx Ny) μH
    (isCombTreeEdge Nx Ny) (combTree2D Nx Ny).toTreeGaugeFixing]
  let eNT := MeasurableEquiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)
  have hmp_nt : MeasurePreserving eNT
      (Measure.pi fun _ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e} => μH)
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (nonTreeEquivPlaq Nx Ny)
  have hmp_symm := hmp_nt.symm
  have hcont_boltz : Continuous (fun V : {e : Fin (rectLattice2D Nx Ny).E //
      ¬ isCombTreeEdge Nx Ny e} → SU2 =>
      wilsonBoltzmann β (rectLattice2D Nx Ny)
        (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V)) := by
    refine (continuous_wilsonBoltzmann β (rectLattice2D Nx Ny)).comp ?_
    rw [continuous_pi_iff]
    intro e
    by_cases h : isCombTreeEdge Nx Ny e
    · simp only [combineTreeNonTree, h, ↓reduceDIte]; exact continuous_const
    · simp only [combineTreeNonTree, h, ↓reduceDIte]
      exact continuous_apply (⟨e, h⟩ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e})
  conv_lhs => rw [← hmp_symm.map_eq]
  rw [integral_map hmp_symm.measurable.aemeasurable hcont_boltz.measurable.aestronglyMeasurable]
  have hrew1 :
      (fun U : Fin Nx × Fin Ny → SU2 =>
        wilsonBoltzmann β (rectLattice2D Nx Ny)
          (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U))) =
      fun U : Fin Nx × Fin Ny → SU2 =>
        ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (linkToPlaq2D Nx Ny U ij)) := by
    funext U
    have hcfg : combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U) =
        combFixedConfig Nx Ny U := by
      funext e
      by_cases h : isCombTreeEdge Nx Ny e
      · simp [combineTreeNonTree, combFixedConfig, h]
      · simp only [combineTreeNonTree, combFixedConfig, h, ↓reduceDIte]
        change (Equiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)).symm U ⟨e, h⟩ =
          U (nonTreeEquivPlaq Nx Ny ⟨e, h⟩)
        exact Equiv.piCongrLeft_symm_apply (fun _ => SU2) (nonTreeEquivPlaq Nx Ny) U ⟨e, h⟩
    rw [hcfg]
    unfold wilsonBoltzmann wilsonAction
    rw [Finset.mul_sum, Real.exp_sum]
    exact (Equiv.prod_comp (pIdx Nx Ny) (fun p =>
      Real.exp (β * halfTr (plaqHolonomy (rectLattice2D Nx Ny) (combFixedConfig Nx Ny U) p)))).symm.trans
      (Finset.prod_congr rfl fun ij _ => by rw [plaqHolonomy_combFixedConfig])
  rw [hrew1]
  have hmp_l2p := measurePreserving_linkToPlaq2D Nx Ny μH
  have hcont_prod : Continuous (fun V : Fin Nx × Fin Ny → SU2 =>
      ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (V ij))) :=
    continuous_finsetProd Finset.univ fun ij _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply ij)))
  have hstep2 :
      ∫ U : Fin Nx × Fin Ny → SU2,
        (∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (linkToPlaq2D Nx Ny U ij)))
        ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) =
      ∫ V : Fin Nx × Fin Ny → SU2,
        (∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (V ij)))
        ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) := by
    conv_rhs => rw [← hmp_l2p.map_eq]
    symm
    exact integral_map hmp_l2p.measurable.aemeasurable hcont_prod.measurable.aestronglyMeasurable
  rw [hstep2]
  let eP := MeasurableEquiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny)
  have hmp_p : MeasurePreserving eP
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (prodHaarMeasure (Nx * Ny) μH) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (pIdx Nx Ny)
  unfold wilson2DZ
  rw [← hmp_p.map_eq]
  have hcont_w : Continuous (wilson2DBoltzmann β (Nx * Ny)) :=
    continuous_finsetProd Finset.univ fun p _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply p)))
  rw [integral_map hmp_p.measurable.aemeasurable hcont_w.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  unfold wilson2DBoltzmann
  rw [← Equiv.prod_comp (pIdx Nx Ny) (fun p => Real.exp (β * halfTr (eP V p)))]
  refine Finset.prod_congr rfl fun ij _ => ?_
  have happly : eP V (pIdx Nx Ny ij) = V ij := by
    change Equiv.piCongrLeft (fun _ => SU2) (pIdx Nx Ny) V (pIdx Nx Ny ij) = V ij
    exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) (pIdx Nx Ny) V ij
  rw [happly]

/-- **Headline Theorem 1 (`wilson2D_linkZ_eq_pow`):**
    Exact partition function of the actual link-based 2D `SU(2)` Wilson measure on
    `rectLattice2D Nx Ny` (integrating over all horizontal and vertical links):
    `wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) = ((2 / π) * s3Moment β 0) ^ (Nx * Ny)`. -/
theorem wilson2D_linkZ_eq_pow (β : ℝ) (Nx Ny : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilsonZ β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH) =
      ((2 / Real.pi) * s3Moment β 0) ^ (Nx * Ny) := by
  rw [wilson2D_linkZ_eq_wilson2DZ β Nx Ny μH, wilson2DZ_eq_s3Moment_pow β (Nx * Ny) μH hLaw]

/-- **Exact Bridge from Link-Based `wilsonExpect` of `rectLoopHalfTr w h` to `wilson2DExpect`:**
    No plaquette independence is assumed; it is proved directly from maximal-tree comb gauge
    fixing and the Haar-measure-preserving link-to-plaquette bijection `linkToPlaq2D`. -/
theorem wilson2D_linkExpect_rectLoop_eq_wilson2DExpect
    (β : ℝ) (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] :
    wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH)
        (rectLoopHalfTr Nx Ny w h hw hh) =
      wilson2DExpect β (Nx * Ny) μH
        (fun W => halfTr (wilsonLoopProd (w * h) (Nat.mul_le_mul hw hh) W)) := by
  have hwh : w * h ≤ Nx * Ny := Nat.mul_le_mul hw hh
  unfold wilsonExpect wilson2DExpect
  rw [wilson2D_linkZ_eq_wilson2DZ β Nx Ny μH]
  congr 1
  -- Reduce link integral to non-tree links via combTree2D
  have hred := integral_prodHaar_eq_integral_nonTree (rectLattice2D Nx Ny) μH
    (isCombTreeEdge Nx Ny) (combTree2D Nx Ny).toTreeGaugeFixing
    (fun U => rectLoopHalfTr Nx Ny w h hw hh U * wilsonBoltzmann β (rectLattice2D Nx Ny) U)
    ((continuous_rectLoopHalfTr Nx Ny w h hw hh).mul
      (continuous_wilsonBoltzmann β (rectLattice2D Nx Ny)))
    (fun g U => by
      dsimp only
      rw [isGaugeInvariant_rectLoopHalfTr Nx Ny w h hw hh g U,
        wilsonBoltzmann_gauge_invariant β (rectLattice2D Nx Ny) g U])
  rw [hred]
  -- Reindex non-tree links to `Fin Nx × Fin Ny`
  let eNT := MeasurableEquiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)
  have hmp_symm : MeasurePreserving eNT.symm
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (Measure.pi fun _ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e} => μH) :=
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) (nonTreeEquivPlaq Nx Ny)).symm
  have hcont_nt : Continuous (fun V : {e : Fin (rectLattice2D Nx Ny).E //
      ¬ isCombTreeEdge Nx Ny e} → SU2 =>
      rectLoopHalfTr Nx Ny w h hw hh
          (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V) *
        wilsonBoltzmann β (rectLattice2D Nx Ny)
          (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V)) := by
    have hc : Continuous (fun V : {e : Fin (rectLattice2D Nx Ny).E //
        ¬ isCombTreeEdge Nx Ny e} → SU2 =>
        combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) V) := by
      rw [continuous_pi_iff]
      intro e
      by_cases h : isCombTreeEdge Nx Ny e
      · simp only [combineTreeNonTree, h, ↓reduceDIte]; exact continuous_const
      · simp only [combineTreeNonTree, h, ↓reduceDIte]
        exact continuous_apply (⟨e, h⟩ : {e : Fin (rectLattice2D Nx Ny).E // ¬ isCombTreeEdge Nx Ny e})
    exact ((continuous_rectLoopHalfTr Nx Ny w h hw hh).comp hc).mul
      ((continuous_wilsonBoltzmann β (rectLattice2D Nx Ny)).comp hc)
  conv_lhs => rw [← hmp_symm.map_eq]
  rw [integral_map hmp_symm.measurable.aemeasurable hcont_nt.measurable.aestronglyMeasurable]
  -- Extend `rectLoopCell` to a bijection `e : Fin (Nx * Ny) ≃ Fin Nx × Fin Ny`
  have hcard : Fintype.card (Fin Nx × Fin Ny) = Nx * Ny := by simp
  obtain ⟨eRect, heRect⟩ :=
    extendEmbeddingToEquiv hcard hwh (rectLoopCell Nx Ny w h hw hh)
  have hrew1 :
      (fun U : Fin Nx × Fin Ny → SU2 =>
        rectLoopHalfTr Nx Ny w h hw hh
            (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U)) *
          wilsonBoltzmann β (rectLattice2D Nx Ny)
            (combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U))) =
      fun U : Fin Nx × Fin Ny → SU2 =>
        halfTr (orderedProd (w * h) (fun t => linkToPlaq2D Nx Ny U (rectLoopCell Nx Ny w h hw hh t))) *
          ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (linkToPlaq2D Nx Ny U ij)) := by
    funext U
    have hcfg : combineTreeNonTree (isCombTreeEdge Nx Ny) (fun _ => 1) (eNT.symm U) =
        combFixedConfig Nx Ny U := by
      funext e
      by_cases h : isCombTreeEdge Nx Ny e
      · simp [combineTreeNonTree, combFixedConfig, h]
      · simp only [combineTreeNonTree, combFixedConfig, h, ↓reduceDIte]
        change (Equiv.piCongrLeft (fun _ => SU2) (nonTreeEquivPlaq Nx Ny)).symm U ⟨e, h⟩ =
          U (nonTreeEquivPlaq Nx Ny ⟨e, h⟩)
        exact Equiv.piCongrLeft_symm_apply (fun _ => SU2) (nonTreeEquivPlaq Nx Ny) U ⟨e, h⟩
    rw [hcfg]
    congr 1
    · unfold rectLoopHalfTr
      rw [rectLoopHolonomy_combFixedConfig, orderedProd_rectLoopCell]
    · unfold wilsonBoltzmann wilsonAction
      rw [Finset.mul_sum, Real.exp_sum]
      exact (Equiv.prod_comp (pIdx Nx Ny) (fun p =>
        Real.exp (β * halfTr (plaqHolonomy (rectLattice2D Nx Ny) (combFixedConfig Nx Ny U) p)))).symm.trans
        (Finset.prod_congr rfl fun ij _ => by rw [plaqHolonomy_combFixedConfig])
  rw [hrew1]
  -- Apply the Haar-measure-preserving change of variables `linkToPlaq2D`
  have hmp_l2p := measurePreserving_linkToPlaq2D Nx Ny μH
  have hcont_V : Continuous (fun V : Fin Nx × Fin Ny → SU2 =>
      halfTr (orderedProd (w * h) (fun t => V (rectLoopCell Nx Ny w h hw hh t))) *
        ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (V ij))) := by
    refine (continuous_halfTr.comp ((continuous_orderedProd (w * h)).comp
      (continuous_pi fun t => continuous_apply (rectLoopCell Nx Ny w h hw hh t)))).mul ?_
    exact continuous_finsetProd Finset.univ fun ij _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply ij)))
  have hstep2 :
      ∫ U : Fin Nx × Fin Ny → SU2,
        halfTr (orderedProd (w * h) (fun t => linkToPlaq2D Nx Ny U (rectLoopCell Nx Ny w h hw hh t))) *
          ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (linkToPlaq2D Nx Ny U ij))
        ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) =
      ∫ V : Fin Nx × Fin Ny → SU2,
        halfTr (orderedProd (w * h) (fun t => V (rectLoopCell Nx Ny w h hw hh t))) *
          ∏ ij : Fin Nx × Fin Ny, Real.exp (β * halfTr (V ij))
        ∂(Measure.pi fun _ : Fin Nx × Fin Ny => μH) := by
    conv_rhs => rw [← hmp_l2p.map_eq]
    symm
    exact integral_map hmp_l2p.measurable.aemeasurable hcont_V.measurable.aestronglyMeasurable
  rw [hstep2]
  -- Reindex `Fin Nx × Fin Ny` to `Fin (Nx * Ny)` via `eRect.symm`
  let eW := MeasurableEquiv.piCongrLeft (fun _ => SU2) eRect.symm
  have hmp_W : MeasurePreserving eW
      (Measure.pi fun _ : Fin Nx × Fin Ny => μH)
      (prodHaarMeasure (Nx * Ny) μH) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => μH) eRect.symm
  have hcont_W : Continuous (fun W : Fin (Nx * Ny) → SU2 =>
      halfTr (wilsonLoopProd (w * h) hwh W) * wilson2DBoltzmann β (Nx * Ny) W) := by
    refine (continuous_halfTr.comp ((continuous_orderedProd (w * h)).comp
      (continuous_pi fun t => continuous_apply (Fin.castLE hwh t)))).mul ?_
    unfold wilson2DBoltzmann
    exact continuous_finsetProd Finset.univ fun p _ =>
      Real.continuous_exp.comp (continuous_const.mul (continuous_halfTr.comp (continuous_apply p)))
  rw [← hmp_W.map_eq, integral_map hmp_W.measurable.aemeasurable hcont_W.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  congr 1
  · unfold wilsonLoopProd
    congr 2
    funext t
    have happly : eW V (Fin.castLE hwh t) = V (eRect (Fin.castLE hwh t)) := by
      have h1 : Fin.castLE hwh t = eRect.symm (eRect (Fin.castLE hwh t)) := by simp
      conv_lhs => rw [h1]
      change Equiv.piCongrLeft (fun _ => SU2) eRect.symm V (eRect.symm (eRect (Fin.castLE hwh t))) =
        V (eRect (Fin.castLE hwh t))
      exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) eRect.symm V (eRect (Fin.castLE hwh t))
    rw [happly, heRect t]
  · unfold wilson2DBoltzmann
    rw [← Equiv.prod_comp eRect.symm]
    refine Finset.prod_congr rfl fun ij _ => ?_
    have happly : eW V (eRect.symm ij) = V ij := by
      change Equiv.piCongrLeft (fun _ => SU2) eRect.symm V (eRect.symm ij) = V ij
      exact Equiv.piCongrLeft_apply_apply (fun _ => SU2) eRect.symm V ij
    rw [happly]

/-- **Headline Theorem 2 (`wilson2D_linkExpect_rectLoop_eq_s3Moment_ratio_pow`):**
    On the actual link-based 2D `SU(2)` Wilson measure (integrating over all horizontal and
    vertical links), the rectangular `w × h` Wilson loop expectation equals
    `(s3Moment β 1 / s3Moment β 0) ^ (w * h)` for all `β : ℝ`, `w ≤ Nx`, `h ≤ Ny`. -/
theorem wilson2D_linkExpect_rectLoop_eq_s3Moment_ratio_pow
    (β : ℝ) (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH)
        (rectLoopHalfTr Nx Ny w h hw hh) =
      (s3Moment β 1 / s3Moment β 0) ^ (w * h) := by
  rw [wilson2D_linkExpect_rectLoop_eq_wilson2DExpect β Nx Ny w h hw hh μH,
    wilson2DExpect_loop_eq_s3Moment_ratio_pow β (Nat.mul_le_mul hw hh) μH hLaw]

/-- **Headline Acceptance Test Theorem (`wilson2D_linkExpect_rectLoop_eq_area_law`):**
    On the actual link-based 2D `SU(2)` Wilson measure (integrating over all horizontal and
    vertical links with NO assumed plaquette independence), for all `β > 0`, `w ≤ Nx`,
    `h ≤ Ny`, the gauge-invariant rectangular Wilson loop of area `A = w * h` obeys the
    exact area law with strictly positive string tension `stringTension2D β > 0`:
    `wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure _ μH) (rectLoopHalfTr w h) = exp (-stringTension2D β * (w * h))`. -/
theorem wilson2D_linkExpect_rectLoop_eq_area_law
    {β : ℝ} (hβ : 0 < β) (Nx Ny w h : ℕ) (hw : w ≤ Nx) (hh : h ≤ Ny) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    wilsonExpect β (rectLattice2D Nx Ny) (prodHaarMeasure (rectLattice2D Nx Ny).E μH)
        (rectLoopHalfTr Nx Ny w h hw hh) =
      Real.exp (-stringTension2D β * ((w * h : ℕ) : ℝ)) := by
  rw [wilson2D_linkExpect_rectLoop_eq_wilson2DExpect β Nx Ny w h hw hh μH,
    wilson2DExpect_loop_area_law hβ (Nat.mul_le_mul hw hh) μH hLaw]

-- ============================================================================
-- Section 4: 2D Continuum Scaling Benchmark Validation
-- ============================================================================

/-- **Explicit Two-Sided Weak-Coupling Bounds on the Exact 2D `SU(2)` String Tension:**
    For ALL `β > 0`, combining `s3Mean_lt_rational_weak`, `s3Mean_ge_rational_weak`,
    and `Real.log_le_sub_one_of_pos`:
    `3 / (2 * β + 3) < stringTension2D β ≤ 4 / β`. -/
theorem stringTension2D_two_sided_bounds {β : ℝ} (hβ : 0 < β) :
    3 / (2 * β + 3) < stringTension2D β ∧ stringTension2D β ≤ 4 / β := by
  have hr_pos : 0 < s3Mean β := s3Mean_pos hβ
  have hst : stringTension2D β = -Real.log (s3Mean β) := rfl
  rw [hst]
  constructor
  · have hlog : Real.log (s3Mean β) ≤ s3Mean β - 1 := Real.log_le_sub_one_of_pos hr_pos
    have hlow : 3 / (2 * β + 3) < 1 - s3Mean β := one_sub_s3Mean_gt_rational_weak hβ
    linarith
  · have hge : β / (β + 4) ≤ s3Mean β := s3Mean_ge_rational_weak hβ.le
    have hβ4_pos : 0 < β + 4 := by linarith
    have hfrac_pos : 0 < β / (β + 4) := div_pos hβ hβ4_pos
    have hinv_le : (s3Mean β)⁻¹ ≤ (β / (β + 4))⁻¹ := inv_anti₀ hfrac_pos hge
    have hlog_inv : -Real.log (s3Mean β) ≤ (s3Mean β)⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    have hrew : (β / (β + 4))⁻¹ - 1 = 4 / β := by
      rw [inv_div]
      field_simp [ne_of_gt hβ]
      ring
    linarith

/-- **Headline Continuum Scaling Theorem (`wilson2D_continuum_string_tension_scaling`):**
    Along the 2D `SU(2)` continuum scaling trajectory `β(a) = c / a²` (`c > 0`, `a > 0`),
    the renormalized physical 2D string tension `σ_{2D}(c / a²) / a²` obeys the explicit
    strictly positive two-sided continuum scaling bounds for ALL `a > 0`:
    `3 / (2 * c + 3 * a²) < stringTension2D (c / a²) / a² ≤ 4 / c`
    (with the sharp asymptotic lower limit `3 / (2 * c)` as `a → 0`). -/
theorem wilson2D_continuum_string_tension_scaling {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    3 / (2 * c + 3 * a ^ 2) < stringTension2D (c / a ^ 2) / a ^ 2 ∧
      stringTension2D (c / a ^ 2) / a ^ 2 ≤ 4 / c := by
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hβ_pos : 0 < c / a ^ 2 := div_pos hc ha2_pos
  obtain ⟨hlow, hhigh⟩ := stringTension2D_two_sided_bounds hβ_pos
  constructor
  · have hdiv : (3 / (2 * (c / a ^ 2) + 3)) / a ^ 2 < stringTension2D (c / a ^ 2) / a ^ 2 :=
      div_lt_div_of_pos_right hlow ha2_pos
    have hrew : (3 / (2 * (c / a ^ 2) + 3)) / a ^ 2 = 3 / (2 * c + 3 * a ^ 2) := by
      have hden1 : 2 * c + 3 * a ^ 2 ≠ 0 := by positivity
      have hden2 : 2 * (c / a ^ 2) + 3 ≠ 0 := by positivity
      field_simp [ne_of_gt ha2_pos, hden1, hden2]
    rwa [hrew] at hdiv
  · have hdiv : stringTension2D (c / a ^ 2) / a ^ 2 ≤ (4 / (c / a ^ 2)) / a ^ 2 :=
      div_le_div_of_nonneg_right hhigh ha2_pos.le
    have hrew : (4 / (c / a ^ 2)) / a ^ 2 = 4 / c := by
      field_simp [ne_of_gt hc, ne_of_gt ha2_pos]
    rwa [hrew] at hdiv

/-- **Uniform `a`-Independent Continuum Scaling Window (all `0 < a` with `a² ≤ c`):**
    Establishes `0 < 3 / (5 * c) < σ_{2D}(c / a²) / a² ≤ 4 / c < ∞` uniformly for all
    small lattice spacings `a`, witnessing non-trivial continuum scaling (`0 < liminf`
    and `limsup < ∞`) of the exact 2D `SU(2)` benchmark. -/
theorem wilson2D_continuum_string_tension_uniform_pos
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (hsmall : a ^ 2 ≤ c) :
    3 / (5 * c) < stringTension2D (c / a ^ 2) / a ^ 2 ∧
      stringTension2D (c / a ^ 2) / a ^ 2 ≤ 4 / c := by
  obtain ⟨hlow, hhigh⟩ := wilson2D_continuum_string_tension_scaling hc ha
  have hmono : 3 / (5 * c) ≤ 3 / (2 * c + 3 * a ^ 2) := by
    have hden_pos : 0 < 2 * c + 3 * a ^ 2 := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
  exact ⟨lt_of_le_of_lt hmono hlow, hhigh⟩

end

end MathIR.YM.SU2Exact2DLinkToPlaquette

#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.combTree2D
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.plaqHolonomy_combFixedConfig
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.measurePreserving_colLinkToPlaq
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.measurePreserving_linkToPlaq2D
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.map_linkToPlaq2D_prodHaar
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.isGaugeInvariant_rectLoopHalfTr
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.rectLoopHolonomy_combFixedConfig
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_linkZ_eq_wilson2DZ
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_linkZ_eq_pow
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_linkExpect_rectLoop_eq_wilson2DExpect
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_linkExpect_rectLoop_eq_s3Moment_ratio_pow
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_linkExpect_rectLoop_eq_area_law
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.stringTension2D_two_sided_bounds
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_continuum_string_tension_scaling
#print axioms MathIR.YM.SU2Exact2DLinkToPlaquette.wilson2D_continuum_string_tension_uniform_pos
