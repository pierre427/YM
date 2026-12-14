/-
  MathIR/YM/SU24DHypercubeCoercivityAndCubicCancellationRGBridge.lean
  -------------------------------------------------------------------
  4D Unit Hypercube (`{0,1}⁴`, 16 vertices, 32 edges, 15-edge BFS/axial
  maximal spanning tree, 17 physical `SU(2)` links = 51 real Lie-algebra modes,
  24 plaquettes) Gauge-Fixed Quadratic Coercivity (`λ_min(Q) > 1/4`), Exact
  `SU(2)` BCH Even/Odd Parity Decomposition (Pure `O(g⁴)` Even Part),
  Non-Perturbative Multi-Variable Odd-Parity Cubic Cancellation on Reflection-
  Invariant Probability Measures (`E = Fin 17 → Fin 3 → ℝ ≅ ℝ⁵¹`), and Direct
  Plug-In to `BalabanSmallLargeFieldRGBridge`
  (`leanprover/lean4:v4.32.0`, targeted `Mathlib.<Submodule>` imports only,
  `scope: "exploratory_research"`, zero `sorry`, zero custom axioms, zero
  `native_decide`).

  Discharges three constructive breakthroughs upgrading the 1D small-field RG
  step (`SU2SmallFieldGaussianRGStepBridge`) to an actual 4D hypercube:
    1. **Exact 4D Unit Hypercube Gauge-Fixed Coercivity (`λ_min(Q) > 1/4`):**
       - Explicitly constructs the 4D unit hypercube `{0,1}⁴` (`Fin 16` vertices,
         `Fin 32` directed edges, 15-edge BFS maximal spanning tree from
         `(0,0,0,0)` characterized geometrically by `v < 2^μ`, `Fin 17` free
         physical links, and `Fin 24` oriented plaquettes).
       - Defines the `24 × 17` discrete curvature incidence matrix `B`
         (`F_p(A) = A₁ + A₂ - A₃ - A₄` with tree edges gauge-fixed to `0`).
       - Certifies by an exact rational `LDLᵀ` factorization of `Q - (1/4) I₁₇`
         (`Q = Bᵀ B`, all 17 pivots `D_k > 0`, checked purely in the Lean kernel
         via `decide`) that for every `A : Fin 17 → Fin 3 → ℝ`:
         `(1 / 4) * ∑ e : Fin 17, sqNorm3 (A e) ≤ ∑ p : Fin 24, sqNorm3 (plaqCurvature4D A p)`.
    2. **Exact `SU(2)` BCH Even/Odd Parity Decomposition (Eliminating `O(g³)`
       from the Even Part):**
       - For `U_k = expSU2 (g • A_k)` (`k = 1..4`) with `euclidNorm3 A_k ≤ M`,
         `g > 0`, `g * M ≤ 1/4`, splits `plaqDefect g A₁ A₂ A₃ A₄` into its
         exact even part `evenPlaqDefect` and strictly odd part `oddPlaqDefect`.
       - Exploits exact quaternion parity under `X ↦ -X` (`(p₁₂(-X))₀ = (p₁₂(X))₀`,
         `Im(p₁₂(-X)) = -s₁₂(X) + a₁₂(X)`) to cancel the `O(g³)` cross terms
         identically in `evenPlaqDefect`, proving:
         - `|evenPlaqDefect g A₁ A₂ A₃ A₄ - (g² / 2) * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄)| ≤ 12 * g⁴ * M⁴`
         - `oddPlaqDefect g (-A₁) (-A₂) (-A₃) (-A₄) = -oddPlaqDefect g A₁ A₂ A₃ A₄`
         - `|oddPlaqDefect g A₁ A₂ A₃ A₄| ≤ 4 * g³ * M³`.
    3. **Non-Perturbative Multi-Variable Odd-Parity Cubic Cancellation & 4D
       Hypercube RG Plug-In:**
       - Proves globally for all `u : ℝ` that `Real.cosh u ≤ Real.exp (u² / 2)`.
       - For ANY measurable space `E` with measurable involution `Neg.neg`, ANY
         reflection-invariant probability measure `γ` (`Measure.map Neg.neg γ = γ`),
         ANY odd bounded measurable `P₃` (`P₃ (-y) = -P₃ y`, `|P₃ y| ≤ B₃`), and
         ANY bounded measurable `P₄` (`|P₄ y| ≤ B₄`), proves by exact `y ↔ -y`
         symmetrization:
         - `0 ≤ Real.log (∫ y, Real.exp (-P₃ y) ∂γ) ≤ B₃² / 2`
         - `|-Real.log (∫ y, Real.exp (-P₃ y - P₄ y) ∂γ)| ≤ B₄ + B₃² / 2`.
       - Instantiates on the 51-dimensional 4D hypercube configuration space
         `Config4D := Fin 17 → Fin 3 → ℝ`, combining all 24 plaquettes and all
         17 exact `SU(2)` Haar Jacobians: the cubic `O(g³)` interaction contributes
         only `(1/2) * (96 g³ M³)² = 4608 g⁶ M⁶ ≤ 288 g⁴ M⁴` (for `g M ≤ 1/4`),
         yielding a pure `O(g⁴)` effective-action shift `≤ 579 * M⁴ * g⁴`.
       - Plugs `C_4D := 579 * M⁴` directly into `BalabanSmallLargeFieldRG.summable_balabanErr`
         and `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival` (`N = 2`).

  `what_it_does_not_establish`:
  - Establishes gauge-fixed coercivity on the single 4D unit hypercube `{0,1}⁴`,
    exact `SU(2)` single-plaquette BCH even/odd decomposition, abstract
    non-perturbative odd-parity cubic cancellation on reflection-invariant
    probability measures (instantiated on `Config4D ≅ ℝ⁵¹` with bounded small-field
    perturbations), and direct summability/mass-gap survival plug-in.
  - Does NOT construct the infinite-volume 4D multi-block Balaban RG map,
    nonlocal block-spin Green-function decay across many hypercubes, large-field
    polymer cluster expansions, or the 4D continuum `SU(2)` Yang–Mills mass gap.
  - Does NOT verify `src/mlx2/` inference runtime code (`scope: "mlx2_runtime"` is separate).
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2SmallFieldGaussianRGStepBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option maxHeartbeats 800000

open scoped BigOperators
open MeasureTheory Set Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2SmallFieldGaussianRGStep
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.SU24DHypercubeCoercivityAndCubicCancellationRG

-- ============================================================================
-- Section 1: Exact 4D Unit Hypercube {0,1}⁴, BFS Spanning Tree, and
--            Gauge-Fixed Quadratic Coercivity (λ_min(Q) > 1/4)
-- ============================================================================

/-- Configuration space of the 17 physical gauge-fixed `SU(2)` links on the
    4D unit hypercube `{0,1}⁴` (`17 × 3 = 51` real Lie-algebra modes). -/
abbrev Config4D := Fin 17 → Fin 3 → ℝ

/-- Bit `μ ∈ {0,1,2,3}` of a 4D hypercube vertex `v : Fin 16`. -/
def vertexBit (v : Fin 16) (μ : Fin 4) : Nat :=
  (v.val / 2 ^ μ.val) % 2

/-- Directed edges of the 4D unit hypercube `{0,1}⁴`: 32 pairs `(v, μ)` with
    `vertexBit v μ = 0`, representing the edge `v → v + e_μ`. -/
def hypercubeEdgeList : List (Fin 16 × Fin 4) :=
  (List.finRange 16).flatMap fun v =>
    ((List.finRange 4).filter fun μ => vertexBit v μ == 0).map fun μ => (v, μ)

/-- The 4D unit hypercube `{0,1}⁴` has exactly 32 directed edges. -/
theorem hypercubeEdgeList_length : hypercubeEdgeList.length = 32 := by decide

/-- Geometric characterization of the BFS maximal spanning tree rooted at
    `(0,0,0,0)` on `{0,1}⁴`: an edge `(v, μ)` belongs to the tree iff `v < 2^μ`
    (equivalently, all coordinates above `μ` vanish). -/
def isTreeEdgePair (e : Fin 16 × Fin 4) : Bool :=
  e.1.val < 2 ^ e.2.val

/-- The 15 BFS maximal spanning tree edges on `{0,1}⁴`. -/
def treeEdgeList : List (Fin 16 × Fin 4) :=
  hypercubeEdgeList.filter isTreeEdgePair

/-- The 17 free physical links (non-tree edges) on `{0,1}⁴`. -/
def freeEdgeList : List (Fin 16 × Fin 4) :=
  hypercubeEdgeList.filter (fun e => !isTreeEdgePair e)

theorem treeEdgeList_length : treeEdgeList.length = 15 := by decide
theorem freeEdgeList_length : freeEdgeList.length = 17 := by decide

/-- Every nonzero vertex `w ∈ {0,1}⁴ \ {0}` has a unique parent in the BFS tree,
    obtained by clearing its most significant bit, so `treeEdgeList` is a genuine
    15-edge spanning tree on all 16 vertices. -/
theorem bfsTree_unique_incoming_edge :
    ∀ w : Fin 16, w.val ≠ 0 →
      (treeEdgeList.filter fun e => e.1.val + 2 ^ e.2.val == w.val).length = 1 := by
  decide

/-- The 24 oriented plaquettes `(v, μ, ν)` (`μ < ν`, `v_μ = v_ν = 0`) of `{0,1}⁴`. -/
def hypercubePlaqList : List (Fin 16 × Fin 4 × Fin 4) :=
  (List.finRange 16).flatMap fun v =>
    (List.finRange 4).flatMap fun μ =>
      ((List.finRange 4).filter fun ν =>
        μ.val < ν.val && vertexBit v μ == 0 && vertexBit v ν == 0).map fun ν => (v, μ, ν)

theorem hypercubePlaqList_length : hypercubePlaqList.length = 24 := by decide

/-- Lookup the free physical link index `Option (Fin 17)` of a directed edge `(v, μ)`:
    returns `none` for BFS tree edges (gauge-fixed to `A_e = 0`, `U_e = 1`) and
    `some idx` for free physical links. -/
def freeEdgeIdxOfPair (e : Fin 16 × Fin 4) : Option (Fin 17) :=
  match freeEdgeList.idxOf? e with
  | none => none
  | some k => if hk : k < 17 then some ⟨k, hk⟩ else none

/-- The 4 oriented boundary links `(e₁, e₂, e₃, e₄)` of plaquette `p : Fin 24`,
    corresponding to `v → v+e_μ → v+e_μ+e_ν ← v+e_ν ← v`, mapped to `Option (Fin 17)`
    under the BFS maximal-tree gauge fixing. -/
def plaqBoundaryLinks (p : Fin 24) :
    Option (Fin 17) × Option (Fin 17) × Option (Fin 17) × Option (Fin 17) :=
  let (v, μ, ν) := hypercubePlaqList.get (p.cast hypercubePlaqList_length.symm)
  let vμ : Fin 16 := ⟨(v.val + 2 ^ μ.val) % 16, Nat.mod_lt _ (by decide)⟩
  let vν : Fin 16 := ⟨(v.val + 2 ^ ν.val) % 16, Nat.mod_lt _ (by decide)⟩
  (freeEdgeIdxOfPair (v, μ),
   freeEdgeIdxOfPair (vμ, ν),
   freeEdgeIdxOfPair (vν, μ),
   freeEdgeIdxOfPair (v, ν))

/-- Evaluate a gauge-fixed Lie-algebra link (`none ↦ 0`, `some e ↦ A e`). -/
def evalOptLink (A : Config4D) : Option (Fin 17) → Fin 3 → ℝ
  | none => 0
  | some e => A e

/-- Evaluate a scalar link component (`none ↦ 0`, `some e ↦ x e`). -/
def evalOptScalar (x : Fin 17 → ℝ) : Option (Fin 17) → ℝ
  | none => 0
  | some e => x e

/-- Discrete lattice curvature `F_p(A) = A₁ + A₂ - A₃ - A₄ ∈ su(2) ≅ ℝ³` of
    plaquette `p : Fin 24` on the gauge-fixed 4D unit hypercube. -/
def plaqCurvature4D (A : Config4D) (p : Fin 24) : Fin 3 → ℝ :=
  let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
  latticeCurvature (evalOptLink A l₁) (evalOptLink A l₂) (evalOptLink A l₃) (evalOptLink A l₄)

/-- The `24 × 17` rational discrete curvature incidence matrix `B` of the
    gauge-fixed 4D unit hypercube `{0,1}⁴`. -/
def B_mat (p : Fin 24) (e : Fin 17) : ℚ :=
  let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
  (if l₁ = some e then 1 else 0) + (if l₂ = some e then 1 else 0) -
  (if l₃ = some e then 1 else 0) - (if l₄ = some e then 1 else 0)

/-- Exact rational pivots `D_k > 0` (`k = 0..16`) of the `LDLᵀ` Cholesky
    factorization `Bᵀ B - (1/4) I₁₇ = L D Lᵀ`. -/
def D_vec (k : Fin 17) : ℚ :=
  match k.val with
  | 0 => mkRat 11 4
  | 1 => mkRat 11 4
  | 2 => mkRat 105 44
  | 3 => mkRat 133 60
  | 4 => mkRat 1467 836
  | 5 => mkRat 11 4
  | 6 => mkRat 105 44
  | 7 => mkRat 45 28
  | 8 => mkRat 133 60
  | 9 => mkRat 209 140
  | 10 => mkRat 187243 111492
  | 11 => mkRat 8870063 6805876
  | 12 => mkRat 44098245 35480252
  | 13 => mkRat 43974437 27438908
  | 14 => mkRat 3782050453 6156421180
  | 15 => mkRat 7924947271 15128201812
  | 16 => mkRat 16505609 598109228
  | _ => 0

/-- Exact rational unit lower-triangular factor `L` (`17 × 17`, 86 nonzero entries)
    of the `LDLᵀ` Cholesky factorization `Bᵀ B - (1/4) I₁₇ = L D Lᵀ`. -/
def L_mat (i j : Fin 17) : ℚ :=
  match i.val, j.val with
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 1 => mkRat (-4) 11
  | 2, 2 => 1
  | 3, 1 => mkRat 4 11
  | 3, 2 => mkRat (-4) 15
  | 3, 3 => 1
  | 4, 0 => mkRat (-4) 11
  | 4, 1 => mkRat (-4) 11
  | 4, 2 => mkRat 4 15
  | 4, 3 => mkRat (-4) 19
  | 4, 4 => 1
  | 5, 5 => 1
  | 6, 5 => mkRat (-4) 11
  | 6, 6 => 1
  | 7, 5 => mkRat (-4) 11
  | 7, 6 => mkRat (-4) 7
  | 7, 7 => 1
  | 8, 5 => mkRat 4 11
  | 8, 6 => mkRat (-4) 15
  | 8, 8 => 1
  | 9, 5 => mkRat 4 11
  | 9, 6 => mkRat 16 105
  | 9, 7 => mkRat (-4) 15
  | 9, 8 => mkRat (-4) 7
  | 9, 9 => 1
  | 10, 0 => mkRat (-4) 11
  | 10, 4 => mkRat (-304) 1467
  | 10, 5 => mkRat (-4) 11
  | 10, 6 => mkRat 4 15
  | 10, 8 => mkRat (-4) 19
  | 10, 10 => 1
  | 11, 6 => mkRat 44 105
  | 11, 7 => mkRat (-4) 15
  | 11, 8 => mkRat 16 133
  | 11, 9 => mkRat (-16) 209
  | 11, 10 => mkRat (-5868) 8141
  | 11, 11 => 1
  | 12, 8 => mkRat 60 133
  | 12, 9 => mkRat (-60) 209
  | 12, 10 => mkRat 5868 8141
  | 12, 11 => mkRat (-1909508) 8870063
  | 12, 12 => 1
  | 13, 1 => mkRat (-4) 11
  | 13, 2 => mkRat (-16) 105
  | 13, 3 => mkRat 16 133
  | 13, 4 => mkRat (-176) 1467
  | 13, 5 => mkRat (-4) 11
  | 13, 6 => mkRat (-16) 105
  | 13, 7 => mkRat 4 15
  | 13, 8 => mkRat 16 133
  | 13, 9 => mkRat (-4) 19
  | 13, 10 => mkRat (-176) 1163
  | 13, 11 => mkRat 186032 8870063
  | 13, 12 => mkRat (-16912) 979961
  | 13, 13 => 1
  | 14, 2 => mkRat (-44) 105
  | 14, 3 => mkRat (-16) 133
  | 14, 4 => mkRat 176 1467
  | 14, 6 => mkRat (-44) 105
  | 14, 7 => mkRat 4 15
  | 14, 8 => mkRat (-16) 133
  | 14, 9 => mkRat 16 209
  | 14, 10 => mkRat 176 1163
  | 14, 11 => mkRat (-1651412) 8870063
  | 14, 12 => mkRat (-973552) 14699415
  | 14, 13 => mkRat (-34667404) 43974437
  | 14, 14 => 1
  | 15, 3 => mkRat (-60) 133
  | 15, 4 => mkRat (-176) 1467
  | 15, 8 => mkRat (-60) 133
  | 15, 9 => mkRat 60 209
  | 15, 10 => mkRat (-176) 1163
  | 15, 11 => mkRat (-204736) 8870063
  | 15, 12 => mkRat (-2946292) 14699415
  | 15, 13 => mkRat 34667404 43974437
  | 15, 14 => mkRat (-1451405292) 3782050453
  | 15, 15 => 1
  | 16, 4 => mkRat (-836) 1467
  | 16, 10 => mkRat (-836) 1163
  | 16, 11 => mkRat 883652 8870063
  | 16, 12 => mkRat (-80332) 979961
  | 16, 13 => mkRat (-35866684) 43974437
  | 16, 14 => mkRat 1782877180 3782050453
  | 16, 15 => mkRat (-50939348) 149527307
  | 16, 16 => 1
  | _, _ => 0

/-- All 17 `LDLᵀ` pivots of `Bᵀ B - (1/4) I₁₇` are strictly positive. -/
theorem D_vec_pos : ∀ k : Fin 17, (0 : ℚ) < D_vec k := by decide

/-- Exact rational matrix identity `Bᵀ B - (1/4) I₁₇ = L D Lᵀ` in computable
    list-sum form, kernel-verified across all `17 × 17 = 289` matrix entries. -/
private theorem ldlt_identity_rat_list :
    ∀ i j : Fin 17,
      ((List.finRange 24).map fun p => B_mat p i * B_mat p j).sum -
        (if i = j then mkRat 1 4 else 0) =
      ((List.finRange 17).map fun k => D_vec k * L_mat i k * L_mat j k).sum := by
  decide +kernel

/-- Exact rational matrix identity `Bᵀ B - (1/4) I₁₇ = L D Lᵀ`, kernel-verified
    across all `17 × 17 = 289` matrix entries. -/
theorem ldlt_identity_rat :
    ∀ i j : Fin 17,
      (∑ p : Fin 24, B_mat p i * B_mat p j) - (if i = j then mkRat 1 4 else 0) =
        ∑ k : Fin 17, D_vec k * L_mat i k * L_mat j k := by
  intro i j
  simpa [Fin.sum_univ_def] using ldlt_identity_rat_list i j

private lemma sum_ite_opt_eq (o : Option (Fin 17)) (x : Fin 17 → ℝ) :
    ∑ e : Fin 17, (if o = some e then (1 : ℝ) else 0) * x e = evalOptScalar x o := by
  cases o with
  | none => simp [evalOptScalar]
  | some idx =>
    simp only [Option.some.injEq, evalOptScalar]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro b _ hb
      have hne : idx ≠ b := hb.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ idx) h

private lemma sum_B_mat_mul_eq (p : Fin 24) (x : Fin 17 → ℝ) :
    ∑ e : Fin 17, (B_mat p e : ℝ) * x e =
      evalOptScalar x (plaqBoundaryLinks p).1 +
      evalOptScalar x (plaqBoundaryLinks p).2.1 -
      evalOptScalar x (plaqBoundaryLinks p).2.2.1 -
      evalOptScalar x (plaqBoundaryLinks p).2.2.2 := by
  unfold B_mat
  rcases h : plaqBoundaryLinks p with ⟨l₁, l₂, l₃, l₄⟩
  simp only [Rat.cast_sub, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero,
    sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_opt_eq]

/-- **Exact Scalar Sum-of-Squares Coercivity Identity on the 4D Unit Hypercube:**
    For every `x : Fin 17 → ℝ`,
    `∑_p (B x)_p² - (1/4) ∑_e x_e² = ∑_k D_k (Lᵀ x)_k² ≥ 0`. -/
theorem hypercube4D_scalar_coercivity_sos (x : Fin 17 → ℝ) :
    (∑ p : Fin 24, (∑ e : Fin 17, (B_mat p e : ℝ) * x e) ^ 2) -
      (1 / 4 : ℝ) * ∑ e : Fin 17, x e ^ 2 =
    ∑ k : Fin 17, (D_vec k : ℝ) * (∑ i : Fin 17, (L_mat i k : ℝ) * x i) ^ 2 := by
  have h1 :
      ∑ p : Fin 24, (∑ e : Fin 17, (B_mat p e : ℝ) * x e) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (∑ p : Fin 24, (B_mat p i : ℝ) * (B_mat p j : ℝ)) * (x i * x j) := by
    calc ∑ p : Fin 24, (∑ e : Fin 17, (B_mat p e : ℝ) * x e) ^ 2
        = ∑ p : Fin 24, ∑ i : Fin 17, ∑ j : Fin 17,
            ((B_mat p i : ℝ) * (B_mat p j : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 17, ∑ p : Fin 24, ∑ j : Fin 17,
            ((B_mat p i : ℝ) * (B_mat p j : ℝ)) * (x i * x j) := Finset.sum_comm
      _ = ∑ i : Fin 17, ∑ j : Fin 17, ∑ p : Fin 24,
            ((B_mat p i : ℝ) * (B_mat p j : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin 17, ∑ j : Fin 17,
            (∑ p : Fin 24, (B_mat p i : ℝ) * (B_mat p j : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  have h2 :
      (1 / 4 : ℝ) * ∑ e : Fin 17, x e ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (if i = j then (1 / 4 : ℝ) else 0) * (x i * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj
      have hne : i ≠ j := hj.symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h3 :
      ∑ k : Fin 17, (D_vec k : ℝ) * (∑ i : Fin 17, (L_mat i k : ℝ) * x i) ^ 2 =
        ∑ i : Fin 17, ∑ j : Fin 17,
          (∑ k : Fin 17, (D_vec k : ℝ) * (L_mat i k : ℝ) * (L_mat j k : ℝ)) * (x i * x j) := by
    calc ∑ k : Fin 17, (D_vec k : ℝ) * (∑ i : Fin 17, (L_mat i k : ℝ) * x i) ^ 2
        = ∑ k : Fin 17, ∑ i : Fin 17, ∑ j : Fin 17,
            ((D_vec k : ℝ) * (L_mat i k : ℝ) * (L_mat j k : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 17, ∑ k : Fin 17, ∑ j : Fin 17,
            ((D_vec k : ℝ) * (L_mat i k : ℝ) * (L_mat j k : ℝ)) * (x i * x j) := Finset.sum_comm
      _ = ∑ i : Fin 17, ∑ j : Fin 17, ∑ k : Fin 17,
            ((D_vec k : ℝ) * (L_mat i k : ℝ) * (L_mat j k : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin 17, ∑ j : Fin 17,
            (∑ k : Fin 17, (D_vec k : ℝ) * (L_mat i k : ℝ) * (L_mat j k : ℝ)) * (x i * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
  rw [h1, h2, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul]
  congr 1
  have hrat := congrArg (fun q : ℚ => (q : ℝ)) (ldlt_identity_rat i j)
  simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_zero] at hrat
  have hmk : ((mkRat 1 4 : ℚ) : ℝ) = 1 / 4 := by norm_num [mkRat]
  rw [hmk] at hrat
  exact hrat

theorem hypercube4D_scalar_coercivity (x : Fin 17 → ℝ) :
    (1 / 4 : ℝ) * ∑ e : Fin 17, x e ^ 2 ≤
      ∑ p : Fin 24, (∑ e : Fin 17, (B_mat p e : ℝ) * x e) ^ 2 := by
  have hnonneg :
      0 ≤ ∑ k : Fin 17, (D_vec k : ℝ) * (∑ i : Fin 17, (L_mat i k : ℝ) * x i) ^ 2 := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hDk : (0 : ℝ) < (D_vec k : ℝ) := by exact_mod_cast D_vec_pos k
    exact mul_nonneg (le_of_lt hDk) (sq_nonneg _)
  linarith [hypercube4D_scalar_coercivity_sos x]

/-- **Theorem 1 (Exact 4D Unit Hypercube Gauge-Fixed Coercivity, `λ_min(Q) > 1/4`):**
    On the 4D unit hypercube `{0,1}⁴` with BFS maximal-tree gauge fixing (15 tree edges
    set to `0`, 17 physical `SU(2)` links = 51 real modes, 24 plaquettes):
    `∑_{p : Fin 24} ‖F_p(A)‖² ≥ (1/4) ∑_{e : Fin 17} ‖A_e‖²` for every `A : Config4D`. -/
theorem hypercube4D_gauge_fixed_coercivity (A : Config4D) :
    (1 / 4 : ℝ) * ∑ e : Fin 17, sqNorm3 (A e) ≤
      ∑ p : Fin 24, sqNorm3 (plaqCurvature4D A p) := by
  have hcomp : ∀ c : Fin 3,
      (1 / 4 : ℝ) * ∑ e : Fin 17, (A e c) ^ 2 ≤
        ∑ p : Fin 24, (plaqCurvature4D A p c) ^ 2 := by
    intro c
    have hrew : ∀ p : Fin 24,
        plaqCurvature4D A p c = ∑ e : Fin 17, (B_mat p e : ℝ) * A e c := by
      intro p
      rw [sum_B_mat_mul_eq]
      unfold plaqCurvature4D latticeCurvature
      rcases plaqBoundaryLinks p with ⟨l₁, l₂, l₃, l₄⟩
      have heval : ∀ o : Option (Fin 17), evalOptLink A o c = evalOptScalar (fun e => A e c) o := by
        intro o; cases o <;> rfl
      simp only [Pi.sub_apply, Pi.add_apply, heval]
    simp_rw [hrew]
    exact hypercube4D_scalar_coercivity (fun e => A e c)
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  have hlhs :
      ∑ e : Fin 17, sqNorm3 (A e) =
        (∑ e : Fin 17, A e 0 ^ 2) + (∑ e : Fin 17, A e 1 ^ 2) + (∑ e : Fin 17, A e 2 ^ 2) := by
    simp only [sqNorm3, Finset.sum_add_distrib]
  have hrhs :
      ∑ p : Fin 24, sqNorm3 (plaqCurvature4D A p) =
        (∑ p : Fin 24, plaqCurvature4D A p 0 ^ 2) +
        (∑ p : Fin 24, plaqCurvature4D A p 1 ^ 2) +
        (∑ p : Fin 24, plaqCurvature4D A p 2 ^ 2) := by
    simp only [sqNorm3, Finset.sum_add_distrib]
  rw [hlhs, hrhs]
  linarith

/-- Quadratic small-field Gaussian action on the gauge-fixed 4D unit hypercube:
    `S_quad(g, A) = (g² / 2) ∑_{p : Fin 24} ‖F_p(A)‖²`. -/
noncomputable def hypercubeQuadAction (g : ℝ) (A : Config4D) : ℝ :=
  (g ^ 2 / 2) * ∑ p : Fin 24, sqNorm3 (plaqCurvature4D A p)

/-- Immediate quadratic action coercivity on `{0,1}⁴`:
    `hypercubeQuadAction g A ≥ (g² / 8) ∑_{e : Fin 17} ‖A_e‖²`. -/
theorem hypercube4D_quad_action_coercivity (g : ℝ) (A : Config4D) :
    (g ^ 2 / 8) * ∑ e : Fin 17, sqNorm3 (A e) ≤ hypercubeQuadAction g A := by
  unfold hypercubeQuadAction
  have h := hypercube4D_gauge_fixed_coercivity A
  have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ g ^ 2 / 2)
  linarith

-- ============================================================================
-- Section 2: Exact SU(2) BCH Even/Odd Parity Decomposition
--            (Eliminating O(g³) from the Even Part)
-- ============================================================================

/-- Single-plaquette `SU(2)` Wilson defect in exponential coordinates:
    `plaqDefect g A₁ A₂ A₃ A₄ = 1 - halfReTr (U₁ * U₂ * U₃⁻¹ * U₄⁻¹)`
    where `U_k = expSU2 (g • A_k)`. -/
noncomputable def plaqDefect (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : ℝ :=
  1 - halfReTr (expSU2 (g • A₁) * expSU2 (g • A₂) *
    (expSU2 (g • A₃))⁻¹ * (expSU2 (g • A₄))⁻¹)

/-- Exact even part of the single-plaquette `SU(2)` Wilson defect under `A ↦ -A`. -/
noncomputable def evenPlaqDefect (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : ℝ :=
  (plaqDefect g A₁ A₂ A₃ A₄ + plaqDefect g (-A₁) (-A₂) (-A₃) (-A₄)) / 2

/-- Exact odd part of the single-plaquette `SU(2)` Wilson defect under `A ↦ -A`. -/
noncomputable def oddPlaqDefect (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) : ℝ :=
  (plaqDefect g A₁ A₂ A₃ A₄ - plaqDefect g (-A₁) (-A₂) (-A₃) (-A₄)) / 2

theorem plaqDefect_eq_even_add_odd (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    plaqDefect g A₁ A₂ A₃ A₄ =
      evenPlaqDefect g A₁ A₂ A₃ A₄ + oddPlaqDefect g A₁ A₂ A₃ A₄ := by
  unfold evenPlaqDefect oddPlaqDefect
  ring

theorem evenPlaqDefect_neg (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    evenPlaqDefect g (-A₁) (-A₂) (-A₃) (-A₄) = evenPlaqDefect g A₁ A₂ A₃ A₄ := by
  unfold evenPlaqDefect
  simp only [neg_neg]
  ring

theorem oddPlaqDefect_neg (g : ℝ) (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) :
    oddPlaqDefect g (-A₁) (-A₂) (-A₃) (-A₄) = -oddPlaqDefect g A₁ A₂ A₃ A₄ := by
  unfold oddPlaqDefect
  simp only [neg_neg]
  ring

/-- Helper: exact parity of `expQuat (-X)`. -/
private lemma expQuat_neg_coord0 (X : Fin 3 → ℝ) :
    (expQuat (-X)).1 0 = (expQuat X).1 0 := by
  simp [expQuat, euclidNorm3_neg]

private lemma expQuat_neg_imag (X : Fin 3 → ℝ) :
    quatImag (expQuat (-X)) = -quatImag (expQuat X) := by
  funext i
  fin_cases i <;> simp [expQuat, quatImag, euclidNorm3_neg]

private lemma dot3_neg_left (u v : Fin 3 → ℝ) : dot3 (-u) v = -dot3 u v := by
  simp only [dot3, Pi.neg_apply]; ring

private lemma dot3_neg_right (u v : Fin 3 → ℝ) : dot3 u (-v) = -dot3 u v := by
  simp only [dot3, Pi.neg_apply]; ring

private lemma cross3_neg_neg (u v : Fin 3 → ℝ) : cross3 (-u) (-v) = cross3 u v := by
  funext i
  fin_cases i <;> simp [cross3]

private lemma quatMul_expQuat_neg_coord0 (X Y : Fin 3 → ℝ) :
    (quatMul (expQuat (-X)) (expQuat (-Y))).1 0 = (quatMul (expQuat X) (expQuat Y)).1 0 := by
  rw [quatMul_coord0, quatMul_coord0, expQuat_neg_coord0, expQuat_neg_coord0,
    expQuat_neg_imag, expQuat_neg_imag, dot3_neg_left, dot3_neg_right, neg_neg]

private lemma quatMul_expQuat_neg_imag (X Y : Fin 3 → ℝ) :
    quatImag (quatMul (expQuat (-X)) (expQuat (-Y))) =
      -((expQuat X).1 0 • quatImag (expQuat Y) + (expQuat Y).1 0 • quatImag (expQuat X)) +
      cross3 (quatImag (expQuat X)) (quatImag (expQuat Y)) := by
  rw [quatMul_imag, expQuat_neg_coord0, expQuat_neg_coord0,
    expQuat_neg_imag, expQuat_neg_imag, cross3_neg_neg]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Small-field bounds on the symmetric (odd-in-`X`) and antisymmetric (even-in-`X`)
    parts of `Im(expQuat X * expQuat Y)`. -/
private lemma expQuat_mul_parity_bounds {X Y : Fin 3 → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hX : euclidNorm3 X ≤ δ) (hY : euclidNorm3 Y ≤ δ) :
    let cX := (expQuat X).1 0
    let cY := (expQuat Y).1 0
    let vX := quatImag (expQuat X)
    let vY := quatImag (expQuat Y)
    let s := cX • vY + cY • vX
    let a := cross3 vX vY
    euclidNorm3 (s - (X + Y)) ≤ (4 / 3) * δ ^ 3 ∧
    euclidNorm3 s ≤ 2 * δ ∧
    euclidNorm3 a ≤ δ ^ 2 := by
  intro cX cY vX vY s a
  have hrX_nn : 0 ≤ euclidNorm3 X := euclidNorm3_nonneg X
  have hrY_nn : 0 ≤ euclidNorm3 Y := euclidNorm3_nonneg Y
  have hsqX_le : sqNorm3 X ≤ δ ^ 2 := by rw [← euclidNorm3_sq]; nlinarith
  have hsqY_le : sqNorm3 Y ≤ δ ^ 2 := by rw [← euclidNorm3_sq]; nlinarith
  have hcX_abs : |cX| ≤ 1 := abs_coord0_le_one (expQuat X)
  have hcY_abs : |cY| ≤ 1 := abs_coord0_le_one (expQuat Y)
  have hcX_sub1 : |cX - 1| ≤ δ ^ 2 / 2 := by
    have h1 := one_sub_cos_le_half_sq (euclidNorm3 X)
    have h2 : 0 ≤ 1 - Real.cos (euclidNorm3 X) := by linarith [Real.cos_le_one (euclidNorm3 X)]
    rw [euclidNorm3_sq] at h1
    have heq : |cX - 1| = 1 - Real.cos (euclidNorm3 X) := by
      rw [← abs_neg, show -(cX - 1) = 1 - Real.cos (euclidNorm3 X) by simp [cX, expQuat]]
      exact abs_of_nonneg h2
    rw [heq]; linarith
  have hcY_sub1 : |cY - 1| ≤ δ ^ 2 / 2 := by
    have h1 := one_sub_cos_le_half_sq (euclidNorm3 Y)
    have h2 : 0 ≤ 1 - Real.cos (euclidNorm3 Y) := by linarith [Real.cos_le_one (euclidNorm3 Y)]
    rw [euclidNorm3_sq] at h1
    have heq : |cY - 1| = 1 - Real.cos (euclidNorm3 Y) := by
      rw [← abs_neg, show -(cY - 1) = 1 - Real.cos (euclidNorm3 Y) by simp [cY, expQuat]]
      exact abs_of_nonneg h2
    rw [heq]; linarith
  have hvX_norm : euclidNorm3 vX ≤ δ := by
    have h1 : euclidNorm3 vX = |Real.sin (euclidNorm3 X)| := by
      change euclidNorm3 (quatImag (expQuat X)) = _
      rw [expQuat_imag, euclidNorm3_smul]
      calc |sinc (euclidNorm3 X)| * euclidNorm3 X
          = |sinc (euclidNorm3 X)| * |euclidNorm3 X| := by rw [abs_of_nonneg hrX_nn]
        _ = |sinc (euclidNorm3 X) * euclidNorm3 X| := (abs_mul _ _).symm
        _ = |Real.sin (euclidNorm3 X)| := by rw [sinc_mul_self]
    rw [h1]
    have hsin : |Real.sin (euclidNorm3 X)| ≤ euclidNorm3 X := by
      have := Real.abs_sin_le_abs (x := euclidNorm3 X)
      rwa [abs_of_nonneg hrX_nn] at this
    linarith
  have hvY_norm : euclidNorm3 vY ≤ δ := by
    have h1 : euclidNorm3 vY = |Real.sin (euclidNorm3 Y)| := by
      change euclidNorm3 (quatImag (expQuat Y)) = _
      rw [expQuat_imag, euclidNorm3_smul]
      calc |sinc (euclidNorm3 Y)| * euclidNorm3 Y
          = |sinc (euclidNorm3 Y)| * |euclidNorm3 Y| := by rw [abs_of_nonneg hrY_nn]
        _ = |sinc (euclidNorm3 Y) * euclidNorm3 Y| := (abs_mul _ _).symm
        _ = |Real.sin (euclidNorm3 Y)| := by rw [sinc_mul_self]
    rw [h1]
    have hsin : |Real.sin (euclidNorm3 Y)| ≤ euclidNorm3 Y := by
      have := Real.abs_sin_le_abs (x := euclidNorm3 Y)
      rwa [abs_of_nonneg hrY_nn] at this
    linarith
  have hvX_diff : euclidNorm3 (vX - X) ≤ δ ^ 3 / 6 := by
    have hrew : vX - X = (sinc (euclidNorm3 X) - 1) • X := by
      funext i; simp [vX, expQuat_imag]; ring
    rw [hrew, euclidNorm3_smul]
    have hs := abs_sinc_sub_one_le (euclidNorm3 X)
    rw [euclidNorm3_sq] at hs
    calc |sinc (euclidNorm3 X) - 1| * euclidNorm3 X
        ≤ (sqNorm3 X / 6) * δ :=
          mul_le_mul hs hX hrX_nn (div_nonneg (sqNorm3_nonneg X) (by norm_num))
      _ ≤ (δ ^ 2 / 6) * δ := by nlinarith
      _ = δ ^ 3 / 6 := by ring
  have hvY_diff : euclidNorm3 (vY - Y) ≤ δ ^ 3 / 6 := by
    have hrew : vY - Y = (sinc (euclidNorm3 Y) - 1) • Y := by
      funext i; simp [vY, expQuat_imag]; ring
    rw [hrew, euclidNorm3_smul]
    have hs := abs_sinc_sub_one_le (euclidNorm3 Y)
    rw [euclidNorm3_sq] at hs
    calc |sinc (euclidNorm3 Y) - 1| * euclidNorm3 Y
        ≤ (sqNorm3 Y / 6) * δ :=
          mul_le_mul hs hY hrY_nn (div_nonneg (sqNorm3_nonneg Y) (by norm_num))
      _ ≤ (δ ^ 2 / 6) * δ := by nlinarith
      _ = δ ^ 3 / 6 := by ring
  refine ⟨?_, ?_, ?_⟩
  · have hdecomp : s - (X + Y) = ((cX - 1) • vY + (vY - Y)) + ((cY - 1) • vX + (vX - X)) := by
      funext i; simp [s]; ring
    rw [hdecomp]
    have hn1 : euclidNorm3 ((cX - 1) • vY) ≤ δ ^ 3 / 2 := by
      rw [euclidNorm3_smul]
      calc |cX - 1| * euclidNorm3 vY
          ≤ (δ ^ 2 / 2) * δ := mul_le_mul hcX_sub1 hvY_norm (euclidNorm3_nonneg _) (by positivity)
        _ = δ ^ 3 / 2 := by ring
    have hn2 : euclidNorm3 ((cY - 1) • vX) ≤ δ ^ 3 / 2 := by
      rw [euclidNorm3_smul]
      calc |cY - 1| * euclidNorm3 vX
          ≤ (δ ^ 2 / 2) * δ := mul_le_mul hcY_sub1 hvX_norm (euclidNorm3_nonneg _) (by positivity)
        _ = δ ^ 3 / 2 := by ring
    have ht1 := euclidNorm3_add_le ((cX - 1) • vY + (vY - Y)) ((cY - 1) • vX + (vX - X))
    have ht2 := euclidNorm3_add_le ((cX - 1) • vY) (vY - Y)
    have ht3 := euclidNorm3_add_le ((cY - 1) • vX) (vX - X)
    linarith
  · have ht := euclidNorm3_add_le (cX • vY) (cY • vX)
    have hm1 : euclidNorm3 (cX • vY) ≤ δ := by
      rw [euclidNorm3_smul]
      calc |cX| * euclidNorm3 vY ≤ 1 * δ := mul_le_mul hcX_abs hvY_norm (euclidNorm3_nonneg _) zero_le_one
        _ = δ := one_mul _
    have hm2 : euclidNorm3 (cY • vX) ≤ δ := by
      rw [euclidNorm3_smul]
      calc |cY| * euclidNorm3 vX ≤ 1 * δ := mul_le_mul hcY_abs hvX_norm (euclidNorm3_nonneg _) zero_le_one
        _ = δ := one_mul _
    linarith
  · calc euclidNorm3 a ≤ euclidNorm3 vX * euclidNorm3 vY := euclidNorm3_cross3_le vX vY
      _ ≤ δ * δ := mul_le_mul hvX_norm hvY_norm (euclidNorm3_nonneg _) hδ0
      _ = δ ^ 2 := by ring

/-- Core four-factor `SU(2)` BCH even/odd parity estimate. -/
theorem expSU2_four_mul_bch_even_odd
    (X₁ X₂ X₃ X₄ : Fin 3 → ℝ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h1 : euclidNorm3 X₁ ≤ δ) (h2 : euclidNorm3 X₂ ≤ δ)
    (h3 : euclidNorm3 X₃ ≤ δ) (h4 : euclidNorm3 X₄ ≤ δ) :
    let dPos := 1 - halfReTr (expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄)
    let dNeg := 1 - halfReTr (expSU2 (-X₁) * expSU2 (-X₂) * expSU2 (-X₃) * expSU2 (-X₄))
    |(dPos + dNeg) / 2 - sqNorm3 (X₁ + X₂ + X₃ + X₄) / 2| ≤ 12 * δ ^ 4 ∧
    |(dPos - dNeg) / 2| ≤ 4 * δ ^ 3 := by
  intro dPos dNeg
  set p12 := quatMul (expQuat X₁) (expQuat X₂)
  set p34 := quatMul (expQuat X₃) (expQuat X₄)
  set p12n := quatMul (expQuat (-X₁)) (expQuat (-X₂))
  set p34n := quatMul (expQuat (-X₃)) (expQuat (-X₄))
  set s12 := (expQuat X₁).1 0 • quatImag (expQuat X₂) + (expQuat X₂).1 0 • quatImag (expQuat X₁)
  set a12 := cross3 (quatImag (expQuat X₁)) (quatImag (expQuat X₂))
  set s34 := (expQuat X₃).1 0 • quatImag (expQuat X₄) + (expQuat X₄).1 0 • quatImag (expQuat X₃)
  set a34 := cross3 (quatImag (expQuat X₃)) (quatImag (expQuat X₄))
  set A := X₁ + X₂
  set B := X₃ + X₄
  have hdPos : dPos = 1 - (p12.1 0 * p34.1 0 - dot3 (s12 + a12) (s34 + a34)) := by
    have hmul : expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄ = s3ToSU2 (quatMul p12 p34) := by
      unfold expSU2
      rw [mul_assoc (s3ToSU2 (expQuat X₁) * s3ToSU2 (expQuat X₂)),
        s3ToSU2_mul, s3ToSU2_mul, s3ToSU2_mul]
    have him12 : quatImag p12 = s12 + a12 := quatMul_imag (expQuat X₁) (expQuat X₂)
    have him34 : quatImag p34 = s34 + a34 := quatMul_imag (expQuat X₃) (expQuat X₄)
    change 1 - halfReTr (expSU2 X₁ * expSU2 X₂ * expSU2 X₃ * expSU2 X₄) = _
    rw [hmul, halfReTr_s3ToSU2, quatMul_coord0, him12, him34]
  have hdNeg : dNeg = 1 - (p12.1 0 * p34.1 0 - dot3 (-s12 + a12) (-s34 + a34)) := by
    have hmul : expSU2 (-X₁) * expSU2 (-X₂) * expSU2 (-X₃) * expSU2 (-X₄) =
        s3ToSU2 (quatMul p12n p34n) := by
      unfold expSU2
      rw [mul_assoc (s3ToSU2 (expQuat (-X₁)) * s3ToSU2 (expQuat (-X₂))),
        s3ToSU2_mul, s3ToSU2_mul, s3ToSU2_mul]
    have hc12n : p12n.1 0 = p12.1 0 := quatMul_expQuat_neg_coord0 X₁ X₂
    have hc34n : p34n.1 0 = p34.1 0 := quatMul_expQuat_neg_coord0 X₃ X₄
    have him12n : quatImag p12n = -s12 + a12 := quatMul_expQuat_neg_imag X₁ X₂
    have him34n : quatImag p34n = -s34 + a34 := quatMul_expQuat_neg_imag X₃ X₄
    change 1 - halfReTr (expSU2 (-X₁) * expSU2 (-X₂) * expSU2 (-X₃) * expSU2 (-X₄)) = _
    rw [hmul, halfReTr_s3ToSU2, quatMul_coord0, hc12n, hc34n, him12n, him34n]
  have hdot_pos : dot3 (s12 + a12) (s34 + a34) =
      dot3 s12 s34 + dot3 s12 a34 + dot3 a12 s34 + dot3 a12 a34 := by
    rw [dot3_add_left s12 a12 (s34 + a34), dot3_add_right s12 s34 a34,
      dot3_add_right a12 s34 a34]; ring
  have hdot_neg : dot3 (-s12 + a12) (-s34 + a34) =
      dot3 s12 s34 - dot3 s12 a34 - dot3 a12 s34 + dot3 a12 a34 := by
    rw [dot3_add_left (-s12) a12 (-s34 + a34), dot3_add_right (-s12) (-s34) a34,
      dot3_add_right a12 (-s34) a34, dot3_neg_left, dot3_neg_right,
      dot3_neg_left, dot3_neg_right]; ring
  have heven_id : (dPos + dNeg) / 2 =
      1 - p12.1 0 * p34.1 0 + dot3 s12 s34 + dot3 a12 a34 := by
    rw [hdPos, hdNeg, hdot_pos, hdot_neg]; ring
  have hodd_id : (dPos - dNeg) / 2 = dot3 s12 a34 + dot3 a12 s34 := by
    rw [hdPos, hdNeg, hdot_pos, hdot_neg]; ring
  rcases expQuat_mul_small_field hδ0 hδ h1 h2 with ⟨hc12, _⟩
  rcases expQuat_mul_small_field hδ0 hδ h3 h4 with ⟨hc34, _⟩
  rcases expQuat_mul_parity_bounds hδ0 h1 h2 with ⟨hs12_diff, hs12_norm, ha12_norm⟩
  rcases expQuat_mul_parity_bounds hδ0 h3 h4 with ⟨hs34_diff, hs34_norm, ha34_norm⟩
  constructor
  · -- Even part: pure O(δ⁴) bound
    rw [heven_id]
    have hA_norm : euclidNorm3 A ≤ 2 * δ := by linarith [euclidNorm3_add_le X₁ X₂]
    have hB_norm : euclidNorm3 B ≤ 2 * δ := by linarith [euclidNorm3_add_le X₃ X₄]
    have hsqA_le : sqNorm3 A ≤ 4 * δ ^ 2 := by
      rw [← euclidNorm3_sq]; nlinarith [euclidNorm3_nonneg A]
    have hsqB_le : sqNorm3 B ≤ 4 * δ ^ 2 := by
      rw [← euclidNorm3_sq]; nlinarith [euclidNorm3_nonneg B]
    have hprod_id :
        p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2) =
          (p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0 +
          (1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2)) +
          (sqNorm3 A / 2) * (sqNorm3 B / 2) := by ring
    have hp34_abs : |p34.1 0| ≤ 1 := abs_coord0_le_one p34
    have h1mA_abs : |1 - sqNorm3 A / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sqNorm3_nonneg A]
    have hprod_err : |p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2)| ≤ (16 / 3) * δ ^ 4 := by
      rw [hprod_id]
      have ht1 : |(p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0| ≤ (2 / 3) * δ ^ 4 := by
        rw [abs_mul]
        calc |p12.1 0 - (1 - sqNorm3 A / 2)| * |p34.1 0|
            ≤ ((2 / 3) * δ ^ 4) * 1 := mul_le_mul hc12 hp34_abs (abs_nonneg _) (by positivity)
          _ = (2 / 3) * δ ^ 4 := mul_one _
      have ht2 : |(1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2))| ≤ (2 / 3) * δ ^ 4 := by
        rw [abs_mul]
        calc |1 - sqNorm3 A / 2| * |p34.1 0 - (1 - sqNorm3 B / 2)|
            ≤ 1 * ((2 / 3) * δ ^ 4) := mul_le_mul h1mA_abs hc34 (abs_nonneg _) zero_le_one
          _ = (2 / 3) * δ ^ 4 := one_mul _
      have ht3 : |(sqNorm3 A / 2) * (sqNorm3 B / 2)| ≤ 4 * δ ^ 4 := by
        rw [abs_of_nonneg (by positivity [sqNorm3_nonneg A, sqNorm3_nonneg B])]
        nlinarith [sqNorm3_nonneg A, sqNorm3_nonneg B]
      have htri1 := abs_add_le ((p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0 +
          (1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2))) ((sqNorm3 A / 2) * (sqNorm3 B / 2))
      have htri2 := abs_add_le ((p12.1 0 - (1 - sqNorm3 A / 2)) * p34.1 0)
          ((1 - sqNorm3 A / 2) * (p34.1 0 - (1 - sqNorm3 B / 2)))
      linarith
    set u12 := s12 - A
    set u34 := s34 - B
    have hdot_s_id : dot3 s12 s34 - dot3 A B = dot3 A u34 + dot3 u12 B + dot3 u12 u34 := by
      have hs12_eq : s12 = A + u12 := by simp [u12]
      have hs34_eq : s34 = B + u34 := by simp [u34]
      rw [hs12_eq, hs34_eq]
      simp only [dot3_add_left, dot3_add_right]
      ring
    have hdot_s_err : |dot3 s12 s34 - dot3 A B| ≤ (49 / 9) * δ ^ 4 := by
      rw [hdot_s_id]
      have hd1 : |dot3 A u34| ≤ (8 / 3) * δ ^ 4 := by
        calc |dot3 A u34| ≤ euclidNorm3 A * euclidNorm3 u34 := abs_dot3_le _ _
          _ ≤ (2 * δ) * ((4 / 3) * δ ^ 3) :=
              mul_le_mul hA_norm hs34_diff (euclidNorm3_nonneg _) (by positivity)
          _ = (8 / 3) * δ ^ 4 := by ring
      have hd2 : |dot3 u12 B| ≤ (8 / 3) * δ ^ 4 := by
        calc |dot3 u12 B| ≤ euclidNorm3 u12 * euclidNorm3 B := abs_dot3_le _ _
          _ ≤ ((4 / 3) * δ ^ 3) * (2 * δ) :=
              mul_le_mul hs12_diff hB_norm (euclidNorm3_nonneg _) (by positivity)
          _ = (8 / 3) * δ ^ 4 := by ring
      have hd3 : |dot3 u12 u34| ≤ (1 / 9) * δ ^ 4 := by
        have h6 : δ ^ 6 ≤ (1 / 16) * δ ^ 4 := by
          have hsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
          have h4nn : 0 ≤ δ ^ 4 := by positivity
          nlinarith [show δ ^ 6 = δ ^ 2 * δ ^ 4 by ring]
        calc |dot3 u12 u34| ≤ euclidNorm3 u12 * euclidNorm3 u34 := abs_dot3_le _ _
          _ ≤ ((4 / 3) * δ ^ 3) * ((4 / 3) * δ ^ 3) :=
              mul_le_mul hs12_diff hs34_diff (euclidNorm3_nonneg _) (by positivity)
          _ = (16 / 9) * δ ^ 6 := by ring
          _ ≤ (16 / 9) * ((1 / 16) * δ ^ 4) := by linarith
          _ = (1 / 9) * δ ^ 4 := by ring
      have htri1 := abs_add_le (dot3 A u34 + dot3 u12 B) (dot3 u12 u34)
      have htri2 := abs_add_le (dot3 A u34) (dot3 u12 B)
      linarith
    have hdot_a_err : |dot3 a12 a34| ≤ δ ^ 4 := by
      calc |dot3 a12 a34| ≤ euclidNorm3 a12 * euclidNorm3 a34 := abs_dot3_le _ _
        _ ≤ δ ^ 2 * δ ^ 2 := mul_le_mul ha12_norm ha34_norm (euclidNorm3_nonneg _) (by positivity)
        _ = δ ^ 4 := by ring
    have hsum_sq : sqNorm3 (X₁ + X₂ + X₃ + X₄) = sqNorm3 A + 2 * dot3 A B + sqNorm3 B := by
      have hrew : X₁ + X₂ + X₃ + X₄ = A + B := by simp [A, B, add_assoc]
      rw [hrew, sqNorm3_add]
    rw [hsum_sq]
    have hcomb :
        1 - p12.1 0 * p34.1 0 + dot3 s12 s34 + dot3 a12 a34 -
            (sqNorm3 A + 2 * dot3 A B + sqNorm3 B) / 2 =
          ((dot3 s12 s34 - dot3 A B) + dot3 a12 a34) -
            (p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2)) := by ring
    rw [hcomb]
    have htri1 := abs_sub ((dot3 s12 s34 - dot3 A B) + dot3 a12 a34)
        (p12.1 0 * p34.1 0 - (1 - (sqNorm3 A + sqNorm3 B) / 2))
    have htri2 := abs_add_le (dot3 s12 s34 - dot3 A B) (dot3 a12 a34)
    have hδ4_nn : 0 ≤ δ ^ 4 := by positivity
    linarith
  · -- Odd part: O(δ³) bound
    rw [hodd_id]
    have h1_od : |dot3 s12 a34| ≤ 2 * δ ^ 3 := by
      calc |dot3 s12 a34| ≤ euclidNorm3 s12 * euclidNorm3 a34 := abs_dot3_le _ _
        _ ≤ (2 * δ) * δ ^ 2 := mul_le_mul hs12_norm ha34_norm (euclidNorm3_nonneg _) (by positivity)
        _ = 2 * δ ^ 3 := by ring
    have h2_od : |dot3 a12 s34| ≤ 2 * δ ^ 3 := by
      calc |dot3 a12 s34| ≤ euclidNorm3 a12 * euclidNorm3 s34 := abs_dot3_le _ _
        _ ≤ δ ^ 2 * (2 * δ) := mul_le_mul ha12_norm hs34_norm (euclidNorm3_nonneg _) (by positivity)
        _ = 2 * δ ^ 3 := by ring
    linarith [abs_add_le (dot3 s12 a34) (dot3 a12 s34)]

/-- **Theorem 2 (Exact `SU(2)` BCH Even/Odd Parity Decomposition):**
    For `U_k = expSU2 (g • A_k)` (`k = 1..4`) with `euclidNorm3 A_k ≤ M`,
    `g > 0`, `g * M ≤ 1 / 4`:
    1. The even part `evenPlaqDefect` has NO `O(g³)` term:
       `|evenPlaqDefect g A₁ A₂ A₃ A₄ - (g² / 2) * ‖F_p(A)‖²| ≤ 12 * g⁴ * M⁴`.
    2. The odd part `oddPlaqDefect` is strictly odd and bounded by `4 * g³ * M³`. -/
theorem su2_plaquette_bch_even_odd_bounds
    (A₁ A₂ A₃ A₄ : Fin 3 → ℝ) {g M : ℝ}
    (hg : 0 < g) (hM : 0 ≤ M) (hgM : g * M ≤ 1 / 4)
    (h1 : euclidNorm3 A₁ ≤ M) (h2 : euclidNorm3 A₂ ≤ M)
    (h3 : euclidNorm3 A₃ ≤ M) (h4 : euclidNorm3 A₄ ≤ M) :
    |evenPlaqDefect g A₁ A₂ A₃ A₄ -
        (g ^ 2 / 2) * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄)| ≤ 12 * g ^ 4 * M ^ 4 ∧
    |oddPlaqDefect g A₁ A₂ A₃ A₄| ≤ 4 * g ^ 3 * M ^ 3 := by
  have hg_abs : |g| = g := abs_of_pos hg
  have hX1 : euclidNorm3 (g • A₁) ≤ g * M := by
    rw [euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h1 (le_of_lt hg)
  have hX2 : euclidNorm3 (g • A₂) ≤ g * M := by
    rw [euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hg)
  have hX3 : euclidNorm3 (-(g • A₃)) ≤ g * M := by
    rw [euclidNorm3_neg, euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h3 (le_of_lt hg)
  have hX4 : euclidNorm3 (-(g • A₄)) ≤ g * M := by
    rw [euclidNorm3_neg, euclidNorm3_smul, hg_abs]; exact mul_le_mul_of_nonneg_left h4 (le_of_lt hg)
  have hbase := expSU2_four_mul_bch_even_odd
    (g • A₁) (g • A₂) (-(g • A₃)) (-(g • A₄))
    (mul_nonneg (le_of_lt hg) hM) hgM hX1 hX2 hX3 hX4
  have hPos_eq :
      plaqDefect g A₁ A₂ A₃ A₄ =
        1 - halfReTr (expSU2 (g • A₁) * expSU2 (g • A₂) *
          expSU2 (-(g • A₃)) * expSU2 (-(g • A₄))) := by
    unfold plaqDefect
    rw [← expSU2_neg (g • A₃), ← expSU2_neg (g • A₄)]
  have hNeg_eq :
      plaqDefect g (-A₁) (-A₂) (-A₃) (-A₄) =
        1 - halfReTr (expSU2 (-(g • A₁)) * expSU2 (-(g • A₂)) *
          expSU2 (-(-(g • A₃))) * expSU2 (-(-(g • A₄)))) := by
    unfold plaqDefect
    rw [smul_neg, smul_neg, smul_neg, smul_neg,
      ← expSU2_neg (-(g • A₃)), ← expSU2_neg (-(g • A₄))]
  have hsum : g • A₁ + g • A₂ + -(g • A₃) + -(g • A₄) =
      g • latticeCurvature A₁ A₂ A₃ A₄ := by
    funext i; simp [latticeCurvature]; ring
  rcases hbase with ⟨heven, hodd⟩
  rw [hsum, sqNorm3_smul] at heven
  constructor
  · unfold evenPlaqDefect
    rw [hPos_eq, hNeg_eq]
    have hrew1 : g ^ 2 * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄) / 2 =
        g ^ 2 / 2 * sqNorm3 (latticeCurvature A₁ A₂ A₃ A₄) := by ring
    have hrew2 : 12 * (g * M) ^ 4 = 12 * g ^ 4 * M ^ 4 := by ring
    rwa [hrew1, hrew2] at heven
  · unfold oddPlaqDefect
    rw [hPos_eq, hNeg_eq]
    have hrew : 4 * (g * M) ^ 3 = 4 * g ^ 3 * M ^ 3 := by ring
    rwa [hrew] at hodd

-- ============================================================================
-- Section 3: Non-Perturbative Multi-Variable Odd-Parity Cubic Cancellation
--            on Reflection-Invariant Probability Measures
-- ============================================================================

private lemma nonneg_of_deriv_nonneg' {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x)
    (h0 : 0 ≤ f 0) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r := by
  have hmono : MonotoneOn f (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hf' x (le_of_lt (by simpa [interior_Ici] using hx))
  exact le_trans h0 (hmono Set.self_mem_Ici hr hr)

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
    funext t; exact (Real.cosh_eq t).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [Real.sinh_eq]; ring

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  have hfun : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
    funext t; exact (Real.sinh_eq t).symm
  rw [hfun] at h1
  convert h1 using 1
  rw [Real.cosh_eq]; ring

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have h := nonneg_of_deriv_nonneg'
    (f := fun t => t * Real.cosh t - Real.sinh t)
    (f' := fun t => t * Real.sinh t)
    (fun t => by
      have h1 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (hasDerivAt_cosh' t)
      have h2 := h1.sub (hasDerivAt_sinh' t)
      have hd : (1 * Real.cosh t + t * Real.sinh t) - Real.cosh t = t * Real.sinh t := by ring
      rwa [hd] at h2)
    (fun t ht => mul_nonneg ht (sinh_nonneg_of_nonneg ht))
    (by simp) hx
  linarith

/-- **Global Sub-Gaussian Hyperbolic Cosine Inequality:**
    For ALL `u : ℝ` (with NO smallness restriction), `Real.cosh u ≤ Real.exp (u² / 2)`. -/
theorem cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have hneg := h (-u) (by linarith)
      rw [Real.cosh_neg] at hneg
      simpa [show (-u) ^ 2 = u ^ 2 by ring] using hneg
  intro t ht
  have h := nonneg_of_deriv_nonneg'
    (f := fun x => 1 - Real.exp (-(x ^ 2 / 2)) * Real.cosh x)
    (f' := fun x => Real.exp (-(x ^ 2 / 2)) * (x * Real.cosh x - Real.sinh x))
    (fun x => by
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          have hp := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
          have hd : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = x := by norm_num
          rwa [hd] at hp
        exact h1.neg
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x :=
        (Real.hasDerivAt_exp _).comp x hsq
      have hmul := hexp.mul (hasDerivAt_cosh' x)
      have hsub := hmul.const_sub (1 : ℝ)
      have hd : -(Real.exp (-(x ^ 2 / 2)) * (-x) * Real.cosh x +
          Real.exp (-(x ^ 2 / 2)) * Real.sinh x) =
          Real.exp (-(x ^ 2 / 2)) * (x * Real.cosh x - Real.sinh x) := by ring
      rwa [hd] at hsub)
    (fun x hx => mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith [sinh_le_mul_cosh hx]))
    (by simp) ht
  have hmul_le : Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 := by linarith
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hstep := mul_le_mul_of_nonneg_left hmul_le (le_of_lt hpos)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hstep
  exact hstep

private lemma one_le_cosh (u : ℝ) : 1 ≤ Real.cosh u := by
  rw [Real.cosh_eq]
  have h : 0 ≤ (Real.exp u - Real.exp (-u)) ^ 2 := sq_nonneg _
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsum_pos : 0 < Real.exp u + Real.exp (-u) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  nlinarith [sq_nonneg (Real.exp u + Real.exp (-u) - 2)]

private lemma cosh_mono_abs {u B : ℝ} (h : |u| ≤ B) : Real.cosh u ≤ Real.cosh B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg u) h
  have habs_eq : Real.cosh u = Real.cosh |u| := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.cosh_neg]
  rw [habs_eq]
  have hmono : MonotoneOn Real.cosh (Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Real.continuous_cosh.continuousOn
    · exact fun x _ => (hasDerivAt_cosh' x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_cosh' x).deriv]
      exact sinh_nonneg_of_nonneg (le_of_lt (by simpa [interior_Ici] using hx))
  exact hmono (abs_nonneg u) hB h

/-- **Exact Odd-Parity `cosh` Symmetrization on Any Reflection-Invariant Probability Measure:**
    For any reflection-invariant probability measure `γ` on `E` and any odd bounded measurable
    `P₃ : E → ℝ` (`P₃ (-y) = -P₃ y`, `|P₃ y| ≤ B₃`):
    1. `∫ y, exp (-P₃ y) ∂γ = ∫ y, cosh (P₃ y) ∂γ`
    2. `1 ≤ ∫ y, exp (-P₃ y) ∂γ ≤ cosh B₃ ≤ exp (B₃² / 2)`
    3. `0 ≤ log (∫ y, exp (-P₃ y) ∂γ) ≤ B₃² / 2`. -/
theorem odd_parity_cubic_cancellation_log_bound
    {E : Type*} [MeasurableSpace E] [Neg E]
    (γ : Measure E) [IsProbabilityMeasure γ]
    (hneg_meas : Measurable (fun y : E => -y))
    (hγ_sym : Measure.map (fun y : E => -y) γ = γ)
    {P₃ : E → ℝ} {B₃ : ℝ}
    (hP₃_meas : Measurable P₃)
    (hP₃_odd : ∀ y : E, P₃ (-y) = -P₃ y)
    (hP₃_bd : ∀ y : E, |P₃ y| ≤ B₃) :
    (∫ y, Real.exp (-P₃ y) ∂γ) = (∫ y, Real.cosh (P₃ y) ∂γ) ∧
    1 ≤ (∫ y, Real.exp (-P₃ y) ∂γ) ∧
    (∫ y, Real.exp (-P₃ y) ∂γ) ≤ Real.exp (B₃ ^ 2 / 2) ∧
    0 ≤ Real.log (∫ y, Real.exp (-P₃ y) ∂γ) ∧
    Real.log (∫ y, Real.exp (-P₃ y) ∂γ) ≤ B₃ ^ 2 / 2 := by
  have hint_neg : Integrable (fun y : E => Real.exp (-P₃ y)) γ := by
    refine Integrable.mono' (integrable_const (Real.exp B₃))
      (Real.continuous_exp.measurable.comp hP₃_meas.neg).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hP₃_bd y)).1])
  have hint_pos : Integrable (fun y : E => Real.exp (P₃ y)) γ := by
    refine Integrable.mono' (integrable_const (Real.exp B₃))
      (Real.continuous_exp.measurable.comp hP₃_meas).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr (abs_le.mp (hP₃_bd y)).2
  have hsym_eq : ∫ y, Real.exp (P₃ y) ∂γ = ∫ y, Real.exp (-P₃ y) ∂γ := by
    have hmap := integral_map (μ := γ) (hneg_meas.aemeasurable)
      ((Real.continuous_exp.measurable.comp hP₃_meas.neg).aestronglyMeasurable)
    rw [hγ_sym] at hmap
    simp only [Function.comp_apply, Pi.neg_apply, hP₃_odd, neg_neg] at hmap
    exact hmap.symm
  have hcosh_eq : ∫ y, Real.exp (-P₃ y) ∂γ = ∫ y, Real.cosh (P₃ y) ∂γ := by
    have havg : ∫ y, Real.exp (-P₃ y) ∂γ =
        (∫ y, Real.exp (P₃ y) ∂γ + ∫ y, Real.exp (-P₃ y) ∂γ) / 2 := by
      rw [hsym_eq]; ring
    rw [havg, ← integral_add hint_pos hint_neg, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    exact (Real.cosh_eq (P₃ y)).symm
  have hint_cosh : Integrable (fun y : E => Real.cosh (P₃ y)) γ := by
    have hrew : (fun y : E => Real.cosh (P₃ y)) = fun y => (Real.exp (P₃ y) + Real.exp (-P₃ y)) / 2 := by
      funext y; exact Real.cosh_eq (P₃ y)
    rw [hrew]
    exact (hint_pos.add hint_neg).div_const 2
  have hge1 : 1 ≤ ∫ y, Real.exp (-P₃ y) ∂γ := by
    rw [hcosh_eq]
    calc (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂γ := by simp
      _ ≤ ∫ y, Real.cosh (P₃ y) ∂γ :=
          integral_mono (integrable_const 1) hint_cosh (fun y => one_le_cosh (P₃ y))
  have hle_cosh : ∫ y, Real.exp (-P₃ y) ∂γ ≤ Real.cosh B₃ := by
    rw [hcosh_eq]
    calc ∫ y, Real.cosh (P₃ y) ∂γ
        ≤ ∫ _ : E, Real.cosh B₃ ∂γ :=
          integral_mono hint_cosh (integrable_const _) (fun y => cosh_mono_abs (hP₃_bd y))
      _ = Real.cosh B₃ := by simp
  have hle_exp : ∫ y, Real.exp (-P₃ y) ∂γ ≤ Real.exp (B₃ ^ 2 / 2) :=
    le_trans hle_cosh (cosh_le_exp_half_sq B₃)
  have hZ_pos : 0 < ∫ y, Real.exp (-P₃ y) ∂γ := lt_of_lt_of_le zero_lt_one hge1
  have hlog_ge : 0 ≤ Real.log (∫ y, Real.exp (-P₃ y) ∂γ) := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one hge1
  have hlog_le : Real.log (∫ y, Real.exp (-P₃ y) ∂γ) ≤ B₃ ^ 2 / 2 := by
    calc Real.log (∫ y, Real.exp (-P₃ y) ∂γ)
        ≤ Real.log (Real.exp (B₃ ^ 2 / 2)) := Real.log_le_log hZ_pos hle_exp
      _ = B₃ ^ 2 / 2 := Real.log_exp _
  exact ⟨hcosh_eq, hge1, hle_exp, hlog_ge, hlog_le⟩

/-- **Theorem 3 (Non-Perturbative Multi-Variable Cubic Cancellation Effective-Action Bound):**
    For ANY reflection-invariant probability measure `γ` on `E` (e.g., any centered
    Gaussian on `ℝ⁵¹` with covariance `Q⁻¹ ⊗ I₃`), ANY odd bounded measurable
    `P₃` (`|P₃ y| ≤ B₃`), and ANY bounded measurable `P₄` (`|P₄ y| ≤ B₄`):
    `|-Real.log (∫ y, Real.exp (-P₃ y - P₄ y) ∂γ)| ≤ B₄ + B₃² / 2`.
    In particular, an `O(g³)` odd cubic interaction contributes ONLY `O(g⁶)`! -/
theorem multivariable_cubic_cancellation_eff_action_bound
    {E : Type*} [MeasurableSpace E] [Neg E]
    (γ : Measure E) [IsProbabilityMeasure γ]
    (hneg_meas : Measurable (fun y : E => -y))
    (hγ_sym : Measure.map (fun y : E => -y) γ = γ)
    {P₃ P₄ : E → ℝ} {B₃ B₄ : ℝ}
    (hP₃_meas : Measurable P₃) (hP₄_meas : Measurable P₄)
    (hP₃_odd : ∀ y : E, P₃ (-y) = -P₃ y)
    (hP₃_bd : ∀ y : E, |P₃ y| ≤ B₃)
    (hP₄_bd : ∀ y : E, |P₄ y| ≤ B₄) :
    |-Real.log (∫ y, Real.exp (-P₃ y - P₄ y) ∂γ)| ≤ B₄ + B₃ ^ 2 / 2 := by
  rcases odd_parity_cubic_cancellation_log_bound γ hneg_meas hγ_sym hP₃_meas hP₃_odd hP₃_bd with
    ⟨_, hZ3_ge1, hZ3_le_exp, _, _⟩
  set Z₃ := ∫ y, Real.exp (-P₃ y) ∂γ
  set Z := ∫ y, Real.exp (-P₃ y - P₄ y) ∂γ
  have hint_3 : Integrable (fun y : E => Real.exp (-P₃ y)) γ := by
    refine Integrable.mono' (integrable_const (Real.exp B₃))
      (Real.continuous_exp.measurable.comp hP₃_meas.neg).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hP₃_bd y)).1])
  have hpw_hi : ∀ y : E, Real.exp (-P₃ y - P₄ y) ≤ Real.exp B₄ * Real.exp (-P₃ y) := by
    intro y
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hP₄_bd y)).1])
  have hpw_lo : ∀ y : E, Real.exp (-B₄) * Real.exp (-P₃ y) ≤ Real.exp (-P₃ y - P₄ y) := by
    intro y
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hP₄_bd y)).2])
  have hint_Z : Integrable (fun y : E => Real.exp (-P₃ y - P₄ y)) γ := by
    refine Integrable.mono' (hint_3.const_mul (Real.exp B₄))
      (Real.continuous_exp.measurable.comp (hP₃_meas.neg.sub hP₄_meas)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact hpw_hi y
  have hZ_hi : Z ≤ Real.exp (B₄ + B₃ ^ 2 / 2) := by
    calc Z ≤ ∫ y, Real.exp B₄ * Real.exp (-P₃ y) ∂γ :=
            integral_mono hint_Z (hint_3.const_mul _) hpw_hi
      _ = Real.exp B₄ * Z₃ := integral_const_mul _ _
      _ ≤ Real.exp B₄ * Real.exp (B₃ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hZ3_le_exp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (B₄ + B₃ ^ 2 / 2) := (Real.exp_add _ _).symm
  have hZ_lo : Real.exp (-B₄) ≤ Z := by
    calc Real.exp (-B₄) = Real.exp (-B₄) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-B₄) * Z₃ :=
            mul_le_mul_of_nonneg_left hZ3_ge1 (le_of_lt (Real.exp_pos _))
      _ = ∫ y, Real.exp (-B₄) * Real.exp (-P₃ y) ∂γ := (integral_const_mul _ _).symm
      _ ≤ Z := integral_mono (hint_3.const_mul _) hint_Z hpw_lo
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  have hlog_hi : Real.log Z ≤ B₄ + B₃ ^ 2 / 2 := by
    calc Real.log Z ≤ Real.log (Real.exp (B₄ + B₃ ^ 2 / 2)) := Real.log_le_log hZ_pos hZ_hi
      _ = B₄ + B₃ ^ 2 / 2 := Real.log_exp _
  have hlog_lo : -B₄ ≤ Real.log Z := by
    calc -B₄ = Real.log (Real.exp (-B₄)) := (Real.log_exp _).symm
      _ ≤ Real.log Z := Real.log_le_log (Real.exp_pos _) hZ_lo
  have hB3_sq_nn : 0 ≤ B₃ ^ 2 / 2 := by positivity
  rw [abs_neg, abs_le]
  constructor <;> linarith

-- ============================================================================
-- Section 4: 4D Hypercube (24 Plaquettes + 17 Haar Jacobians = 51 Modes)
--            Small-Field Non-Gaussian Decomposition & Balaban RG Plug-In
-- ============================================================================

/-- Total odd cubic perturbation summed over all 24 plaquettes of `{0,1}⁴`. -/
noncomputable def hypercubeOddPert (g : ℝ) (A : Config4D) : ℝ :=
  ∑ p : Fin 24,
    let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
    oddPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂) (evalOptLink A l₃) (evalOptLink A l₄)

/-- Total even quartic perturbation on `{0,1}⁴`, combining all 24 plaquette
    even-defect remainders and all 17 exact `SU(2)` Haar Jacobian logarithmic
    remainders (after absorbing the quadratic mass shift `-(g² / 3) ∑_e ‖A_e‖²`). -/
noncomputable def hypercubeEvenPert (g : ℝ) (A : Config4D) : ℝ :=
  (∑ p : Fin 24,
    let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
    evenPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂) (evalOptLink A l₃) (evalOptLink A l₄) -
      (g ^ 2 / 2) * sqNorm3 (plaqCurvature4D A p)) -
  (∑ e : Fin 17,
    (Real.log (su2HaarJacobian (g * euclidNorm3 (A e))) + (g ^ 2 / 3) * sqNorm3 (A e)))

private lemma evalOptLink_neg (A : Config4D) (o : Option (Fin 17)) :
    evalOptLink (-A) o = -evalOptLink A o := by
  cases o with
  | none => simp [evalOptLink]
  | some e => rfl

private lemma euclidNorm3_evalOptLink_le {A : Config4D} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ e : Fin 17, euclidNorm3 (A e) ≤ M) (o : Option (Fin 17)) :
    euclidNorm3 (evalOptLink A o) ≤ M := by
  cases o with
  | none => simpa [evalOptLink, euclidNorm3_zero] using hM
  | some e => exact hA e

/-- The total 24-plaquette odd perturbation on `{0,1}⁴` is strictly odd under `A ↦ -A`. -/
theorem hypercubeOddPert_neg (g : ℝ) (A : Config4D) :
    hypercubeOddPert g (-A) = -hypercubeOddPert g A := by
  unfold hypercubeOddPert
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases plaqBoundaryLinks p with ⟨l₁, l₂, l₃, l₄⟩
  simp only [evalOptLink_neg, oddPlaqDefect_neg]

/-- Uniform small-field bounds on the 4D hypercube odd (`O(g³)`) and even (`O(g⁴)`)
    perturbations across all 24 plaquettes and all 17 physical `SU(2)` links:
    - `|hypercubeOddPert g A| ≤ 96 * g³ * M³`
    - `|hypercubeEvenPert g A| ≤ 291 * g⁴ * M⁴`. -/
theorem hypercube4D_pert_bounds {g M : ℝ}
    (hg : 0 < g) (hM : 0 ≤ M) (hgM : g * M ≤ 1 / 4)
    {A : Config4D} (hA : ∀ e : Fin 17, euclidNorm3 (A e) ≤ M) :
    |hypercubeOddPert g A| ≤ 96 * g ^ 3 * M ^ 3 ∧
    |hypercubeEvenPert g A| ≤ 291 * g ^ 4 * M ^ 4 := by
  constructor
  · unfold hypercubeOddPert
    calc |∑ p : Fin 24,
            let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
            oddPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂)
              (evalOptLink A l₃) (evalOptLink A l₄)|
        ≤ ∑ p : Fin 24,
            |let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
             oddPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂)
               (evalOptLink A l₃) (evalOptLink A l₄)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin 24, (4 * g ^ 3 * M ^ 3) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rcases plaqBoundaryLinks p with ⟨l₁, l₂, l₃, l₄⟩
            exact (su2_plaquette_bch_even_odd_bounds
              (evalOptLink A l₁) (evalOptLink A l₂) (evalOptLink A l₃) (evalOptLink A l₄)
              hg hM hgM
              (euclidNorm3_evalOptLink_le hM hA l₁)
              (euclidNorm3_evalOptLink_le hM hA l₂)
              (euclidNorm3_evalOptLink_le hM hA l₃)
              (euclidNorm3_evalOptLink_le hM hA l₄)).2
      _ = 96 * g ^ 3 * M ^ 3 := by simp; ring
  · unfold hypercubeEvenPert
    have hplaq :
        |∑ p : Fin 24,
            let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
            evenPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂)
              (evalOptLink A l₃) (evalOptLink A l₄) -
              (g ^ 2 / 2) * sqNorm3 (plaqCurvature4D A p)| ≤ 288 * g ^ 4 * M ^ 4 := by
      calc |∑ p : Fin 24, _|
          ≤ ∑ p : Fin 24,
              |let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
               evenPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂)
                 (evalOptLink A l₃) (evalOptLink A l₄) -
                 (g ^ 2 / 2) * sqNorm3 (plaqCurvature4D A p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Fin 24, (12 * g ^ 4 * M ^ 4) := by
              refine Finset.sum_le_sum fun p _ => ?_
              unfold plaqCurvature4D
              rcases plaqBoundaryLinks p with ⟨l₁, l₂, l₃, l₄⟩
              exact (su2_plaquette_bch_even_odd_bounds
                (evalOptLink A l₁) (evalOptLink A l₂) (evalOptLink A l₃) (evalOptLink A l₄)
                hg hM hgM
                (euclidNorm3_evalOptLink_le hM hA l₁)
                (euclidNorm3_evalOptLink_le hM hA l₂)
                (euclidNorm3_evalOptLink_le hM hA l₃)
                (euclidNorm3_evalOptLink_le hM hA l₄)).1
        _ = 288 * g ^ 4 * M ^ 4 := by simp; ring
    have hhaar :
        |∑ e : Fin 17,
            (Real.log (su2HaarJacobian (g * euclidNorm3 (A e))) +
              (g ^ 2 / 3) * sqNorm3 (A e))| ≤ (17 / 6) * g ^ 4 * M ^ 4 := by
      calc |∑ e : Fin 17, _|
          ≤ ∑ e : Fin 17,
              |Real.log (su2HaarJacobian (g * euclidNorm3 (A e))) +
                (g ^ 2 / 3) * sqNorm3 (A e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin 17, (g ^ 4 * M ^ 4 / 6) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hr_nn : 0 ≤ g * euclidNorm3 (A e) :=
                mul_nonneg (le_of_lt hg) (euclidNorm3_nonneg _)
              have hr_le : g * euclidNorm3 (A e) ≤ g * M :=
                mul_le_mul_of_nonneg_left (hA e) (le_of_lt hg)
              have habs_r : |g * euclidNorm3 (A e)| ≤ 1 := by
                rw [abs_of_nonneg hr_nn]; linarith
              have hj := abs_log_su2HaarJacobian_add_third_sq habs_r
              have hsq : (g * euclidNorm3 (A e)) ^ 2 / 3 = (g ^ 2 / 3) * sqNorm3 (A e) := by
                rw [mul_pow, euclidNorm3_sq]; ring
              rw [hsq] at hj
              have h4 : (g * euclidNorm3 (A e)) ^ 4 ≤ (g * M) ^ 4 :=
                pow_le_pow_left₀ hr_nn hr_le 4
              calc |Real.log (su2HaarJacobian (g * euclidNorm3 (A e))) + (g ^ 2 / 3) * sqNorm3 (A e)|
                  ≤ (g * euclidNorm3 (A e)) ^ 4 / 6 := hj
                _ ≤ (g * M) ^ 4 / 6 := div_le_div_of_nonneg_right h4 (by norm_num)
                _ = g ^ 4 * M ^ 4 / 6 := by ring
        _ = (17 / 6) * g ^ 4 * M ^ 4 := by simp; ring
    have htri := abs_sub
      (∑ p : Fin 24,
        let (l₁, l₂, l₃, l₄) := plaqBoundaryLinks p
        evenPlaqDefect g (evalOptLink A l₁) (evalOptLink A l₂)
          (evalOptLink A l₃) (evalOptLink A l₄) -
          (g ^ 2 / 2) * sqNorm3 (plaqCurvature4D A p))
      (∑ e : Fin 17,
        (Real.log (su2HaarJacobian (g * euclidNorm3 (A e))) + (g ^ 2 / 3) * sqNorm3 (A e)))
    have hg4M4_nn : 0 ≤ g ^ 4 * M ^ 4 := by positivity
    linarith

/-- Small-field ball indicator on `Config4D` (`51` real modes):
    `1` when `∀ e : Fin 17, euclidNorm3 (A e) ≤ M`, and `0` otherwise. -/
noncomputable def smallFieldCut4D (M : ℝ) (f : Config4D → ℝ) (A : Config4D) : ℝ :=
  if ∀ e : Fin 17, euclidNorm3 (A e) ≤ M then f A else 0

/-- Explicit 4D hypercube small-field effective-action error constant after
    non-perturbative odd-parity cubic cancellation (`291 + 4608 / 16 = 579`):
    `C_4D(M) = 579 * M⁴`. -/
noncomputable def hypercube4DEffConst (M : ℝ) : ℝ :=
  579 * M ^ 4

theorem hypercube4DEffConst_nonneg (M : ℝ) : 0 ≤ hypercube4DEffConst M := by
  unfold hypercube4DEffConst; positivity

/-- **4D Hypercube (51 Real Modes) Non-Perturbative Cubic-Cancelled Effective-Action Bound:**
    For ANY reflection-invariant probability measure `γ` on `Config4D := Fin 17 → Fin 3 → ℝ`
    (such as the centered 51-dimensional Gaussian with precision `g² (Bᵀ B + (2/3) I₁₇) ⊗ I₃`),
    the truncated 24-plaquette + 17-Haar-Jacobian non-Gaussian perturbation satisfies:
    `|-Real.log (∫ A, Real.exp (-P₃(A) - P₄(A)) ∂γ)| ≤ 291 g⁴ M⁴ + 4608 g⁶ M⁶ ≤ 579 M⁴ g⁴`
    whenever `g > 0`, `M ≥ 0`, and `g * M ≤ 1 / 4`. -/
theorem su2_4d_hypercube_cubic_cancelled_eff_action_bound
    (γ : Measure Config4D) [IsProbabilityMeasure γ]
    (hγ_sym : Measure.map (fun A : Config4D => -A) γ = γ)
    {g M : ℝ} (hg : 0 < g) (hM : 0 ≤ M) (hgM : g * M ≤ 1 / 4)
    (hP3_meas : Measurable (smallFieldCut4D M (hypercubeOddPert g)))
    (hP4_meas : Measurable (smallFieldCut4D M (hypercubeEvenPert g))) :
    |-Real.log (∫ A : Config4D,
        Real.exp (-smallFieldCut4D M (hypercubeOddPert g) A -
                  smallFieldCut4D M (hypercubeEvenPert g) A) ∂γ)|
      ≤ hypercube4DEffConst M * (g ^ 2) ^ 2 := by
  have hneg_meas : Measurable (fun A : Config4D => -A) := continuous_neg.measurable
  have hP3_odd : ∀ A : Config4D,
      smallFieldCut4D M (hypercubeOddPert g) (-A) =
        -smallFieldCut4D M (hypercubeOddPert g) A := by
    intro A
    unfold smallFieldCut4D
    have hiff : (∀ e : Fin 17, euclidNorm3 ((-A) e) ≤ M) ↔
        (∀ e : Fin 17, euclidNorm3 (A e) ≤ M) := by
      constructor <;> intro h e
      · simpa [Pi.neg_apply, euclidNorm3_neg] using h e
      · simpa [Pi.neg_apply, euclidNorm3_neg] using h e
    by_cases hball : ∀ e : Fin 17, euclidNorm3 (A e) ≤ M
    · rw [if_pos (hiff.mpr hball), if_pos hball, hypercubeOddPert_neg]
    · rw [if_neg (mt hiff.mp hball), if_neg hball, neg_zero]
  have hP3_bd : ∀ A : Config4D,
      |smallFieldCut4D M (hypercubeOddPert g) A| ≤ 96 * g ^ 3 * M ^ 3 := by
    intro A
    unfold smallFieldCut4D
    by_cases hball : ∀ e : Fin 17, euclidNorm3 (A e) ≤ M
    · rw [if_pos hball]
      exact (hypercube4D_pert_bounds hg hM hgM hball).1
    · rw [if_neg hball, abs_zero]
      positivity
  have hP4_bd : ∀ A : Config4D,
      |smallFieldCut4D M (hypercubeEvenPert g) A| ≤ 291 * g ^ 4 * M ^ 4 := by
    intro A
    unfold smallFieldCut4D
    by_cases hball : ∀ e : Fin 17, euclidNorm3 (A e) ≤ M
    · rw [if_pos hball]
      exact (hypercube4D_pert_bounds hg hM hgM hball).2
    · rw [if_neg hball, abs_zero]
      positivity
  have hmain := multivariable_cubic_cancellation_eff_action_bound
    γ hneg_meas hγ_sym hP3_meas hP4_meas hP3_odd hP3_bd hP4_bd
  have hgM2 : g ^ 2 * M ^ 2 ≤ 1 / 16 := by
    have h1 : 0 ≤ g * M := mul_nonneg (le_of_lt hg) hM
    nlinarith [show (g * M) ^ 2 = g ^ 2 * M ^ 2 by ring]
  have hcubic_sq : (96 * g ^ 3 * M ^ 3) ^ 2 / 2 ≤ 288 * g ^ 4 * M ^ 4 := by
    have hrew : (96 * g ^ 3 * M ^ 3) ^ 2 / 2 = 4608 * (g ^ 2 * M ^ 2) * (g ^ 4 * M ^ 4) := by ring
    rw [hrew]
    have hg4M4_nn : 0 ≤ g ^ 4 * M ^ 4 := by positivity
    nlinarith
  have hfinal : 291 * g ^ 4 * M ^ 4 + (96 * g ^ 3 * M ^ 3) ^ 2 / 2 ≤
      hypercube4DEffConst M * (g ^ 2) ^ 2 := by
    unfold hypercube4DEffConst
    linarith [show 579 * M ^ 4 * (g ^ 2) ^ 2 = (291 + 288) * g ^ 4 * M ^ 4 by ring]
  exact le_trans hmain hfinal

/-- **Summability of the 4D Hypercube Cubic-Cancelled `SU(2)` RG Error:**
    Plugs `C_4D(M) = 579 * M⁴` directly into `BalabanSmallLargeFieldRG.summable_balabanErr`
    for 4D `SU(2)` (`b₀ = ymBeta0 2 = 11 / (24 π²)`). -/
theorem su2_4d_hypercube_cubic_cancelled_rg_summable
    {M C_lf c_lf g₀Sq : ℝ}
    (hc_lf : 0 < c_lf) (hg : 0 < g₀Sq) :
    Summable (balabanErr (hypercube4DEffConst M) C_lf c_lf (ymBeta0 2) g₀Sq) :=
  summable_balabanErr hc_lf ymBeta0_two_pos hg

/-- **4D Hypercube Cubic-Cancelled `SU(2)` RG Step → Continuum Mass-Gap Survival:**
    Combines the 4D hypercube (24 plaquettes, 17 physical `SU(2)` links = 51 modes)
    cubic-cancelled `O(g_k⁴)` small-field constant `hypercube4DEffConst M = 579 * M⁴`
    with `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival (N := 2)`.
    Alignment note (2026-12-03): `m` and `ε` are arbitrary real sequences and the conclusion
    is the generic real-sequence bound of `suN_balaban_continuum_mass_gap_survival`, which
    holds for every value of the error constants; no Wilson-measure mass enters, so
    "mass-gap survival" names that implication, not a property of the 4D theory. -/
theorem su2_4d_hypercube_rg_mass_gap_survival
    {M C_lf c_lf g₀Sq : ℝ}
    (hc_lf : 0 < c_lf) (hg : 0 < g₀Sq) :
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀,
        balabanErr (hypercube4DEffConst M) C_lf c_lf (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      ∀ (m ε : ℕ → ℝ),
        0 < m k₀ →
        (∀ k : ℕ, 0 ≤ ε k) →
        (∀ k : ℕ,
          ε k ≤ balabanErr (hypercube4DEffConst M) C_lf c_lf (ymBeta0 2) g₀Sq k) →
        (∀ k : ℕ, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k :=
  suN_balaban_continuum_mass_gap_survival (by decide : 1 ≤ 2) hc_lf hg

-- ============================================================================
-- Section 5: Axiom Audit
-- ============================================================================

#print axioms hypercube4D_gauge_fixed_coercivity
#print axioms hypercube4D_quad_action_coercivity
#print axioms su2_plaquette_bch_even_odd_bounds
#print axioms cosh_le_exp_half_sq
#print axioms odd_parity_cubic_cancellation_log_bound
#print axioms multivariable_cubic_cancellation_eff_action_bound
#print axioms su2_4d_hypercube_cubic_cancelled_eff_action_bound
#print axioms su2_4d_hypercube_cubic_cancelled_rg_summable
#print axioms su2_4d_hypercube_rg_mass_gap_survival

end MathIR.YM.SU24DHypercubeCoercivityAndCubicCancellationRG
