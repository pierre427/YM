/-
  MathIR/YM/FourDimBlockGaussianFluctuationBridge.lean
  ----------------------------------------------------
  Explicit 4D Open `2^4` Hypercube Block (`16` Vertices, `32` Links, `24` Plaquettes),
  Axial Maximal Spanning Tree (`15` Tree Links, `17` Gauge-Fixed Physical Links),
  Exact Walsh–Hadamard Spectral Decomposition of the 4D `2^4` Faddeev–Popov Laplacian
  `d₀ᵀ d₀` (`{0¹, 2⁴, 4⁶, 6⁴, 8¹}`, `λ_min = 2`, `det' = 679477248`, `tr = 64`),
  Exact Rational `L D Lᵀ` Certification of the `17 × 17` Gauge-Fixed Quadratic Fluctuation
  Hessian `H₁₇ = d₁_physᵀ d₁_phys` (`det H₁₇ = 82944`, `tr H₁₇ = 51`, strict positive
  definiteness with certified spectral lower bound `λ_min(H₁₇) ≥ 12 / 179 > 0`), and
  Exact Finite-Dimensional Gaussian Fluctuation Integral & 1-Loop Log-Det Effective Action
  Shift (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero `native_decide`,
  zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

  Addresses Priorities C and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D — Gap 1: 4D `2^4` block gauge-fixed Gaussian fluctuation operator):
  - Constructs the concrete 4D open `2^4` hypercube block `openBlock2x2x2x2 : FiniteLattice`
    with `V = 16`, `E = 32`, `P = 24` and proves `plaqClosed` and the exact cochain identity
    `openBlockD1 * openBlockD0 = 0` directly from `SU2WeakCouplingClosure.latticeD1_mul_latticeD0_eq_zero`.
  - Constructs the explicit axial maximal spanning tree `openBlockRootedForest` (`15` tree
    links, `17` gauge-fixed physical cotree links), connecting directly to
    `SU2MaximalTreeAndExact2DWilson.RootedForest.toTreeGaugeFixing` and
    `wilsonZ_maximalTree_reduction`.
  - Proves the complete exact spectrum of the 4D `2^4` Faddeev–Popov Laplacian
    `openBlockFPLaplacian := openBlockD0ᵀ * openBlockD0` via the exact orthogonal
    Walsh–Hadamard diagonalization `L₀ * W = W * diag(2 * popcount4 k)`:
    * exact eigenvalues `{0¹, 2⁴, 4⁶, 6⁴, 8¹}` and characteristic polynomial
      `det(λ I - L₀) = λ (λ - 2)⁴ (λ - 4)⁶ (λ - 6)⁴ (λ - 8)`,
    * exact nonzero spectral gap `λ_min = 2` on mean-zero functions with explicit sharpness witness,
    * exact trace `tr L₀ = 64` and exact pseudo-determinant `det' L₀ = 679477248`.
  - Constructs the `17 × 17` gauge-fixed physical fluctuation Hessian
    `openBlockHessian17 := openBlockD1Physᵀ * openBlockD1Phys`, certifies its exact
    unit lower-triangular `L D Lᵀ` factorization (`openBlockHessian17 = L₁₇ * diag(D₁₇) * L₁₇ᵀ`)
    and upper-triangular inverse `V₁₇ = (L₁₇ᵀ)⁻¹`, and proves:
    * exact determinant `det H₁₇ = 82944` and exact trace `tr H₁₇ = 51`,
    * certified spectral lower bound `(12 / 179) * ‖v‖₂² ≤ ⟨v, H₁₇ v⟩` (`12 / 179 = 1 / Tr(H₁₇⁻¹)`),
    * strict positive-definiteness `∀ v ≠ 0, 0 < ⟨v, H₁₇ v⟩` and 3-color `su(2)` coercivity.
  - Proves the general `n`-dimensional Gaussian integral formula `integral_gaussian_ldlt`
    and `neg_log_integral_gaussian_ldlt` for any `L D Lᵀ`-factored positive-definite matrix
    via Mathlib's `integral_gaussian`, `measurePreserving_piFinSuccAbove`, and
    `Measure.addHaar_preimage_linearEquiv`, specializes it to `openBlockHessian17` (both
    single-color `17` modes and 3-color `su(2)` `51` modes), and proves the exact
    Faddeev–Popov determinant and 1-loop log-det effective action shift identities:
    * `(3522410053632 : ℝ) * 16 = det H₁₇ * det' (d₀ᵀ d₀)`,
    * `(1/2) log(det H₁₇) = (1/2) log(3522410053632) - (1/2) log(det'(d₀ᵀ d₀)) + (1/2) log 16`,
    * exact `L = 2` periodic momentum-grid propagator sum `I₂ = 865 / 36864` and
      `-(11 / 3) * I₂ = -9515 / 110592`.

  `what_it_does_not_establish`:
  - Does NOT derive the full asymptotic-freedom 1-loop beta-function coefficient
    `b₀ = 11 / (24 π²)` in the thermodynamic `L → ∞` limit from the full interacting
    4D `SU(2)` block-spin renormalization-group measure; this module establishes the exact
    finite-volume `2^4` block Gaussian fluctuation operator, its certified positivity and
    determinant, and the finite-block Gaussian integral / Faddeev–Popov log-det identities.
  - Does NOT treat non-Gaussian (cubic/quartic BCH and Haar-measure Jacobian) interactions
    or large-field polymer remainders on the `2^4` block (handled separately in the small-field
    BCH and large-field suppression bridges).
  - Does NOT establish the infinite-volume (`L → ∞`) limit, continuum limit (`a ↓ 0`), or
    mass gap of 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2WeakCouplingFullChainClosureBridge

set_option maxHeartbeats 800000

open scoped BigOperators Matrix
open Matrix MeasureTheory
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2WeakCouplingClosure

namespace MathIR.YM.FourDimBlockGaussianFluctuation

-- ============================================================================
-- Section 1: Explicit 4D Open `2^4` Hypercube Block & Axial Maximal Tree
-- ============================================================================

/-- Insert a `0` bit at position `μ ∈ {0,1,2,3}` into a 3-bit integer `r ∈ {0..7}`,
    producing the source vertex `v ∈ {0..15}` of an edge in direction `μ`. -/
def openBlockSrcNat (e : ℕ) : ℕ :=
  let μ := e / 8
  let r := e % 8
  let lo := r % (2 ^ μ)
  let hi := r / (2 ^ μ)
  lo + hi * (2 ^ (μ + 1))

/-- Destination vertex `v + 2^μ` of edge `e` in direction `μ = e / 8`. -/
def openBlockDstNat (e : ℕ) : ℕ :=
  openBlockSrcNat e + 2 ^ (e / 8)

/-- Source vertex of edge `e : Fin 32` in the 4D open `2^4` hypercube block. -/
def openBlockSrc (e : Fin 32) : Fin 16 :=
  ⟨openBlockSrcNat e.val, by
    have he : e.val < 32 := e.isLt
    revert he
    generalize e.val = n
    intro hn
    have : ∀ k < 32, openBlockSrcNat k < 16 := by decide
    exact this n hn⟩

/-- Destination vertex of edge `e : Fin 32` in the 4D open `2^4` hypercube block. -/
def openBlockDst (e : Fin 32) : Fin 16 :=
  ⟨openBlockDstNat e.val, by
    have he : e.val < 32 := e.isLt
    revert he
    generalize e.val = n
    intro hn
    have : ∀ k < 32, openBlockDstNat k < 16 := by decide
    exact this n hn⟩

/-- Direction `μ ∈ {0,1,2,3}` of edge `e : Fin 32`. -/
def openBlockEdgeDir (e : Fin 32) : Fin 4 :=
  ⟨e.val / 8, by omega⟩

/-- Encode a directed edge `(v, μ)` (where bit `μ` of `v` is `0`) back to `Fin 32`. -/
def openBlockEdgeOf (v : ℕ) (μ : ℕ) : Fin 32 :=
  let lo := v % (2 ^ μ)
  let hi := v / (2 ^ (μ + 1))
  let r := lo + hi * (2 ^ μ)
  ⟨(μ * 8 + r) % 32, Nat.mod_lt _ (by decide)⟩

/-- The 6 ordered coordinate plane pairs `(μ, ν)` with `μ < ν` in 4D. -/
def plaqPlanePair (idx : ℕ) : ℕ × ℕ :=
  match idx with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | _ => (2, 3)

/-- The two remaining transverse coordinates for plane pair `idx ∈ {0..5}`. -/
def plaqOtherCoords (idx : ℕ) : ℕ × ℕ :=
  match idx with
  | 0 => (2, 3)
  | 1 => (1, 3)
  | 2 => (1, 2)
  | 3 => (0, 3)
  | 4 => (0, 2)
  | _ => (0, 1)

/-- Base vertex `v₀₀` (with bits `μ = 0, ν = 0`) of plaquette `p : Fin 24`. -/
def openBlockPlaqBaseNat (p : Fin 24) : ℕ :=
  let idx := p.val / 4
  let ab := p.val % 4
  let (d0, d1) := plaqOtherCoords idx
  (ab % 2) * (2 ^ d0) + ((ab / 2) % 2) * (2 ^ d1)

/-- The 4 ordered boundary links of plaquette `p : Fin 24`. -/
def openBlockPlaqEdges (p : Fin 24) (k : Fin 4) : Fin 32 :=
  let idx := p.val / 4
  let (μ, ν) := plaqPlanePair idx
  let v00 := openBlockPlaqBaseNat p
  let v10 := v00 + 2 ^ μ
  let v01 := v00 + 2 ^ ν
  match k.val with
  | 0 => openBlockEdgeOf v00 μ
  | 1 => openBlockEdgeOf v10 ν
  | 2 => openBlockEdgeOf v01 μ
  | _ => openBlockEdgeOf v00 ν

/-- Orientation signs `(+1, +1, -1, -1)` around every plaquette `p : Fin 24`. -/
def openBlockPlaqSigns (_p : Fin 24) (k : Fin 4) : Bool :=
  k.val < 2

/-- **Explicit 4D Open `2^4` Hypercube Block (`FiniteLattice` instance):**
    `V = 16` vertices `{0,1}⁴`, `E = 32` directed links, `P = 24` closed oriented plaquettes. -/
def openBlock2x2x2x2 : FiniteLattice where
  V := 16
  E := 32
  P := 24
  src := openBlockSrc
  dst := openBlockDst
  plaqEdges := openBlockPlaqEdges
  plaqSigns := openBlockPlaqSigns
  plaqClosed := by decide

/-- Bit-weight (Hamming weight / popcount) of a vertex `v : Fin 16` in `{0,1}⁴`. -/
def popcount4 (v : Fin 16) : ℕ :=
  (v.val % 2) + ((v.val / 2) % 2) + ((v.val / 4) % 2) + ((v.val / 8) % 2)

/-- Axial maximal spanning tree predicate on the 32 links of `openBlock2x2x2x2`:
    link `e` in direction `μ` is in the axial tree iff all coordinates strictly above `μ`
    in `src e` vanish (`(src e) / 2^(μ + 1) = 0`). -/
def isOpenBlockTreeEdge (e : Fin 32) : Bool :=
  (openBlockSrc e).val / (2 ^ ((openBlockEdgeDir e).val + 1)) == 0

/-- Exact count of axial spanning tree links: `1 + 2 + 4 + 8 = 15 = V - 1`. -/
theorem openBlockTree_card :
    (Finset.univ.filter (fun e : Fin 32 => isOpenBlockTreeEdge e = true)).card = 15 := by
  decide

/-- Exact count of gauge-fixed physical (cotree) links: `32 - 15 = 17`. -/
theorem openBlockCotree_card :
    (Finset.univ.filter (fun e : Fin 32 => isOpenBlockTreeEdge e = false)).card = 17 := by
  decide

/-- Raw incoming axial tree edge for every nonzero vertex `v : Fin 16`. -/
def openBlockParentEdgeRaw (v : Fin 16) : Option (Fin 32) :=
  if 8 ≤ v.val then some (openBlockEdgeOf (v.val - 8) 3)
  else if 4 ≤ v.val then some (openBlockEdgeOf (v.val - 4) 2)
  else if 2 ≤ v.val then some (openBlockEdgeOf (v.val - 2) 1)
  else if 1 ≤ v.val then some (openBlockEdgeOf (v.val - 1) 0)
  else none

lemma openBlockParentEdgeRaw_isTree :
    ∀ (v : Fin 16) (e : Fin 32),
      openBlockParentEdgeRaw v = some e → isOpenBlockTreeEdge e = true := by
  decide

lemma openBlockParentEdgeRaw_spec :
    ∀ (v : Fin 16) (e : Fin 32),
      isOpenBlockTreeEdge e = true →
        (openBlockParentEdgeRaw v = some e ↔ openBlockDst e = v) := by
  decide

/-- Unique incoming axial tree edge for every nonzero vertex `v : Fin 16`,
    and `none` for the root `v = 0`. -/
def openBlockParentEdge (v : Fin 16) :
    Option {e : Fin 32 // isOpenBlockTreeEdge e = true} :=
  match h : openBlockParentEdgeRaw v with
  | none => none
  | some e => some ⟨e, openBlockParentEdgeRaw_isTree v e h⟩

/-- **Constructive `RootedForest` on `openBlock2x2x2x2`:**
    Certifies that the 15 axial tree links form a rooted spanning tree of depth `popcount4`,
    connecting directly to `SU2MaximalTreeAndExact2DWilson.RootedForest.toTreeGaugeFixing`
    and `wilsonZ_maximalTree_reduction`. -/
def openBlockRootedForest :
    RootedForest openBlock2x2x2x2 (fun e => isOpenBlockTreeEdge e = true) where
  depth := popcount4
  parentEdge := openBlockParentEdge
  parentEdge_spec := by
    intro v ⟨e, he⟩
    change openBlockParentEdge v = some ⟨e, he⟩ ↔ openBlockDst e = v
    rw [← openBlockParentEdgeRaw_spec v e he]
    unfold openBlockParentEdge
    split
    · rename_i h
      simp [h]
    · rename_i e' h
      simp [h]
  depth_lt := by
    intro ⟨e, he⟩
    change popcount4 (openBlockSrc e) < popcount4 (openBlockDst e)
    revert e he
    decide

/-- Explicit enumeration of the 17 gauge-fixed physical (cotree) link indices in `Fin 32`. -/
def openBlockPhysEdgeVal : Fin 17 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 20, 21, 22, 23]

/-- Embedding `Fin 17 ↪ Fin 32` of the 17 gauge-fixed physical link variables. -/
def openBlockPhysEdge : Fin 17 ↪ Fin 32 where
  toFun i := ⟨openBlockPhysEdgeVal i, by revert i; decide⟩
  inj' := by decide

theorem openBlockPhysEdge_is_cotree (i : Fin 17) :
    isOpenBlockTreeEdge (openBlockPhysEdge i) = false := by
  revert i; decide

theorem openBlockPhysEdge_surj_cotree (e : Fin 32) (he : isOpenBlockTreeEdge e = false) :
    ∃ i : Fin 17, openBlockPhysEdge i = e := by
  revert e he; decide

-- ============================================================================
-- Section 2: Exact Spectrum of the 4D `2^4` Faddeev–Popov Laplacian `d₀ᵀ d₀`
-- ============================================================================

noncomputable section

/-- Canonical coboundary matrix `d₀ : Matrix (Fin 32) (Fin 16) ℝ` on `openBlock2x2x2x2`. -/
def openBlockD0 : Matrix (Fin 32) (Fin 16) ℝ :=
  latticeD0 openBlock2x2x2x2

/-- Canonical plaquette-curl matrix `d₁ : Matrix (Fin 24) (Fin 32) ℝ` on `openBlock2x2x2x2`. -/
def openBlockD1 : Matrix (Fin 24) (Fin 32) ℝ :=
  latticeD1 openBlock2x2x2x2

/-- Exact cochain identity `d₁ * d₀ = 0` on `openBlock2x2x2x2`. -/
theorem openBlockD1_mul_openBlockD0_eq_zero : openBlockD1 * openBlockD0 = 0 :=
  latticeD1_mul_latticeD0_eq_zero openBlock2x2x2x2

/-- 4D `2^4` Faddeev–Popov scalar Laplacian `L₀ = d₀ᵀ * d₀ : Matrix (Fin 16) (Fin 16) ℝ`. -/
def openBlockFPLaplacian : Matrix (Fin 16) (Fin 16) ℝ :=
  openBlockD0ᵀ * openBlockD0

/-- Integer coboundary matrix `d₀` on `openBlock2x2x2x2` for fast kernel verification. -/
def openBlockD0Int : Matrix (Fin 32) (Fin 16) ℤ :=
  fun e v => (if openBlockSrc e = v then (-1 : ℤ) else 0) +
             (if openBlockDst e = v then (1 : ℤ) else 0)

/-- Integer Faddeev–Popov Laplacian `L₀ = d₀ᵀ * d₀` on `Fin 16`. -/
def openBlockFPLaplacianInt : Matrix (Fin 16) (Fin 16) ℤ :=
  openBlockD0Intᵀ * openBlockD0Int

/-- Integer Walsh–Hadamard matrix `H_{x, k} = (-1)^(popcount(x &&& k))` on `{0,1}⁴`. -/
def walshHadamard4Int : Matrix (Fin 16) (Fin 16) ℤ :=
  fun x k =>
    let bits := (x.val % 2) * (k.val % 2) +
                ((x.val / 2) % 2) * ((k.val / 2) % 2) +
                ((x.val / 4) % 2) * ((k.val / 4) % 2) +
                ((x.val / 8) % 2) * ((k.val / 8) % 2)
    if bits % 2 = 0 then 1 else -1

/-- Normalized orthogonal Walsh–Hadamard matrix `W = (1 / 4) * H` on `Fin 16`. -/
def walshHadamard4 : Matrix (Fin 16) (Fin 16) ℝ :=
  fun x k => (walshHadamard4Int x k : ℝ) / 4

lemma openBlockD0_eq_cast (e : Fin 32) (v : Fin 16) :
    openBlockD0 e v = (openBlockD0Int e v : ℝ) := by
  unfold openBlockD0 latticeD0 openBlockD0Int openBlock2x2x2x2
  dsimp only
  split_ifs <;> norm_num

lemma openBlockFPLaplacian_eq_cast (x y : Fin 16) :
    openBlockFPLaplacian x y = (openBlockFPLaplacianInt x y : ℝ) := by
  unfold openBlockFPLaplacian openBlockFPLaplacianInt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, openBlockD0_eq_cast, Int.cast_sum,
    Int.cast_mul]

lemma walshHadamard4Int_symm : walshHadamard4Intᵀ = walshHadamard4Int := by
  ext x k
  revert x k
  decide

lemma walshHadamard4Int_mul_self :
    ∀ x y : Fin 16, (∑ k : Fin 16, walshHadamard4Int x k * walshHadamard4Int k y) =
      if x = y then 16 else 0 := by
  decide

lemma openBlockFPLaplacianInt_mul_walsh :
    ∀ x k : Fin 16,
      (∑ y : Fin 16, openBlockFPLaplacianInt x y * walshHadamard4Int y k) =
        walshHadamard4Int x k * (2 * (popcount4 k : ℤ)) := by
  decide

/-- Symmetry of the normalized Walsh–Hadamard matrix `Wᵀ = W`. -/
theorem walshHadamard4_symm : walshHadamard4ᵀ = walshHadamard4 := by
  ext x k
  simp only [Matrix.transpose_apply, walshHadamard4]
  have h := congrFun (congrFun walshHadamard4Int_symm x) k
  simp only [Matrix.transpose_apply] at h
  rw [h]

/-- Exact orthogonality `W * W = 1` of the 4D Walsh–Hadamard matrix. -/
theorem walshHadamard4_mul_self : walshHadamard4 * walshHadamard4 = 1 := by
  ext x y
  simp only [Matrix.mul_apply, walshHadamard4, Matrix.one_apply]
  have hsum :
      (∑ k : Fin 16, ((walshHadamard4Int x k : ℝ) / 4) * ((walshHadamard4Int k y : ℝ) / 4)) =
        ((∑ k : Fin 16, walshHadamard4Int x k * walshHadamard4Int k y : ℤ) : ℝ) / 16 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hsum, walshHadamard4Int_mul_self x y]
  split_ifs <;> norm_num

/-- **Exact Orthogonal Diagonalization of the 4D `2^4` Faddeev–Popov Laplacian `d₀ᵀ d₀`:**
    `L₀ * W = W * diag(2 * popcount4 k)`. -/
theorem openBlockFPLaplacian_diagonalization :
    openBlockFPLaplacian * walshHadamard4 =
      walshHadamard4 * Matrix.diagonal (fun k : Fin 16 => (2 * popcount4 k : ℝ)) := by
  ext x k
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, openBlockFPLaplacian_eq_cast, walshHadamard4]
  have hsum :
      (∑ y : Fin 16, (openBlockFPLaplacianInt x y : ℝ) * ((walshHadamard4Int y k : ℝ) / 4)) =
        ((∑ y : Fin 16, openBlockFPLaplacianInt x y * walshHadamard4Int y k : ℤ) : ℝ) / 4 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [hsum, openBlockFPLaplacianInt_mul_walsh x k]
  push_cast
  ring

/-- **Exact Eigenvalue Multiplicities `{0¹, 2⁴, 4⁶, 6⁴, 8¹}` of `d₀ᵀ d₀`:** -/
theorem openBlockFP_eigenvalue_multiplicities :
    (Finset.univ.filter (fun k : Fin 16 => 2 * popcount4 k = 0)).card = 1 ∧
    (Finset.univ.filter (fun k : Fin 16 => 2 * popcount4 k = 2)).card = 4 ∧
    (Finset.univ.filter (fun k : Fin 16 => 2 * popcount4 k = 4)).card = 6 ∧
    (Finset.univ.filter (fun k : Fin 16 => 2 * popcount4 k = 6)).card = 4 ∧
    (Finset.univ.filter (fun k : Fin 16 => 2 * popcount4 k = 8)).card = 1 := by
  decide

/-- **Exact Characteristic Polynomial of the 4D `2^4` Faddeev–Popov Laplacian `d₀ᵀ d₀`:**
    `det(λ I - d₀ᵀ d₀) = λ * (λ - 2)⁴ * (λ - 4)⁶ * (λ - 6)⁴ * (λ - 8)`. -/
theorem openBlockFPLaplacian_charpoly (lam : ℝ) :
    (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian).det =
      lam * (lam - 2) ^ 4 * (lam - 4) ^ 6 * (lam - 6) ^ 4 * (lam - 8) := by
  have hconj :
      walshHadamard4 * (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian) *
          walshHadamard4 =
        Matrix.diagonal (fun k : Fin 16 => lam - (2 * popcount4 k : ℝ)) := by
    have hL :
        walshHadamard4 * openBlockFPLaplacian * walshHadamard4 =
          Matrix.diagonal (fun k : Fin 16 => (2 * popcount4 k : ℝ)) := by
      rw [Matrix.mul_assoc, openBlockFPLaplacian_diagonalization, ← Matrix.mul_assoc,
        walshHadamard4_mul_self, Matrix.one_mul]
    calc
      walshHadamard4 * (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian) *
            walshHadamard4
          = lam • (walshHadamard4 * walshHadamard4) -
              walshHadamard4 * openBlockFPLaplacian * walshHadamard4 := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) -
            Matrix.diagonal (fun k : Fin 16 => (2 * popcount4 k : ℝ)) := by
            rw [walshHadamard4_mul_self, hL]
      _ = Matrix.diagonal (fun k : Fin 16 => lam - (2 * popcount4 k : ℝ)) := by
            ext i j
            by_cases hij : i = j <;> simp [hij]
  have hdetW : walshHadamard4.det * walshHadamard4.det = 1 := by
    rw [← Matrix.det_mul, walshHadamard4_mul_self, Matrix.det_one]
  have hdet_eq :
      (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian).det =
        ∏ k : Fin 16, (lam - (2 * popcount4 k : ℝ)) := by
    have h := congrArg Matrix.det hconj
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
    calc
      (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian).det
          = (walshHadamard4.det * walshHadamard4.det) *
              (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian).det := by
            rw [hdetW, one_mul]
      _ = walshHadamard4.det *
            (lam • (1 : Matrix (Fin 16) (Fin 16) ℝ) - openBlockFPLaplacian).det *
            walshHadamard4.det := by ring
      _ = ∏ k : Fin 16, (lam - (2 * popcount4 k : ℝ)) := h
  rw [hdet_eq]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [popcount4]
  norm_num
  ring

/-- **Exact Trace of the 4D `2^4` Faddeev–Popov Laplacian `d₀ᵀ d₀`: `tr(d₀ᵀ d₀) = 64`.** -/
theorem openBlockFPLaplacian_trace : openBlockFPLaplacian.trace = 64 := by
  have htr_int : (∑ x : Fin 16, openBlockFPLaplacianInt x x) = 64 := by decide
  unfold Matrix.trace Matrix.diag
  simp_rw [openBlockFPLaplacian_eq_cast]
  rw [← Int.cast_sum, htr_int]
  norm_num

/-- Exact pseudo-determinant `det'(d₀ᵀ d₀)` = product of the 15 nonzero eigenvalues of `d₀ᵀ d₀`. -/
def openBlockFPPseudoDet : ℝ :=
  ∏ k ∈ Finset.univ.erase (0 : Fin 16), (2 * popcount4 k : ℝ)

/-- **Exact Pseudo-Determinant of `d₀ᵀ d₀`: `det'(d₀ᵀ d₀) = 2⁴ * 4⁶ * 6⁴ * 8¹ = 679477248`.** -/
theorem openBlockFPPseudoDet_eq : openBlockFPPseudoDet = 679477248 := by
  unfold openBlockFPPseudoDet
  have hnat : (∏ k ∈ Finset.univ.erase (0 : Fin 16), (2 * popcount4 k)) = 679477248 := by
    decide
  have hcast :
      (∏ k ∈ Finset.univ.erase (0 : Fin 16), (2 * popcount4 k : ℝ)) =
        ((∏ k ∈ Finset.univ.erase (0 : Fin 16), (2 * popcount4 k) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ => by push_cast; ring
  rw [hcast, hnat]
  norm_num

/-- Exact Parseval identity for the orthogonal Walsh–Hadamard transform on `Fin 16`. -/
lemma walshHadamard4_parseval (f : Fin 16 → ℝ) :
    ∑ k : Fin 16, (walshHadamard4.mulVec f k) ^ 2 = ∑ x : Fin 16, (f x) ^ 2 := by
  calc
    ∑ k : Fin 16, (walshHadamard4.mulVec f k) ^ 2
        = dotProduct (walshHadamard4.mulVec f) (walshHadamard4.mulVec f) := by
          simp [dotProduct, sq]
    _ = dotProduct (vecMul f walshHadamard4ᵀ) (walshHadamard4.mulVec f) := by
          rw [vecMul_transpose]
    _ = dotProduct f (walshHadamard4ᵀ.mulVec (walshHadamard4.mulVec f)) := by
          rw [← dotProduct_mulVec]
    _ = dotProduct f ((walshHadamard4 * walshHadamard4).mulVec f) := by
          rw [walshHadamard4_symm, mulVec_mulVec]
    _ = ∑ x : Fin 16, (f x) ^ 2 := by
          rw [walshHadamard4_mul_self, one_mulVec]
          simp [dotProduct, sq]

/-- Exact spectral quadratic-form expansion of `openBlockFPLaplacian` in the Walsh–Hadamard basis. -/
theorem openBlockFPLaplacian_quadForm (f : Fin 16 → ℝ) :
    dotProduct f (openBlockFPLaplacian.mulVec f) =
      ∑ k : Fin 16, (2 * popcount4 k : ℝ) * (walshHadamard4.mulVec f k) ^ 2 := by
  have hL :
      openBlockFPLaplacian =
        walshHadamard4 * Matrix.diagonal (fun k : Fin 16 => (2 * popcount4 k : ℝ)) *
          walshHadamard4 := by
    calc
      openBlockFPLaplacian = openBlockFPLaplacian * (walshHadamard4 * walshHadamard4) := by
            rw [walshHadamard4_mul_self, Matrix.mul_one]
      _ = (openBlockFPLaplacian * walshHadamard4) * walshHadamard4 := by
            rw [Matrix.mul_assoc]
      _ = walshHadamard4 * Matrix.diagonal (fun k : Fin 16 => (2 * popcount4 k : ℝ)) *
            walshHadamard4 := by
            rw [openBlockFPLaplacian_diagonalization]
  rw [hL, ← mulVec_mulVec, ← mulVec_mulVec, ← walshHadamard4_symm, dotProduct_mulVec,
    vecMul_transpose, walshHadamard4_symm]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Exact Nonzero Spectral Gap `λ_min = 2` of the 4D `2^4` Faddeev–Popov Laplacian `d₀ᵀ d₀`:**
    For every mean-zero scalar field `f : Fin 16 → ℝ` (`∑ x, f x = 0`),
    `2 * ∑ x, (f x)² ≤ ⟨f, (d₀ᵀ d₀) f⟩`. -/
theorem openBlockFPLaplacian_spectral_gap (f : Fin 16 → ℝ)
    (hmean : ∑ x : Fin 16, f x = 0) :
    2 * (∑ x : Fin 16, (f x) ^ 2) ≤ dotProduct f (openBlockFPLaplacian.mulVec f) := by
  rw [openBlockFPLaplacian_quadForm, ← walshHadamard4_parseval]
  have hzero_mode : walshHadamard4.mulVec f 0 = 0 := by
    simp only [mulVec, dotProduct, walshHadamard4]
    have hone : ∀ x : Fin 16, walshHadamard4Int 0 x = 1 := by decide
    have hsym : ∀ x : Fin 16, (walshHadamard4Int 0 x : ℝ) / 4 * f x = (1 / 4 : ℝ) * f x := by
      intro x
      rw [hone x]
      norm_num
    simp_rw [hsym]
    rw [← Finset.mul_sum, hmean, mul_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k = 0
  · subst hk
    simp [hzero_mode]
  · have hge2 : (2 : ℝ) ≤ (2 * popcount4 k : ℝ) := by
      have hpos : 1 ≤ popcount4 k := by
        revert k hk; decide
      have hnat : 2 ≤ 2 * popcount4 k := by omega
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hge2 (sq_nonneg _)

/-- **Sharpness Witness for `λ_min(d₀ᵀ d₀) = 2`:**
    `f(x) = (-1)^(x₀)` is mean-zero, has `‖f‖₂² = 16 > 0`, and achieves exact equality
    `⟨f, (d₀ᵀ d₀) f⟩ = 2 * ‖f‖₂²`. -/
theorem openBlockFPLaplacian_spectral_gap_sharp :
    ∃ f : Fin 16 → ℝ,
      (∑ x : Fin 16, f x = 0) ∧
      (0 < ∑ x : Fin 16, (f x) ^ 2) ∧
      dotProduct f (openBlockFPLaplacian.mulVec f) = 2 * (∑ x : Fin 16, (f x) ^ 2) := by
  refine ⟨fun x => (walshHadamard4Int x 1 : ℝ), ?_, ?_, ?_⟩
  · have h : (∑ x : Fin 16, walshHadamard4Int x 1) = 0 := by decide
    rw [← Int.cast_sum, h, Int.cast_zero]
  · have h : (∑ x : Fin 16, (walshHadamard4Int x 1) ^ 2) = 16 := by decide
    have hcast : (∑ x : Fin 16, (walshHadamard4Int x 1 : ℝ) ^ 2) = 16 := by
      have hs : (∑ x : Fin 16, (walshHadamard4Int x 1 : ℝ) ^ 2) =
          ((∑ x : Fin 16, (walshHadamard4Int x 1) ^ 2 : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun x _ => by push_cast; ring
      rw [hs, h]
      norm_num
    linarith
  · have hL : ∀ x : Fin 16,
        openBlockFPLaplacian.mulVec (fun y => (walshHadamard4Int y 1 : ℝ)) x =
          2 * (walshHadamard4Int x 1 : ℝ) := by
      intro x
      simp only [mulVec, dotProduct, openBlockFPLaplacian_eq_cast]
      have hs : (∑ y : Fin 16, (openBlockFPLaplacianInt x y : ℝ) * (walshHadamard4Int y 1 : ℝ)) =
          ((∑ y : Fin 16, openBlockFPLaplacianInt x y * walshHadamard4Int y 1 : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun y _ => by push_cast; ring
      rw [hs, openBlockFPLaplacianInt_mul_walsh x 1]
      have hp : popcount4 1 = 1 := by decide
      rw [hp]
      push_cast
      ring
    simp only [dotProduct, hL]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

-- ============================================================================
-- Section 3: Gauge-Fixed 17 × 17 Quadratic Fluctuation Hessian `H₁₇`
-- ============================================================================

/-- Gauge-fixed physical curvature matrix `d₁_phys : Matrix (Fin 24) (Fin 17) ℝ` obtained
    by restricting `openBlockD1` to the 17 cotree links (with all 15 tree links set to 0). -/
def openBlockD1Phys : Matrix (Fin 24) (Fin 17) ℝ :=
  fun p i => openBlockD1 p (openBlockPhysEdge i)

/-- **Gauge-Fixed `17 × 17` Quadratic Fluctuation Hessian `H₁₇ = d₁_physᵀ * d₁_phys`.** -/
def openBlockHessian17 : Matrix (Fin 17) (Fin 17) ℝ :=
  openBlockD1Physᵀ * openBlockD1Phys

/-- Exact symmetry of `H₁₇`. -/
theorem openBlockHessian17_isSymm : openBlockHessian17ᵀ = openBlockHessian17 := by
  unfold openBlockHessian17
  rw [transpose_mul, transpose_transpose]

/-- Integer `d₁_phys` matrix for fast kernel verification. -/
def openBlockD1PhysInt : Matrix (Fin 24) (Fin 17) ℤ :=
  fun p i =>
    ∑ k : Fin 4,
      if openBlockPlaqEdges p k = openBlockPhysEdge i then
        (if openBlockPlaqSigns p k then (1 : ℤ) else -1)
      else 0

/-- Integer `17 × 17` Hessian `H₁₇ = d₁_physᵀ * d₁_phys`. -/
def openBlockHessian17Int : Matrix (Fin 17) (Fin 17) ℤ :=
  openBlockD1PhysIntᵀ * openBlockD1PhysInt

lemma openBlockD1Phys_eq_cast (p : Fin 24) (i : Fin 17) :
    openBlockD1Phys p i = (openBlockD1PhysInt p i : ℝ) := by
  unfold openBlockD1Phys openBlockD1 latticeD1 openBlockD1PhysInt openBlock2x2x2x2
  dsimp only
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> norm_num

lemma openBlockHessian17_eq_cast (i j : Fin 17) :
    openBlockHessian17 i j = (openBlockHessian17Int i j : ℝ) := by
  unfold openBlockHessian17 openBlockHessian17Int
  simp only [Matrix.mul_apply, Matrix.transpose_apply, openBlockD1Phys_eq_cast, Int.cast_sum,
    Int.cast_mul]

/-- **Exact Trace of the Gauge-Fixed `17 × 17` Hessian: `tr(H₁₇) = 51`.** -/
theorem openBlockHessian17_trace : openBlockHessian17.trace = 51 := by
  have htr : (∑ i : Fin 17, openBlockHessian17Int i i) = 51 := by decide
  unfold Matrix.trace Matrix.diag
  simp_rw [openBlockHessian17_eq_cast]
  rw [← Int.cast_sum, htr]
  norm_num

/-- Numerators of the 17 diagonal pivots `D₁₇`. -/
def openBlockD17Num : Fin 17 → ℕ :=
  ![3, 3, 7, 3, 16, 20, 6, 29, 68, 41, 96, 5, 6, 3, 35, 51, 24]

/-- Denominators of the 17 diagonal pivots `D₁₇`. -/
def openBlockD17Den : Fin 17 → ℕ :=
  ![1, 1, 3, 1, 7, 9, 5, 12, 29, 17, 41, 4, 5, 2, 24, 35, 17]

/-- Per-column integer denominators `qL(k)` for `L₁₇`. -/
def openBlockL17Den : Fin 17 → ℕ :=
  ![3, 3, 7, 3, 48, 40, 6, 58, 68, 82, 2, 10, 2, 6, 35, 17, 1]

/-- Per-column integer denominators `qV(k)` for `V₁₇ = (L₁₇ᵀ)⁻¹`. -/
def openBlockV17Den : Fin 17 → ℕ :=
  ![1, 1, 3, 1, 21, 18, 5, 24, 29, 34, 41, 8, 10, 4, 24, 140, 34]

/-- Integer numerator matrix `L17Num i k = L₁₇(i, k) * qL(k)`. -/
def openBlockL17Num : Matrix (Fin 17) (Fin 17) ℤ :=
  Matrix.of ![
    ![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, -1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![-1, 0, -1, -1, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, -1, -8, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -3, 0, -24, -24, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 2, 0, 2, -4, 1, 58, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, -2, 0, -2, 4, -1, -10, 68, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 14, -4, 1, -2, 2, 82, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, -14, 4, -1, 2, -2, -14, 2, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, -18, 2, -28, -1, -41, 0, 10, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 18, -2, 4, -33, 7, -1, -2, 2, 0, 0, 0, 0],
    ![0, 0, 0, -1, -7, 11, 1, 1, -1, -41, 0, 5, 0, 6, 0, 0, 0],
    ![0, 0, 0, 1, 7, -11, -1, -1, 1, 7, -1, -1, 1, -1, 35, 0, 0],
    ![0, 0, 0, 0, -21, -3, 2, -1, 1, 41, 0, -5, 0, -1, -1, 17, 0],
    ![0, 0, 0, 0, 21, 3, -2, 1, -1, -7, 1, 1, -1, 0, -6, -3, 1]
  ]

/-- Integer numerator matrix `V17Num i k = V₁₇(i, k) * qV(k)`. -/
def openBlockV17Num : Matrix (Fin 17) (Fin 17) ℤ :=
  Matrix.of ![
    ![1, 0, 1, 0, 8, 2, 2, -4, 4, -6, 6, -2, 2, 0, 0, 0, 0],
    ![0, 1, 1, 0, 1, 7, 2, 5, -5, -1, 1, 1, -1, -1, 5, -5, 1],
    ![0, 0, 3, 0, 3, 3, 3, -9, 9, -5, 5, -3, 3, 0, 0, -35, 7],
    ![0, 0, 0, 1, 7, 7, 2, -1, 1, 7, -7, 1, -1, 1, -5, 5, -1],
    ![0, 0, 0, 0, 21, 3, 3, -3, 3, -13, 13, -3, 3, 0, 0, 35, -7],
    ![0, 0, 0, 0, 0, 18, 3, 0, 0, 0, 0, 2, -2, -2, 10, -10, 2],
    ![0, 0, 0, 0, 0, 0, 5, -4, 4, -6, 6, -4, 4, 0, 0, -70, 14],
    ![0, 0, 0, 0, 0, 0, 0, 24, 5, 1, -1, 4, 1, -1, -1, 29, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 29, -1, 1, 0, 5, 0, -6, -1, 7],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 7, 4, 1, 1, 1, -29, -1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 5, 0, 6, 1, -7],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 2, -2, -2, 58, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, -12, -2, 14],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 24, 2],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 4, 6],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140, 6],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34]
  ]

/-- Exact integer weights `wH(k) = 101873520 * D₁₇(k) / qL(k)²`. -/
def openBlockWH : Fin 17 → ℤ :=
  ![33957840, 33957840, 4851120, 33957840, 101065, 141491, 3395784, 73185, 51660,
    36540, 59633280, 1273419, 30562056, 4244730, 121278, 513648, 143821440]

/-- Exact integer weights `wVL(k) = 101873520 / (qV(k) * qL(k))`. -/
def openBlockWVL : Fin 17 → ℤ :=
  ![33957840, 33957840, 4851120, 33957840, 101065, 141491, 3395784, 73185, 51660,
    36540, 1242360, 1273419, 5093676, 4244730, 121278, 42804, 2996280]

/-- Exact integer weights `wTr(k) = 203747040 / (qV(k)² * D₁₇(k))`. -/
def openBlockWTr : Fin 17 → ℤ :=
  ![67915680, 67915680, 9702240, 67915680, 202130, 282982, 6791568, 146370, 103320,
    73080, 51765, 2546838, 1697892, 8489460, 242556, 7134, 124845]

/-- Real-valued diagonal pivots `D₁₇ : Fin 17 → ℝ`. -/
def openBlockD17 : Fin 17 → ℝ :=
  fun i => (openBlockD17Num i : ℝ) / (openBlockD17Den i : ℝ)

/-- Real-valued unit lower-triangular factor `L₁₇ : Matrix (Fin 17) (Fin 17) ℝ`. -/
def openBlockL17 : Matrix (Fin 17) (Fin 17) ℝ :=
  fun i j => (openBlockL17Num i j : ℝ) / (openBlockL17Den j : ℝ)

/-- Real-valued unit upper-triangular inverse `V₁₇ = (L₁₇ᵀ)⁻¹ : Matrix (Fin 17) (Fin 17) ℝ`. -/
def openBlockV17 : Matrix (Fin 17) (Fin 17) ℝ :=
  fun i j => (openBlockV17Num i j : ℝ) / (openBlockV17Den j : ℝ)

lemma openBlockD17Num_pos : ∀ i : Fin 17, 0 < openBlockD17Num i := by decide
lemma openBlockD17Den_pos : ∀ i : Fin 17, 0 < openBlockD17Den i := by decide
lemma openBlockL17Den_pos : ∀ i : Fin 17, 0 < openBlockL17Den i := by decide
lemma openBlockV17Den_pos : ∀ i : Fin 17, 0 < openBlockV17Den i := by decide

lemma openBlockL17Num_lower : ∀ i j : Fin 17, i < j → openBlockL17Num i j = 0 := by decide
lemma openBlockL17Num_diag : ∀ i : Fin 17, openBlockL17Num i i = (openBlockL17Den i : ℤ) := by
  decide

lemma openBlockD17_prod_int :
    (∏ i : Fin 17, openBlockD17Num i) = 82944 * (∏ i : Fin 17, openBlockD17Den i) := by
  decide

lemma openBlockWH_spec :
    ∀ k : Fin 17,
      openBlockWH k * ((openBlockL17Den k : ℤ) ^ 2 * (openBlockD17Den k : ℤ)) =
        101873520 * (openBlockD17Num k : ℤ) := by
  decide

lemma openBlockWVL_spec :
    ∀ k : Fin 17,
      openBlockWVL k * ((openBlockV17Den k : ℤ) * (openBlockL17Den k : ℤ)) = 101873520 := by
  decide

lemma openBlockWTr_spec :
    ∀ k : Fin 17,
      openBlockWTr k * ((openBlockV17Den k : ℤ) ^ 2 * (openBlockD17Num k : ℤ)) =
        203747040 * (openBlockD17Den k : ℤ) := by
  decide

lemma openBlockHessian17Int_ldlt :
    ∀ i j : Fin 17,
      101873520 * openBlockHessian17Int i j =
        ∑ k : Fin 17, openBlockWH k * openBlockL17Num i k * openBlockL17Num j k := by
  decide

lemma openBlockV17Int_mul_L17T :
    ∀ i j : Fin 17,
      (∑ k : Fin 17, openBlockWVL k * openBlockV17Num i k * openBlockL17Num j k) =
        if i = j then 101873520 else 0 := by
  decide

lemma openBlock_tr_H17_inv_int :
    (∑ i : Fin 17, ∑ j : Fin 17, openBlockWTr j * (openBlockV17Num i j) ^ 2) = 3039226680 := by
  decide

lemma openBlockL17_lowerTriangular : openBlockL17.BlockTriangular OrderDual.toDual := by
  intro i j hij
  have hlt : i < j := hij
  simp only [openBlockL17, openBlockL17Num_lower i j hlt, Int.cast_zero, zero_div]

lemma openBlockL17_diag_one (i : Fin 17) : openBlockL17 i i = 1 := by
  have hden : (openBlockL17Den i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockL17Den_pos i))
  simp only [openBlockL17, openBlockL17Num_diag i, Int.cast_natCast, div_self hden]

lemma openBlockD17_pos (i : Fin 17) : 0 < openBlockD17 i := by
  unfold openBlockD17
  have h1 : (0 : ℝ) < (openBlockD17Num i : ℝ) := Nat.cast_pos.mpr (openBlockD17Num_pos i)
  have h2 : (0 : ℝ) < (openBlockD17Den i : ℝ) := Nat.cast_pos.mpr (openBlockD17Den_pos i)
  exact div_pos h1 h2

/-- **Exact `L D Lᵀ` Factorization of the `17 × 17` Gauge-Fixed Hessian:**
    `H₁₇ = L₁₇ * diag(D₁₇) * L₁₇ᵀ`. -/
theorem openBlockHessian17_eq_ldlt :
    openBlockHessian17 = openBlockL17 * Matrix.diagonal openBlockD17 * openBlockL17ᵀ := by
  ext i j
  rw [openBlockHessian17_eq_cast, Matrix.mul_apply]
  have hterm : ∀ k : Fin 17,
      (openBlockL17 * Matrix.diagonal openBlockD17) i k * openBlockL17ᵀ k j =
        ((openBlockWH k * openBlockL17Num i k * openBlockL17Num j k : ℤ) : ℝ) / 101873520 := by
    intro k
    rw [Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply, openBlockL17, openBlockD17]
    have hLden : (openBlockL17Den k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockL17Den_pos k))
    have hDden : (openBlockD17Den k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockD17Den_pos k))
    have hspec : (openBlockWH k : ℝ) * ((openBlockL17Den k : ℝ) ^ 2 * (openBlockD17Den k : ℝ)) =
        101873520 * (openBlockD17Num k : ℝ) := by
      exact_mod_cast openBlockWH_spec k
    push_cast
    field_simp [hLden, hDden]
    linear_combination -(openBlockL17Num i k : ℝ) * (openBlockL17Num j k : ℝ) * hspec
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, ← openBlockHessian17Int_ldlt i j]
  push_cast
  ring

/-- **Exact Left-Inverse Identity `V₁₇ * L₁₇ᵀ = 1`.** -/
theorem openBlockV17_mul_L17T : openBlockV17 * openBlockL17ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin 17,
      openBlockV17 i k * openBlockL17ᵀ k j =
        ((openBlockWVL k * openBlockV17Num i k * openBlockL17Num j k : ℤ) : ℝ) / 101873520 := by
    intro k
    simp only [Matrix.transpose_apply, openBlockV17, openBlockL17]
    have hVden : (openBlockV17Den k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockV17Den_pos k))
    have hLden : (openBlockL17Den k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockL17Den_pos k))
    have hspec : (openBlockWVL k : ℝ) * ((openBlockV17Den k : ℝ) * (openBlockL17Den k : ℝ)) =
        101873520 := by
      exact_mod_cast openBlockWVL_spec k
    push_cast
    field_simp [hVden, hLden]
    linear_combination -(openBlockV17Num i k : ℝ) * (openBlockL17Num j k : ℝ) * hspec
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, openBlockV17Int_mul_L17T i j]
  split_ifs <;> norm_num

/-- **Exact Determinant of the `17 × 17` Gauge-Fixed Hessian: `det(H₁₇) = 82944`.** -/
theorem openBlockHessian17_det : openBlockHessian17.det = 82944 := by
  rw [openBlockHessian17_eq_ldlt, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_lowerTriangular _ openBlockL17_lowerTriangular, Matrix.det_diagonal]
  simp only [openBlockL17_diag_one, Finset.prod_const_one, one_mul, mul_one, openBlockD17]
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have hden : ((∏ i : Fin 17, openBlockD17Den i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos fun i _ => openBlockD17Den_pos i))
  rw [openBlockD17_prod_int, Nat.cast_mul, mul_div_cancel_right₀ _ hden]
  norm_num

/-- Exact `L D Lᵀ` quadratic-form identity: `⟨v, H₁₇ v⟩ = ∑ k, D₁₇(k) * (L₁₇ᵀ v)_k²`. -/
theorem openBlockHessian17_quadForm_eq_ldlt (v : Fin 17 → ℝ) :
    dotProduct v (openBlockHessian17.mulVec v) =
      ∑ k : Fin 17, openBlockD17 k * (openBlockL17ᵀ.mulVec v k) ^ 2 := by
  rw [openBlockHessian17_eq_ldlt, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  rw [← transpose_transpose openBlockL17, vecMul_transpose, transpose_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- **Certified Spectral Lower Bound on `H₁₇`:**
    `Tr(H₁₇⁻¹) = 179 / 12` yields the exact certified lower bound `λ_min(H₁₇) ≥ 12 / 179 > 0`:
    for every `v : Fin 17 → ℝ`,
    `(12 / 179) * ∑ i, (v i)² ≤ ⟨v, H₁₇ v⟩`. -/
theorem openBlockHessian17_spectral_lower_bound (v : Fin 17 → ℝ) :
    (12 / 179 : ℝ) * (∑ i : Fin 17, (v i) ^ 2) ≤
      dotProduct v (openBlockHessian17.mulVec v) := by
  set w : Fin 17 → ℝ := openBlockL17ᵀ.mulVec v
  have hv : v = openBlockV17.mulVec w := by
    change v = openBlockV17.mulVec (openBlockL17ᵀ.mulVec v)
    rw [mulVec_mulVec, openBlockV17_mul_L17T, one_mulVec]
  have hrow : ∀ i : Fin 17,
      (v i) ^ 2 ≤
        (∑ j : Fin 17, (openBlockV17 i j) ^ 2 / openBlockD17 j) *
          (∑ j : Fin 17, openBlockD17 j * (w j) ^ 2) := by
    intro i
    have hvi : v i = ∑ j : Fin 17,
        (openBlockV17 i j / Real.sqrt (openBlockD17 j)) *
          (Real.sqrt (openBlockD17 j) * w j) := by
      conv_lhs => rw [hv]
      simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (openBlockD17 j) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (openBlockD17_pos j))
      field_simp [hsq]
    rw [hvi]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin 17 => openBlockV17 i j / Real.sqrt (openBlockD17 j))
      (fun j : Fin 17 => Real.sqrt (openBlockD17 j) * w j)
    refine hcs.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt (openBlockD17_pos j).le]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (openBlockD17_pos j).le]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  rw [← Finset.sum_mul] at hsum
  have htr : (∑ i : Fin 17, ∑ j : Fin 17, (openBlockV17 i j) ^ 2 / openBlockD17 j) =
      (179 / 12 : ℝ) := by
    have hterm : ∀ i j : Fin 17,
        (openBlockV17 i j) ^ 2 / openBlockD17 j =
          ((openBlockWTr j * (openBlockV17Num i j) ^ 2 : ℤ) : ℝ) / 203747040 := by
      intro i j
      simp only [openBlockV17, openBlockD17]
      have hVden : (openBlockV17Den j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockV17Den_pos j))
      have hDnum : (openBlockD17Num j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockD17Num_pos j))
      have hDden : (openBlockD17Den j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (openBlockD17Den_pos j))
      have hspec : (openBlockWTr j : ℝ) * ((openBlockV17Den j : ℝ) ^ 2 * (openBlockD17Num j : ℝ)) =
          203747040 * (openBlockD17Den j : ℝ) := by
        exact_mod_cast openBlockWTr_spec j
      push_cast
      field_simp [hVden, hDnum, hDden]
      linear_combination -(openBlockV17Num i j : ℝ) ^ 2 * hspec
    simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, openBlock_tr_H17_inv_int]
    norm_num
  rw [htr, ← openBlockHessian17_quadForm_eq_ldlt v] at hsum
  linarith

/-- **Strict Positive-Definiteness of the `17 × 17` Gauge-Fixed Fluctuation Hessian `H₁₇`:**
    For every nonzero physical fluctuation `v ≠ 0`, `0 < ⟨v, H₁₇ v⟩`. -/
theorem openBlockHessian17_posDef (v : Fin 17 → ℝ) (hv : v ≠ 0) :
    0 < dotProduct v (openBlockHessian17.mulVec v) := by
  have hnorm_pos : 0 < ∑ i : Fin 17, (v i) ^ 2 := by
    have hex : ∃ i : Fin 17, v i ≠ 0 := Function.ne_iff.mp hv
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hlb := openBlockHessian17_spectral_lower_bound v
  linarith

/-- **3-Color `su(2)` Gauge-Fixed Linearized Curvature Coercivity on the `2^4` Block:**
    For every 3-color physical fluctuation `A : Fin 3 → Fin 17 → ℝ`,
    `(12 / 179) * ∑ c, ∑ i, (A c i)² ≤ ∑ c, ∑ p, (d₁_phys *ᵥ A c p)²`. -/
theorem openBlockHessian17_su2_coercivity (A : Fin 3 → Fin 17 → ℝ) :
    (12 / 179 : ℝ) * (∑ c : Fin 3, ∑ i : Fin 17, (A c i) ^ 2) ≤
      ∑ c : Fin 3, ∑ p : Fin 24, (openBlockD1Phys.mulVec (A c) p) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have hquad :
      ∑ p : Fin 24, (openBlockD1Phys.mulVec (A c) p) ^ 2 =
        dotProduct (A c) (openBlockHessian17.mulVec (A c)) := by
    calc
      ∑ p : Fin 24, (openBlockD1Phys.mulVec (A c) p) ^ 2
          = dotProduct (openBlockD1Phys.mulVec (A c)) (openBlockD1Phys.mulVec (A c)) := by
            simp [dotProduct, sq]
      _ = dotProduct (vecMul (A c) openBlockD1Physᵀ) (openBlockD1Phys.mulVec (A c)) := by
            rw [vecMul_transpose]
      _ = dotProduct (A c) (openBlockD1Physᵀ.mulVec (openBlockD1Phys.mulVec (A c))) := by
            rw [← dotProduct_mulVec]
      _ = dotProduct (A c) (openBlockHessian17.mulVec (A c)) := by
            rw [mulVec_mulVec]; rfl
  rw [hquad]
  exact openBlockHessian17_spectral_lower_bound (A c)

-- ============================================================================
-- Section 4: Exact Finite-Dimensional Gaussian Fluctuation Integral &
--            1-Loop Log-Det Effective Action Shift on the `2^4` Block
-- ============================================================================

/-- Exact Fubini factorization of a separable product integral on `(Fin n → α, volume)`. -/
lemma integral_pi_prod_eq_prod {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ (n : ℕ) (f : Fin n → α → ℝ),
      (∫ x : Fin n → α, ∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∫ t : α, f i t
  | 0, f => by
      simp [MeasureTheory.volume_pi, Measure.real]
  | n + 1, f => by
      have hmp :
          MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)
            (volume : Measure (Fin (n + 1) → α))
            ((volume : Measure α).prod (volume : Measure (Fin n → α))) := by
        simpa [MeasureTheory.volume_pi] using
          MeasureTheory.measurePreserving_piFinSuccAbove
            (fun _ : Fin (n + 1) => (volume : Measure α)) 0
      have hcomp : ∀ x : Fin (n + 1) → α,
          (∏ i : Fin (n + 1), f i (x i)) =
            (fun p : α × (Fin n → α) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0 x) := by
        intro x
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hcomp]
      rw [hmp.integral_comp' (g := fun p : α × (Fin n → α) =>
        f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))]
      rw [MeasureTheory.integral_prod_mul (f := f 0)
        (g := fun y : Fin n → α => ∏ j : Fin n, f j.succ (y j)),
        integral_pi_prod_eq_prod n (fun j => f j.succ),
        Fin.prod_univ_succ]

/-- Exact `n`-dimensional diagonal Gaussian integral on `Fin n → ℝ`:
    `∫ x, exp(-∑ i, d i * (x i)²) = ∏ i, √(π / d i)`. -/
theorem integral_gaussian_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (∫ x : Fin n → ℝ, Real.exp (-(∑ i : Fin n, d i * (x i) ^ 2))) =
      ∏ i : Fin n, Real.sqrt (Real.pi / d i) := by
  have hexp : ∀ x : Fin n → ℝ,
      Real.exp (-(∑ i : Fin n, d i * (x i) ^ 2)) =
        ∏ i : Fin n, Real.exp (-(d i) * (x i) ^ 2) := by
    intro x
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hexp]
  rw [integral_pi_prod_eq_prod n (fun i t => Real.exp (-(d i) * t ^ 2))]
  refine Finset.prod_congr rfl fun i _ => integral_gaussian (d i)

/-- A linear equivalence on `Fin n → ℝ` with determinant `1` preserves Lebesgue `volume`. -/
lemma measurePreserving_linearEquiv_det_one {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (hdet : LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1) :
    MeasurePreserving e volume volume := by
  have hcont : Continuous e := e.toContinuousLinearEquiv.continuous
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    Measure.addHaar_preimage_linearEquiv volume e s, hdet]
  simp

/-- **Exact Finite-Dimensional Gaussian Fluctuation Integral for Any `L D Lᵀ`-Factored Matrix:**
    If `H = L * diag(d) * Lᵀ` with `L` unit lower-triangular and `∀ i, 0 < d i`, then for
    every `β > 0`:
    `∫ x : Fin n → ℝ, exp(-(β / 2) * ⟨x, H x⟩) = √((2 π / β)^n / det H)`. -/
theorem integral_gaussian_ldlt {n : ℕ} (H L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hL_tri : L.BlockTriangular OrderDual.toDual)
    (hL_diag : ∀ i, L i i = 1)
    (hfac : H = L * Matrix.diagonal d * Lᵀ)
    (hd : ∀ i, 0 < d i)
    {β : ℝ} (hβ : 0 < β) :
    (∫ x : Fin n → ℝ, Real.exp (-(β / 2) * dotProduct x (H.mulVec x))) =
      Real.sqrt ((2 * Real.pi / β) ^ n / H.det) := by
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hL_tri]
    simp [hL_diag]
  have hdetLT : Lᵀ.det = 1 := by rw [Matrix.det_transpose, hdetL]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin' Lᵀ |>.equivOfDetNeZero (by
      rw [LinearMap.det_toLin', hdetLT]; exact one_ne_zero)
  have he_apply : ∀ x, e x = Lᵀ.mulVec x := fun x => rfl
  have hdet_symm : LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1 := by
    have hmul : LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) *
        LinearMap.det (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
          (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    have hdet_e : LinearMap.det (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = 1 := by
      change LinearMap.det (Matrix.toLin' Lᵀ) = 1
      rw [LinearMap.det_toLin', hdetLT]
    rw [hdet_e, one_mul] at hmul
    exact hmul
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_linearEquiv_det_one e hdet_symm
  have hquad : ∀ x : Fin n → ℝ,
      dotProduct x (H.mulVec x) = ∑ i : Fin n, d i * (e x i) ^ 2 := by
    intro x
    rw [hfac, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    rw [← transpose_transpose L, vecMul_transpose, transpose_transpose]
    simp only [dotProduct, mulVec_diagonal, he_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  let me : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_me : MeasurePreserving me volume volume := hmp
  have hfun : ∀ x : Fin n → ℝ,
      Real.exp (-(β / 2) * dotProduct x (H.mulVec x)) =
        (fun y : Fin n → ℝ => Real.exp (-(∑ i : Fin n, (β * d i / 2) * (y i) ^ 2))) (me x) := by
    intro x
    change Real.exp (-(β / 2) * dotProduct x (H.mulVec x)) =
      Real.exp (-(∑ i : Fin n, (β * d i / 2) * (e x i) ^ 2))
    rw [hquad x]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hfun]
  rw [hmp_me.integral_comp' (g := fun y : Fin n → ℝ =>
    Real.exp (-(∑ i : Fin n, (β * d i / 2) * (y i) ^ 2)))]
  rw [integral_gaussian_diagonal (fun i => β * d i / 2)]
  have hdetH : H.det = ∏ i : Fin n, d i := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, hdetL, hdetLT, Matrix.det_diagonal, one_mul, mul_one]
  rw [hdetH]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ Real.pi / (β * d i / 2) := fun i _ =>
    div_nonneg Real.pi_pos.le (by have := hd i; positivity)
  rw [← Real.sqrt_prod Finset.univ hnonneg]
  congr 1
  have hrew : ∀ i : Fin n, Real.pi / (β * d i / 2) = (2 * Real.pi / β) / d i := by
    intro i
    have hdi : d i ≠ 0 := ne_of_gt (hd i)
    have hβne : β ≠ 0 := ne_of_gt hβ
    field_simp [hdi, hβne]
  simp_rw [hrew, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_pow]

/-- **Exact Log-Det Effective Action Identity for Any `L D Lᵀ`-Factored Matrix:**
    `-log (∫ x, exp(-(β / 2) * ⟨x, H x⟩)) = (1/2) log(det H) - (n/2) log(2π / β)`. -/
theorem neg_log_integral_gaussian_ldlt {n : ℕ} (H L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hL_tri : L.BlockTriangular OrderDual.toDual)
    (hL_diag : ∀ i, L i i = 1)
    (hfac : H = L * Matrix.diagonal d * Lᵀ)
    (hd : ∀ i, 0 < d i)
    {β : ℝ} (hβ : 0 < β) :
    -Real.log (∫ x : Fin n → ℝ, Real.exp (-(β / 2) * dotProduct x (H.mulVec x))) =
      (1 / 2 : ℝ) * Real.log H.det - ((n : ℝ) / 2) * Real.log (2 * Real.pi / β) := by
  rw [integral_gaussian_ldlt H L d hL_tri hL_diag hfac hd hβ]
  have hdet_pos : 0 < H.det := by
    have hdetL : L.det = 1 := by
      rw [Matrix.det_of_lowerTriangular L hL_tri]; simp [hL_diag]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL,
      Matrix.det_diagonal, one_mul, mul_one]
    exact Finset.prod_pos fun i _ => hd i
  have h2pi_pos : 0 < 2 * Real.pi / β := by positivity
  rw [Real.log_sqrt (div_nonneg (pow_nonneg h2pi_pos.le n) hdet_pos.le),
    Real.log_div (ne_of_gt (pow_pos h2pi_pos n)) (ne_of_gt hdet_pos),
    Real.log_pow]
  ring

/-- **Exact 17-Mode Gaussian Fluctuation Integral on the 4D `2^4` Block:**
    `∫ x : Fin 17 → ℝ, exp(-(β / 2) * ⟨x, H₁₇ x⟩) = √((2 π / β)^17 / 82944)`. -/
theorem openBlockHessian17_gaussian_integral {β : ℝ} (hβ : 0 < β) :
    (∫ x : Fin 17 → ℝ, Real.exp (-(β / 2) * dotProduct x (openBlockHessian17.mulVec x))) =
      Real.sqrt ((2 * Real.pi / β) ^ 17 / 82944) := by
  have h := integral_gaussian_ldlt openBlockHessian17 openBlockL17 openBlockD17
    openBlockL17_lowerTriangular openBlockL17_diag_one openBlockHessian17_eq_ldlt
    openBlockD17_pos hβ
  rw [openBlockHessian17_det] at h
  exact h

/-- **Exact Single-Color 1-Loop Effective Action on the 4D `2^4` Block:**
    `-log Z_gauss(H₁₇, β) = (1/2) log(det H₁₇) - (17/2) log(2π / β)`. -/
theorem openBlockHessian17_one_loop_effective_action {β : ℝ} (hβ : 0 < β) :
    -Real.log (∫ x : Fin 17 → ℝ,
        Real.exp (-(β / 2) * dotProduct x (openBlockHessian17.mulVec x))) =
      (1 / 2 : ℝ) * Real.log openBlockHessian17.det -
        (17 / 2 : ℝ) * Real.log (2 * Real.pi / β) := by
  simpa using neg_log_integral_gaussian_ldlt openBlockHessian17 openBlockL17 openBlockD17
    openBlockL17_lowerTriangular openBlockL17_diag_one openBlockHessian17_eq_ldlt
    openBlockD17_pos hβ

/-- **Exact 3-Color `su(2)` (51-Mode) 1-Loop Gaussian Effective Action on the 4D `2^4` Block:**
    `-log (∫ A : Fin 3 → Fin 17 → ℝ, exp(-(β / 2) * ∑ c, ⟨A c, H₁₇ (A c)⟩)) =
      (3 / 2) * log(det H₁₇) - (51 / 2) * log(2π / β)`. -/
theorem openBlockHessian17_su2_three_color_effective_action {β : ℝ} (hβ : 0 < β) :
    -Real.log (∫ A : Fin 3 → (Fin 17 → ℝ),
        Real.exp (-(β / 2) * ∑ c : Fin 3,
          dotProduct (A c) (openBlockHessian17.mulVec (A c)))) =
      (3 / 2 : ℝ) * Real.log openBlockHessian17.det -
        (51 / 2 : ℝ) * Real.log (2 * Real.pi / β) := by
  have hfactor :
      (∫ A : Fin 3 → (Fin 17 → ℝ),
          Real.exp (-(β / 2) * ∑ c : Fin 3,
            dotProduct (A c) (openBlockHessian17.mulVec (A c)))) =
        (∫ x : Fin 17 → ℝ,
          Real.exp (-(β / 2) * dotProduct x (openBlockHessian17.mulVec x))) ^ 3 := by
    let g : (Fin 17 → ℝ) → ℝ :=
      fun x => Real.exp (-(β / 2) * dotProduct x (openBlockHessian17.mulVec x))
    have hfun : ∀ A : Fin 3 → (Fin 17 → ℝ),
        Real.exp (-(β / 2) * ∑ c : Fin 3,
          dotProduct (A c) (openBlockHessian17.mulVec (A c))) =
          ∏ c : Fin 3, g (A c) := by
      intro A
      simp only [g, ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hfun]
    rw [integral_pi_prod_eq_prod 3 (fun _ x => g x), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hfactor, Real.log_pow]
  have h1 := openBlockHessian17_one_loop_effective_action hβ
  linarith

/-- **Exact Faddeev–Popov Determinant Identity on the 4D `2^4` Block:**
    `det'(d₁ᵀ d₁) * V = det(H₁₇) * det'(d₀ᵀ d₀)`,
    where `det'(d₁ᵀ d₁) = 4⁶ * 6⁸ * 8³ = 3522410053632`, `V = 16`,
    `det(H₁₇) = 82944`, and `det'(d₀ᵀ d₀) = 679477248`. -/
theorem openBlock_faddeev_popov_det_identity :
    ((4 ^ 6 * 6 ^ 8 * 8 ^ 3 : ℕ) : ℝ) * 16 =
      openBlockHessian17.det * openBlockFPPseudoDet := by
  rw [openBlockHessian17_det, openBlockFPPseudoDet_eq]
  norm_num

/-- **Exact 1-Loop Log-Det Effective Action Shift Identity (Tree Gauge ↔ Landau + Ghost):**
    `(1 / 2) log(det H₁₇) = (1 / 2) log(det'(d₁ᵀ d₁)) - (1 / 2) log(det'(d₀ᵀ d₀)) + (1 / 2) log 16`. -/
theorem openBlock_one_loop_log_det_shift :
    (1 / 2 : ℝ) * Real.log openBlockHessian17.det =
      (1 / 2 : ℝ) * Real.log ((4 ^ 6 * 6 ^ 8 * 8 ^ 3 : ℕ) : ℝ) -
      (1 / 2 : ℝ) * Real.log openBlockFPPseudoDet +
      (1 / 2 : ℝ) * Real.log 16 := by
  have hH_pos : 0 < openBlockHessian17.det := by rw [openBlockHessian17_det]; norm_num
  have hFP_pos : 0 < openBlockFPPseudoDet := by rw [openBlockFPPseudoDet_eq]; norm_num
  have hL_pos : (0 : ℝ) < ((4 ^ 6 * 6 ^ 8 * 8 ^ 3 : ℕ) : ℝ) := by norm_num
  have hV_pos : (0 : ℝ) < 16 := by norm_num
  have hlog := congrArg Real.log openBlock_faddeev_popov_det_identity
  rw [Real.log_mul (ne_of_gt hL_pos) (ne_of_gt hV_pos),
    Real.log_mul (ne_of_gt hH_pos) (ne_of_gt hFP_pos)] at hlog
  linear_combination -(1 / 2 : ℝ) * hlog

/-- **Direct Bridge: 1-Loop Gaussian Fluctuation Effective Action in Terms of `det'(d₁ᵀ d₁)`
    and Faddeev–Popov Ghost `det'(d₀ᵀ d₀)`:** -/
theorem openBlock_one_loop_effective_action_via_fp {β : ℝ} (hβ : 0 < β) :
    -Real.log (∫ x : Fin 17 → ℝ,
        Real.exp (-(β / 2) * dotProduct x (openBlockHessian17.mulVec x))) =
      (1 / 2 : ℝ) * Real.log ((4 ^ 6 * 6 ^ 8 * 8 ^ 3 : ℕ) : ℝ) -
      (1 / 2 : ℝ) * Real.log openBlockFPPseudoDet +
      (1 / 2 : ℝ) * Real.log 16 -
      (17 / 2 : ℝ) * Real.log (2 * Real.pi / β) := by
  rw [openBlockHessian17_one_loop_effective_action hβ, openBlock_one_loop_log_det_shift]

/-- **Exact `L = 2` Periodic Momentum-Grid 1-Loop Propagator Sum (`openBlock_L2_momentum_grid_propagator_sum`; JSON witness `part3_1loop_coupling_shift.momentum_grid_by_L["L=2"]` in `proofs/audits/discovery_block_1loop.json`):**
    On the `2^4` periodic block (where the 15 nonzero scalar eigenvalues are `4 * popcount4 k`,
    exactly twice the open-block eigenvalues `2 * popcount4 k`), the finite-volume propagator sum
    `I₂ = (1 / 16) * ∑_{k ≠ 0} (1 / (4 * popcount4 k))² = 865 / 36864` and
    `-(11 / 3) * I₂ = -9515 / 110592`. -/
theorem openBlock_L2_momentum_grid_propagator_sum :
    ((1 / 16 : ℝ) *
      ∑ k ∈ Finset.univ.erase (0 : Fin 16), (1 / ((4 * popcount4 k : ℕ) : ℝ) ^ 2)) =
      865 / 36864 ∧
    -(11 / 3 : ℝ) * ((1 / 16 : ℝ) *
      ∑ k ∈ Finset.univ.erase (0 : Fin 16), (1 / ((4 * popcount4 k : ℕ) : ℝ) ^ 2)) =
      -9515 / 110592 := by
  have hint :
      (∑ k ∈ Finset.univ.erase (0 : Fin 16), (2304 / (4 * popcount4 k) ^ 2 : ℕ)) = 865 := by
    decide
  have hdiv : ∀ k ∈ Finset.univ.erase (0 : Fin 16),
      (2304 / (4 * popcount4 k) ^ 2 : ℕ) * (4 * popcount4 k) ^ 2 = 2304 := by
    decide
  have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin 16),
      (1 / ((4 * popcount4 k : ℕ) : ℝ) ^ 2) =
        ((2304 / (4 * popcount4 k) ^ 2 : ℕ) : ℝ) / 2304 := by
    intro k hk
    have hpos : 0 < (4 * popcount4 k) ^ 2 := by
      have : 1 ≤ popcount4 k := by
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        revert k hk0; decide
      positivity
    have hne : (((4 * popcount4 k : ℕ) : ℝ) ^ 2) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hpos
    have hmul : (((2304 / (4 * popcount4 k) ^ 2 : ℕ) : ℝ) * ((4 * popcount4 k : ℕ) : ℝ) ^ 2) =
        2304 := by
      exact_mod_cast hdiv k hk
    rw [div_eq_div_iff hne (by norm_num : (2304 : ℝ) ≠ 0), one_mul]
    exact hmul.symm
  have h1 :
      ((1 / 16 : ℝ) *
        ∑ k ∈ Finset.univ.erase (0 : Fin 16), (1 / ((4 * popcount4 k : ℕ) : ℝ) ^ 2)) =
        865 / 36864 := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hint]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num

end

end MathIR.YM.FourDimBlockGaussianFluctuation

#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockTree_card
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockCotree_card
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockD1_mul_openBlockD0_eq_zero
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPLaplacian_diagonalization
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFP_eigenvalue_multiplicities
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPLaplacian_charpoly
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPLaplacian_trace
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPPseudoDet_eq
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPLaplacian_spectral_gap
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockFPLaplacian_spectral_gap_sharp
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_trace
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_eq_ldlt
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_det
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_spectral_lower_bound
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_posDef
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_su2_coercivity
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.integral_gaussian_ldlt
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.neg_log_integral_gaussian_ldlt
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_gaussian_integral
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_one_loop_effective_action
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlockHessian17_su2_three_color_effective_action
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlock_faddeev_popov_det_identity
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlock_one_loop_log_det_shift
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlock_one_loop_effective_action_via_fp
#print axioms MathIR.YM.FourDimBlockGaussianFluctuation.openBlock_L2_momentum_grid_propagator_sum
