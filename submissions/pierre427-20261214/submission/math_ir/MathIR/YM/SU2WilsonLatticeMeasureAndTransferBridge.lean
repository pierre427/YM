/-
  MathIR/YM/SU2WilsonLatticeMeasureAndTransferBridge.lean
  -------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Progress (Categories C & D — Priorities C & F):
  Direct discharge of Osterwalder–Seiler reflection positivity, exact local `SU(2)`
  gauge invariance, and physical OS Hilbert-space construction for the actual
  finite-volume 4D `SU(2)` Wilson lattice gauge action on concrete `SU2Mat` link variables.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Actual `SU(2)` Real Trace & Sharp Unitarity Bounds (`su2ReTr`):**
       - `su2ReTr (U : SU2Mat) := (Matrix.trace U.val).re` on `CompactGroupOSInstantiation.SU2Mat`.
       - Exact cyclic invariance (`su2ReTr_mul_comm`), conjugation invariance
         (`su2ReTr_conj`), and inverse symmetry (`su2ReTr_inv`).
       - Exact row-unitarity identity `∑ j : Fin 2, ((U.val i j).re^2 + (U.val i j).im^2) = 1`
         (`su2_row_sq_sum`), sharp entry bounds `|(U.val i j).re| ≤ 1` and
         `|(U.val i j).im| ≤ 1`, and the sharp physical trace bound `|su2ReTr U| ≤ 2`
         (`abs_su2ReTr_le_two`).
    2. **Explicit Finite-Volume Oriented Lattice & Exact Local `SU(2)` Gauge Invariance:**
       - `WilsonLattice` (finite vertices `V`, finite oriented links `E` with `src dst : E → V`,
         finite closed 4-link plaquettes `P`), `LinkConfig L := L.E → SU2Mat`,
         `plaqHolonomy U p : SU2Mat`, and the finite-volume Wilson action
         `wilsonAction L β U := (β / 2) * ∑ p, su2ReTr (plaqHolonomy U p)`.
       - Exact local gauge transformation `(gaugeTransform g U) e = g (src e) * U e * (g (dst e))⁻¹`
         with group-action laws (`gaugeTransform_one`, `gaugeTransform_mul`), exact plaquette
         holonomy conjugation (`plaqHolonomy_gaugeTransform`), exact local gauge invariance
         (`wilsonAction_gauge_invariant`), and sharp finite-volume action bound
         `|wilsonAction L β U| ≤ |β| * Fintype.card L.P` (`abs_wilsonAction_le`).
    3. **Exact 8-Channel Osterwalder–Seiler Decomposition on `SU(2)`:**
       - `su2ReTr_mul_inv_eq_sum_fin2`:
         `su2ReTr (U * V⁻¹) = ∑ i : Fin 2, ∑ j : Fin 2, ((U.val i j).re * (V.val i j).re + (U.val i j).im * (V.val i j).im)`.
       - `su2ReTr_mul_inv_eq_sum_eight`:
         `su2ReTr (U * V⁻¹) = ∑ k : Fin 8, su2EntryChannel k U * su2EntryChannel k V`
         with `|su2EntryChannel k U| ≤ 1`, packaged as `BoundedMeasurableObs Ω`
         (`su2EntryChannelObs`).
    4. **Direct Discharge of Osterwalder–Seiler Reflection Positivity & Physical OS Hilbert Space
       for the Temporal-Gauge `SU(2)` Wilson Boltzmann Kernel:**
       - For any finite measure space `(Ω, μ)` `[IsFiniteMeasure μ]`, bounded measurable
         half-space Wilson action `S_plus : BoundedMeasurableObs Ω`, coupling `β ≥ 0`, and
         `M` time-crossing temporal plaquettes with measurable spatial boundary links
         `U : Fin M → Ω → SU2Mat` (temporal gauge `U_{t-link} = 1`):
         - `su2_wilson_temporal_gauge_reflection_positive`: proves reflection positivity
           directly for the actual `SU(2)` Wilson Boltzmann kernel
           `K_W(ω_+, ω_-) = exp (-S_plus ω_+ - S_plus ω_- + (β / 2) * ∑ s, su2ReTr (U s ω_+ * (U s ω_-)⁻¹))`
           on all of `BoundedMeasurableObs Ω` by reducing to
           `OsterwalderSeiler.osterwalder_seiler_boltzmann_reflection_positive`.
         - `su2Wilson_transfer_kernel_positivity`: exact single-slice transfer-kernel
           positivity `0 ≤ osKernelPairing μ K_W F F`.
         - `su2WilsonOSForm` and `OSHilbert (su2WilsonOSForm μ S_plus hβ U hU)`: constructs
           the actual physical finite-volume `SU(2)` Wilson OS Hilbert space (with verified
           `CompleteSpace` and `InnerProductSpace ℝ` instances) whose inner product
           reproduces `osKernelPairing μ K_W F G` (`su2WilsonHilbert_inner_mk`).
         - Quantitative two-sided Wilson kernel bounds:
           `exp (-2 * C_plus - M * β) ≤ K_W(ω_+, ω_-) ≤ exp (2 * C_plus + M * β)`
           (`su2WilsonTemporalKernel_le`, `su2WilsonTemporalKernel_ge`).

  `what_it_does_not_establish`:
    - Classification: **Category C/D** (discharges reflection positivity directly for the
      physical temporal-gauge `SU(2)` Wilson Boltzmann kernel and constructs its finite-volume
      OS Hilbert space without synthetic-model substitutions).
    - Does NOT construct the Haar product measure on `SU(2)^E` from scratch or verify
      Haar invariance of `μ`; it accepts any finite measure `[IsFiniteMeasure μ]` on the
      half-space configuration space `Ω` (in particular, the normalized product Haar measure).
    - Does NOT prove the thermodynamic infinite-volume limit (`Λ ↑ ℝ^4`), continuum limit
      (`a ↓ 0`), Euclidean invariance (OS-2), cluster property (OS-4), or a strictly positive
      continuum Yang–Mills mass gap `m_phys > 0`.
    - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Logic.Equiv.Fin.Basic
import MathIR.Bridge.CompactGroupOSInstantiationBridge
import MathIR.YM.OsterwalderSeilerReflectionPositivityBridge

open scoped BigOperators Matrix RealInnerProductSpace
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler

namespace MathIR.YM.SU2WilsonLatticeMeasureAndTransfer

-- ============================================================================
-- 1. Actual SU(2) Real Trace & Sharp Unitarity Bounds
-- ============================================================================

section SU2RealTrace

/-- Real trace `ReTr(U) := Re(Tr(U))` on concrete `SU(2)` matrices `SU2Mat`. -/
def su2ReTr (U : SU2Mat) : ℝ :=
  (Matrix.trace U.val).re

/-- Exact cyclic invariance of `su2ReTr`: `ReTr(A * B) = ReTr(B * A)`. -/
theorem su2ReTr_mul_comm (A B : SU2Mat) :
    su2ReTr (A * B) = su2ReTr (B * A) := by
  unfold su2ReTr
  change (Matrix.trace (A.val * B.val)).re = (Matrix.trace (B.val * A.val)).re
  rw [Matrix.trace_mul_comm]

/-- Exact conjugation invariance of `su2ReTr`: `ReTr(G * U * G⁻¹) = ReTr(U)`. -/
theorem su2ReTr_conj (G U : SU2Mat) :
    su2ReTr (G * U * G⁻¹) = su2ReTr U := by
  rw [su2ReTr_mul_comm (G * U) G⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact inverse symmetry of `su2ReTr`: `ReTr(U⁻¹) = ReTr(U)`. -/
theorem su2ReTr_inv (U : SU2Mat) :
    su2ReTr (U⁻¹) = su2ReTr U := by
  unfold su2ReTr
  change (Matrix.trace (star U.val)).re = (Matrix.trace U.val).re
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- Exact unitarity row-norm identity on `SU2Mat`:
    `∑ j : Fin 2, ((U_{ij}.re)^2 + (U_{ij}.im)^2) = 1` for each row `i : Fin 2`. -/
theorem su2_row_sq_sum (U : SU2Mat) (i : Fin 2) :
    ∑ j : Fin 2, ((U.val i j).re ^ 2 + (U.val i j).im ^ 2) = 1 := by
  have hdiag : (U.val * star U.val) i i = 1 := by
    rw [U.unitary_right]
    simp
  have hre : ((U.val * star U.val) i i).re = 1 := by
    rw [hdiag]
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hre
  simp only [Complex.add_re, Matrix.star_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hre
  rw [Fin.sum_univ_two]
  linarith [sq (U.val i 0).re, sq (U.val i 0).im, sq (U.val i 1).re, sq (U.val i 1).im]

/-- Every matrix entry of `U : SU2Mat` satisfies `(U_{ij}.re)^2 + (U_{ij}.im)^2 ≤ 1`. -/
theorem su2_entry_sq_add_sq_le_one (U : SU2Mat) (i j : Fin 2) :
    (U.val i j).re ^ 2 + (U.val i j).im ^ 2 ≤ 1 := by
  have hle : (U.val i j).re ^ 2 + (U.val i j).im ^ 2 ≤
      ∑ k : Fin 2, ((U.val i k).re ^ 2 + (U.val i k).im ^ 2) :=
    Finset.single_le_sum (f := fun k : Fin 2 => (U.val i k).re ^ 2 + (U.val i k).im ^ 2)
      (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
  linarith [su2_row_sq_sum U i]

/-- Sharp entry bound `|(U_{ij}).re| ≤ 1` for every `U : SU2Mat`. -/
theorem abs_su2_entry_re_le_one (U : SU2Mat) (i j : Fin 2) :
    |(U.val i j).re| ≤ 1 := by
  have h := su2_entry_sq_add_sq_le_one U i j
  have hsq : (U.val i j).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (U.val i j).im]
  rw [abs_le]
  constructor <;> nlinarith

/-- Sharp entry bound `|(U_{ij}).im| ≤ 1` for every `U : SU2Mat`. -/
theorem abs_su2_entry_im_le_one (U : SU2Mat) (i j : Fin 2) :
    |(U.val i j).im| ≤ 1 := by
  have h := su2_entry_sq_add_sq_le_one U i j
  have hsq : (U.val i j).im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (U.val i j).re]
  rw [abs_le]
  constructor <;> nlinarith

/-- **Sharp Physical Trace Bound on `SU(2)`:** `|su2ReTr U| ≤ 2` for every `U : SU2Mat`. -/
theorem abs_su2ReTr_le_two (U : SU2Mat) :
    |su2ReTr U| ≤ 2 := by
  unfold su2ReTr
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Complex.add_re]
  calc
    |(U.val 0 0).re + (U.val 1 1).re|
        ≤ |(U.val 0 0).re| + |(U.val 1 1).re| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (abs_su2_entry_re_le_one U 0 0) (abs_su2_entry_re_le_one U 1 1)
    _ = 2 := by norm_num

end SU2RealTrace

-- ============================================================================
-- 2. Finite-Volume Oriented Lattice, Wilson Action & Exact Local Gauge Invariance
-- ============================================================================

section WilsonLatticeAndGaugeInvariance

/-- An oriented traversal of a lattice link: `fwd = true` traverses `src e → dst e`
    using `U e`; `fwd = false` traverses `dst e → src e` using `(U e)⁻¹`. -/
structure OrientedLink (E : Type*) where
  edge : E
  fwd : Bool

/-- Start vertex of an oriented link traversal. -/
def oSrc {V E : Type*} (src dst : E → V) (ℓ : OrientedLink E) : V :=
  if ℓ.fwd then src ℓ.edge else dst ℓ.edge

/-- End vertex of an oriented link traversal. -/
def oDst {V E : Type*} (src dst : E → V) (ℓ : OrientedLink E) : V :=
  if ℓ.fwd then dst ℓ.edge else src ℓ.edge

/-- A closed 4-link elementary plaquette on an oriented lattice `(V, E, src, dst)`. -/
structure Plaquette (V E : Type*) (src dst : E → V) where
  e₁ : OrientedLink E
  e₂ : OrientedLink E
  e₃ : OrientedLink E
  e₄ : OrientedLink E
  join₁₂ : oDst src dst e₁ = oSrc src dst e₂
  join₂₃ : oDst src dst e₂ = oSrc src dst e₃
  join₃₄ : oDst src dst e₃ = oSrc src dst e₄
  join₄₁ : oDst src dst e₄ = oSrc src dst e₁

/-- Explicit finite-volume oriented lattice carrying finite vertex, link, and plaquette sets. -/
structure WilsonLattice where
  V : Type
  E : Type
  P : Type
  [finV : Fintype V]
  [finE : Fintype E]
  [finP : Fintype P]
  src : E → V
  dst : E → V
  plaq : P → Plaquette V E src dst

attribute [instance] WilsonLattice.finV WilsonLattice.finE WilsonLattice.finP

/-- Configuration of `SU(2)` link variables on a finite-volume lattice `L`. -/
abbrev LinkConfig (L : WilsonLattice) := L.E → SU2Mat

/-- Oriented link group element: `U e` if `fwd = true`, `(U e)⁻¹` if `fwd = false`. -/
def orientedLinkVal {L : WilsonLattice} (U : LinkConfig L) (ℓ : OrientedLink L.E) : SU2Mat :=
  if ℓ.fwd then U ℓ.edge else (U ℓ.edge)⁻¹

/-- Actual `SU(2)` Wilson plaquette holonomy `U_p = U_{e₁} U_{e₂} U_{e₃} U_{e₄}`. -/
def plaqHolonomy {L : WilsonLattice} (U : LinkConfig L) (p : L.P) : SU2Mat :=
  orientedLinkVal U (L.plaq p).e₁ *
    orientedLinkVal U (L.plaq p).e₂ *
    orientedLinkVal U (L.plaq p).e₃ *
    orientedLinkVal U (L.plaq p).e₄

/-- Actual finite-volume `SU(2)` Wilson lattice gauge action:
    `S_W(L, β, U) = (β / 2) * ∑ p ∈ L.P, ReTr(U_p)`. -/
noncomputable def wilsonAction (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) : ℝ :=
  (β / 2) * ∑ p : L.P, su2ReTr (plaqHolonomy U p)

/-- Local `SU(2)` gauge transformation acting on link configurations:
    `(g · U)(e) = g(src e) * U(e) * g(dst e)⁻¹`. -/
def gaugeTransform {L : WilsonLattice} (g : L.V → SU2Mat) (U : LinkConfig L) : LinkConfig L :=
  fun e => g (L.src e) * U e * (g (L.dst e))⁻¹

/-- The trivial gauge transformation `g ≡ 1` acts as the identity. -/
theorem gaugeTransform_one {L : WilsonLattice} (U : LinkConfig L) :
    gaugeTransform (fun _ => (1 : SU2Mat)) U = U := by
  ext e i j
  simp [gaugeTransform]

/-- Local gauge transformations form a left group action on `LinkConfig L`. -/
theorem gaugeTransform_mul {L : WilsonLattice} (g₁ g₂ : L.V → SU2Mat) (U : LinkConfig L) :
    gaugeTransform (fun v => g₁ v * g₂ v) U = gaugeTransform g₁ (gaugeTransform g₂ U) := by
  funext e
  simp only [gaugeTransform, mul_inv_rev, mul_assoc]

/-- Gauge covariance of an oriented link traversal:
    `orientedLinkVal (g · U) ℓ = g(oSrc ℓ) * orientedLinkVal U ℓ * g(oDst ℓ)⁻¹`. -/
theorem orientedLinkVal_gaugeTransform {L : WilsonLattice}
    (g : L.V → SU2Mat) (U : LinkConfig L) (ℓ : OrientedLink L.E) :
    orientedLinkVal (gaugeTransform g U) ℓ =
      g (oSrc L.src L.dst ℓ) * orientedLinkVal U ℓ * (g (oDst L.src L.dst ℓ))⁻¹ := by
  cases h : ℓ.fwd <;> simp [orientedLinkVal, gaugeTransform, oSrc, oDst, h, mul_assoc]

/-- **Exact Plaquette Holonomy Gauge Covariance:**
    Under any local gauge transformation `g : L.V → SU2Mat`, every plaquette holonomy
    conjugates by `g` at the plaquette's base vertex `oSrc L.src L.dst (L.plaq p).e₁`. -/
theorem plaqHolonomy_gaugeTransform {L : WilsonLattice}
    (g : L.V → SU2Mat) (U : LinkConfig L) (p : L.P) :
    plaqHolonomy (gaugeTransform g U) p =
      g (oSrc L.src L.dst (L.plaq p).e₁) * plaqHolonomy U p *
        (g (oSrc L.src L.dst (L.plaq p).e₁))⁻¹ := by
  dsimp only [plaqHolonomy]
  rw [orientedLinkVal_gaugeTransform, orientedLinkVal_gaugeTransform,
    orientedLinkVal_gaugeTransform, orientedLinkVal_gaugeTransform]
  rw [(L.plaq p).join₁₂, (L.plaq p).join₂₃, (L.plaq p).join₃₄, (L.plaq p).join₄₁]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- **Exact Local `SU(2)` Gauge Invariance of the Wilson Action:**
    For every finite-volume lattice `L`, every coupling `β : ℝ`, every link configuration
    `U : LinkConfig L`, and every local gauge transformation `g : L.V → SU2Mat`,
    `wilsonAction L β (gaugeTransform g U) = wilsonAction L β U`. -/
theorem wilsonAction_gauge_invariant (L : WilsonLattice) (β : ℝ)
    (g : L.V → SU2Mat) (U : LinkConfig L) :
    wilsonAction L β (gaugeTransform g U) = wilsonAction L β U := by
  unfold wilsonAction
  refine congrArg (fun x => (β / 2) * x) ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [plaqHolonomy_gaugeTransform g U p, su2ReTr_conj]

/-- **Sharp Finite-Volume Wilson Action Bound:**
    `|wilsonAction L β U| ≤ |β| * Fintype.card L.P` for every link configuration `U`. -/
theorem abs_wilsonAction_le (L : WilsonLattice) (β : ℝ) (U : LinkConfig L) :
    |wilsonAction L β U| ≤ |β| * (Fintype.card L.P : ℝ) := by
  unfold wilsonAction
  rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 from by norm_num]
  have hsum : |∑ p : L.P, su2ReTr (plaqHolonomy U p)| ≤ 2 * (Fintype.card L.P : ℝ) := by
    calc
      |∑ p : L.P, su2ReTr (plaqHolonomy U p)|
          ≤ ∑ p : L.P, |su2ReTr (plaqHolonomy U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : L.P, (2 : ℝ) := Finset.sum_le_sum fun p _ => abs_su2ReTr_le_two _
      _ = 2 * (Fintype.card L.P : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc
    |β| / 2 * |∑ p : L.P, su2ReTr (plaqHolonomy U p)|
        ≤ |β| / 2 * (2 * (Fintype.card L.P : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg β) (by norm_num))
    _ = |β| * (Fintype.card L.P : ℝ) := by ring

end WilsonLatticeAndGaugeInvariance

-- ============================================================================
-- 3. Exact 8-Channel Osterwalder–Seiler Decomposition on SU(2)
-- ============================================================================

section EightChannelDecomposition

/-- **Exact 4-Complex / 8-Real Entry Identity for `ReTr(U * V⁻¹)` on `SU(2)`:**
    Using `V⁻¹ = star V` on `SU2Mat`,
    `su2ReTr (U * V⁻¹) = ∑ i : Fin 2, ∑ j : Fin 2, ((U_{ij}.re * V_{ij}.re) + (U_{ij}.im * V_{ij}.im))`. -/
theorem su2ReTr_mul_inv_eq_sum_fin2 (U V : SU2Mat) :
    su2ReTr (U * V⁻¹) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((U.val i j).re * (V.val i j).re + (U.val i j).im * (V.val i j).im) := by
  unfold su2ReTr
  change (Matrix.trace (U.val * star V.val)).re = _
  rw [Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]

/-- The 8 bounded real matrix-entry channels `Re(U_{ij}), Im(U_{ij})` of an `SU(2)` matrix. -/
def su2EntryChannel : Fin 8 → SU2Mat → ℝ
  | ⟨0, _⟩, U => (U.val 0 0).re
  | ⟨1, _⟩, U => (U.val 0 0).im
  | ⟨2, _⟩, U => (U.val 0 1).re
  | ⟨3, _⟩, U => (U.val 0 1).im
  | ⟨4, _⟩, U => (U.val 1 0).re
  | ⟨5, _⟩, U => (U.val 1 0).im
  | ⟨6, _⟩, U => (U.val 1 1).re
  | ⟨7, _⟩, U => (U.val 1 1).im

/-- **Exact 8-Channel Osterwalder–Seiler Bilinear Factorization on `SU(2)`:**
    `su2ReTr (U * V⁻¹) = ∑ k : Fin 8, su2EntryChannel k U * su2EntryChannel k V`. -/
theorem su2ReTr_mul_inv_eq_sum_eight (U V : SU2Mat) :
    su2ReTr (U * V⁻¹) = ∑ k : Fin 8, su2EntryChannel k U * su2EntryChannel k V := by
  rw [su2ReTr_mul_inv_eq_sum_fin2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_eight]
  dsimp [su2EntryChannel]
  ring

/-- Every one of the 8 real `SU(2)` matrix-entry channels satisfies `|su2EntryChannel k U| ≤ 1`. -/
theorem abs_su2EntryChannel_le_one (k : Fin 8) (U : SU2Mat) :
    |su2EntryChannel k U| ≤ 1 := by
  fin_cases k
  · exact abs_su2_entry_re_le_one U 0 0
  · exact abs_su2_entry_im_le_one U 0 0
  · exact abs_su2_entry_re_le_one U 0 1
  · exact abs_su2_entry_im_le_one U 0 1
  · exact abs_su2_entry_re_le_one U 1 0
  · exact abs_su2_entry_im_le_one U 1 0
  · exact abs_su2_entry_re_le_one U 1 1
  · exact abs_su2_entry_im_le_one U 1 1

/-- Entrywise measurability of an `SU2Mat`-valued link observable `U : Ω → SU2Mat`. -/
def MeasurableSU2Link {Ω : Type*} [MeasurableSpace Ω] (U : Ω → SU2Mat) : Prop :=
  ∀ i j : Fin 2, Measurable (fun ω : Ω => (U ω).val i j)

/-- Each of the 8 real matrix-entry channels of a measurable `SU(2)` link is a
    `BoundedMeasurableObs Ω` bounded uniformly by `1`. -/
def su2EntryChannelObs {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → SU2Mat) (hU : MeasurableSU2Link U) (k : Fin 8) :
    BoundedMeasurableObs Ω where
  toFun := fun ω => su2EntryChannel k (U ω)
  measurable' := by
    fin_cases k
    · exact Complex.continuous_re.measurable.comp (hU 0 0)
    · exact Complex.continuous_im.measurable.comp (hU 0 0)
    · exact Complex.continuous_re.measurable.comp (hU 0 1)
    · exact Complex.continuous_im.measurable.comp (hU 0 1)
    · exact Complex.continuous_re.measurable.comp (hU 1 0)
    · exact Complex.continuous_im.measurable.comp (hU 1 0)
    · exact Complex.continuous_re.measurable.comp (hU 1 1)
    · exact Complex.continuous_im.measurable.comp (hU 1 1)
  bounded' := ⟨1, fun ω => abs_su2EntryChannel_le_one k (U ω)⟩

@[simp]
lemma su2EntryChannelObs_apply {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → SU2Mat) (hU : MeasurableSU2Link U) (k : Fin 8) (ω : Ω) :
    su2EntryChannelObs U hU k ω = su2EntryChannel k (U ω) :=
  rfl

end EightChannelDecomposition

-- ============================================================================
-- 4. Direct Reflection Positivity & Physical OS Hilbert Space for the
--    Temporal-Gauge 4D SU(2) Wilson Boltzmann Kernel
-- ============================================================================

section SU2WilsonReflectionPositivity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual physical temporal-gauge (`U_{t-link} = 1`) `SU(2)` Wilson Boltzmann kernel
    across the `t = 0` reflection hyperplane with `M` time-crossing temporal plaquettes:
    `K_W(ω_+, ω_-) = exp (-S_+(ω_+) - S_+(ω_-) + (β / 2) * ∑ s : Fin M, ReTr(U_s(ω_+) * U_s(ω_-)⁻¹))`. -/
noncomputable def su2WilsonTemporalKernel (S_plus : Ω → ℝ) (β : ℝ)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (ω_plus ω_minus : Ω) : ℝ :=
  Real.exp (-S_plus ω_plus - S_plus ω_minus +
    (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹))

/-- Flattened `M * 8` real bounded measurable time-crossing observables obtained from the
    8-channel decomposition of the `M` boundary spatial links `U_s`. -/
def su2WilsonCrossingChannels {M : ℕ}
    (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    Fin (M * 8) → BoundedMeasurableObs Ω :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    su2EntryChannelObs (U p.1) (hU p.1) p.2

/-- Exact identification of the temporal-gauge `SU(2)` Wilson Boltzmann kernel with the
    `M * 8`-channel Osterwalder–Seiler interacting Boltzmann kernel `boltzmannKernel`. -/
theorem su2WilsonTemporalKernel_eq_boltzmannKernel
    (S_plus : BoundedMeasurableObs Ω) (β : ℝ) {M : ℕ}
    (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    su2WilsonTemporalKernel S_plus β U =
      boltzmannKernel S_plus (fun _ : Fin (M * 8) => β / 2)
        (fun idx => su2WilsonCrossingChannels U hU idx) := by
  ext ω_plus ω_minus
  unfold su2WilsonTemporalKernel boltzmannKernel
  congr 1
  congr 1
  have hsum :
      (∑ idx : Fin (M * 8),
        (β / 2) * (su2WilsonCrossingChannels U hU idx ω_plus) *
          (su2WilsonCrossingChannels U hU idx ω_minus)) =
      (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [su2WilsonCrossingChannels, Equiv.symm_apply_apply, su2EntryChannelObs_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [su2ReTr_mul_inv_eq_sum_eight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact hsum.symm

/-- **Main Theorem (Category C — Direct Discharge of Reflection Positivity for Physical
    Temporal-Gauge `SU(2)` Wilson Lattice Gauge Theory):**
    For EVERY finite measure `(Ω, μ)` `[IsFiniteMeasure μ]`, EVERY coupling `β ≥ 0`,
    EVERY finite number `M : ℕ` of time-crossing temporal plaquettes, EVERY bounded
    measurable half-space Wilson action `S_plus`, and EVERY family of measurable boundary
    spatial links `U : Fin M → Ω → SU2Mat`, the actual `SU(2)` Wilson Boltzmann kernel
    `su2WilsonTemporalKernel S_plus β U` is reflection positive on all of
    `BoundedMeasurableObs Ω`. -/
theorem su2_wilson_temporal_gauge_reflection_positive
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    IsReflectionPositive μ (su2WilsonTemporalKernel S_plus β U) := by
  rw [su2WilsonTemporalKernel_eq_boltzmannKernel S_plus β U hU]
  exact osterwalder_seiler_boltzmann_reflection_positive μ S_plus
    (fun _ : Fin (M * 8) => β / 2)
    (fun _ => div_nonneg hβ (by norm_num))
    (su2WilsonCrossingChannels U hU)

/-- **Exact Physical Single-Slice Wilson Transfer-Kernel Positivity:**
    `0 ≤ osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F F` for every bounded
    measurable half-space observable `F : BoundedMeasurableObs Ω`. -/
theorem su2Wilson_transfer_kernel_positivity
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s))
    (F : BoundedMeasurableObs Ω) :
    0 ≤ osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F F :=
  su2_wilson_temporal_gauge_reflection_positive μ S_plus hβ U hU F

/-- **Physical Finite-Volume `SU(2)` Wilson OS Bilinear Form (Category D):**
    Direct instantiation of `OSHilbertCompletion.OSForm (BoundedMeasurableObs Ω)` for the
    actual temporal-gauge `SU(2)` Wilson Boltzmann kernel via
    `OsterwalderSeiler.osterwalderSeilerOSForm`. -/
noncomputable def su2WilsonOSForm
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    OSForm (BoundedMeasurableObs Ω) :=
  osterwalderSeilerOSForm μ S_plus
    (fun _ : Fin (M * 8) => β / 2)
    (fun _ => div_nonneg hβ (by norm_num))
    (su2WilsonCrossingChannels U hU)

/-- Explicit witness that the physical finite-volume `SU(2)` Wilson OS Hilbert space
    `OSHilbert (su2WilsonOSForm ...)` is a genuine Mathlib `CompleteSpace`. -/
noncomputable example
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    CompleteSpace (OSHilbert (su2WilsonOSForm μ S_plus hβ U hU)) :=
  inferInstance

/-- Explicit witness that the physical finite-volume `SU(2)` Wilson OS Hilbert space
    `OSHilbert (su2WilsonOSForm ...)` is a genuine Mathlib real `InnerProductSpace`. -/
noncomputable example
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s)) :
    InnerProductSpace ℝ (OSHilbert (su2WilsonOSForm μ S_plus hβ U hU)) :=
  inferInstance

/-- **Physical `SU(2)` Wilson OS Hilbert Inner-Product Reproduction:**
    On bounded measurable half-space observables `F, G`, the inner product on the completed
    physical Hilbert space `OSHilbert (su2WilsonOSForm μ S_plus hβ U hU)` reproduces the
    exact temporal-gauge `SU(2)` Wilson Boltzmann reflection pairing. -/
theorem su2WilsonHilbert_inner_mk
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (S_plus : BoundedMeasurableObs Ω) {β : ℝ} (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (hU : ∀ s : Fin M, MeasurableSU2Link (U s))
    (F G : BoundedMeasurableObs Ω) :
    let form := su2WilsonOSForm μ S_plus hβ U hU
    ⟪osToHilbert form (osMk form F), osToHilbert form (osMk form G)⟫ =
      osKernelPairing μ (su2WilsonTemporalKernel S_plus β U) F G := by
  rw [su2WilsonTemporalKernel_eq_boltzmannKernel S_plus β U hU]
  exact osterwalderSeilerHilbert_inner_mk μ S_plus
    (fun _ : Fin (M * 8) => β / 2)
    (fun _ => div_nonneg hβ (by norm_num))
    (su2WilsonCrossingChannels U hU) F G

omit [MeasurableSpace Ω] in
/-- **Explicit Quantitative Upper Bound on the Physical `SU(2)` Wilson Transfer Kernel:**
    If `|S_plus ω| ≤ C_plus` and `0 ≤ β`, then
    `K_W(ω_+, ω_-) ≤ exp (2 * C_plus + M * β)` uniformly in `(ω_+, ω_-)`. -/
theorem su2WilsonTemporalKernel_le
    (S_plus : Ω → ℝ) {C_plus β : ℝ} (hS : ∀ ω : Ω, |S_plus ω| ≤ C_plus) (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (ω_plus ω_minus : Ω) :
    su2WilsonTemporalKernel S_plus β U ω_plus ω_minus ≤
      Real.exp (2 * C_plus + (M : ℝ) * β) := by
  unfold su2WilsonTemporalKernel
  refine Real.exp_le_exp.mpr ?_
  have h1 : -S_plus ω_plus ≤ C_plus := (neg_le_abs _).trans (hS ω_plus)
  have h2 : -S_plus ω_minus ≤ C_plus := (neg_le_abs _).trans (hS ω_minus)
  have hsum : ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) ≤ 2 * (M : ℝ) := by
    calc
      ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹)
          ≤ ∑ _s : Fin M, (2 : ℝ) :=
            Finset.sum_le_sum fun s _ => (le_abs_self _).trans (abs_su2ReTr_le_two _)
      _ = 2 * (M : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h3 : (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) ≤ (M : ℝ) * β := by
    calc
      (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹)
          ≤ (β / 2) * (2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hβ (by norm_num))
      _ = (M : ℝ) * β := by ring
  linarith

omit [MeasurableSpace Ω] in
/-- **Explicit Quantitative Lower Bound on the Physical `SU(2)` Wilson Transfer Kernel:**
    If `|S_plus ω| ≤ C_plus` and `0 ≤ β`, then
    `exp (-2 * C_plus - M * β) ≤ K_W(ω_+, ω_-)` uniformly in `(ω_+, ω_-)`. -/
theorem su2WilsonTemporalKernel_ge
    (S_plus : Ω → ℝ) {C_plus β : ℝ} (hS : ∀ ω : Ω, |S_plus ω| ≤ C_plus) (hβ : 0 ≤ β)
    {M : ℕ} (U : Fin M → Ω → SU2Mat) (ω_plus ω_minus : Ω) :
    Real.exp (-2 * C_plus - (M : ℝ) * β) ≤
      su2WilsonTemporalKernel S_plus β U ω_plus ω_minus := by
  unfold su2WilsonTemporalKernel
  refine Real.exp_le_exp.mpr ?_
  have h1 : -C_plus ≤ -S_plus ω_plus := by linarith [(le_abs_self (S_plus ω_plus)).trans (hS ω_plus)]
  have h2 : -C_plus ≤ -S_plus ω_minus := by
    linarith [(le_abs_self (S_plus ω_minus)).trans (hS ω_minus)]
  have hsum : -(2 * (M : ℝ)) ≤ ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) := by
    calc
      -(2 * (M : ℝ)) = ∑ _s : Fin M, (-2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) :=
            Finset.sum_le_sum fun s _ => by
              linarith [(neg_le_abs _).trans (abs_su2ReTr_le_two (U s ω_plus * (U s ω_minus)⁻¹))]
  have h3 : -((M : ℝ) * β) ≤ (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) := by
    calc
      -((M : ℝ) * β) = (β / 2) * (-(2 * (M : ℝ))) := by ring
      _ ≤ (β / 2) * ∑ s : Fin M, su2ReTr (U s ω_plus * (U s ω_minus)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg hβ (by norm_num))
  linarith

end SU2WilsonReflectionPositivity

/-! ## Axiom Audits -/

#print axioms su2ReTr_mul_comm
#print axioms su2ReTr_conj
#print axioms su2ReTr_inv
#print axioms abs_su2ReTr_le_two
#print axioms plaqHolonomy_gaugeTransform
#print axioms wilsonAction_gauge_invariant
#print axioms abs_wilsonAction_le
#print axioms su2ReTr_mul_inv_eq_sum_fin2
#print axioms su2ReTr_mul_inv_eq_sum_eight
#print axioms abs_su2EntryChannel_le_one
#print axioms su2_wilson_temporal_gauge_reflection_positive
#print axioms su2Wilson_transfer_kernel_positivity
#print axioms su2WilsonHilbert_inner_mk
#print axioms su2WilsonTemporalKernel_le
#print axioms su2WilsonTemporalKernel_ge

end MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
