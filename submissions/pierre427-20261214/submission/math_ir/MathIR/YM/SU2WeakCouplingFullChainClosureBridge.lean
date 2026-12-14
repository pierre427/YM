/-
  MathIR/YM/SU2WeakCouplingFullChainClosureBridge.lean
  ----------------------------------------------------
  End-to-End 4D Weak-Coupling Large-Field + Gauge-Fixed Free-Energy `κ` + Physical
  Chessboard + No-Staple-Cancellation Critical-Path Closure, AND Exact Discrete Hodge /
  Coulomb-Gauge Coercivity of the Linearized 4D `su(2)` Curvature Operator on Any
  `FiniteLattice` (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`,
  zero warnings, standard axioms only).

  Addresses Priorities A, B, C, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D):
  - Closes the full weak-coupling critical path by composing:
    (1) `SU2GaugeFixedFreeEnergy.chessboard_weak_coupling_kappa_discharged_uniform`
        (maximal-tree gauge-fixed `8 r²` free-energy discharge with volume-independent `β₀`),
    (2) `SU2PhysicalChessboard.su2_physical_chessboard_unconditional_suppression`
        (4D chessboard + direct physical disseminated large-field bound on `wilsonMeasure`),
    (3) `SU2NoStapleCancellation.prob_staple_cancellation_le` and
        `unconditional_weak_coupling_link_defect_exp_tail`
        (exact small-field anti-cancellation + Fubini disintegration + continuous `S³` tail),
    eliminating all assumed `κ`, all abstract matching predicates, and all assumed lower
    bounds on `‖∑_{i=1}^6 S_i‖` simultaneously.
  - Constructs the canonical discrete cochain complex `(d₀, d₁)` on any `FiniteLattice`,
    proves the exact cochain identity `d₁ * d₀ = 0` from `L.plaqClosed`, proves the exact
    discrete Hodge/Weitzenböck energy identity for the 1-form Hodge Laplacian
    `Δ₁ = d₁ᵀ * d₁ + d₀ * d₀ᵀ`, derives exact Coulomb/Landau-gauge coercivity of the
    linearized `su(2)` curvature operator, and combines it with
    `SU2WeakCouplingCoercivity.su2_plaq_quadratic_coercivity` to obtain a global lower
    bound on the full physical `SU(2)` Wilson defect action `wilsonDefect L U` in Coulomb
    gauge on the small-field region.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Measure-Preserving Split-to-Lattice Bridge (`splitLinkToLatticeMeasure_eq`):**
     - Whenever a `SixStapleExternalSplit` `sp` embeds into a `FiniteLattice` `L` via a
       measure-preserving measurable equivalence
       `φ : (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) ≃ᵐ GaugeConfig L.E`
       identifying `jointWilsonAction sp β` with `wilsonAction β L (φ ·)`,
       `jointWilsonZ sp β μH = wilsonZ β L (prodHaarMeasure L.E μH)` and
       `(jointWilsonMeasure sp β μH (φ ⁻¹' A)).toReal = (wilsonMeasure β L (prodHaarMeasure L.E μH) A).toReal`
       for every measurable event `A`.
  2. **End-to-End 4D Weak-Coupling Large-Field & Anti-Cancellation Closure:**
     - `su2_4d_weak_coupling_large_field_closure`: volume-independent threshold `β₀(ε, c_p) ≥ 1`
       valid for ALL `V = 2^k₀ * 2^k₁ * 2^k₂ * 2^k₃`, ALL 4D lattices (`L.E = 4*V, L.P = 6*V`)
       with spanning tree of `V - 1` edges, and ALL `β ≥ β₀`, simultaneously establishing:
       (a) gauge-fixed free-energy bound `1 / smallFieldZ β L ≤ exp (kappaGaugeFixed4D V β * V)`
           with `0 < (1/2) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β`,
       (b) volume-uniform multi-cell exponential suppression `≤ exp(-(1/2) * β * ε * c_p * |S|)`
           and single-cell probability bound `≤ exp(-(1/2) * β * ε * c_p)`.
     - `su2_4d_weak_coupling_full_large_field_closure`: specialization at `ε = 1 / 12`, `c_p = 1`
       with a single-plaquette cell covering each of the 6 incident plaquettes of a link,
       producing a volume-independent `β₀ ≥ 1` such that for ALL `β ≥ β₀`:
       (a) gauge-fixed free-energy discharge,
       (b) volume-uniform multi-cell & single-cell exponential suppression,
       (c) volume-uniform staple-cancellation suppression
           `P(sixStapleFieldNorm (staples U) < 5) ≤ 6 * exp (-(1 / 24) * β)`,
       (d) weak-coupling single-link defect exponential tail for every `0 < δ ≤ 1` (no assumed
           staple lower bound, but still under the theorem's hypotheses `HasWeylSemicircleLaw μH`,
           `Is4DReflectionPositive` of the cell expectation, and a supplied measure-preserving
           split `(sp, φ)` matching `L`; none of these is constructed in this module):
           `P(linkDefectEvent sp (1 - δ)) ≤ 6 * exp (-(1 / 24) * β) + (4 * π / (δ * √δ)) * exp (-5 * β * δ / 2)`.
       `β₀` is existential; with `kappaGaugeFixed4D` the least admissible value is about
       `1.9 × 10³` (bare coupling), so (a)-(d) are deep weak-coupling statements.
     - `tendsto_weak_coupling_link_defect_bound_zero`: proves that the volume-independent
       upper bound in (d) tends to `0` as `β → ∞` for every `δ > 0`.
  3. **Exact Discrete Hodge / Coulomb-Gauge Coercivity on Any Finite Cell Complex & `FiniteLattice`:**
     - `hodgeLaplacian d₀ d₁ := d₁ᵀ * d₁ + d₀ * d₀ᵀ`, `coulombDiv d₀ A c := d₀ᵀ.mulVec (A c)`.
     - `hodgeLaplacian_isSymm`, `hodgeLaplacian_posSemidef`, `mem_ker_hodgeLaplacian_iff`,
       and `hodge_exact_coexact_orthogonal` (from `d₁ * d₀ = 0`).
     - `discrete_hodge_energy_identity` (exact discrete Weitzenböck / Hodge identity):
       `∑ c : Fin 3, (‖d₁ *ᵥ A c‖₂² + ‖d₀ᵀ *ᵥ A c‖₂²) = ∑ c : Fin 3, dotProduct (A c) (Δ₁ *ᵥ A c)`.
     - `coulomb_gauge_curvature_eq_hodge_laplacian`: on Coulomb gauge `∀ c, d₀ᵀ *ᵥ A c = 0`,
       `∑ c, ∑ p, (d₁ *ᵥ A c p)² = ∑ c, dotProduct (A c) (Δ₁ *ᵥ A c)`.
     - `coulomb_gauge_spectral_coercivity`: spectral gap `λ_min` on `ker(Δ₁)⊥` in Coulomb gauge
       implies `λ_min * ∑ c, ∑ e, (A c e)² ≤ ∑ c, ∑ p, (d₁ *ᵥ A c p)²`.
     - Canonical cochain complex `latticeD0 L`, `latticeD1 L` on ANY `FiniteLattice`, with
       unconditional proof `latticeD1_mul_latticeD0_eq_zero : latticeD1 L * latticeD0 L = 0`
       from `L.plaqClosed`.
     - `su2_coulomb_gauge_small_field_action_lower_bound`: combining `coulomb_gauge_spectral_coercivity`
       with `SU2WeakCouplingCoercivity.su2_plaq_quadratic_coercivity` directly on `wilsonDefect L U`,
       proving that for any small-field `SU(2)` configuration (`0 ≤ halfTr (U e)`,
       `vec3NormSq (U e) ≤ r²`, `0 ≤ r ≤ 1/4`) in Coulomb gauge orthogonal to harmonic 1-forms,
       `(λ_min / 4) * ∑ e : Fin L.E, vec3NormSq (U e) - 72 * (L.P : ℝ) * r ^ 4 ≤ wilsonDefect L U`.

  `what_it_does_not_establish`:
  - Does NOT construct an explicit 4D periodic hypercubic `FiniteLattice` instance of size
    `2^k₀ × 2^k₁ × 2^k₂ × 2^k₃` and verify from first principles that its physical cell-product
    expectation satisfies `Is4DReflectionPositive` on all 4 axes, nor does it construct an
    explicit spanning tree `RootedForest` of `V - 1` edges on the 4D torus (these remain explicit
    geometric inputs to the closure theorems).
  - Does NOT prove `HasWeylSemicircleLaw canonicalHaarSU2` (identifying Mathlib's bi-invariant
    Haar measure on `SU2` with `s3HypersphericalMeasure`); it takes a bi-invariant probability
    measure `μH` satisfying `HasWeylSemicircleLaw μH` as explicit hypotheses.
  - Does NOT compute the explicit positive spectral gap `λ_min = 4 sin²(π / N)` of the discrete
    4D periodic torus Hodge Laplacian `Δ₁` via 4D discrete Fourier transform, nor does it prove
    global existence of Coulomb/Landau gauge representatives (Gribov copies) on `SU(2)` lattices.
  - Does NOT establish the infinite-volume (thermodynamic) limit, continuum limit (`a ↓ 0`),
    or mass gap of 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2WilsonFreeEnergyAndLargeFieldBridge
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge
import MathIR.YM.SU2PhysicalChessboardMatchingBridge
import MathIR.YM.SU2NoStapleCancellationBridge
import MathIR.YM.SU2WeakCouplingCoercivityAndRGStepBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Filter Matrix
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2PhysicalChessboard
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2PhysicalWeakStapleBound
open MathIR.YM.SU2NoStapleCancellation
open MathIR.YM.SU2WeakCouplingCoercivity

namespace MathIR.YM.SU2WeakCouplingClosure

noncomputable section

-- ============================================================================
-- Section 1: Measure-Preserving Bridge from Split Wilson Measure to Full Lattice
-- ============================================================================

/-- **Exact Partition-Function Equality under a Measure-Preserving Lattice Split:**
    If `φ` is a measurable equivalence pushing `splitProdHaar sp μH` forward to
    `prodHaarMeasure L.E μH` and identifying `jointWilsonAction sp β` with
    `wilsonAction β L (φ ·)`, then
    `jointWilsonZ sp β μH = wilsonZ β L (prodHaarMeasure L.E μH)`. -/
theorem splitLinkToLatticeZ_eq
    (L : FiniteLattice) (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (φ : (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) ≃ᵐ GaugeConfig L.E)
    (hmp : MeasurePreserving φ (splitProdHaar sp μH) (prodHaarMeasure L.E μH))
    (hact : ∀ q, jointWilsonAction sp β q.1 q.2.1 q.2.2 = wilsonAction β L (φ q)) :
    jointWilsonZ sp β μH = wilsonZ β L (prodHaarMeasure L.E μH) := by
  unfold jointWilsonZ wilsonZ wilsonBoltzmann
  have hfun :
      (fun q : SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext =>
        Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) =
      (fun U : GaugeConfig L.E => Real.exp (wilsonAction β L U)) ∘ φ := by
    funext q
    exact congrArg Real.exp (hact q)
  rw [hfun]
  exact hmp.integral_comp' (g := fun U => Real.exp (wilsonAction β L U))

/-- **Exact Event-Probability Equality under a Measure-Preserving Lattice Split:**
    Under the same hypotheses as `splitLinkToLatticeZ_eq`, for every measurable event
    `A : Set (GaugeConfig L.E)`,
    `(jointWilsonMeasure sp β μH (φ ⁻¹' A)).toReal = (wilsonMeasure β L (prodHaarMeasure L.E μH) A).toReal`. -/
theorem splitLinkToLatticeMeasure_eq
    (L : FiniteLattice) (sp : SixStapleExternalSplit) (β : ℝ)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (φ : (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) ≃ᵐ GaugeConfig L.E)
    (hmp : MeasurePreserving φ (splitProdHaar sp μH) (prodHaarMeasure L.E μH))
    (hact : ∀ q, jointWilsonAction sp β q.1 q.2.1 q.2.2 = wilsonAction β L (φ q))
    {A : Set (GaugeConfig L.E)} (hA : MeasurableSet A) :
    (jointWilsonMeasure sp β μH (φ ⁻¹' A)).toReal =
      (wilsonMeasure β L (prodHaarMeasure L.E μH) A).toReal := by
  have hZ : jointWilsonZ sp β μH = wilsonZ β L (prodHaarMeasure L.E μH) :=
    splitLinkToLatticeZ_eq L sp β μH φ hmp hact
  rw [jointWilsonMeasure_toReal_eq sp β μH (hmp.measurable hA)]
  have hnum :
      ∫ q, (φ ⁻¹' A).indicator (fun _ => (1 : ℝ)) q *
          Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2) ∂(splitProdHaar sp μH) =
        ∫ U, A.indicator (fun _ => (1 : ℝ)) U *
          wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) := by
    have hcomp :
        (fun q => (φ ⁻¹' A).indicator (fun _ => (1 : ℝ)) q *
            Real.exp (jointWilsonAction sp β q.1 q.2.1 q.2.2)) =
        (fun U => A.indicator (fun _ => (1 : ℝ)) U * wilsonBoltzmann β L U) ∘ φ := by
      funext q
      dsimp only [Function.comp_apply, wilsonBoltzmann]
      rw [hact q]
      by_cases hq : φ q ∈ A <;> simp [hq]
    rw [hcomp]
    exact hmp.integral_comp' (g := fun U => A.indicator (fun _ => (1 : ℝ)) U * wilsonBoltzmann β L U)
  rw [hZ, hnum]
  have hZpos : 0 < wilsonZ β L (prodHaarMeasure L.E μH) :=
    wilsonZ_pos β L (prodHaarMeasure L.E μH)
  have hmeas_lhs :
      (wilsonMeasure β L (prodHaarMeasure L.E μH) A).toReal =
        (wilsonZ β L (prodHaarMeasure L.E μH))⁻¹ *
          ∫ U, A.indicator (fun _ => (1 : ℝ)) U *
            wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) := by
    unfold wilsonMeasure
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le]
    congr 1
    have hrew :
        (fun U => A.indicator (fun _ => (1 : ℝ)) U * wilsonBoltzmann β L U) =
          A.indicator (fun U => wilsonBoltzmann β L U) := by
      funext U
      by_cases hU : U ∈ A <;> simp [hU]
    rw [hrew, integral_indicator hA,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_wilsonBoltzmann β L (prodHaarMeasure L.E μH)).integrableOn
        (Eventually.of_forall fun U => (wilsonBoltzmann_pos β L U).le)]
    exact ENNReal.toReal_ofReal (integral_nonneg fun U => (wilsonBoltzmann_pos β L U).le)
  exact hmeas_lhs.symm

-- ============================================================================
-- Section 2: End-to-End Weak-Coupling Large-Field & Anti-Cancellation Closure
-- ============================================================================

/-- **General 4D Weak-Coupling Large-Field Closure (`su2_4d_weak_coupling_large_field_closure`):**
    Composes `SU2GaugeFixedFreeEnergy.chessboard_weak_coupling_kappa_discharged_uniform`
    with `SU2PhysicalChessboard.su2_physical_chessboard_unconditional_suppression` for ANY
    defect threshold `ε > 0` and ANY cell plaquette count `c_p ≥ 1`, with ZERO assumed `κ`
    and ZERO abstract matching predicate.
    Produces a single **volume-independent** threshold `β₀(ε, c_p) ≥ 1` such that for all
    4D periodic lattices (`V = 2^k₀ * 2^k₁ * 2^k₂ * 2^k₃`, `L.E = 4*V`, `L.P = 6*V`) with a
    `RootedForest` spanning tree of `V - 1` edges and `Is4DReflectionPositive`, and all `β ≥ β₀`:
    - (a) Gauge-fixed free-energy bound with `0 < (1/2) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β`,
    - (b) Volume-uniform multi-cell and single-cell exponential large-field suppression at
          explicit rate `-(1/2) * β * ε * c_p`. -/
theorem su2_4d_weak_coupling_large_field_closure
    {ε : ℝ} (hε : 0 < ε) {c_p : ℕ} (hcp : 1 ≤ c_p) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ) (L : FiniteLattice)
        (_hE : L.E = 4 * torus4DVol k₀ k₁ k₂ k₃)
        (_hP : L.P = 6 * torus4DVol k₀ k₁ k₂ k₃)
        (μH : Measure SU2) [IsProbabilityMeasure μH]
        [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
        (_hLaw : HasWeylSemicircleLaw μH)
        (isTree : Fin L.E → Prop) [DecidablePred isTree]
        (_F : RootedForest L isTree)
        (_hTree : (Finset.univ.filter isTree).card = torus4DVol k₀ k₁ k₂ k₃ - 1)
        (cellPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P))
        (_hdisj : Pairwise (fun c₁ c₂ => Disjoint (cellPlaqs c₁) (cellPlaqs c₂)))
        (_hcard : ∀ x, c_p ≤ (cellPlaqs x).card)
        (β : ℝ), β₀ ≤ β →
        Is4DReflectionPositive (physicalCellExpect β ε L (prodHaarMeasure L.E μH) cellPlaqs) →
        (1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
            Real.exp (kappaGaugeFixed4D (torus4DVol k₀ k₁ k₂ k₃) β *
              (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) ∧
          0 < (1 / 2 : ℝ) * β * ε * (c_p : ℝ) ∧
          (1 / 2 : ℝ) * β * ε * (c_p : ℝ) ≤
            β * ε * (c_p : ℝ) - kappaGaugeFixed4D (torus4DVol k₀ k₁ k₂ k₃) β) ∧
        (∀ S : Finset (Torus4D k₀ k₁ k₂ k₃),
          ∫ U, (∏ x ∈ S, cellDefectInd L ε (cellPlaqs x) U)
              ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) ≤
            Real.exp (-(1 / 2 : ℝ) * β * ε * (c_p : ℝ) * (S.card : ℝ))) ∧
        (∀ x₀ : Torus4D k₀ k₁ k₂ k₃,
          (wilsonMeasure β L (prodHaarMeasure L.E μH)
              (cellDefectEvent L ε (cellPlaqs x₀))).toReal ≤
            Real.exp (-(1 / 2 : ℝ) * β * ε * (c_p : ℝ))) := by
  have hcp_pos : (0 : ℝ) < (c_p : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases chessboard_weak_coupling_kappa_discharged_uniform hε hcp_pos with ⟨β₀, hβ₀_ge1, hkap⟩
  refine ⟨β₀, hβ₀_ge1, ?_⟩
  intro k₀ k₁ k₂ k₃ L hE hP μH _ _ _ hLaw isTree _ F hTree cellPlaqs hdisj hcard β hβ hRP4
  set V : ℕ := torus4DVol k₀ k₁ k₂ k₃
  have hV_ge1 : 1 ≤ V := torus4DVol_pos k₀ k₁ k₂ k₃
  have hβ_nn : 0 ≤ β := by linarith
  have hfe := hkap L V hV_ge1 hE hP μH hLaw isTree F hTree β hβ
  have hcb := su2_physical_chessboard_unconditional_suppression hβ_nn hε.le L
    (prodHaarMeasure L.E μH) cellPlaqs hdisj hcard hRP4 hfe.1
  refine ⟨hfe, ?_, ?_⟩
  · intro S
    refine le_trans (hcb.1 S) (Real.exp_le_exp.mpr ?_)
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hfe.2.2]
  · intro x₀
    refine le_trans (hcb.2 x₀) (Real.exp_le_exp.mpr ?_)
    linarith [hfe.2.2]

/-- **Headline Theorem 1 (`su2_4d_weak_coupling_full_large_field_closure`):**
    **Complete End-to-End 4D Weak-Coupling Large-Field + Gauge-Fixed `κ` + Physical
    Chessboard + No-Staple-Cancellation + Unconditional Link-Defect Exponential Tail Closure.**
    With ZERO assumed `κ`, ZERO abstract matching predicate, and ZERO assumed lower bound on
    `‖∑_{i=1}^6 S_i‖` (but assuming `HasWeylSemicircleLaw μH` and `Is4DReflectionPositive`
    of the physical cell expectation; both are discharged only in
    `SU2WeakCouplingTorusGeometryAndChessboardClosure` for `(2^k)^4`, `k ≥ 2`), produces a
    single **volume-independent** threshold `β₀ ≥ 1` such that
    for EVERY 4D periodic lattice `L` of volume `V = 2^k₀ * 2^k₁ * 2^k₂ * 2^k₃` (`L.E = 4*V`,
    `L.P = 6*V`) with a `RootedForest` spanning tree of `V - 1` edges, disjoint cells
    (`c_p = 1`) satisfying `Is4DReflectionPositive` at `ε = 1 / 12`, and EVERY `β ≥ β₀`:
    - **(a)** Gauge-fixed free-energy bound:
      `1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤ exp (kappaGaugeFixed4D V β * V)` with
      `0 < (1 / 24) * β ≤ (1 / 12) * β - kappaGaugeFixed4D V β`,
    - **(b)** Volume-uniform multi-cell & single-cell exponential large-field suppression:
      `∫ U, (∏ x ∈ S, cellDefectInd L (1 / 12) (cellPlaqs x) U) ∂(wilsonMeasure β L ...) ≤ exp (-(1 / 24) * β * |S|)`
      and `(wilsonMeasure β L ... (cellDefectEvent L (1 / 12) (cellPlaqs x₀))).toReal ≤ exp (-(1 / 24) * β)`,
    - **(c)** Volume-uniform staple-cancellation exponential suppression:
      for any link `e` whose 6 incident plaquettes `incPlaq i` each form a single-plaquette
      cell `cellPlaqs (incCell i) = {incPlaq i}`,
      `(wilsonMeasure β L ... {U | sixStapleFieldNorm (staples U) < 5}).toReal ≤ 6 * exp (-(1 / 24) * β)`,
    - **(d)** Weak-coupling single-link defect exponential tail (no assumed staple lower bound;
      the split realization below is a hypothesis, not constructed here):
      for any measure-preserving `SixStapleExternalSplit` realization `(sp, φ)` of `(L, incPlaq)`
      and every `0 < δ ≤ 1`,
      `(jointWilsonMeasure sp β μH (linkDefectEvent sp (1 - δ))).toReal ≤ 6 * exp (-(1 / 24) * β) + (4 * π / (δ * √δ)) * exp (-5 * β * δ / 2)`. -/
theorem su2_4d_weak_coupling_full_large_field_closure :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (k₀ k₁ k₂ k₃ : ℕ) (L : FiniteLattice)
        (_hE : L.E = 4 * torus4DVol k₀ k₁ k₂ k₃)
        (_hP : L.P = 6 * torus4DVol k₀ k₁ k₂ k₃)
        (μH : Measure SU2) [IsProbabilityMeasure μH]
        [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
        (_hLaw : HasWeylSemicircleLaw μH)
        (isTree : Fin L.E → Prop) [DecidablePred isTree]
        (_F : RootedForest L isTree)
        (_hTree : (Finset.univ.filter isTree).card = torus4DVol k₀ k₁ k₂ k₃ - 1)
        (cellPlaqs : Torus4D k₀ k₁ k₂ k₃ → Finset (Fin L.P))
        (_hdisj : Pairwise (fun c₁ c₂ => Disjoint (cellPlaqs c₁) (cellPlaqs c₂)))
        (_hcard : ∀ x, 1 ≤ (cellPlaqs x).card)
        (β : ℝ), β₀ ≤ β →
        Is4DReflectionPositive
          (physicalCellExpect β (1 / 12) L (prodHaarMeasure L.E μH) cellPlaqs) →
        -- (a) Gauge-fixed free-energy bound
        (1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
            Real.exp (kappaGaugeFixed4D (torus4DVol k₀ k₁ k₂ k₃) β *
              (torus4DVol k₀ k₁ k₂ k₃ : ℝ)) ∧
          0 < (1 / 24 : ℝ) * β ∧
          (1 / 24 : ℝ) * β ≤
            (1 / 12 : ℝ) * β - kappaGaugeFixed4D (torus4DVol k₀ k₁ k₂ k₃) β) ∧
        -- (b) Volume-uniform multi-cell & single-cell exponential suppression
        ((∀ S : Finset (Torus4D k₀ k₁ k₂ k₃),
            ∫ U, (∏ x ∈ S, cellDefectInd L (1 / 12) (cellPlaqs x) U)
                ∂(wilsonMeasure β L (prodHaarMeasure L.E μH)) ≤
              Real.exp (-(1 / 24 : ℝ) * β * (S.card : ℝ))) ∧
          (∀ x₀ : Torus4D k₀ k₁ k₂ k₃,
            (wilsonMeasure β L (prodHaarMeasure L.E μH)
                (cellDefectEvent L (1 / 12) (cellPlaqs x₀))).toReal ≤
              Real.exp (-(1 / 24 : ℝ) * β))) ∧
        -- (c) Volume-uniform staple-cancellation exponential suppression
        (∀ (e : Fin L.E) (incPlaq : Fin 6 → Fin L.P)
          (incCell : Fin 6 → Torus4D k₀ k₁ k₂ k₃)
          (_hsingle : ∀ i : Fin 6, cellPlaqs (incCell i) = {incPlaq i})
          (staples : GaugeConfig L.E → Fin 6 → SU2)
          (_hinc : ∀ U : GaugeConfig L.E, ∀ i : Fin 6,
            halfTr (plaqHolonomy L U (incPlaq i)) = halfTr (U e * staples U i)),
          (wilsonMeasure β L (prodHaarMeasure L.E μH)
              { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }).toReal ≤
            6 * Real.exp (-(1 / 24 : ℝ) * β)) ∧
        -- (d) Unconditional weak-coupling single-link defect exponential tail
        (∀ (sp : SixStapleExternalSplit)
          (φ : (SU2 × GaugeConfig sp.E_bdy × GaugeConfig sp.E_ext) ≃ᵐ GaugeConfig L.E)
          (_hmp : MeasurePreserving φ (splitProdHaar sp μH) (prodHaarMeasure L.E μH))
          (_hact : ∀ q, jointWilsonAction sp β q.1 q.2.1 q.2.2 = wilsonAction β L (φ q))
          (incPlaq : Fin 6 → Fin L.P)
          (incCell : Fin 6 → Torus4D k₀ k₁ k₂ k₃)
          (_hsingle : ∀ i : Fin 6, cellPlaqs (incCell i) = {incPlaq i})
          (_hmatch : ∀ q, ∀ i : Fin 6,
            halfTr (q.1 * sp.staples q.2.1 i) = halfTr (plaqHolonomy L (φ q) (incPlaq i)))
          {δ : ℝ}, 0 < δ → δ ≤ 1 →
          (jointWilsonMeasure sp β μH (linkDefectEvent sp (1 - δ))).toReal ≤
            6 * Real.exp (-(1 / 24 : ℝ) * β) +
              (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2)) := by
  rcases su2_4d_weak_coupling_large_field_closure (ε := (1 / 12 : ℝ)) (by norm_num)
    (c_p := 1) le_rfl with ⟨β₀, hβ₀_ge1, hmain⟩
  refine ⟨β₀, hβ₀_ge1, ?_⟩
  intro k₀ k₁ k₂ k₃ L hE hP μH _ _ _ hLaw isTree _ F hTree cellPlaqs hdisj hcard β hβ hRP4
  have hβ_nn : 0 ≤ β := by linarith
  have hres := hmain k₀ k₁ k₂ k₃ L hE hP μH hLaw isTree F hTree cellPlaqs hdisj hcard β hβ hRP4
  -- Single-plaquette bound helper shared by (c) and (d)
  have hsingle_plaq :
      ∀ (p : Fin L.P) (x : Torus4D k₀ k₁ k₂ k₃), cellPlaqs x = {p} →
        (wilsonMeasure β L (prodHaarMeasure L.E μH)
          { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U p) }).toReal ≤
          Real.exp (-(1 / 24 : ℝ) * β) := by
    intro p x hx
    have hsub :
        { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U p) } ⊆
          cellDefectEvent L (1 / 12) (cellPlaqs x) := by
      intro U hU
      rw [hx]
      intro p' hp'
      rw [Finset.mem_singleton.mp hp']
      exact le_of_lt hU
    have hmono :
        (wilsonMeasure β L (prodHaarMeasure L.E μH)
          { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U p) }).toReal ≤
          (wilsonMeasure β L (prodHaarMeasure L.E μH)
            (cellDefectEvent L (1 / 12) (cellPlaqs x))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hcell := hres.2.2 x
    have hexp : -(1 / 2 : ℝ) * β * (1 / 12 : ℝ) * ((1 : ℕ) : ℝ) = -(1 / 24 : ℝ) * β := by
      push_cast; ring
    rw [hexp] at hcell
    exact le_trans hmono hcell
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- (a) Gauge-fixed free-energy bound
    refine ⟨hres.1.1, ?_, ?_⟩
    · have h := hres.1.2.1; push_cast at h; linarith
    · have h := hres.1.2.2; push_cast at h; linarith
  · -- (b1) Multi-cell exponential suppression
    intro S
    have h := hres.2.1 S
    have hexp : -(1 / 2 : ℝ) * β * (1 / 12 : ℝ) * ((1 : ℕ) : ℝ) * (S.card : ℝ) =
        -(1 / 24 : ℝ) * β * (S.card : ℝ) := by
      push_cast; ring
    rwa [hexp] at h
  · -- (b2) Single-cell exponential suppression
    intro x₀
    have h := hres.2.2 x₀
    have hexp : -(1 / 2 : ℝ) * β * (1 / 12 : ℝ) * ((1 : ℕ) : ℝ) = -(1 / 24 : ℝ) * β := by
      push_cast; ring
    rwa [hexp] at h
  · -- (c) Volume-uniform staple-cancellation exponential suppression
    intro e incPlaq incCell hsingle staples hinc
    calc
      (wilsonMeasure β L (prodHaarMeasure L.E μH)
          { U : GaugeConfig L.E | sixStapleFieldNorm (staples U) < 5 }).toReal
          ≤ ∑ i : Fin 6,
              (wilsonMeasure β L (prodHaarMeasure L.E μH)
                { U : GaugeConfig L.E |
                  (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }).toReal :=
            prob_staple_cancellation_le β L (prodHaarMeasure L.E μH) e incPlaq staples hinc
      _ ≤ ∑ _i : Fin 6, Real.exp (-(1 / 24 : ℝ) * β) :=
            Finset.sum_le_sum fun i _ => hsingle_plaq (incPlaq i) (incCell i) (hsingle i)
      _ = 6 * Real.exp (-(1 / 24 : ℝ) * β) := by simp
  · -- (d) Unconditional weak-coupling single-link defect exponential tail
    intro sp φ hmp hact incPlaq incCell hsingle hmatch δ hδ0 hδ1
    have htail := unconditional_weak_coupling_link_defect_exp_tail sp hβ_nn hδ0 hδ1 μH hLaw
    have hsum_le :
        ∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal ≤
          6 * Real.exp (-(1 / 24 : ℝ) * β) := by
      calc
        ∑ i : Fin 6, (jointWilsonMeasure sp β μH (centralPlaqDefectEvent sp i (1 / 12))).toReal
            ≤ ∑ _i : Fin 6, Real.exp (-(1 / 24 : ℝ) * β) := by
              refine Finset.sum_le_sum fun i _ => ?_
              let A_i : Set (GaugeConfig L.E) :=
                { U : GaugeConfig L.E | (1 / 12 : ℝ) < 1 - halfTr (plaqHolonomy L U (incPlaq i)) }
              have hA_meas : MeasurableSet A_i := by
                have hcont : Continuous (fun U : GaugeConfig L.E =>
                    1 - halfTr (plaqHolonomy L U (incPlaq i))) :=
                  continuous_const.sub
                    (continuous_halfTr.comp (continuous_plaqHolonomy L (incPlaq i)))
                exact (isOpen_Ioi.preimage hcont).measurableSet
              have hpre : centralPlaqDefectEvent sp i (1 / 12) = φ ⁻¹' A_i := by
                ext q
                simp only [centralPlaqDefectEvent, A_i, Set.mem_preimage, Set.mem_setOf_eq,
                  hmatch q i]
              rw [hpre, splitLinkToLatticeMeasure_eq L sp β μH φ hmp hact hA_meas]
              exact hsingle_plaq (incPlaq i) (incCell i) (hsingle i)
        _ = 6 * Real.exp (-(1 / 24 : ℝ) * β) := by simp
    linarith

/-- The volume-uniform weak-coupling link-defect upper bound
    `6 * exp (-(1 / 24) * β) + (4 * π / (δ * √δ)) * exp (-5 * β * δ / 2)`
    decays exponentially to `0` as `β → ∞` for every `0 < δ`, completely uniformly in
    the 4D lattice volume `V`. -/
theorem tendsto_weak_coupling_link_defect_bound_zero {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto
      (fun β : ℝ =>
        6 * Real.exp (-(1 / 24 : ℝ) * β) +
          (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun β : ℝ => 6 * Real.exp (-(1 / 24 : ℝ) * β)) atTop (nhds 0) := by
    have harg : Tendsto (fun β : ℝ => -(1 / 24 : ℝ) * β) atTop atBot := by
      have hpos : Tendsto (fun β : ℝ => β * (1 / 24 : ℝ)) atTop atTop :=
        Tendsto.atTop_mul_const (by norm_num) tendsto_id
      have hneg : Tendsto (fun β : ℝ => -(β * (1 / 24 : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hpos
      exact hneg.congr fun β => by ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (6 : ℝ)
  have h2 :
      Tendsto
        (fun β : ℝ => (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2))
        atTop (nhds 0) := by
    have harg : Tendsto (fun β : ℝ => -5 * β * δ / 2) atTop atBot := by
      have hpos : Tendsto (fun β : ℝ => β * (5 * δ / 2)) atTop atTop :=
        Tendsto.atTop_mul_const (by positivity) tendsto_id
      have hneg : Tendsto (fun β : ℝ => -(β * (5 * δ / 2))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hpos
      exact hneg.congr fun β => by ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (4 * Real.pi / (δ * Real.sqrt δ))
  simpa using h1.add h2

-- ============================================================================
-- Section 3: Exact Discrete Hodge / Coulomb-Gauge Coercivity on Any Cell Complex
-- ============================================================================

/-- Discrete Hodge 1-form Laplacian `Δ₁ := d₁ᵀ * d₁ + d₀ * d₀ᵀ` on a finite oriented
    cell complex with coboundary matrices `d₀ : Matrix (Fin E) (Fin V) ℝ` and
    `d₁ : Matrix (Fin P) (Fin E) ℝ`. -/
def hodgeLaplacian {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ) :
    Matrix (Fin E) (Fin E) ℝ :=
  d₁ᵀ * d₁ + d₀ * d₀ᵀ

/-- Coulomb / Landau gauge divergence `divA c := d₀ᵀ *ᵥ A c` for a 3-component `su(2)`
    gauge field `A : Fin 3 → (Fin E → ℝ)`. -/
def coulombDiv {V E : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (A : Fin 3 → (Fin E → ℝ)) (c : Fin 3) :
    Fin V → ℝ :=
  d₀ᵀ.mulVec (A c)

/-- Symmetry of the discrete Hodge 1-form Laplacian: `(Δ₁)ᵀ = Δ₁`. -/
theorem hodgeLaplacian_isSymm {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ) :
    (hodgeLaplacian d₀ d₁)ᵀ = hodgeLaplacian d₀ d₁ := by
  unfold hodgeLaplacian
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose]

/-- Single-component exact discrete Hodge / Weitzenböck identity:
    `‖d₁ *ᵥ v‖₂² + ‖d₀ᵀ *ᵥ v‖₂² = ⟨v, Δ₁ *ᵥ v⟩`. -/
theorem discrete_hodge_energy_identity_single {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (v : Fin E → ℝ) :
    (∑ p : Fin P, (d₁.mulVec v p) ^ 2) + (∑ x : Fin V, (d₀ᵀ.mulVec v x) ^ 2) =
      dotProduct v ((hodgeLaplacian d₀ d₁).mulVec v) := by
  have h1 : ∑ p : Fin P, (d₁.mulVec v p) ^ 2 = dotProduct v ((d₁ᵀ * d₁).mulVec v) := by
    calc
      ∑ p : Fin P, (d₁.mulVec v p) ^ 2
          = dotProduct (d₁.mulVec v) (d₁.mulVec v) := by
            simp [dotProduct, sq]
      _ = dotProduct (vecMul v d₁ᵀ) (d₁.mulVec v) := by
            rw [vecMul_transpose]
      _ = dotProduct v (d₁ᵀ.mulVec (d₁.mulVec v)) := by
            rw [← dotProduct_mulVec]
      _ = dotProduct v ((d₁ᵀ * d₁).mulVec v) := by
            rw [mulVec_mulVec]
  have h2 : ∑ x : Fin V, (d₀ᵀ.mulVec v x) ^ 2 = dotProduct v ((d₀ * d₀ᵀ).mulVec v) := by
    calc
      ∑ x : Fin V, (d₀ᵀ.mulVec v x) ^ 2
          = dotProduct (d₀ᵀ.mulVec v) (d₀ᵀ.mulVec v) := by
            simp [dotProduct, sq]
      _ = dotProduct (vecMul v d₀) (d₀ᵀ.mulVec v) := by
            rw [← transpose_transpose d₀, vecMul_transpose, transpose_transpose]
      _ = dotProduct v (d₀.mulVec (d₀ᵀ.mulVec v)) := by
            rw [← dotProduct_mulVec]
      _ = dotProduct v ((d₀ * d₀ᵀ).mulVec v) := by
            rw [mulVec_mulVec]
  rw [h1, h2]
  unfold hodgeLaplacian
  rw [add_mulVec, dotProduct_add]

/-- Positive semidefiniteness of the discrete Hodge 1-form Laplacian `Δ₁`. -/
theorem hodgeLaplacian_posSemidef {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (v : Fin E → ℝ) :
    0 ≤ dotProduct v ((hodgeLaplacian d₀ d₁).mulVec v) := by
  rw [← discrete_hodge_energy_identity_single]
  positivity

/-- Exact characterization of discrete harmonic 1-forms:
    `Δ₁ *ᵥ v = 0 ↔ d₁ *ᵥ v = 0 ∧ d₀ᵀ *ᵥ v = 0` (closed and coclosed). -/
theorem mem_ker_hodgeLaplacian_iff {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (v : Fin E → ℝ) :
    (hodgeLaplacian d₀ d₁).mulVec v = 0 ↔ d₁.mulVec v = 0 ∧ d₀ᵀ.mulVec v = 0 := by
  constructor
  · intro hker
    have hE := discrete_hodge_energy_identity_single d₀ d₁ v
    rw [hker, dotProduct_zero] at hE
    have h1_nn : 0 ≤ ∑ p : Fin P, (d₁.mulVec v p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2_nn : 0 ≤ ∑ x : Fin V, (d₀ᵀ.mulVec v x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1_zero : ∑ p : Fin P, (d₁.mulVec v p) ^ 2 = 0 := by linarith
    have h2_zero : ∑ x : Fin V, (d₀ᵀ.mulVec v x) ^ 2 = 0 := by linarith
    constructor
    · funext p
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1_zero p
        (Finset.mem_univ p)
      exact sq_eq_zero_iff.mp hp
    · funext x
      have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2_zero x
        (Finset.mem_univ x)
      exact sq_eq_zero_iff.mp hx
  · rintro ⟨h1, h2⟩
    unfold hodgeLaplacian
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_zero, mulVec_zero, add_zero]

/-- **Exact Discrete Hodge Orthogonality (`im d₀ ⊥ im d₁ᵀ`):**
    From the cochain identity `d₁ * d₀ = 0`, every exact 1-form `d₀ *ᵥ f` is orthogonal
    to every coexact 1-form `d₁ᵀ *ᵥ ω`. -/
theorem hodge_exact_coexact_orthogonal {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (hd : d₁ * d₀ = 0) (f : Fin V → ℝ) (ω : Fin P → ℝ) :
    dotProduct (d₀.mulVec f) (d₁ᵀ.mulVec ω) = 0 := by
  calc
    dotProduct (d₀.mulVec f) (d₁ᵀ.mulVec ω)
        = dotProduct (d₁ᵀ.mulVec ω) (d₀.mulVec f) := dotProduct_comm _ _
    _ = dotProduct (vecMul ω d₁) (d₀.mulVec f) := by
          rw [← transpose_transpose d₁, vecMul_transpose, transpose_transpose]
    _ = dotProduct ω (d₁.mulVec (d₀.mulVec f)) := by
          rw [← dotProduct_mulVec]
    _ = dotProduct ω ((d₁ * d₀).mulVec f) := by
          rw [mulVec_mulVec]
    _ = 0 := by
          rw [hd, zero_mulVec, dotProduct_zero]

/-- **Headline Theorem 2 (`discrete_hodge_energy_identity`):**
    **Exact Discrete Weitzenböck / Hodge Energy Identity for `su(2)` Gauge Fields:**
    For any 3-component `su(2)` gauge field `A : Fin 3 → (Fin E → ℝ)`,
    `∑ c : Fin 3, (‖d₁ *ᵥ A c‖₂² + ‖d₀ᵀ *ᵥ A c‖₂²) = ∑ c : Fin 3, dotProduct (A c) (Δ₁ *ᵥ A c)`. -/
theorem discrete_hodge_energy_identity {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (A : Fin 3 → (Fin E → ℝ)) :
    ∑ c : Fin 3,
        ((∑ p : Fin P, (d₁.mulVec (A c) p) ^ 2) +
         (∑ x : Fin V, (coulombDiv d₀ A c x) ^ 2)) =
      ∑ c : Fin 3, dotProduct (A c) ((hodgeLaplacian d₀ d₁).mulVec (A c)) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  exact discrete_hodge_energy_identity_single d₀ d₁ (A c)

/-- **Headline Theorem 3 (`coulomb_gauge_curvature_eq_hodge_laplacian`):**
    On the Coulomb/Landau gauge subspace `∀ c, d₀ᵀ *ᵥ A c = 0`, the linearized Wilson
    curvature energy equals the exact discrete Hodge Laplacian quadratic form:
    `∑ c : Fin 3, ∑ p : Fin P, (d₁ *ᵥ A c p)² = ∑ c : Fin 3, dotProduct (A c) (Δ₁ *ᵥ A c)`. -/
theorem coulomb_gauge_curvature_eq_hodge_laplacian {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    (A : Fin 3 → (Fin E → ℝ))
    (hCoulomb : ∀ c : Fin 3, coulombDiv d₀ A c = 0) :
    ∑ c : Fin 3, ∑ p : Fin P, (d₁.mulVec (A c) p) ^ 2 =
      ∑ c : Fin 3, dotProduct (A c) ((hodgeLaplacian d₀ d₁).mulVec (A c)) := by
  rw [← discrete_hodge_energy_identity d₀ d₁ A]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [hCoulomb c]

/-- **Headline Theorem 4 (`coulomb_gauge_spectral_coercivity`):**
    If the discrete Hodge Laplacian `Δ₁` has spectral gap `λ_min` on the Coulomb-gauge
    orthogonal complement of harmonic 1-forms, then on that subspace the linearized Wilson
    curvature satisfies the exact coercive lower bound:
    `λ_min * ∑ c : Fin 3, ∑ e : Fin E, (A c e)² ≤ ∑ c : Fin 3, ∑ p : Fin P, (d₁ *ᵥ A c p)²`. -/
theorem coulomb_gauge_spectral_coercivity {V E P : ℕ}
    (d₀ : Matrix (Fin E) (Fin V) ℝ) (d₁ : Matrix (Fin P) (Fin E) ℝ)
    {lamMin : ℝ}
    (hgap : ∀ v : Fin E → ℝ,
      d₀ᵀ.mulVec v = 0 →
      (∀ h : Fin E → ℝ, (hodgeLaplacian d₀ d₁).mulVec h = 0 → dotProduct v h = 0) →
      lamMin * (∑ e : Fin E, (v e) ^ 2) ≤ dotProduct v ((hodgeLaplacian d₀ d₁).mulVec v))
    (A : Fin 3 → (Fin E → ℝ))
    (hCoulomb : ∀ c : Fin 3, coulombDiv d₀ A c = 0)
    (hOrth : ∀ c : Fin 3, ∀ h : Fin E → ℝ,
      (hodgeLaplacian d₀ d₁).mulVec h = 0 → dotProduct (A c) h = 0) :
    lamMin * ∑ c : Fin 3, ∑ e : Fin E, (A c e) ^ 2 ≤
      ∑ c : Fin 3, ∑ p : Fin P, (d₁.mulVec (A c) p) ^ 2 := by
  rw [coulomb_gauge_curvature_eq_hodge_laplacian d₀ d₁ A hCoulomb, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => hgap (A c) (hCoulomb c) (hOrth c)

-- ============================================================================
-- Section 4: Canonical Cochain Complex on Any `FiniteLattice` & Full Small-Field
--            Physical `SU(2)` Wilson Action Coercivity in Coulomb Gauge
-- ============================================================================

/-- Canonical edge-gradient coboundary matrix `d₀ : Matrix (Fin L.E) (Fin L.V) ℝ`
    associated to any `FiniteLattice`: `(d₀ *ᵥ f) e = f (L.dst e) - f (L.src e)`. -/
def latticeD0 (L : FiniteLattice) : Matrix (Fin L.E) (Fin L.V) ℝ :=
  fun e v => (if L.dst e = v then (1 : ℝ) else 0) - (if L.src e = v then (1 : ℝ) else 0)

/-- Canonical plaquette-curl coboundary matrix `d₁ : Matrix (Fin L.P) (Fin L.E) ℝ`
    associated to any `FiniteLattice`:
    `(d₁ *ᵥ a) p = ∑ k : Fin 4, (if L.plaqSigns p k then a (L.plaqEdges p k) else -a (L.plaqEdges p k))`. -/
def latticeD1 (L : FiniteLattice) : Matrix (Fin L.P) (Fin L.E) ℝ :=
  fun p e => ∑ k : Fin 4, if L.plaqEdges p k = e then (if L.plaqSigns p k then (1 : ℝ) else -1) else 0

lemma latticeD0_mulVec (L : FiniteLattice) (f : Fin L.V → ℝ) (e : Fin L.E) :
    (latticeD0 L).mulVec f e = f (L.dst e) - f (L.src e) := by
  simp only [mulVec, dotProduct, latticeD0, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma latticeD1_mulVec (L : FiniteLattice) (a : Fin L.E → ℝ) (p : Fin L.P) :
    (latticeD1 L).mulVec a p =
      ∑ k : Fin 4, if L.plaqSigns p k then a (L.plaqEdges p k) else -a (L.plaqEdges p k) := by
  simp only [mulVec, dotProduct, latticeD1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrew :
      (fun e : Fin L.E =>
        (if L.plaqEdges p k = e then (if L.plaqSigns p k then (1 : ℝ) else -1) else 0) * a e) =
      fun e : Fin L.E =>
        if L.plaqEdges p k = e then (if L.plaqSigns p k then a e else -a e) else 0 := by
    funext e
    by_cases he : L.plaqEdges p k = e
    · subst he; cases L.plaqSigns p k <;> simp
    · simp [he]
  rw [hrew, Finset.sum_ite_eq]
  simp

/-- **Unconditional Cochain Identity `d₁ * d₀ = 0` on Every `FiniteLattice`:**
    Follows directly from the 4-link plaquette closure condition `L.plaqClosed`. -/
theorem latticeD1_mul_latticeD0_eq_zero (L : FiniteLattice) :
    latticeD1 L * latticeD0 L = 0 := by
  ext p v
  have hmul : (latticeD1 L * latticeD0 L) p v =
      (latticeD1 L).mulVec ((latticeD0 L).mulVec (Pi.single v (1 : ℝ))) p := by
    rw [mulVec_mulVec]
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hmul, latticeD1_mulVec]
  simp_rw [latticeD0_mulVec]
  set f : Fin L.V → ℝ := Pi.single v (1 : ℝ)
  have hterm : ∀ k : Fin 4,
      (if L.plaqSigns p k then f (L.dst (L.plaqEdges p k)) - f (L.src (L.plaqEdges p k))
        else -(f (L.dst (L.plaqEdges p k)) - f (L.src (L.plaqEdges p k)))) =
      f (orientedEnd L (L.plaqEdges p k) (L.plaqSigns p k)) -
        f (orientedStart L (L.plaqEdges p k) (L.plaqSigns p k)) := by
    intro k
    cases L.plaqSigns p k <;> simp [orientedStart, orientedEnd]
  simp_rw [hterm]
  rw [Fin.sum_univ_four]
  rcases L.plaqClosed p with ⟨h01, h12, h23, h30⟩
  change (f (if L.plaqSigns p 0 then L.dst (L.plaqEdges p 0) else L.src (L.plaqEdges p 0)) -
          f (if L.plaqSigns p 0 then L.src (L.plaqEdges p 0) else L.dst (L.plaqEdges p 0))) +
         (f (if L.plaqSigns p 1 then L.dst (L.plaqEdges p 1) else L.src (L.plaqEdges p 1)) -
          f (if L.plaqSigns p 1 then L.src (L.plaqEdges p 1) else L.dst (L.plaqEdges p 1))) +
         (f (if L.plaqSigns p 2 then L.dst (L.plaqEdges p 2) else L.src (L.plaqEdges p 2)) -
          f (if L.plaqSigns p 2 then L.src (L.plaqEdges p 2) else L.dst (L.plaqEdges p 2))) +
         (f (if L.plaqSigns p 3 then L.dst (L.plaqEdges p 3) else L.src (L.plaqEdges p 3)) -
          f (if L.plaqSigns p 3 then L.src (L.plaqEdges p 3) else L.dst (L.plaqEdges p 3))) = 0
  rw [h01, h12, h23, h30]
  ring

/-- 3-component `su(2)` Lie-algebra gauge field extracted from a physical `SU(2)` lattice
    configuration `U : GaugeConfig E` via `su2Field U c e := vec3 (U e) c`. -/
def su2Field {E : ℕ} (U : GaugeConfig E) : Fin 3 → (Fin E → ℝ) :=
  fun c e => vec3 (U e) c

lemma sum_su2Field_sq_eq_sum_vec3NormSq {E : ℕ} (U : GaugeConfig E) :
    ∑ c : Fin 3, ∑ e : Fin E, (su2Field U c e) ^ 2 =
      ∑ e : Fin E, vec3NormSq (U e) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_three]
  unfold su2Field vec3 vec3NormSq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

lemma plaqHolonomy_eq_plaq4 (L : FiniteLattice) (U : GaugeConfig L.E) (p : Fin L.P) :
    plaqHolonomy L U p =
      plaq4
        (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0))
        (orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1))
        (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2))⁻¹
        (orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))⁻¹ := by
  simp [plaqHolonomy, plaq4]

lemma vec3_orientedLink {E : ℕ} (U : GaugeConfig E) (e : Fin E) (s : Bool) (c : Fin 3) :
    vec3 (orientedLink U e s) c = if s then vec3 (U e) c else -vec3 (U e) c := by
  cases s with
  | true => simp [orientedLink]
  | false => simp [orientedLink, vec3_inv]

lemma halfTr_orientedLink {E : ℕ} (U : GaugeConfig E) (e : Fin E) (s : Bool) :
    halfTr (orientedLink U e s) = halfTr (U e) := by
  cases s <;> simp [orientedLink, halfTr_inv]

lemma vec3NormSq_orientedLink {E : ℕ} (U : GaugeConfig E) (e : Fin E) (s : Bool) :
    vec3NormSq (orientedLink U e s) = vec3NormSq (U e) := by
  cases s <;> simp [orientedLink, vec3NormSq_inv]

lemma latticeD1_su2Field_eq_linCurv (L : FiniteLattice) (U : GaugeConfig L.E)
    (p : Fin L.P) (c : Fin 3) :
    (latticeD1 L).mulVec (su2Field U c) p =
      linCurv
        (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0))
        (orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1))
        (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2))⁻¹
        (orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))⁻¹
        c := by
  rw [latticeD1_mulVec, Fin.sum_univ_four]
  unfold linCurv su2Field
  simp only [Pi.sub_apply, Pi.add_apply, vec3_inv, Pi.neg_apply, vec3_orientedLink]
  ring

/-- **Headline Theorem 5 (`su2_coulomb_gauge_small_field_action_lower_bound`):**
    **Combined Small-Field Physical `SU(2)` Wilson Action Coercivity in Coulomb Gauge:**
    On ANY `FiniteLattice` `L` whose discrete Hodge Laplacian
    `Δ₁ := hodgeLaplacian (latticeD0 L) (latticeD1 L)` has spectral gap `λ_min` on the
    Coulomb-gauge orthogonal complement of harmonic 1-forms:
    for ANY small-field `SU(2)` gauge configuration `U : GaugeConfig L.E` (`0 ≤ halfTr (U e)`,
    `vec3NormSq (U e) ≤ r ^ 2`, `0 ≤ r ≤ 1 / 4`) whose `su(2)` field `A := su2Field U` lies
    in Coulomb gauge (`∀ c, coulombDiv (latticeD0 L) A c = 0`) and is orthogonal to harmonic
    1-forms, the total physical `SU(2)` Wilson defect action satisfies:
    `(λ_min / 4) * ∑ e : Fin L.E, vec3NormSq (U e) - 72 * (L.P : ℝ) * r ^ 4 ≤ wilsonDefect L U`. -/
theorem su2_coulomb_gauge_small_field_action_lower_bound
    (L : FiniteLattice) {lamMin r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hgap : ∀ v : Fin L.E → ℝ,
      (latticeD0 L)ᵀ.mulVec v = 0 →
      (∀ h : Fin L.E → ℝ,
        (hodgeLaplacian (latticeD0 L) (latticeD1 L)).mulVec h = 0 → dotProduct v h = 0) →
      lamMin * (∑ e : Fin L.E, (v e) ^ 2) ≤
        dotProduct v ((hodgeLaplacian (latticeD0 L) (latticeD1 L)).mulVec v))
    (U : GaugeConfig L.E)
    (hhemi : ∀ e : Fin L.E, 0 ≤ halfTr (U e))
    (hsmall : ∀ e : Fin L.E, vec3NormSq (U e) ≤ r ^ 2)
    (hCoulomb : ∀ c : Fin 3, coulombDiv (latticeD0 L) (su2Field U) c = 0)
    (hOrth : ∀ c : Fin 3, ∀ h : Fin L.E → ℝ,
      (hodgeLaplacian (latticeD0 L) (latticeD1 L)).mulVec h = 0 →
        dotProduct (su2Field U c) h = 0) :
    (lamMin / 4) * (∑ e : Fin L.E, vec3NormSq (U e)) - 72 * (L.P : ℝ) * r ^ 4 ≤
      wilsonDefect L U := by
  have hcoerc_lin :
      lamMin * ∑ c : Fin 3, ∑ e : Fin L.E, (su2Field U c e) ^ 2 ≤
        ∑ c : Fin 3, ∑ p : Fin L.P, ((latticeD1 L).mulVec (su2Field U c) p) ^ 2 :=
    coulomb_gauge_spectral_coercivity (latticeD0 L) (latticeD1 L) hgap (su2Field U) hCoulomb hOrth
  rw [sum_su2Field_sq_eq_sum_vec3NormSq] at hcoerc_lin
  have hcurv_sum :
      ∑ c : Fin 3, ∑ p : Fin L.P, ((latticeD1 L).mulVec (su2Field U c) p) ^ 2 =
        ∑ p : Fin L.P,
          normSq3 (linCurv
            (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0))
            (orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1))
            (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2))⁻¹
            (orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))⁻¹) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_three]
    simp_rw [latticeD1_su2Field_eq_linCurv]
    rfl
  have hplaq_sum :
      (1 / 4 : ℝ) *
          (∑ p : Fin L.P,
            normSq3 (linCurv
              (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0))
              (orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1))
              (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2))⁻¹
              (orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))⁻¹)) -
          72 * (L.P : ℝ) * r ^ 4 ≤
        wilsonDefect L U := by
    unfold wilsonDefect
    have hpt : ∀ p : Fin L.P,
        (1 / 4 : ℝ) *
            normSq3 (linCurv
              (orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0))
              (orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1))
              (orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2))⁻¹
              (orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3))⁻¹) -
            72 * r ^ 4 ≤
          1 - halfTr (plaqHolonomy L U p) := by
      intro p
      rw [plaqHolonomy_eq_plaq4]
      exact (su2_plaq_quadratic_coercivity hr0 hr
        (by rw [halfTr_orientedLink]; exact hhemi _)
        (by rw [halfTr_orientedLink]; exact hhemi _)
        (by rw [halfTr_inv, halfTr_orientedLink]; exact hhemi _)
        (by rw [halfTr_inv, halfTr_orientedLink]; exact hhemi _)
        (by rw [vec3NormSq_orientedLink]; exact hsmall _)
        (by rw [vec3NormSq_orientedLink]; exact hsmall _)
        (by rw [vec3NormSq_inv, vec3NormSq_orientedLink]; exact hsmall _)
        (by rw [vec3NormSq_inv, vec3NormSq_orientedLink]; exact hsmall _)).1
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  rw [hcurv_sum] at hcoerc_lin
  linarith

end

end MathIR.YM.SU2WeakCouplingClosure

#print axioms MathIR.YM.SU2WeakCouplingClosure.splitLinkToLatticeZ_eq
#print axioms MathIR.YM.SU2WeakCouplingClosure.splitLinkToLatticeMeasure_eq
#print axioms MathIR.YM.SU2WeakCouplingClosure.su2_4d_weak_coupling_large_field_closure
#print axioms MathIR.YM.SU2WeakCouplingClosure.su2_4d_weak_coupling_full_large_field_closure
#print axioms MathIR.YM.SU2WeakCouplingClosure.tendsto_weak_coupling_link_defect_bound_zero
#print axioms MathIR.YM.SU2WeakCouplingClosure.hodgeLaplacian_isSymm
#print axioms MathIR.YM.SU2WeakCouplingClosure.hodgeLaplacian_posSemidef
#print axioms MathIR.YM.SU2WeakCouplingClosure.mem_ker_hodgeLaplacian_iff
#print axioms MathIR.YM.SU2WeakCouplingClosure.hodge_exact_coexact_orthogonal
#print axioms MathIR.YM.SU2WeakCouplingClosure.discrete_hodge_energy_identity
#print axioms MathIR.YM.SU2WeakCouplingClosure.coulomb_gauge_curvature_eq_hodge_laplacian
#print axioms MathIR.YM.SU2WeakCouplingClosure.coulomb_gauge_spectral_coercivity
#print axioms MathIR.YM.SU2WeakCouplingClosure.latticeD1_mul_latticeD0_eq_zero
#print axioms MathIR.YM.SU2WeakCouplingClosure.su2_coulomb_gauge_small_field_action_lower_bound
