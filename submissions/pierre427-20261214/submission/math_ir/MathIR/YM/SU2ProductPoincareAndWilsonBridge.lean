/-
  MathIR/YM/SU2ProductPoincareAndWilsonBridge.lean
  ------------------------------------------------
  Dimension-Independent Full Non-Radial Product Poincaré Inequality (`C_PI = 1 / 3`) on
  `SU(2)^n` and `SU(2)^ι`, Full Non-Radial Single-Link Six-Staple & Finite-Volume /
  Axial-Gauge-Reduced 4D `SU(2)` Wilson Coarse-Block Poincaré Inequalities, and Explicit
  Parameter-Free Volume-Uniform 4D `SU(2)` Dobrushin Poincaré Spectral Gap
  (`leanprover/lean4:v4.32.0`, targeted Mathlib, zero `sorry`, zero custom axioms).

  Constructive Yang–Mills Directive Classification: **Category C / D** (Priority B/C):
  Lifts the sharp full non-radial single-link `S³ ≅ SU(2)` Poincaré inequality (`C_PI = 1 / 3`,
  all 3 left-invariant tangent directions, `GaussianAndS3FullPoincare.su2_full_nonradial_poincare_sharp`)
  to arbitrary finite products `SU(2)^n` and `SU(2)^ι`, discharges the non-radial single-link
  six-staple and finite-volume / axial-gauge-reduced Wilson Poincaré inequalities directly on
  the physical `SU(2)` Wilson measure, and eliminates the unspecified `C₀ > 0` parameter from
  the volume-uniform 4D Dobrushin Poincaré spectral gap.

  What IS formally proved in this module (standard axioms `propext`, `Classical.choice`,
  `Quot.sound` only):
    1. **Dimension-Independent Full Non-Radial Product Poincaré Inequality on `SU(2)^n` & `SU(2)^ι`:**
       - `su2ProductGradSq F U`: full `3 |ι|`-direction left-invariant Lie-algebra squared gradient
         `∑ i : ι, su2GradSq (fun u => F (Function.update (su2ToS3Vec U) i u)) (su2ToS3 (U i)).1`.
       - `su2_fin_product_full_poincare_sharp`: for EVERY `n : ℕ` and EVERY `ContDiff ℝ 2`
         observable `F : (Fin n → (Fin 4 → ℝ)) → ℝ`,
         `probVariance (Measure.pi fun _ : Fin n => su2Haar) (fun U => F (su2ToS3Vec U)) ≤ (1 / 3) * ∫ U, su2ProductGradSq F U ∂(Measure.pi fun _ : Fin n => su2Haar)`,
         proved by induction on `n` via `MeasureTheory.measurePreserving_piFinSuccAbove`,
         `S3PoincareTensorization.product_poincare_tensorization_same`, and
         `GaussianAndS3FullPoincare.su2_full_nonradial_poincare_sharp`, with the EXACT
         dimension-independent sharp constant `C_PI = 1 / 3`.
       - `su2_fintype_product_full_poincare_sharp`: transport along `Fintype.equivFin ι` to ANY
         finite index type `ι` (`[Fintype ι] [DecidableEq ι]`), covering both `su2ProductHaar L`
         and `su2ProductHaarReduced L T`.
    2. **Full Non-Radial Single-Link Six-Staple 4D `SU(2)` Wilson Poincaré Inequality:**
       - `su2_wilson_single_link_six_staple_full_nonradial_poincare`: completely removes the
         radial/class-function restriction of `SU2S3ExactPoincareSpectralGap`: for ANY `β : ℝ`,
         ANY 6 staple matrices `W : Fin 6 → SU2Mat`, and ANY `ContDiff ℝ 2` observable
         `f : (Fin 4 → ℝ) → ℝ`,
         `gibbsVariance su2Haar (singleLinkSixStaplePot β W) (fun U => f (su2ToS3 U).1) ≤ ((1 / 3) * Real.exp (12 * |β|)) * gibbsExpect su2Haar (singleLinkSixStaplePot β W) (fun U => su2GradSq f (su2ToS3 U).1)`.
    3. **Full Non-Radial Finite-Volume & Axial-Gauge-Reduced 4D `SU(2)` Wilson Coarse-Block Poincaré:**
       - `su2_wilson_lattice_full_nonradial_poincare`: on ANY finite `L : WilsonLattice` with
         `su2ProductHaar L` and physical Wilson action `-wilsonAction L β`, for ANY `C²` observable
         `F`, `gibbsVariance` is bounded by `((1 / 3) * Real.exp (2 * |β| * |L.P|))` times
         `gibbsExpect` of `su2ProductGradSq F`.
       - `su2_wilson_axial_reduced_full_nonradial_poincare`: combining with
         `SU2GaugeOrbitReductionAndAxialPoincare.su2_wilson_axial_gauge_variance_eq`, for any
         gauge-invariant `C²` observable `F`, the full physical `wilsonVariance` on `LinkConfig L`
         is bounded by `((1 / 3) * Real.exp (2 * |β| * |L.P|))` times the reduced
         `(|L.E| - |T|)`-link Dirichlet energy on `su2ProductHaarReduced L T`.
       - Concrete instantiations on `cube3Lattice` (`5` physical links, `6` plaquettes,
         `(1 / 3) * Real.exp (12 * |β|)`) and `hypercube4Lattice` (`17` physical links,
         `24` plaquettes, `(1 / 3) * Real.exp (48 * |β|)`).
    4. **Explicit Parameter-Free Volume-Uniform 4D `SU(2)` Dobrushin Poincaré Spectral Gap:**
       - `su2_wilson_4d_explicit_parameter_free_poincare_gap`: plugs `C₀ = 1 / 3` into
         `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap` and
         `SU2WilsonPhysicalMixingAndGap`, eliminating the unspecified `C₀ > 0` constant and
         yielding the explicit, volume-uniform 4D `SU(2)` Poincaré spectral gap
         `3 * (1 - α(β)) ^ 2 * Real.exp (-12 * β) > 0` for all `0 ≤ β < (1 / 4) * Real.log (18 / 17)`.

  `what_it_does_not_establish`:
    - Classification: **Category C / D** (completely discharges the non-radial `SU(2)^n` Poincaré
      inequality with exact sharp constant `C_PI = 1 / 3` and full `3n`-direction Lie-algebra
      gradient on `su2ProductHaar L`, both before and after axial-gauge fixing, and removes the
      unspecified `C₀ > 0` parameter from the 4D Dobrushin spectral gap).
    - The finite-volume Holley–Stroock factor `exp (2 * |β| * |L.P|)` grows exponentially with the
      plaquette count `|L.P|` of a single block and is intended for fixed finite coarse blocks
      rather than direct `|L.P| → ∞` limits.
    - The volume-uniform Poincaré spectral gap `3 * (1 - α(β)) ^ 2 * exp (-12 * β)` is restricted
      to the strong-coupling Dobrushin regime `0 ≤ β < (1 / 4) * log (18 / 17)` and still takes
      the single-link `ℓ²` oscillation recursion (`hrec`, `hvar`, `henergy`) as explicit inputs
      inherited from `DobrushinUniformVolumePoincareBridge`.
    - Does NOT establish volume-uniform Poincaré or mixing at intermediate/weak coupling beyond
      `β_D`, multiscale RG contraction, continuum scaling (`a ↓ 0`), or the 4D continuum
      Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathIR.YM.GaussianAndS3FullPoincareBridge
import MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincareBridge
import MathIR.YM.SU2WilsonPhysicalMixingAndGapBridge

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.GaussianAndS3FullPoincare
open MathIR.YM.S3PoincareTensorization
open MathIR.YM.SU2GaugeOrbitReductionAndAxialPoincare
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonLatticeMeasureAndTransfer
open MathIR.YM.SU2WilsonPhysicalMixingAndGap
open MathIR.YM.WilsonChessboardLargeField
open MathIR.YM.WilsonWeakCouplingChessboardDischarge

namespace MathIR.YM.SU2ProductPoincareAndWilson

-- ============================================================================
-- Section 1: Dimension-Independent Full Non-Radial Product Poincaré on SU(2)^n & SU(2)^ι
-- ============================================================================

section ProductPoincare

/-- Coordinatewise embedding `SU(2)^ι → (ℝ⁴)^ι` sending each link `U i` to its unit
    quaternion `(su2ToS3 (U i)).1 ∈ S³ ⊂ ℝ⁴`. -/
noncomputable def su2ToS3Vec {ι : Type*} (U : ι → SU2Mat) : ι → (Fin 4 → ℝ) :=
  fun i => (su2ToS3 (U i)).1

lemma continuous_su2ToS3_val : Continuous (fun U : SU2Mat => (su2ToS3 U).1) :=
  continuous_subtype_val.comp su2ToS3Homeomorph.continuous

lemma continuous_su2ToS3Vec {ι : Type*} : Continuous (@su2ToS3Vec ι) :=
  continuous_pi fun i => continuous_su2ToS3_val.comp (continuous_apply i)

/-- Full `3 |ι|`-direction left-invariant `SU(2)` Lie-algebra squared gradient on `SU(2)^ι`:
    `su2ProductGradSq F U = ∑ i : ι, |∇_{SU(2), i} F(su2ToS3Vec U)|²`. -/
noncomputable def su2ProductGradSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → (Fin 4 → ℝ)) → ℝ) (U : ι → SU2Mat) : ℝ :=
  ∑ i : ι, su2GradSq (fun u => F (Function.update (su2ToS3Vec U) i u)) (su2ToS3 (U i)).1

lemma su2GradSq_nonneg (f : (Fin 4 → ℝ) → ℝ) (u : Fin 4 → ℝ) :
    0 ≤ su2GradSq f u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma su2ProductGradSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → (Fin 4 → ℝ)) → ℝ) (U : ι → SU2Mat) :
    0 ≤ su2ProductGradSq F U :=
  Finset.sum_nonneg fun _ _ => su2GradSq_nonneg _ _

/-- Evaluation of `su2LieDeriv` on the `i`-th link slice of a differentiable function `F`
    in terms of the total Fréchet derivative `fderiv ℝ F`. -/
lemma su2LieDeriv_update_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → (Fin 4 → ℝ)) → ℝ} (hF : Differentiable ℝ F)
    (x : ι → (Fin 4 → ℝ)) (i : ι) (a : Fin 3) :
    su2LieDeriv a (fun u => F (Function.update x i u)) (x i) =
      fderiv ℝ F x (Pi.single i (su2TangentVec a (x i))) := by
  unfold su2LieDeriv
  have hcurve : HasDerivAt (fun t => Function.update x i (su2Geodesic a (x i) t))
      (Pi.single i (su2TangentVec a (x i))) 0 := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_su2Geodesic a (x j)
    · simp only [Function.update_of_ne hji, Pi.single_eq_of_ne hji]
      exact hasDerivAt_const 0 (x j)
  have h0 : Function.update x i (su2Geodesic a (x i) 0) = x := by
    rw [su2Geodesic_zero, Function.update_eq_self]
  have hf0 : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (su2Geodesic a (x i) 0)) := by
    rw [h0]
    exact (hF x).hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hcurve).deriv

/-- Continuity of `su2TangentVec a : (Fin 4 → ℝ) → (Fin 4 → ℝ)`. -/
lemma continuous_su2TangentVec (a : Fin 3) : Continuous (su2TangentVec a) := by
  refine continuous_pi fun α => ?_
  fin_cases a <;> fin_cases α <;>
    simp only [su2TangentVec] <;>
    fun_prop

/-- Continuity of the single-coordinate slice squared gradient for any `C²` function `F`. -/
lemma continuous_su2GradSq_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) (i : ι) :
    Continuous (fun U : ι → SU2Mat =>
      su2GradSq (fun u => F (Function.update (su2ToS3Vec U) i u)) (su2ToS3 (U i)).1) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have heq : (fun U : ι → SU2Mat =>
      su2GradSq (fun u => F (Function.update (su2ToS3Vec U) i u)) (su2ToS3 (U i)).1) =
      fun U => ∑ a : Fin 3, (fderiv ℝ F (su2ToS3Vec U)
        (Pi.single i (su2TangentVec a (su2ToS3 (U i)).1))) ^ 2 := by
    funext U
    unfold su2GradSq
    refine Finset.sum_congr rfl fun a _ => ?_
    change (su2LieDeriv a (fun u => F (Function.update (su2ToS3Vec U) i u))
        (su2ToS3Vec U i)) ^ 2 = _
    rw [su2LieDeriv_update_eq_fderiv hF_diff (su2ToS3Vec U) i a]
    rfl
  rw [heq]
  have hfderiv_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  refine continuous_finsetSum _ fun a _ => ?_
  have hvec : Continuous (fun U : ι → SU2Mat =>
      (Pi.single i (su2TangentVec a (su2ToS3 (U i)).1) : ι → (Fin 4 → ℝ))) := by
    refine continuous_pi fun j => ?_
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      exact (continuous_su2TangentVec a).comp (continuous_su2ToS3_val.comp (continuous_apply j))
    · simp only [Pi.single_eq_of_ne hji]
      exact continuous_const
  exact ((hfderiv_cont.comp continuous_su2ToS3Vec).clm_apply hvec).pow 2

/-- Continuity of the full `3 |ι|`-direction squared gradient `su2ProductGradSq F` on `SU(2)^ι`. -/
lemma continuous_su2ProductGradSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (su2ProductGradSq F) :=
  continuous_finsetSum _ fun i _ => continuous_su2GradSq_coord hF i

/-- Invariance of `probVariance` under a measure-preserving measurable equivalence. -/
private lemma probVariance_comp_measurableEquiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : β → ℝ) :
    probVariance μ (f ∘ e) = probVariance ν f := by
  unfold probVariance
  have hmean : ∫ x, (f ∘ e) x ∂μ = ∫ y, f y ∂ν := he.integral_comp e.measurableEmbedding f
  simp_rw [hmean]
  exact he.integral_comp e.measurableEmbedding (fun y => (f y - ∫ z, f z ∂ν) ^ 2)

/-- **Dimension-Independent Full Non-Radial Product Poincaré Inequality on `SU(2)^n` (`C_PI = 1 / 3`):**
    For EVERY `n : ℕ` and EVERY `C²` observable `F : (Fin n → (Fin 4 → ℝ)) → ℝ` (arbitrary
    non-radial function of all `n` `SU(2)` link matrices),
    `Var_{su2Haar^{⊗n}}(U ↦ F (su2ToS3Vec U)) ≤ (1 / 3) * E_{su2Haar^{⊗n}}[su2ProductGradSq F]`,
    with the EXACT dimension-independent sharp constant `1 / 3`. -/
theorem su2_fin_product_full_poincare_sharp :
    ∀ (n : ℕ) {F : (Fin n → (Fin 4 → ℝ)) → ℝ}, ContDiff ℝ 2 F →
      probVariance (Measure.pi fun _ : Fin n => su2Haar) (fun U => F (su2ToS3Vec U)) ≤
        (1 / 3 : ℝ) * ∫ U, su2ProductGradSq F U ∂(Measure.pi fun _ : Fin n => su2Haar)
  | 0, F, _ => by
      have hvar0 : probVariance (Measure.pi fun _ : Fin 0 => su2Haar)
          (fun U => F (su2ToS3Vec U)) = 0 := by
        unfold probVariance
        have hconst : (fun U : Fin 0 → SU2Mat => F (su2ToS3Vec U)) =
            fun _ => F (su2ToS3Vec Fin.elim0) := by
          funext U
          congr 1
          funext i
          exact Fin.elim0 i
        rw [hconst, integral_const, probReal_univ, one_smul]
        simp
      have hgrad0 : ∀ U : Fin 0 → SU2Mat, su2ProductGradSq F U = 0 := fun U => by
        unfold su2ProductGradSq
        simp
      simp_rw [hgrad0]
      rw [hvar0, integral_zero, mul_zero]
  | n + 1, F, hF => by
      let μ₁ : Measure SU2Mat := su2Haar
      let μ₂ : Measure (Fin n → SU2Mat) := Measure.pi (fun _ : Fin n => su2Haar)
      let μ : Measure (Fin (n + 1) → SU2Mat) := Measure.pi (fun _ : Fin (n + 1) => su2Haar)
      let e : (Fin (n + 1) → SU2Mat) ≃ᵐ SU2Mat × (Fin n → SU2Mat) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => SU2Mat) 0
      have hmp : MeasurePreserving e μ (μ₁.prod μ₂) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su2Haar) 0
      let fProd : SU2Mat × (Fin n → SU2Mat) → ℝ := fun p => F (su2ToS3Vec (e.symm p))
      let Γ₁ : SU2Mat × (Fin n → SU2Mat) → ℝ := fun p =>
        su2GradSq (fun u => F (Function.update (su2ToS3Vec (e.symm p)) 0 u)) (su2ToS3 p.1).1
      let Γ₂ : SU2Mat × (Fin n → SU2Mat) → ℝ := fun p =>
        ∑ j : Fin n, su2GradSq
          (fun u => F (Function.update (su2ToS3Vec (e.symm p)) j.succ u)) (su2ToS3 (p.2 j)).1
      -- Helper: e.symm (u₀, U') = Fin.cons u₀ U'
      have he_symm_eq : ∀ (u₀ : SU2Mat) (U' : Fin n → SU2Mat),
          e.symm (u₀, U') = Fin.cons u₀ U' := by
        intro u₀ U'
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [e]
        · intro j
          simp [e]
      have hvec_cons : ∀ (u₀ : SU2Mat) (U' : Fin n → SU2Mat),
          su2ToS3Vec (e.symm (u₀, U')) = Fin.cons (su2ToS3 u₀).1 (su2ToS3Vec U') := by
        intro u₀ U'
        rw [he_symm_eq]
        funext i
        refine Fin.cases ?_ ?_ i <;> simp [su2ToS3Vec]
      -- Continuity and integrability on the compact product space SU(2) × SU(2)^n
      have he_symm_cont : Continuous e.symm := by
        refine continuous_pi fun i => ?_
        refine Fin.cases ?_ ?_ i
        · have : (fun p : SU2Mat × (Fin n → SU2Mat) => e.symm p 0) = Prod.fst := by
            funext ⟨u₀, U'⟩; rw [he_symm_eq]; rfl
          rw [this]; exact continuous_fst
        · intro j
          have : (fun p : SU2Mat × (Fin n → SU2Mat) => e.symm p j.succ) = fun p => p.2 j := by
            funext ⟨u₀, U'⟩; rw [he_symm_eq]; rfl
          rw [this]; exact (continuous_apply j).comp continuous_snd
      have hfProd_cont : Continuous fProd :=
        hF.continuous.comp (continuous_su2ToS3Vec.comp he_symm_cont)
      have hfProd_int : Integrable fProd (μ₁.prod μ₂) :=
        hfProd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hfProd2_int : Integrable (fun p => (fProd p) ^ 2) (μ₁.prod μ₂) :=
        (hfProd_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hΓ₁_cont : Continuous Γ₁ := by
        have heq : Γ₁ = fun p =>
            su2GradSq (fun u => F (Function.update (su2ToS3Vec (e.symm p)) 0 u))
              (su2ToS3 (e.symm p 0)).1 := by
          funext ⟨u₀, U'⟩; simp [Γ₁, he_symm_eq]
        rw [heq]
        exact (continuous_su2GradSq_coord hF 0).comp he_symm_cont
      have hΓ₂_cont : Continuous Γ₂ := by
        have heq : Γ₂ = fun p =>
            ∑ j : Fin n, su2GradSq
              (fun u => F (Function.update (su2ToS3Vec (e.symm p)) j.succ u))
              (su2ToS3 (e.symm p j.succ)).1 := by
          funext ⟨u₀, U'⟩
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [he_symm_eq]
        rw [heq]
        exact continuous_finsetSum _ fun j _ => (continuous_su2GradSq_coord hF j.succ).comp he_symm_cont
      have hΓ₁_int : Integrable Γ₁ (μ₁.prod μ₂) :=
        hΓ₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hΓ₂_int : Integrable Γ₂ (μ₁.prod μ₂) :=
        hΓ₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      -- Slice 1: sharp C_PI = 1/3 Poincaré on coordinate 0
      have hPI₁ : ∀ᵐ U' ∂μ₂,
          probVariance μ₁ (fun u₀ => fProd (u₀, U')) ≤ (1 / 3 : ℝ) * ∫ u₀, Γ₁ (u₀, U') ∂μ₁ := by
        refine Filter.Eventually.of_forall fun U' => ?_
        let f₀ : (Fin 4 → ℝ) → ℝ := fun u => F (Fin.cons u (su2ToS3Vec U'))
        have hf₀ : ContDiff ℝ 2 f₀ := by
          have hcons : ContDiff ℝ 2
              (fun u : Fin 4 → ℝ => (Fin.cons u (su2ToS3Vec U') : Fin (n + 1) → (Fin 4 → ℝ))) := by
            refine contDiff_pi.mpr fun i => ?_
            refine Fin.cases ?_ ?_ i
            · exact contDiff_id
            · intro j; simpa using contDiff_const
          exact hF.comp hcons
        have hf_eq : (fun u₀ : SU2Mat => fProd (u₀, U')) = fun u₀ => f₀ (su2ToS3 u₀).1 := by
          funext u₀; simp only [fProd, f₀, hvec_cons]
        have hΓ_eq : (fun u₀ : SU2Mat => Γ₁ (u₀, U')) = fun u₀ => su2GradSq f₀ (su2ToS3 u₀).1 := by
          funext u₀
          simp only [Γ₁, f₀, hvec_cons]
          congr 1
          funext u
          congr 1
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp
        rw [hf_eq, hΓ_eq]
        exact su2_full_nonradial_poincare_sharp hf₀
      -- Slice 2: induction hypothesis on the remaining n links
      have hPI₂ : ∀ᵐ u₀ ∂μ₁,
          probVariance μ₂ (fun U' => fProd (u₀, U')) ≤ (1 / 3 : ℝ) * ∫ U', Γ₂ (u₀, U') ∂μ₂ := by
        refine Filter.Eventually.of_forall fun u₀ => ?_
        let F' : (Fin n → (Fin 4 → ℝ)) → ℝ := fun x' => F (Fin.cons (su2ToS3 u₀).1 x')
        have hF' : ContDiff ℝ 2 F' := by
          have hcons : ContDiff ℝ 2
              (fun x' : Fin n → (Fin 4 → ℝ) =>
                (Fin.cons (su2ToS3 u₀).1 x' : Fin (n + 1) → (Fin 4 → ℝ))) := by
            refine contDiff_pi.mpr fun i => ?_
            refine Fin.cases ?_ ?_ i
            · simpa using contDiff_const
            · intro j; simpa using (contDiff_apply ℝ (Fin 4 → ℝ) j)
          exact hF.comp hcons
        have hf_eq : (fun U' : Fin n → SU2Mat => fProd (u₀, U')) = fun U' => F' (su2ToS3Vec U') := by
          funext U'; simp only [fProd, F', hvec_cons]
        have hΓ_eq : (fun U' : Fin n → SU2Mat => Γ₂ (u₀, U')) = su2ProductGradSq F' := by
          funext U'
          simp only [Γ₂, su2ProductGradSq, F', hvec_cons]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          funext u
          congr 1
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hkj : k = j
            · subst hkj; simp
            · simp [Function.update_of_ne hkj, Function.update_of_ne (Fin.succ_injective _ |>.ne hkj)]
        rw [hf_eq, hΓ_eq]
        exact su2_fin_product_full_poincare_sharp n hF'
      -- Tensorize via product_poincare_tensorization_same (constant stays 1 / 3)
      have hten := product_poincare_tensorization_same μ₁ μ₂ (by norm_num : (0 : ℝ) ≤ 1 / 3)
        hfProd_int hfProd2_int hΓ₁_int hΓ₂_int
        (fun _ => su2GradSq_nonneg _ _)
        (fun _ => Finset.sum_nonneg fun _ _ => su2GradSq_nonneg _ _)
        hPI₁ hPI₂
      -- Recombine Γ₁ + Γ₂ = su2ProductGradSq F ∘ e.symm and transport back to μ
      have hsum_eq : ∀ p : SU2Mat × (Fin n → SU2Mat),
          Γ₁ p + Γ₂ p = su2ProductGradSq F (e.symm p) := by
        rintro ⟨u₀, U'⟩
        unfold su2ProductGradSq
        rw [Fin.sum_univ_succ]
        simp only [Γ₁, Γ₂, he_symm_eq, Fin.cons_zero, Fin.cons_succ]
      simp_rw [hsum_eq] at hten
      have hvar_eq : probVariance μ (fun U => F (su2ToS3Vec U)) = probVariance (μ₁.prod μ₂) fProd := by
        have hcomp : (fun U => F (su2ToS3Vec U)) = fProd ∘ e := by
          funext U; simp [fProd]
        rw [hcomp]
        exact probVariance_comp_measurableEquiv e hmp fProd
      have hgrad_eq : ∫ p, su2ProductGradSq F (e.symm p) ∂(μ₁.prod μ₂) =
          ∫ U, su2ProductGradSq F U ∂μ :=
        hmp.symm.integral_comp e.symm.measurableEmbedding (su2ProductGradSq F)
      rw [hvar_eq, ← hgrad_eq]
      exact hten

/-- **Dimension-Independent Full Non-Radial Product Poincaré Inequality on `SU(2)^ι` (`C_PI = 1 / 3`):**
    For ANY finite index set `ι` (`[Fintype ι] [DecidableEq ι]`, e.g., `L.E` or
    `{ e : L.E // e ∉ T.treeEdges }`) and ANY `C²` observable `F : (ι → (Fin 4 → ℝ)) → ℝ`,
    `Var_{su2Haar^{⊗ι}}(U ↦ F (su2ToS3Vec U)) ≤ (1 / 3) * E_{su2Haar^{⊗ι}}[su2ProductGradSq F]`. -/
theorem su2_fintype_product_full_poincare_sharp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    probVariance (Measure.pi fun _ : ι => su2Haar) (fun U => F (su2ToS3Vec U)) ≤
      (1 / 3 : ℝ) * ∫ U, su2ProductGradSq F U ∂(Measure.pi fun _ : ι => su2Haar) := by
  let n := Fintype.card ι
  let eqv : ι ≃ Fin n := Fintype.equivFin ι
  let e : (Fin n → SU2Mat) ≃ᵐ (ι → SU2Mat) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => SU2Mat) eqv.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n => su2Haar)
      (Measure.pi fun _ : ι => su2Haar) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι => su2Haar) eqv.symm
  let F_fin : (Fin n → (Fin 4 → ℝ)) → ℝ := fun x => F (fun i => x (eqv i))
  have hF_fin : ContDiff ℝ 2 F_fin := by
    have hreidx : ContDiff ℝ 2 (fun x : Fin n → (Fin 4 → ℝ) => fun i : ι => x (eqv i)) :=
      contDiff_pi.mpr fun i => contDiff_apply ℝ (Fin 4 → ℝ) (eqv i)
    exact hF.comp hreidx
  have he_apply : ∀ (U : Fin n → SU2Mat) (i : ι), e U i = U (eqv i) := fun U i => by
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hF_comp : (fun U : Fin n → SU2Mat => F_fin (su2ToS3Vec U)) =
      (fun V : ι → SU2Mat => F (su2ToS3Vec V)) ∘ e := by
    funext U
    simp only [Function.comp_apply, F_fin]
    congr 1
    funext i
    simp only [su2ToS3Vec]
    rw [he_apply U i]
  have hgrad_comp : ∀ U : Fin n → SU2Mat,
      su2ProductGradSq F_fin U = su2ProductGradSq F (e U) := by
    intro U
    unfold su2ProductGradSq
    refine Fintype.sum_equiv eqv.symm _ _ fun k => ?_
    have hk_eq : eqv (eqv.symm k) = k := eqv.apply_symm_apply k
    rw [he_apply U (eqv.symm k), hk_eq]
    congr 1
    funext u
    dsimp only [F_fin]
    congr 1
    funext i
    by_cases hi : i = eqv.symm k
    · subst hi
      simp [hk_eq]
    · have hne : eqv i ≠ k := fun h => hi (eqv.injective (h.trans hk_eq.symm))
      simp [su2ToS3Vec, Function.update_of_ne hi, Function.update_of_ne hne, he_apply U i]
  have hfin := su2_fin_product_full_poincare_sharp n hF_fin
  rw [hF_comp, probVariance_comp_measurableEquiv e hmp (fun V => F (su2ToS3Vec V))] at hfin
  simp_rw [hgrad_comp] at hfin
  rw [hmp.integral_comp e.measurableEmbedding (su2ProductGradSq F)] at hfin
  exact hfin

end ProductPoincare

-- ============================================================================
-- Section 2: Full Non-Radial Single-Link Six-Staple 4D SU(2) Wilson Poincaré
-- ============================================================================

section SingleLinkSixStaplePoincare

/-- Single-link six-staple 4D `SU(2)` Wilson Gibbs potential:
    `V_6(U) = -(β / 2) * ∑ j : Fin 6, su2ReTr (U * (W j)⁻¹)`. -/
noncomputable def singleLinkSixStaplePot (β : ℝ) (W : Fin 6 → SU2Mat) (U : SU2Mat) : ℝ :=
  -(β / 2) * ∑ j : Fin 6, su2ReTr (U * (W j)⁻¹)

lemma abs_singleLinkSixStaplePot_le (β : ℝ) (W : Fin 6 → SU2Mat) (U : SU2Mat) :
    |singleLinkSixStaplePot β W U| ≤ 6 * |β| := by
  unfold singleLinkSixStaplePot
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum : |∑ j : Fin 6, su2ReTr (U * (W j)⁻¹)| ≤ 12 := by
    calc
      |∑ j : Fin 6, su2ReTr (U * (W j)⁻¹)|
          ≤ ∑ j : Fin 6, |su2ReTr (U * (W j)⁻¹)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun j _ => abs_su2ReTr_le_two _
      _ = 12 := by norm_num
  nlinarith [abs_nonneg β]

lemma continuous_singleLinkSixStaplePot (β : ℝ) (W : Fin 6 → SU2Mat) :
    Continuous (singleLinkSixStaplePot β W) := by
  unfold singleLinkSixStaplePot
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  have htr : Continuous su2ReTr := by
    have heq : su2ReTr = fun U : SU2Mat => 2 * (su2ToS3 U).1 0 := by
      funext U
      have h1 := halfReTr_eq_half_su2ReTr U
      have h2 : halfReTr U = (su2ToS3 U).1 0 := halfReTr_eq_coord0 U
      linarith
    rw [heq]
    exact continuous_const.mul ((continuous_apply 0).comp continuous_su2ToS3_val)
  exact htr.comp (continuous_mul_const (W j)⁻¹)

/-- **Full Non-Radial Single-Link Six-Staple 4D `SU(2)` Wilson Poincaré Inequality:**
    Completely removes the radial/class-function restriction of `SU2S3ExactPoincareSpectralGap`:
    for ANY coupling `β : ℝ`, ANY 6 staple matrices `W : Fin 6 → SU2Mat`, and ANY `C²`
    observable `f : (Fin 4 → ℝ) → ℝ` (arbitrary non-radial function on `S³ ≅ SU(2)`),
    `Var_{β, W}(f) ≤ ((1 / 3) * exp (12 * |β|)) * E_{β, W}[su2GradSq f]`. -/
theorem su2_wilson_single_link_six_staple_full_nonradial_poincare
    (β : ℝ) (W : Fin 6 → SU2Mat) {f : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    gibbsVariance su2Haar (singleLinkSixStaplePot β W) (fun U => f (su2ToS3 U).1) ≤
      ((1 / 3 : ℝ) * Real.exp (12 * |β|)) *
        gibbsExpect su2Haar (singleLinkSixStaplePot β W) (fun U => su2GradSq f (su2ToS3 U).1) := by
  have hV_meas : AEStronglyMeasurable (singleLinkSixStaplePot β W) su2Haar :=
    (continuous_singleLinkSixStaplePot β W).aestronglyMeasurable
  have hV_lo : ∀ U, -(6 * |β|) ≤ singleLinkSixStaplePot β W U :=
    fun U => (abs_le.mp (abs_singleLinkSixStaplePot_le β W U)).1
  have hV_hi : ∀ U, singleLinkSixStaplePot β W U ≤ 6 * |β| :=
    fun U => (abs_le.mp (abs_singleLinkSixStaplePot_le β W U)).2
  have hf_cont : Continuous (fun U : SU2Mat => f (su2ToS3 U).1) :=
    hf.continuous.comp continuous_su2ToS3_val
  have hf_int : Integrable (fun U : SU2Mat => f (su2ToS3 U).1) su2Haar :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun U : SU2Mat => (f (su2ToS3 U).1) ^ 2) su2Haar :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΓ_cont : Continuous (fun U : SU2Mat => su2GradSq f (su2ToS3 U).1) := by
    have hF : ContDiff ℝ 2 (fun x : Fin 1 → (Fin 4 → ℝ) => f (x 0)) :=
      hf.comp (contDiff_apply ℝ (Fin 4 → ℝ) 0)
    have h1 := continuous_su2GradSq_coord hF 0
    have hcomp := h1.comp (continuous_pi fun _ : Fin 1 => continuous_id)
    have heq : (fun U : SU2Mat => su2GradSq f (su2ToS3 U).1) =
        fun U => su2GradSq (fun u => f (Function.update (su2ToS3Vec fun _ : Fin 1 => U) 0 u 0))
          (su2ToS3 U).1 := by
      funext U
      congr 1
    rw [heq]
    exact hcomp
  have hΓ_int : Integrable (fun U : SU2Mat => su2GradSq f (su2ToS3 U).1) su2Haar :=
    hΓ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhs := holley_stroock_poincare su2Haar hV_meas hV_lo hV_hi
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hf_int hf2_int hΓ_int
    (fun U => su2GradSq_nonneg f (su2ToS3 U).1)
    (su2_full_nonradial_poincare_sharp hf)
  have hosc : 6 * |β| - -(6 * |β|) = 12 * |β| := by ring
  rwa [hosc] at hhs

end SingleLinkSixStaplePoincare

-- ============================================================================
-- Section 3: Finite-Volume & Axial-Gauge-Reduced 4D SU(2) Wilson Coarse-Block Poincaré
-- ============================================================================

section FiniteVolumeAndAxialWilsonPoincare

lemma gibbsExpect_neg_wilsonAction_eq (L : WilsonLattice) (β : ℝ) (F : LinkConfig L → ℝ) :
    gibbsExpect (su2ProductHaar L) (fun U => -wilsonAction L β U) F =
      wilsonExpect L (su2ProductHaar L) β F := by
  unfold gibbsExpect gibbsZ wilsonExpect wilsonPartitionFn wilsonWeight
  simp_rw [neg_neg]

lemma gibbsVariance_neg_wilsonAction_eq (L : WilsonLattice) (β : ℝ) (F : LinkConfig L → ℝ) :
    gibbsVariance (su2ProductHaar L) (fun U => -wilsonAction L β U) F =
      wilsonVariance L (su2ProductHaar L) β F := by
  unfold gibbsVariance wilsonVariance
  rw [gibbsExpect_neg_wilsonAction_eq, gibbsExpect_neg_wilsonAction_eq]

/-- **Full Non-Radial Finite-Volume `SU(2)` Wilson Lattice Coarse-Block Poincaré Inequality:**
    On ANY finite oriented lattice `L : WilsonLattice`, for ANY coupling `β : ℝ` and ANY `C²`
    observable `F : (L.E → (Fin 4 → ℝ)) → ℝ`,
    `Var_{β, L}(F) ≤ ((1 / 3) * exp (2 * |β| * |L.P|)) * E_{β, L}[su2ProductGradSq F]`. -/
theorem su2_wilson_lattice_full_nonradial_poincare
    (L : WilsonLattice) [DecidableEq L.E] (β : ℝ)
    {F : (L.E → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    gibbsVariance (su2ProductHaar L) (fun U => -wilsonAction L β U) (fun U => F (su2ToS3Vec U)) ≤
      ((1 / 3 : ℝ) * Real.exp (2 * |β| * (Fintype.card L.P : ℝ))) *
        gibbsExpect (su2ProductHaar L) (fun U => -wilsonAction L β U) (su2ProductGradSq F) := by
  have hV_meas : AEStronglyMeasurable (fun U => -wilsonAction L β U) (su2ProductHaar L) :=
    (continuous_wilsonAction L β).neg.aestronglyMeasurable
  have hV_lo : ∀ U, -(|β| * (Fintype.card L.P : ℝ)) ≤ -wilsonAction L β U := fun U =>
    neg_le_neg (abs_le.mp (abs_wilsonAction_le L β U)).2
  have hV_hi : ∀ U, -wilsonAction L β U ≤ |β| * (Fintype.card L.P : ℝ) := fun U =>
    neg_le.mp (abs_le.mp (abs_wilsonAction_le L β U)).1
  have hf_cont : Continuous (fun U : LinkConfig L => F (su2ToS3Vec U)) :=
    hF.continuous.comp continuous_su2ToS3Vec
  have hf_int : Integrable (fun U : LinkConfig L => F (su2ToS3Vec U)) (su2ProductHaar L) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf2_int : Integrable (fun U : LinkConfig L => (F (su2ToS3Vec U)) ^ 2) (su2ProductHaar L) :=
    (hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΓ_int : Integrable (su2ProductGradSq F) (su2ProductHaar L) :=
    (continuous_su2ProductGradSq hF).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhs := holley_stroock_poincare (su2ProductHaar L) hV_meas hV_lo hV_hi
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hf_int hf2_int hΓ_int
    (su2ProductGradSq_nonneg F)
    (su2_fintype_product_full_poincare_sharp hF)
  have hosc : |β| * (Fintype.card L.P : ℝ) - -(|β| * (Fintype.card L.P : ℝ)) =
      2 * |β| * (Fintype.card L.P : ℝ) := by ring
  rwa [hosc] at hhs

/-- Restriction of a coordinate-space observable `F : (L.E → (Fin 4 → ℝ)) → ℝ` to the
    `(|L.E| - |T|)` physical off-tree links by fixing every tree link `e ∈ T.treeEdges` to
    the identity quaternion `(su2ToS3 1).1 = ![1, 0, 0, 0]`. -/
noncomputable def restrictToPhysLinks {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (F : (L.E → (Fin 4 → ℝ)) → ℝ) :
    ({ e : L.E // e ∉ T.treeEdges } → (Fin 4 → ℝ)) → ℝ :=
  fun x_phys => F (fun e => if h : e ∈ T.treeEdges then (su2ToS3 (1 : SU2Mat)).1 else x_phys ⟨e, h⟩)

lemma contDiff_restrictToPhysLinks {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    {F : (L.E → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (restrictToPhysLinks T F) := by
  unfold restrictToPhysLinks
  have hemb : ContDiff ℝ 2
      (fun x_phys : { e : L.E // e ∉ T.treeEdges } → (Fin 4 → ℝ) =>
        fun e : L.E => if h : e ∈ T.treeEdges then (su2ToS3 (1 : SU2Mat)).1 else x_phys ⟨e, h⟩) := by
    refine contDiff_pi.mpr fun e => ?_
    by_cases h : e ∈ T.treeEdges
    · simp only [h, ↓reduceDIte]
      exact contDiff_const
    · simp only [h, ↓reduceDIte]
      exact contDiff_apply ℝ (Fin 4 → ℝ) (⟨e, h⟩ : { e : L.E // e ∉ T.treeEdges })
  exact hF.comp hemb

lemma restrictToPhysLinks_su2ToS3Vec {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L)
    (F : (L.E → (Fin 4 → ℝ)) → ℝ) (U_phys : PhysLinkConfig L T) :
    restrictToPhysLinks T F (su2ToS3Vec U_phys) = F (su2ToS3Vec (extendByOne T U_phys)) := by
  unfold restrictToPhysLinks
  congr 1
  funext e
  by_cases h : e ∈ T.treeEdges
  · simp [su2ToS3Vec, extendByOne, combineTreePhys, h]
  · simp [su2ToS3Vec, extendByOne, combineTreePhys, h]

lemma continuous_extendByOne {L : WilsonLattice} [DecidableEq L.E] (T : TreeData L) :
    Continuous (extendByOne T) := by
  refine continuous_pi fun e => ?_
  by_cases h : e ∈ T.treeEdges
  · simp only [extendByOne, combineTreePhys, h, ↓reduceDIte]
    exact continuous_const
  · simp only [extendByOne, combineTreePhys, h, ↓reduceDIte]
    exact continuous_apply (⟨e, h⟩ : { e : L.E // e ∉ T.treeEdges })

lemma gibbsExpect_reduced_eq (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    (F : LinkConfig L → ℝ) :
    gibbsExpect (su2ProductHaarReduced L T)
      (fun U_phys => -wilsonAction L β (extendByOne T U_phys))
      (fun U_phys => F (extendByOne T U_phys)) =
      wilsonExpectReduced L T β F := by
  unfold gibbsExpect gibbsZ wilsonExpectReduced wilsonPartitionFnReduced wilsonWeight
  simp_rw [neg_neg]

lemma gibbsVariance_reduced_eq (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    (F : LinkConfig L → ℝ) :
    gibbsVariance (su2ProductHaarReduced L T)
      (fun U_phys => -wilsonAction L β (extendByOne T U_phys))
      (fun U_phys => F (extendByOne T U_phys)) =
      wilsonVarianceReduced L T β F := by
  unfold gibbsVariance wilsonVarianceReduced
  rw [gibbsExpect_reduced_eq]
  exact gibbsExpect_reduced_eq L T β (fun U => (F U - wilsonExpectReduced L T β F) ^ 2)

/-- **Full Non-Radial Axial-Gauge-Reduced `SU(2)` Wilson Coarse-Block Poincaré Inequality:**
    Combining exact maximal-tree axial-gauge variance reduction
    (`su2_wilson_axial_gauge_variance_eq`) with the sharp non-radial product Poincaré inequality
    (`su2_fintype_product_full_poincare_sharp`, `C_PI = 1 / 3`) on `su2ProductHaarReduced L T`
    and Holley–Stroock perturbation:
    for ANY finite `L : WilsonLattice`, ANY spanning tree `T : TreeData L`, ANY `β : ℝ`, and
    ANY gauge-invariant `C²` observable `F : (L.E → (Fin 4 → ℝ)) → ℝ`, the full physical
    `wilsonVariance` on `LinkConfig L` is bounded by `((1 / 3) * exp (2 * |β| * |L.P|))` times
    the reduced `(|L.E| - |T|)`-link Dirichlet energy on `su2ProductHaarReduced L T`. -/
theorem su2_wilson_axial_reduced_full_nonradial_poincare
    (L : WilsonLattice) [DecidableEq L.E] (T : TreeData L) (β : ℝ)
    {F : (L.E → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_inv : ∀ (g : L.V → SU2Mat) (U : LinkConfig L),
      F (su2ToS3Vec (gaugeTransform g U)) = F (su2ToS3Vec U)) :
    wilsonVariance L (su2ProductHaar L) β (fun U => F (su2ToS3Vec U)) ≤
      ((1 / 3 : ℝ) * Real.exp (2 * |β| * (Fintype.card L.P : ℝ))) *
        gibbsExpect (su2ProductHaarReduced L T)
          (fun U_phys => -wilsonAction L β (extendByOne T U_phys))
          (su2ProductGradSq (restrictToPhysLinks T F)) := by
  have hf_cont : Continuous (fun U : LinkConfig L => F (su2ToS3Vec U)) :=
    hF.continuous.comp continuous_su2ToS3Vec
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hF_bd : ∃ C : ℝ, ∀ U : LinkConfig L, |F (su2ToS3Vec U)| ≤ C :=
    ⟨C, fun U => by simpa [Real.norm_eq_abs] using hC U (Set.mem_univ U)⟩
  rw [su2_wilson_axial_gauge_variance_eq L T β (fun U => F (su2ToS3Vec U))
    hf_cont.measurable hF_bd hF_inv]
  rw [← gibbsVariance_reduced_eq L T β (fun U => F (su2ToS3Vec U))]
  have hF_red : ContDiff ℝ 2 (restrictToPhysLinks T F) := contDiff_restrictToPhysLinks T hF
  have hfn_eq : (fun U_phys : PhysLinkConfig L T => F (su2ToS3Vec (extendByOne T U_phys))) =
      fun U_phys => restrictToPhysLinks T F (su2ToS3Vec U_phys) :=
    funext fun U_phys => (restrictToPhysLinks_su2ToS3Vec T F U_phys).symm
  rw [hfn_eq]
  have hV_meas : AEStronglyMeasurable (fun U_phys => -wilsonAction L β (extendByOne T U_phys))
      (su2ProductHaarReduced L T) :=
    ((continuous_wilsonAction L β).comp (continuous_extendByOne T)).neg.aestronglyMeasurable
  have hV_lo : ∀ U_phys, -(|β| * (Fintype.card L.P : ℝ)) ≤ -wilsonAction L β (extendByOne T U_phys) :=
    fun U_phys => neg_le_neg (abs_le.mp (abs_wilsonAction_le L β (extendByOne T U_phys))).2
  have hV_hi : ∀ U_phys, -wilsonAction L β (extendByOne T U_phys) ≤ |β| * (Fintype.card L.P : ℝ) :=
    fun U_phys => neg_le.mp (abs_le.mp (abs_wilsonAction_le L β (extendByOne T U_phys))).1
  have hfred_cont : Continuous (fun U_phys : PhysLinkConfig L T =>
      restrictToPhysLinks T F (su2ToS3Vec U_phys)) :=
    hF_red.continuous.comp continuous_su2ToS3Vec
  have hfred_int : Integrable (fun U_phys : PhysLinkConfig L T =>
      restrictToPhysLinks T F (su2ToS3Vec U_phys)) (su2ProductHaarReduced L T) :=
    hfred_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfred2_int : Integrable (fun U_phys : PhysLinkConfig L T =>
      (restrictToPhysLinks T F (su2ToS3Vec U_phys)) ^ 2) (su2ProductHaarReduced L T) :=
    (hfred_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΓ_int : Integrable (su2ProductGradSq (restrictToPhysLinks T F))
      (su2ProductHaarReduced L T) :=
    (continuous_su2ProductGradSq hF_red).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhs := holley_stroock_poincare (su2ProductHaarReduced L T) hV_meas hV_lo hV_hi
    (by norm_num : (0 : ℝ) ≤ 1 / 3) hfred_int hfred2_int hΓ_int
    (su2ProductGradSq_nonneg (restrictToPhysLinks T F))
    (su2_fintype_product_full_poincare_sharp hF_red)
  have hosc : |β| * (Fintype.card L.P : ℝ) - -(|β| * (Fintype.card L.P : ℝ)) =
      2 * |β| * (Fintype.card L.P : ℝ) := by ring
  rwa [hosc] at hhs

/-- **Concrete 3-Cube Axial-Gauge-Reduced Full Non-Radial Poincaré Inequality:**
    On `cube3Lattice` (`8` vertices, `12` links, `6` plaquettes, `7` tree links → **`5` physical
    `SU(2)` links**), every gauge-invariant `C²` observable satisfies the full non-radial
    Poincaré inequality on the `5`-link reduced space with explicit constant
    `(1 / 3) * Real.exp (12 * |β|)`. -/
theorem cube3_wilson_axial_reduced_full_nonradial_poincare (β : ℝ)
    {F : (cube3Lattice.E → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_inv : ∀ (g : cube3Lattice.V → SU2Mat) (U : LinkConfig cube3Lattice),
      F (su2ToS3Vec (gaugeTransform g U)) = F (su2ToS3Vec U)) :
    Fintype.card { e : cube3Lattice.E // e ∉ cube3Tree.treeEdges } = 5 ∧
    wilsonVariance cube3Lattice (su2ProductHaar cube3Lattice) β (fun U => F (su2ToS3Vec U)) ≤
      ((1 / 3 : ℝ) * Real.exp (12 * |β|)) *
        gibbsExpect (su2ProductHaarReduced cube3Lattice cube3Tree)
          (fun U_phys => -wilsonAction cube3Lattice β (extendByOne cube3Tree U_phys))
          (su2ProductGradSq (restrictToPhysLinks cube3Tree F)) := by
  refine ⟨cube3_axial_counts.2.2.2.2, ?_⟩
  have h := su2_wilson_axial_reduced_full_nonradial_poincare cube3Lattice cube3Tree β hF hF_inv
  have hP : (Fintype.card cube3Lattice.P : ℝ) = 6 := by
    exact_mod_cast cube3_axial_counts.2.2.1
  rw [hP] at h
  have h12 : 2 * |β| * 6 = 12 * |β| := by ring
  rwa [h12] at h

/-- **Concrete 4-Hypercube Axial-Gauge-Reduced Full Non-Radial Poincaré Inequality:**
    On `hypercube4Lattice` (`16` vertices, `32` links, `24` plaquettes, `15` tree links →
    **`17` physical `SU(2)` links**), every gauge-invariant `C²` observable satisfies the full
    non-radial Poincaré inequality on the `17`-link reduced space with explicit constant
    `(1 / 3) * Real.exp (48 * |β|)`. -/
theorem hypercube4_wilson_axial_reduced_full_nonradial_poincare (β : ℝ)
    {F : (hypercube4Lattice.E → (Fin 4 → ℝ)) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_inv : ∀ (g : hypercube4Lattice.V → SU2Mat) (U : LinkConfig hypercube4Lattice),
      F (su2ToS3Vec (gaugeTransform g U)) = F (su2ToS3Vec U)) :
    Fintype.card { e : hypercube4Lattice.E // e ∉ hypercube4Tree.treeEdges } = 17 ∧
    wilsonVariance hypercube4Lattice (su2ProductHaar hypercube4Lattice) β
        (fun U => F (su2ToS3Vec U)) ≤
      ((1 / 3 : ℝ) * Real.exp (48 * |β|)) *
        gibbsExpect (su2ProductHaarReduced hypercube4Lattice hypercube4Tree)
          (fun U_phys => -wilsonAction hypercube4Lattice β (extendByOne hypercube4Tree U_phys))
          (su2ProductGradSq (restrictToPhysLinks hypercube4Tree F)) := by
  refine ⟨hypercube4_axial_counts.2.2.2.2, ?_⟩
  have h := su2_wilson_axial_reduced_full_nonradial_poincare
    hypercube4Lattice hypercube4Tree β hF hF_inv
  have hP : (Fintype.card hypercube4Lattice.P : ℝ) = 24 := by
    exact_mod_cast hypercube4_axial_counts.2.2.1
  rw [hP] at h
  have h48 : 2 * |β| * 24 = 48 * |β| := by ring
  rwa [h48] at h

end FiniteVolumeAndAxialWilsonPoincare

-- ============================================================================
-- Section 4: Explicit Parameter-Free Volume-Uniform 4D SU(2) Dobrushin Poincaré Gap
-- ============================================================================

section ParameterFreeUniform4DGap

/-- Explicit parameter-free volume-uniform 4D `SU(2)` Poincaré spectral gap:
    `γ_4D(β) = 3 * (1 - α(β)) ^ 2 * Real.exp (-12 * β)`,
    obtained by substituting the sharp single-link `S³ ≅ SU(2)` Poincaré constant `C₀ = 1 / 3`
    into `uniformSpectralGap ((1 / 3) * exp (12 * β)) (α(β))`. -/
noncomputable def su2Wilson4DExplicitSpectralGap (β : ℝ) : ℝ :=
  3 * (1 - su2Wilson4DDobrushinCoeff β) ^ 2 * Real.exp (-12 * β)

lemma uniformSpectralGap_one_third_eq (β : ℝ) :
    uniformSpectralGap ((1 / 3 : ℝ) * Real.exp (2 * β * ((6 : ℕ) : ℝ)))
      (su2Wilson4DDobrushinCoeff β) = su2Wilson4DExplicitSpectralGap β := by
  unfold uniformSpectralGap su2Wilson4DExplicitSpectralGap
  have hexp : Real.exp (2 * β * ((6 : ℕ) : ℝ)) = Real.exp (12 * β) := by
    congr 1; norm_num; ring
  have hneg : (-12 : ℝ) * β = -(12 * β) := by ring
  rw [hexp, hneg, Real.exp_neg]
  have hpos : Real.exp (12 * β) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpos]

/-- **Explicit Parameter-Free Volume-Uniform 4D `SU(2)` Dobrushin Poincaré Spectral Gap:**
    Eliminates the unspecified `C₀ > 0` constant from
    `SU2WilsonPhysicalMixingAndGap.su2_wilson_4d_uniform_mixing_and_poincare` by plugging in
    the proved sharp single-link `S³ ≅ SU(2)` constant `C₀ = 1 / 3`:
    for EVERY `0 ≤ β < (1 / 4) * Real.log (18 / 17)` and EVERY finite volume `N : ℕ`,
    the explicit spectral gap
    `γ_4D(β) = 3 * (1 - 18 * (1 - exp (-4 * β))) ^ 2 * exp (-12 * β) > 0`
    is strictly positive and independent of `N`, and satisfies
    `γ_4D(β) * Var ≤ ∑ i : Fin N, E_Γ i`. -/
theorem su2_wilson_4d_explicit_parameter_free_poincare_gap
    {N : ℕ} {β Var : ℝ}
    (hβ0 : 0 ≤ β) (hβD : β < su2Wilson4DDobrushinThreshold)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_entry : ∀ i j, A i j ≤ 1 - Real.exp (-4 * β))
    (hA_rowdeg : ∀ i, (Finset.univ.filter (fun j : Fin N => A i j ≠ 0)).card ≤ 18)
    (hA_coldeg : ∀ j, (Finset.univ.filter (fun i : Fin N => A i j ≠ 0)).card ≤ 18)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ ((1 / 3 : ℝ) * Real.exp (12 * β)) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    0 < su2Wilson4DExplicitSpectralGap β ∧
    su2Wilson4DExplicitSpectralGap β * Var ≤ ∑ i : Fin N, E_Γ i := by
  obtain ⟨hα_nn, hα_lt⟩ := su2_wilson_4d_dobrushin_uniform_contraction hβ0 hβD
  have hrow : ∀ i, ∑ j : Fin N, A i j ≤ su2Wilson4DDobrushinCoeff β :=
    su2_wilson_4d_row_sum_le hβ0 hA_entry hA_rowdeg
  have hcol : ∀ j, ∑ i : Fin N, A i j ≤ su2Wilson4DDobrushinCoeff β := by
    intro j
    have hAT := su2_wilson_4d_row_sum_le hβ0 (A := A.transpose)
      (fun r c => hA_entry c r) (fun r => hA_coldeg r) j
    simpa [Matrix.transpose_apply] using hAT
  have hvar' : Var ≤ ((1 / 3 : ℝ) * Real.exp (2 * β * ((6 : ℕ) : ℝ))) * ∑ i : Fin N, (d i) ^ 2 := by
    have hexp : 2 * β * ((6 : ℕ) : ℝ) = 12 * β := by norm_num; ring
    rwa [hexp]
  have hgap := wilson_uniform_volume_poincare_and_gap (P := 6) hA_nn
    (by norm_num : (0 : ℝ) < 1 / 3) hα_nn hα_lt hrow hcol hd_nn hrec hvar' henergy
  dsimp only at hgap
  rw [uniformSpectralGap_one_third_eq β] at hgap
  exact ⟨hgap.2.1, hgap.2.2⟩

/-- Full mixing + exponential spatial decay + parameter-free Poincaré spectral gap corollary
    for `0 < β < (1 / 4) * Real.log (18 / 17)`, directly instantiating
    `su2_wilson_4d_uniform_mixing_and_poincare` at `C₀ = 1 / 3`. -/
theorem su2_wilson_4d_explicit_uniform_mixing_and_gap
    {N R : ℕ} {β Var : ℝ}
    (hβ0 : 0 < β) (hβD : β < su2Wilson4DDobrushinThreshold)
    (hR : 0 < R)
    (dist : Fin N → Fin N → ℕ)
    (hdist_self : ∀ i, dist i i = 0)
    (hdist_tri : ∀ i j k, dist i k ≤ dist i j + dist j k)
    {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ i j, 0 ≤ A i j)
    (hA_entry : ∀ i j, A i j ≤ 1 - Real.exp (-4 * β))
    (hA_rowdeg : ∀ i, (Finset.univ.filter (fun j : Fin N => A i j ≠ 0)).card ≤ 18)
    (hA_coldeg : ∀ j, (Finset.univ.filter (fun i : Fin N => A i j ≠ 0)).card ≤ 18)
    (hrange : ∀ i j, R < dist i j → A i j = 0)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + (A.mulVec d) i)
    (hvar : Var ≤ ((1 / 3 : ℝ) * Real.exp (12 * β)) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let α := su2Wilson4DDobrushinCoeff β
    (∀ (K : ℕ) (δ : Fin N → ℝ),
      ‖(neumannPartialSum A K).mulVec δ‖ ≤ (1 / (1 - α)) * ‖δ‖) ∧
    (0 < su2Wilson4DDobrushinMass β ∧
      ∀ (K : ℕ) (i j : Fin N),
        (neumannPartialSum A K) i j ≤
          Real.exp (-su2Wilson4DDobrushinMass β * ((dist i j / R : ℕ) : ℝ)) / (1 - α)) ∧
    (0 < su2Wilson4DExplicitSpectralGap β ∧
      su2Wilson4DExplicitSpectralGap β * Var ≤ ∑ i : Fin N, E_Γ i) := by
  have hvar' : Var ≤ ((1 / 3 : ℝ) * Real.exp (2 * β * ((6 : ℕ) : ℝ))) * ∑ i : Fin N, (d i) ^ 2 := by
    have hexp : 2 * β * ((6 : ℕ) : ℝ) = 12 * β := by norm_num; ring
    rwa [hexp]
  have hmix := su2_wilson_4d_uniform_mixing_and_poincare hβ0 hβD hR
    (by norm_num : (0 : ℝ) < 1 / 3) dist hdist_self hdist_tri
    hA_nn hA_entry hA_rowdeg hA_coldeg hrange hd_nn hrec hvar' henergy
  dsimp only at hmix ⊢
  rw [uniformSpectralGap_one_third_eq β] at hmix
  exact ⟨hmix.1, hmix.2.1, hmix.2.2.2.1, hmix.2.2.2.2⟩

end ParameterFreeUniform4DGap

-- ============================================================================
-- Kernel Axiom Audits (standard axioms only: propext, Classical.choice, Quot.sound)
-- ============================================================================

#print axioms su2_fin_product_full_poincare_sharp
#print axioms su2_fintype_product_full_poincare_sharp
#print axioms su2_wilson_single_link_six_staple_full_nonradial_poincare
#print axioms su2_wilson_lattice_full_nonradial_poincare
#print axioms su2_wilson_axial_reduced_full_nonradial_poincare
#print axioms cube3_wilson_axial_reduced_full_nonradial_poincare
#print axioms hypercube4_wilson_axial_reduced_full_nonradial_poincare
#print axioms su2_wilson_4d_explicit_parameter_free_poincare_gap
#print axioms su2_wilson_4d_explicit_uniform_mixing_and_gap

end MathIR.YM.SU2ProductPoincareAndWilson
