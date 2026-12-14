/-
  MathIR/YM/SU2HaarWeylPushforwardBridge.lean
  -------------------------------------------
  Continuous SU(2) ≃ S³ Homeomorphism and Left- & Right-Invariant Normalized
  Haar Probability Measure (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero
  `sorry`, zero custom axioms).

  Discharges Priority A obligation `[A1]` from
  `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`:
    1. `[A1]` Continuous `SU(2) ≃ₜ S³` & normalized Haar probability measure `su2Haar`:
       - Equips `SU2Mat` (reused from `CompactGroupOSInstantiation`) with its
         subtype topology, `T2Space`, `SecondCountableTopology`, `CompactSpace`,
         `IsTopologicalGroup`, and `BorelSpace`.
       - Constructs the explicit homeomorphism `su2ToS3Homeomorph : SU2Mat ≃ₜ S3`
         between `SU2Mat` and the unit 3-sphere `S3 = { q : Fin 4 → ℝ // ∑ qᵢ² = 1 }`.
       - Constructs the canonical normalized Haar probability measure `su2Haar` on
         `SU2Mat` as the radial projection of the 4D standard Gaussian measure `gauss4`
         on `ℝ⁴`, proves `IsProbabilityMeasure su2Haar`, `su2Haar.IsMulLeftInvariant`,
         `su2Haar.IsMulRightInvariant`, `Measure.IsHaarMeasure su2Haar`, and uniqueness
         `su2Haar_unique` among all left-invariant probability measures on `SU2Mat`.

  Note on `[A2]` (Weyl semicircle pushforward, arbitrary-polynomial Catalan
  moments, 4D finite-volume Wilson disintegration, zero-staple/polar conditional
  laws, and monotone all-`z ≥ z₀` exponential-tilting defect bounds):
  those theorems are proved in the downstream canonical module
  `MathIR/YM/CanonicalSU2WilsonMeasure.lean` built directly on `SU2Mat` and `su2Haar`.

  `what_it_does_not_establish`:
    - Establishes `[A1]` (`SU2Mat ≃ₜ S³` and unique left/right-invariant
      normalized Haar probability measure `su2Haar`).
    - Does NOT prove `[A2]` locally (see `MathIR/YM/CanonicalSU2WilsonMeasure.lean`),
      nor does it establish the 4D continuum Yang–Mills mass gap
      (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.Bridge.CompactGroupOSInstantiationBridge
import MathIR.Bridge.CompactHaarBridge
import MathIR.Bridge.S3SchwingerDysonIntegralBridge
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WeylCharacterBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.Bridge.CompactHaar
open MathIR.Bridge.S3SchwingerDysonIntegral
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.SU2HaarWeylPushforward

-- ============================================================================
-- Section 1: SU2Mat ≃ₜ S³, Topology, Compactness & Topological Group Structure
-- ============================================================================

/-- Squared Euclidean norm on `ℝ⁴` (`Fin 4 → ℝ`). -/
def sqNorm4 (q : Fin 4 → ℝ) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

lemma sqNorm4_nonneg (q : Fin 4 → ℝ) : 0 ≤ sqNorm4 q := by
  unfold sqNorm4
  positivity

lemma sqNorm4_eq_zero_iff (q : Fin 4 → ℝ) : sqNorm4 q = 0 ↔ q = 0 := by
  constructor
  · intro h
    unfold sqNorm4 at h
    have h0 : q 0 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have h1 : q 1 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have h2 : q 2 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have h3 : q 3 ^ 2 = 0 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    funext i
    fin_cases i
    · exact sq_eq_zero_iff.mp h0
    · exact sq_eq_zero_iff.mp h1
    · exact sq_eq_zero_iff.mp h2
    · exact sq_eq_zero_iff.mp h3
  · rintro rfl
    simp [sqNorm4]

lemma continuous_sqNorm4 : Continuous sqNorm4 := by
  unfold sqNorm4
  fun_prop

/-- The unit 3-sphere `S³ = { q ∈ ℝ⁴ : q₀² + q₁² + q₂² + q₃² = 1 }`. -/
abbrev S3 := { q : Fin 4 → ℝ // sqNorm4 q = 1 }

/-- `S³` is compact (closed subset of the compact hypercube `[-1, 1]⁴`). -/
instance compactSpace_S3 : CompactSpace S3 := by
  refine isCompact_iff_compactSpace.mp ?_
  have hclosed : IsClosed { q : Fin 4 → ℝ | sqNorm4 q = 1 } :=
    isClosed_eq continuous_sqNorm4 continuous_const
  have hsub : { q : Fin 4 → ℝ | sqNorm4 q = 1 } ⊆ Set.univ.pi (fun _ : Fin 4 => Icc (-1 : ℝ) 1) := by
    intro q hq i _
    have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := hq
    have hsq : q i ^ 2 ≤ 1 := by
      fin_cases i <;>
        (dsimp; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)])
    exact ⟨by nlinarith, by nlinarith⟩
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin 4 => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Subtype topology on `SU2Mat` induced by its `2 × 2` complex matrix embedding `SU2Mat.val`. -/
noncomputable instance : TopologicalSpace SU2Mat :=
  TopologicalSpace.induced SU2Mat.val inferInstance

/-- Borel σ-algebra on `SU2Mat`. -/
noncomputable instance : MeasurableSpace SU2Mat := borel SU2Mat

instance : BorelSpace SU2Mat := ⟨rfl⟩

lemma isInducing_su2Mat_val : Topology.IsInducing (SU2Mat.val : SU2Mat → Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨rfl⟩

lemma continuous_su2Mat_val : Continuous (SU2Mat.val : SU2Mat → Matrix (Fin 2) (Fin 2) ℂ) :=
  isInducing_su2Mat_val.continuous

instance : T2Space SU2Mat := by
  have hemb : Topology.IsEmbedding (SU2Mat.val : SU2Mat → Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨isInducing_su2Mat_val, fun _ _ h => SU2Mat.ext h⟩
  exact hemb.t2Space

instance : IsTopologicalGroup SU2Mat where
  continuous_mul := by
    rw [isInducing_su2Mat_val.continuous_iff]
    change Continuous (fun p : SU2Mat × SU2Mat => p.1.val * p.2.val)
    exact (continuous_su2Mat_val.comp continuous_fst).mul (continuous_su2Mat_val.comp continuous_snd)
  continuous_inv := by
    rw [isInducing_su2Mat_val.continuous_iff]
    change Continuous (fun A : SU2Mat => star A.val)
    exact continuous_star.comp continuous_su2Mat_val

/-- Every `U ∈ SU2Mat` satisfies the Cayley–Klein parametrization identities:
    `U 1 1 = star (U 0 0)` and `U 1 0 = -star (U 0 1)` and `|U 0 0|² + |U 0 1|² = 1`. -/
lemma su2Mat_entries (U : SU2Mat) :
    U.val 1 1 = star (U.val 0 0) ∧
    U.val 1 0 = -star (U.val 0 1) ∧
    (U.val 0 0).re ^ 2 + (U.val 0 0).im ^ 2 + (U.val 0 1).re ^ 2 + (U.val 0 1).im ^ 2 = 1 := by
  have hdet : U.val 0 0 * U.val 1 1 - U.val 0 1 * U.val 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using U.det_eq_one
  have hur00 : U.val 0 0 * star (U.val 0 0) + U.val 0 1 * star (U.val 0 1) = 1 := by
    have h := congrFun (congrFun U.unitary_right 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have hur01 : U.val 0 0 * star (U.val 1 0) + U.val 0 1 * star (U.val 1 1) = 0 := by
    have h := congrFun (congrFun U.unitary_right 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have hul00 : star (U.val 0 0) * U.val 0 0 + star (U.val 1 0) * U.val 1 0 = 1 := by
    have h := congrFun (congrFun U.unitary_left 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have hul01 : star (U.val 0 0) * U.val 0 1 + star (U.val 1 0) * U.val 1 1 = 0 := by
    have h := congrFun (congrFun U.unitary_left 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have h11 : U.val 1 1 = star (U.val 0 0) := by
    have hstar : star (U.val 0 0) * (U.val 0 0 * U.val 1 1 - U.val 0 1 * U.val 1 0) =
        star (U.val 0 0) * 1 := congrArg (fun z => star (U.val 0 0) * z) hdet
    have hcomb : U.val 1 1 * (star (U.val 0 0) * U.val 0 0 + star (U.val 1 0) * U.val 1 0) =
        star (U.val 0 0) := by
      linear_combination hstar + U.val 1 0 * hul01
    rw [hul00, mul_one] at hcomb
    exact hcomb
  have h10 : U.val 1 0 = -star (U.val 0 1) := by
    have hstar : star (U.val 0 1) * (U.val 0 0 * U.val 1 1 - U.val 0 1 * U.val 1 0) =
        star (U.val 0 1) * 1 := congrArg (fun z => star (U.val 0 1) * z) hdet
    have hcomb : -(U.val 1 0) * (U.val 0 0 * star (U.val 0 0) + U.val 0 1 * star (U.val 0 1)) =
        star (U.val 0 1) := by
      have hconj01 : star (U.val 0 0) * U.val 1 0 + star (U.val 0 1) * U.val 1 1 = 0 := by
        have := congrArg star hur01
        simpa [star_add, star_mul, mul_comm] using this
      linear_combination hstar - U.val 0 0 * hconj01
    rw [hur00, mul_one] at hcomb
    linear_combination -hcomb
  have hnorm : (U.val 0 0).re ^ 2 + (U.val 0 0).im ^ 2 +
      (U.val 0 1).re ^ 2 + (U.val 0 1).im ^ 2 = 1 := by
    have hre := congrArg Complex.re hur00
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    linarith
  exact ⟨h11, h10, hnorm⟩

/-- Forward map `SU2Mat → S3`: extracts `(Re(U₀₀), Im(U₀₀), Re(U₀₁), Im(U₀₁))`. -/
def su2ToS3 (U : SU2Mat) : S3 :=
  ⟨![(U.val 0 0).re, (U.val 0 0).im, (U.val 0 1).re, (U.val 0 1).im], by
    unfold sqNorm4
    simpa using (su2Mat_entries U).2.2⟩

/-- Inverse map `S3 → SU2Mat`: builds the Cayley–Klein matrix from a unit quaternion. -/
def s3ToSU2 (q : S3) : SU2Mat where
  val := !![⟨q.1 0, q.1 1⟩, ⟨q.1 2, q.1 3⟩; ⟨-q.1 2, q.1 3⟩, ⟨q.1 0, -q.1 1⟩]
  unitary_right := by
    have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
    ext r c
    fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
      nlinarith
  unitary_left := by
    have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
    ext r c
    fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
      nlinarith
  det_eq_one := by
    have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
    apply Complex.ext <;>
      simp [Matrix.det_fin_two] <;>
      nlinarith

/-- **[A1] Explicit Homeomorphism `SU(2) ≃ₜ S³`:**
    `SU2Mat` is homeomorphic to the unit 3-sphere `S³ ⊂ ℝ⁴`. -/
noncomputable def su2ToS3Homeomorph : SU2Mat ≃ₜ S3 where
  toFun := su2ToS3
  invFun := s3ToSU2
  left_inv U := by
    rcases su2Mat_entries U with ⟨h11, h10, _⟩
    ext r c
    fin_cases r <;> fin_cases c <;>
      apply Complex.ext <;>
      simp [su2ToS3, s3ToSU2, h11, h10]
  right_inv q := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [su2ToS3, s3ToSU2]
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_pi_iff]
    intro i
    have h00 : Continuous (fun U : SU2Mat => U.val 0 0) :=
      ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_su2Mat_val))
    have h01 : Continuous (fun U : SU2Mat => U.val 0 1) :=
      ((continuous_apply 1).comp ((continuous_apply 0).comp continuous_su2Mat_val))
    fin_cases i
    · exact Complex.continuous_re.comp h00
    · exact Complex.continuous_im.comp h00
    · exact Complex.continuous_re.comp h01
    · exact Complex.continuous_im.comp h01
  continuous_invFun := by
    rw [isInducing_su2Mat_val.continuous_iff]
    apply continuous_matrix
    intro r c
    have hc : ∀ i : Fin 4, Continuous (fun q : S3 => q.1 i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    fin_cases r <;> fin_cases c
    · exact ((Complex.continuous_ofReal.comp (hc 0)).add
        ((Complex.continuous_ofReal.comp (hc 1)).mul (continuous_const : Continuous fun _ : S3 => Complex.I))).congr (fun q => by
          apply Complex.ext <;> simp [s3ToSU2])
    · exact ((Complex.continuous_ofReal.comp (hc 2)).add
        ((Complex.continuous_ofReal.comp (hc 3)).mul (continuous_const : Continuous fun _ : S3 => Complex.I))).congr (fun q => by
          apply Complex.ext <;> simp [s3ToSU2])
    · exact ((Complex.continuous_ofReal.comp (hc 2).neg).add
        ((Complex.continuous_ofReal.comp (hc 3)).mul (continuous_const : Continuous fun _ : S3 => Complex.I))).congr (fun q => by
          apply Complex.ext <;> simp [s3ToSU2])
    · exact ((Complex.continuous_ofReal.comp (hc 0)).add
        ((Complex.continuous_ofReal.comp (hc 1).neg).mul (continuous_const : Continuous fun _ : S3 => Complex.I))).congr (fun q => by
          apply Complex.ext <;> simp [s3ToSU2])

/-- `SU2Mat` is a compact, second-countable Hausdorff topological group. -/
instance compactSpace_SU2Mat : CompactSpace SU2Mat :=
  su2ToS3Homeomorph.symm.compactSpace

instance secondCountableTopology_SU2Mat : SecondCountableTopology SU2Mat :=
  su2ToS3Homeomorph.isEmbedding.secondCountableTopology

/-- Normalized half real trace observable `U ↦ (1/2) Re Tr(U)` on `SU2Mat`. -/
noncomputable def halfReTr (U : SU2Mat) : ℝ :=
  (Matrix.trace U.val).re / 2

/-- For every `U ∈ SU2Mat`, `halfReTr U` equals the 0-th unit-quaternion coordinate `q₀`. -/
theorem halfReTr_eq_coord0 (U : SU2Mat) :
    halfReTr U = (su2ToS3Homeomorph U).1 0 := by
  have h11 := (su2Mat_entries U).1
  change (Matrix.trace U.val).re / 2 = (su2ToS3 U).1 0
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11,
    Complex.add_re, Complex.star_def, Complex.conj_re, su2ToS3, Matrix.cons_val_zero]
  ring

theorem continuous_halfReTr : Continuous halfReTr := by
  have h : halfReTr = fun U => (su2ToS3Homeomorph U).1 0 := funext halfReTr_eq_coord0
  rw [h]
  exact ((continuous_apply 0).comp continuous_subtype_val).comp su2ToS3Homeomorph.continuous

theorem measurable_halfReTr : Measurable halfReTr :=
  continuous_halfReTr.measurable

theorem halfReTr_mem_Icc (U : SU2Mat) : halfReTr U ∈ Icc (-1 : ℝ) 1 := by
  rw [halfReTr_eq_coord0]
  have hq : (su2ToS3Homeomorph U).1 0 ^ 2 + (su2ToS3Homeomorph U).1 1 ^ 2 +
      (su2ToS3Homeomorph U).1 2 ^ 2 + (su2ToS3Homeomorph U).1 3 ^ 2 = 1 :=
    (su2ToS3Homeomorph U).2
  have hsq : (su2ToS3Homeomorph U).1 0 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((su2ToS3Homeomorph U).1 1),
               sq_nonneg ((su2ToS3Homeomorph U).1 2),
               sq_nonneg ((su2ToS3Homeomorph U).1 3)]
  exact ⟨by nlinarith, by nlinarith⟩

theorem halfReTr_su2Torus (θ : ℝ) : halfReTr (su2Torus θ) = Real.cos θ := by
  unfold halfReTr
  have htr : Matrix.trace (su2Torus θ).val = (su2Char 1 θ : ℂ) :=
    trace_su2FundRep_su2Torus θ
  rw [htr, Complex.ofReal_re]
  simp [su2Char]

/-- `halfReTr` is a class function on `SU2Mat`: `halfReTr (V * U * V⁻¹) = halfReTr U`. -/
theorem halfReTr_conj (U V : SU2Mat) : halfReTr (V * U * V⁻¹) = halfReTr U := by
  unfold halfReTr
  have htr : Matrix.trace (V * U * V⁻¹).val = Matrix.trace U.val := by
    change Matrix.trace (V.val * U.val * star V.val) = Matrix.trace U.val
    rw [Matrix.trace_mul_cycle, V.unitary_left, Matrix.one_mul]
  rw [htr]

-- ============================================================================
-- Section 2: 4D Gaussian Probability Measure `gauss4` & O(4)-Invariance
-- ============================================================================

/-- Unnormalized 4D Gaussian density `exp(-‖q‖²) / π²` in `ℝ≥0∞`. -/
noncomputable def gauss4Density (q : Fin 4 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-sqNorm4 q) / Real.pi ^ 2)

lemma measurable_gauss4Density : Measurable gauss4Density := by
  unfold gauss4Density
  exact ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp continuous_sqNorm4.neg).div_const _).measurable

/-- 4D standard Gaussian probability measure `dγ₄(q) = π⁻² exp(-‖q‖²) dq` on `ℝ⁴`. -/
noncomputable def gauss4 : Measure (Fin 4 → ℝ) :=
  volume.withDensity gauss4Density

/-- Measurable equivalence `(Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)` grouping `(q 0, q 3)` and `(q 1, q 2)`. -/
def fin4ToProd22 : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) where
  toFun q := ((q 0, q 3), (q 1, q 2))
  invFun p := ![p.1.1, p.2.1, p.2.2, p.1.2]
  left_inv q := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, d⟩, ⟨b, c⟩⟩
    rfl
  measurable_toFun :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 3)).prodMk
      ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
    · exact measurable_snd.comp measurable_fst

/-- `fin4ToProd22` preserves Lebesgue `volume`. -/
lemma volume_preserving_fin4ToProd22 :
    MeasurePreserving fin4ToProd22 volume volume := by
  let e1 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have h1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have h2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have h3 : MeasurePreserving e3 volume volume :=
    volume_preserving_finTwoArrow ℝ
  have h23 : MeasurePreserving (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)) volume volume :=
    ((MeasurePreserving.id volume).prod h3).comp h2
  have h123 : MeasurePreserving
      (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))) volume volume :=
    ((MeasurePreserving.id volume).prod h23).comp h1
  let stepA : ℝ × (ℝ × (ℝ × ℝ)) ≃ᵐ ℝ × ((ℝ × ℝ) × ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodAssoc.symm
  let stepB : ℝ × ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm
  let stepC : ℝ × (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.symm
  have hA : MeasurePreserving stepA volume volume :=
    (MeasurePreserving.id volume).prod (measurePreserving_prodAssoc volume volume volume).symm
  have hB : MeasurePreserving stepB volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have hC : MeasurePreserving stepC volume volume :=
    (measurePreserving_prodAssoc volume volume volume).symm
  have hcomp : MeasurePreserving
      ((e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))).trans
        (stepA.trans (stepB.trans stepC))) volume volume :=
    ((hC.comp (hB.comp hA)).comp h123)
  have hfun :
      (((e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))).trans
        (stepA.trans (stepB.trans stepC))) : (Fin 4 → ℝ) → (ℝ × ℝ) × (ℝ × ℝ)) = fin4ToProd22 := by
    funext q
    rfl
  rwa [hfun] at hcomp

/-- 1D Gaussian `lintegral`: `∫⁻ x : ℝ, ENNReal.ofReal (exp (-x²)) = ENNReal.ofReal √π`. -/
lemma lintegral_exp_neg_sq :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(x ^ 2))) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  have h1 : ∀ x : ℝ, Real.exp (-(x ^ 2)) = Real.exp (-(1 : ℝ) * x ^ 2) := fun x => by simp
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun x => (Real.exp_pos _).le)), integral_gaussian 1, div_one]

/-- `gauss4` is a probability measure on `ℝ⁴`. -/
instance isProbabilityMeasure_gauss4 : IsProbabilityMeasure gauss4 := by
  constructor
  rw [gauss4, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hpres := volume_preserving_fin4ToProd22.symm
  rw [← hpres.lintegral_comp_emb fin4ToProd22.symm.measurableEmbedding]
  let g1 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(x ^ 2)))
  let g2 : ℝ × ℝ → ℝ≥0∞ := fun p => g1 p.1 * g1 p.2
  have hg1 : Measurable g1 := by unfold g1; fun_prop
  have hg2 : Measurable g2 := (hg1.comp measurable_fst).mul (hg1.comp measurable_snd)
  have hrew : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      gauss4Density (fin4ToProd22.symm p) =
        ENNReal.ofReal (1 / Real.pi ^ 2) * (g2 p.1 * g2 p.2) := by
    rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩
    change ENNReal.ofReal (Real.exp (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) / Real.pi ^ 2) = _
    simp only [g2, g1]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hexp : -(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = -(a ^ 2) + -(d ^ 2) + (-(b ^ 2) + -(c ^ 2)) := by ring
    rw [hexp]
    ring
  simp_rw [hrew]
  have hprod_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => g2 p.1 * g2 p.2) :=
    (hg2.comp measurable_fst).mul (hg2.comp measurable_snd)
  rw [lintegral_const_mul _ hprod_m]
  rw [Measure.volume_eq_prod, lintegral_prod _ hprod_m.aemeasurable]
  simp_rw [lintegral_const_mul _ hg2]
  rw [lintegral_mul_const _ hg2]
  have h2_val : ∫⁻ p : ℝ × ℝ, g2 p = ENNReal.ofReal Real.pi := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hg2.aemeasurable]
    simp_rw [g2, lintegral_const_mul _ hg1]
    rw [lintegral_mul_const _ hg1, lintegral_exp_neg_sq,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]
  rw [h2_val, ← ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (1 / Real.pi ^ 2) * (Real.pi * Real.pi) = 1 := by field_simp
  rw [h1, ENNReal.ofReal_one]

/-- Orthogonal invariance of `gauss4`: any `4 × 4` real matrix with `|det M| = 1` preserving
    `sqNorm4` leaves `gauss4` invariant. -/
theorem gauss4_map_orthog (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hdet : |M.det| = 1) (hnorm : ∀ q : Fin 4 → ℝ, sqNorm4 (M.mulVec q) = sqNorm4 q) :
    Measure.map M.mulVec gauss4 = gauss4 := by
  have hdet_ne : M.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
  have hvol : Measure.map M.mulVec (volume : Measure (Fin 4 → ℝ)) = volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := M) hdet_ne
    rw [abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_smul] at h
    exact h
  ext s hs
  have hmM : Measurable M.mulVec := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hmM hs, gauss4, withDensity_apply _ (hmM hs), withDensity_apply _ hs]
  have hdens : ∀ q, gauss4Density q = gauss4Density (M.mulVec q) := by
    intro q
    unfold gauss4Density
    rw [hnorm q]
  calc
    ∫⁻ q in M.mulVec ⁻¹' s, gauss4Density q
      = ∫⁻ q in M.mulVec ⁻¹' s, gauss4Density (M.mulVec q) := by
          refine setLIntegral_congr_fun (hmM hs) (fun q _ => hdens q)
    _ = ∫⁻ y in s, gauss4Density y ∂(Measure.map M.mulVec volume) := by
          symm
          exact setLIntegral_map hs measurable_gauss4Density hmM
    _ = ∫⁻ y in s, gauss4Density y := by rw [hvol]

lemma gauss4_singleton_zero : gauss4 ({0} : Set (Fin 4 → ℝ)) = 0 := by
  rw [gauss4, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol0 : (volume : Measure (Fin 4 → ℝ)) ({0} : Set (Fin 4 → ℝ)) = 0 :=
    measure_singleton 0
  rw [setLIntegral_measure_zero _ _ hvol0]

-- ============================================================================
-- Section 3: Explicit Left- & Right-Invariant Haar Probability Measure `su2Haar`
-- ============================================================================

/-- Radial projection `ℝ⁴ → S³`, sending `q ≠ 0` to `q / ‖q‖` and `0 ↦ (1, 0, 0, 0)`. -/
noncomputable def projToS3 (q : Fin 4 → ℝ) : S3 :=
  if h : sqNorm4 q = 0 then
    ⟨![1, 0, 0, 0], by unfold sqNorm4; simp⟩
  else
    let r := Real.sqrt (sqNorm4 q)
    ⟨fun i => q i / r, by
      have hpos : 0 < sqNorm4 q := lt_of_le_of_ne (sqNorm4_nonneg q) (Ne.symm h)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = sqNorm4 q := Real.sq_sqrt hpos.le
      unfold sqNorm4 at hpos hr2 ⊢
      have hne : r ≠ 0 := hr_pos.ne'
      field_simp [hne]
      rw [hr2]⟩

lemma measurable_projToS3 : Measurable projToS3 := by
  have hval : Measurable (fun q : Fin 4 → ℝ => (projToS3 q).1) := by
    have hpiece : (fun q : Fin 4 → ℝ => (projToS3 q).1) =
        Set.piecewise {q : Fin 4 → ℝ | sqNorm4 q = 0} (fun _ => (![1, 0, 0, 0] : Fin 4 → ℝ))
          (fun q i => q i / Real.sqrt (sqNorm4 q)) := by
      funext q
      by_cases h : sqNorm4 q = 0
      · simp [projToS3, h, Set.piecewise]
      · simp [projToS3, h, Set.piecewise]
    rw [hpiece]
    refine Measurable.piecewise (isClosed_eq continuous_sqNorm4 continuous_const).measurableSet
      measurable_const ?_
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply i).div (Real.continuous_sqrt.measurable.comp continuous_sqNorm4.measurable)
  exact hval.subtype_mk

/-- Radial projection `ℝ⁴ → SU2Mat` via `s3ToSU2 ∘ projToS3`. -/
noncomputable def projToSU2 (q : Fin 4 → ℝ) : SU2Mat :=
  su2ToS3Homeomorph.symm (projToS3 q)

lemma measurable_projToSU2 : Measurable projToSU2 :=
  su2ToS3Homeomorph.symm.continuous.measurable.comp measurable_projToS3

/-- **[A1] Canonical Normalized Haar Probability Measure on `SU(2)` (`SU2Mat`):**
    Pushforward of the 4D standard Gaussian measure `gauss4` under radial projection `ℝ⁴ → SU2Mat`. -/
noncomputable def su2Haar : Measure SU2Mat :=
  Measure.map projToSU2 gauss4

/-- `su2Haar` is a probability measure on `SU2Mat`. -/
instance isProbabilityMeasure_su2Haar : IsProbabilityMeasure su2Haar :=
  Measure.isProbabilityMeasure_map measurable_projToSU2.aemeasurable

/-- `4 × 4` real orthogonal matrix for left multiplication by `g ∈ SU2Mat` on `ℝ⁴`
    in Cayley–Klein coordinates `(Re U₀₀, Im U₀₀, Re U₀₁, Im U₀₁)`. -/
def quatLeftMat (g : SU2Mat) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := (su2ToS3 g).1
  !![p 0, -p 1, -p 2, -p 3;
     p 1,  p 0, -p 3,  p 2;
     p 2,  p 3,  p 0, -p 1;
     p 3, -p 2,  p 1,  p 0]

/-- `4 × 4` real orthogonal matrix for right multiplication by `g ∈ SU2Mat` on `ℝ⁴`
    in Cayley–Klein coordinates `(Re U₀₀, Im U₀₀, Re U₀₁, Im U₀₁)`. -/
def quatRightMat (g : SU2Mat) : Matrix (Fin 4) (Fin 4) ℝ :=
  let p := (su2ToS3 g).1
  !![p 0, -p 1, -p 2, -p 3;
     p 1,  p 0,  p 3, -p 2;
     p 2, -p 3,  p 0,  p 1;
     p 3,  p 2, -p 1,  p 0]

lemma quatLeftMat_sqNorm4 (g : SU2Mat) (q : Fin 4 → ℝ) :
    sqNorm4 ((quatLeftMat g).mulVec q) = sqNorm4 q := by
  have hp : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  unfold sqNorm4 quatLeftMat
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * hp

lemma quatRightMat_sqNorm4 (g : SU2Mat) (q : Fin 4 → ℝ) :
    sqNorm4 ((quatRightMat g).mulVec q) = sqNorm4 q := by
  have hp : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  unfold sqNorm4 quatRightMat
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val]
  linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * hp

lemma abs_det_eq_one_of_mul_transpose_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (h : M * Mᵀ = 1) : |M.det| = 1 := by
  have h1 : (M * Mᵀ).det = 1 := by rw [h, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_transpose] at h1
  have hsq : |M.det| ^ 2 = 1 := by rw [sq_abs, sq]; exact h1
  nlinarith [abs_nonneg M.det]

lemma quatLeftMat_abs_det (g : SU2Mat) : |(quatLeftMat g).det| = 1 := by
  apply abs_det_eq_one_of_mul_transpose_eq_one
  have hp : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [quatLeftMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; try linarith)

lemma quatRightMat_abs_det (g : SU2Mat) : |(quatRightMat g).det| = 1 := by
  apply abs_det_eq_one_of_mul_transpose_eq_one
  have hp : (su2ToS3 g).1 0 ^ 2 + (su2ToS3 g).1 1 ^ 2 +
      (su2ToS3 g).1 2 ^ 2 + (su2ToS3 g).1 3 ^ 2 = 1 := (su2ToS3 g).2
  ext r c
  fin_cases r <;> fin_cases c <;>
    (simp [quatRightMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]; try linarith)

/-- Left multiplication in `SU2Mat` corresponds to `quatLeftMat g` on `S³`. -/
lemma su2ToS3_mul_left (g U : SU2Mat) :
    (su2ToS3 (g * U)).1 = (quatLeftMat g).mulVec (su2ToS3 U).1 := by
  have hU11 := (su2Mat_entries U).1
  have hU10 := (su2Mat_entries U).2.1
  have hmul : (g * U).val = g.val * U.val := rfl
  funext i
  fin_cases i <;>
    simp [su2ToS3, hmul, quatLeftMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.mul_apply, Fin.sum_univ_two, hU11, hU10] <;>
    ring

/-- Right multiplication in `SU2Mat` corresponds to `quatRightMat g` on `S³`. -/
lemma su2ToS3_mul_right (U g : SU2Mat) :
    (su2ToS3 (U * g)).1 = (quatRightMat g).mulVec (su2ToS3 U).1 := by
  have hg11 := (su2Mat_entries g).1
  have hg10 := (su2Mat_entries g).2.1
  have hmul : (U * g).val = U.val * g.val := rfl
  funext i
  fin_cases i <;>
    simp [su2ToS3, hmul, quatRightMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.mul_apply, Fin.sum_univ_two, hg11, hg10] <;>
    ring

lemma projToSU2_quatLeftMat (g : SU2Mat) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    projToSU2 ((quatLeftMat g).mulVec q) = g * projToSU2 q := by
  have hqn : sqNorm4 q ≠ 0 := by rwa [ne_eq, sqNorm4_eq_zero_iff]
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have hL : (su2ToS3Homeomorph (projToSU2 ((quatLeftMat g).mulVec q))).1 =
      (projToS3 ((quatLeftMat g).mulVec q)).1 := by
    simp [projToSU2]
  have hR : (su2ToS3Homeomorph (g * projToSU2 q)).1 =
      (quatLeftMat g).mulVec (projToS3 q).1 := by
    change (su2ToS3 (g * projToSU2 q)).1 = _
    rw [su2ToS3_mul_left]
    congr 1
    change (su2ToS3Homeomorph (su2ToS3Homeomorph.symm (projToS3 q))).1 = _
    simp
  rw [hL, hR]
  funext i
  simp only [projToS3, quatLeftMat_sqNorm4, hqn, ↓reduceDIte]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma projToSU2_quatRightMat (g : SU2Mat) {q : Fin 4 → ℝ} (hq : q ≠ 0) :
    projToSU2 ((quatRightMat g).mulVec q) = projToSU2 q * g := by
  have hqn : sqNorm4 q ≠ 0 := by rwa [ne_eq, sqNorm4_eq_zero_iff]
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have hL : (su2ToS3Homeomorph (projToSU2 ((quatRightMat g).mulVec q))).1 =
      (projToS3 ((quatRightMat g).mulVec q)).1 := by
    simp [projToSU2]
  have hR : (su2ToS3Homeomorph (projToSU2 q * g)).1 =
      (quatRightMat g).mulVec (projToS3 q).1 := by
    change (su2ToS3 (projToSU2 q * g)).1 = _
    rw [su2ToS3_mul_right]
    congr 1
    change (su2ToS3Homeomorph (su2ToS3Homeomorph.symm (projToS3 q))).1 = _
    simp
  rw [hL, hR]
  funext i
  simp only [projToS3, quatRightMat_sqNorm4, hqn, ↓reduceDIte]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- **[A1] Left-Invariance of `su2Haar`:** `Measure.map (g * ·) su2Haar = su2Haar`. -/
instance isMulLeftInvariant_su2Haar : su2Haar.IsMulLeftInvariant := by
  constructor
  intro g
  have hmul : Measurable (fun U : SU2Mat => g * U) := (continuous_const_mul g).measurable
  have hM : Measurable (quatLeftMat g).mulVec :=
    (Matrix.toLin' (quatLeftMat g)).continuous_of_finiteDimensional.measurable
  have hae : (fun q => g * projToSU2 q) =ᵐ[gauss4] (fun q => projToSU2 ((quatLeftMat g).mulVec q)) := by
    filter_upwards [compl_mem_ae_iff.mpr gauss4_singleton_zero] with q hq
    exact (projToSU2_quatLeftMat g hq).symm
  calc
    Measure.map (g * ·) su2Haar
      = Measure.map (fun q => g * projToSU2 q) gauss4 := by
          unfold su2Haar
          rw [Measure.map_map hmul measurable_projToSU2]
          rfl
    _ = Measure.map (fun q => projToSU2 ((quatLeftMat g).mulVec q)) gauss4 :=
          Measure.map_congr hae
    _ = Measure.map projToSU2 (Measure.map (quatLeftMat g).mulVec gauss4) := by
          rw [Measure.map_map measurable_projToSU2 hM]
          rfl
    _ = Measure.map projToSU2 gauss4 := by
          rw [gauss4_map_orthog (quatLeftMat g) (quatLeftMat_abs_det g) (quatLeftMat_sqNorm4 g)]
    _ = su2Haar := rfl

/-- **[A1] Right-Invariance of `su2Haar`:** `Measure.map (· * g) su2Haar = su2Haar`. -/
instance isMulRightInvariant_su2Haar : su2Haar.IsMulRightInvariant := by
  constructor
  intro g
  have hmul : Measurable (fun U : SU2Mat => U * g) := (continuous_mul_const g).measurable
  have hM : Measurable (quatRightMat g).mulVec :=
    (Matrix.toLin' (quatRightMat g)).continuous_of_finiteDimensional.measurable
  have hae : (fun q => projToSU2 q * g) =ᵐ[gauss4] (fun q => projToSU2 ((quatRightMat g).mulVec q)) := by
    filter_upwards [compl_mem_ae_iff.mpr gauss4_singleton_zero] with q hq
    exact (projToSU2_quatRightMat g hq).symm
  calc
    Measure.map (· * g) su2Haar
      = Measure.map (fun q => projToSU2 q * g) gauss4 := by
          unfold su2Haar
          rw [Measure.map_map hmul measurable_projToSU2]
          rfl
    _ = Measure.map (fun q => projToSU2 ((quatRightMat g).mulVec q)) gauss4 :=
          Measure.map_congr hae
    _ = Measure.map projToSU2 (Measure.map (quatRightMat g).mulVec gauss4) := by
          rw [Measure.map_map measurable_projToSU2 hM]
          rfl
    _ = Measure.map projToSU2 gauss4 := by
          rw [gauss4_map_orthog (quatRightMat g) (quatRightMat_abs_det g) (quatRightMat_sqNorm4 g)]
    _ = su2Haar := rfl

/-- **[A1] Uniqueness of Normalized Haar Probability Measure on `SU(2)`:**
    Any left-invariant probability measure on `SU2Mat` coincides with `su2Haar`. -/
theorem su2Haar_unique (μ : Measure SU2Mat) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    μ = su2Haar := by
  have hμ := Measure.isMulInvariant_eq_smul_of_compactSpace μ Measure.haar
  have hH := Measure.isMulInvariant_eq_smul_of_compactSpace su2Haar Measure.haar
  have hμ1 : (Measure.haarScalarFactor μ Measure.haar : ℝ≥0∞) * Measure.haar (Set.univ : Set SU2Mat) = 1 := by
    have := congrArg (fun m : Measure SU2Mat => m Set.univ) hμ
    simpa [Measure.smul_apply, smul_eq_mul] using this.symm
  have hH1 : (Measure.haarScalarFactor su2Haar Measure.haar : ℝ≥0∞) * Measure.haar (Set.univ : Set SU2Mat) = 1 := by
    have := congrArg (fun m : Measure SU2Mat => m Set.univ) hH
    simpa [Measure.smul_apply, smul_eq_mul] using this.symm
  have hne0 : Measure.haar (Set.univ : Set SU2Mat) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hμ1
    exact zero_ne_one hμ1
  have hnetop : Measure.haar (Set.univ : Set SU2Mat) ≠ ⊤ :=
    measure_ne_top Measure.haar Set.univ
  have hc : (Measure.haarScalarFactor μ Measure.haar : ℝ≥0∞) =
      (Measure.haarScalarFactor su2Haar Measure.haar : ℝ≥0∞) := by
    exact (ENNReal.mul_left_inj hne0 hnetop).mp (hμ1.trans hH1.symm)
  have hc' : Measure.haarScalarFactor μ Measure.haar = Measure.haarScalarFactor su2Haar Measure.haar :=
    ENNReal.coe_injective hc
  rw [hμ, hH, hc']

-- ============================================================================
-- Section 4: Exact Weyl Integration Formula & Half-Trace Pushforward ([A2])
-- ============================================================================

/-- The exact Weyl semicircle probability measure `(2 / π) √(1 - x²) dx` on `[-1, 1] ⊂ ℝ`
    (since `Real.sqrt (1 - x²) = 0` outside `[-1, 1]`, this is defined globally on `ℝ`). -/
noncomputable def weylSemicircleMeasure : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2)))

/-- Even-function folding on `ℝ`: `∫⁻ x in Ioi 0, f x = (1/2) * ∫⁻ x : ℝ, f |x|`. -/
private lemma lintegral_Ioi_eq_half_lintegral_abs {f : ℝ → ℝ≥0∞} :
    ∫⁻ x in Ioi (0 : ℝ), f x = ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ x : ℝ, f |x| := by
  have hneg : ∫⁻ x in Iio (0 : ℝ), f |x| = ∫⁻ x in Ioi (0 : ℝ), f x := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext x; simp
    calc
      ∫⁻ x in Iio (0 : ℝ), f |x|
        = ∫⁻ x in (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ), f |-x| := by
            rw [hpre]
            refine setLIntegral_congr_fun measurableSet_Iio (fun x _ => by rw [abs_neg])
      _ = ∫⁻ y in Ioi (0 : ℝ), f |y| :=
            hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
              (fun y => f |y|) (Ioi 0)
      _ = ∫⁻ y in Ioi (0 : ℝ), f y :=
            setLIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [abs_of_pos hy])
  have hpos : ∫⁻ x in Ioi (0 : ℝ), f |x| = ∫⁻ x in Ioi (0 : ℝ), f x :=
    setLIntegral_congr_fun measurableSet_Ioi (fun x hx => by rw [abs_of_pos hx])
  have hunion : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [ne_of_lt h]
    · simp
    · simp [ne_of_gt h]
  have hcompl : ∫⁻ x : ℝ, f |x| = ∫⁻ x in (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)), f |x| := by
    rw [hunion, ← setLIntegral_univ]
    symm
    refine setLIntegral_congr ?_
    rw [ae_eq_univ]
    simp
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr (fun x h1 h2 => lt_asymm (show x < 0 from h1) (show 0 < x from h2))
  have hsplit : ∫⁻ x : ℝ, f |x| = (∫⁻ x in Ioi (0 : ℝ), f x) + ∫⁻ x in Ioi (0 : ℝ), f x := by
    rw [hcompl, Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure, hneg, hpos]
  rw [hsplit, ← two_mul, ← mul_assoc]
  have htwo : ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [htwo, one_mul]

/-- Even-function folding on `(-π, π)`: `∫⁻ θ in Ioo (-π) π, h θ = 2 * ∫⁻ θ in Ioo 0 π, h θ`. -/
private lemma lintegral_even_Ioo_neg_pi_pi {h : ℝ → ℝ≥0∞} (heven : ∀ θ, h (-θ) = h θ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, h θ = 2 * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, h θ := by
  have hneg : ∫⁻ θ in Ioo (-Real.pi) 0, h θ = ∫⁻ θ in Ioo (0 : ℝ) Real.pi, h θ := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume := Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) Real.pi = Ioo (-Real.pi) 0 := by
      ext x; simp
    calc
      ∫⁻ θ in Ioo (-Real.pi) 0, h θ
        = ∫⁻ θ in (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) Real.pi, h (-θ) := by
            rw [hpre]
            refine setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => (heven θ).symm)
      _ = ∫⁻ y in Ioo (0 : ℝ) Real.pi, h y :=
            hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
              h (Ioo 0 Real.pi)
  have hae : (Ioo (-Real.pi) 0 ∪ Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume] Ioo (-Real.pi) Real.pi := by
    have hdiff : Ioo (-Real.pi) Real.pi \ (Ioo (-Real.pi) 0 ∪ Ioo (0 : ℝ) Real.pi) ⊆ {0} := by
      intro x hx
      simp only [mem_sdiff, mem_Ioo, mem_union, not_or, not_and, not_lt] at hx
      have hle : x ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact (hx.2.2 hgt).not_gt hx.1.2
      have hge : 0 ≤ x := hx.2.1 hx.1.1
      exact le_antisymm hle hge
    have hsub : Ioo (-Real.pi) 0 ∪ Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, lt_trans h2 Real.pi_pos⟩
      · exact ⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) h1, h2⟩
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {x | ¬((x ∈ Ioo (-Real.pi) 0 ∪ Ioo (0 : ℝ) Real.pi) = (x ∈ Ioo (-Real.pi) Real.pi))} ⊆ {0} := by
      intro x hx
      apply hdiff
      by_cases h1 : x ∈ Ioo (-Real.pi) 0 ∪ Ioo (0 : ℝ) Real.pi
      · exfalso; exact hx (propext ⟨fun _ => hsub h1, fun _ => h1⟩)
      · by_cases h2 : x ∈ Ioo (-Real.pi) Real.pi
        · exact ⟨h2, h1⟩
        · exfalso; exact hx (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
    exact measure_mono_null hset (measure_singleton 0)
  rw [← setLIntegral_congr hae,
    lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun x h1 h2 => lt_asymm h1.2 h2.1),
    hneg, two_mul]

/-- `∫⁻ ψ in Ioo (-π) π, |sin ψ| = 4`. -/
private lemma lintegral_abs_sin_Ioo_neg_pi_pi :
    ∫⁻ ψ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal |Real.sin ψ| = ENNReal.ofReal 4 := by
  have heven : ∀ ψ, ENNReal.ofReal |Real.sin (-ψ)| = ENNReal.ofReal |Real.sin ψ| := by
    intro ψ; rw [Real.sin_neg, abs_neg]
  rw [lintegral_even_Ioo_neg_pi_pi heven]
  have hpos : ∫⁻ ψ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal |Real.sin ψ| =
      ∫⁻ ψ in Ioc (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin ψ) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun ψ hψ => ?_)
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1.le hψ.2)]
  rw [hpos]
  have hint : IntegrableOn Real.sin (Ioc (0 : ℝ) Real.pi) volume :=
    Real.continuous_sin.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ψ hψ =>
      Real.sin_nonneg_of_nonneg_of_le_pi hψ.1.le hψ.2)]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hsin : ∫ ψ in (0 : ℝ)..Real.pi, Real.sin ψ = 2 := by
    have hderiv : ∀ ψ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (-Real.cos) (Real.sin ψ) ψ := by
      intro ψ _
      simpa using (Real.hasDerivAt_cos ψ).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Real.continuous_sin.intervalIntegrable 0 Real.pi)]
    simp [Real.cos_pi, Real.cos_zero]
    norm_num
  rw [hsin, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `∫⁻ ρ in Ioi 0, ρ³ exp(-ρ²) = 1/2`. -/
private lemma lintegral_rho_cube_exp_neg_sq :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ 3 * Real.exp (-(ρ ^ 2))) = ENNReal.ofReal (1 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun ρ => -(1 / 2 : ℝ) * (ρ ^ 2 + 1) * Real.exp (-(ρ ^ 2))
  let f : ℝ → ℝ := fun ρ => ρ ^ 3 * Real.exp (-(ρ ^ 2))
  have hderiv : ∀ ρ ∈ Ici (0 : ℝ), HasDerivAt F (f ρ) ρ := by
    intro ρ _
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x ^ 2 + 1)) (-(1 / 2 : ℝ) * (2 * ρ)) ρ := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * ρ ^ (2 - 1) + 0) ρ :=
        (hasDerivAt_pow 2 ρ).add (hasDerivAt_const ρ 1)
      have hp' : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * ρ) ρ := by
        convert hp using 1; norm_num
      exact hp'.const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2))) (Real.exp (-(ρ ^ 2)) * (-2 * ρ)) ρ := by
      have hp0 : HasDerivAt (fun x : ℝ => (-1 : ℝ) * x ^ 2) ((-1 : ℝ) * (2 * ρ ^ (2 - 1))) ρ :=
        (hasDerivAt_pow 2 ρ).const_mul (-1 : ℝ)
      have hp : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-2 * ρ) ρ := by
        have hfeq : (fun x : ℝ => (-1 : ℝ) * x ^ 2) = fun x : ℝ => -(x ^ 2) := by funext x; ring
        rw [hfeq] at hp0
        convert hp0 using 1
        norm_num
      exact hp.exp
    have hmul := h1.mul h2
    have heq : -(1 / 2 : ℝ) * (2 * ρ) * Real.exp (-(ρ ^ 2)) +
        -(1 / 2 : ℝ) * (ρ ^ 2 + 1) * (Real.exp (-(ρ ^ 2)) * (-2 * ρ)) = f ρ := by
      simp only [f]; ring
    rwa [heq] at hmul
  have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun ρ : ℝ => ρ ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have ht1 : Filter.Tendsto (fun ρ : ℝ => (ρ ^ 2) ^ 1 * Real.exp (-(ρ ^ 2))) Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq
    have ht0 : Filter.Tendsto (fun ρ : ℝ => Real.exp (-(ρ ^ 2))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    have hsum : Filter.Tendsto (fun ρ : ℝ => -(1 / 2 : ℝ) * ((ρ ^ 2) ^ 1 * Real.exp (-(ρ ^ 2)) + Real.exp (-(ρ ^ 2))))
        Filter.atTop (nhds (-(1 / 2 : ℝ) * (0 + 0))) :=
      ((ht1.add ht0).const_mul (-(1 / 2 : ℝ)))
    have hFeq : (fun ρ : ℝ => -(1 / 2 : ℝ) * ((ρ ^ 2) ^ 1 * Real.exp (-(ρ ^ 2)) + Real.exp (-(ρ ^ 2)))) = F := by
      funext ρ; simp only [F]; ring
    rw [hFeq] at hsum
    simpa using hsum
  have hFcont : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
    (by unfold F; fun_prop : Continuous F).continuousWithinAt
  have hnonneg : ∀ ρ ∈ Ioi (0 : ℝ), 0 ≤ f ρ := fun ρ hρ => by
    simp only [f]
    exact mul_nonneg (pow_nonneg hρ.le 3) (Real.exp_pos _).le
  have hint : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg hFcont
      (fun ρ hρ => hderiv ρ (Ioi_subset_Ici_self hρ))
      hnonneg htend
  have hval : ∫ ρ in Ioi (0 : ℝ), f ρ = 1 / 2 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg hFcont
      (fun ρ hρ => hderiv ρ (Ioi_subset_Ici_self hρ))
      hnonneg htend
    rw [hftc]
    simp [F]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg), hval]

/-- Polar Step 1: radial integral on `ℝ²` (`∫⁻ (x,y), F(x²+y²) = 2π ∫⁻ r>0, r F(r²)`). -/
private lemma lintegral_polar_radial {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, F (p.1 ^ 2 + p.2 ^ 2) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F (r ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • F ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) =
        ENNReal.ofReal p.1 * F (p.1 ^ 2) := by
    intro ⟨r, φ⟩ _
    have hsc : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    simp [polarCoord_symm_apply, hsc]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * F (p.1 ^ 2) = _
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * F (p.1 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp (measurable_fst.pow_const 2))
  have hmR : Measurable (fun x : ℝ => ENNReal.ofReal x * F (x ^ 2)) :=
    ENNReal.measurable_ofReal.mul (hF.comp (measurable_id.pow_const 2))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  rw [lintegral_mul_const _ hmR, mul_comm]

/-- Polar Step 2: weighted integral on `ℝ²` (`∫⁻ (x,y), |y| F(x²+y²) = 4 ∫⁻ R>0, R² F(R²)`). -/
private lemma lintegral_polar_abs_snd {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal |p.2| * F (p.1 ^ 2 + p.2 ^ 2) =
      ENNReal.ofReal 4 * ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * F (R ^ 2) := by
  rw [← lintegral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ENNReal.ofReal |(polarCoord.symm p).2| *
          F ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        (ENNReal.ofReal (p.1 ^ 2) * F (p.1 ^ 2)) * ENNReal.ofReal |Real.sin p.2| := by
    intro ⟨R, ψ⟩ ⟨hR, _⟩
    have hR' : 0 < R := hR
    have hsc : (R * Real.cos ψ) ^ 2 + (R * Real.sin ψ) ^ 2 = R ^ 2 := by
      linear_combination R ^ 2 * Real.cos_sq_add_sin_sq ψ
    have habs : |R * Real.sin ψ| = R * |Real.sin ψ| := by
      rw [abs_mul, abs_of_pos hR']
    simp only [polarCoord_symm_apply, smul_eq_mul, hsc, habs]
    have hRR : ENNReal.ofReal R * ENNReal.ofReal R = ENNReal.ofReal (R ^ 2) := by
      rw [← ENNReal.ofReal_mul hR'.le, sq]
    rw [ENNReal.ofReal_mul hR'.le]
    calc
      ENNReal.ofReal R * (ENNReal.ofReal R * ENNReal.ofReal |Real.sin ψ| * F (R ^ 2))
        = (ENNReal.ofReal R * ENNReal.ofReal R) * F (R ^ 2) * ENNReal.ofReal |Real.sin ψ| := by ring
      _ = ENNReal.ofReal (R ^ 2) * F (R ^ 2) * ENNReal.ofReal |Real.sin ψ| := by rw [hRR]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (ENNReal.ofReal (p.1 ^ 2) * F (p.1 ^ 2)) * ENNReal.ofReal |Real.sin p.2| = _
  have hmR : Measurable (fun R : ℝ => ENNReal.ofReal (R ^ 2) * F (R ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul (hF.comp (measurable_id.pow_const 2))
  have hmSin : Measurable (fun ψ : ℝ => ENNReal.ofReal |Real.sin ψ|) := by fun_prop
  have hmProd : Measurable (fun p : ℝ × ℝ =>
      (ENNReal.ofReal (p.1 ^ 2) * F (p.1 ^ 2)) * ENNReal.ofReal |Real.sin p.2|) :=
    (hmR.comp measurable_fst).mul (hmSin.comp measurable_snd)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmProd.aemeasurable]
  simp_rw [lintegral_const_mul _ hmSin, lintegral_abs_sin_Ioo_neg_pi_pi]
  rw [lintegral_mul_const _ hmR, mul_comm]

/-- Polar Step 3: final `(a, R) ∈ ℝ²` Weyl angular separation. -/
private lemma lintegral_polar_weyl_step {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.2 ^ 2) *
        (ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) * g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) =
      ENNReal.ofReal (1 / 2 : ℝ) *
        (2 * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)) := by
  rw [← lintegral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ENNReal.ofReal ((polarCoord.symm p).2 ^ 2) *
          (ENNReal.ofReal (Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) *
            g ((polarCoord.symm p).1 / Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)))) =
        ENNReal.ofReal (p.1 ^ 3 * Real.exp (-(p.1 ^ 2))) *
          (g (Real.cos p.2) * ENNReal.ofReal (Real.sin p.2 ^ 2)) := by
    intro ⟨ρ, θ⟩ ⟨hρ, _⟩
    have hρ' : 0 < ρ := hρ
    have hsc : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
    have hsqrt : Real.sqrt (ρ ^ 2) = ρ := Real.sqrt_sq hρ'.le
    have hdiv : (ρ * Real.cos θ) / ρ = Real.cos θ := mul_div_cancel_left₀ _ hρ'.ne'
    simp only [polarCoord_symm_apply, smul_eq_mul, hsc, hsqrt, hdiv]
    have hpow : (ρ * Real.sin θ) ^ 2 = ρ ^ 2 * Real.sin θ ^ 2 := by ring
    rw [hpow, ENNReal.ofReal_mul (sq_nonneg ρ), ENNReal.ofReal_mul (pow_nonneg hρ'.le 3)]
    have h3 : ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ 2) = ENNReal.ofReal (ρ ^ 3) := by
      rw [← ENNReal.ofReal_mul hρ'.le, ← pow_succ']
    calc
      ENNReal.ofReal ρ * (ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (Real.sin θ ^ 2) *
          (ENNReal.ofReal (Real.exp (-(ρ ^ 2))) * g (Real.cos θ)))
        = (ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ 2)) * ENNReal.ofReal (Real.exp (-(ρ ^ 2))) *
            (g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)) := by ring
      _ = ENNReal.ofReal (ρ ^ 3) * ENNReal.ofReal (Real.exp (-(ρ ^ 2))) *
            (g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)) := by rw [h3]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt]
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 ^ 3 * Real.exp (-(p.1 ^ 2))) *
        (g (Real.cos p.2) * ENNReal.ofReal (Real.sin p.2 ^ 2)) = _
  have hmRho : Measurable (fun ρ : ℝ => ENNReal.ofReal (ρ ^ 3 * Real.exp (-(ρ ^ 2)))) := by fun_prop
  have hmTh : Measurable (fun θ : ℝ => g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)) :=
    (hg.comp Real.continuous_cos.measurable).mul (by fun_prop)
  have hmProd : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ 3 * Real.exp (-(p.1 ^ 2))) *
        (g (Real.cos p.2) * ENNReal.ofReal (Real.sin p.2 ^ 2))) :=
    (hmRho.comp measurable_fst).mul (hmTh.comp measurable_snd)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmProd.aemeasurable]
  simp_rw [lintegral_const_mul _ hmTh]
  rw [lintegral_mul_const _ hmRho, lintegral_rho_cube_exp_neg_sq]
  have heven : ∀ θ, g (Real.cos (-θ)) * ENNReal.ofReal (Real.sin (-θ) ^ 2) =
      g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) := by
    intro θ; simp [Real.cos_neg, Real.sin_neg]
  rw [lintegral_even_Ioo_neg_pi_pi heven]

/-- Auxiliary radial kernel `weylK g a s = exp(-(a² + s)) * g (a / √(a² + s))` for Fubini separation. -/
private noncomputable def weylK (g : ℝ → ℝ≥0∞) (a s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a ^ 2 + s))) * g (a / Real.sqrt (a ^ 2 + s))

private lemma measurable_weylK_comp {α : Type*} [MeasurableSpace α] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => weylK g (u x) (v x)) := by
  unfold weylK
  have hsum : Measurable (fun x => u x ^ 2 + v x) := (hu.pow_const 2).add hv
  have h1 : Measurable (fun x => ENNReal.ofReal (Real.exp (-(u x ^ 2 + v x)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hsum.neg)
  have h2 : Measurable (fun x => g (u x / Real.sqrt (u x ^ 2 + v x))) :=
    hg.comp (hu.div (Real.continuous_sqrt.measurable.comp hsum))
  exact h1.mul h2

/-- **Core 3-Step Polar `lintegral` Identity for `su2Haar`:**
    For every measurable `g : ℝ → ℝ≥0∞`,
    `∫⁻ U, g (halfReTr U) ∂su2Haar = (2 / π) * ∫⁻ θ in (0, π), g (cos θ) * sin²(θ)`. -/
theorem lintegral_halfReTr_su2Haar {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ U, g (halfReTr U) ∂su2Haar =
      ENNReal.ofReal (2 / Real.pi) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) := by
  unfold su2Haar
  change ∫⁻ U, (g ∘ halfReTr) U ∂Measure.map projToSU2 gauss4 = _
  rw [lintegral_map (hg.comp measurable_halfReTr) measurable_projToSU2]
  dsimp only [Function.comp]
  have hae : (fun q : Fin 4 → ℝ => g (halfReTr (projToSU2 q))) =ᵐ[gauss4]
      (fun q => g (q 0 / Real.sqrt (sqNorm4 q))) := by
    filter_upwards [compl_mem_ae_iff.mpr gauss4_singleton_zero] with q hq
    have hqn : sqNorm4 q ≠ 0 := by rwa [ne_eq, sqNorm4_eq_zero_iff]
    rw [halfReTr_eq_coord0]
    simp [projToSU2, projToS3, hqn]
  rw [lintegral_congr_ae hae]
  have hm_g : Measurable (fun q : Fin 4 → ℝ => g (q 0 / Real.sqrt (sqNorm4 q))) :=
    hg.comp ((measurable_pi_apply 0).div (Real.continuous_sqrt.measurable.comp continuous_sqNorm4.measurable))
  rw [gauss4, lintegral_withDensity_eq_lintegral_mul _ measurable_gauss4Density hm_g]
  rw [← volume_preserving_fin4ToProd22.symm.lintegral_comp_emb fin4ToProd22.symm.measurableEmbedding]
  have hrew0 : ∀ p : (ℝ × ℝ) × (ℝ × ℝ),
      gauss4Density (fin4ToProd22.symm p) *
        g ((fin4ToProd22.symm p) 0 / Real.sqrt (sqNorm4 (fin4ToProd22.symm p))) =
      ENNReal.ofReal (1 / Real.pi ^ 2) * weylK g p.1.1 (p.1.2 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2)) := by
    rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩
    change ENNReal.ofReal (Real.exp (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) / Real.pi ^ 2) *
        g (a / Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) = _
    simp only [weylK]
    have hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a ^ 2 + (d ^ 2 + (b ^ 2 + c ^ 2)) := by ring
    rw [hsum, div_eq_inv_mul, ← one_div, ENNReal.ofReal_mul (by positivity), mul_assoc]
  dsimp only [Pi.mul_apply]
  rw [lintegral_congr hrew0]
  have hm0 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => weylK g p.1.1 (p.1.2 ^ 2 + (p.2.1 ^ 2 + p.2.2 ^ 2))) :=
    measurable_weylK_comp hg (measurable_fst.comp measurable_fst)
      (((measurable_snd.comp measurable_fst).pow_const 2).add
        (((measurable_fst.comp measurable_snd).pow_const 2).add
          ((measurable_snd.comp measurable_snd).pow_const 2)))
  rw [lintegral_const_mul _ hm0, Measure.volume_eq_prod, lintegral_prod _ hm0.aemeasurable]
  -- Step 1: polar on `(b, c)`
  have hstep1 : ∀ ad : ℝ × ℝ,
      ∫⁻ bc : ℝ × ℝ, weylK g ad.1 (ad.2 ^ 2 + (bc.1 ^ 2 + bc.2 ^ 2)) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal r₁ * weylK g ad.1 (ad.2 ^ 2 + r₁ ^ 2) := by
    intro ⟨a, d⟩
    exact lintegral_polar_radial (F := fun t => weylK g a (d ^ 2 + t))
      (measurable_weylK_comp hg measurable_const (measurable_const.add measurable_id))
  simp_rw [hstep1]
  have hm1_in : Measurable (fun p : (ℝ × ℝ) × ℝ => ENNReal.ofReal p.2 * weylK g p.1.1 (p.1.2 ^ 2 + p.2 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul
      (measurable_weylK_comp hg (measurable_fst.comp measurable_fst)
        (((measurable_snd.comp measurable_fst).pow_const 2).add (measurable_snd.pow_const 2)))
  have hm1 : Measurable (fun ad : ℝ × ℝ =>
      ∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal r₁ * weylK g ad.1 (ad.2 ^ 2 + r₁ ^ 2)) :=
    hm1_in.lintegral_prod_right'
  rw [lintegral_const_mul _ hm1, Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable]
  -- Step 2: fold `r₁` and polar on `(d, r₁)`
  have hstep2 : ∀ a : ℝ,
      ∫⁻ d : ℝ, ∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal r₁ * weylK g a (d ^ 2 + r₁ ^ 2) =
        ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal 4 * ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * weylK g a (R ^ 2)) := by
    intro a
    have hfold : ∀ d : ℝ,
        ∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal r₁ * weylK g a (d ^ 2 + r₁ ^ 2) =
          ENNReal.ofReal (1 / 2 : ℝ) *
            ∫⁻ r₁ : ℝ, ENNReal.ofReal |r₁| * weylK g a (d ^ 2 + r₁ ^ 2) := by
      intro d
      rw [lintegral_Ioi_eq_half_lintegral_abs]
      congr 1
      refine lintegral_congr (fun r₁ => by rw [sq_abs])
    simp_rw [hfold]
    have hm_dr : Measurable (fun dr : ℝ × ℝ => ENNReal.ofReal |dr.2| * weylK g a (dr.1 ^ 2 + dr.2 ^ 2)) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).mul
        (measurable_weylK_comp hg measurable_const
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))
    rw [lintegral_const_mul _ hm_dr.lintegral_prod_right',
      ← lintegral_prod _ hm_dr.aemeasurable, ← Measure.volume_eq_prod]
    congr 1
    exact lintegral_polar_abs_snd (F := weylK g a)
      (measurable_weylK_comp hg measurable_const measurable_id)
  simp_rw [hstep2]
  have hm2_in : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 ^ 2) * weylK g p.1 (p.2 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
      (measurable_weylK_comp hg measurable_fst (measurable_snd.pow_const 2))
  have hm2 : Measurable (fun a : ℝ => ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * weylK g a (R ^ 2)) :=
    hm2_in.lintegral_prod_right'
  rw [lintegral_const_mul _ (hm2.const_mul _), lintegral_const_mul _ hm2]
  -- Step 3: fold `R` and polar on `(a, R)`
  have hfold3 : ∀ a : ℝ,
      ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (R ^ 2) * weylK g a (R ^ 2) =
        ENNReal.ofReal (1 / 2 : ℝ) *
          ∫⁻ R : ℝ, ENNReal.ofReal (R ^ 2) * weylK g a (R ^ 2) := by
    intro a
    rw [lintegral_Ioi_eq_half_lintegral_abs]
    congr 1
    refine lintegral_congr (fun R => by rw [sq_abs])
  simp_rw [hfold3]
  rw [lintegral_const_mul _ hm2_in.lintegral_prod_right',
    ← lintegral_prod _ hm2_in.aemeasurable, ← Measure.volume_eq_prod]
  have hstep3 :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.2 ^ 2) * weylK g p.1 (p.2 ^ 2) =
        ENNReal.ofReal (1 / 2 : ℝ) *
          (2 * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)) :=
    lintegral_polar_weyl_step hg
  rw [hstep3]
  have hconst :
      ENNReal.ofReal (1 / Real.pi ^ 2) *
        (ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal 4 *
              (ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ) * 2))))) =
      ENNReal.ofReal (2 / Real.pi) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  calc
    ENNReal.ofReal (1 / Real.pi ^ 2) *
        (ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal 4 *
              (ENNReal.ofReal (1 / 2 : ℝ) *
                (ENNReal.ofReal (1 / 2 : ℝ) *
                  (2 * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2)))))))
      = (ENNReal.ofReal (1 / Real.pi ^ 2) *
          (ENNReal.ofReal (2 * Real.pi) *
            (ENNReal.ofReal (1 / 2 : ℝ) *
              (ENNReal.ofReal 4 *
                (ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ) * 2)))))) *
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) := by ring
    _ = ENNReal.ofReal (2 / Real.pi) *
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) := by
        rw [hconst]

/-- 1D change of variables `x = cos θ` on `(0, π)` in `lintegral`:
    `∫⁻ θ in (0, π), g (cos θ) * sin²(θ) = ∫⁻ x : ℝ, g x * √(1 - x²)`. -/
lemma lintegral_weyl_cos_eq_semicircle (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo (0 : ℝ) Real.pi, g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) =
      ∫⁻ x : ℝ, g x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) := by
  have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, hpi⟩, rfl⟩
      exact ⟨by simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi,
             by simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hpi.le h0⟩
    · rintro ⟨hm1, h1⟩
      refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos hm1.le h1.le⟩
      · exact Real.arccos_pos.mpr h1
      · exact Real.arccos_lt_pi.mpr hm1
  have hinj : InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt) hinj
    (fun x => g x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2)))
  rw [himg] at hcov
  have hpt : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal |-Real.sin θ| * (g (Real.cos θ) * ENNReal.ofReal (Real.sqrt (1 - Real.cos θ ^ 2))) =
        g (Real.cos θ) * ENNReal.ofReal (Real.sin θ ^ 2) := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [abs_neg, abs_of_pos hsin_pos, h1, Real.sqrt_sq hsin_pos.le]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.sin θ)), mul_assoc,
      ← ENNReal.ofReal_mul hsin_pos.le, sq]
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt] at hcov
  rw [← hcov]
  -- Outside `(-1, 1)`, `√(1 - x²) = 0`
  have hzero : ∫⁻ x in (Ioo (-1 : ℝ) 1)ᶜ, g x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) = 0 := by
    have hpt0 : ∀ x ∈ (Ioo (-1 : ℝ) 1)ᶜ, g x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2)) = 0 := by
      intro x hx
      have hle : 1 - x ^ 2 ≤ 0 := by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with h | h <;> nlinarith
      rw [Real.sqrt_eq_zero_of_nonpos hle, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo.compl hpt0, lintegral_zero]
  have huniv := lintegral_add_compl (μ := volume)
    (fun x => g x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2))) (A := Ioo (-1 : ℝ) 1) measurableSet_Ioo
  rw [hzero, add_zero] at huniv
  exact huniv

/-- **[A2] Exact Half-Trace Measure Pushforward Theorem:**
    The pushforward of the normalized SU(2) Haar probability measure `su2Haar` under
    `U ↦ (1/2) Re Tr(U)` equals the exact Weyl semicircle measure `(2/π) √(1 - x²) dx` on `[-1, 1]`. -/
theorem map_halfReTr_su2Haar :
    Measure.map halfReTr su2Haar = weylSemicircleMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_halfReTr hs, weylSemicircleMeasure, withDensity_apply _ hs]
  have h1 : su2Haar (halfReTr ⁻¹' s) =
      ∫⁻ U, s.indicator (fun _ => (1 : ℝ≥0∞)) (halfReTr U) ∂su2Haar := by
    have hpre : (fun U => s.indicator (fun _ => (1 : ℝ≥0∞)) (halfReTr U)) =
        (halfReTr ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext U; by_cases h : halfReTr U ∈ s <;> simp [h]
    rw [hpre, lintegral_indicator (measurable_halfReTr hs), setLIntegral_const, one_mul]
  rw [h1, lintegral_halfReTr_su2Haar (measurable_const.indicator hs), lintegral_weyl_cos_eq_semicircle]
  have hm_ind : Measurable (fun x : ℝ => s.indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2))) :=
    (measurable_const.indicator hs).mul (by fun_prop)
  rw [← lintegral_const_mul _ hm_ind]
  have hind : (fun x : ℝ => ENNReal.ofReal (2 / Real.pi) *
        (s.indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (Real.sqrt (1 - x ^ 2)))) =
      s.indicator (fun x => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))) := by
    funext x
    by_cases hx : x ∈ s
    · simp [hx, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    · simp [hx]
  rw [hind, lintegral_indicator hs]

/-- **[A2] Weyl Integration Formula (Semicircle Form):**
    For every continuous observable `f : ℝ → ℝ`,
    `∫ U, f (halfReTr U) ∂su2Haar = (2 / π) * ∫ x in (-1)..1, f x * √(1 - x²)`. -/
theorem su2Haar_integral_halfReTr_eq_semicircle {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U, f (halfReTr U) ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) := by
  have hmap : ∫ U, f (halfReTr U) ∂su2Haar = ∫ x, f x ∂weylSemicircleMeasure := by
    rw [← map_halfReTr_su2Haar, integral_map measurable_halfReTr.aemeasurable hf.aestronglyMeasurable]
  rw [hmap, weylSemicircleMeasure]
  have hdens_m : Measurable (fun x : ℝ => ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))) := by fun_prop
  have hdens_nn : ∀ x : ℝ, 0 ≤ (2 / Real.pi) * Real.sqrt (1 - x ^ 2) := fun x =>
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rw [integral_withDensity_eq_integral_toReal_smul hdens_m (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpt : ∀ x : ℝ, (ENNReal.ofReal ((2 / Real.pi) * Real.sqrt (1 - x ^ 2))).toReal • f x =
      (2 / Real.pi) * (f x * Real.sqrt (1 - x ^ 2)) := by
    intro x
    rw [ENNReal.toReal_ofReal (hdens_nn x), smul_eq_mul]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsupp : ∀ x ∉ Ioc (-1 : ℝ) 1, f x * Real.sqrt (1 - x ^ 2) = 0 := by
    intro x hx
    have hle : 1 - x ^ 2 ≤ 0 := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h <;> nlinarith
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm

/-- **[A2] Weyl Integration Formula (`su2WeylAvg` Form):**
    For every continuous observable `f : ℝ → ℝ`,
    `∫ U, f (halfReTr U) ∂su2Haar = su2WeylAvg (fun θ => f (Real.cos θ))`. -/
theorem su2Haar_integral_halfReTr_eq_su2WeylAvg {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U, f (halfReTr U) ∂su2Haar = su2WeylAvg (fun θ => f (Real.cos θ)) := by
  rw [su2Haar_integral_halfReTr_eq_semicircle hf, su2WeylAvg]
  congr 1
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := fun x => f x * Real.sqrt (1 - x ^ 2))
    (a := (0 : ℝ)) (b := Real.pi)
    (fun θ _ => Real.hasDerivAt_cos θ)
    Real.continuous_sin.neg.continuousOn
    (hf.mul (by fun_prop)).continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hcomp
  have hpt : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      ((fun x => f x * Real.sqrt (1 - x ^ 2)) ∘ Real.cos) θ * (-Real.sin θ) =
        -(f (Real.cos θ) * Real.sin θ ^ 2) := by
    intro θ hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, h1, Real.sqrt_sq hsin_nn]
    ring
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, ((fun x => f x * Real.sqrt (1 - x ^ 2)) ∘ Real.cos) θ * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun θ hθ => ?_)
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact hpt θ hθ
  linarith

/-- **[A2] Exact Moment Correspondence with `s3Moment 0 n`:**
    For every `n : ℕ`, the `n`-th continuous SU(2) Haar half-trace moment equals `(2 / π) * s3Moment 0 n`. -/
theorem su2Haar_integral_halfReTr_pow (n : ℕ) :
    ∫ U, (halfReTr U) ^ n ∂su2Haar = (2 / Real.pi) * s3Moment 0 n := by
  rw [su2Haar_integral_halfReTr_eq_semicircle (continuous_pow n)]
  congr 1
  simp [s3Moment, s3Weight]

/-- Exact 0-th moment normalization: `(2 / π) * s3Moment 0 0 = 1`. -/
theorem two_div_pi_mul_s3Moment_zero :
    (2 / Real.pi) * s3Moment 0 0 = 1 := by
  have h := su2Haar_integral_halfReTr_pow 0
  simp only [pow_zero, integral_const, probReal_univ, one_smul] at h
  exact h.symm

-- ============================================================================
-- Section 5: Tilted Single-Link Wilson Conditional Measure `dμ_{β,r,V}`
-- ============================================================================

/-- Unnormalized single-link Wilson Boltzmann weight `exp(β * r * (1/2) Re Tr(U * V⁻¹))`
    for staple sum `W = r · V` (`r > 0`, `V ∈ SU2Mat`). -/
noncomputable def su2WilsonWeight (β r : ℝ) (V U : SU2Mat) : ℝ :=
  Real.exp ((β * r) * halfReTr (U * V⁻¹))

/-- Single-link Wilson partition function `Z(β, r, V) = ∫_{SU(2)} exp(β r · halfReTr(U V⁻¹)) dH(U)`. -/
noncomputable def su2WilsonPartition (β r : ℝ) (V : SU2Mat) : ℝ :=
  ∫ U, su2WilsonWeight β r V U ∂su2Haar

/-- By right-invariance of `su2Haar`, the tilted partition function is independent of `V`
    and equals `(2 / π) * s3Moment (β * r) 0`. -/
theorem su2WilsonPartition_eq (β r : ℝ) (V : SU2Mat) :
    su2WilsonPartition β r V = (2 / Real.pi) * s3Moment (β * r) 0 := by
  unfold su2WilsonPartition su2WilsonWeight
  have hinv : ∫ U, Real.exp ((β * r) * halfReTr (U * V⁻¹)) ∂su2Haar =
      ∫ U, Real.exp ((β * r) * halfReTr U) ∂su2Haar :=
    integral_mul_right_eq_self (fun U => Real.exp ((β * r) * halfReTr U)) V⁻¹
  have hcont : Continuous (fun x : ℝ => Real.exp ((β * r) * x)) := by fun_prop
  rw [hinv, su2Haar_integral_halfReTr_eq_semicircle hcont]
  congr 1
  simp [s3Moment, s3Weight]

theorem su2WilsonPartition_pos (β r : ℝ) (V : SU2Mat) :
    0 < su2WilsonPartition β r V := by
  rw [su2WilsonPartition_eq]
  exact mul_pos (by positivity) (s3Moment_zero_pos (β * r))

/-- **[A2] Normalized Tilted Single-Link Wilson Conditional Probability Measure on `SU(2)`:**
    `dμ_{β,r,V}(U) = Z(β,r,V)⁻¹ * exp(β r · (1/2) Re Tr(U V⁻¹)) dH(U)`. -/
noncomputable def su2WilsonCondMeasure (β r : ℝ) (V : SU2Mat) : Measure SU2Mat :=
  (ENNReal.ofReal (su2WilsonPartition β r V))⁻¹ •
    su2Haar.withDensity (fun U => ENNReal.ofReal (su2WilsonWeight β r V U))

/-- The tilted single-link Wilson conditional measure `su2WilsonCondMeasure β r V`
    is a probability measure on `SU2Mat`. -/
instance isProbabilityMeasure_su2WilsonCondMeasure (β r : ℝ) (V : SU2Mat) :
    IsProbabilityMeasure (su2WilsonCondMeasure β r V) := by
  constructor
  rw [su2WilsonCondMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcont : Continuous (su2WilsonWeight β r V) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_halfReTr.comp (continuous_mul_const V⁻¹)))
  have hint : Integrable (su2WilsonWeight β r V) su2Haar := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun U => (Real.exp_pos _).le))]
  have hpos := su2WilsonPartition_pos β r V
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- **[A2] Exact Tilted Conditional Pushforward Theorem:**
    Under `U ↦ (1/2) Re Tr(U V⁻¹)`, the tilted single-link Wilson conditional measure
    `su2WilsonCondMeasure β r V` pushes forward to the exact `S³` tilted density
    `s3Weight (β * r) x / s3Moment (β * r) 0` on `[-1, 1]`. -/
theorem map_halfReTr_su2WilsonCondMeasure (β r : ℝ) (V : SU2Mat) :
    Measure.map (fun U : SU2Mat => halfReTr (U * V⁻¹)) (su2WilsonCondMeasure β r V) =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0)) := by
  have hm_rot : Measurable (fun U : SU2Mat => halfReTr (U * V⁻¹)) :=
    measurable_halfReTr.comp (continuous_mul_const V⁻¹).measurable
  have hmap_haar : Measure.map (fun U : SU2Mat => halfReTr (U * V⁻¹)) su2Haar = weylSemicircleMeasure := by
    have hcomp : (fun U : SU2Mat => halfReTr (U * V⁻¹)) = halfReTr ∘ (· * V⁻¹) := rfl
    rw [hcomp, ← Measure.map_map measurable_halfReTr (continuous_mul_const V⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self V⁻¹, map_halfReTr_su2Haar]
  ext s hs
  rw [Measure.map_apply hm_rot hs, su2WilsonCondMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (hm_rot hs), withDensity_apply _ hs]
  have hpull : ∫⁻ U in (fun U => halfReTr (U * V⁻¹)) ⁻¹' s, ENNReal.ofReal (su2WilsonWeight β r V U) ∂su2Haar =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp ((β * r) * x)) ∂weylSemicircleMeasure := by
    rw [← hmap_haar, setLIntegral_map hs (by fun_prop) hm_rot]
    rfl
  rw [hpull, weylSemicircleMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
    (by fun_prop) (by fun_prop) hs]
  have hm_prod : Measurable (fun x : ℝ =>
      ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) * ENNReal.ofReal (Real.exp ((β * r) * x))) := by
    fun_prop
  change (ENNReal.ofReal (su2WilsonPartition β r V))⁻¹ *
      ∫⁻ x in s, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.exp ((β * r) * x)) = _
  rw [← lintegral_const_mul _ hm_prod]
  refine setLIntegral_congr_fun hs (fun x _ => ?_)
  rw [su2WilsonPartition_eq]
  have hpi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  have hm0_pos : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos hpi_pos hm0_pos),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold s3Weight
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm0_ne : s3Moment (β * r) 0 ≠ 0 := hm0_pos.ne'
  field_simp [hpi_ne, hm0_ne]

/-- Expectation of any continuous class observable `f(halfReTr(U V⁻¹))` under `su2WilsonCondMeasure β r V`. -/
theorem integral_su2WilsonCondMeasure_halfReTr (β r : ℝ) (V : SU2Mat) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U, f (halfReTr (U * V⁻¹)) ∂(su2WilsonCondMeasure β r V) =
      (∫ x in (-1 : ℝ)..1, f x * s3Weight (β * r) x) / s3Moment (β * r) 0 := by
  have hm_rot : Measurable (fun U : SU2Mat => halfReTr (U * V⁻¹)) :=
    measurable_halfReTr.comp (continuous_mul_const V⁻¹).measurable
  rw [← integral_map hm_rot.aemeasurable hf.aestronglyMeasurable,
    map_halfReTr_su2WilsonCondMeasure]
  have hm0_pos : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
  have hdens_m : Measurable (fun x : ℝ => ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0)) :=
    ENNReal.measurable_ofReal.comp ((s3Weight_continuous (β * r)).div_const _).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hdens_m
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hpt : ∀ x : ℝ, (ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0)).toReal • f x =
      (s3Moment (β * r) 0)⁻¹ * (f x * s3Weight (β * r) x) := by
    intro x
    rw [ENNReal.toReal_ofReal (div_nonneg (s3Weight_nonneg _ _) hm0_pos.le), smul_eq_mul]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, div_eq_inv_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsupp : ∀ x ∉ Ioc (-1 : ℝ) 1, f x * s3Weight (β * r) x = 0 := by
    intro x hx
    have hle : 1 - x ^ 2 ≤ 0 := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h <;> nlinarith
    simp [s3Weight, Real.sqrt_eq_zero_of_nonpos hle]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm

-- ============================================================================
-- Section 6: End-to-End Physical Payoff — SU(2) Haar Defect Probability Bounds
-- ============================================================================

/-- Single-link defect event `{ U ∈ SU(2) : (1/2) Re Tr(U V⁻¹) ≤ τ }` relative to staple direction `V`. -/
def su2DefectEvent (V : SU2Mat) (τ : ℝ) : Set SU2Mat :=
  { U : SU2Mat | halfReTr (U * V⁻¹) ≤ τ }

/-- Exact identification of the SU(2) Haar conditional defect probability with the
    continuous `S³` defect ratio `s3DefectMass (β * r) τ / s3Moment (β * r) 0`. -/
theorem su2WilsonCondMeasure_defectEvent_eq (β r : ℝ) (V : SU2Mat) {τ : ℝ}
    (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (su2WilsonCondMeasure β r V (su2DefectEvent V τ)).toReal =
      s3DefectMass (β * r) τ / s3Moment (β * r) 0 := by
  have hm_rot : Measurable (fun U : SU2Mat => halfReTr (U * V⁻¹)) :=
    measurable_halfReTr.comp (continuous_mul_const V⁻¹).measurable
  have hpre : su2DefectEvent V τ = (fun U : SU2Mat => halfReTr (U * V⁻¹)) ⁻¹' Iic τ := rfl
  have hmeas : su2WilsonCondMeasure β r V (su2DefectEvent V τ) =
      ∫⁻ x in Iic τ, ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0) := by
    rw [hpre, ← Measure.map_apply hm_rot measurableSet_Iic,
      map_halfReTr_su2WilsonCondMeasure, withDensity_apply _ measurableSet_Iic]
  rw [hmeas]
  have hm0_pos : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
  -- Restrict `Iic τ` to `Ioc (-1) τ` since `s3Weight = 0` on `Iic (-1)`
  have hsplit : ∫⁻ x in Iic τ, ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0) =
      ∫⁻ x in Ioc (-1 : ℝ) τ, ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0) := by
    have hunion : Iic τ = Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) τ := by
      ext x
      simp only [mem_Iic, mem_union, mem_Ioc]
      constructor
      · intro hx; by_cases h : x ≤ -1
        · exact Or.inl h
        · exact Or.inr ⟨lt_of_not_ge h, hx⟩
      · rintro (h | ⟨_, h⟩)
        · exact le_trans h hτ.1
        · exact h
    have hdisj : Disjoint (Iic (-1 : ℝ)) (Ioc (-1 : ℝ) τ) :=
      Set.disjoint_left.mpr (fun x h1 h2 => not_lt_of_ge h1 h2.1)
    have hzero : ∫⁻ x in Iic (-1 : ℝ), ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iic (fun x hx => ?_)
      have hle : 1 - x ^ 2 ≤ 0 := by nlinarith [show x ≤ -1 from hx]
      simp [s3Weight, Real.sqrt_eq_zero_of_nonpos hle]
    rw [hunion, lintegral_union measurableSet_Ioc hdisj, hzero, zero_add]
  rw [hsplit]
  have hint : IntegrableOn (fun x => s3Weight (β * r) x / s3Moment (β * r) 0) (Ioc (-1 : ℝ) τ) volume :=
    ((s3Weight_continuous (β * r)).div_const _).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x _ => div_nonneg (s3Weight_nonneg _ _) hm0_pos.le)]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
    div_nonneg (s3Weight_nonneg _ _) hm0_pos.le)]
  rw [← intervalIntegral.integral_of_le hτ.1, intervalIntegral.integral_div]
  rfl

/-- **Headline End-to-End Physical Theorem 1 (`su2_wilson_cond_z6_deg6_defect_prob_bound`):**
    UNCONDITIONAL continuous `SU(2)` Haar-measure conditional defect probability bound at
    `β * r = 6`, `τ = 0`, for ANY staple direction `V ∈ SU2Mat`:
      `μ_{β,r,V}({ U ∈ SU(2) : (1/2) Re Tr(U V⁻¹) ≤ 0 }) ≤ 549286767 / 24795520000` (`≈ 2.2153%`). -/
theorem su2_wilson_cond_z6_deg6_defect_prob_bound (β r : ℝ) (V : SU2Mat) (hz : β * r = 6) :
    (su2WilsonCondMeasure β r V (su2DefectEvent V 0)).toReal ≤ (549286767 : ℝ) / 24795520000 := by
  rw [su2WilsonCondMeasure_defectEvent_eq β r V ⟨by norm_num, by norm_num⟩, hz]
  exact s3_z6_deg6_continuous_defect_prob_bound

/-- **Headline End-to-End Physical Theorem 2 (`su2_wilson_cond_z8_deg6_defect_prob_bound`):**
    UNCONDITIONAL continuous `SU(2)` Haar-measure conditional defect probability bound at
    `β * r = 8`, `τ = 1/4`, for ANY staple direction `V ∈ SU2Mat`:
      `μ_{β,r,V}({ U ∈ SU(2) : (1/2) Re Tr(U V⁻¹) ≤ 1/4 }) ≤ 170993971 / 6085120000` (`≈ 2.8100%`). -/
theorem su2_wilson_cond_z8_deg6_defect_prob_bound (β r : ℝ) (V : SU2Mat) (hz : β * r = 8) :
    (su2WilsonCondMeasure β r V (su2DefectEvent V (1 / 4))).toReal ≤ (170993971 : ℝ) / 6085120000 := by
  rw [su2WilsonCondMeasure_defectEvent_eq β r V ⟨by norm_num, by norm_num⟩, hz]
  exact s3_z8_deg6_continuous_defect_prob_bound

end MathIR.YM.SU2HaarWeylPushforward

/-! ## Axiom Audits -/

#print axioms MathIR.YM.SU2HaarWeylPushforward.su2ToS3Homeomorph
#print axioms MathIR.YM.SU2HaarWeylPushforward.isProbabilityMeasure_su2Haar
#print axioms MathIR.YM.SU2HaarWeylPushforward.isMulLeftInvariant_su2Haar
#print axioms MathIR.YM.SU2HaarWeylPushforward.isMulRightInvariant_su2Haar
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2Haar_unique
#print axioms MathIR.YM.SU2HaarWeylPushforward.map_halfReTr_su2Haar
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2Haar_integral_halfReTr_eq_semicircle
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2Haar_integral_halfReTr_eq_su2WeylAvg
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2Haar_integral_halfReTr_pow
#print axioms MathIR.YM.SU2HaarWeylPushforward.map_halfReTr_su2WilsonCondMeasure
#print axioms MathIR.YM.SU2HaarWeylPushforward.integral_su2WilsonCondMeasure_halfReTr
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2WilsonCondMeasure_defectEvent_eq
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2_wilson_cond_z6_deg6_defect_prob_bound
#print axioms MathIR.YM.SU2HaarWeylPushforward.su2_wilson_cond_z8_deg6_defect_prob_bound
