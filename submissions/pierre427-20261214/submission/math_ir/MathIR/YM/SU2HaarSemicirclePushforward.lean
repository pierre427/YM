/-
  MathIR/YM/SU2HaarSemicirclePushforward.lean
  -------------------------------------------
  Exact 3D-to-1D `SU(2) ≅ S³` Haar Pushforward onto the Wigner Semicircle
  `(2/π) √(1 - x²) dx` and End-to-End 4D Torus Wilson Single-Link Conditional
  Haar Defect Bounds (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`,
  zero warnings, standard axioms only).

  Constructive Yang–Mills Priority A (Category C):
  Unifies the concrete Hamilton-quaternion `SU(2)` and 4D hypercubic torus
  Wilson lattice gauge measure (`MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS`)
  with the 4D-Gaussian radial-projection Haar measure and exact semicircle
  pushforward (`MathIR.YM.SU2HaarWeylPushforwardBridge`) and continuous `S³`
  degree-6 SOS bounds (`MathIR.YM.ContinuousS3IntegralBridge`), closing the
  exact 3D-to-1D Haar gap left open in `PhysicalWilsonMeasureAndDeg6SOS`:

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Topological Group & Borel Structure on Hamilton `SU(2) ≅ S³`:**
     - Equips `HQuat` and `SU2` (reused from `PhysicalWilsonMeasureAndDeg6SOS`)
       with `Group`, `TopologicalSpace`, `T2Space`, `SecondCountableTopology`,
       `CompactSpace`, `IsTopologicalGroup`, and `BorelSpace`.
     - Constructs the explicit homeomorphism and group isomorphism
       `su2EquivSU2Mat : SU2 ≃ₜ SU2Mat` (`su2EquivSU2Mat_mul`, `su2EquivSU2Mat_inv`,
       `halfReTr_su2EquivSU2Mat : halfReTr (su2EquivSU2Mat U) = U.val.q0`).
  2. **4D-Gaussian Radial-Projection Haar Measure `su2Haar` on `SU2`:**
     - Constructs the 4D standard Gaussian probability measure `γ₄` on
       `ℝ × (Fin 3 → ℝ)` (from `SU2HaarWeylPushforward.gauss4` via
       `MeasurableEquiv.piFinSuccAbove`), the radial projection
       `projS3 : (ℝ × (Fin 3 → ℝ)) → SU2`, and `su2Haar := Measure.map projS3 γ₄`.
     - Proves `IsProbabilityMeasure su2Haar`, `su2Haar.IsMulLeftInvariant`,
       `su2Haar.IsMulRightInvariant`, and uniqueness `su2Haar_unique`.
  3. **Exact Wigner Semicircle Pushforward on `SU2`:**
     - `map_halfReTr_su2Haar_eq_semicircle`:
       `Measure.map (fun U : SU2 => U.val.q0) su2Haar = weylSemicircleMeasure`
       with density `(2 / π) √(1 - x²) · 1_{[-1, 1]}(x) dx`.
     - `su2Haar_integral_halfReTr_eq_semicircle`:
       for every continuous `f : ℝ → ℝ`,
       `∫ U, f U.val.q0 ∂su2Haar = (2 / π) * ∫ x in (-1)..1, f x * √(1 - x²)`.
     - `su2Haar_integral_halfReTr_pow`:
       `∫ U, (U.val.q0) ^ n ∂su2Haar = (2 / π) * s3Moment 0 n`.
  4. **End-to-End Physical Payoff on Actual `SU(2)` Haar & 4D Torus Wilson Measure:**
     - `su2Haar_tilted_expect_eq_s3`: for all `β, r : ℝ`, `V : SU2`, and continuous
       `f : ℝ → ℝ`, the tilted `SU(2)` Haar expectation equals
       `(∫ x in (-1)..1, f x * s3Weight (β * r) x) / s3Moment (β * r) 0`.
     - `su2CondMeasure β r V`: normalized tilted single-link conditional probability
       measure on `SU2`, with exact defect probability
       `(su2CondMeasure β r V (su2DefectSet V τ)).toReal = s3DefectMass (β * r) τ / s3Moment (β * r) 0`.
     - Uniform-in-field (`≥ 6` and `≥ 8`) actual `SU(2)` Haar defect bounds:
       * `su2Haar_wilson_cond_z6_deg6_defect_bound` (`≤ 549286767 / 24795520000 < 23 / 1000` for `β * r ≥ 6`),
       * `su2Haar_wilson_cond_z8_deg6_defect_bound` (`≤ 27319 / 3570368 < 8 / 1000` for `β * r ≥ 8`),
       * `su2Haar_wilson_cond_z8_deg6_defect_bound_quarter` (`≤ 170993971 / 6085120000 < 29 / 1000` for `β * r ≥ 8`, `τ = 1/4`).
     - Actual 4D periodic torus (`torus4D L hL`, `L ≥ 3`) Wilson Boltzmann single-link
       conditional expectation and defect bounds integrated directly against `su2Haar`:
       * `torus4D_su2Haar_cond_expect_eq_s3`,
       * `torus4D_su2Haar_cond_defect_bound_z6` (`< 23 / 1000`, uniform in `L ≥ 3`, `ℓ`, `U`, `β` with `β ‖H_ℓ‖ ≥ 6`),
       * `torus4D_su2Haar_cond_defect_bound_z8` (`< 8 / 1000`, uniform in `L ≥ 3`, `ℓ`, `U`, `β` with `β ‖H_ℓ‖ ≥ 8`).

  `what_it_does_not_establish`:
  - Establishes the exact single-link 3D-to-1D `SU(2) ≅ S³` Haar pushforward onto
    the Wigner semicircle and lifts the uniform degree-6 SOS defect bounds directly
    to the actual 4D torus Wilson Boltzmann single-link conditional integral.
  - Does NOT bound the multi-link joint staple distribution `P_{β,Λ}(‖H_ℓ‖ ≥ h)`
    or prove uniform-in-volume 4D Dobrushin/Poincaré contraction or the continuum
    Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS
import MathIR.YM.SU2HaarWeylPushforwardBridge

set_option maxHeartbeats 600000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.PhysicalWilsonMeasureAndDeg6SOS
open MathIR.YM.SU2HaarWeylPushforward

namespace MathIR.YM.SU2HaarSemicirclePushforward

-- ============================================================================
-- Section 1: Topological Group & Borel Structure on Hamilton `SU2 ≅ S³`
-- ============================================================================

/-- `SU2` (unit Hamilton quaternions from `PhysicalWilsonMeasureAndDeg6SOS`) is a `Group`. -/
instance instGroupSU2 : Group SU2 where
  mul := (· * ·)
  mul_assoc := SU2.mul_assoc
  one := 1
  one_mul := SU2.one_mul
  mul_one := SU2.mul_one
  inv := Inv.inv
  inv_mul_cancel := SU2.inv_mul_cancel

/-- Coordinate embedding `HQuat → (Fin 4 → ℝ)`. -/
def hquatToFin4 (q : HQuat) : Fin 4 → ℝ :=
  ![q.q0, q.q1, q.q2, q.q3]

/-- Inverse coordinate map `(Fin 4 → ℝ) → HQuat`. -/
def fin4ToHQuat (v : Fin 4 → ℝ) : HQuat :=
  ⟨v 0, v 1, v 2, v 3⟩

lemma hquatToFin4_fin4ToHQuat (v : Fin 4 → ℝ) : hquatToFin4 (fin4ToHQuat v) = v := by
  funext i
  fin_cases i <;> rfl

lemma fin4ToHQuat_hquatToFin4 (q : HQuat) : fin4ToHQuat (hquatToFin4 q) = q := by
  cases q; rfl

lemma sqNorm4_hquatToFin4 (q : HQuat) : sqNorm4 (hquatToFin4 q) = q.normSq := by
  simp [sqNorm4, hquatToFin4, HQuat.normSq, HQuat.dot]; ring

lemma normSq_fin4ToHQuat (v : Fin 4 → ℝ) : (fin4ToHQuat v).normSq = sqNorm4 v := by
  simp [sqNorm4, fin4ToHQuat, HQuat.normSq, HQuat.dot]; ring

/-- Euclidean topology on `HQuat` induced by `hquatToFin4 : HQuat → (Fin 4 → ℝ)`. -/
instance instTopologicalSpaceHQuat : TopologicalSpace HQuat :=
  TopologicalSpace.induced hquatToFin4 inferInstance

/-- Subtype topology on `SU2` induced by `SU2.val : SU2 → HQuat`. -/
instance instTopologicalSpaceSU2 : TopologicalSpace SU2 :=
  TopologicalSpace.induced SU2.val inferInstance

/-- Borel σ-algebra on `SU2`. -/
noncomputable instance instMeasurableSpaceSU2 : MeasurableSpace SU2 := borel SU2

instance instBorelSpaceSU2 : BorelSpace SU2 := ⟨rfl⟩

lemma isInducing_hquatToFin4 : Topology.IsInducing hquatToFin4 := ⟨rfl⟩

lemma isInducing_su2_val : Topology.IsInducing SU2.val := ⟨rfl⟩

lemma continuous_su2_val : Continuous SU2.val := isInducing_su2_val.continuous

lemma continuous_su2_coord (i : Fin 4) : Continuous (fun U : SU2 => hquatToFin4 U.val i) :=
  (continuous_apply i).comp (isInducing_hquatToFin4.continuous.comp continuous_su2_val)

lemma continuous_su2_q0 : Continuous (fun U : SU2 => U.val.q0) := by
  simpa [hquatToFin4] using continuous_su2_coord 0

lemma measurable_su2_q0 : Measurable (fun U : SU2 => U.val.q0) :=
  continuous_su2_q0.measurable

/-- Explicit map `SU2 → S3` sending a unit Hamilton quaternion to `S³ ⊂ ℝ⁴`. -/
def su2ToS3Map (U : SU2) : S3 :=
  ⟨hquatToFin4 U.val, by rw [sqNorm4_hquatToFin4, U.unit]⟩

/-- Explicit inverse map `S3 → SU2`. -/
def s3ToSU2Map (q : S3) : SU2 :=
  ⟨fin4ToHQuat q.1, by rw [normSq_fin4ToHQuat, q.2]⟩

/-- Homeomorphism `SU2 ≃ₜ S3`. -/
noncomputable def su2EquivS3 : SU2 ≃ₜ S3 where
  toFun := su2ToS3Map
  invFun := s3ToSU2Map
  left_inv U := by
    apply SU2.ext
    exact fin4ToHQuat_hquatToFin4 U.val
  right_inv q := by
    apply Subtype.ext
    exact hquatToFin4_fin4ToHQuat q.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact isInducing_hquatToFin4.continuous.comp continuous_su2_val
  continuous_invFun := by
    rw [isInducing_su2_val.continuous_iff, isInducing_hquatToFin4.continuous_iff]
    change Continuous (fun q : S3 => hquatToFin4 (fin4ToHQuat q.1))
    simp_rw [hquatToFin4_fin4ToHQuat]
    exact continuous_subtype_val

/-- **Canonical Homeomorphism & Group Isomorphism `SU2 ≃ₜ SU2Mat`:**
    Identifies unit Hamilton quaternions `SU2` (`PhysicalWilsonMeasureAndDeg6SOS`)
    with `2 × 2` special unitary matrices `SU2Mat` (`SU2HaarWeylPushforwardBridge`). -/
noncomputable def su2EquivSU2Mat : SU2 ≃ₜ SU2Mat :=
  su2EquivS3.trans su2ToS3Homeomorph.symm

lemma su2EquivSU2Mat_q0 (U : SU2) :
    halfReTr (su2EquivSU2Mat U) = U.val.q0 := by
  rw [halfReTr_eq_coord0]
  simp [su2EquivSU2Mat, su2EquivS3, su2ToS3Map, hquatToFin4]

lemma su2EquivSU2Mat_mul (A B : SU2) :
    su2EquivSU2Mat (A * B) = su2EquivSU2Mat A * su2EquivSU2Mat B := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have hL : (su2ToS3Homeomorph (su2EquivSU2Mat (A * B))).1 = hquatToFin4 (A * B).val := by
    simp [su2EquivSU2Mat, su2EquivS3, su2ToS3Map]
  have hR : (su2ToS3Homeomorph (su2EquivSU2Mat A * su2EquivSU2Mat B)).1 =
      (quatLeftMat (su2EquivSU2Mat A)).mulVec (hquatToFin4 B.val) := by
    change (su2ToS3 (su2EquivSU2Mat A * su2EquivSU2Mat B)).1 = _
    rw [su2ToS3_mul_left]
    congr 1
  have hA : (su2ToS3 (su2EquivSU2Mat A)).1 = hquatToFin4 A.val := by
    change (su2ToS3Homeomorph (su2EquivSU2Mat A)).1 = _
    simp [su2EquivSU2Mat, su2EquivS3, su2ToS3Map]
  have hmul : (A * B).val = A.val * B.val := rfl
  rw [hL, hR, hmul]
  funext i
  fin_cases i <;>
    (simp [quatLeftMat, hA, hquatToFin4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)

lemma su2EquivSU2Mat_one : su2EquivSU2Mat (1 : SU2) = 1 := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have h1 : (1 : SU2).val = (1 : HQuat) := rfl
  have hL : (su2ToS3Homeomorph (su2EquivSU2Mat (1 : SU2))).1 = ![1, 0, 0, 0] := by
    simp [su2EquivSU2Mat, su2EquivS3, su2ToS3Map, hquatToFin4, h1]
  have hM1 : (1 : SU2Mat).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hL]
  funext i
  fin_cases i <;>
    simp [su2ToS3Homeomorph, su2ToS3, hM1]

lemma su2EquivSU2Mat_inv (A : SU2) :
    su2EquivSU2Mat A⁻¹ = (su2EquivSU2Mat A)⁻¹ := by
  apply mul_left_cancel (a := su2EquivSU2Mat A)
  rw [← su2EquivSU2Mat_mul, mul_inv_cancel, su2EquivSU2Mat_one, mul_inv_cancel]

lemma su2EquivSU2Mat_symm_mul (A B : SU2Mat) :
    su2EquivSU2Mat.symm (A * B) = su2EquivSU2Mat.symm A * su2EquivSU2Mat.symm B := by
  apply su2EquivSU2Mat.injective
  rw [su2EquivSU2Mat_mul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]

instance instT2SpaceSU2 : T2Space SU2 :=
  su2EquivSU2Mat.isEmbedding.t2Space

instance instCompactSpaceSU2 : CompactSpace SU2 :=
  su2EquivSU2Mat.symm.compactSpace

instance instSecondCountableTopologySU2 : SecondCountableTopology SU2 :=
  su2EquivSU2Mat.isEmbedding.secondCountableTopology

instance instIsTopologicalGroupSU2 : IsTopologicalGroup SU2 where
  continuous_mul := by
    have hfun : (fun p : SU2 × SU2 => p.1 * p.2) =
        fun p => su2EquivSU2Mat.symm (su2EquivSU2Mat p.1 * su2EquivSU2Mat p.2) := by
      funext p
      rw [← su2EquivSU2Mat_mul, Homeomorph.symm_apply_apply]
    rw [hfun]
    exact su2EquivSU2Mat.symm.continuous.comp
      ((su2EquivSU2Mat.continuous.comp continuous_fst).mul
        (su2EquivSU2Mat.continuous.comp continuous_snd))
  continuous_inv := by
    have hfun : (fun A : SU2 => A⁻¹) =
        fun A => su2EquivSU2Mat.symm (su2EquivSU2Mat A)⁻¹ := by
      funext A
      rw [← su2EquivSU2Mat_inv, Homeomorph.symm_apply_apply]
    rw [hfun]
    exact su2EquivSU2Mat.symm.continuous.comp
      (continuous_inv.comp su2EquivSU2Mat.continuous)

-- ============================================================================
-- Section 2: 4D Gaussian Measure `γ₄`, Radial Projection `projS3`, & `su2Haar`
-- ============================================================================

/-- Measurable equivalence splitting `ℝ⁴` (`Fin 4 → ℝ`) into `ℝ × (Fin 3 → ℝ)` as `(x₀, v)`. -/
def split4Equiv : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

/-- 4D standard Gaussian probability measure `γ₄` on `ℝ × (Fin 3 → ℝ)`,
    obtained from `SU2HaarWeylPushforward.gauss4` via `(q₀, (q₁, q₂, q₃))`. -/
noncomputable def γ₄ : Measure (ℝ × (Fin 3 → ℝ)) :=
  Measure.map split4Equiv gauss4

instance isProbabilityMeasure_γ₄ : IsProbabilityMeasure γ₄ :=
  Measure.isProbabilityMeasure_map split4Equiv.measurable.aemeasurable

/-- Radial projection `projS3 : (ℝ × (Fin 3 → ℝ)) → SU2` sending `(x₀, v) ≠ 0` to
    `(x₀, v) / √(x₀² + ‖v‖²) ∈ S³ ≅ SU(2)` and `0 ↦ 1`. -/
noncomputable def projS3 (p : ℝ × (Fin 3 → ℝ)) : SU2 :=
  s3ToSU2Map (projToS3 (split4Equiv.symm p))

lemma measurable_projS3 : Measurable projS3 :=
  su2EquivS3.symm.continuous.measurable.comp
    (measurable_projToS3.comp split4Equiv.symm.measurable)

/-- **Canonical Normalized `SU(2)` Haar Probability Measure `su2Haar` on `SU2`:**
    Defined explicitly as the radial-projection pushforward `Measure.map projS3 γ₄`
    of the 4D standard Gaussian probability measure `γ₄` on `ℝ × (Fin 3 → ℝ)`. -/
noncomputable def su2Haar : Measure SU2 :=
  Measure.map projS3 γ₄

/-- Exact transport identity: `su2Haar` on Hamilton `SU2` is the pushforward of
    `SU2HaarWeylPushforward.su2Haar` under `su2EquivSU2Mat.symm`. -/
theorem su2Haar_eq_map_su2MatHaar :
    su2Haar = Measure.map su2EquivSU2Mat.symm SU2HaarWeylPushforward.su2Haar := by
  unfold su2Haar γ₄ SU2HaarWeylPushforward.su2Haar
  rw [Measure.map_map measurable_projS3 split4Equiv.measurable,
    Measure.map_map su2EquivSU2Mat.symm.continuous.measurable measurable_projToSU2]
  congr 1
  funext q
  simp only [Function.comp_apply, projS3, split4Equiv, MeasurableEquiv.symm_apply_apply,
    projToSU2, su2EquivSU2Mat, Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
  rfl

/-- `su2Haar` is a probability measure on `SU2`. -/
instance isProbabilityMeasure_su2Haar : IsProbabilityMeasure su2Haar :=
  Measure.isProbabilityMeasure_map measurable_projS3.aemeasurable

/-- **Left-Invariance of `su2Haar` on `SU2`:**
    `Measure.map (g * ·) su2Haar = su2Haar` for every `g ∈ SU(2)`. -/
instance isMulLeftInvariant_su2Haar : su2Haar.IsMulLeftInvariant := by
  constructor
  intro g
  rw [su2Haar_eq_map_su2MatHaar]
  have hmul : Measurable (fun U : SU2 => g * U) := (continuous_const_mul g).measurable
  have hmulM : Measurable (fun M : SU2Mat => su2EquivSU2Mat g * M) :=
    (continuous_const_mul (su2EquivSU2Mat g)).measurable
  rw [Measure.map_map hmul su2EquivSU2Mat.symm.continuous.measurable]
  have hcomm : (fun U : SU2 => g * U) ∘ su2EquivSU2Mat.symm =
      su2EquivSU2Mat.symm ∘ (fun M : SU2Mat => su2EquivSU2Mat g * M) := by
    funext M
    simp only [Function.comp_apply]
    rw [su2EquivSU2Mat_symm_mul, Homeomorph.symm_apply_apply]
  rw [hcomm, ← Measure.map_map su2EquivSU2Mat.symm.continuous.measurable hmulM,
    Measure.IsMulLeftInvariant.map_mul_left_eq_self (su2EquivSU2Mat g)]

/-- **Right-Invariance of `su2Haar` on `SU2`:**
    `Measure.map (· * g) su2Haar = su2Haar` for every `g ∈ SU(2)`. -/
instance isMulRightInvariant_su2Haar : su2Haar.IsMulRightInvariant := by
  constructor
  intro g
  rw [su2Haar_eq_map_su2MatHaar]
  have hmul : Measurable (fun U : SU2 => U * g) := (continuous_mul_const g).measurable
  have hmulM : Measurable (fun M : SU2Mat => M * su2EquivSU2Mat g) :=
    (continuous_mul_const (su2EquivSU2Mat g)).measurable
  rw [Measure.map_map hmul su2EquivSU2Mat.symm.continuous.measurable]
  have hcomm : (fun U : SU2 => U * g) ∘ su2EquivSU2Mat.symm =
      su2EquivSU2Mat.symm ∘ (fun M : SU2Mat => M * su2EquivSU2Mat g) := by
    funext M
    simp only [Function.comp_apply]
    rw [su2EquivSU2Mat_symm_mul, Homeomorph.symm_apply_apply]
  rw [hcomm, ← Measure.map_map su2EquivSU2Mat.symm.continuous.measurable hmulM,
    Measure.IsMulRightInvariant.map_mul_right_eq_self (su2EquivSU2Mat g)]

/-- **Uniqueness of Normalized Haar Probability Measure on `SU2`:**
    Any left-invariant probability measure on `SU2` coincides with `su2Haar`. -/
theorem su2Haar_unique (μ : Measure SU2) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    μ = su2Haar := by
  have hμ := Measure.isMulInvariant_eq_smul_of_compactSpace μ Measure.haar
  have hH := Measure.isMulInvariant_eq_smul_of_compactSpace su2Haar Measure.haar
  have hμ1 : (Measure.haarScalarFactor μ Measure.haar : ℝ≥0∞) * Measure.haar (Set.univ : Set SU2) = 1 := by
    have := congrArg (fun m : Measure SU2 => m Set.univ) hμ
    simpa [Measure.smul_apply, smul_eq_mul] using this.symm
  have hH1 : (Measure.haarScalarFactor su2Haar Measure.haar : ℝ≥0∞) * Measure.haar (Set.univ : Set SU2) = 1 := by
    have := congrArg (fun m : Measure SU2 => m Set.univ) hH
    simpa [Measure.smul_apply, smul_eq_mul] using this.symm
  have hne0 : Measure.haar (Set.univ : Set SU2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hμ1; exact zero_ne_one hμ1
  have hnetop : Measure.haar (Set.univ : Set SU2) ≠ ⊤ := measure_ne_top Measure.haar Set.univ
  have hc : Measure.haarScalarFactor μ Measure.haar = Measure.haarScalarFactor su2Haar Measure.haar :=
    ENNReal.coe_injective ((ENNReal.mul_left_inj hne0 hnetop).mp (hμ1.trans hH1.symm))
  rw [hμ, hH, hc]

-- ============================================================================
-- Section 3: Exact Wigner Semicircle Pushforward on `SU2`
-- ============================================================================

/-- **HEADLINE THEOREM 1 (`map_halfReTr_su2Haar_eq_semicircle`):**
    The pushforward of the normalized left- and right-invariant `SU(2)` Haar
    probability measure `su2Haar` under `U ↦ U.val.q0` (`= (1/2) ReTr(U)`) is
    EXACTLY the Wigner semicircle probability measure `(2 / π) √(1 - x²) dx`
    supported on `[-1, 1]`. -/
theorem map_halfReTr_su2Haar_eq_semicircle :
    Measure.map (fun U : SU2 => U.val.q0) su2Haar = weylSemicircleMeasure := by
  rw [su2Haar_eq_map_su2MatHaar,
    Measure.map_map measurable_su2_q0 su2EquivSU2Mat.symm.continuous.measurable]
  have hcomp : (fun U : SU2 => U.val.q0) ∘ su2EquivSU2Mat.symm = halfReTr := by
    funext M
    simp only [Function.comp_apply]
    rw [← su2EquivSU2Mat_q0 (su2EquivSU2Mat.symm M), Homeomorph.apply_symm_apply]
  rw [hcomp]
  exact map_halfReTr_su2Haar

/-- **HEADLINE THEOREM 2 (`su2Haar_integral_halfReTr_eq_semicircle`):**
    For every continuous observable `f : ℝ → ℝ`,
    `∫ U, f U.val.q0 ∂su2Haar = (2 / π) * ∫ x in (-1)..1, f x * √(1 - x²)`. -/
theorem su2Haar_integral_halfReTr_eq_semicircle {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ U : SU2, f U.val.q0 ∂su2Haar =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) := by
  have hcont : Continuous (fun U : SU2 => f U.val.q0) := hf.comp continuous_su2_q0
  rw [su2Haar_eq_map_su2MatHaar,
    integral_map su2EquivSU2Mat.symm.continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable]
  have hpt : (fun M : SU2Mat => f (su2EquivSU2Mat.symm M).val.q0) =
      fun M => f (halfReTr M) := by
    funext M
    rw [← su2EquivSU2Mat_q0 (su2EquivSU2Mat.symm M), Homeomorph.apply_symm_apply]
  rw [hpt]
  exact SU2HaarWeylPushforward.su2Haar_integral_halfReTr_eq_semicircle hf

/-- Exact `n`-th half-trace moment on `SU2`:
    `∫ U, (U.val.q0) ^ n ∂su2Haar = (2 / π) * s3Moment 0 n`. -/
theorem su2Haar_integral_halfReTr_pow (n : ℕ) :
    ∫ U : SU2, (U.val.q0) ^ n ∂su2Haar = (2 / Real.pi) * s3Moment 0 n := by
  rw [su2Haar_integral_halfReTr_eq_semicircle (continuous_pow n)]
  congr 1
  simp [s3Moment, s3Weight]

-- ============================================================================
-- Section 4: Tilted Physical `SU(2)` Haar Expectations & Conditional Measure
-- ============================================================================

/-- **HEADLINE THEOREM 3 (`su2Haar_tilted_expect_eq_s3`):**
    For any coupling `β : ℝ`, staple norm `r : ℝ`, staple direction `V ∈ SU(2)`,
    and continuous observable `f : ℝ → ℝ`, the tilted physical `SU(2)` Haar
    expectation equals the continuous `S³` semicircle tilted expectation:
      `(∫ U, f((U * V⁻¹).q0) * exp(β r (U * V⁻¹).q0) ∂su2Haar) / (∫ U, exp(β r (U * V⁻¹).q0) ∂su2Haar)
        = (∫ x in (-1)..1, f x * s3Weight (β * r) x) / s3Moment (β * r) 0`. -/
theorem su2Haar_tilted_expect_eq_s3 (β r : ℝ) (V : SU2) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ U : SU2, f (U * V⁻¹).val.q0 * Real.exp ((β * r) * (U * V⁻¹).val.q0) ∂su2Haar) /
        (∫ U : SU2, Real.exp ((β * r) * (U * V⁻¹).val.q0) ∂su2Haar) =
      (∫ x in (-1 : ℝ)..1, f x * s3Weight (β * r) x) / s3Moment (β * r) 0 := by
  have hnum_inv :
      ∫ U : SU2, f (U * V⁻¹).val.q0 * Real.exp ((β * r) * (U * V⁻¹).val.q0) ∂su2Haar =
        ∫ U : SU2, f U.val.q0 * Real.exp ((β * r) * U.val.q0) ∂su2Haar :=
    integral_mul_right_eq_self (fun U : SU2 => f U.val.q0 * Real.exp ((β * r) * U.val.q0)) V⁻¹
  have hden_inv :
      ∫ U : SU2, Real.exp ((β * r) * (U * V⁻¹).val.q0) ∂su2Haar =
        ∫ U : SU2, Real.exp ((β * r) * U.val.q0) ∂su2Haar :=
    integral_mul_right_eq_self (fun U : SU2 => Real.exp ((β * r) * U.val.q0)) V⁻¹
  rw [hnum_inv, hden_inv]
  have hf_exp : Continuous (fun x : ℝ => f x * Real.exp ((β * r) * x)) :=
    hf.mul (by fun_prop)
  have hexp : Continuous (fun x : ℝ => Real.exp ((β * r) * x)) := by fun_prop
  rw [su2Haar_integral_halfReTr_eq_semicircle hf_exp,
    su2Haar_integral_halfReTr_eq_semicircle hexp]
  have h2pi_ne : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h2pi_ne]
  congr 1
  · refine intervalIntegral.integral_congr fun x _ => ?_
    unfold s3Weight; ring
  · simp [s3Moment, s3Weight]

/-- Unnormalized tilted Boltzmann weight on `SU2`: `exp(β * r * (U * V⁻¹)₀)`. -/
noncomputable def su2CondWeight (β r : ℝ) (V U : SU2) : ℝ :=
  Real.exp ((β * r) * (U * V⁻¹).val.q0)

/-- Single-link tilted partition function `Z(β, r, V) = ∫_{SU(2)} exp(β r (U V⁻¹)₀) dH(U)`. -/
noncomputable def su2CondPartition (β r : ℝ) (V : SU2) : ℝ :=
  ∫ U : SU2, su2CondWeight β r V U ∂su2Haar

theorem su2CondPartition_eq (β r : ℝ) (V : SU2) :
    su2CondPartition β r V = (2 / Real.pi) * s3Moment (β * r) 0 := by
  unfold su2CondPartition su2CondWeight
  have hexp : Continuous (fun x : ℝ => Real.exp ((β * r) * x)) := by fun_prop
  rw [integral_mul_right_eq_self (fun U : SU2 => Real.exp ((β * r) * U.val.q0)) V⁻¹,
    su2Haar_integral_halfReTr_eq_semicircle hexp]
  congr 1
  simp [s3Moment, s3Weight]

theorem su2CondPartition_pos (β r : ℝ) (V : SU2) :
    0 < su2CondPartition β r V := by
  rw [su2CondPartition_eq]
  exact mul_pos (by positivity) (s3Moment_zero_pos (β * r))

/-- Normalized tilted single-link Wilson conditional probability measure on `SU2`:
    `dμ_{β,r,V}(U) = Z(β,r,V)⁻¹ * exp(β r (U V⁻¹)₀) dH(U)`. -/
noncomputable def su2CondMeasure (β r : ℝ) (V : SU2) : Measure SU2 :=
  (ENNReal.ofReal (su2CondPartition β r V))⁻¹ •
    su2Haar.withDensity (fun U => ENNReal.ofReal (su2CondWeight β r V U))

instance isProbabilityMeasure_su2CondMeasure (β r : ℝ) (V : SU2) :
    IsProbabilityMeasure (su2CondMeasure β r V) := by
  constructor
  rw [su2CondMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcont : Continuous (su2CondWeight β r V) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_su2_q0.comp (continuous_mul_const V⁻¹)))
  have hint : Integrable (su2CondWeight β r V) su2Haar :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (su2CondPartition_pos β r V)).ne' ENNReal.ofReal_ne_top

/-- Exact pushforward of `su2CondMeasure β r V` under `U ↦ (U * V⁻¹)₀` onto
    `s3Weight (β * r) x / s3Moment (β * r) 0`. -/
theorem map_halfReTr_su2CondMeasure (β r : ℝ) (V : SU2) :
    Measure.map (fun U : SU2 => (U * V⁻¹).val.q0) (su2CondMeasure β r V) =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0)) := by
  have hm_rot : Measurable (fun U : SU2 => (U * V⁻¹).val.q0) :=
    measurable_su2_q0.comp (continuous_mul_const V⁻¹).measurable
  have hmap_haar : Measure.map (fun U : SU2 => (U * V⁻¹).val.q0) su2Haar = weylSemicircleMeasure := by
    have hcomp : (fun U : SU2 => (U * V⁻¹).val.q0) = (fun U : SU2 => U.val.q0) ∘ (· * V⁻¹) := rfl
    rw [hcomp, ← Measure.map_map measurable_su2_q0 (continuous_mul_const V⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self V⁻¹, map_halfReTr_su2Haar_eq_semicircle]
  ext s hs
  rw [Measure.map_apply hm_rot hs, su2CondMeasure, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (hm_rot hs), withDensity_apply _ hs]
  have hpull :
      ∫⁻ U in (fun U : SU2 => (U * V⁻¹).val.q0) ⁻¹' s,
          ENNReal.ofReal (su2CondWeight β r V U) ∂su2Haar =
        ∫⁻ x in s, ENNReal.ofReal (Real.exp ((β * r) * x)) ∂weylSemicircleMeasure := by
    rw [← hmap_haar, setLIntegral_map hs (by fun_prop) hm_rot]
    rfl
  rw [hpull, weylSemicircleMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _
    (by fun_prop) (by fun_prop) hs]
  have hm_prod : Measurable (fun x : ℝ =>
      ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.exp ((β * r) * x))) := by fun_prop
  change (ENNReal.ofReal (su2CondPartition β r V))⁻¹ *
      ∫⁻ x in s, ENNReal.ofReal (2 / Real.pi * Real.sqrt (1 - x ^ 2)) *
        ENNReal.ofReal (Real.exp ((β * r) * x)) = _
  rw [← lintegral_const_mul _ hm_prod]
  refine setLIntegral_congr_fun hs (fun x _ => ?_)
  rw [su2CondPartition_eq]
  have hpi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
  have hm0_pos : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos hpi_pos hm0_pos),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold s3Weight
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm0_ne : s3Moment (β * r) 0 ≠ 0 := hm0_pos.ne'
  field_simp [hpi_ne, hm0_ne]

/-- Single-link defect event `{ U ∈ SU(2) : (U * V⁻¹)₀ ≤ τ }` relative to staple direction `V`. -/
def su2DefectSet (V : SU2) (τ : ℝ) : Set SU2 :=
  { U : SU2 | (U * V⁻¹).val.q0 ≤ τ }

lemma measurableSet_su2DefectSet (V : SU2) (τ : ℝ) :
    MeasurableSet (su2DefectSet V τ) :=
  (measurable_su2_q0.comp (continuous_mul_const V⁻¹).measurable) measurableSet_Iic

/-- Exact identification of the `SU2` Haar conditional defect probability with
    `s3DefectMass (β * r) τ / s3Moment (β * r) 0`. -/
theorem su2CondMeasure_defectSet_eq (β r : ℝ) (V : SU2) {τ : ℝ} (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    (su2CondMeasure β r V (su2DefectSet V τ)).toReal =
      s3DefectMass (β * r) τ / s3Moment (β * r) 0 := by
  have hm_rot : Measurable (fun U : SU2 => (U * V⁻¹).val.q0) :=
    measurable_su2_q0.comp (continuous_mul_const V⁻¹).measurable
  have hpre : su2DefectSet V τ = (fun U : SU2 => (U * V⁻¹).val.q0) ⁻¹' Iic τ := rfl
  have hmeas : su2CondMeasure β r V (su2DefectSet V τ) =
      ∫⁻ x in Iic τ, ENNReal.ofReal (s3Weight (β * r) x / s3Moment (β * r) 0) := by
    rw [hpre, ← Measure.map_apply hm_rot measurableSet_Iic,
      map_halfReTr_su2CondMeasure, withDensity_apply _ measurableSet_Iic]
  rw [hmeas]
  have hm0_pos : 0 < s3Moment (β * r) 0 := s3Moment_zero_pos (β * r)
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

-- ============================================================================
-- Section 5: Uniform Degree-6 SOS Defect Bounds on Actual `SU(2)` Haar & `torus4D`
-- ============================================================================

/-- **HEADLINE PHYSICAL THEOREM 4 (`su2Haar_wilson_cond_z6_deg6_defect_bound`):**
    UNCONDITIONAL, coupling- and staple-uniform continuous `SU(2)` Haar conditional
    defect probability bound for ALL `β * r ≥ 6` and ANY staple direction `V ∈ SU(2)`:
      `μ_{β,r,V}({ U ∈ SU(2) : (U * V⁻¹)₀ ≤ 0 }) ≤ 549286767 / 24795520000 < 23 / 1000`. -/
theorem su2Haar_wilson_cond_z6_deg6_defect_bound (β r : ℝ) (V : SU2) (hz : 6 ≤ β * r) :
    (su2CondMeasure β r V (su2DefectSet V 0)).toReal ≤ (549286767 : ℝ) / 24795520000 ∧
    (su2CondMeasure β r V (su2DefectSet V 0)).toReal < (23 / 1000 : ℝ) := by
  have h1 : (su2CondMeasure β r V (su2DefectSet V 0)).toReal ≤ (549286767 : ℝ) / 24795520000 := by
    rw [su2CondMeasure_defectSet_eq β r V ⟨by norm_num, by norm_num⟩]
    exact physical_s3_z6_deg6_defect_prob_bound hz
  exact ⟨h1, lt_of_le_of_lt h1 (by norm_num)⟩

/-- **HEADLINE PHYSICAL THEOREM 5 (`su2Haar_wilson_cond_z8_deg6_defect_bound`):**
    UNCONDITIONAL, coupling- and staple-uniform continuous `SU(2)` Haar conditional
    defect probability bound for ALL `β * r ≥ 8` and ANY staple direction `V ∈ SU(2)`:
      `μ_{β,r,V}({ U ∈ SU(2) : (U * V⁻¹)₀ ≤ 0 }) ≤ 27319 / 3570368 < 8 / 1000`. -/
theorem su2Haar_wilson_cond_z8_deg6_defect_bound (β r : ℝ) (V : SU2) (hz : 8 ≤ β * r) :
    (su2CondMeasure β r V (su2DefectSet V 0)).toReal ≤ (27319 : ℝ) / 3570368 ∧
    (su2CondMeasure β r V (su2DefectSet V 0)).toReal < (8 / 1000 : ℝ) := by
  have h1 : (su2CondMeasure β r V (su2DefectSet V 0)).toReal ≤ (27319 : ℝ) / 3570368 := by
    rw [su2CondMeasure_defectSet_eq β r V ⟨by norm_num, by norm_num⟩]
    exact s3_z8_deg6_power_defect_prob_bound hz
  exact ⟨h1, lt_of_le_of_lt h1 (by norm_num)⟩

/-- Uniform `τ = 1/4` defect bound for ALL `β * r ≥ 8` and ANY `V ∈ SU(2)`:
    `μ_{β,r,V}({ U ∈ SU(2) : (U * V⁻¹)₀ ≤ 1/4 }) ≤ 170993971 / 6085120000 < 29 / 1000`. -/
theorem su2Haar_wilson_cond_z8_deg6_defect_bound_quarter (β r : ℝ) (V : SU2) (hz : 8 ≤ β * r) :
    (su2CondMeasure β r V (su2DefectSet V (1 / 4))).toReal ≤ (170993971 : ℝ) / 6085120000 ∧
    (su2CondMeasure β r V (su2DefectSet V (1 / 4))).toReal < (29 / 1000 : ℝ) := by
  have h1 : (su2CondMeasure β r V (su2DefectSet V (1 / 4))).toReal ≤ (170993971 : ℝ) / 6085120000 := by
    rw [su2CondMeasure_defectSet_eq β r V ⟨by norm_num, by norm_num⟩]
    exact physical_s3_z8_deg6_defect_prob_bound_quarter hz
  exact ⟨h1, lt_of_le_of_lt h1 (by norm_num)⟩

/-- Helper relating the ratio of `su2Haar` indicator-weighted Boltzmann integrals to
    `(su2CondMeasure β r V (su2DefectSet V τ)).toReal`. -/
private lemma su2Haar_indicator_ratio_eq_condMeasure (β r : ℝ) (V : SU2) (τ : ℝ) :
    (∫ u : SU2, (su2DefectSet V τ).indicator (fun _ => (1 : ℝ)) u *
        su2CondWeight β r V u ∂su2Haar) /
      (∫ u : SU2, su2CondWeight β r V u ∂su2Haar) =
    (su2CondMeasure β r V (su2DefectSet V τ)).toReal := by
  have hZpos : 0 < su2CondPartition β r V := su2CondPartition_pos β r V
  have hmeas_s : MeasurableSet (su2DefectSet V τ) := measurableSet_su2DefectSet V τ
  have hcont_w : Continuous (su2CondWeight β r V) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_su2_q0.comp (continuous_mul_const V⁻¹)))
  have hint_w : Integrable (su2CondWeight β r V) su2Haar :=
    hcont_w.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum_eq :
      (∫ u : SU2, (su2DefectSet V τ).indicator (fun _ => (1 : ℝ)) u *
          su2CondWeight β r V u ∂su2Haar) =
        (∫⁻ u in su2DefectSet V τ, ENNReal.ofReal (su2CondWeight β r V u) ∂su2Haar).toReal := by
    have hnn : ∀ u : SU2, 0 ≤ su2CondWeight β r V u := fun _ => (Real.exp_pos _).le
    have hfun : (fun u : SU2 => (su2DefectSet V τ).indicator (fun _ => (1 : ℝ)) u *
        su2CondWeight β r V u) = (su2DefectSet V τ).indicator (su2CondWeight β r V) := by
      funext u
      by_cases hu : u ∈ su2DefectSet V τ <;> simp [hu]
    rw [hfun, integral_indicator hmeas_s,
      ← ofReal_integral_eq_lintegral_ofReal hint_w.integrableOn
        (ae_restrict_of_forall_mem hmeas_s fun u _ => hnn u),
      ENNReal.toReal_ofReal (setIntegral_nonneg hmeas_s fun u _ => hnn u)]
  rw [hnum_eq]
  change (∫⁻ u in su2DefectSet V τ, ENNReal.ofReal (su2CondWeight β r V u) ∂su2Haar).toReal /
      su2CondPartition β r V = _
  rw [su2CondMeasure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hmeas_s,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le,
    div_eq_inv_mul]

/-- **HEADLINE 4D TORUS WILSON MEASURE BRIDGE (`torus4D_su2Haar_cond_expect_eq_s3`):**
    Closes the exact 3D-to-1D Haar gap in `PhysicalWilsonMeasureAndDeg6SOS`:
    for EVERY 4D hypercubic periodic torus `torus4D L hL` (`L ≥ 3`), EVERY link `ℓ`,
    EVERY background configuration `U`, EVERY coupling `β`, and EVERY continuous
    observable `f : ℝ → ℝ`, when the 6-staple field `H_ℓ` has `0 < ‖H_ℓ‖` with unit
    direction `V = H_ℓ / ‖H_ℓ‖ ∈ SU(2)`, the ACTUAL single-link conditional expectation
    of the 4D Wilson Boltzmann weight integrated against the normalized left- and
    right-invariant Haar probability measure `su2Haar` on `SU(2) ≅ S³` equals
    the continuous `S³` semicircle tilted expectation at `z = β ‖H_ℓ‖`. -/
theorem torus4D_su2Haar_cond_expect_eq_s3
    (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link)
    (U : WilsonConfig (torus4D L hL)) (β : ℝ)
    (hH : 0 < ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm)
    {f : ℝ → ℝ} (hf : Continuous f) :
    let env := torus4DSixStapleEnv L hL ℓ
    let V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
    (∫ u : SU2, f (u * V⁻¹).val.q0 *
        wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar) /
      (∫ u : SU2, wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar) =
    (∫ x in (-1 : ℝ)..1, f x * s3Weight (β * (env.stapleSum U).norm) x) /
      s3Moment (β * (env.stapleSum U).norm) 0 := by
  dsimp only
  set env := torus4DSixStapleEnv L hL ℓ
  set V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
  rw [env.conditional_expect_eq_tilted β U su2Haar (fun u => f (u * V⁻¹).val.q0)]
  have hwt : ∀ u : SU2,
      Real.exp (β * u.val.dot (env.stapleSum U)) =
        Real.exp ((β * (env.stapleSum U).norm) * (u * V⁻¹).val.q0) :=
    env.single_link_weight_eq_tilted_cos β U hH
  simp_rw [hwt]
  exact su2Haar_tilted_expect_eq_s3 β (env.stapleSum U).norm V hf

/-- **HEADLINE 4D TORUS END-TO-END HAAR DEFECT BOUND (`z = β ‖H_ℓ‖ ≥ 6`, `< 23 / 1000`):**
    Uniformly in lattice size `L ≥ 3`, link `ℓ`, background configuration `U`, and
    coupling `β` with `6 ≤ β * ‖H_ℓ‖`, the ACTUAL `SU(2)` Haar-integrated 4D Wilson
    Boltzmann single-link conditional defect probability satisfies
    `≤ 549286767 / 24795520000 < 23 / 1000`. -/
theorem torus4D_su2Haar_cond_defect_bound_z6
    (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link)
    (U : WilsonConfig (torus4D L hL)) (β : ℝ)
    (hH : 0 < ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm)
    (hfield : 6 ≤ β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) :
    let env := torus4DSixStapleEnv L hL ℓ
    let V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
    let P_def := (∫ u : SU2, (su2DefectSet V 0).indicator (fun _ => (1 : ℝ)) u *
        wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar) /
      (∫ u : SU2, wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar)
    P_def ≤ (549286767 : ℝ) / 24795520000 ∧ P_def < (23 / 1000 : ℝ) := by
  dsimp only
  set env := torus4DSixStapleEnv L hL ℓ
  set V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
  have hcond := env.conditional_expect_eq_tilted β U su2Haar
    (fun u => (su2DefectSet V 0).indicator (fun _ => (1 : ℝ)) u)
  have hwt : ∀ u : SU2,
      Real.exp (β * u.val.dot (env.stapleSum U)) =
        su2CondWeight β (env.stapleSum U).norm V u :=
    env.single_link_weight_eq_tilted_cos β U hH
  rw [hcond]
  simp_rw [hwt]
  rw [su2Haar_indicator_ratio_eq_condMeasure β (env.stapleSum U).norm V 0]
  exact su2Haar_wilson_cond_z6_deg6_defect_bound β (env.stapleSum U).norm V hfield

/-- **HEADLINE 4D TORUS END-TO-END HAAR DEFECT BOUND (`z = β ‖H_ℓ‖ ≥ 8`, `< 8 / 1000`):**
    Uniformly in lattice size `L ≥ 3`, link `ℓ`, background configuration `U`, and
    coupling `β` with `8 ≤ β * ‖H_ℓ‖`, the ACTUAL `SU(2)` Haar-integrated 4D Wilson
    Boltzmann single-link conditional defect probability satisfies
    `≤ 27319 / 3570368 < 8 / 1000`. -/
theorem torus4D_su2Haar_cond_defect_bound_z8
    (L : ℕ) (hL : 3 ≤ L) (ℓ : (torus4D L hL).Link)
    (U : WilsonConfig (torus4D L hL)) (β : ℝ)
    (hH : 0 < ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm)
    (hfield : 8 ≤ β * ((torus4DSixStapleEnv L hL ℓ).stapleSum U).norm) :
    let env := torus4DSixStapleEnv L hL ℓ
    let V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
    let P_def := (∫ u : SU2, (su2DefectSet V 0).indicator (fun _ => (1 : ℝ)) u *
        wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar) /
      (∫ u : SU2, wilsonBoltzmann β (torus4D L hL) (updateLink U ℓ u) ∂su2Haar)
    P_def ≤ (27319 : ℝ) / 3570368 ∧ P_def < (8 / 1000 : ℝ) := by
  dsimp only
  set env := torus4DSixStapleEnv L hL ℓ
  set V := SU2.ofNonzeroHQuat (env.stapleSum U) hH
  have hcond := env.conditional_expect_eq_tilted β U su2Haar
    (fun u => (su2DefectSet V 0).indicator (fun _ => (1 : ℝ)) u)
  have hwt : ∀ u : SU2,
      Real.exp (β * u.val.dot (env.stapleSum U)) =
        su2CondWeight β (env.stapleSum U).norm V u :=
    env.single_link_weight_eq_tilted_cos β U hH
  rw [hcond]
  simp_rw [hwt]
  rw [su2Haar_indicator_ratio_eq_condMeasure β (env.stapleSum U).norm V 0]
  exact su2Haar_wilson_cond_z8_deg6_defect_bound β (env.stapleSum U).norm V hfield

end MathIR.YM.SU2HaarSemicirclePushforward

/-! ## Axiom Audits -/

#print axioms MathIR.YM.SU2HaarSemicirclePushforward.isProbabilityMeasure_su2Haar
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.isMulLeftInvariant_su2Haar
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.isMulRightInvariant_su2Haar
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_unique
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.map_halfReTr_su2Haar_eq_semicircle
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_integral_halfReTr_eq_semicircle
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_integral_halfReTr_pow
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_tilted_expect_eq_s3
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.map_halfReTr_su2CondMeasure
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2CondMeasure_defectSet_eq
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_wilson_cond_z6_deg6_defect_bound
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_wilson_cond_z8_deg6_defect_bound
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.su2Haar_wilson_cond_z8_deg6_defect_bound_quarter
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.torus4D_su2Haar_cond_expect_eq_s3
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.torus4D_su2Haar_cond_defect_bound_z6
#print axioms MathIR.YM.SU2HaarSemicirclePushforward.torus4D_su2Haar_cond_defect_bound_z8
