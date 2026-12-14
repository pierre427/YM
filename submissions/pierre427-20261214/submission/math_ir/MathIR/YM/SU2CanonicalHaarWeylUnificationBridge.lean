/-
  MathIR/YM/SU2CanonicalHaarWeylUnificationBridge.lean
  ----------------------------------------------------
  Unconditional Discharge of `HasWeylSemicircleLaw canonicalHaarSU2` on Physical
  `SU2PhysicalWilson.SU2` via 4D Gaussian Radial Projection & Haar Uniqueness, and
  Unconditional Instantiation Across All 8 Physical `SU(2)` Wilson Modules
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorryAx`, zero warnings,
  standard axioms only).

  Constructive Directive Classification: **Category C — Priority A** (self-label; the
  content is the classical Weyl integration formula for SU(2) Haar measure, i.e. §16 class A
  infrastructure that removes a hypothesis, not a new estimate on the Wilson measure)
  (`proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`):
  Unifies the canonical Mathlib bi-invariant Haar probability measure `canonicalHaarSU2`
  on `MathIR.YM.SU2PhysicalWilson.SU2` with the 4D standard Gaussian radial-projection
  Haar measure and its exact Weyl semicircle pushforward `(2 / π) √(1 - x²) dx`,
  unconditionally discharging the `HasWeylSemicircleLaw μH` hypothesis across all 8
  physical `SU(2)` Wilson lattice gauge modules.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Canonical Topological Group Isomorphism (`su2PhysicalEquivSU2Mat : SU2 ≃ₜ SU2Mat`):**
     - Constructs the explicit homeomorphism and group isomorphism between unit
       quaternions `SU2PhysicalWilson.SU2` and `2 × 2` special unitary matrices
       `SU2Mat` (`su2PhysicalEquivSU2Mat_mul`, `su2PhysicalEquivSU2Mat_one`,
       `su2PhysicalEquivSU2Mat_inv`), preserving the physical half-trace identically
       (`halfReTr (su2PhysicalEquivSU2Mat u) = halfTr u`).
  2. **4D Gaussian Radial-Projection Haar Measure & Uniqueness (`gaussHaarSU2 = canonicalHaarSU2`):**
     - Defines `radialProj : (Fin 4 → ℝ) → SU2` and `gaussHaarSU2 := Measure.map radialProj gauss4`,
       proves `gaussHaarSU2 = Measure.map su2PhysicalEquivSU2Mat.symm SU2HaarWeylPushforward.su2Haar`,
       proves `IsProbabilityMeasure gaussHaarSU2`, `gaussHaarSU2.IsMulLeftInvariant`, and
       `gaussHaarSU2.IsMulRightInvariant`, and proves exact equality
       `gaussHaarSU2_eq_canonicalHaarSU2 : gaussHaarSU2 = canonicalHaarSU2` via Mathlib's
       uniqueness of normalized Haar measure (`Measure.haarMeasure_eq_iff`).
  3. **Headline Unconditional Weyl Semicircle Discharge (`hasWeylSemicircleLaw_canonicalHaarSU2`):**
     - `map_halfTr_canonicalHaarSU2 : Measure.map halfTr canonicalHaarSU2 = weylSemicircleMeasure`
     - `hasWeylSemicircleLaw_canonicalHaarSU2 : HasWeylSemicircleLaw canonicalHaarSU2`
     - `canonicalHaarSU2_tilted_eq_s3Weight`, `canonicalHaarSU2_tilted_moment_eq_s3Moment`,
       and `canonicalHaarSU2_boltzmann_eq_wilsonCharCoeff_zero`.
  4. **Unconditional `canonicalHaarSU2` Corollaries Across All 8 Physical `SU(2)` Wilson Modules:**
     - `SU2PhysicalWilsonMeasure`: tilted `s3Weight` & `wilsonCharCoeff` identities.
     - `SU2SixStapleWilsonMarginal`: exact 6-staple single-link and joint marginal integration.
     - `SU2MaximalTreeAndExact2DWilsonBridge`: exact 2D `SU(2)` area law for all `β > 0`.
     - `SU2SmallFieldHaarVolumeBridge`: `δ^(3/2)` identity-cap Haar volume lower bound.
     - `SU2CoarseBlockUnconditionalPoincareBridge`: Weyl angle class-function Poincaré inequality.
     - `SU2PhysicalWeakStapleBoundBridge`: `< 1618653 / 63184000 < 26 / 1000` 6-staple defect bound.
     - `SU2GaugeFixedFreeEnergyAndChessboardBridge`: weak-coupling chessboard `κ_gf(β)` discharge.
     - `SU2NoStapleCancellationBridge`: unconditional weak-coupling link-defect and exponential-tail
       bounds with no assumed lower bound on `‖∑ S_i‖`.

  `what_it_does_not_establish`:
  - Discharges `HasWeylSemicircleLaw canonicalHaarSU2` and removes that hypothesis from all
    downstream physical `SU(2)` Wilson theorems, but does NOT establish the 4D infinite-volume
    (thermodynamic) limit, uniform-in-volume 4D weak-coupling Dobrushin/Poincaré contraction,
    continuum limit, or 4D `SU(2)` Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import MathIR.YM.SU2HaarWeylPushforwardBridge
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2SixStapleWilsonMarginal
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2SmallFieldHaarVolumeBridge
import MathIR.YM.SU2CoarseBlockUnconditionalPoincareBridge
import MathIR.YM.SU2PhysicalWeakStapleBoundBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge
import MathIR.YM.SU2NoStapleCancellationBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2SixStapleMarginal
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2SmallFieldHaarVolume
open MathIR.YM.SU2CoarseBlockPoincare
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.SU2PhysicalWeakStapleBound
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2GaugeFixedFreeEnergy
open MathIR.YM.SU2NoStapleCancellation

namespace MathIR.YM.SU2CanonicalHaarWeylUnification

noncomputable section

-- ============================================================================
-- Section 1: Canonical Topological Group Isomorphism `SU2 ≃ₜ SU2Mat`
-- ============================================================================

/-- Squared Euclidean norm of `coord u` equals `1`. -/
lemma sqNorm4_coord (u : SU2) : sqNorm4 (coord u) = 1 := by
  have h := coord_norm_sq u
  rw [Fin.sum_univ_four] at h
  exact h

/-- Inverse coordinate map `(Fin 4 → ℝ) → Quaternion ℝ`. -/
def fin4ToQuat (q : Fin 4 → ℝ) : Quaternion ℝ :=
  ⟨q 0, q 1, q 2, q 3⟩

lemma normSq_fin4ToQuat (q : Fin 4 → ℝ) : (fin4ToQuat q).normSq = sqNorm4 q := by
  rw [Quaternion.normSq_def']
  unfold fin4ToQuat sqNorm4
  ring

lemma coord_fin4ToQuat_val (q : Fin 4 → ℝ) (hq : sqNorm4 q = 1) :
    coord ⟨fin4ToQuat q, by rw [normSq_fin4ToQuat, hq]⟩ = q := by
  funext i
  fin_cases i <;> rfl

lemma fin4ToQuat_coord (u : SU2) : fin4ToQuat (coord u) = u.val := by
  ext <;> rfl

/-- Explicit map `SU2 → S3` sending a unit quaternion to `S³ ⊂ ℝ⁴`. -/
def su2PhysicalToS3 (u : SU2) : S3 :=
  ⟨coord u, sqNorm4_coord u⟩

/-- Explicit inverse map `S3 → SU2`. -/
def s3ToSU2Physical (q : S3) : SU2 :=
  ⟨fin4ToQuat q.1, by rw [normSq_fin4ToQuat, q.2]⟩

lemma continuous_coord : Continuous coord := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Quaternion.continuous_re.comp SU2.continuous_val
  · exact Quaternion.continuous_imI.comp SU2.continuous_val
  · exact Quaternion.continuous_imJ.comp SU2.continuous_val
  · exact Quaternion.continuous_imK.comp SU2.continuous_val

lemma continuous_fin4ToQuat : Continuous fin4ToQuat := by
  have h : fin4ToQuat = fun q : Fin 4 → ℝ =>
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 q) := by
    funext q
    ext <;> rfl
  rw [h]
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))

/-- Canonical homeomorphism `SU2PhysicalWilson.SU2 ≃ₜ S3`. -/
def su2PhysicalEquivS3 : SU2 ≃ₜ S3 where
  toFun := su2PhysicalToS3
  invFun := s3ToSU2Physical
  left_inv u := SU2.ext (fin4ToQuat_coord u)
  right_inv q := Subtype.ext (coord_fin4ToQuat_val q.1 q.2)
  continuous_toFun := continuous_coord.subtype_mk _
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact continuous_fin4ToQuat.comp continuous_subtype_val

/-- **Canonical Homeomorphism & Group Isomorphism `SU2PhysicalWilson.SU2 ≃ₜ SU2Mat`:**
    Identifies unit quaternions `SU2` (`SU2PhysicalWilsonMeasure`) with `2 × 2`
    special unitary matrices `SU2Mat` (`SU2HaarWeylPushforwardBridge`). -/
def su2PhysicalEquivSU2Mat : SU2 ≃ₜ SU2Mat :=
  su2PhysicalEquivS3.trans su2ToS3Homeomorph.symm

lemma halfReTr_su2PhysicalEquivSU2Mat (u : SU2) :
    halfReTr (su2PhysicalEquivSU2Mat u) = halfTr u := by
  rw [halfReTr_eq_coord0]
  simp [su2PhysicalEquivSU2Mat, su2PhysicalEquivS3, su2PhysicalToS3, coord, halfTr]

lemma su2PhysicalEquivSU2Mat_mul (u v : SU2) :
    su2PhysicalEquivSU2Mat (u * v) =
      su2PhysicalEquivSU2Mat u * su2PhysicalEquivSU2Mat v := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have hL : (su2ToS3Homeomorph (su2PhysicalEquivSU2Mat (u * v))).1 = coord (u * v) := by
    simp [su2PhysicalEquivSU2Mat, su2PhysicalEquivS3, su2PhysicalToS3]
  have hU : (su2ToS3 (su2PhysicalEquivSU2Mat u)).1 = coord u := by
    change (su2ToS3Homeomorph (su2PhysicalEquivSU2Mat u)).1 = _
    simp [su2PhysicalEquivSU2Mat, su2PhysicalEquivS3, su2PhysicalToS3]
  have hV : (su2ToS3 (su2PhysicalEquivSU2Mat v)).1 = coord v := by
    change (su2ToS3Homeomorph (su2PhysicalEquivSU2Mat v)).1 = _
    simp [su2PhysicalEquivSU2Mat, su2PhysicalEquivS3, su2PhysicalToS3]
  have hR : (su2ToS3Homeomorph (su2PhysicalEquivSU2Mat u * su2PhysicalEquivSU2Mat v)).1 =
      (quatLeftMat (su2PhysicalEquivSU2Mat u)).mulVec (coord v) := by
    change (su2ToS3 (su2PhysicalEquivSU2Mat u * su2PhysicalEquivSU2Mat v)).1 = _
    rw [su2ToS3_mul_left, hV]
  rw [hL, hR]
  funext i
  fin_cases i <;>
    (simp [quatLeftMat, hU, coord, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; try ring)

lemma su2PhysicalEquivSU2Mat_one : su2PhysicalEquivSU2Mat (1 : SU2) = 1 := by
  apply su2ToS3Homeomorph.injective
  apply Subtype.ext
  have hL : (su2ToS3Homeomorph (su2PhysicalEquivSU2Mat (1 : SU2))).1 = ![1, 0, 0, 0] := by
    funext i
    fin_cases i <;> rfl
  have hM1 : (1 : SU2Mat).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hL]
  funext i
  fin_cases i <;> simp [su2ToS3Homeomorph, su2ToS3, hM1]

lemma su2PhysicalEquivSU2Mat_inv (u : SU2) :
    su2PhysicalEquivSU2Mat u⁻¹ = (su2PhysicalEquivSU2Mat u)⁻¹ := by
  apply mul_left_cancel (a := su2PhysicalEquivSU2Mat u)
  rw [← su2PhysicalEquivSU2Mat_mul, mul_inv_cancel, su2PhysicalEquivSU2Mat_one, mul_inv_cancel]

lemma su2PhysicalEquivSU2Mat_symm_mul (A B : SU2Mat) :
    su2PhysicalEquivSU2Mat.symm (A * B) =
      su2PhysicalEquivSU2Mat.symm A * su2PhysicalEquivSU2Mat.symm B := by
  apply su2PhysicalEquivSU2Mat.injective
  rw [su2PhysicalEquivSU2Mat_mul, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

-- ============================================================================
-- Section 2: 4D Gaussian Radial Projection `gaussHaarSU2 = canonicalHaarSU2`
-- ============================================================================

/-- Radial projection `radialProj : (Fin 4 → ℝ) → SU2` sending `x ≠ 0` to `x / ‖x‖ ∈ S³ ≅ SU(2)`
    and `0 ↦ 1`. -/
def radialProj (x : Fin 4 → ℝ) : SU2 :=
  s3ToSU2Physical (projToS3 x)

lemma measurable_radialProj : Measurable radialProj :=
  su2PhysicalEquivS3.symm.continuous.measurable.comp measurable_projToS3

/-- 4D standard Gaussian radial-projection probability measure on `SU2PhysicalWilson.SU2`. -/
def gaussHaarSU2 : Measure SU2 :=
  Measure.map radialProj gauss4

/-- Exact transport identity: `gaussHaarSU2` is the pushforward of
    `SU2HaarWeylPushforward.su2Haar` along `su2PhysicalEquivSU2Mat.symm`. -/
theorem gaussHaarSU2_eq_map_su2MatHaar :
    gaussHaarSU2 = Measure.map su2PhysicalEquivSU2Mat.symm SU2HaarWeylPushforward.su2Haar := by
  unfold gaussHaarSU2 SU2HaarWeylPushforward.su2Haar
  rw [Measure.map_map su2PhysicalEquivSU2Mat.symm.continuous.measurable measurable_projToSU2]
  rfl

instance isProbabilityMeasure_gaussHaarSU2 : IsProbabilityMeasure gaussHaarSU2 :=
  Measure.isProbabilityMeasure_map measurable_radialProj.aemeasurable

/-- Left-invariance of `gaussHaarSU2` on `SU2`, inherited from `O(4)` invariance of `gauss4`. -/
instance isMulLeftInvariant_gaussHaarSU2 : gaussHaarSU2.IsMulLeftInvariant := by
  constructor
  intro g
  rw [gaussHaarSU2_eq_map_su2MatHaar]
  have hmul : Measurable (fun u : SU2 => g * u) := (continuous_const_mul g).measurable
  have hmulM : Measurable (fun M : SU2Mat => su2PhysicalEquivSU2Mat g * M) :=
    (continuous_const_mul (su2PhysicalEquivSU2Mat g)).measurable
  rw [Measure.map_map hmul su2PhysicalEquivSU2Mat.symm.continuous.measurable]
  have hcomm : (fun u : SU2 => g * u) ∘ su2PhysicalEquivSU2Mat.symm =
      su2PhysicalEquivSU2Mat.symm ∘ (fun M : SU2Mat => su2PhysicalEquivSU2Mat g * M) := by
    funext M
    simp only [Function.comp_apply]
    rw [su2PhysicalEquivSU2Mat_symm_mul, Homeomorph.symm_apply_apply]
  rw [hcomm, ← Measure.map_map su2PhysicalEquivSU2Mat.symm.continuous.measurable hmulM,
    Measure.IsMulLeftInvariant.map_mul_left_eq_self (su2PhysicalEquivSU2Mat g)]

/-- Right-invariance of `gaussHaarSU2` on `SU2`, inherited from `O(4)` invariance of `gauss4`. -/
instance isMulRightInvariant_gaussHaarSU2 : gaussHaarSU2.IsMulRightInvariant := by
  constructor
  intro g
  rw [gaussHaarSU2_eq_map_su2MatHaar]
  have hmul : Measurable (fun u : SU2 => u * g) := (continuous_mul_const g).measurable
  have hmulM : Measurable (fun M : SU2Mat => M * su2PhysicalEquivSU2Mat g) :=
    (continuous_mul_const (su2PhysicalEquivSU2Mat g)).measurable
  rw [Measure.map_map hmul su2PhysicalEquivSU2Mat.symm.continuous.measurable]
  have hcomm : (fun u : SU2 => u * g) ∘ su2PhysicalEquivSU2Mat.symm =
      su2PhysicalEquivSU2Mat.symm ∘ (fun M : SU2Mat => M * su2PhysicalEquivSU2Mat g) := by
    funext M
    simp only [Function.comp_apply]
    rw [su2PhysicalEquivSU2Mat_symm_mul, Homeomorph.symm_apply_apply]
  rw [hcomm, ← Measure.map_map su2PhysicalEquivSU2Mat.symm.continuous.measurable hmulM,
    Measure.IsMulRightInvariant.map_mul_right_eq_self (su2PhysicalEquivSU2Mat g)]

/-- **Exact Uniqueness Identification (`gaussHaarSU2 = canonicalHaarSU2`):**
    By Mathlib's uniqueness of normalized left-invariant Haar measure on compact `SU2`,
    the 4D Gaussian radial-projection measure `gaussHaarSU2` equals `canonicalHaarSU2`
    identically. -/
theorem gaussHaarSU2_eq_canonicalHaarSU2 : gaussHaarSU2 = canonicalHaarSU2 := by
  have hEq : canonicalHaarSU2 = gaussHaarSU2 :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv gaussHaarSU2).mpr
      (by simp [su2PositiveCompactUniv])
  exact hEq.symm

/-- Exact transport formula for `canonicalHaarSU2` from `SU2HaarWeylPushforward.su2Haar`. -/
theorem canonicalHaarSU2_eq_map_su2MatHaar :
    canonicalHaarSU2 = Measure.map su2PhysicalEquivSU2Mat.symm SU2HaarWeylPushforward.su2Haar :=
  gaussHaarSU2_eq_canonicalHaarSU2.symm.trans gaussHaarSU2_eq_map_su2MatHaar

-- ============================================================================
-- Section 3: HEADLINE DISCHARGE — `HasWeylSemicircleLaw canonicalHaarSU2`
-- ============================================================================

/-- **Exact Measure Pushforward (`map_halfTr_canonicalHaarSU2`):**
    The pushforward of `canonicalHaarSU2` under `halfTr : SU2 → ℝ` is identically
    `weylSemicircleMeasure` with density `(2 / π) √(1 - x²) · 1_{[-1, 1]}(x) dx`. -/
theorem map_halfTr_canonicalHaarSU2 :
    Measure.map halfTr canonicalHaarSU2 = weylSemicircleMeasure := by
  rw [canonicalHaarSU2_eq_map_su2MatHaar,
    Measure.map_map measurable_halfTr su2PhysicalEquivSU2Mat.symm.continuous.measurable]
  have hcomp : halfTr ∘ su2PhysicalEquivSU2Mat.symm = halfReTr := by
    funext M
    simp only [Function.comp_apply]
    rw [← halfReTr_su2PhysicalEquivSU2Mat (su2PhysicalEquivSU2Mat.symm M),
      Homeomorph.apply_symm_apply]
  rw [hcomp]
  exact map_halfReTr_su2Haar

/-- **HEADLINE THEOREM (`hasWeylSemicircleLaw_canonicalHaarSU2`):**
    Unconditional proof that the canonical bi-invariant Haar probability measure
    `canonicalHaarSU2` on `SU2PhysicalWilson.SU2` satisfies the exact Weyl semicircle
    pushforward law: for every continuous `g : ℝ → ℝ`,
    `∫ u, g (halfTr u) ∂canonicalHaarSU2 = (2 / π) * ∫ x in (-1)..1, g x * √(1 - x²)`. -/
theorem hasWeylSemicircleLaw_canonicalHaarSU2 :
    HasWeylSemicircleLaw canonicalHaarSU2 := by
  intro g hg
  have hcont : Continuous (fun u : SU2 => g (halfTr u)) := hg.comp continuous_halfTr
  rw [canonicalHaarSU2_eq_map_su2MatHaar,
    integral_map (f := fun u : SU2 => g (halfTr u))
      su2PhysicalEquivSU2Mat.symm.continuous.measurable.aemeasurable
      hcont.aestronglyMeasurable]
  have hpt : (fun M : SU2Mat => g (halfTr (su2PhysicalEquivSU2Mat.symm M))) =
      fun M => g (halfReTr M) := by
    funext M
    rw [← halfReTr_su2PhysicalEquivSU2Mat (su2PhysicalEquivSU2Mat.symm M),
      Homeomorph.apply_symm_apply]
  rw [hpt]
  exact SU2HaarWeylPushforward.su2Haar_integral_halfReTr_eq_semicircle hg

/-- Unconditional Weyl angle integration formula on `canonicalHaarSU2`:
    `∫ u, g (halfTr u) ∂canonicalHaarSU2 = su2WeylAvg (fun θ => g (Real.cos θ))`. -/
theorem canonicalHaarSU2_integral_halfTr_eq_weylAvg (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ u, g (halfTr u) ∂canonicalHaarSU2 = su2WeylAvg (fun θ => g (Real.cos θ)) := by
  rw [hasWeylSemicircleLaw_canonicalHaarSU2 g hg, su2WeylAvg_comp_cos_eq_semicircle g hg]

/-- **Unconditional Tilted Integral Identity (`canonicalHaarSU2_tilted_eq_s3Weight`):**
    `∫ u, g (halfTr u) * exp (z * halfTr u) ∂canonicalHaarSU2 = (2 / π) * ∫_{-1}^1 g x * s3Weight z x`. -/
theorem canonicalHaarSU2_tilted_eq_s3Weight (z : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ u, g (halfTr u) * Real.exp (z * halfTr u) ∂canonicalHaarSU2 =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * s3Weight z x :=
  su2_tilted_integral_eq_s3Weight canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 z g hg

/-- Unconditional tilted moment identity on `canonicalHaarSU2`:
    `∫ u, (halfTr u) ^ k * exp (z * halfTr u) ∂canonicalHaarSU2 = (2 / π) * s3Moment z k`. -/
theorem canonicalHaarSU2_tilted_moment_eq_s3Moment (z : ℝ) (k : ℕ) :
    ∫ u, (halfTr u) ^ k * Real.exp (z * halfTr u) ∂canonicalHaarSU2 =
      (2 / Real.pi) * s3Moment z k :=
  su2_tilted_moment_eq_s3Moment canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 z k

/-- Unconditional single-link Boltzmann integral equals `wilsonCharCoeff β 0` on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_boltzmann_eq_wilsonCharCoeff_zero (β : ℝ) :
    ∫ u, Real.exp (β * halfTr u) ∂canonicalHaarSU2 = wilsonCharCoeff β 0 :=
  su2_boltzmann_integral_eq_wilsonCharCoeff_zero canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 β

-- ============================================================================
-- Section 4: Unconditional `canonicalHaarSU2` Corollaries Across All 8 Modules
-- ============================================================================

-- 4.1 `SU2SixStapleWilsonMarginal`: Exact 6-staple marginal integration

/-- Unconditional exact single-link 6-staple marginal integration on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_sixStaple_marginal_exact (β : ℝ) (S : Fin 6 → SU2) :
    ∫ u, Real.exp (β * ∑ i : Fin 6, halfTr (u * S i)) ∂canonicalHaarSU2 =
      (2 / Real.pi) * Real.exp (-sixStapleEffPotential β S) :=
  sixStaple_marginal_exact_integration canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 β S

/-- Unconditional exact joint 6-staple + external lattice marginal factorization on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_sixStaple_joint_marginal_exact
    (sp : SixStapleExternalSplit) (β : ℝ) (U_bdy : GaugeConfig sp.E_bdy) :
    ∫ q : SU2 × GaugeConfig sp.E_ext,
        Real.exp (jointWilsonAction sp β q.1 U_bdy q.2)
        ∂(canonicalHaarSU2.prod (prodHaarMeasure sp.E_ext canonicalHaarSU2)) =
      (2 / Real.pi) * Real.exp (-totalEffPotential sp β canonicalHaarSU2 U_bdy) :=
  sixStaple_joint_marginal_exact_decomposition sp β canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 U_bdy

-- 4.2 `SU2MaximalTreeAndExact2DWilsonBridge`: Exact 2D `SU(2)` Wilson-loop area law

/-- **Unconditional Exact 2D `SU(2)` Area Law on `canonicalHaarSU2` (All `β > 0`):**
    `wilson2DExpect β P canonicalHaarSU2 (fun U => halfTr (wilsonLoopProd A hA U)) = exp (-stringTension2D β * A)`
    with strictly positive string tension `0 < stringTension2D β`. -/
theorem canonicalHaarSU2_2d_exact_area_law {β : ℝ} (hβ : 0 < β) {P A : ℕ} (hA : A ≤ P) :
    wilson2DExpect β P canonicalHaarSU2 (fun U => halfTr (wilsonLoopProd A hA U)) =
        Real.exp (-stringTension2D β * (A : ℝ)) ∧
      0 < stringTension2D β :=
  ⟨wilson2DExpect_loop_area_law hβ hA canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2,
    stringTension2D_pos hβ⟩

/-- Unconditional exact 2D `SU(2)` Wilson-loop expectation in terms of `wilsonCharRatio β 1`. -/
theorem canonicalHaarSU2_2d_loop_eq_wilsonCharRatio_pow (β : ℝ) {P A : ℕ} (hA : A ≤ P) :
    wilson2DExpect β P canonicalHaarSU2 (fun U => halfTr (wilsonLoopProd A hA U)) =
      (wilsonCharRatio β 1) ^ A :=
  wilson2DExpect_loop_eq_wilsonCharRatio_pow β hA canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2

-- 4.3 `SU2SmallFieldHaarVolumeBridge`: Identity-cap `δ^(3/2)` Haar volume lower bound

/-- Unconditional `δ^(3/2)` lower bound on the `canonicalHaarSU2` identity-cap volume. -/
theorem canonicalHaarSU2_su2Cap_measure_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (4 * Real.pi)) * (δ * Real.sqrt δ) ≤ (canonicalHaarSU2 (su2Cap δ)).toReal :=
  su2Cap_measure_ge canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2 hδ0 hδ1

-- 4.4 `SU2CoarseBlockUnconditionalPoincareBridge`: Weyl angle class-function Poincaré

/-- Unconditional Weyl angle class-function Poincaré inequality on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_class_weyl_angle_poincare
    {g g' : ℝ → ℝ} (hg_cont : Continuous g)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc (-1 : ℝ) 1)) :
    probVariance canonicalHaarSU2 (fun u => g (halfTr u)) ≤
      (Real.pi / 2) * ∫ θ in (0 : ℝ)..Real.pi, (g' (Real.cos θ) * (-Real.sin θ)) ^ 2 :=
  su2_class_weyl_angle_poincare canonicalHaarSU2 hasWeylSemicircleLaw_canonicalHaarSU2
    hg_cont hderiv hg'_cont

-- 4.5 `SU2PhysicalWeakStapleBoundBridge`: `< 26 / 1000` 6-staple conditional defect bound

/-- Unconditional `< 1618653 / 63184000` 6-staple conditional defect bound on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_six_staple_defect_lt_exact
    (β : ℝ) (S : Fin 6 → SU2) (h6 : 6 ≤ β * sixStapleFieldNorm S) :
    su2CondDefectProb β S (sixStapleSum_ne_zero_of_six_le h6) canonicalHaarSU2 0 <
      (1618653 / 63184000 : ℝ) :=
  su2_physical_six_staple_defect_prob_lt_exact canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 β S h6

/-- **Unconditional `< 26 / 1000` 6-Staple Defect Bound on `canonicalHaarSU2`:**
    for ANY `β : ℝ` and ANY 6 physical `SU(2)` staples `S : Fin 6 → SU2` with
    `6 ≤ β * sixStapleFieldNorm S`, `su2CondDefectProb β S hW canonicalHaarSU2 0 < 26 / 1000`. -/
theorem canonicalHaarSU2_six_staple_defect_lt_26_1000
    (β : ℝ) (S : Fin 6 → SU2) (h6 : 6 ≤ β * sixStapleFieldNorm S) :
    su2CondDefectProb β S (sixStapleSum_ne_zero_of_six_le h6) canonicalHaarSU2 0 <
      (26 / 1000 : ℝ) :=
  su2_physical_six_staple_defect_prob_lt_26_1000 canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 β S h6

-- 4.6 `SU2GaugeFixedFreeEnergyAndChessboardBridge`: Weak-coupling chessboard `κ_gf(β)` discharge

/-- Unconditional weak-coupling chessboard `κ_gf(β)` discharge on `canonicalHaarSU2`. -/
theorem canonicalHaarSU2_chessboard_weak_coupling_kappa_discharged
    (L : FiniteLattice) {V : ℕ} (hV : 1 ≤ V) (hE : L.E = 4 * V) (hP : L.P = 6 * V)
    (isTree : Fin L.E → Prop) [DecidablePred isTree]
    (F : RootedForest L isTree)
    (hTree : (Finset.univ.filter isTree).card = V - 1)
    {ε c_p : ℝ} (hε : 0 < ε) (hcp : 0 < c_p) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      1 / smallFieldZ β L (prodHaarMeasure L.E canonicalHaarSU2) ≤
          Real.exp (kappaGaugeFixed4D V β * (V : ℝ)) ∧
        0 < (1 / 2 : ℝ) * β * ε * c_p ∧
        (1 / 2 : ℝ) * β * ε * c_p ≤ β * ε * c_p - kappaGaugeFixed4D V β :=
  chessboard_weak_coupling_kappa_discharged L hV hE hP canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 isTree F hTree hε hcp

-- 4.7 `SU2NoStapleCancellationBridge`: Unconditional weak-coupling link-defect bounds

/-- Unconditional weak-coupling single-link defect bound on `canonicalHaarSU2`
    (`β ≥ 6 / 5`, `τ = 0`, NO assumed lower bound on `‖∑ S_i‖`). -/
theorem canonicalHaarSU2_unconditional_weak_coupling_link_defect_bound
    (sp : SixStapleExternalSplit) {β : ℝ} (hβ : 6 / 5 ≤ β) :
    (jointWilsonMeasure sp β canonicalHaarSU2 (linkDefectEvent sp 0)).toReal ≤
      (∑ i : Fin 6,
          (jointWilsonMeasure sp β canonicalHaarSU2 (centralPlaqDefectEvent sp i (1 / 12))).toReal) +
        (26 / 1000 : ℝ) :=
  unconditional_weak_coupling_link_defect_bound sp hβ canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2

/-- Unconditional continuous exponential-tail single-link defect bound on `canonicalHaarSU2`
    (`0 ≤ β`, `0 < δ ≤ 1`, NO assumed lower bound on `‖∑ S_i‖`). -/
theorem canonicalHaarSU2_unconditional_weak_coupling_link_defect_exp_tail
    (sp : SixStapleExternalSplit) {β δ : ℝ} (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (jointWilsonMeasure sp β canonicalHaarSU2 (linkDefectEvent sp (1 - δ))).toReal ≤
      (∑ i : Fin 6,
          (jointWilsonMeasure sp β canonicalHaarSU2 (centralPlaqDefectEvent sp i (1 / 12))).toReal) +
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2) :=
  unconditional_weak_coupling_link_defect_exp_tail sp hβ hδ0 hδ1 canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2

/-- Unconditional volume-uniform chessboard exponential-tail link-defect bound on
    `canonicalHaarSU2` (NO assumed lower bound on `‖∑ S_i‖`). -/
theorem canonicalHaarSU2_unconditional_weak_coupling_link_defect_chessboard_exp_tail
    (sp : SixStapleExternalSplit) {β c_p κ δ : ℝ}
    (hβ : 0 ≤ β) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hchess : ∀ i : Fin 6,
      (jointWilsonMeasure sp β canonicalHaarSU2 (centralPlaqDefectEvent sp i (1 / 12))).toReal ≤
        Real.exp (-(β * c_p / 12 - κ))) :
    (jointWilsonMeasure sp β canonicalHaarSU2 (linkDefectEvent sp (1 - δ))).toReal ≤
      6 * Real.exp (-(β * c_p / 12 - κ)) +
        (4 * Real.pi / (δ * Real.sqrt δ)) * Real.exp (-5 * β * δ / 2) :=
  unconditional_weak_coupling_link_defect_chessboard_exp_tail sp hβ hδ0 hδ1 canonicalHaarSU2
    hasWeylSemicircleLaw_canonicalHaarSU2 hchess

end

end MathIR.YM.SU2CanonicalHaarWeylUnification

#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.gaussHaarSU2_eq_canonicalHaarSU2
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.map_halfTr_canonicalHaarSU2
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.hasWeylSemicircleLaw_canonicalHaarSU2
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_tilted_eq_s3Weight
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_six_staple_defect_lt_26_1000
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_2d_exact_area_law
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_su2Cap_measure_ge
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_class_weyl_angle_poincare
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_chessboard_weak_coupling_kappa_discharged
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_unconditional_weak_coupling_link_defect_bound
#print axioms MathIR.YM.SU2CanonicalHaarWeylUnification.canonicalHaarSU2_unconditional_weak_coupling_link_defect_exp_tail
