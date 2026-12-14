/-
  MathIR/YM/SU2PhysicalWilsonMeasure.lean
  ---------------------------------------
  Canonical Physical `SU(2) ≅ S³` Lie Group, Single-Link Staple Tilting Correspondence,
  and Finite-Volume 4D `SU(2)` Wilson Lattice Gauge Measure (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priority A of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  constructing the actual physical continuous `SU(2)` group and finite-volume Wilson lattice
  gauge measure directly in Mathlib, and proving the exact bridge to `ContinuousS3IntegralBridge`
  and `SU2WeylCharacterBridge`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Canonical Physical `SU(2) ≅ S³` via Unit Quaternions (`SU2`):**
     - `SU2` realized as unit quaternions `{ q : Quaternion ℝ // q.normSq = 1 }` with
       non-Abelian `Group SU2` (`inv u := star u.val`), `TopologicalSpace SU2`,
       `T2Space SU2`, `CompactSpace SU2` (via homeomorphism `su2HomeomorphSphere` to
       `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`), `IsTopologicalGroup SU2`,
       `MeasurableSpace SU2`, `BorelSpace SU2`, and canonical bi-invariant probability
       Haar measure `canonicalHaarSU2` (proved unimodular: both left- and right-invariant).
     - Explicit 4-vector coordinates `coord (u : SU2) : Fin 4 → ℝ` with `∑ μ, (coord u μ)^2 = 1`.
     - Explicit non-Abelian witness `iSU2, jSU2 : SU2` with `iSU2 * jSU2 ≠ jSU2 * iSU2`,
       and central element `negOne : SU2` (`-1 ∈ Z(SU(2))`).
     - Physical half-trace `halfTr u := u.val.re` (`(1/2) ReTr(u)`):
       * `halfTr_mem_Icc`: `-1 ≤ halfTr u ∧ halfTr u ≤ 1`
       * `halfTr_one`: `halfTr 1 = 1`
       * `halfTr_inv`: `halfTr u⁻¹ = halfTr u`
       * `halfTr_negOne_mul`: `halfTr (negOne * u) = -halfTr u`
       * `halfTr_mul_comm`: `halfTr (u * v) = halfTr (v * u)`
       * `halfTr_conj`: `halfTr (g * u * g⁻¹) = halfTr u` (exact local gauge invariance)
       * `halfTr_mul_inv_eq_dot`: `halfTr (u * v⁻¹) = ∑ μ : Fin 4, coord u μ * coord v μ`
         (exact 4-channel inner product identity for Osterwalder–Seiler reflection positivity).
  2. **Exact Quaternion Polar Decomposition, Single-Link Staple Tilting & Semicircle Bridge:**
     - For any staple sum `W : Quaternion ℝ` (`W ≠ 0`), `polarUnit W hW : SU2` satisfies
       `(u * W).re = Real.sqrt W.normSq * halfTr (u * polarUnit W hW)` (`su2_staple_polar`).
     - `su2_conditional_expect_eq_tilted`: for any left- and right-invariant probability Haar
       measure `μH : Measure SU2`,
       `∫ u, f (halfTr (u * polarUnit W hW)) * exp (β * (u * W).re) ∂μH = ∫ u, f (halfTr u) * exp ((β * √W.normSq) * halfTr u) ∂μH`.
     - Explicit `S³` hyperspherical probability measure `s3HypersphericalMeasure : Measure SU2`
       constructed as the pushforward of the product probability measure
       `((2/π) sin²θ dθ) ⊗ ((1/2) sin φ dφ) ⊗ ((1/2π) dψ)` on `[0,π] × [0,π] × [0,2π]`.
     - `hasWeylSemicircleLaw_s3HypersphericalMeasure`: proves `HasWeylSemicircleLaw` for
       `s3HypersphericalMeasure`, unifying `SU2WeylCharacter.su2WeylAvg` with the semicircle law
       `(2 / π) ∫_{-1}^1 g(x) √(1 - x²) dx`.
     - `su2_tilted_integral_eq_s3Weight` & `su2_conditional_moment_eq_s3Moment`: connects
       single-link conditional `SU(2)` Haar expectations directly to `s3Weight` and `s3Moment`
       in `ContinuousS3IntegralBridge` (and `wilsonCharCoeff` in `SU2WeylCharacterBridge`).
  3. **Finite-Volume `SU(2)` Wilson Lattice Gauge Action, Measure & Elitzur's Theorem**
     (on an arbitrary `FiniteLattice` with 4-link plaquettes; this module builds no
     concrete 4D hypercubic instance, so "4D" describes the intended application):
     - `FiniteLattice` with `V` vertices, `E` directed links, `P` oriented closed 4-plaquettes
       (`PlaqClosed`), `GaugeConfig`, `GaugeTransform`, `applyGauge`, and `plaqHolonomy`.
     - `halfTr_plaqHolonomy_gauge_invariant`: exact local gauge invariance of every plaquette trace.
     - `wilsonAction`, `wilsonBoltzmann`, `wilsonZ`, `wilsonExpect`, and normalized probability
       measure `wilsonMeasure`.
     - `wilsonBoltzmann_gauge_invariant`, `wilsonBoltzmann_pos`, `wilsonBoltzmann_bounds`,
       and strict positivity `wilsonZ_pos : 0 < wilsonZ β L μ_prod`.
     - `prodHaarMeasure`: genuine product Haar probability measure `Measure.pi (fun _ => μH)` on
       `GaugeConfig E`, proved invariant under every local gauge transformation `applyGauge g`.
     - `elitzur_single_link_expect_zero` & `elitzur_canonical_wilsonMeasure_zero`: exact
       Elitzur's theorem on the physical Wilson measure — for any non-self-loop link `e`
       (`L.src e ≠ L.dst e`), `∫ U, halfTr (U e) ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0`.

  `what_it_does_not_establish`:
  - Does NOT prove that `s3HypersphericalMeasure` is left/right `SU(2)`-invariant (i.e. does NOT
    yet prove the full 3D change-of-variables Jacobian equating `s3HypersphericalMeasure` with the
    unique Mathlib bi-invariant Haar measure `Measure.haarMeasure` on `SU2`); instead, the
    semicircle pushforward identity is packaged as `HasWeylSemicircleLaw μH` and proved
    unconditionally for `s3HypersphericalMeasure`.
  - Does NOT establish the infinite-volume (thermodynamic) limit, continuum limit, or mass gap
    of 4D `SU(2)` Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import MathIR.YM.ContinuousS3IntegralBridge
import MathIR.YM.SU2WeylCharacterBridge
import MathIR.Bridge.CompactHaarBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WeylCharacter

namespace MathIR.YM.SU2PhysicalWilson

noncomputable section

-- ============================================================================
-- Section 1: Canonical Physical `SU(2) ≅ S³` via Unit Quaternions
-- ============================================================================

/-- Canonical physical `SU(2) ≅ S³` realized as the unit quaternion group
    `{ q : Quaternion ℝ // q.normSq = 1 }`. -/
@[ext]
structure SU2 where
  val : Quaternion ℝ
  normSq_eq_one : val.normSq = 1

namespace SU2

lemma val_injective : Function.Injective SU2.val := fun _ _ h => SU2.ext h

instance : One SU2 where
  one := ⟨1, by simp⟩

instance : Mul SU2 where
  mul u v := ⟨u.val * v.val, by simp [u.normSq_eq_one, v.normSq_eq_one]⟩

instance : Inv SU2 where
  inv u := ⟨star u.val, by simp [u.normSq_eq_one]⟩

@[simp] lemma val_one : (1 : SU2).val = 1 := rfl
@[simp] lemma val_mul (u v : SU2) : (u * v).val = u.val * v.val := rfl
@[simp] lemma val_inv (u : SU2) : (u⁻¹).val = star u.val := rfl

instance : Group SU2 where
  mul_assoc a b c := SU2.ext (mul_assoc a.val b.val c.val)
  one_mul a := SU2.ext (one_mul a.val)
  mul_one a := SU2.ext (mul_one a.val)
  inv_mul_cancel a := by
    apply SU2.ext
    change star a.val * a.val = 1
    rw [Quaternion.star_mul_self, a.normSq_eq_one]
    simp

/-- Central element `-1 ∈ Z(SU(2))`. -/
def negOne : SU2 := ⟨-1, by simp⟩

@[simp] lemma val_negOne : negOne.val = (-1 : Quaternion ℝ) := rfl

lemma negOne_mul_comm (u : SU2) : negOne * u = u * negOne := by
  apply SU2.ext
  simp

lemma negOne_inv : negOne⁻¹ = negOne := by
  apply SU2.ext
  simp

lemma negOne_mul_negOne : negOne * negOne = 1 := by
  apply SU2.ext
  simp

/-- Explicit unit quaternion `i ∈ SU(2)`. -/
def iSU2 : SU2 := ⟨⟨0, 1, 0, 0⟩, by simp [Quaternion.normSq_def']⟩

/-- Explicit unit quaternion `j ∈ SU(2)`. -/
def jSU2 : SU2 := ⟨⟨0, 0, 1, 0⟩, by simp [Quaternion.normSq_def']⟩

/-- Explicit non-Abelian witness: `i * j ≠ j * i` in `SU(2)`. -/
theorem nonAbelian_witness : iSU2 * jSU2 ≠ jSU2 * iSU2 := by
  intro h
  have hval := congrArg (fun u : SU2 => u.val.imK) h
  norm_num [iSU2, jSU2] at hval

-- Topology, compactness, topological group, and Borel measurable space on `SU2`

instance : TopologicalSpace SU2 :=
  TopologicalSpace.induced SU2.val inferInstance

lemma isInducing_val : Topology.IsInducing SU2.val := ⟨rfl⟩

lemma continuous_val : Continuous SU2.val := continuous_induced_dom

instance : T2Space SU2 :=
  Topology.IsEmbedding.t2Space ⟨isInducing_val, val_injective⟩

/-- Norm of `u.val` in `Quaternion ℝ` equals `1`. -/
lemma norm_val (u : SU2) : ‖u.val‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, u.normSq_eq_one, Real.sqrt_one]

/-- Homeomorphism between `SU2` and the Euclidean unit 3-sphere
    `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`. -/
noncomputable def su2HomeomorphSphere :
    SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun u := ⟨Quaternion.linearIsometryEquivTuple u.val, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_val]⟩
  invFun x := ⟨Quaternion.linearIsometryEquivTuple.symm x.1, by
    have hnorm : ‖Quaternion.linearIsometryEquivTuple.symm x.1‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]
      have hx := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at hx
      exact hx
    rw [Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one]⟩
  left_inv u := by
    apply SU2.ext
    simp
  right_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Quaternion.linearIsometryEquivTuple.continuous.comp continuous_val
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_subtype_val

instance : CompactSpace SU2 := by
  haveI : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact su2HomeomorphSphere.symm.compactSpace

instance : SecondCountableTopology SU2 :=
  isInducing_val.secondCountableTopology

lemma continuous_star_quaternion : Continuous (star : Quaternion ℝ → Quaternion ℝ) := by
  have hstar : (star : Quaternion ℝ → Quaternion ℝ) =
      fun q => ((2 : ℝ) : Quaternion ℝ) * (q.re : Quaternion ℝ) - q := by
    funext q
    ext <;> simp [two_mul]
  rw [hstar]
  exact (continuous_const.mul (Quaternion.continuous_coe.comp Quaternion.continuous_re)).sub
    continuous_id

instance : IsTopologicalGroup SU2 where
  continuous_mul := by
    rw [continuous_induced_rng]
    exact (continuous_val.comp continuous_fst).mul (continuous_val.comp continuous_snd)
  continuous_inv := by
    rw [continuous_induced_rng]
    exact continuous_star_quaternion.comp continuous_val

instance : MeasurableSpace SU2 := borel SU2

instance : BorelSpace SU2 := ⟨rfl⟩

end SU2

/-- The entire compact group `SU(2)` as a `PositiveCompacts SU2`. -/
def su2PositiveCompactUniv : TopologicalSpace.PositiveCompacts SU2 where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by
    rw [interior_univ]
    exact ⟨1, trivial⟩

/-- Canonical bi-invariant probability Haar measure on `SU(2) ≅ S³`, constructed via
    Mathlib's `Measure.haarMeasure` normalized on `su2PositiveCompactUniv`. -/
def canonicalHaarSU2 : Measure SU2 :=
  Measure.haarMeasure su2PositiveCompactUniv

instance isProbabilityMeasure_canonicalHaarSU2 : IsProbabilityMeasure canonicalHaarSU2 := by
  constructor
  simpa [canonicalHaarSU2, su2PositiveCompactUniv] using
    Measure.haarMeasure_self (K₀ := su2PositiveCompactUniv)

instance isMulLeftInvariant_canonicalHaarSU2 : canonicalHaarSU2.IsMulLeftInvariant := by
  unfold canonicalHaarSU2
  infer_instance

/-- **Unimodularity of `SU(2)`:** the canonical left-invariant probability Haar measure
    `canonicalHaarSU2` on compact `SU(2)` is also right-invariant. -/
instance isMulRightInvariant_canonicalHaarSU2 : canonicalHaarSU2.IsMulRightInvariant := by
  constructor
  intro g
  set ν : Measure SU2 := Measure.map (fun u : SU2 => u * g) canonicalHaarSU2
  have hmeas_r : Measurable (fun u : SU2 => u * g) := (continuous_mul_const g).measurable
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas_r.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    constructor
    intro h
    have hmeas_l : Measurable (fun u : SU2 => h * u) := (continuous_const_mul h).measurable
    change Measure.map (fun u : SU2 => h * u) (Measure.map (fun u : SU2 => u * g) canonicalHaarSU2) =
      Measure.map (fun u : SU2 => u * g) canonicalHaarSU2
    rw [Measure.map_map hmeas_l hmeas_r]
    have hcomp : (fun u : SU2 => h * u) ∘ (fun u : SU2 => u * g) =
        (fun u : SU2 => u * g) ∘ (fun u : SU2 => h * u) := by
      funext u
      simp [mul_assoc]
    rw [hcomp, ← Measure.map_map hmeas_r hmeas_l,
      (measurePreserving_mul_left canonicalHaarSU2 h).map_eq]
  have hEq : canonicalHaarSU2 = ν :=
    (Measure.haarMeasure_eq_iff su2PositiveCompactUniv ν).mpr
      (by simp [su2PositiveCompactUniv])
  exact hEq.symm

-- Explicit 4-vector coordinates on `S³`

/-- Explicit 4-vector coordinates `coord u : Fin 4 → ℝ` (`(re, imI, imJ, imK)`). -/
def coord (u : SU2) : Fin 4 → ℝ :=
  ![u.val.re, u.val.imI, u.val.imJ, u.val.imK]

lemma coord_norm_sq (u : SU2) : ∑ μ : Fin 4, (coord u μ) ^ 2 = 1 := by
  rw [Fin.sum_univ_four]
  have h := u.normSq_eq_one
  rw [Quaternion.normSq_def'] at h
  simpa [coord, sq] using h

-- Physical half-trace `halfTr u = (1/2) ReTr(u) = u.val.re`

/-- Physical half-trace `halfTr u := (1/2) ReTr(u) = u.val.re`. -/
def halfTr (u : SU2) : ℝ := u.val.re

lemma continuous_halfTr : Continuous halfTr :=
  Quaternion.continuous_re.comp SU2.continuous_val

lemma measurable_halfTr : Measurable halfTr :=
  continuous_halfTr.measurable

lemma halfTr_mem_Icc (u : SU2) : -1 ≤ halfTr u ∧ halfTr u ≤ 1 := by
  have hsq : (halfTr u) ^ 2 ≤ 1 := by
    have h := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at h
    unfold halfTr
    nlinarith [sq_nonneg u.val.imI, sq_nonneg u.val.imJ, sq_nonneg u.val.imK]
  exact ⟨by nlinarith, by nlinarith⟩

@[simp] lemma halfTr_one : halfTr 1 = 1 := rfl

@[simp] lemma halfTr_inv (u : SU2) : halfTr u⁻¹ = halfTr u := by
  simp [halfTr]

@[simp] lemma halfTr_negOne_mul (u : SU2) : halfTr (SU2.negOne * u) = -halfTr u := by
  simp [halfTr, SU2.negOne]

lemma halfTr_mul_comm (u v : SU2) : halfTr (u * v) = halfTr (v * u) := by
  simp only [halfTr, SU2.val_mul, Quaternion.re_mul]
  ring

/-- Exact local gauge / conjugacy invariance of the physical half-trace:
    `halfTr (g * u * g⁻¹) = halfTr u`. -/
theorem halfTr_conj (g u : SU2) : halfTr (g * u * g⁻¹) = halfTr u := by
  rw [halfTr_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- Exact 4-channel Euclidean inner product identity:
    `halfTr (u * v⁻¹) = ∑ μ : Fin 4, coord u μ * coord v μ`. -/
theorem halfTr_mul_inv_eq_dot (u v : SU2) :
    halfTr (u * v⁻¹) = ∑ μ : Fin 4, coord u μ * coord v μ := by
  rw [Fin.sum_univ_four]
  simp only [halfTr, SU2.val_mul, SU2.val_inv, Quaternion.re_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, coord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

-- ============================================================================
-- Section 2: Quaternion Polar Decomposition & Single-Link Staple Tilting
-- ============================================================================

lemma quaternion_normSq_nonneg (W : Quaternion ℝ) : 0 ≤ W.normSq :=
  Quaternion.normSq_nonneg

lemma quaternion_normSq_pos_of_ne_zero {W : Quaternion ℝ} (hW : W ≠ 0) :
    0 < W.normSq := by
  have hge := Quaternion.normSq_nonneg (a := W)
  have hne : W.normSq ≠ 0 := by
    intro h0
    exact hW (Quaternion.normSq_eq_zero.mp h0)
  exact lt_of_le_of_ne hge hne.symm

/-- Exact quaternion polar unit `V_W = W / √(normSq W) ∈ SU(2)` for any nonzero
    staple sum `W : Quaternion ℝ`. -/
noncomputable def polarUnit (W : Quaternion ℝ) (hW : W ≠ 0) : SU2 :=
  ⟨(Real.sqrt W.normSq)⁻¹ • W, by
    have hpos : 0 < W.normSq := quaternion_normSq_pos_of_ne_zero hW
    have hsq : Real.sqrt W.normSq ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [Quaternion.normSq_smul]
    field_simp [hsq]
    rw [Real.sq_sqrt hpos.le]⟩

/-- **Exact Quaternion Polar Decomposition of the Single-Link Staple Coupling:**
    For every `u : SU2` and nonzero staple sum `W : Quaternion ℝ`,
    `(u * W).re = √(W.normSq) * halfTr (u * polarUnit W hW)`. -/
theorem su2_staple_polar (u : SU2) (W : Quaternion ℝ) (hW : W ≠ 0) :
    (u.val * W).re = Real.sqrt W.normSq * halfTr (u * polarUnit W hW) := by
  have hpos : 0 < W.normSq := quaternion_normSq_pos_of_ne_zero hW
  have hsq : Real.sqrt W.normSq ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  unfold halfTr polarUnit
  simp only [SU2.val_mul, mul_smul_comm, Quaternion.re_smul, smul_eq_mul]
  field_simp [hsq]

/-- **Exact Single-Link Conditional Haar Equivalence:**
    For any left- and right-invariant probability Haar measure `μH` on `SU2` and any nonzero
    staple sum `W : Quaternion ℝ`, right-translating by `polarUnit W hW` reduces the
    single-link conditional integral to an unshifted tilted integral with effective field
    `z = β * √(W.normSq)`. -/
theorem su2_conditional_expect_eq_tilted
    (μH : Measure SU2) [μH.IsMulRightInvariant]
    (β : ℝ) (W : Quaternion ℝ) (hW : W ≠ 0) (f : ℝ → ℝ) :
    ∫ u, f (halfTr (u * polarUnit W hW)) * Real.exp (β * (u.val * W).re) ∂μH =
      ∫ u, f (halfTr u) * Real.exp ((β * Real.sqrt W.normSq) * halfTr u) ∂μH := by
  have hrew :
      (fun u : SU2 => f (halfTr (u * polarUnit W hW)) * Real.exp (β * (u.val * W).re)) =
        fun u : SU2 =>
          (fun v : SU2 => f (halfTr v) * Real.exp ((β * Real.sqrt W.normSq) * halfTr v))
            (u * polarUnit W hW) := by
    funext u
    rw [su2_staple_polar u W hW, ← mul_assoc]
  rw [hrew]
  exact integral_mul_right_eq_self
    (fun v : SU2 => f (halfTr v) * Real.exp ((β * Real.sqrt W.normSq) * halfTr v))
    (polarUnit W hW)

-- ============================================================================
-- Section 3: Explicit `S³` Hyperspherical Measure & Weyl Semicircle Bridge
-- ============================================================================

/-- Predicate stating that a measure `μH` on `SU2` has the Wigner semicircle
    pushforward law `(2 / π) √(1 - x²) dx` on `[-1, 1]` under `halfTr`. -/
def HasWeylSemicircleLaw (μH : Measure SU2) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g →
    ∫ u, g (halfTr u) ∂μH =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2)

/-- Exact change-of-variables bridge between `SU2WeylCharacter.su2WeylAvg` on `[0, π]`
    and the semicircle integral `(2 / π) ∫_{-1}^1 g(x) √(1 - x²) dx` on `[-1, 1]`. -/
theorem su2WeylAvg_comp_cos_eq_semicircle (g : ℝ → ℝ) (hg : Continuous g) :
    su2WeylAvg (fun θ => g (Real.cos θ)) =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * Real.sqrt (1 - x ^ 2) := by
  unfold su2WeylAvg
  congr 1
  let h : ℝ → ℝ := fun x => g x * Real.sqrt (1 - x ^ 2)
  have hh_cont : Continuous h :=
    hg.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt Real.cos (-Real.sin θ) θ :=
    fun θ _ => Real.hasDerivAt_cos θ
  have hcont_deriv : ContinuousOn (fun θ => -Real.sin θ) (Set.uIcc (0 : ℝ) Real.pi) :=
    Real.continuous_sin.neg.continuousOn
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := h) (a := (0 : ℝ)) (b := Real.pi) hderiv hcont_deriv hh_cont.continuousOn
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hcomp
  have hEq :
      ∫ θ in (0 : ℝ)..Real.pi, (h ∘ Real.cos) θ * (-Real.sin θ) =
        -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have h1mc : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    simp only [Function.comp_apply, h]
    rw [h1mc, Real.sqrt_sq hsin_nn]
    ring
  rw [hEq] at hcomp
  linarith

/-- Hyperspherical parameterization `Φ : ℝ × (ℝ × ℝ) → SU2` of `S³ ≅ SU(2)`:
    `(θ, φ, ψ) ↦ (cos θ, sin θ cos φ, sin θ sin φ cos ψ, sin θ sin φ sin ψ)`. -/
noncomputable def s3Param (p : ℝ × (ℝ × ℝ)) : SU2 :=
  let θ := p.1
  let φ := p.2.1
  let ψ := p.2.2
  ⟨⟨Real.cos θ,
    Real.sin θ * Real.cos φ,
    Real.sin θ * Real.sin φ * Real.cos ψ,
    Real.sin θ * Real.sin φ * Real.sin ψ⟩, by
    simp only [Quaternion.normSq_def']
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq φ
    have h3 := Real.sin_sq_add_cos_sq ψ
    linear_combination h1 + Real.sin θ ^ 2 * h2 + Real.sin θ ^ 2 * Real.sin φ ^ 2 * h3⟩

lemma continuous_s3Param : Continuous s3Param := by
  rw [continuous_induced_rng]
  change Continuous (fun p : ℝ × (ℝ × ℝ) => (s3Param p).val)
  have h : (fun p : ℝ × (ℝ × ℝ) => (s3Param p).val) =
      fun p => Quaternion.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 ![Real.cos p.1,
           Real.sin p.1 * Real.cos p.2.1,
           Real.sin p.1 * Real.sin p.2.1 * Real.cos p.2.2,
           Real.sin p.1 * Real.sin p.2.1 * Real.sin p.2.2]) := by
    funext p
    ext <;> simp [s3Param]
  rw [h]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact Real.continuous_cos.comp continuous_fst
  · exact (Real.continuous_sin.comp continuous_fst).mul
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
  · exact ((Real.continuous_sin.comp continuous_fst).mul
      (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))
  · exact ((Real.continuous_sin.comp continuous_fst).mul
      (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_snd))

@[simp] lemma halfTr_s3Param (p : ℝ × (ℝ × ℝ)) : halfTr (s3Param p) = Real.cos p.1 := rfl

/-- Marginal probability measure `μ_θ = (2/π) sin²θ 1_{[0,π]} dθ` on `ℝ`. -/
noncomputable def s3ThetaMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).withDensity
    (fun θ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2))

/-- Marginal probability measure `μ_φ = (1/2) sin φ 1_{[0,π]} dφ` on `ℝ`. -/
noncomputable def s3PhiMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).withDensity
    (fun φ => ENNReal.ofReal ((1 / 2 : ℝ) * Real.sin φ))

/-- Marginal probability measure `μ_ψ = (1/(2π)) 1_{[0,2π]} dψ` on `ℝ`. -/
noncomputable def s3PsiMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).withDensity
    (fun _ => ENNReal.ofReal (1 / (2 * Real.pi)))

lemma integral_sin_zero_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (-Real.cos) (Real.sin φ) φ := by
    intro φ _
    simpa using (Real.hasDerivAt_cos φ).neg
  have hint : IntervalIntegrable Real.sin volume 0 Real.pi :=
    Real.continuous_sin.intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cos_pi, Real.cos_zero]
  norm_num

instance isProbabilityMeasure_s3ThetaMeasure : IsProbabilityMeasure s3ThetaMeasure := by
  constructor
  unfold s3ThetaMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : ∀ θ, 0 ≤ (2 / Real.pi) * (Real.sin θ) ^ 2 := fun θ => by positivity
  have hint : IntegrableOn (fun θ => (2 / Real.pi) * (Real.sin θ) ^ 2) (Set.Ioc 0 Real.pi) volume :=
    ((continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
    integral_sin_sq_zero_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp
  rw [h1, ENNReal.ofReal_one]

instance isProbabilityMeasure_s3PhiMeasure : IsProbabilityMeasure s3PhiMeasure := by
  constructor
  unfold s3PhiMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)),
      0 ≤ (1 / 2 : ℝ) * Real.sin φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ hφ
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc ⟨hφ.1.le, hφ.2⟩)
  have hint : IntegrableOn (fun φ => (1 / 2 : ℝ) * Real.sin φ) (Set.Ioc 0 Real.pi) volume :=
    ((continuous_const.mul Real.continuous_sin).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
    integral_sin_zero_pi]
  norm_num

instance isProbabilityMeasure_s3PsiMeasure : IsProbabilityMeasure s3PsiMeasure := by
  constructor
  unfold s3PsiMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by field_simp
  rw [h1, ENNReal.ofReal_one]

/-- Explicit `S³` hyperspherical probability measure on `SU2`, defined as the pushforward
    of `μ_θ ⊗ (μ_φ ⊗ μ_ψ)` along `s3Param`. -/
noncomputable def s3HypersphericalMeasure : Measure SU2 :=
  Measure.map s3Param (s3ThetaMeasure.prod (s3PhiMeasure.prod s3PsiMeasure))

instance isProbabilityMeasure_s3HypersphericalMeasure :
    IsProbabilityMeasure s3HypersphericalMeasure :=
  Measure.isProbabilityMeasure_map continuous_s3Param.measurable.aemeasurable

/-- **Exact Weyl Semicircle Pushforward Law for `s3HypersphericalMeasure`:**
    Integrating any continuous class function `g ∘ halfTr` against `s3HypersphericalMeasure`
    equals `(2 / π) ∫_{-1}^1 g(x) √(1 - x²) dx`. -/
theorem hasWeylSemicircleLaw_s3HypersphericalMeasure :
    HasWeylSemicircleLaw s3HypersphericalMeasure := by
  intro g hg
  rw [← su2WeylAvg_comp_cos_eq_semicircle g hg]
  unfold s3HypersphericalMeasure
  rw [integral_map (f := fun u : SU2 => g (halfTr u)) continuous_s3Param.measurable.aemeasurable
    (hg.comp continuous_halfTr).aestronglyMeasurable]
  simp only [halfTr_s3Param]
  have hprod :
      ∫ p : ℝ × (ℝ × ℝ), g (Real.cos p.1) ∂(s3ThetaMeasure.prod (s3PhiMeasure.prod s3PsiMeasure)) =
        ∫ θ : ℝ, g (Real.cos θ) ∂s3ThetaMeasure := by
    have hcomp := integral_prod (f := fun p : ℝ × (ℝ × ℝ) => g (Real.cos p.1))
      (μ := s3ThetaMeasure) (ν := s3PhiMeasure.prod s3PsiMeasure)
    have hint_θ : Integrable (fun θ => g (Real.cos θ)) s3ThetaMeasure := by
      have hbd : ∃ C, ∀ θ, ‖g (Real.cos θ)‖ ≤ C := by
        have hcomp_Icc : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
        obtain ⟨C, hC⟩ := hcomp_Icc.exists_bound_of_continuousOn hg.continuousOn
        refine ⟨C, fun θ => hC (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩⟩
      rcases hbd with ⟨C, hC⟩
      exact Integrable.of_bound (hg.comp Real.continuous_cos).aestronglyMeasurable C
        (Filter.Eventually.of_forall hC)
    have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) => g (Real.cos p.1))
        (s3ThetaMeasure.prod (s3PhiMeasure.prod s3PsiMeasure)) :=
      hint_θ.comp_fst (s3PhiMeasure.prod s3PsiMeasure)
    rw [hcomp hint_prod]
    simp [integral_const, probReal_univ]
  rw [hprod]
  unfold s3ThetaMeasure
  have hmeas_w : Measurable (fun θ : ℝ => ENNReal.ofReal ((2 / Real.pi) * (Real.sin θ) ^ 2)) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  unfold su2WeylAvg
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

-- ============================================================================
-- Section 4: Direct Bridge to `ContinuousS3IntegralBridge` & `SU2WeylCharacterBridge`
-- ============================================================================

/-- **Tilted Single-Link `SU(2)` Integral = Continuous `S³` Weight Integral:**
    For any `μH : Measure SU2` satisfying `HasWeylSemicircleLaw μH` and any continuous `g`,
    `∫ u, g (halfTr u) * exp (z * halfTr u) ∂μH = (2 / π) * ∫_{-1}^1 g(x) s3Weight z x dx`. -/
theorem su2_tilted_integral_eq_s3Weight
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    (z : ℝ) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ u, g (halfTr u) * Real.exp (z * halfTr u) ∂μH =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * s3Weight z x := by
  have hcont : Continuous (fun x => g x * Real.exp (z * x)) :=
    hg.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h := hLaw (fun x => g x * Real.exp (z * x)) hcont
  simpa [s3Weight, mul_assoc] using h

/-- **Exact Moment Correspondence (`SU(2)` Haar ↔ `ContinuousS3IntegralBridge.s3Moment`):**
    `∫ u, (halfTr u)^k * exp (z * halfTr u) ∂μH = (2 / π) * s3Moment z k`. -/
theorem su2_tilted_moment_eq_s3Moment
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH)
    (z : ℝ) (k : ℕ) :
    ∫ u, (halfTr u) ^ k * Real.exp (z * halfTr u) ∂μH =
      (2 / Real.pi) * s3Moment z k := by
  simpa [s3Moment] using su2_tilted_integral_eq_s3Weight μH hLaw z (fun x => x ^ k) (continuous_pow k)

/-- **Exact Single-Link Conditional Moment with Physical Staple `W`:**
    Combines quaternion polar decomposition (`su2_staple_polar`), right Haar invariance
    (`su2_conditional_expect_eq_tilted`), and `HasWeylSemicircleLaw` to identify the
    physical `SU(2)` single-link conditional integral with `s3Weight` at effective field
    `z = β * √(W.normSq)`. -/
theorem su2_conditional_staple_eq_s3Weight
    (μH : Measure SU2) [μH.IsMulRightInvariant] (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (W : Quaternion ℝ) (hW : W ≠ 0) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ u, g (halfTr (u * polarUnit W hW)) * Real.exp (β * (u.val * W).re) ∂μH =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, g x * s3Weight (β * Real.sqrt W.normSq) x := by
  rw [su2_conditional_expect_eq_tilted μH β W hW g,
    su2_tilted_integral_eq_s3Weight μH hLaw (β * Real.sqrt W.normSq) g hg]

/-- **Normalized Single-Link Conditional Expectation Equals Tilted Semicircle Expectation:**
    The normalization factor `2 / π` cancels exactly between numerator and denominator. -/
theorem su2_conditional_ratio_eq_s3_ratio
    (μH : Measure SU2) [μH.IsMulRightInvariant] (hLaw : HasWeylSemicircleLaw μH)
    (β : ℝ) (W : Quaternion ℝ) (hW : W ≠ 0) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ u, g (halfTr (u * polarUnit W hW)) * Real.exp (β * (u.val * W).re) ∂μH) /
        (∫ u, Real.exp (β * (u.val * W).re) ∂μH) =
      (∫ x in (-1 : ℝ)..1, g x * s3Weight (β * Real.sqrt W.normSq) x) /
        s3Moment (β * Real.sqrt W.normSq) 0 := by
  rw [su2_conditional_staple_eq_s3Weight μH hLaw β W hW g hg]
  have hden := su2_conditional_staple_eq_s3Weight μH hLaw β W hW (fun _ => 1) continuous_const
  simp only [one_mul] at hden
  rw [hden]
  have hpi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  have hrew : (∫ x in (-1 : ℝ)..1, s3Weight (β * Real.sqrt W.normSq) x) =
      s3Moment (β * Real.sqrt W.normSq) 0 := by
    simp [s3Moment]
  rw [hrew]
  exact mul_div_mul_left _ _ hpi

/-- **Direct Bridge to `SU2WeylCharacterBridge.wilsonCharCoeff`:**
    `∫ u, exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0`. -/
theorem su2_boltzmann_integral_eq_wilsonCharCoeff_zero
    (μH : Measure SU2) (hLaw : HasWeylSemicircleLaw μH) (β : ℝ) :
    ∫ u, Real.exp (β * halfTr u) ∂μH = wilsonCharCoeff β 0 := by
  have hcont : Continuous (fun x : ℝ => Real.exp (β * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h1 := hLaw (fun x => Real.exp (β * x)) hcont
  have h2 := su2WeylAvg_comp_cos_eq_semicircle (fun x => Real.exp (β * x)) hcont
  rw [h1, ← h2]
  simp [wilsonCharCoeff, su2Char]

-- ============================================================================
-- Section 5: Actual Finite-Volume 4D `SU(2)` Wilson Lattice Gauge Measure
-- ============================================================================

/-- Finite oriented lattice with `V` vertices, `E` directed links, and `P` closed
    4-link plaquettes (modeling any finite 4D hypercubic lattice `Λ ⊂ a ℤ⁴`). -/
structure FiniteLattice where
  V : ℕ
  E : ℕ
  P : ℕ
  src : Fin E → Fin V
  dst : Fin E → Fin V
  plaqEdges : Fin P → Fin 4 → Fin E
  plaqSigns : Fin P → Fin 4 → Bool
  plaqClosed : ∀ p : Fin P,
    (if plaqSigns p 0 then dst (plaqEdges p 0) else src (plaqEdges p 0)) =
      (if plaqSigns p 1 then src (plaqEdges p 1) else dst (plaqEdges p 1)) ∧
    (if plaqSigns p 1 then dst (plaqEdges p 1) else src (plaqEdges p 1)) =
      (if plaqSigns p 2 then src (plaqEdges p 2) else dst (plaqEdges p 2)) ∧
    (if plaqSigns p 2 then dst (plaqEdges p 2) else src (plaqEdges p 2)) =
      (if plaqSigns p 3 then src (plaqEdges p 3) else dst (plaqEdges p 3)) ∧
    (if plaqSigns p 3 then dst (plaqEdges p 3) else src (plaqEdges p 3)) =
      (if plaqSigns p 0 then src (plaqEdges p 0) else dst (plaqEdges p 0))

/-- Lattice gauge field configuration `U : Fin E → SU2`. -/
abbrev GaugeConfig (E : ℕ) := Fin E → SU2

/-- Local gauge transformation `g : Fin V → SU2`. -/
abbrev GaugeTransform (V : ℕ) := Fin V → SU2

/-- Local gauge transformation action `(g · U)_e = g(src e) U_e g(dst e)⁻¹`. -/
def applyGauge (L : FiniteLattice) (g : GaugeTransform L.V) (U : GaugeConfig L.E) :
    GaugeConfig L.E :=
  fun e => g (L.src e) * U e * (g (L.dst e))⁻¹

/-- Oriented link variable `U_e` (if `s = true`) or `U_e⁻¹` (if `s = false`). -/
def orientedLink {E : ℕ} (U : GaugeConfig E) (e : Fin E) (s : Bool) : SU2 :=
  if s then U e else (U e)⁻¹

/-- Start vertex of an oriented edge `(e, s)`. -/
def orientedStart (L : FiniteLattice) (e : Fin L.E) (s : Bool) : Fin L.V :=
  if s then L.src e else L.dst e

/-- End vertex of an oriented edge `(e, s)`. -/
def orientedEnd (L : FiniteLattice) (e : Fin L.E) (s : Bool) : Fin L.V :=
  if s then L.dst e else L.src e

lemma orientedLink_applyGauge (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) (e : Fin L.E) (s : Bool) :
    orientedLink (applyGauge L g U) e s =
      g (orientedStart L e s) * orientedLink U e s * (g (orientedEnd L e s))⁻¹ := by
  cases s with
  | true =>
    simp [orientedLink, applyGauge, orientedStart, orientedEnd]
  | false =>
    simp [orientedLink, applyGauge, orientedStart, orientedEnd, mul_assoc]

/-- Ordered 4-link plaquette holonomy `U_p = U_{e₀}^{s₀} U_{e₁}^{s₁} U_{e₂}^{s₂} U_{e₃}^{s₃}`. -/
def plaqHolonomy (L : FiniteLattice) (U : GaugeConfig L.E) (p : Fin L.P) : SU2 :=
  orientedLink U (L.plaqEdges p 0) (L.plaqSigns p 0) *
  orientedLink U (L.plaqEdges p 1) (L.plaqSigns p 1) *
  orientedLink U (L.plaqEdges p 2) (L.plaqSigns p 2) *
  orientedLink U (L.plaqEdges p 3) (L.plaqSigns p 3)

/-- Plaquette holonomy transforms covariantly by conjugation at its basepoint vertex `v₀`. -/
theorem plaqHolonomy_applyGauge (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) (p : Fin L.P) :
    plaqHolonomy L (applyGauge L g U) p =
      g (orientedStart L (L.plaqEdges p 0) (L.plaqSigns p 0)) *
        plaqHolonomy L U p *
        (g (orientedStart L (L.plaqEdges p 0) (L.plaqSigns p 0)))⁻¹ := by
  rcases L.plaqClosed p with ⟨h01, h12, h23, h30⟩
  change orientedEnd L (L.plaqEdges p 0) (L.plaqSigns p 0) =
      orientedStart L (L.plaqEdges p 1) (L.plaqSigns p 1) at h01
  change orientedEnd L (L.plaqEdges p 1) (L.plaqSigns p 1) =
      orientedStart L (L.plaqEdges p 2) (L.plaqSigns p 2) at h12
  change orientedEnd L (L.plaqEdges p 2) (L.plaqSigns p 2) =
      orientedStart L (L.plaqEdges p 3) (L.plaqSigns p 3) at h23
  change orientedEnd L (L.plaqEdges p 3) (L.plaqSigns p 3) =
      orientedStart L (L.plaqEdges p 0) (L.plaqSigns p 0) at h30
  unfold plaqHolonomy
  rw [orientedLink_applyGauge, orientedLink_applyGauge,
      orientedLink_applyGauge, orientedLink_applyGauge]
  rw [h01, h12, h23, h30]
  group

/-- **Exact Local Gauge Invariance of Every Plaquette Trace:**
    `halfTr (plaqHolonomy L (applyGauge L g U) p) = halfTr (plaqHolonomy L U p)`. -/
theorem halfTr_plaqHolonomy_gauge_invariant (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) (p : Fin L.P) :
    halfTr (plaqHolonomy L (applyGauge L g U) p) = halfTr (plaqHolonomy L U p) := by
  rw [plaqHolonomy_applyGauge, halfTr_conj]

/-- Physical Wilson lattice gauge action `S_W(β, U) = β ∑_p (1/2) ReTr(U_p)`. -/
def wilsonAction (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) : ℝ :=
  β * ∑ p : Fin L.P, halfTr (plaqHolonomy L U p)

/-- Unnormalized physical Wilson Boltzmann weight `exp(S_W(β, U))`. -/
noncomputable def wilsonBoltzmann (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) : ℝ :=
  Real.exp (wilsonAction β L U)

theorem wilsonAction_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (U : GaugeConfig L.E) :
    wilsonAction β L (applyGauge L g U) = wilsonAction β L U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  exact halfTr_plaqHolonomy_gauge_invariant L g U p

/-- **Exact Local Gauge Invariance of the Physical Wilson Boltzmann Weight:** -/
theorem wilsonBoltzmann_gauge_invariant (β : ℝ) (L : FiniteLattice)
    (g : GaugeTransform L.V) (U : GaugeConfig L.E) :
    wilsonBoltzmann β L (applyGauge L g U) = wilsonBoltzmann β L U := by
  unfold wilsonBoltzmann
  rw [wilsonAction_gauge_invariant]

theorem wilsonBoltzmann_pos (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) :
    0 < wilsonBoltzmann β L U :=
  Real.exp_pos _

/-- Uniform two-sided bounds on the physical Wilson Boltzmann weight for all `β : ℝ`:
    `exp(-|β| * P) ≤ wilsonBoltzmann β L U ≤ exp(|β| * P)`. -/
theorem wilsonBoltzmann_bounds (β : ℝ) (L : FiniteLattice) (U : GaugeConfig L.E) :
    Real.exp (-|β| * (L.P : ℝ)) ≤ wilsonBoltzmann β L U ∧
      wilsonBoltzmann β L U ≤ Real.exp (|β| * (L.P : ℝ)) := by
  have hsum_abs : |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)| ≤ (L.P : ℝ) := by
    calc
      |∑ p : Fin L.P, halfTr (plaqHolonomy L U p)|
        ≤ ∑ p : Fin L.P, |halfTr (plaqHolonomy L U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin L.P, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h := halfTr_mem_Icc (plaqHolonomy L U p)
          exact abs_le.mpr h
      _ = (L.P : ℝ) := by simp
  have hact : |wilsonAction β L U| ≤ |β| * (L.P : ℝ) := by
    unfold wilsonAction
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
  have hle := abs_le.mp hact
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [hle.1])
  · exact Real.exp_le_exp.mpr hle.2

/-- Nonnegative-coupling specialization of `wilsonBoltzmann_bounds`:
    for `0 ≤ β`, `exp(-β * P) ≤ wilsonBoltzmann β L U ≤ exp(β * P)`. -/
theorem wilsonBoltzmann_bounds_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (L : FiniteLattice) (U : GaugeConfig L.E) :
    Real.exp (-β * (L.P : ℝ)) ≤ wilsonBoltzmann β L U ∧
      wilsonBoltzmann β L U ≤ Real.exp (β * (L.P : ℝ)) := by
  simpa [abs_of_nonneg hβ] using wilsonBoltzmann_bounds β L U

lemma continuous_orientedLink {E : ℕ} (e : Fin E) (s : Bool) :
    Continuous (fun U : GaugeConfig E => orientedLink U e s) := by
  cases s with
  | true => exact continuous_apply e
  | false => exact (continuous_apply e).inv

lemma continuous_plaqHolonomy (L : FiniteLattice) (p : Fin L.P) :
    Continuous (fun U : GaugeConfig L.E => plaqHolonomy L U p) :=
  (((continuous_orientedLink _ _).mul (continuous_orientedLink _ _)).mul
    (continuous_orientedLink _ _)).mul (continuous_orientedLink _ _)

lemma continuous_wilsonBoltzmann (β : ℝ) (L : FiniteLattice) :
    Continuous (wilsonBoltzmann β L) := by
  unfold wilsonBoltzmann wilsonAction
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_halfTr.comp (continuous_plaqHolonomy L p)

/-- Physical finite-volume Wilson partition function `Z_{β,L} = ∫ exp(S_W(β, U)) dμ_prod(U)`. -/
noncomputable def wilsonZ (β : ℝ) (L : FiniteLattice) (μ_prod : Measure (GaugeConfig L.E)) : ℝ :=
  ∫ U, wilsonBoltzmann β L U ∂μ_prod

/-- Physical finite-volume Wilson expectation `⟨f⟩_{β,L} = Z_{β,L}⁻¹ ∫ f(U) exp(S_W(β, U)) dμ_prod(U)`. -/
noncomputable def wilsonExpect (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) (f : GaugeConfig L.E → ℝ) : ℝ :=
  (wilsonZ β L μ_prod)⁻¹ * ∫ U, f U * wilsonBoltzmann β L U ∂μ_prod

/-- Strict positivity of the physical Wilson partition function `Z_{β,L} > 0`
    for every probability measure `μ_prod` on `GaugeConfig L.E`. -/
theorem wilsonZ_pos (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    0 < wilsonZ β L μ_prod := by
  have hint_const : Integrable (fun _ : GaugeConfig L.E => Real.exp (-|β| * (L.P : ℝ))) μ_prod :=
    integrable_const _
  have hint_w : Integrable (wilsonBoltzmann β L) μ_prod := by
    refine Integrable.of_bound (continuous_wilsonBoltzmann β L).measurable.aestronglyMeasurable
      (Real.exp (|β| * (L.P : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann_pos β L U)]
    exact (wilsonBoltzmann_bounds β L U).2
  have hle : Real.exp (-|β| * (L.P : ℝ)) ≤ wilsonZ β L μ_prod := by
    have h := integral_mono hint_const hint_w (fun U => (wilsonBoltzmann_bounds β L U).1)
    simpa [wilsonZ, integral_const, probReal_univ] using h
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Normalized finite-volume physical Wilson probability measure on `GaugeConfig L.E`. -/
noncomputable def wilsonMeasure (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) : Measure (GaugeConfig L.E) :=
  (ENNReal.ofReal (wilsonZ β L μ_prod))⁻¹ •
    μ_prod.withDensity (fun U => ENNReal.ofReal (wilsonBoltzmann β L U))

instance isProbabilityMeasure_wilsonMeasure (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod] :
    IsProbabilityMeasure (wilsonMeasure β L μ_prod) := by
  constructor
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint_w : Integrable (wilsonBoltzmann β L) μ_prod := by
    refine Integrable.of_bound (continuous_wilsonBoltzmann β L).measurable.aestronglyMeasurable
      (Real.exp (|β| * (L.P : ℝ))) (Filter.Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann_pos β L U)]
    exact (wilsonBoltzmann_bounds β L U).2
  rw [← ofReal_integral_eq_lintegral_ofReal hint_w
    (Filter.Eventually.of_forall fun U => (wilsonBoltzmann_pos β L U).le)]
  change (ENNReal.ofReal (wilsonZ β L μ_prod))⁻¹ * ENNReal.ofReal (wilsonZ β L μ_prod) = 1
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top

/-- Integration against the normalized probability measure `wilsonMeasure β L μ_prod`
    agrees identically with `wilsonExpect β L μ_prod`. -/
theorem integral_wilsonMeasure_eq_wilsonExpect (β : ℝ) (L : FiniteLattice)
    (μ_prod : Measure (GaugeConfig L.E)) [IsProbabilityMeasure μ_prod]
    (f : GaugeConfig L.E → ℝ) :
    ∫ U, f U ∂(wilsonMeasure β L μ_prod) = wilsonExpect β L μ_prod f := by
  have hZpos : 0 < wilsonZ β L μ_prod := wilsonZ_pos β L μ_prod
  unfold wilsonMeasure wilsonExpect
  rw [integral_smul_measure]
  have hmeas_w : Measurable (fun U : GaugeConfig L.E => ENNReal.ofReal (wilsonBoltzmann β L U)) :=
    (continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (wilsonBoltzmann_pos β L U).le, mul_comm]

-- Product Haar measure on `GaugeConfig E` and gauge invariance

/-- Product Haar probability measure `∏_{e ∈ E} dH(U_e)` on `GaugeConfig E = Fin E → SU2`. -/
noncomputable def prodHaarMeasure (E : ℕ) (μH : Measure SU2) : Measure (GaugeConfig E) :=
  Measure.pi (fun _ : Fin E => μH)

instance isProbabilityMeasure_prodHaarMeasure (E : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] : IsProbabilityMeasure (prodHaarMeasure E μH) := by
  unfold prodHaarMeasure
  infer_instance

/-- Each single-link conjugation/translation `u ↦ a * u * b⁻¹` preserves a bi-invariant
    Haar measure `μH` on `SU2`. -/
lemma measurePreserving_mul_left_mul_right (μH : Measure SU2)
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] (a b : SU2) :
    MeasurePreserving (fun u : SU2 => a * u * b⁻¹) μH μH := by
  have hL : MeasurePreserving (fun u : SU2 => a * u) μH μH :=
    measurePreserving_mul_left μH a
  have hR : MeasurePreserving (fun u : SU2 => u * b⁻¹) μH μH :=
    measurePreserving_mul_right μH b⁻¹
  exact hR.comp hL

/-- **Local Gauge Invariance of the Product Haar Measure `prodHaarMeasure`:**
    Every local gauge transformation `applyGauge L g` preserves `prodHaarMeasure L.E μH`. -/
theorem measurePreserving_applyGauge (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (g : GaugeTransform L.V) :
    MeasurePreserving (applyGauge L g) (prodHaarMeasure L.E μH) (prodHaarMeasure L.E μH) := by
  unfold applyGauge prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin L.E => μH) (fun _ : Fin L.E => μH)
    (fun e => measurePreserving_mul_left_mul_right μH (g (L.src e)) (g (L.dst e)))

/-- **Exact Elitzur's Theorem on the Physical Finite-Volume `SU(2)` Wilson Measure:**
    For any link `e` with distinct endpoints (`L.src e ≠ L.dst e`), flipping the local gauge
    transformation at `v = L.src e` by the central element `-1 ∈ Z(SU(2))` sends
    `U e ↦ -U e` while leaving the Wilson Boltzmann weight and product Haar measure
    invariant; hence the physical Wilson expectation of `halfTr (U e)` is identically `0`. -/
theorem elitzur_single_link_expect_zero
    (β : ℝ) (L : FiniteLattice) (μH : Measure SU2)
    [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (e : Fin L.E) (hne : L.src e ≠ L.dst e) :
    wilsonExpect β L (prodHaarMeasure L.E μH) (fun U => halfTr (U e)) = 0 := by
  let g : GaugeTransform L.V := fun v => if v = L.src e then SU2.negOne else 1
  have hmp := measurePreserving_applyGauge L μH g
  have he : ∀ U : GaugeConfig L.E,
      halfTr ((applyGauge L g U) e) = -halfTr (U e) := by
    intro U
    have hsrc : g (L.src e) = SU2.negOne := by simp [g]
    have hdst : g (L.dst e) = 1 := by simp [g, hne.symm]
    simp only [applyGauge, hsrc, hdst, inv_one, mul_one, halfTr_negOne_mul]
  have hF_cont : Continuous (fun U : GaugeConfig L.E => halfTr (U e) * wilsonBoltzmann β L U) :=
    (continuous_halfTr.comp (continuous_apply e)).mul (continuous_wilsonBoltzmann β L)
  have hint_eq :
      ∫ U, halfTr (U e) * wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) =
        ∫ U, halfTr ((applyGauge L g U) e) * wilsonBoltzmann β L (applyGauge L g U)
          ∂(prodHaarMeasure L.E μH) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hF_cont.measurable.aestronglyMeasurable
  have hneg :
      ∫ U, halfTr (U e) * wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) =
        -(∫ U, halfTr (U e) * wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH)) := by
    have hfun :
        (fun U : GaugeConfig L.E =>
          halfTr ((applyGauge L g U) e) * wilsonBoltzmann β L (applyGauge L g U)) =
          fun U : GaugeConfig L.E => -(halfTr (U e) * wilsonBoltzmann β L U) := by
      funext U
      rw [he U, wilsonBoltzmann_gauge_invariant]
      ring
    conv_lhs => rw [hint_eq, hfun, integral_neg]
  have hzero : ∫ U, halfTr (U e) * wilsonBoltzmann β L U ∂(prodHaarMeasure L.E μH) = 0 := by
    linarith
  unfold wilsonExpect
  rw [hzero, mul_zero]

/-- **Elitzur's Theorem Instantiated on the Canonical Bi-Invariant `SU(2)` Haar Measure:** -/
theorem elitzur_canonical_wilsonMeasure_zero
    (β : ℝ) (L : FiniteLattice) (e : Fin L.E) (hne : L.src e ≠ L.dst e) :
    ∫ U, halfTr (U e) ∂(wilsonMeasure β L (prodHaarMeasure L.E canonicalHaarSU2)) = 0 := by
  rw [integral_wilsonMeasure_eq_wilsonExpect]
  exact elitzur_single_link_expect_zero β L canonicalHaarSU2 e hne

end

end MathIR.YM.SU2PhysicalWilson

#print axioms MathIR.YM.SU2PhysicalWilson.SU2.nonAbelian_witness
#print axioms MathIR.YM.SU2PhysicalWilson.isMulRightInvariant_canonicalHaarSU2
#print axioms MathIR.YM.SU2PhysicalWilson.halfTr_conj
#print axioms MathIR.YM.SU2PhysicalWilson.halfTr_mul_inv_eq_dot
#print axioms MathIR.YM.SU2PhysicalWilson.su2_staple_polar
#print axioms MathIR.YM.SU2PhysicalWilson.su2_conditional_expect_eq_tilted
#print axioms MathIR.YM.SU2PhysicalWilson.hasWeylSemicircleLaw_s3HypersphericalMeasure
#print axioms MathIR.YM.SU2PhysicalWilson.su2_tilted_integral_eq_s3Weight
#print axioms MathIR.YM.SU2PhysicalWilson.su2_conditional_ratio_eq_s3_ratio
#print axioms MathIR.YM.SU2PhysicalWilson.halfTr_plaqHolonomy_gauge_invariant
#print axioms MathIR.YM.SU2PhysicalWilson.wilsonBoltzmann_gauge_invariant
#print axioms MathIR.YM.SU2PhysicalWilson.wilsonZ_pos
#print axioms MathIR.YM.SU2PhysicalWilson.integral_wilsonMeasure_eq_wilsonExpect
#print axioms MathIR.YM.SU2PhysicalWilson.measurePreserving_applyGauge
#print axioms MathIR.YM.SU2PhysicalWilson.elitzur_single_link_expect_zero
#print axioms MathIR.YM.SU2PhysicalWilson.elitzur_canonical_wilsonMeasure_zero
