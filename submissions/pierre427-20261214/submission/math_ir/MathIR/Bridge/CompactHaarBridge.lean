/-
  MathIR/Bridge/CompactHaarBridge.lean
  ------------------------------------
  Phase 7: Continuous Compact-Group Haar Measure & Character Orthogonality Bridge.

  Bridges the finite-group Haar averaging invariance in `MathIR/Bridge/GroupComplexBridge.lean`
  to continuous compact topological groups equipped with a left-invariant probability Haar
  measure `μ : Measure G` (`[IsMulLeftInvariant μ] [IsProbabilityMeasure μ]`):

    1. Continuous Compact-Group Haar Probability Left-Invariance:
       - `haar_integral_mul_left`: left translation invariance of the Bochner integral
         `∫ x, f (g * x) ∂μ = ∫ x, f x ∂μ` (for any real normed space `E`, including `ℝ` and `ℂ`).
       - `haar_l2_inner_mul_left`: left translation invariance of the real `L²(μ)` inner product
         `∫ x, f (g * x) * h (g * x) ∂μ = ∫ x, f x * h x ∂μ`.
       - `haar_l2_inner_mul_left_complex`: left translation invariance of the complex Hermitian
         `L²(μ)` inner product `∫ x, star (f (g * x)) * h (g * x) ∂μ = ∫ x, star (f x) * h x ∂μ`.

    2. Continuous Haar Variance / Cauchy–Schwarz / Projection Contraction:
       - `haar_variance_eq`: `∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2`.
       - `haar_avg_sq_le_avg_sq`: `(∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ`.

    3. Exact Character Orthogonality on Compact Groups (1D Continuous Representations):
       - `haar_char_integral_eq_zero_of_nontrivial`: for any `χ : G →* ℂ` with `∃ h, χ h ≠ 1`,
         `∫ x, χ x ∂μ = 0`.
       - `haar_real_char_integral_eq_zero_of_nontrivial`: real-valued version for `χ : G →* ℝ`.
       - `haar_char_orthogonality`: for unitary characters `χ₁ χ₂ : G →* ℂ`
         (`∀ x, star (χ₁ x) * χ₁ x = 1`) with `∃ h, χ₁ h ≠ χ₂ h`,
         `∫ x, star (χ₁ x) * χ₂ x ∂μ = 0`.
       - `haar_char_self_inner`: for any unitary character `χ : G →* ℂ`,
         `∫ x, star (χ x) * χ x ∂μ = 1`.

    4. Discrete Specialization Bridge:
       - `discreteUniformHaar`: normalized counting measure `(Fintype.card G : ENNReal)⁻¹ • Measure.count`
         on any finite group `G` (`[Fintype G] [Nonempty G] [DiscreteMeasurableSpace G]`).
       - `isProbabilityMeasure_discreteUniformHaar` and `isMulLeftInvariant_discreteUniformHaar`.
       - `integral_discreteUniformHaar`: identifies `∫ x, f x ∂(discreteUniformHaar G)` with
         `(∑ x : G, f x) / (Fintype.card G : ℝ)`.
       - `finite_haar_left_invariant_of_continuous`: recovers the exact finite-group Haar
         averaging identity of `GroupComplexBridge.finite_haar_left_invariant` as a specialization
         of the continuous Haar theorem.
-/

import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Complex.Basic
import MathIR.Bridge.GroupComplexBridge

open scoped BigOperators ENNReal
open MeasureTheory

namespace MathIR.Bridge.CompactHaar

-- ============================================================================
-- 1. Continuous Compact-Group Haar Left-Invariance & Character Orthogonality
-- ============================================================================

section LeftInvariantHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant]

/-- Continuous Haar left-invariance of the Bochner integral on a topological group `G`
    with Borel σ-algebra and left-invariant measure `μ`. -/
theorem haar_integral_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : G → E) (g : G) :
    ∫ x, f (g * x) ∂μ = ∫ x, f x ∂μ :=
  integral_mul_left_eq_self f g

/-- Left translation preserves the real `L²(μ)` inner product. -/
theorem haar_l2_inner_mul_left (f h : G → ℝ) (g : G) :
    ∫ x, f (g * x) * h (g * x) ∂μ = ∫ x, f x * h x ∂μ :=
  haar_integral_mul_left μ (fun x => f x * h x) g

/-- Left translation preserves the complex Hermitian `L²(μ)` inner product. -/
theorem haar_l2_inner_mul_left_complex (f h : G → ℂ) (g : G) :
    ∫ x, star (f (g * x)) * h (g * x) ∂μ = ∫ x, star (f x) * h x ∂μ :=
  haar_integral_mul_left μ (fun x => star (f x) * h x) g

/-- Exact orthogonality of any non-trivial 1D complex character `χ : G →* ℂ`
    against the trivial character: if `∃ h, χ h ≠ 1`, then `∫ x, χ x ∂μ = 0`. -/
theorem haar_char_integral_eq_zero_of_nontrivial (χ : G →* ℂ)
    (hne : ∃ h : G, χ h ≠ 1) :
    ∫ x, χ x ∂μ = 0 := by
  rcases hne with ⟨h, hh⟩
  have hmul : χ h * ∫ x, χ x ∂μ = ∫ x, χ x ∂μ := by
    calc
      χ h * ∫ x, χ x ∂μ = ∫ x, χ h * χ x ∂μ := (integral_const_mul (χ h) (fun x => χ x)).symm
      _ = ∫ x, χ (h * x) ∂μ := by simp_rw [map_mul]
      _ = ∫ x, χ x ∂μ := haar_integral_mul_left μ (fun x => χ x) h
  have hsub : (χ h - 1) * ∫ x, χ x ∂μ = 0 := by
    calc
      (χ h - 1) * ∫ x, χ x ∂μ = χ h * ∫ x, χ x ∂μ - ∫ x, χ x ∂μ := by ring
      _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hh)

/-- Real-valued specialization: any non-trivial real character `χ : G →* ℝ`
    has zero Haar integral. -/
theorem haar_real_char_integral_eq_zero_of_nontrivial (χ : G →* ℝ)
    (hne : ∃ h : G, χ h ≠ 1) :
    ∫ x, χ x ∂μ = 0 := by
  rcases hne with ⟨h, hh⟩
  have hmul : χ h * ∫ x, χ x ∂μ = ∫ x, χ x ∂μ := by
    calc
      χ h * ∫ x, χ x ∂μ = ∫ x, χ h * χ x ∂μ := (integral_const_mul (χ h) (fun x => χ x)).symm
      _ = ∫ x, χ (h * x) ∂μ := by simp_rw [map_mul]
      _ = ∫ x, χ x ∂μ := haar_integral_mul_left μ (fun x => χ x) h
  have hsub : (χ h - 1) * ∫ x, χ x ∂μ = 0 := by
    calc
      (χ h - 1) * ∫ x, χ x ∂μ = χ h * ∫ x, χ x ∂μ - ∫ x, χ x ∂μ := by ring
      _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hh)

/-- Exact character orthogonality for distinct unitary characters `χ₁, χ₂ : G →* ℂ`:
    if `∀ x, star (χ₁ x) * χ₁ x = 1` and `∃ h, χ₁ h ≠ χ₂ h`, then
    `∫ x, star (χ₁ x) * χ₂ x ∂μ = 0`. -/
theorem haar_char_orthogonality (χ₁ χ₂ : G →* ℂ)
    (hunit : ∀ x : G, star (χ₁ x) * χ₁ x = 1)
    (hne : ∃ h : G, χ₁ h ≠ χ₂ h) :
    ∫ x, star (χ₁ x) * χ₂ x ∂μ = 0 := by
  let ψ : G →* ℂ :=
    { toFun := fun x => star (χ₁ x) * χ₂ x
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, star_mul]
        ring }
  have hψne : ∃ h : G, ψ h ≠ 1 := by
    rcases hne with ⟨h, hh⟩
    refine ⟨h, ?_⟩
    intro heq
    apply hh
    have h1 : χ₁ h * (star (χ₁ h) * χ₂ h) = χ₁ h * 1 := congrArg (fun z => χ₁ h * z) heq
    have h2 : χ₁ h * star (χ₁ h) = 1 := by
      rw [mul_comm]
      exact hunit h
    calc
      χ₁ h = χ₁ h * 1 := (mul_one _).symm
      _ = χ₁ h * (star (χ₁ h) * χ₂ h) := h1.symm
      _ = (χ₁ h * star (χ₁ h)) * χ₂ h := (mul_assoc _ _ _).symm
      _ = 1 * χ₂ h := by rw [h2]
      _ = χ₂ h := one_mul _
  exact haar_char_integral_eq_zero_of_nontrivial μ ψ hψne

end LeftInvariantHaar

-- ============================================================================
-- 2. Continuous Haar Variance / Cauchy–Schwarz / Projection Contraction
-- ============================================================================

section ProbabilityHaar

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- Continuous Haar variance identity:
    `∫ (f - ∫ f dμ)² dμ = (∫ f² dμ) - (∫ f dμ)²`. -/
theorem haar_variance_eq (f : G → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ = (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 := by
  set m : ℝ := ∫ y, f y ∂μ
  have hexpand : (fun x => (f x - m) ^ 2) = fun x => ((f x) ^ 2 - (2 * m) * f x) + m ^ 2 := by
    funext x
    ring
  rw [hexpand]
  have hcm : Integrable (fun x => (2 * m) * f x) μ := hf.const_mul (2 * m)
  have hsub : Integrable (fun x => (f x) ^ 2 - (2 * m) * f x) μ := hf2.sub hcm
  have hconst : Integrable (fun _ : G => m ^ 2) μ := integrable_const (m ^ 2)
  rw [integral_add hsub hconst, integral_sub hf2 hcm, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  ring

/-- Continuous Haar Jensen / Cauchy–Schwarz inequality (projection contraction):
    for any `f ∈ L²(μ)` on a probability Haar space, `(∫ f dμ)² ≤ ∫ f² dμ`. -/
theorem haar_avg_sq_le_avg_sq (f : G → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  have hnonneg : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f x - ∫ y, f y ∂μ))
  rw [haar_variance_eq μ f hf hf2] at hnonneg
  linarith

/-- Normalization of a unitary character in `L²(μ)`: `∫ x, star (χ x) * χ x ∂μ = 1`. -/
theorem haar_char_self_inner [Group G] (χ : G →* ℂ)
    (hunit : ∀ x : G, star (χ x) * χ x = 1) :
    ∫ x, star (χ x) * χ x ∂μ = 1 := by
  simp_rw [hunit]
  rw [integral_const, probReal_univ, one_smul]

end ProbabilityHaar

-- ============================================================================
-- 3. Discrete Specialization Bridge (Unifying `GroupComplexBridge`)
-- ============================================================================

section DiscreteSpecialization

variable {G : Type*} [Group G] [Fintype G] [Nonempty G]
  [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The discrete uniform probability Haar measure on any finite nonempty group `G`. -/
noncomputable def discreteUniformHaar (G : Type*) [Group G] [Fintype G] [Nonempty G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] : Measure G :=
  ((Fintype.card G : ℝ≥0∞)⁻¹) • Measure.count

/-- `discreteUniformHaar G` is a probability measure. -/
instance isProbabilityMeasure_discreteUniformHaar :
    IsProbabilityMeasure (discreteUniformHaar G) := by
  constructor
  simp only [discreteUniformHaar, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hne0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnetop : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (Fintype.card G)
  exact ENNReal.inv_mul_cancel hne0 hnetop

/-- `discreteUniformHaar G` is left-invariant under group multiplication. -/
instance isMulLeftInvariant_discreteUniformHaar :
    (discreteUniformHaar G).IsMulLeftInvariant := by
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  simp only [discreteUniformHaar, Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply hs, Measure.count_apply ((measurable_of_countable _) hs)]
  have hcard : ((fun x : G => g * x) ⁻¹' s).encard = s.encard :=
    Set.encard_preimage_of_bijective (Equiv.mulLeft g).bijective s
  exact congrArg ENat.toENNReal hcard

/-- Integration against `discreteUniformHaar G` equals the finite uniform average. -/
theorem integral_discreteUniformHaar (f : G → ℝ) :
    ∫ x, f x ∂(discreteUniformHaar G) = (∑ x : G, f x) / (Fintype.card G : ℝ) := by
  rw [discreteUniformHaar, integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

/-- **Discrete Specialization Bridge Theorem:**
    Recovers `GroupComplexBridge.finite_haar_left_invariant` directly from the continuous
    Haar invariance theorem `haar_integral_mul_left` by equipping a finite group with the
    discrete topology (making it a compact topological group with Borel σ-algebra). -/
theorem finite_haar_left_invariant_of_continuous (f : G → ℝ) (g : G) :
    (∑ x : G, f (g * x)) / (Fintype.card G : ℝ) = (∑ x : G, f x) / (Fintype.card G : ℝ) := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  haveI : IsTopologicalGroup G :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  haveI : BorelSpace G := ⟨by
    apply le_antisymm
    · intro s _
      exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
    · intro s _
      exact DiscreteMeasurableSpace.forall_measurableSet s⟩
  rw [← integral_discreteUniformHaar (fun x => f (g * x)), ← integral_discreteUniformHaar f]
  exact haar_integral_mul_left (discreteUniformHaar G) f g

end DiscreteSpecialization

end MathIR.Bridge.CompactHaar
