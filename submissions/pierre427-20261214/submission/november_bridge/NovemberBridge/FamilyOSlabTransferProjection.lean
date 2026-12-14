/-
  NovemberBridge/FamilyOSlabTransferProjection.lean
  Lean 4.32.0 | scope: exploratory_research

  Unmarked Native Slab = m-Fold Physical Wilson Transfer + Two-Sided Gauge-Projection Descent
  ============================================================================================

  This module completes the operator-level bridge between:
  - the native `YM.timeAxis = 3` marked/unmarked slab operators in
    `NovemberBridge.FamilyOMarkedSlabOperator` (acting on `Lp ℂ 2 (spatialPrior G l)`), and
  - the gauge-averaged physical Wilson transfer operator `gaugeProjL2 S ∘L transferOpL2 S β`
    and its powers `gaugeProjL2 S ∘L (transferOpL2 S β) ^ m` in
    `MathIR.YM.SU2PhysicalTransferOperatorTraceBridge` (acting on `Lp ℝ 2 (sliceHaar S)`).

  Key kernel-checked results (zero phase, gap, simplicity, or seam-free assumptions):
  1. **Unmarked native slab semigroup & m-fold power (`unmarkedSlabOp_eq_pow_one`):**
     - `unmarkedSlabKernel` is time-shift invariant across seam-disjoint windows of equal width,
       satisfies the exact Chapman–Kolmogorov convolution identity across adjacent slabs
       `[a, a + m₁]` and `[a + m₁, a + m₁ + m₂]` (where boundary `1/2 + 1/2 = 1` weights glue
       exactly), and its bounded `L²` operator satisfies
       `unmarkedSlabOp G l a m β = (unmarkedSlabOp G l a 1 β) ^ m` in `Lp ℂ 2 (spatialPrior G l)`.
  2. **Spatial gauge-averaging projection & two-sided descent:**
     - `spatialGaugeProj G l : Lp ℂ 2 (spatialPrior G l) →L[ℂ] Lp ℂ 2 (spatialPrior G l)` is a
       bounded self-adjoint idempotent orthogonal projection (`P² = P`, `P* = P`, `‖P‖ ≤ 1`).
     - Using `markedSlabKernel_gaugeInvariant`, every `Family.O` marked-slab operator descends
       through BOTH boundary gauge projections:
       `P ∘L markedSlabOp = markedSlabOp`, `markedSlabOp ∘L P = markedSlabOp`, and
       `P ∘L markedSlabOp ∘L P = markedSlabOp` (likewise for `grade4MagCurvSqSlabOp` and
       `unmarkedSlabOp`).
  3. **Width-1 & m-fold literal correspondence with `physTransferKernel` / `gaugeProjL2 ∘L T^m`:**
     - Via the canonical native-axis (`YM.timeAxis = 3`) measure-preserving homeomorphism
       `spatialSliceEquiv l : SpatialSliceConfig NovSUtwo l ≃ₜ SpatialConfig (NovSpatialTorus l)`
       and the explicit real-to-complex operator complexification `complexifySliceOp l`,
       for `l ≥ 3` and `SeamDisjointWindow l a m`:
       - `unmarkedSlabKernel NovSUtwo l a 1 β U_- U_+ = exp(-6 * l^3 * β) * physTransferKernel ...`
       - `spatialGaugeProj NovSUtwo l = complexifySliceOp l (gaugeProjL2 (NovSpatialTorus l))`
       - `unmarkedSlabOp NovSUtwo l a m β = (exp(-6 * m * l^3 * β) : ℂ) • complexifySliceOp l (gaugeProjL2 (NovSpatialTorus l) ∘L (transferOpL2 (NovSpatialTorus l) β) ^ m)`.

  What this module does NOT establish:
  - Cyclic multi-slab trace composition with the integrated Polyakov seam (owned by
    `NovemberBridge.FamilyOMultiSliceWilsonTrace`),
  - Any spectral gap, mass gap, phase selection, or continuum limit.
-/

import NovemberBridge.FamilyOMarkedSlabOperator
import NovemberBridge.WilsonLawCorrespondence
import MathIR.YM.SU2PhysicalTransferOperatorTraceBridge

set_option maxHeartbeats 1200000
set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate InnerProductSpace

-- ============================================================================
-- Section 1: Unmarked Native Slab Operator, Time-Shift, Chapman–Kolmogorov,
--            and Exact m-Fold Power Identity in `Lp ℂ 2 (spatialPrior G l)`
-- ============================================================================

section UnmarkedSlabSemigroup

/-- Complex-valued unmarked native slab kernel. -/
def unmarkedSlabKernelC (G : YM.Gauge) (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l) : ℂ :=
  (unmarkedSlabKernel G l a m β U_minus U_plus : ℂ)

/-- Polymorphic `SFinite` from `IsProbabilityMeasure` (avoids typeclass timeouts on nested `Measure.pi`). -/
private lemma sfinite_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

/-- Polymorphic `IsFiniteMeasureOnCompacts` from `IsProbabilityMeasure`. -/
private lemma isFiniteMeasureOnCompacts_of_prob {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    IsFiniteMeasureOnCompacts μ := inferInstance

/-- Helper: parametric integral of a jointly continuous function over a compact probability space
is continuous. -/
private theorem continuous_integral_of_continuous_compact {X Y E : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (ν : Measure Y) [IsProbabilityMeasure ν] (F : X → Y → E)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ y, F x y ∂ν) := by
  obtain ⟨K, hK⟩ := (isCompact_range hF.norm).bddAbove
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => max K 0) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y =>
      (hK ⟨(x, y), rfl⟩).trans (le_max_left _ _)
  · exact Eventually.of_forall fun y =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Joint continuity of `unmarkedSlabKernel`. -/
theorem continuous_unmarkedSlabKernel (G : YM.Gauge) (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ) :
    Continuous (Function.uncurry (unmarkedSlabKernel G l a m β)) := by
  let F : (SpatialSliceConfig G l × SpatialSliceConfig G l) → SlabInteriorConfig G l m → ℝ :=
    fun q W => slabWeight l a m β (assembleSlab l a m q.1 q.2 W)
  have hF_cont : Continuous (Function.uncurry F) := by
    have ha : Continuous (fun r : (SpatialSliceConfig G l × SpatialSliceConfig G l) ×
        SlabInteriorConfig G l m =>
        assembleSlab l a m r.1.1 r.1.2 r.2) :=
      (continuous_assembleSlab l a m).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact (continuous_slabWeight l a m β).comp ha
  obtain ⟨K, hK⟩ := (isCompact_range hF_cont.norm).bddAbove
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => max K 0) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun q =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => Eventually.of_forall fun W =>
      (hK ⟨(q, W), rfl⟩).trans (le_max_left _ _)
  · exact Eventually.of_forall fun W =>
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Joint continuity of the complex-valued unmarked native slab kernel. -/
theorem continuous_unmarkedSlabKernelC (G : YM.Gauge) (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ) :
    Continuous (Function.uncurry (unmarkedSlabKernelC G l a m β)) :=
  Complex.continuous_ofReal.comp (continuous_unmarkedSlabKernel G l a m β)

/-- Bounded `L²` operator for the unmarked native slab `[a, a + m]` on
`Lp ℂ 2 (spatialPrior G l)`. -/
def unmarkedSlabOp (G : YM.Gauge) (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ) :
    Lp ℂ 2 (spatialPrior G l) →L[ℂ] Lp ℂ 2 (spatialPrior G l) :=
  integralOp (spatialPrior G l) (unmarkedSlabKernelC G l a m β)
    (continuous_unmarkedSlabKernelC G l a m β)

/-- Exact composition law for two continuous integral operators on a compact probability space:
`(integralOp K₁) ∘L (integralOp K₂) = integralOp (K₁ ⋆ K₂)`. -/
theorem integralOp_comp_eq {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K₁ K₂ : Ω → Ω → ℂ)
    (hK₁ : Continuous (Function.uncurry K₁))
    (hK₂ : Continuous (Function.uncurry K₂)) :
    (integralOp μ K₁ hK₁).comp (integralOp μ K₂ hK₂) =
      integralOp μ (fun x z => ∫ y, K₁ x y * K₂ y z ∂μ)
        (continuous_integral_of_continuous_compact μ
          (fun (p : Ω × Ω) (y : Ω) => K₁ p.1 y * K₂ y p.2)
          ((hK₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
            (hK₂.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))) := by
  have hconv_cont : Continuous (Function.uncurry (fun x z => ∫ y, K₁ x y * K₂ y z ∂μ)) :=
    continuous_integral_of_continuous_compact μ
      (fun (p : Ω × Ω) (y : Ω) => K₁ p.1 y * K₂ y p.2)
      ((hK₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (hK₂.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have hK₁_bd : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ p : Ω × Ω, ‖K₁ p.1 p.2‖ ≤ C₁ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK₁.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p (mem_univ p)).trans (le_max_left _ _)⟩
  have hK₂_bd : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ p : Ω × Ω, ‖K₂ p.1 p.2‖ ≤ C₂ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK₂.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p (mem_univ p)).trans (le_max_left _ _)⟩
  rcases hK₁_bd with ⟨C₁, hC₁, hK₁_le⟩
  rcases hK₂_bd with ⟨C₂, hC₂, hK₂_le⟩
  ext1 ψ
  apply Lp.ext
  have h1 : (((integralOp μ K₁ hK₁).comp (integralOp μ K₂ hK₂)) ψ : Ω → ℂ) =ᵐ[μ]
      fun x => ∫ y, K₁ x y * (integralOpFun μ K₂ ψ y) ∂μ := by
    have hae := integralOp_coeFn μ K₁ hK₁ (integralOp μ K₂ hK₂ ψ)
    filter_upwards [hae] with x hx
    rw [ContinuousLinearMap.comp_apply, hx]
    unfold integralOpFun
    refine integral_congr_ae ?_
    filter_upwards [integralOp_coeFn μ K₂ hK₂ ψ] with y hy
    rw [hy]; rfl
  have h2 := integralOp_coeFn μ (fun x z => ∫ y, K₁ x y * K₂ y z ∂μ) hconv_cont ψ
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  unfold integralOpFun
  have hψ_int : Integrable (fun z => (ψ : Ω → ℂ) z) μ :=
    (Lp.memLp ψ).integrable one_le_two
  have hprod_int : Integrable (fun p : Ω × Ω => K₁ x p.1 * (K₂ p.1 p.2 * (ψ : Ω → ℂ) p.2))
      (μ.prod μ) := by
    have hm : AEStronglyMeasurable
        (fun p : Ω × Ω => K₁ x p.1 * (K₂ p.1 p.2 * (ψ : Ω → ℂ) p.2)) (μ.prod μ) :=
      ((hK₁.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable).mul
        ((hK₂.aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
    have hdom : Integrable (fun p : Ω × Ω => C₁ * C₂ * ‖(ψ : Ω → ℂ) p.2‖) (μ.prod μ) := by
      have hconst : Integrable (fun _ : Ω => (C₁ * C₂ : ℝ)) μ := integrable_const _
      simpa [mul_assoc] using hconst.mul_prod hψ_int.norm
    refine hdom.mono' hm (Eventually.of_forall fun p => ?_)
    calc ‖K₁ x p.1 * (K₂ p.1 p.2 * (ψ : Ω → ℂ) p.2)‖
        = ‖K₁ x p.1‖ * (‖K₂ p.1 p.2‖ * ‖(ψ : Ω → ℂ) p.2‖) := by
          rw [norm_mul, norm_mul]
      _ ≤ C₁ * (C₂ * ‖(ψ : Ω → ℂ) p.2‖) := by
          refine mul_le_mul (hK₁_le (x, p.1)) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC₁
          exact mul_le_mul (hK₂_le (p.1, p.2)) le_rfl (norm_nonneg _) hC₂
      _ = C₁ * C₂ * ‖(ψ : Ω → ℂ) p.2‖ := by ring
  calc ∫ y, K₁ x y * ∫ z, K₂ y z * (ψ : Ω → ℂ) z ∂μ ∂μ
      = ∫ y, ∫ z, K₁ x y * (K₂ y z * (ψ : Ω → ℂ) z) ∂μ ∂μ := by
        congr 1; funext y; rw [← integral_const_mul]
    _ = ∫ z, ∫ y, K₁ x y * (K₂ y z * (ψ : Ω → ℂ) z) ∂μ ∂μ :=
        integral_integral_swap hprod_int
    _ = ∫ z, (∫ y, K₁ x y * K₂ y z ∂μ) * (ψ : Ω → ℂ) z ∂μ := by
        congr 1; funext z
        rw [← integral_mul_const]
        congr 1; funext y; ring

/-- Helper: adding `(b - a)` along `YM.timeAxis` shifts `t ∈ [a, a + m]` to `t + b - a ∈ [b, b + m]`
without wrapping past `l.val`. -/
private lemma zmod_add_sub_nat_val {l : YM.Lattice.Side} {a b m t : ℕ}
    (hwa : SeamDisjointWindow l a m) (hwb : SeamDisjointWindow l b m)
    (ht_lo : a ≤ t) (ht_hi : t ≤ a + m) :
    ((t : ZMod l.val) + ((b : ZMod l.val) - (a : ZMod l.val))).val = t - a + b := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have heq : (t : ZMod l.val) + ((b : ZMod l.val) - (a : ZMod l.val)) =
      ((t - a + b : ℕ) : ZMod l.val) := by
    have hta : (t : ZMod l.val) = ((t - a : ℕ) : ZMod l.val) + (a : ZMod l.val) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel ht_lo]
    rw [hta, Nat.cast_add]
    ring
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have := hwa.hi_lt
  have := hwb.hi_lt
  omega

/-- Time-shift equivalence on 4D torus sites shifting `YM.timeAxis` by `Δ : ZMod l.val`. -/
private def timeShiftSiteEquiv (l : YM.Lattice.Side) (Δ : ZMod l.val) :
    YM.Lattice.Site l ≃ YM.Lattice.Site l where
  toFun x μ := if μ = YM.timeAxis then x μ + Δ else x μ
  invFun x μ := if μ = YM.timeAxis then x μ - Δ else x μ
  left_inv x := by funext μ; dsimp only; split_ifs <;> simp
  right_inv x := by funext μ; dsimp only; split_ifs <;> simp

private lemma timeShiftSiteEquiv_add_step (l : YM.Lattice.Side) (Δ : ZMod l.val)
    (x : YM.Lattice.Site l) (μ : YM.Axis) :
    timeShiftSiteEquiv l Δ (x + (YM.Lattice.step μ : YM.Lattice.Site l)) =
      timeShiftSiteEquiv l Δ x + (YM.Lattice.step μ : YM.Lattice.Site l) := by
  funext ν
  change (if ν = YM.timeAxis then (x ν + (YM.Lattice.step μ : YM.Lattice.Site l) ν) + Δ
    else x ν + (YM.Lattice.step μ : YM.Lattice.Site l) ν) =
    (if ν = YM.timeAxis then x ν + Δ else x ν) + (YM.Lattice.step μ : YM.Lattice.Site l) ν
  split_ifs <;> ring

private lemma timeShiftSiteEquiv_spatialProj (l : YM.Lattice.Side) (Δ : ZMod l.val)
    (x : YM.Lattice.Site l) :
    spatialProj (timeShiftSiteEquiv l Δ x) = spatialProj x := by
  funext j
  simp only [spatialProj, timeShiftSiteEquiv, Equiv.coe_fn_mk]
  have hne : Fin.castSucc j ≠ YM.timeAxis := by
    intro h
    have := congrArg Fin.val h
    have hj : j.val < 3 := j.isLt
    simp [YM.timeAxis] at this
    omega
  rw [if_neg hne]

private lemma timeShiftSiteEquiv_time (l : YM.Lattice.Side) (Δ : ZMod l.val)
    (x : YM.Lattice.Site l) :
    timeShiftSiteEquiv l Δ x YM.timeAxis = x YM.timeAxis + Δ := by
  simp [timeShiftSiteEquiv]

/-- Time-shift equivalence on 4D torus faces. -/
private def timeShiftFaceEquiv (l : YM.Lattice.Side) (Δ : ZMod l.val) :
    YM.Lattice.Face (YM.Lattice.Per l) ≃ YM.Lattice.Face (YM.Lattice.Per l) :=
  Equiv.prodCongr (timeShiftSiteEquiv l Δ) (Equiv.refl _)

/-- **Time-translation invariance of `slabEnergy` on `assembleSlab`:**
two seam-disjoint windows `[a, a + m]` and `[b, b + m]` of equal width `m` have identical
slab energies for the same boundary slices `(U_minus, U_plus)` and interior configuration `W`. -/
theorem slabEnergy_assembleSlab_timeShift {G : YM.Gauge} (l : YM.Lattice.Side)
    (a b m : ℕ) (hwa : SeamDisjointWindow l a m) (hwb : SeamDisjointWindow l b m)
    (U_minus U_plus : SpatialSliceConfig G l) (W : SlabInteriorConfig G l m) :
    slabEnergy l a m (assembleSlab l a m U_minus U_plus W) =
      slabEnergy l b m (assembleSlab l b m U_minus U_plus W) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  set Δ : ZMod l.val := (b : ZMod l.val) - (a : ZMod l.val)
  unfold slabEnergy
  refine Fintype.sum_equiv (timeShiftFaceEquiv l Δ) _ _ fun p => ?_
  set p' := timeShiftFaceEquiv l Δ p
  have hp'_dir : p'.2 = p.2 := rfl
  have hp'_site : p'.1 = timeShiftSiteEquiv l Δ p.1 := rfl
  have hwt : slabPlaqWeight l a m p = slabPlaqWeight l b m p' := by
    unfold slabPlaqWeight
    rw [hp'_dir, hp'_site, timeShiftSiteEquiv_time]
    dsimp only
    by_cases ht : p.2.val.2 = YM.timeAxis
    · rw [if_pos ht, if_pos ht]
      by_cases h1 : a ≤ (p.1 YM.timeAxis).val ∧ (p.1 YM.timeAxis).val < a + m
      · have hval : (p.1 YM.timeAxis + Δ).val = (p.1 YM.timeAxis).val - a + b := by
          have := zmod_add_sub_nat_val hwa hwb h1.1 (le_of_lt h1.2)
          simpa [Δ, ZMod.natCast_zmod_val] using this
        rw [if_pos h1, if_pos (by rw [hval]; omega)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply h1
        have hback : ((p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val))).val =
            (p.1 YM.timeAxis + Δ).val - b + a := by
          have := zmod_add_sub_nat_val hwb hwa h2.1 (le_of_lt h2.2)
          simpa [ZMod.natCast_zmod_val] using this
        have hcancel : (p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val)) =
            p.1 YM.timeAxis := by
          simp only [Δ]; ring
        rw [hcancel] at hback
        omega
    · rw [if_neg ht, if_neg ht]
      by_cases hbd : (p.1 YM.timeAxis).val = a ∨ (p.1 YM.timeAxis).val = a + m
      · have hval : (p.1 YM.timeAxis + Δ).val = (p.1 YM.timeAxis).val - a + b := by
          have hlo : a ≤ (p.1 YM.timeAxis).val := by rcases hbd with h | h <;> omega
          have hhi : (p.1 YM.timeAxis).val ≤ a + m := by rcases hbd with h | h <;> omega
          have := zmod_add_sub_nat_val hwa hwb hlo hhi
          simpa [Δ, ZMod.natCast_zmod_val] using this
        rw [if_pos hbd, if_pos (by rw [hval]; rcases hbd with h | h <;> omega)]
      · rw [if_neg hbd]
        have hnotbd' : ¬ ((p.1 YM.timeAxis + Δ).val = b ∨ (p.1 YM.timeAxis + Δ).val = b + m) := by
          intro h2
          apply hbd
          have hlo : b ≤ (p.1 YM.timeAxis + Δ).val := by rcases h2 with h | h <;> omega
          have hhi : (p.1 YM.timeAxis + Δ).val ≤ b + m := by rcases h2 with h | h <;> omega
          have hback : ((p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val))).val =
              (p.1 YM.timeAxis + Δ).val - b + a := by
            have := zmod_add_sub_nat_val hwb hwa hlo hhi
            simpa [ZMod.natCast_zmod_val] using this
          have hcancel : (p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val)) =
              p.1 YM.timeAxis := by
            simp only [Δ]; ring
          rw [hcancel] at hback
          rcases h2 with h | h <;> omega
        rw [if_neg hnotbd']
        by_cases hint : a < (p.1 YM.timeAxis).val ∧ (p.1 YM.timeAxis).val < a + m
        · have hval : (p.1 YM.timeAxis + Δ).val = (p.1 YM.timeAxis).val - a + b := by
            have := zmod_add_sub_nat_val hwa hwb (le_of_lt hint.1) (le_of_lt hint.2)
            simpa [Δ, ZMod.natCast_zmod_val] using this
          rw [if_pos hint, if_pos (by rw [hval]; omega)]
        · rw [if_neg hint, if_neg]
          intro h2
          apply hint
          have hback : ((p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val))).val =
              (p.1 YM.timeAxis + Δ).val - b + a := by
            have := zmod_add_sub_nat_val hwb hwa (le_of_lt h2.1) (le_of_lt h2.2)
            simpa [ZMod.natCast_zmod_val] using this
          have hcancel : (p.1 YM.timeAxis + Δ) + ((a : ZMod l.val) - (b : ZMod l.val)) =
              p.1 YM.timeAxis := by
            simp only [Δ]; ring
          rw [hcancel] at hback
          omega
  rw [hwt]
  by_cases h0 : slabPlaqWeight l b m p' = 0
  · simp [h0]
  · congr 1
    -- When `slabPlaqWeight l a m p ≠ 0`, every link of `p` lies in `[a, a+m]` and maps to the
    -- identical link value of `p'` in `assembleSlab l b m`.
    have hlink : ∀ (x : YM.Lattice.Site l) (μ : YM.Axis),
        (μ ≠ YM.timeAxis → a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val ≤ a + m) →
        (μ = YM.timeAxis → a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m) →
        assembleSlab l a m U_minus U_plus W (x, μ) =
          assembleSlab l b m U_minus U_plus W (timeShiftSiteEquiv l Δ x, μ) := by
      intro x μ hsp htm
      dsimp only [assembleSlab]
      simp only [timeShiftSiteEquiv_time, timeShiftSiteEquiv_spatialProj]
      by_cases hμ : μ.val < 3
      · rw [dif_pos hμ, dif_pos hμ]
        have hne : μ ≠ YM.timeAxis := by
          intro h; have := congrArg Fin.val h; simp [YM.timeAxis] at this; omega
        have ⟨hlo, hhi⟩ := hsp hne
        have hval : (x YM.timeAxis + Δ).val = (x YM.timeAxis).val - a + b := by
          have := zmod_add_sub_nat_val hwa hwb hlo hhi
          simpa [Δ, ZMod.natCast_zmod_val] using this
        by_cases ha : (x YM.timeAxis).val = a
        · have hb : (x YM.timeAxis + Δ).val = b := by rw [hval, ha]; omega
          rw [if_pos ha, if_pos hb]
        · have hb : (x YM.timeAxis + Δ).val ≠ b := by rw [hval]; omega
          rw [if_neg ha, if_neg hb]
          by_cases ham : (x YM.timeAxis).val = a + m
          · have hbm : (x YM.timeAxis + Δ).val = b + m := by rw [hval, ham]; omega
            rw [if_pos ham, if_pos hbm]
          · have hbm : (x YM.timeAxis + Δ).val ≠ b + m := by rw [hval]; omega
            rw [if_neg ham, if_neg hbm]
            have hmid1 : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := by omega
            have hmid2 : b < (x YM.timeAxis + Δ).val ∧ (x YM.timeAxis + Δ).val < b + m := by
              rw [hval]; omega
            rw [dif_pos hmid1, dif_pos hmid2]
            exact congrFun (congrArg W.1 (Fin.ext (by dsimp; omega))) _
      · rw [dif_neg hμ, dif_neg hμ]
        have heq : μ = YM.timeAxis := by
          apply Fin.ext; have := μ.isLt; simp [YM.timeAxis]; omega
        have ⟨hlo, hhi⟩ := htm heq
        have hval : (x YM.timeAxis + Δ).val = (x YM.timeAxis).val - a + b := by
          have := zmod_add_sub_nat_val hwa hwb hlo (le_of_lt hhi)
          simpa [Δ, ZMod.natCast_zmod_val] using this
        rw [dif_pos ⟨hlo, hhi⟩, dif_pos (by rw [hval]; omega)]
        exact congrFun (congrArg W.2 (Fin.ext (by dsimp; omega))) _
    have hwa_ne : slabPlaqWeight l a m p ≠ 0 := by rw [hwt]; exact h0
    have hstep_time : ∀ (x : YM.Lattice.Site l) (μ : YM.Axis),
        (x YM.timeAxis).val + 1 < l.val →
        ((x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis).val =
          if μ = YM.timeAxis then (x YM.timeAxis).val + 1 else (x YM.timeAxis).val := by
      intro x μ hlt
      by_cases hμ : μ = YM.timeAxis
      · rw [if_pos hμ]
        subst hμ
        have h1 : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
            x YM.timeAxis + 1 := by
          simp [YM.Lattice.step]
        rw [h1]
        have : x YM.timeAxis + 1 = (((x YM.timeAxis).val + 1 : ℕ) : ZMod l.val) := by
          simp
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      · rw [if_neg hμ]
        have h0' : (x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis = x YM.timeAxis := by
          simp [YM.Lattice.step, Ne.symm hμ]
        rw [h0']
    -- Extract the time bounds of `p.1` from `slabPlaqWeight l a m p ≠ 0`.
    have hμ1_ne : p.2.val.1 ≠ YM.timeAxis := by
      have hlt : p.2.val.1.val < p.2.val.2.val := p.2.property
      intro h
      have h1 : p.2.val.1.val = 3 := by rw [h]; rfl
      have h2 : p.2.val.2.val < 4 := p.2.val.2.isLt
      omega
    have ht_bds : (p.2.val.2 = YM.timeAxis → a ≤ (p.1 YM.timeAxis).val ∧ (p.1 YM.timeAxis).val < a + m) ∧
        (p.2.val.2 ≠ YM.timeAxis → a ≤ (p.1 YM.timeAxis).val ∧ (p.1 YM.timeAxis).val ≤ a + m) := by
      unfold slabPlaqWeight at hwa_ne
      dsimp only at hwa_ne
      constructor
      · intro h2; rw [if_pos h2] at hwa_ne; by_contra hc; exact hwa_ne (if_neg hc)
      · intro h2
        rw [if_neg h2] at hwa_ne
        by_cases hbd : (p.1 YM.timeAxis).val = a ∨ (p.1 YM.timeAxis).val = a + m
        · rcases hbd with h | h <;> omega
        · rw [if_neg hbd] at hwa_ne
          by_cases hint : a < (p.1 YM.timeAxis).val ∧ (p.1 YM.timeAxis).val < a + m
          · omega
          · exact absurd (if_neg hint) hwa_ne
    have hstep_sp : ∀ (x : YM.Lattice.Site l) (μ : YM.Axis), μ ≠ YM.timeAxis →
        ((x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis).val = (x YM.timeAxis).val := by
      intro x μ hμ
      have h0' : (x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis = x YM.timeAxis := by
        simp [YM.Lattice.step, Ne.symm hμ]
      rw [h0']
    have h1 := hlink p.1 p.2.val.1
      (fun _ => by by_cases h2 : p.2.val.2 = YM.timeAxis
                   · have := ht_bds.1 h2; omega
                   · exact ht_bds.2 h2)
      (fun h => absurd h hμ1_ne)
    have h2 := hlink (p.1 + (YM.Lattice.step p.2.val.1 : YM.Lattice.Site l)) p.2.val.2
      (fun hne => by
        rw [hstep_sp p.1 p.2.val.1 hμ1_ne]
        exact ht_bds.2 hne)
      (fun heq => by
        rw [hstep_sp p.1 p.2.val.1 hμ1_ne]
        exact ht_bds.1 heq)
    have h3 := hlink (p.1 + (YM.Lattice.step p.2.val.2 : YM.Lattice.Site l)) p.2.val.1
      (fun _ => by
        by_cases h2 : p.2.val.2 = YM.timeAxis
        · have hlt1 : (p.1 YM.timeAxis).val + 1 < l.val := by
            have := hwa.hi_lt; have := ht_bds.1 h2; omega
          rw [hstep_time p.1 p.2.val.2 hlt1, if_pos h2]
          have := ht_bds.1 h2; omega
        · rw [hstep_sp p.1 p.2.val.2 h2]
          exact ht_bds.2 h2)
      (fun h => absurd h hμ1_ne)
    have h4 := hlink p.1 p.2.val.2
      (fun hne => ht_bds.2 hne)
      (fun heq => ht_bds.1 heq)
    -- Unfold `faceValue` and rewrite all four links.
    congr 1
    have hfv : ∀ (V : YM.Wilson.Config G l) (q : YM.Lattice.Face (YM.Lattice.Per l)),
        YM.Lattice.faceValue V q =
          V (q.1, q.2.val.1) *
            (V (q.1 + (YM.Lattice.step q.2.val.1 : YM.Lattice.Site l), q.2.val.2) *
              ((V (q.1 + (YM.Lattice.step q.2.val.2 : YM.Lattice.Site l), q.2.val.1))⁻¹ *
                (V (q.1, q.2.val.2))⁻¹)) := by
      intro V ⟨x, ⟨⟨i, j⟩, hij⟩⟩
      simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
        YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
        YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
      congr 4 <;> abel_nf
    rw [hfv, hfv, hp'_dir, hp'_site, ← timeShiftSiteEquiv_add_step, ← timeShiftSiteEquiv_add_step,
      h1, h2, h3, h4]

/-- **Time-translation invariance of `unmarkedSlabKernel`:**
depends only on the slab width `m`, not the starting slice `a`, across seam-disjoint windows. -/
theorem unmarkedSlabKernel_timeShift (G : YM.Gauge) (l : YM.Lattice.Side)
    (a b m : ℕ) (hwa : SeamDisjointWindow l a m) (hwb : SeamDisjointWindow l b m)
    (β : ℝ) (U_minus U_plus : SpatialSliceConfig G l) :
    unmarkedSlabKernel G l a m β U_minus U_plus =
      unmarkedSlabKernel G l b m β U_minus U_plus := by
  unfold unmarkedSlabKernel
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only [slabWeight]
  rw [slabEnergy_assembleSlab_timeShift l a b m hwa hwb U_minus U_plus W]

/-- Exact additivity of `slabPlaqWeight` across two adjacent slabs `[a, a + m₁]` and
`[a + m₁, a + m₁ + m₂]` (on the shared junction slice `t = a + m₁`, `1/2 + 1/2 = 1`). -/
theorem slabPlaqWeight_add (l : YM.Lattice.Side) (a m₁ m₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (p : YM.Lattice.Face (YM.Lattice.Per l)) :
    slabPlaqWeight l a (m₁ + m₂) p =
      slabPlaqWeight l a m₁ p + slabPlaqWeight l (a + m₁) m₂ p := by
  unfold slabPlaqWeight
  dsimp only
  set t := (p.1 YM.timeAxis).val
  by_cases ht : p.2.val.2 = YM.timeAxis
  · rw [if_pos ht, if_pos ht, if_pos ht]
    by_cases h1 : a ≤ t ∧ t < a + m₁
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega)]; norm_num
    · by_cases h2 : a + m₁ ≤ t ∧ t < a + m₁ + m₂
      · rw [if_pos (by omega), if_neg h1, if_pos h2]; norm_num
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; norm_num
  · rw [if_neg ht, if_neg ht, if_neg ht]
    by_cases h_lt_a : t < a
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]; norm_num
    · by_cases h_eq_a : t = a
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
      · by_cases h_mid1 : t < a + m₁
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega)]; norm_num
        · by_cases h_eq_m1 : t = a + m₁
          · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]; norm_num
          · by_cases h_mid2 : t < a + m₁ + m₂
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
                if_neg (by omega), if_pos (by omega)]; norm_num
            · by_cases h_eq_m2 : t = a + m₁ + m₂
              · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; norm_num
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega)]; norm_num

/-- Exact additivity of `slabEnergy` across two adjacent slabs `[a, a + m₁]` and
`[a + m₁, a + m₁ + m₂]`. -/
theorem slabEnergy_add {G : YM.Gauge} (l : YM.Lattice.Side) (a m₁ m₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (U : YM.Wilson.Config G l) :
    slabEnergy l a (m₁ + m₂) U =
      slabEnergy l a m₁ U + slabEnergy l (a + m₁) m₂ U := by
  unfold slabEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [slabPlaqWeight_add l a m₁ m₂ hm₁ hm₂ p, add_mul]

/-- Exact factorization of `slabWeight` across two adjacent slabs. -/
theorem slabWeight_add {G : YM.Gauge} (l : YM.Lattice.Side) (a m₁ m₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (β : ℝ) (U : YM.Wilson.Config G l) :
    slabWeight l a (m₁ + m₂) β U =
      slabWeight l a m₁ β U * slabWeight l (a + m₁) m₂ β U := by
  unfold slabWeight
  rw [slabEnergy_add l a m₁ m₂ hm₁ hm₂ U, mul_add, Real.exp_add]

/-- Combinatorial equivalence splitting `Fin (m₁ + m₂ - 1)` into `Unit ⊕ Fin (m₁ - 1) ⊕ Fin (m₂ - 1)`
where `Unit` is the junction slice at index `m₁ - 1`. -/
private def splitInteriorSpatialIndex (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    Fin (m₁ + m₂ - 1) ≃ Unit ⊕ (Fin (m₁ - 1) ⊕ Fin (m₂ - 1)) where
  toFun k :=
    if h1 : k.val < m₁ - 1 then
      Sum.inr (Sum.inl ⟨k.val, h1⟩)
    else if h2 : k.val = m₁ - 1 then
      Sum.inl ()
    else
      Sum.inr (Sum.inr ⟨k.val - m₁, by omega⟩)
  invFun s :=
    match s with
    | Sum.inl () => ⟨m₁ - 1, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inr j) => ⟨m₁ + j.val, by omega⟩
  left_inv k := by
    by_cases h1 : k.val < m₁ - 1
    · simp [h1]
    · by_cases h2 : k.val = m₁ - 1
      · simp [h2]; exact Fin.ext h2.symm
      · simp [h1, h2]; apply Fin.ext; dsimp; omega
  right_inv s := by
    rcases s with ⟨⟩ | (i | j)
    · simp
    · simp [i.isLt]
    · have h1 : ¬ (m₁ + j.val < m₁ - 1) := by omega
      have h2 : ¬ (m₁ + j.val = m₁ - 1) := by omega
      simp [h1, h2]

/-- Polymorphic product-shuffle measure-preservation helper (avoids unfolding `Measure.pi` types). -/
private lemma measurePreserving_prod_shuffle {α β γ δ ε : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [MeasurableSpace ε]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ) (με : Measure ε)
    [SFinite μα] [SFinite μβ] [SFinite μγ] [SFinite μδ] [SFinite με] :
    MeasurePreserving
      (fun p : (α × (β × γ)) × (δ × ε) => (p.1.1, ((p.1.2.1, p.2.1), (p.1.2.2, p.2.2))))
      ((μα.prod (μβ.prod μγ)).prod (μδ.prod με))
      (μα.prod ((μβ.prod μδ).prod (μγ.prod με))) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μα (μβ.prod μγ) (μδ.prod με)
  have ha1 := MeasureTheory.measurePreserving_prodAssoc μβ μγ (μδ.prod με)
  have ha2 := (MeasurePreserving.id μβ).prod
    (MeasureTheory.measurePreserving_prodAssoc μγ μδ με).symm
  have ha3 := (MeasurePreserving.id μβ).prod
    ((Measure.measurePreserving_swap (μ := μγ) (ν := μδ)).prod (MeasurePreserving.id με))
  have ha4 := (MeasurePreserving.id μβ).prod
    (MeasureTheory.measurePreserving_prodAssoc μδ μγ με)
  have ha5 := (MeasureTheory.measurePreserving_prodAssoc μβ μδ (μγ.prod με)).symm
  have h2 := ha5.comp (ha4.comp (ha3.comp (ha2.comp ha1)))
  exact ((MeasurePreserving.id μα).prod h2).comp h1

/-- Explicit measurable equivalence splitting `SlabInteriorConfig G l (m₁ + m₂)` into
`(U_mid, (W₁, W₂))` (the junction spatial slice and the two sub-slab interior configs). -/
private def splitSlabInteriorMeasurableEquiv (G : YM.Gauge) (l : YM.Lattice.Side)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    SlabInteriorConfig G l (m₁ + m₂) ≃ᵐ
      SpatialSliceConfig G l × (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) where
  toFun W :=
    (W.1 ⟨m₁ - 1, by omega⟩,
     ((fun i => W.1 ⟨i.val, by omega⟩, fun i => W.2 ⟨i.val, by omega⟩),
      (fun j => W.1 ⟨m₁ + j.val, by omega⟩, fun j => W.2 ⟨m₁ + j.val, by omega⟩)))
  invFun q :=
    (fun k =>
      if h1 : k.val < m₁ - 1 then q.2.1.1 ⟨k.val, h1⟩
      else if h2 : k.val = m₁ - 1 then q.1
      else q.2.2.1 ⟨k.val - m₁, by omega⟩,
     fun k =>
      if h1 : k.val < m₁ then q.2.1.2 ⟨k.val, h1⟩
      else q.2.2.2 ⟨k.val - m₁, by omega⟩)
  left_inv W := by
    ext1
    · funext k
      dsimp only
      by_cases h1 : k.val < m₁ - 1
      · rw [dif_pos h1]
      · rw [dif_neg h1]
        by_cases h2 : k.val = m₁ - 1
        · rw [dif_pos h2]; exact congrArg W.1 (Fin.ext h2.symm)
        · rw [dif_neg h2]; exact congrArg W.1 (Fin.ext (by dsimp; omega))
    · funext k
      dsimp only
      by_cases h1 : k.val < m₁
      · rw [dif_pos h1]
      · rw [dif_neg h1]; exact congrArg W.2 (Fin.ext (by dsimp; omega))
  right_inv q := by
    rcases q with ⟨U_mid, ⟨W₁_sp, W₁_tm⟩, ⟨W₂_sp, W₂_tm⟩⟩
    ext1
    · dsimp only
      rw [dif_neg (by omega), dif_pos rfl]
    · ext1
      · ext1
        · funext i; dsimp only; rw [dif_pos i.isLt]
        · funext i; dsimp only; rw [dif_pos i.isLt]
      · ext1
        · funext j; dsimp only
          rw [dif_neg (by omega), dif_neg (by omega)]
          exact congrArg W₂_sp (Fin.ext (by dsimp; omega))
        · funext j; dsimp only
          rw [dif_neg (by omega)]
          exact congrArg W₂_tm (Fin.ext (by dsimp; omega))
  measurable_toFun :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk
      (((measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_snd)).prodMk
       ((measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_fst).prodMk
        (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_snd)))
  measurable_invFun :=
    (measurable_pi_lambda _ fun k => by
      by_cases h1 : k.val < m₁ - 1
      · simp only [dif_pos h1]
        exact (measurable_pi_apply _).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
      · by_cases h2 : k.val = m₁ - 1
        · simp only [dif_neg h1, dif_pos h2]; exact measurable_fst
        · simp only [dif_neg h1, dif_neg h2]
          exact (measurable_pi_apply _).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
    (measurable_pi_lambda _ fun k => by
      by_cases h1 : k.val < m₁
      · simp only [dif_pos h1]
        exact (measurable_pi_apply _).comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd))
      · simp only [dif_neg h1]
        exact (measurable_pi_apply _).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Helper: evaluating `MeasurableEquiv.piCongrLeft` on a constant codomain family. -/
private lemma piCongrLeft_const_apply {α β γ : Type*} [MeasurableSpace γ]
    (e : α ≃ β) (f : α → γ) (y : β) :
    MeasurableEquiv.piCongrLeft (fun _ => γ) e f y = f (e.symm y) := by
  change Equiv.piCongrLeft (fun _ => γ) e f y = f (e.symm y)
  simpa using Equiv.piCongrLeft_apply_apply (fun _ => γ) e f (e.symm y)

private lemma measurePreserving_splitSlabInterior (G : YM.Gauge) (l : YM.Lattice.Side)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    MeasurePreserving (splitSlabInteriorMeasurableEquiv G l m₁ m₂ hm₁ hm₂)
      (slabInteriorPrior G l (m₁ + m₂))
      ((spatialPrior G l).prod ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂))) := by
  unfold slabInteriorPrior
  let μSp := spatialPrior G l
  let μTm := Measure.pi fun _ : SpatialSite l => G.probHaar
  have hSp1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ => μSp)
    (splitInteriorSpatialIndex m₁ m₂ hm₁ hm₂)
  have hSp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Unit ⊕ (Fin (m₁ - 1) ⊕ Fin (m₂ - 1)) => μSp)
  have hSp3a := MeasureTheory.measurePreserving_funUnique (α := Unit) μSp
  have hSp3b := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (m₁ - 1) ⊕ Fin (m₂ - 1) => μSp)
  have hSp := (hSp3a.prod hSp3b).comp (hSp2.comp hSp1)
  have hTm1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ => μTm)
    (finSumFinEquiv (m := m₁) (n := m₂)).symm
  have hTm2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin m₁ ⊕ Fin m₂ => μTm)
  have hTm := hTm2.comp hTm1
  have hSwap := measurePreserving_prod_shuffle
    μSp
    (Measure.pi fun _ : Fin (m₁ - 1) => μSp)
    (Measure.pi fun _ : Fin (m₂ - 1) => μSp)
    (Measure.pi fun _ : Fin m₁ => μTm)
    (Measure.pi fun _ : Fin m₂ => μTm)
  have hcomp := hSwap.comp (hSp.prod hTm)
  have heq : (fun p : (SpatialSliceConfig G l ×
        ((Fin (m₁ - 1) → SpatialSliceConfig G l) × (Fin (m₂ - 1) → SpatialSliceConfig G l))) ×
        ((Fin m₁ → SpatialSite l → G.El) × (Fin m₂ → SpatialSite l → G.El)) =>
        (p.1.1, ((p.1.2.1, p.2.1), (p.1.2.2, p.2.2)))) ∘
      Prod.map
        (Prod.map ⇑(MeasurableEquiv.funUnique Unit (SpatialSliceConfig G l))
            ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialSliceConfig G l)) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialSliceConfig G l)) ∘
            ⇑(MeasurableEquiv.piCongrLeft (fun _ => SpatialSliceConfig G l)
              (splitInteriorSpatialIndex m₁ m₂ hm₁ hm₂)))
        (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ => SpatialSite l → G.El)) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ => SpatialSite l → G.El)
            (finSumFinEquiv (m := m₁) (n := m₂)).symm)) =
      ⇑(splitSlabInteriorMeasurableEquiv G l m₁ m₂ hm₁ hm₂) := by
    funext ⟨W_sp, W_tm⟩
    simp only [Function.comp_apply, Prod.map_apply, splitSlabInteriorMeasurableEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · change MeasurableEquiv.piCongrLeft (fun _ => SpatialSliceConfig G l)
          (splitInteriorSpatialIndex m₁ m₂ hm₁ hm₂) W_sp (Sum.inl ()) = W_sp ⟨m₁ - 1, _⟩
      rw [piCongrLeft_const_apply]; rfl
    · funext i
      change MeasurableEquiv.piCongrLeft (fun _ => SpatialSliceConfig G l)
          (splitInteriorSpatialIndex m₁ m₂ hm₁ hm₂) W_sp (Sum.inr (Sum.inl i)) = W_sp ⟨i.val, _⟩
      rw [piCongrLeft_const_apply]; rfl
    · funext i
      change MeasurableEquiv.piCongrLeft (fun _ => SpatialSite l → G.El)
          (finSumFinEquiv (m := m₁) (n := m₂)).symm W_tm (Sum.inl i) = W_tm ⟨i.val, _⟩
      rw [piCongrLeft_const_apply, Equiv.symm_symm, finSumFinEquiv_apply_left]; rfl
    · funext j
      change MeasurableEquiv.piCongrLeft (fun _ => SpatialSliceConfig G l)
          (splitInteriorSpatialIndex m₁ m₂ hm₁ hm₂) W_sp (Sum.inr (Sum.inr j)) = W_sp ⟨m₁ + j.val, _⟩
      rw [piCongrLeft_const_apply]; rfl
    · funext j
      change MeasurableEquiv.piCongrLeft (fun _ => SpatialSite l → G.El)
          (finSumFinEquiv (m := m₁) (n := m₂)).symm W_tm (Sum.inr j) = W_tm ⟨m₁ + j.val, _⟩
      rw [piCongrLeft_const_apply, Equiv.symm_symm, finSumFinEquiv_apply_right]; rfl
  rw [← heq]
  exact hcomp

/-- Direct evaluation of the spatial interior slices of `(splitSlabInteriorMeasurableEquiv).symm`. -/
private lemma splitSlabInterior_symm_fst {G : YM.Gauge} (l : YM.Lattice.Side)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (U_mid : SpatialSliceConfig G l) (W₁ : SlabInteriorConfig G l m₁)
    (W₂ : SlabInteriorConfig G l m₂) (k : Fin (m₁ + m₂ - 1)) :
    ((splitSlabInteriorMeasurableEquiv G l m₁ m₂ hm₁ hm₂).symm (U_mid, (W₁, W₂))).1 k =
      if h1 : k.val < m₁ - 1 then W₁.1 ⟨k.val, h1⟩
      else if h2 : k.val = m₁ - 1 then U_mid
      else W₂.1 ⟨k.val - m₁, by omega⟩ := rfl

/-- Direct evaluation of the temporal links of `(splitSlabInteriorMeasurableEquiv).symm`. -/
private lemma splitSlabInterior_symm_snd {G : YM.Gauge} (l : YM.Lattice.Side)
    (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (U_mid : SpatialSliceConfig G l) (W₁ : SlabInteriorConfig G l m₁)
    (W₂ : SlabInteriorConfig G l m₂) (k : Fin (m₁ + m₂)) :
    ((splitSlabInteriorMeasurableEquiv G l m₁ m₂ hm₁ hm₂).symm (U_mid, (W₁, W₂))).2 k =
      if h1 : k.val < m₁ then W₁.2 ⟨k.val, h1⟩
      else W₂.2 ⟨k.val - m₁, by omega⟩ := rfl

/-- On the first sub-slab `[a, a + m₁]`, any interior configuration `W` matching `(U_mid, W₁)`
on `[a, a + m₁]` gives the same `slabWeight l a m₁ β` as `assembleSlab l a m₁ U_minus U_mid W₁`. -/
private lemma assembleSlab_agree_left {G : YM.Gauge} (l : YM.Lattice.Side)
    (a m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hw1 : SeamDisjointWindow l a m₁) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l)
    (U_mid : SpatialSliceConfig G l) (W₁ : SlabInteriorConfig G l m₁)
    (W : SlabInteriorConfig G l (m₁ + m₂))
    (hW1 : ∀ k : Fin (m₁ + m₂ - 1),
      (∀ h1 : k.val < m₁ - 1, W.1 k = W₁.1 ⟨k.val, h1⟩) ∧
      (k.val = m₁ - 1 → W.1 k = U_mid))
    (hW2 : ∀ (k : Fin (m₁ + m₂)) (h1 : k.val < m₁), W.2 k = W₁.2 ⟨k.val, h1⟩) :
    slabWeight l a m₁ β (assembleSlab l a (m₁ + m₂) U_minus U_plus W) =
      slabWeight l a m₁ β (assembleSlab l a m₁ U_minus U_mid W₁) := by
  unfold slabWeight
  congr 1; congr 1
  refine slabEnergy_congr_window l a m₁ hw1 _ _ fun e he1 he2 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at he1 he2 ⊢
  dsimp only [assembleSlab]
  by_cases hμ : μ.val < 3
  · rw [dif_pos hμ, dif_pos hμ]
    by_cases ha : (x YM.timeAxis).val = a
    · simp [ha]
    · rw [if_neg ha, if_neg ha]
      by_cases ham1 : (x YM.timeAxis).val = a + m₁
      · rw [if_neg (by omega), dif_pos (by omega), if_pos ham1]
        exact congrFun ((hW1 ⟨(x YM.timeAxis).val - (a + 1), by omega⟩).2 (by dsimp; omega)) _
      · rw [if_neg (by omega), dif_pos (by omega), if_neg ham1, dif_pos (by omega)]
        exact congrFun ((hW1 ⟨(x YM.timeAxis).val - (a + 1), by omega⟩).1 (by dsimp; omega)) _
  · rw [dif_neg hμ, dif_neg hμ]
    have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst hμ_t
    have hlt_b : (x YM.timeAxis).val < a + m₁ := by
      haveI : NeZero l.val := ⟨l.ne_zero⟩
      haveI : Fact (1 < l.val) := ⟨by have := hw1.a_pos; have := hw1.m_pos; have := hw1.hi_lt; omega⟩
      by_contra hge
      have htb : (x YM.timeAxis).val = a + m₁ := by omega
      have hstep : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      rw [hstep, ZMod.val_add, ZMod.val_one l.val, htb] at he2
      have hlt1 : a + m₁ + 1 < l.val ∨ a + m₁ + 1 = l.val := by have := hw1.hi_lt; omega
      rcases hlt1 with hlt1 | heq1
      · rw [Nat.mod_eq_of_lt hlt1] at he2; omega
      · rw [heq1, Nat.mod_self] at he2; have := hw1.a_pos; omega
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact congrFun (hW2 ⟨(x YM.timeAxis).val - a, by omega⟩ (by dsimp; omega)) _

/-- On the second sub-slab `[a + m₁, a + m₁ + m₂]`, any interior configuration `W` matching
`(U_mid, W₂)` on `[a + m₁, a + m₁ + m₂]` gives the same `slabWeight l (a + m₁) m₂ β` as
`assembleSlab l (a + m₁) m₂ U_mid U_plus W₂`. -/
private lemma assembleSlab_agree_right {G : YM.Gauge} (l : YM.Lattice.Side)
    (a m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hw2 : SeamDisjointWindow l (a + m₁) m₂) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l)
    (U_mid : SpatialSliceConfig G l) (W₂ : SlabInteriorConfig G l m₂)
    (W : SlabInteriorConfig G l (m₁ + m₂))
    (hW1 : ∀ k : Fin (m₁ + m₂ - 1),
      (k.val = m₁ - 1 → W.1 k = U_mid) ∧
      (∀ h2 : m₁ ≤ k.val, W.1 k = W₂.1 ⟨k.val - m₁, by omega⟩))
    (hW2 : ∀ (k : Fin (m₁ + m₂)) (h2 : m₁ ≤ k.val), W.2 k = W₂.2 ⟨k.val - m₁, by omega⟩) :
    slabWeight l (a + m₁) m₂ β (assembleSlab l a (m₁ + m₂) U_minus U_plus W) =
      slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ U_mid U_plus W₂) := by
  unfold slabWeight
  congr 1; congr 1
  refine slabEnergy_congr_window l (a + m₁) m₂ hw2 _ _ fun e he1 he2 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at he1 he2 ⊢
  dsimp only [assembleSlab]
  by_cases hμ : μ.val < 3
  · rw [dif_pos hμ, dif_pos hμ]
    by_cases ham1 : (x YM.timeAxis).val = a + m₁
    · rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega), if_pos ham1]
      exact congrFun ((hW1 ⟨(x YM.timeAxis).val - (a + 1), by omega⟩).1 (by dsimp; omega)) _
    · rw [if_neg (by omega), if_neg ham1]
      by_cases ham12 : (x YM.timeAxis).val = a + (m₁ + m₂)
      · rw [if_pos ham12, if_pos (by omega)]
      · rw [if_neg ham12, dif_pos (by omega), if_neg (by omega), dif_pos (by omega)]
        rw [(hW1 ⟨(x YM.timeAxis).val - (a + 1), by omega⟩).2 (by dsimp; omega)]
        exact congrFun (congrArg W₂.1 (Fin.ext (by dsimp; omega))) _
  · rw [dif_neg hμ, dif_neg hμ]
    have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst hμ_t
    have hlt_b : (x YM.timeAxis).val < a + m₁ + m₂ := by
      haveI : NeZero l.val := ⟨l.ne_zero⟩
      haveI : Fact (1 < l.val) := ⟨by have := hw2.a_pos; have := hw2.m_pos; have := hw2.hi_lt; omega⟩
      by_contra hge
      have htb : (x YM.timeAxis).val = a + m₁ + m₂ := by omega
      have hstep : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      rw [hstep, ZMod.val_add, ZMod.val_one l.val, htb] at he2
      have hlt1 : a + m₁ + m₂ + 1 < l.val ∨ a + m₁ + m₂ + 1 = l.val := by have := hw2.hi_lt; omega
      rcases hlt1 with hlt1 | heq1
      · rw [Nat.mod_eq_of_lt hlt1] at he2; omega
      · rw [heq1, Nat.mod_self] at he2; have := hw2.a_pos; omega
    rw [dif_pos (by omega), dif_pos (by omega)]
    rw [hW2 ⟨(x YM.timeAxis).val - a, by omega⟩ (by dsimp; omega)]
    exact congrFun (congrArg W₂.2 (Fin.ext (by dsimp; omega))) _

/-- **Exact Chapman–Kolmogorov Semigroup Identity for `unmarkedSlabKernel`:**
gluing `[a, a + m₁]` and `[a + m₁, a + m₁ + m₂]` reproduces `[a, a + m₁ + m₂]` verbatim. -/
theorem unmarkedSlabKernel_chapmanKolmogorov (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hw : SeamDisjointWindow l a (m₁ + m₂)) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l) :
    unmarkedSlabKernel G l a (m₁ + m₂) β U_minus U_plus =
      ∫ U_mid,
        unmarkedSlabKernel G l a m₁ β U_minus U_mid *
        unmarkedSlabKernel G l (a + m₁) m₂ β U_mid U_plus
      ∂spatialPrior G l := by
  have hw1 : SeamDisjointWindow l a m₁ := ⟨hw.a_pos, hm₁, by have := hw.hi_lt; omega⟩
  have hw2 : SeamDisjointWindow l (a + m₁) m₂ := ⟨by have := hw.a_pos; omega, hm₂, by have := hw.hi_lt; omega⟩
  let e := splitSlabInteriorMeasurableEquiv G l m₁ m₂ hm₁ hm₂
  have hmp := (measurePreserving_splitSlabInterior G l m₁ m₂ hm₁ hm₂).symm e
  unfold unmarkedSlabKernel
  rw [← hmp.integral_comp' (g := fun W =>
    slabWeight l a (m₁ + m₂) β (assembleSlab l a (m₁ + m₂) U_minus U_plus W))]
  have hrew : (fun q : SpatialSliceConfig G l ×
      (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) =>
      slabWeight l a (m₁ + m₂) β (assembleSlab l a (m₁ + m₂) U_minus U_plus (e.symm q))) =
      fun q =>
        slabWeight l a m₁ β (assembleSlab l a m₁ U_minus q.1 q.2.1) *
        slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ q.1 U_plus q.2.2) := by
    funext ⟨U_mid, W₁, W₂⟩
    rw [slabWeight_add l a m₁ m₂ hm₁ hm₂ β,
      assembleSlab_agree_left l a m₁ m₂ hm₁ hm₂ hw1 β U_minus U_plus U_mid W₁
        (e.symm (U_mid, (W₁, W₂)))
        (fun k => ⟨fun h1 => by rw [splitSlabInterior_symm_fst, dif_pos h1],
          fun h2 => by rw [splitSlabInterior_symm_fst, dif_neg (by omega), dif_pos h2]⟩)
        (fun k h1 => by rw [splitSlabInterior_symm_snd, dif_pos h1]),
      assembleSlab_agree_right l a m₁ m₂ hm₁ hm₂ hw2 β U_minus U_plus U_mid W₂
        (e.symm (U_mid, (W₁, W₂)))
        (fun k => ⟨fun h2 => by rw [splitSlabInterior_symm_fst, dif_neg (by omega), dif_pos h2],
          fun h2 => by rw [splitSlabInterior_symm_fst, dif_neg (by omega), dif_neg (by omega)]⟩)
        (fun k h2 => by rw [splitSlabInterior_symm_snd, dif_neg (by omega)])]
  rw [hrew]
  have hcont1 : Continuous (fun p : SpatialSliceConfig G l × SlabInteriorConfig G l m₁ =>
      slabWeight l a m₁ β (assembleSlab l a m₁ U_minus p.1 p.2)) :=
    (continuous_slabWeight l a m₁ β).comp
      ((continuous_assembleSlab l a m₁).comp
        ((continuous_const (y := U_minus)).prodMk (continuous_fst.prodMk continuous_snd)))
  have hcont2 : Continuous (fun p : SpatialSliceConfig G l × SlabInteriorConfig G l m₂ =>
      slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ p.1 U_plus p.2)) :=
    (continuous_slabWeight l (a + m₁) m₂ β).comp
      ((continuous_assembleSlab l (a + m₁) m₂).comp
        (continuous_fst.prodMk ((continuous_const (y := U_plus)).prodMk continuous_snd)))
  haveI : BorelSpace (SpatialSliceConfig G l) := inferInstance
  haveI : BorelSpace (SlabInteriorConfig G l m₁) := inferInstance
  haveI : BorelSpace (SlabInteriorConfig G l m₂) := inferInstance
  haveI : BorelSpace (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) := inferInstance
  haveI : BorelSpace (SpatialSliceConfig G l ×
      (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂)) := inferInstance
  haveI : IsProbabilityMeasure
      ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂)) := inferInstance
  haveI : SFinite (spatialPrior G l) := sfinite_of_prob _
  haveI : SFinite (slabInteriorPrior G l m₁) := sfinite_of_prob _
  haveI : SFinite (slabInteriorPrior G l m₂) := sfinite_of_prob _
  haveI : SFinite
      ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂)) := sfinite_of_prob _
  haveI : IsFiniteMeasureOnCompacts
      ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂)) :=
    isFiniteMeasureOnCompacts_of_prob _
  haveI : IsProbabilityMeasure
      ((spatialPrior G l).prod ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂))) :=
    inferInstance
  haveI : IsFiniteMeasureOnCompacts
      ((spatialPrior G l).prod ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂))) :=
    isFiniteMeasureOnCompacts_of_prob _
  have hint_all : Integrable
      (fun q : SpatialSliceConfig G l ×
        (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) =>
        slabWeight l a m₁ β (assembleSlab l a m₁ U_minus q.1 q.2.1) *
        slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ q.1 U_plus q.2.2))
      ((spatialPrior G l).prod ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂))) := by
    have hproj1 : Continuous (fun q : SpatialSliceConfig G l ×
        (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) => (q.1, q.2.1)) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hproj2 : Continuous (fun q : SpatialSliceConfig G l ×
        (SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂) => (q.1, q.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hcont := (hcont1.comp hproj1).mul (hcont2.comp hproj2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod _ hint_all]
  refine integral_congr_ae (Eventually.of_forall fun U_mid => ?_)
  have hint_inner : Integrable
      (fun p : SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂ =>
        slabWeight l a m₁ β (assembleSlab l a m₁ U_minus U_mid p.1) *
        slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ U_mid U_plus p.2))
      ((slabInteriorPrior G l m₁).prod (slabInteriorPrior G l m₂)) := by
    have hproj1 : Continuous (fun p : SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂ =>
        (U_mid, p.1)) := (continuous_const (y := U_mid)).prodMk continuous_fst
    have hproj2 : Continuous (fun p : SlabInteriorConfig G l m₁ × SlabInteriorConfig G l m₂ =>
        (U_mid, p.2)) := (continuous_const (y := U_mid)).prodMk continuous_snd
    have hcont := (hcont1.comp hproj1).mul (hcont2.comp hproj2)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only
  rw [MeasureTheory.integral_prod _ hint_inner]
  have hfactor : ∀ W₁ : SlabInteriorConfig G l m₁,
      (∫ W₂, slabWeight l a m₁ β (assembleSlab l a m₁ U_minus U_mid W₁) *
        slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ U_mid U_plus W₂)
        ∂slabInteriorPrior G l m₂) =
      slabWeight l a m₁ β (assembleSlab l a m₁ U_minus U_mid W₁) *
        (∫ W₂, slabWeight l (a + m₁) m₂ β (assembleSlab l (a + m₁) m₂ U_mid U_plus W₂)
          ∂slabInteriorPrior G l m₂) := fun W₁ =>
    integral_const_mul _ _
  simp_rw [hfactor]
  exact integral_mul_const _ _

/-- Complex-valued Chapman–Kolmogorov identity for `unmarkedSlabKernelC`. -/
theorem unmarkedSlabKernelC_chapmanKolmogorov (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hw : SeamDisjointWindow l a (m₁ + m₂)) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l) :
    unmarkedSlabKernelC G l a (m₁ + m₂) β U_minus U_plus =
      ∫ U_mid,
        unmarkedSlabKernelC G l a m₁ β U_minus U_mid *
        unmarkedSlabKernelC G l (a + m₁) m₂ β U_mid U_plus
      ∂spatialPrior G l := by
  unfold unmarkedSlabKernelC
  rw [unmarkedSlabKernel_chapmanKolmogorov G l a m₁ m₂ hm₁ hm₂ hw β U_minus U_plus]
  have hintC : Integrable (fun U_mid : SpatialSliceConfig G l =>
      unmarkedSlabKernel G l a m₁ β U_minus U_mid *
      unmarkedSlabKernel G l (a + m₁) m₂ β U_mid U_plus) (spatialPrior G l) :=
    (((continuous_unmarkedSlabKernel G l a m₁ β).comp
        ((continuous_const (y := U_minus)).prodMk continuous_id)).mul
      ((continuous_unmarkedSlabKernel G l (a + m₁) m₂ β).comp
        (continuous_id.prodMk (continuous_const (y := U_plus))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul] using
    (Complex.ofRealCLM.integral_comp_comm hintC).symm

/-- Operator-level Chapman–Kolmogorov semigroup identity in `Lp ℂ 2 (spatialPrior G l)`. -/
theorem unmarkedSlabOp_add (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hw : SeamDisjointWindow l a (m₁ + m₂)) (β : ℝ) :
    unmarkedSlabOp G l a (m₁ + m₂) β =
      (unmarkedSlabOp G l a m₁ β).comp (unmarkedSlabOp G l (a + m₁) m₂ β) := by
  unfold unmarkedSlabOp
  rw [integralOp_comp_eq]
  have hkeq : (fun x z => ∫ y,
      unmarkedSlabKernelC G l a m₁ β x y *
      unmarkedSlabKernelC G l (a + m₁) m₂ β y z ∂spatialPrior G l) =
      unmarkedSlabKernelC G l a (m₁ + m₂) β := by
    funext x z
    exact (unmarkedSlabKernelC_chapmanKolmogorov G l a m₁ m₂ hm₁ hm₂ hw β x z).symm
  simp_rw [hkeq]

/-- Time-translation invariance of `unmarkedSlabOp`. -/
theorem unmarkedSlabOp_timeShift (G : YM.Gauge) (l : YM.Lattice.Side)
    (a b m : ℕ) (hwa : SeamDisjointWindow l a m) (hwb : SeamDisjointWindow l b m) (β : ℝ) :
    unmarkedSlabOp G l a m β = unmarkedSlabOp G l b m β := by
  unfold unmarkedSlabOp
  have hkeq : unmarkedSlabKernelC G l a m β = unmarkedSlabKernelC G l b m β := by
    funext x y
    unfold unmarkedSlabKernelC
    rw [unmarkedSlabKernel_timeShift G l a b m hwa hwb β x y]
  simp_rw [hkeq]

/-- **Exact `m`-Fold Power Identity in `Lp ℂ 2 (spatialPrior G l)`:**
for every seam-disjoint window `[a, a + m]`, the unmarked native slab operator of width `m`
is literally the `m`-th power of the width-1 unmarked native slab operator. -/
theorem unmarkedSlabOp_eq_pow_one (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m : ℕ) (hw : SeamDisjointWindow l a m) (β : ℝ) :
    unmarkedSlabOp G l a m β = (unmarkedSlabOp G l a 1 β) ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := hw.m_pos; omega⟩
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hw_rest : SeamDisjointWindow l (a + 1) (k + 1) :=
      ⟨by have := hw.a_pos; omega, by omega, by have := hw.hi_lt; omega⟩
    have hw_rest_a : SeamDisjointWindow l a (k + 1) :=
      ⟨hw.a_pos, by omega, by have := hw.hi_lt; omega⟩
    have hadd : k + 1 + 1 = 1 + (k + 1) := by omega
    have hw_add : SeamDisjointWindow l a (1 + (k + 1)) := by rwa [← hadd]
    rw [hadd, unmarkedSlabOp_add G l a 1 (k + 1) le_rfl (by omega) hw_add β,
      unmarkedSlabOp_timeShift G l (a + 1) a (k + 1) hw_rest hw_rest_a β,
      ih a hw_rest_a, ← ContinuousLinearMap.mul_def, ← pow_succ', hadd]

end UnmarkedSlabSemigroup

-- ============================================================================
-- Section 2: Spatial Gauge-Averaging Projection `spatialGaugeProj` &
--            Two-Sided Descent for `markedSlabOp` and `unmarkedSlabOp`
-- ============================================================================

section SpatialGaugeProjection

/-- Normalized product Haar probability measure on 3D spatial gauge transformations. -/
def spatialGaugeGroupPrior (G : YM.Gauge) (l : YM.Lattice.Side) :
    Measure (SpatialSite l → G.El) :=
  Measure.pi fun _ : SpatialSite l => G.probHaar

instance instIsProbabilityMeasureSpatialGaugeGroupPrior (G : YM.Gauge) (l : YM.Lattice.Side) :
    IsProbabilityMeasure (spatialGaugeGroupPrior G l) := by
  unfold spatialGaugeGroupPrior; infer_instance

/-- Group action laws for `spatialGauge`. -/
theorem spatialGauge_one {G : YM.Gauge} {l : YM.Lattice.Side} (U : SpatialSliceConfig G l) :
    spatialGauge (fun _ : SpatialSite l => (1 : G.El)) U = U := by
  funext ⟨x, i⟩; simp [spatialGauge]

theorem spatialGauge_mul {G : YM.Gauge} {l : YM.Lattice.Side}
    (g h : SpatialSite l → G.El) (U : SpatialSliceConfig G l) :
    spatialGauge (fun x => g x * h x) U = spatialGauge g (spatialGauge h U) := by
  funext ⟨x, i⟩
  simp [spatialGauge, mul_assoc, mul_inv_rev]

theorem continuous_spatialGauge_uncurry (G : YM.Gauge) (l : YM.Lattice.Side) :
    Continuous (fun p : (SpatialSite l → G.El) × SpatialSliceConfig G l =>
      spatialGauge p.1 p.2) := by
  rw [continuous_pi_iff]
  intro ⟨x, i⟩
  exact (((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply (x, i)).comp continuous_snd)).mul
    (((continuous_apply (fun j => x j + if j = i then 1 else 0)).comp continuous_fst).inv)

theorem continuous_spatialGauge {G : YM.Gauge} {l : YM.Lattice.Side}
    (g : SpatialSite l → G.El) :
    Continuous (spatialGauge g) := by
  rw [continuous_pi_iff]
  intro ⟨x, i⟩
  exact (continuous_const.mul (continuous_apply (x, i))).mul continuous_const

/-- `spatialGauge g` preserves the normalized product Haar probability measure `spatialPrior G l`. -/
theorem measurePreserving_spatialGauge {G : YM.Gauge} (l : YM.Lattice.Side)
    (g : SpatialSite l → G.El) :
    MeasurePreserving (spatialGauge g) (spatialPrior G l) (spatialPrior G l) := by
  unfold spatialPrior spatialGauge
  exact measurePreserving_pi _ _
    (f := fun (e : SpatialSite l × YM.SpaceAxis) (u : G.El) =>
      g e.1 * u * (g (fun j => e.1 j + if j = e.2 then 1 else 0))⁻¹)
    fun e => G.preserve_two_sided _ _

/-- Left multiplication by `h` preserves `spatialGaugeGroupPrior G l`. -/
theorem measurePreserving_spatialGaugeGroup_mul_left (G : YM.Gauge) (l : YM.Lattice.Side)
    (h : SpatialSite l → G.El) :
    MeasurePreserving (fun g : SpatialSite l → G.El => fun x => h x * g x)
      (spatialGaugeGroupPrior G l) (spatialGaugeGroupPrior G l) := by
  unfold spatialGaugeGroupPrior
  exact measurePreserving_pi _ _
    (f := fun (x : SpatialSite l) (u : G.El) => h x * u)
    fun x => by
      simpa [mul_one] using G.preserve_two_sided (h x) (1 : G.El)

/-- Inversion `g ↦ g⁻¹` preserves `spatialGaugeGroupPrior G l`. -/
theorem measurePreserving_spatialGaugeGroup_inv (G : YM.Gauge) (l : YM.Lattice.Side) :
    MeasurePreserving (fun g : SpatialSite l → G.El => fun x => (g x)⁻¹)
      (spatialGaugeGroupPrior G l) (spatialGaugeGroupPrior G l) := by
  unfold spatialGaugeGroupPrior
  exact measurePreserving_pi _ _
    (f := fun (_ : SpatialSite l) (u : G.El) => u⁻¹)
    fun _ => G.preserve_inv

/-- Unitary `L²` gauge-action operator `(U_g ψ)(U) = ψ(spatialGauge g U)`. -/
def spatialGaugeActOp (G : YM.Gauge) (l : YM.Lattice.Side) (g : SpatialSite l → G.El) :
    Lp ℂ 2 (spatialPrior G l) →ₗᵢ[ℂ] Lp ℂ 2 (spatialPrior G l) :=
  Lp.compMeasurePreservingₗᵢ ℂ (spatialGauge g) (measurePreserving_spatialGauge l g)

theorem spatialGaugeActOp_coeFn_ae (G : YM.Gauge) (l : YM.Lattice.Side)
    (g : SpatialSite l → G.El) (ψ : Lp ℂ 2 (spatialPrior G l)) :
    (spatialGaugeActOp G l g ψ : SpatialSliceConfig G l → ℂ) =ᵐ[spatialPrior G l]
      fun U => (ψ : SpatialSliceConfig G l → ℂ) (spatialGauge g U) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_spatialGauge l g)

theorem spatialGaugeActOp_mul (G : YM.Gauge) (l : YM.Lattice.Side)
    (g h : SpatialSite l → G.El) (ψ : Lp ℂ 2 (spatialPrior G l)) :
    spatialGaugeActOp G l g (spatialGaugeActOp G l h ψ) =
      spatialGaugeActOp G l (fun x => h x * g x) ψ := by
  apply Lp.ext
  have h1 := spatialGaugeActOp_coeFn_ae G l g (spatialGaugeActOp G l h ψ)
  have h2 := (measurePreserving_spatialGauge l g).quasiMeasurePreserving.ae_eq_comp
    (spatialGaugeActOp_coeFn_ae G l h ψ)
  have h3 := spatialGaugeActOp_coeFn_ae G l (fun x => h x * g x) ψ
  filter_upwards [h1, h2, h3] with U hu1 hu2 hu3
  dsimp only [Function.comp_apply] at hu2
  rw [hu1, hu2, hu3, spatialGauge_mul]

theorem spatialGaugeActOp_inner_adjoint (G : YM.Gauge) (l : YM.Lattice.Side)
    (g : SpatialSite l → G.El) (ψ φ : Lp ℂ 2 (spatialPrior G l)) :
    ⟪spatialGaugeActOp G l g ψ, φ⟫_ℂ =
      ⟪ψ, spatialGaugeActOp G l (fun x => (g x)⁻¹) φ⟫_ℂ := by
  have hmp := measurePreserving_spatialGauge l (fun x => (g x)⁻¹)
  have hcomp : ∀ U, spatialGauge g (spatialGauge (fun x => (g x)⁻¹) U) = U := by
    intro U
    rw [← spatialGauge_mul]
    rw [show (fun x => g x * (g x)⁻¹) = fun _ => (1 : G.El) from
      funext fun x => mul_inv_cancel (g x), spatialGauge_one]
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ U, ⟪(spatialGaugeActOp G l g ψ : SpatialSliceConfig G l → ℂ) U,
      (φ : SpatialSliceConfig G l → ℂ) U⟫_ℂ ∂spatialPrior G l =
      ∫ U, ⟪(ψ : SpatialSliceConfig G l → ℂ) (spatialGauge g U),
        (φ : SpatialSliceConfig G l → ℂ) U⟫_ℂ ∂spatialPrior G l := by
    refine integral_congr_ae ?_
    filter_upwards [spatialGaugeActOp_coeFn_ae G l g ψ] with U hU
    rw [hU]
  have hR : ∫ U, ⟪(ψ : SpatialSliceConfig G l → ℂ) U,
      (spatialGaugeActOp G l (fun x => (g x)⁻¹) φ : SpatialSliceConfig G l → ℂ) U⟫_ℂ
        ∂spatialPrior G l =
      ∫ U, ⟪(ψ : SpatialSliceConfig G l → ℂ) U,
        (φ : SpatialSliceConfig G l → ℂ) (spatialGauge (fun x => (g x)⁻¹) U)⟫_ℂ
        ∂spatialPrior G l := by
    refine integral_congr_ae ?_
    filter_upwards [spatialGaugeActOp_coeFn_ae G l (fun x => (g x)⁻¹) φ] with U hU
    rw [hU]
  rw [hL, hR]
  have hf_aem : AEStronglyMeasurable
      (fun U : SpatialSliceConfig G l =>
        ⟪(ψ : SpatialSliceConfig G l → ℂ) (spatialGauge g U),
          (φ : SpatialSliceConfig G l → ℂ) U⟫_ℂ)
      (spatialPrior G l) :=
    ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
      (measurePreserving_spatialGauge l g).quasiMeasurePreserving).inner
      (Lp.aestronglyMeasurable φ)
  have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hf_aem)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  rw [hcomp U]

/-- Continuity of the gauge-action orbit map `g ↦ spatialGaugeActOp G l g ψ` on `Lp ℂ 2`. -/
theorem continuous_spatialGaugeActOp_apply (G : YM.Gauge) (l : YM.Lattice.Side)
    (ψ : Lp ℂ 2 (spatialPrior G l)) :
    Continuous (fun g : SpatialSite l → G.El => spatialGaugeActOp G l g ψ) := by
  haveI : (spatialPrior G l).WeaklyRegular := Measure.Regular.weaklyRegular
  -- First prove continuity on continuous functions `f : C(SpatialSliceConfig G l, ℂ)`.
  have hcont_fn : ∀ f : C(SpatialSliceConfig G l, ℂ),
      Continuous (fun g : SpatialSite l → G.El =>
        spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) := by
    intro f
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    let S : Set ((SpatialSite l → G.El) × SpatialSliceConfig G l) :=
      {p | ‖f (spatialGauge p.1 p.2) - f (spatialGauge g₀ p.2)‖ < ε / 2}
    have hS_open : IsOpen S := by
      have hc : Continuous (fun p : (SpatialSite l → G.El) × SpatialSliceConfig G l =>
          ‖f (spatialGauge p.1 p.2) - f (spatialGauge g₀ p.2)‖) :=
        ((f.continuous.comp (continuous_spatialGauge_uncurry G l)).sub
          (f.continuous.comp ((continuous_spatialGauge g₀).comp continuous_snd))).norm
      exact isOpen_lt hc continuous_const
    have hS_sub : ({g₀} : Set (SpatialSite l → G.El)) ×ˢ (univ : Set (SpatialSliceConfig G l)) ⊆ S := by
      rintro ⟨g, U⟩ ⟨hg, _⟩
      have hge : g = g₀ := hg
      subst hge
      show ‖f (spatialGauge g U) - f (spatialGauge g U)‖ < ε / 2
      simpa using hε2
    obtain ⟨V, W, hV_open, _, hg₀V, hW_univ, hVW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hS_open hS_sub
    filter_upwards [hV_open.mem_nhds (hg₀V rfl)] with g hgV
    rw [dist_eq_norm]
    have hae_diff : ((spatialGaugeActOp G l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f) -
        spatialGaugeActOp G l g₀
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f) :
        Lp ℂ 2 (spatialPrior G l)) : SpatialSliceConfig G l → ℂ) =ᵐ[spatialPrior G l]
        fun U => f (spatialGauge g U) - f (spatialGauge g₀ U) := by
      have hsub := Lp.coeFn_sub
        (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
        (spatialGaugeActOp G l g₀ (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
      have h1 := spatialGaugeActOp_coeFn_ae G l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)
      have h2 := spatialGaugeActOp_coeFn_ae G l g₀
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)
      have hf1 := (measurePreserving_spatialGauge l g).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (spatialPrior G l) f)
      have hf2 := (measurePreserving_spatialGauge l g₀).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (spatialPrior G l) f)
      filter_upwards [hsub, h1, h2, hf1, hf2] with U hs hU1 hU2 hUf1 hUf2
      dsimp only [Function.comp_apply] at hUf1 hUf2
      rw [hs, Pi.sub_apply, hU1, hU2, hUf1, hUf2]
    have hnorm_le : ‖spatialGaugeActOp G l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f) -
        spatialGaugeActOp G l g₀
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)‖ ≤ ε / 2 := by
      set diff := spatialGaugeActOp G l g
          (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f) -
        spatialGaugeActOp G l g₀
          (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)
      have hsq : ‖diff‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        have hre : ‖diff‖ ^ 2 = (⟪diff, diff⟫_ℂ).re :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) diff).symm
        rw [hre, L2.inner_def]
        have hinner_int : Integrable (fun U : SpatialSliceConfig G l =>
            ⟪(diff : SpatialSliceConfig G l → ℂ) U, (diff : SpatialSliceConfig G l → ℂ) U⟫_ℂ)
            (spatialPrior G l) := L2.integrable_inner diff diff
        change Complex.reCLM (∫ U, ⟪(diff : SpatialSliceConfig G l → ℂ) U,
          (diff : SpatialSliceConfig G l → ℂ) U⟫_ℂ ∂spatialPrior G l) ≤ (ε / 2) ^ 2
        rw [← Complex.reCLM.integral_comp_comm hinner_int]
        have hae_sq : (fun U : SpatialSliceConfig G l =>
            Complex.reCLM (⟪(diff : SpatialSliceConfig G l → ℂ) U,
              (diff : SpatialSliceConfig G l → ℂ) U⟫_ℂ)) =ᵐ[spatialPrior G l]
            fun U => ‖f (spatialGauge g U) - f (spatialGauge g₀ U)‖ ^ 2 := by
          filter_upwards [hae_diff] with U hU
          simp only [Complex.reCLM_apply, hU]
          exact inner_self_eq_norm_sq (𝕜 := ℂ) (f (spatialGauge g U) - f (spatialGauge g₀ U))
        rw [integral_congr_ae hae_sq]
        haveI : BorelSpace (SpatialSliceConfig G l) := inferInstance
        haveI : IsFiniteMeasureOnCompacts (spatialPrior G l) :=
          isFiniteMeasureOnCompacts_of_prob _
        have hcont_sq : Continuous (fun U : SpatialSliceConfig G l =>
            ‖f (spatialGauge g U) - f (spatialGauge g₀ U)‖ ^ 2) :=
          (((f.continuous.comp (continuous_spatialGauge g)).sub
            (f.continuous.comp (continuous_spatialGauge g₀))).norm).pow 2
        have hint_sq : Integrable (fun U : SpatialSliceConfig G l =>
            ‖f (spatialGauge g U) - f (spatialGauge g₀ U)‖ ^ 2) (spatialPrior G l) :=
          hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        calc ∫ U, ‖f (spatialGauge g U) - f (spatialGauge g₀ U)‖ ^ 2 ∂spatialPrior G l
            ≤ ∫ _ : SpatialSliceConfig G l, (ε / 2) ^ 2 ∂spatialPrior G l := by
              refine integral_mono hint_sq (integrable_const _) fun U => ?_
              have hmem : (g, U) ∈ S := hVW ⟨hgV, hW_univ (mem_univ U)⟩
              have hlt : ‖f (spatialGauge g U) - f (spatialGauge g₀ U)‖ < ε / 2 := hmem
              exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt) 2
          _ = (ε / 2) ^ 2 := by simp
      nlinarith [norm_nonneg diff]
    linarith
  -- Extend from dense `ContinuousMap.toLp` to all `ψ : Lp ℂ 2` via `‖U_g‖ = 1`.
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := spatialPrior G l) (𝕜 := ℂ) (by norm_num)
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp hdense ψ (ε / 3) (by linarith)
  have hf_nhds : ∀ᶠ g in 𝓝 g₀,
      dist (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
        (spatialGaugeActOp G l g₀ (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) < ε / 3 :=
    Metric.continuousAt_iff'.mp ((hcont_fn f).continuousAt (x := g₀)) (ε / 3) (by linarith)
  filter_upwards [hf_nhds] with g h2
  have h1 : dist (spatialGaugeActOp G l g ψ)
      (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) < ε / 3 := by
    rw [(spatialGaugeActOp G l g).isometry.dist_eq]; exact hf
  have h3 : dist (spatialGaugeActOp G l g₀ (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
      (spatialGaugeActOp G l g₀ ψ) < ε / 3 := by
    rw [(spatialGaugeActOp G l g₀).isometry.dist_eq, dist_comm]; exact hf
  calc dist (spatialGaugeActOp G l g ψ) (spatialGaugeActOp G l g₀ ψ)
      ≤ dist (spatialGaugeActOp G l g ψ)
          (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) +
        dist (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
          (spatialGaugeActOp G l g₀ ψ) := dist_triangle _ _ _
    _ ≤ dist (spatialGaugeActOp G l g ψ)
          (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) +
        (dist (spatialGaugeActOp G l g (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
          (spatialGaugeActOp G l g₀ (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f)) +
         dist (spatialGaugeActOp G l g₀ (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior G l) ℂ f))
          (spatialGaugeActOp G l g₀ ψ)) := add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Integrability of `g ↦ spatialGaugeActOp G l g ψ` over `spatialGaugeGroupPrior G l`. -/
theorem integrable_spatialGaugeActOp_apply (G : YM.Gauge) (l : YM.Lattice.Side)
    (ψ : Lp ℂ 2 (spatialPrior G l)) :
    Integrable (fun g : SpatialSite l → G.El => spatialGaugeActOp G l g ψ)
      (spatialGaugeGroupPrior G l) :=
  (continuous_spatialGaugeActOp_apply G l ψ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Spatial Gauge-Averaging Projection `P_phys` on `Lp ℂ 2 (spatialPrior G l)`:**
`(P_phys ψ) = ∫ g, U_g ψ ∂spatialGaugeGroupPrior G l`. -/
def spatialGaugeProj (G : YM.Gauge) (l : YM.Lattice.Side) :
    Lp ℂ 2 (spatialPrior G l) →L[ℂ] Lp ℂ 2 (spatialPrior G l) :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ g, spatialGaugeActOp G l g ψ ∂spatialGaugeGroupPrior G l
      map_add' := fun ψ₁ ψ₂ => by
        simp only [map_add]
        exact integral_add (integrable_spatialGaugeActOp_apply G l ψ₁)
          (integrable_spatialGaugeActOp_apply G l ψ₂)
      map_smul' := fun c ψ => by
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul c (fun g => spatialGaugeActOp G l g ψ) }
    1
    (fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖∫ g, spatialGaugeActOp G l g ψ ∂spatialGaugeGroupPrior G l‖
          ≤ ∫ g, ‖spatialGaugeActOp G l g ψ‖ ∂spatialGaugeGroupPrior G l :=
            norm_integral_le_integral_norm _
        _ = ∫ _ : SpatialSite l → G.El, ‖ψ‖ ∂spatialGaugeGroupPrior G l := by
            congr 1; funext g; exact (spatialGaugeActOp G l g).norm_map ψ
        _ = ‖ψ‖ := by simp)

theorem spatialGaugeProj_apply (G : YM.Gauge) (l : YM.Lattice.Side)
    (ψ : Lp ℂ 2 (spatialPrior G l)) :
    spatialGaugeProj G l ψ = ∫ g, spatialGaugeActOp G l g ψ ∂spatialGaugeGroupPrior G l := rfl

theorem spatialGaugeProj_norm_le_one (G : YM.Gauge) (l : YM.Lattice.Side) :
    ‖spatialGaugeProj G l‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Gauge-invariance of `spatialGaugeProj`: `U_h (P_phys ψ) = P_phys ψ`. -/
theorem spatialGaugeActOp_comp_spatialGaugeProj (G : YM.Gauge) (l : YM.Lattice.Side)
    (h : SpatialSite l → G.El) (ψ : Lp ℂ 2 (spatialPrior G l)) :
    spatialGaugeActOp G l h (spatialGaugeProj G l ψ) = spatialGaugeProj G l ψ := by
  rw [spatialGaugeProj_apply]
  change (spatialGaugeActOp G l h).toContinuousLinearMap
      (∫ g, spatialGaugeActOp G l g ψ ∂spatialGaugeGroupPrior G l) = _
  rw [← (spatialGaugeActOp G l h).toContinuousLinearMap.integral_comp_comm
    (integrable_spatialGaugeActOp_apply G l ψ)]
  simp only [LinearIsometry.coe_toContinuousLinearMap, spatialGaugeActOp_mul]
  -- Change of variables `g ↦ g * h` (right multiplication preserves Haar measure).
  let eR : (SpatialSite l → G.El) ≃ᵐ (SpatialSite l → G.El) :=
    { toFun := fun g x => g x * h x
      invFun := fun g x => g x * (h x)⁻¹
      left_inv := fun g => by funext x; simp [mul_assoc]
      right_inv := fun g => by funext x; simp [mul_assoc]
      measurable_toFun := by
        rw [measurable_pi_iff]
        intro x
        exact (measurable_pi_apply x).mul measurable_const
      measurable_invFun := by
        rw [measurable_pi_iff]
        intro x
        exact (measurable_pi_apply x).mul measurable_const }
  have hmp : MeasurePreserving eR (spatialGaugeGroupPrior G l) (spatialGaugeGroupPrior G l) := by
    unfold spatialGaugeGroupPrior
    exact measurePreserving_pi _ _
      (f := fun (x : SpatialSite l) (u : G.El) => u * h x)
      fun x => by simpa [one_mul] using G.preserve_two_sided (1 : G.El) (h x)
  exact hmp.integral_comp' (g := fun g => spatialGaugeActOp G l g ψ)

/-- **Idempotence (`P_phys² = P_phys`).** -/
theorem spatialGaugeProj_idem (G : YM.Gauge) (l : YM.Lattice.Side) :
    (spatialGaugeProj G l).comp (spatialGaugeProj G l) = spatialGaugeProj G l := by
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply, spatialGaugeProj_apply]
  have hconst : (fun h => spatialGaugeActOp G l h (spatialGaugeProj G l ψ)) =
      fun _ => spatialGaugeProj G l ψ := by
    funext h; exact spatialGaugeActOp_comp_spatialGaugeProj G l h ψ
  rw [hconst]
  simp

/-- **Self-Adjointness (`P_phys* = P_phys`) in `Lp ℂ 2 (spatialPrior G l)`.** -/
theorem spatialGaugeProj_inner_selfAdjoint (G : YM.Gauge) (l : YM.Lattice.Side)
    (ψ φ : Lp ℂ 2 (spatialPrior G l)) :
    ⟪spatialGaugeProj G l ψ, φ⟫_ℂ = ⟪ψ, spatialGaugeProj G l φ⟫_ℂ := by
  rw [spatialGaugeProj_apply, spatialGaugeProj_apply]
  have hL : ⟪∫ g, spatialGaugeActOp G l g ψ ∂spatialGaugeGroupPrior G l, φ⟫_ℂ =
      ∫ g, ⟪spatialGaugeActOp G l g ψ, φ⟫_ℂ ∂spatialGaugeGroupPrior G l := by
    have h1 := (innerSL ℂ φ).integral_comp_comm (integrable_spatialGaugeActOp_apply G l ψ)
    simp only [innerSL_apply_apply] at h1
    rw [← inner_conj_symm, ← h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact inner_conj_symm _ _
  have hR : ⟪ψ, ∫ g, spatialGaugeActOp G l g φ ∂spatialGaugeGroupPrior G l⟫_ℂ =
      ∫ g, ⟪ψ, spatialGaugeActOp G l g φ⟫_ℂ ∂spatialGaugeGroupPrior G l := by
    have h1 := (innerSL ℂ ψ).integral_comp_comm (integrable_spatialGaugeActOp_apply G l φ)
    simpa only [innerSL_apply_apply] using h1.symm
  rw [hL, hR]
  simp_rw [spatialGaugeActOp_inner_adjoint]
  let eInv : (SpatialSite l → G.El) ≃ᵐ (SpatialSite l → G.El) :=
    { toFun := fun g x => (g x)⁻¹
      invFun := fun g x => (g x)⁻¹
      left_inv := fun g => by funext x; simp
      right_inv := fun g => by funext x; simp
      measurable_toFun := by
        rw [measurable_pi_iff]; intro x; exact (measurable_pi_apply x).inv
      measurable_invFun := by
        rw [measurable_pi_iff]; intro x; exact (measurable_pi_apply x).inv }
  have hmp : MeasurePreserving eInv (spatialGaugeGroupPrior G l) (spatialGaugeGroupPrior G l) :=
    measurePreserving_spatialGaugeGroup_inv G l
  exact hmp.integral_comp' (g := fun g => ⟪ψ, spatialGaugeActOp G l g φ⟫_ℂ)

/-- **Left Descent Lemma:** any continuous integral operator whose kernel is left-invariant
under `spatialGauge` satisfies `P_phys ∘L integralOp K = integralOp K`. -/
theorem spatialGaugeProj_comp_integralOp_of_left_inv (G : YM.Gauge) (l : YM.Lattice.Side)
    (K : SpatialSliceConfig G l → SpatialSliceConfig G l → ℂ)
    (hK : Continuous (fun p : SpatialSliceConfig G l × SpatialSliceConfig G l => K p.1 p.2))
    (hleft : ∀ g U V, K (spatialGauge g U) V = K U V) :
    (spatialGaugeProj G l).comp (integralOp (spatialPrior G l) K hK) =
      integralOp (spatialPrior G l) K hK := by
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply, spatialGaugeProj_apply]
  have hfix : ∀ g : SpatialSite l → G.El,
      spatialGaugeActOp G l g (integralOp (spatialPrior G l) K hK ψ) =
        integralOp (spatialPrior G l) K hK ψ := by
    intro g
    apply Lp.ext
    have h1 := spatialGaugeActOp_coeFn_ae G l g (integralOp (spatialPrior G l) K hK ψ)
    have h2 := (measurePreserving_spatialGauge l g).quasiMeasurePreserving.ae_eq_comp
      (integralOp_coeFn (spatialPrior G l) K hK ψ)
    have h3 := integralOp_coeFn (spatialPrior G l) K hK ψ
    filter_upwards [h1, h2, h3] with U hu1 hu2 hu3
    dsimp only [Function.comp_apply] at hu2
    rw [hu1, hu2, hu3]
    unfold integralOpFun
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only
    rw [hleft g U V]
  simp_rw [hfix]
  simp

/-- **Right Descent Lemma:** any continuous integral operator whose kernel is right-invariant
under `spatialGauge` satisfies `integralOp K ∘L P_phys = integralOp K`. -/
theorem integralOp_comp_spatialGaugeProj_of_right_inv (G : YM.Gauge) (l : YM.Lattice.Side)
    (K : SpatialSliceConfig G l → SpatialSliceConfig G l → ℂ)
    (hK : Continuous (fun p : SpatialSliceConfig G l × SpatialSliceConfig G l => K p.1 p.2))
    (hright : ∀ g U V, K U (spatialGauge g V) = K U V) :
    (integralOp (spatialPrior G l) K hK).comp (spatialGaugeProj G l) =
      integralOp (spatialPrior G l) K hK := by
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply, spatialGaugeProj_apply]
  rw [← (integralOp (spatialPrior G l) K hK).integral_comp_comm
    (integrable_spatialGaugeActOp_apply G l ψ)]
  have hfix : ∀ g : SpatialSite l → G.El,
      integralOp (spatialPrior G l) K hK (spatialGaugeActOp G l g ψ) =
        integralOp (spatialPrior G l) K hK ψ := by
    intro g
    apply Lp.ext
    have h1 := integralOp_coeFn (spatialPrior G l) K hK (spatialGaugeActOp G l g ψ)
    have h2 := integralOp_coeFn (spatialPrior G l) K hK ψ
    filter_upwards [h1, h2] with U hu1 hu2
    rw [hu1, hu2]
    unfold integralOpFun
    have hae : (fun V => K U V * (spatialGaugeActOp G l g ψ : SpatialSliceConfig G l → ℂ) V) =ᵐ[spatialPrior G l]
        fun V => K U (spatialGauge g V) * (ψ : SpatialSliceConfig G l → ℂ) (spatialGauge g V) := by
      filter_upwards [spatialGaugeActOp_coeFn_ae G l g ψ] with V hV
      rw [hV, hright g U V]
    rw [integral_congr_ae hae]
    have hmp := measurePreserving_spatialGauge l g
    have hK_aem : AEStronglyMeasurable
        (fun V : SpatialSliceConfig G l => K U V * (ψ : SpatialSliceConfig G l → ℂ) V)
        (spatialPrior G l) :=
      ((hK.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ)
    have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hK_aem)
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  simp_rw [hfix]
  simp

/-- **Two-Sided Gauge-Projection Descent for `markedSlabOp`:**
every `Family.O` marked-slab operator descends through BOTH boundary gauge projections
(`P_phys ∘L A = A`, `A ∘L P_phys = A`, and `P_phys ∘L A ∘L P_phys = A`). -/
theorem markedSlabOp_descends_gaugeProj {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil)) :
    (spatialGaugeProj G (C.side N p)).comp (markedSlabOp C N p d v o a m) =
      markedSlabOp C N p d v o a m ∧
    (markedSlabOp C N p d v o a m).comp (spatialGaugeProj G (C.side N p)) =
      markedSlabOp C N p d v o a m ∧
    (spatialGaugeProj G (C.side N p)).comp
      ((markedSlabOp C N p d v o a m).comp (spatialGaugeProj G (C.side N p))) =
      markedSlabOp C N p d v o a m := by
  have hL : (spatialGaugeProj G (C.side N p)).comp (markedSlabOp C N p d v o a m) =
      markedSlabOp C N p d v o a m := by
    unfold markedSlabOp
    refine spatialGaugeProj_comp_integralOp_of_left_inv G (C.side N p) _ _ fun g U V => ?_
    simpa [spatialGauge_one] using
      markedSlabKernel_gaugeInvariant C hC hfit v o hw he g (fun _ => 1) U V
  have hR : (markedSlabOp C N p d v o a m).comp (spatialGaugeProj G (C.side N p)) =
      markedSlabOp C N p d v o a m := by
    unfold markedSlabOp
    refine integralOp_comp_spatialGaugeProj_of_right_inv G (C.side N p) _ _ fun g U V => ?_
    simpa [spatialGauge_one] using
      markedSlabKernel_gaugeInvariant C hC hfit v o hw he (fun _ => 1) g U V
  exact ⟨hL, hR, by rw [hR, hL]⟩

/-- Corollary: two-sided gauge-projection descent for the concrete grade-4 `F_{01}^2`
marked-slab operator `grade4MagCurvSqSlabOp`. -/
theorem grade4MagCurvSqSlabOp_descends_gaugeProj {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p a m : ℕ} (hfit : C.ref 4 ≤ N) (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection 4).stencil)) :
    (spatialGaugeProj G (C.side N p)).comp (grade4MagCurvSqSlabOp C N p o a m) =
      grade4MagCurvSqSlabOp C N p o a m ∧
    (grade4MagCurvSqSlabOp C N p o a m).comp (spatialGaugeProj G (C.side N p)) =
      grade4MagCurvSqSlabOp C N p o a m ∧
    (spatialGaugeProj G (C.side N p)).comp
      ((grade4MagCurvSqSlabOp C N p o a m).comp (spatialGaugeProj G (C.side N p))) =
      grade4MagCurvSqSlabOp C N p o a m :=
  markedSlabOp_descends_gaugeProj C hC hfit (bareMagCurvSqCoeff C N p) o hw he

/-- Pointwise window agreement between `assembleSlab` with boundary gauges + `shiftInteriorGauge`
and full-torus gauge transformation by `boundaryGaugeExt`. -/
private lemma assembleSlab_shiftInteriorGauge_window {G : YM.Gauge} (l : YM.Lattice.Side)
    (a m : ℕ) (hw : SeamDisjointWindow l a m)
    (g_minus g_plus : SpatialSite l → G.El)
    (U_minus U_plus : SpatialSliceConfig G l) (W : SlabInteriorConfig G l m) :
    ∀ e : YM.Lattice.Edge (YM.Lattice.Site l),
      a ≤ (e.1 YM.timeAxis).val ∧ (e.1 YM.timeAxis).val ≤ a + m →
      a ≤ ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m →
      assembleSlab l a m (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus)
          (shiftInteriorGauge g_minus g_plus W) e =
        YM.Lattice.gauge (boundaryGaugeExt a m g_minus g_plus)
          (assembleSlab l a m U_minus U_plus W) e := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
  rintro ⟨x, μ⟩ h1 h2
  dsimp only at h1 h2
  unfold YM.Lattice.gauge assembleSlab
  dsimp only
  by_cases hμ : μ.val < 3
  · rw [dif_pos hμ, dif_pos hμ]
    have hμ_ne : μ ≠ YM.timeAxis := by
      intro h; subst h; simp [YM.timeAxis] at hμ
    have hstep_t : (x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis = x YM.timeAxis := by
      simp [YM.Lattice.step_apply, Ne.symm hμ_ne]
    have hstep_sp : spatialProj (x + (YM.Lattice.step μ : YM.Lattice.Site l)) =
        fun j : YM.SpaceAxis => spatialProj x j + if j = ⟨μ.val, hμ⟩ then 1 else 0 := by
      funext j
      simp only [spatialProj, Pi.add_apply, YM.Lattice.step_apply]
      by_cases hj : j = ⟨μ.val, hμ⟩
      · simp [hj]
      · have hj' : j.castSucc ≠ μ := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hj, hj']
    have hm0 : m ≠ 0 := by have := hw.m_pos; omega
    by_cases hta : (x YM.timeAxis).val = a
    · simp only [hta, ↓reduceIte, hstep_t, boundaryGaugeExt, spatialGauge, hstep_sp]
    · by_cases htb : (x YM.timeAxis).val = a + m
      · have hne : a + m ≠ a := by omega
        simp only [htb, hne, ↓reduceIte, hstep_t, boundaryGaugeExt, spatialGauge, hstep_sp]
      · have hmid : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := by omega
        simp only [hta, htb, hmid, ↓reduceIte, hstep_t, boundaryGaugeExt, shiftInteriorGauge,
          Prod.map, id_eq, one_mul, inv_one, mul_one]
  · rw [dif_neg hμ, dif_neg hμ]
    have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst hμ_t
    have hlt_b : (x YM.timeAxis).val < a + m := by
      by_contra hge
      have htb : (x YM.timeAxis).val = a + m := by omega
      have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      have hv : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
          (a + m + 1) % l.val := by rw [hs, ZMod.val_add, ZMod.val_one l.val, htb]
      have hlt1 : a + m + 1 < l.val ∨ a + m + 1 = l.val := by have := hw.hi_lt; omega
      rcases hlt1 with hlt1 | heq1
      · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
      · rw [heq1, Nat.mod_self] at hv; have := hw.a_pos; omega
    have htm : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := ⟨h1.1, hlt_b⟩
    rw [dif_pos htm, dif_pos htm]
    have hstep_sp : spatialProj (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) =
        spatialProj x := by
      funext j
      have hj : j.castSucc ≠ YM.timeAxis := by
        intro h; have := congrArg Fin.val h; simp [YM.timeAxis] at this; omega
      simp [spatialProj, YM.Lattice.step_apply, hj]
    have hval_next : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
        (x YM.timeAxis).val + 1 := by
      have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      rw [hs, ZMod.val_add, ZMod.val_one l.val, Nat.mod_eq_of_lt (by have := hw.hi_lt; omega)]
    have hiff1 : ((x YM.timeAxis).val - a = 0) ↔ ((x YM.timeAxis).val = a) := by omega
    have hiff2 : ((x YM.timeAxis).val - a + 1 = m) ↔ ((x YM.timeAxis).val + 1 = a + m) := by omega
    have hne_am : (x YM.timeAxis).val ≠ a + m := by omega
    have hne_a1 : (x YM.timeAxis).val + 1 ≠ a := by omega
    dsimp only [shiftInteriorGauge, Prod.map, boundaryGaugeExt]
    rw [hstep_sp, hval_next, if_neg hne_am, if_neg hne_a1]
    by_cases ha0 : (x YM.timeAxis).val = a
    · have ha0' : (x YM.timeAxis).val - a = 0 := hiff1.mpr ha0
      rw [if_pos ha0, if_pos ha0']
      by_cases hb0 : (x YM.timeAxis).val + 1 = a + m
      · have hb0' : (x YM.timeAxis).val - a + 1 = m := hiff2.mpr hb0
        rw [if_pos hb0, if_pos hb0']
      · have hb0' : (x YM.timeAxis).val - a + 1 ≠ m := fun h => hb0 (hiff2.mp h)
        rw [if_neg hb0, if_neg hb0', inv_one]
    · have ha0' : (x YM.timeAxis).val - a ≠ 0 := fun h => ha0 (hiff1.mp h)
      rw [if_neg ha0, if_neg ha0']
      by_cases hb0 : (x YM.timeAxis).val + 1 = a + m
      · have hb0' : (x YM.timeAxis).val - a + 1 = m := hiff2.mpr hb0
        rw [if_pos hb0, if_pos hb0']
      · have hb0' : (x YM.timeAxis).val - a + 1 ≠ m := fun h => hb0 (hiff2.mp h)
        rw [if_neg hb0, if_neg hb0', inv_one]

/-- Boundary gauge invariance of `unmarkedSlabKernel`. -/
theorem unmarkedSlabKernel_gaugeInvariant (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m : ℕ) (hw : SeamDisjointWindow l a m) (β : ℝ)
    (g_minus g_plus : SpatialSite l → G.El)
    (U_minus U_plus : SpatialSliceConfig G l) :
    unmarkedSlabKernel G l a m β (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus) =
      unmarkedSlabKernel G l a m β U_minus U_plus := by
  unfold unmarkedSlabKernel
  have ha_cont : Continuous (fun W : SlabInteriorConfig G l m =>
      assembleSlab l a m (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus) W) :=
    (continuous_assembleSlab l a m).comp
      ((continuous_const (y := spatialGauge g_minus U_minus)).prodMk
        ((continuous_const (y := spatialGauge g_plus U_plus)).prodMk continuous_id))
  have hG_cont : Continuous (fun W : SlabInteriorConfig G l m =>
      slabWeight l a m β
        (assembleSlab l a m (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus) W)) :=
    (continuous_slabWeight l a m β).comp ha_cont
  have hmp := measurePreserving_shiftInteriorGauge (G := G) l m g_minus g_plus
  have hmap := integral_map hmp.aemeasurable
    (by rw [hmp.map_eq]; exact hG_cont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only [slabWeight]
  congr 1; congr 1
  rw [slabEnergy_congr_window l a m hw _ _
    (assembleSlab_shiftInteriorGauge_window l a m hw g_minus g_plus U_minus U_plus W),
    slabEnergy_gauge]

/-- Corollary: two-sided gauge-projection descent for `unmarkedSlabOp`. -/
theorem unmarkedSlabOp_descends_gaugeProj (G : YM.Gauge) (l : YM.Lattice.Side)
    (a m : ℕ) (hw : SeamDisjointWindow l a m) (β : ℝ) :
    (spatialGaugeProj G l).comp (unmarkedSlabOp G l a m β) = unmarkedSlabOp G l a m β ∧
    (unmarkedSlabOp G l a m β).comp (spatialGaugeProj G l) = unmarkedSlabOp G l a m β ∧
    (spatialGaugeProj G l).comp ((unmarkedSlabOp G l a m β).comp (spatialGaugeProj G l)) =
      unmarkedSlabOp G l a m β := by
  have hL : (spatialGaugeProj G l).comp (unmarkedSlabOp G l a m β) = unmarkedSlabOp G l a m β := by
    unfold unmarkedSlabOp
    refine spatialGaugeProj_comp_integralOp_of_left_inv G l _ _ fun g U V => ?_
    unfold unmarkedSlabKernelC
    congr 1
    simpa [spatialGauge_one] using
      unmarkedSlabKernel_gaugeInvariant G l a m hw β g (fun _ => 1) U V
  have hR : (unmarkedSlabOp G l a m β).comp (spatialGaugeProj G l) = unmarkedSlabOp G l a m β := by
    unfold unmarkedSlabOp
    refine integralOp_comp_spatialGaugeProj_of_right_inv G l _ _ fun g U V => ?_
    unfold unmarkedSlabKernelC
    congr 1
    simpa [spatialGauge_one] using
      unmarkedSlabKernel_gaugeInvariant G l a m hw β (fun _ => 1) g U V
  exact ⟨hL, hR, by rw [hR, hL]⟩

end SpatialGaugeProjection

-- ============================================================================
-- Section 3: Width-1 Literal Correspondence with `physTransferKernel` on
--            Native `YM.timeAxis = 3` for `G = NovSUtwo`, `l ≥ 3`
-- ============================================================================

section WidthOneTransferCorrespondence

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace

/-- Abbrev for the 3D spatial torus `T³_l` (definitionally identical to
`WilsonMarkedTransfer.NovSpatialTorus l`, named `slabSpatialTorus` to avoid
environment collisions when `NovemberBridge.lean` imports both modules). -/
abbrev slabSpatialTorus (l : YM.Lattice.Side) : SpatialSlice :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  spatialTorus3D l.val

/-- Canonical equivalence between November's 3D spatial sites (`Fin 3 → ZMod l.val`) and
`(slabSpatialTorus l).Site = Fin l.val × Fin l.val × Fin l.val`. -/
def spatialSiteEquiv (l : YM.Lattice.Side) : SpatialSite l ≃ (slabSpatialTorus l).Site :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  { toFun := fun x =>
      ((ZMod.finEquiv l.val).symm (x 0),
       (ZMod.finEquiv l.val).symm (x 1),
       (ZMod.finEquiv l.val).symm (x 2))
    invFun := fun s i =>
      match i with
      | ⟨0, _⟩ => ZMod.finEquiv l.val s.1
      | ⟨1, _⟩ => ZMod.finEquiv l.val s.2.1
      | ⟨2, _⟩ => ZMod.finEquiv l.val s.2.2
    left_inv := fun x => by
      funext i
      fin_cases i <;> simp
    right_inv := fun ⟨a, b, c⟩ => by
      simp }

/-- Canonical equivalence between November's 3D spatial edges and `(slabSpatialTorus l).Edge`. -/
def spatialEdgeEquiv (l : YM.Lattice.Side) :
    (SpatialSite l × YM.SpaceAxis) ≃ (slabSpatialTorus l).Edge :=
  Equiv.prodCongr (spatialSiteEquiv l) (Equiv.refl _)

/-- `spatialSiteEquiv` intertwines unit shift along axis `i : Fin 3` with `(slabSpatialTorus l).dst`. -/
theorem spatialSiteEquiv_shift (l : YM.Lattice.Side) (x : SpatialSite l) (i : YM.SpaceAxis) :
    spatialSiteEquiv l (fun j => x j + if j = i then 1 else 0) =
      (slabSpatialTorus l).dst (spatialEdgeEquiv l (x, i)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  fin_cases i
  · change ((ZMod.finEquiv l.val).symm (x 0 + 1),
            (ZMod.finEquiv l.val).symm (x 1 + 0),
            (ZMod.finEquiv l.val).symm (x 2 + 0)) =
      ((ZMod.finEquiv l.val).symm (x 0) + 1,
       (ZMod.finEquiv l.val).symm (x 1),
       (ZMod.finEquiv l.val).symm (x 2))
    simp [map_add, map_one]
  · change ((ZMod.finEquiv l.val).symm (x 0 + 0),
            (ZMod.finEquiv l.val).symm (x 1 + 1),
            (ZMod.finEquiv l.val).symm (x 2 + 0)) =
      ((ZMod.finEquiv l.val).symm (x 0),
       (ZMod.finEquiv l.val).symm (x 1) + 1,
       (ZMod.finEquiv l.val).symm (x 2))
    simp [map_add, map_one]
  · change ((ZMod.finEquiv l.val).symm (x 0 + 0),
            (ZMod.finEquiv l.val).symm (x 1 + 0),
            (ZMod.finEquiv l.val).symm (x 2 + 1)) =
      ((ZMod.finEquiv l.val).symm (x 0),
       (ZMod.finEquiv l.val).symm (x 1),
       (ZMod.finEquiv l.val).symm (x 2) + 1)
    simp [map_add, map_one]

/-- Canonical native-axis (`YM.timeAxis = 3`) homeomorphism between November's spatial slice
configuration space and MLX2's `SpatialConfig (slabSpatialTorus l)`. -/
def spatialSliceEquiv (l : YM.Lattice.Side) :
    SpatialSliceConfig NovSUtwo l ≃ₜ SpatialConfig (slabSpatialTorus l) where
  toFun U e := suTwoEquivSU2Mat (U ((spatialEdgeEquiv l).symm e))
  invFun U e := suTwoEquivSU2Mat.symm (U (spatialEdgeEquiv l e))
  left_inv U := by
    funext e
    dsimp only
    rw [Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv U := by
    funext e
    dsimp only
    rw [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro e
    exact suTwoHomeomorphSU2Mat.continuous.comp (continuous_apply ((spatialEdgeEquiv l).symm e))
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro e
    exact suTwoHomeomorphSU2Mat.symm.continuous.comp (continuous_apply (spatialEdgeEquiv l e))

/-- Canonical homeomorphism between November's 3D spatial gauge group and
MLX2's `GaugeGroup (slabSpatialTorus l)`. -/
def spatialGaugeGroupEquiv (l : YM.Lattice.Side) :
    (SpatialSite l → NovSUtwo.El) ≃ₜ GaugeGroup (slabSpatialTorus l) where
  toFun g s := suTwoEquivSU2Mat (g ((spatialSiteEquiv l).symm s))
  invFun g x := suTwoEquivSU2Mat.symm (g (spatialSiteEquiv l x))
  left_inv g := by
    funext x
    dsimp only
    rw [Equiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  right_inv g := by
    funext s
    dsimp only
    rw [Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro s
    exact suTwoHomeomorphSU2Mat.continuous.comp (continuous_apply ((spatialSiteEquiv l).symm s))
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro x
    exact suTwoHomeomorphSU2Mat.symm.continuous.comp (continuous_apply (spatialSiteEquiv l x))

@[simp] theorem spatialSliceEquiv_apply (l : YM.Lattice.Side)
    (U : SpatialSliceConfig NovSUtwo l) (e : (slabSpatialTorus l).Edge) :
    spatialSliceEquiv l U e = suTwoEquivSU2Mat (U ((spatialEdgeEquiv l).symm e)) := rfl

@[simp] theorem spatialSliceEquiv_symm_apply (l : YM.Lattice.Side)
    (U : SpatialConfig (slabSpatialTorus l)) (e : SpatialSite l × YM.SpaceAxis) :
    (spatialSliceEquiv l).symm U e = suTwoEquivSU2Mat.symm (U (spatialEdgeEquiv l e)) := rfl

@[simp] theorem spatialGaugeGroupEquiv_apply (l : YM.Lattice.Side)
    (g : SpatialSite l → NovSUtwo.El) (s : (slabSpatialTorus l).Site) :
    spatialGaugeGroupEquiv l g s = suTwoEquivSU2Mat (g ((spatialSiteEquiv l).symm s)) := rfl

@[simp] theorem spatialGaugeGroupEquiv_symm_apply (l : YM.Lattice.Side)
    (g : GaugeGroup (slabSpatialTorus l)) (x : SpatialSite l) :
    (spatialGaugeGroupEquiv l).symm g x = suTwoEquivSU2Mat.symm (g (spatialSiteEquiv l x)) := rfl

/-- `spatialSliceEquiv l` transports `spatialPrior NovSUtwo l` to `sliceHaar (slabSpatialTorus l)`. -/
theorem measurePreserving_spatialSliceEquiv (l : YM.Lattice.Side) :
    MeasurePreserving (spatialSliceEquiv l)
      (spatialPrior NovSUtwo l) (sliceHaar (slabSpatialTorus l)) := by
  unfold spatialPrior sliceHaar
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => NovSUtwo.El) (spatialEdgeEquiv l))
      (Measure.pi fun _ : SpatialSite l × YM.SpaceAxis => NovSUtwo.probHaar)
      (Measure.pi fun _ : (slabSpatialTorus l).Edge => NovSUtwo.probHaar) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => NovSUtwo.probHaar) (spatialEdgeEquiv l)
  have h2 : MeasurePreserving
      (fun U : (slabSpatialTorus l).Edge → NovSUtwo.El => fun e => suTwoEquivSU2Mat (U e))
      (Measure.pi fun _ : (slabSpatialTorus l).Edge => NovSUtwo.probHaar)
      (Measure.pi fun _ : (slabSpatialTorus l).Edge => su2Haar) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_suTwoEquivSU2Mat)
  have heq : ((fun U : (slabSpatialTorus l).Edge → NovSUtwo.El => fun e => suTwoEquivSU2Mat (U e)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => NovSUtwo.El) (spatialEdgeEquiv l))) =
      ⇑(spatialSliceEquiv l) := by
    funext U e
    simp only [Function.comp_apply, piCongrLeft_const_apply, spatialSliceEquiv_apply]
  rw [← heq]
  exact h2.comp h1

/-- Inverse measure-preservation for `(spatialSliceEquiv l).symm`. -/
theorem measurePreserving_spatialSliceEquiv_symm (l : YM.Lattice.Side) :
    MeasurePreserving (spatialSliceEquiv l).symm
      (sliceHaar (slabSpatialTorus l)) (spatialPrior NovSUtwo l) :=
  (measurePreserving_spatialSliceEquiv l).symm (spatialSliceEquiv l).toMeasurableEquiv

/-- `spatialGaugeGroupEquiv l` transports `spatialGaugeGroupPrior NovSUtwo l` to
`gaugeHaar (slabSpatialTorus l)`. -/
theorem measurePreserving_spatialGaugeGroupEquiv (l : YM.Lattice.Side) :
    MeasurePreserving (spatialGaugeGroupEquiv l)
      (spatialGaugeGroupPrior NovSUtwo l) (gaugeHaar (slabSpatialTorus l)) := by
  unfold spatialGaugeGroupPrior gaugeHaar
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => NovSUtwo.El) (spatialSiteEquiv l))
      (Measure.pi fun _ : SpatialSite l => NovSUtwo.probHaar)
      (Measure.pi fun _ : (slabSpatialTorus l).Site => NovSUtwo.probHaar) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => NovSUtwo.probHaar) (spatialSiteEquiv l)
  have h2 : MeasurePreserving
      (fun g : (slabSpatialTorus l).Site → NovSUtwo.El => fun s => suTwoEquivSU2Mat (g s))
      (Measure.pi fun _ : (slabSpatialTorus l).Site => NovSUtwo.probHaar)
      (Measure.pi fun _ : (slabSpatialTorus l).Site => su2Haar) :=
    measurePreserving_pi _ _ (fun _ => measurePreserving_suTwoEquivSU2Mat)
  have heq : ((fun g : (slabSpatialTorus l).Site → NovSUtwo.El => fun s => suTwoEquivSU2Mat (g s)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => NovSUtwo.El) (spatialSiteEquiv l))) =
      ⇑(spatialGaugeGroupEquiv l) := by
    funext g s
    simp only [Function.comp_apply, piCongrLeft_const_apply, spatialGaugeGroupEquiv_apply]
  rw [← heq]
  exact h2.comp h1

/-- `spatialSliceEquiv` is equivariant for the 3D spatial gauge action. -/
theorem spatialSliceEquiv_spatialGauge (l : YM.Lattice.Side)
    (g : SpatialSite l → NovSUtwo.El) (U : SpatialSliceConfig NovSUtwo l) :
    spatialSliceEquiv l (spatialGauge g U) =
      gaugeAct (slabSpatialTorus l) (spatialGaugeGroupEquiv l g) (spatialSliceEquiv l U) := by
  funext ⟨s, i⟩
  have he_symm : (spatialEdgeEquiv l).symm (s, i) = ((spatialSiteEquiv l).symm s, i) := rfl
  simp only [spatialSliceEquiv_apply, gaugeAct, spatialGaugeGroupEquiv_apply, he_symm,
    spatialGauge, map_mul, map_inv]
  have hsrc : (slabSpatialTorus l).src (s, i) = s := rfl
  have hdst : (spatialSiteEquiv l).symm ((slabSpatialTorus l).dst (s, i)) =
      fun j => (spatialSiteEquiv l).symm s j + if j = i then 1 else 0 := by
    apply (spatialSiteEquiv l).injective
    rw [Equiv.apply_symm_apply, spatialSiteEquiv_shift]
    change (slabSpatialTorus l).dst (s, i) =
      (slabSpatialTorus l).dst ((spatialSiteEquiv l) ((spatialSiteEquiv l).symm s), i)
    rw [Equiv.apply_symm_apply]
  rw [hsrc, hdst]

/-- Helper: 4D site equivalence splitting `YM.Lattice.Site l` into `(SpatialSite l × YM.Lattice.Per l)`. -/
private def siteTimeSplitEquiv (l : YM.Lattice.Side) :
    (SpatialSite l × YM.Lattice.Per l) ≃ YM.Lattice.Site l where
  toFun p := mkSite p.1 p.2
  invFun x := (spatialProj x, x YM.timeAxis)
  left_inv p := by rcases p with ⟨x, t⟩; exact Prod.ext (spatialProj_mkSite x t) (mkSite_timeAxis x t)
  right_inv x := mkSite_spatialProj x

/-- Helper: spatial plaquette directions `(i < j < 3)` indexed by `Fin 3`
matching `spatialTorus3D`: `0 ↦ (0,1)`, `1 ↦ (1,2)`, `2 ↦ (0,2)`. -/
private def spatialDirOfFin3 (d : Fin 3) : {p : YM.Axis × YM.Axis // p.1 < p.2} :=
  match d with
  | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨1, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 2), by decide⟩

/-- Helper: temporal plaquette directions `(i, 3)` indexed by `Fin 3`. -/
private def temporalDirOfFin3 (i : Fin 3) : {p : YM.Axis × YM.Axis // p.1 < p.2} :=
  ⟨(i.castSucc, YM.timeAxis), by fin_cases i <;> decide⟩

/-- Equivalence decomposing the 6 oriented 4D plaquette directions into `3` spatial + `3` temporal. -/
private def dirSplitEquiv : Fin 3 ⊕ Fin 3 ≃ {p : YM.Axis × YM.Axis // p.1 < p.2} where
  toFun s := match s with
    | Sum.inl d => spatialDirOfFin3 d
    | Sum.inr i => temporalDirOfFin3 i
  invFun dir :=
    match dir.val with
    | (⟨0, _⟩, ⟨1, _⟩) => Sum.inl 0
    | (⟨1, _⟩, ⟨2, _⟩) => Sum.inl 1
    | (⟨0, _⟩, ⟨2, _⟩) => Sum.inl 2
    | (⟨0, _⟩, ⟨3, _⟩) => Sum.inr 0
    | (⟨1, _⟩, ⟨3, _⟩) => Sum.inr 1
    | (⟨2, _⟩, ⟨3, _⟩) => Sum.inr 2
    | _ => Sum.inl 0
  left_inv s := by
    rcases s with d | i
    · fin_cases d <;> rfl
    · fin_cases i <;> rfl
  right_inv dir := by
    rcases dir with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Helper: evaluating `mkSite x t + step i.castSucc` shifts only the spatial site `x`. -/
private lemma mkSite_add_step_space {l : YM.Lattice.Side} (x : SpatialSite l)
    (t : YM.Lattice.Per l) (i : YM.SpaceAxis) :
    mkSite x t + (YM.Lattice.step i.castSucc : YM.Lattice.Site l) =
      mkSite (fun j => x j + if j = i then 1 else 0) t := by
  funext μ
  by_cases hμ : μ.val < 3
  · have hμ' : μ = (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc := Fin.ext rfl
    rw [Pi.add_apply, hμ', mkSite_castSucc, mkSite_castSucc]
    by_cases hij : (⟨μ.val, hμ⟩ : YM.SpaceAxis) = i
    · rw [hij, YM.Lattice.step_apply, if_pos rfl, if_pos rfl]
    · have hij' : (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc ≠ i.castSucc :=
        fun h => hij (Fin.castSucc_injective 3 h)
      rw [YM.Lattice.step_apply, if_neg hij', if_neg hij, add_zero]
  · have h3 : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; change μ.val = 3; omega)
    subst h3
    have hne : YM.timeAxis ≠ i.castSucc := by
      intro h
      have hv : YM.timeAxis.val = i.castSucc.val := congrArg Fin.val h
      have h3v : YM.timeAxis.val = 3 := rfl
      have hiv : i.castSucc.val = i.val := rfl
      have := i.isLt
      omega
    simp [Pi.add_apply, YM.Lattice.step_apply, hne]

/-- Helper: evaluating `mkSite x t + step YM.timeAxis` shifts only the time coordinate `t`. -/
private lemma mkSite_add_step_time {l : YM.Lattice.Side} (x : SpatialSite l)
    (t : YM.Lattice.Per l) :
    mkSite x t + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l) = mkSite x (t + 1) := by
  funext μ
  by_cases hμ : μ.val < 3
  · have hμ' : μ = (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc := Fin.ext rfl
    have hne : (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc ≠ YM.timeAxis := by
      intro h
      have hv : (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc.val = YM.timeAxis.val := congrArg Fin.val h
      have h3v : YM.timeAxis.val = 3 := rfl
      change μ.val = YM.timeAxis.val at hv
      omega
    rw [Pi.add_apply, hμ', mkSite_castSucc, mkSite_castSucc, YM.Lattice.step_apply,
      if_neg hne, add_zero]
  · have h3 : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; change μ.val = 3; omega)
    subst h3
    simp [Pi.add_apply, YM.Lattice.step_apply]

/-- Helper: spatial plaquette `halfReTr` at a constant-time slice `t` where `V` restricts to `U_slice`
equals `halfReTr (plaqHolonomy (slabSpatialTorus l) (spatialSliceEquiv l U_slice) (spatialSiteEquiv l x, d))`. -/
private lemma halfReTr_spatialFace_eq_plaqHolonomy (l : YM.Lattice.Side)
    (V : YM.Wilson.Config NovSUtwo l) (t : YM.Lattice.Per l)
    (U_slice : SpatialSliceConfig NovSUtwo l)
    (hV : ∀ (y : SpatialSite l) (i : YM.SpaceAxis), V (mkSite y t, i.castSucc) = U_slice (y, i))
    (x : SpatialSite l) (d : Fin 3) :
    halfReTr (suTwoEquivSU2Mat (YM.Lattice.faceValue V (mkSite x t, spatialDirOfFin3 d))) =
      halfReTr (plaqHolonomy (slabSpatialTorus l) (spatialSliceEquiv l U_slice)
        (spatialSiteEquiv l x, d)) := by
  have hfv : ∀ (i j : YM.SpaceAxis) (hij : (i.castSucc, j.castSucc).1 < (i.castSucc, j.castSucc).2),
      YM.Lattice.faceValue V (mkSite x t, ⟨(i.castSucc, j.castSucc), hij⟩) =
        U_slice (x, i) *
          (U_slice (fun k => x k + if k = i then 1 else 0, j) *
            ((U_slice (fun k => x k + if k = j then 1 else 0, i))⁻¹ * (U_slice (x, j))⁻¹)) := by
    intro i j hij
    simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
      YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
      YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
    have h1 : mkSite x t + (YM.Lattice.step i.castSucc : YM.Lattice.Site l) +
        (YM.Lattice.step j.castSucc : YM.Lattice.Site l) -
        (YM.Lattice.step i.castSucc : YM.Lattice.Site l) =
        mkSite x t + (YM.Lattice.step j.castSucc : YM.Lattice.Site l) := by abel
    have h2 : mkSite x t + (YM.Lattice.step i.castSucc : YM.Lattice.Site l) +
        (YM.Lattice.step j.castSucc : YM.Lattice.Site l) +
        -(YM.Lattice.step i.castSucc : YM.Lattice.Site l) -
        (YM.Lattice.step j.castSucc : YM.Lattice.Site l) = mkSite x t := by abel
    rw [h1, h2, mkSite_add_step_space, mkSite_add_step_space, hV, hV, hV, hV]
  have hEdge (y : SpatialSite l) (i : YM.SpaceAxis) :
      spatialSliceEquiv l U_slice (spatialSiteEquiv l y, i) = suTwoEquivSU2Mat (U_slice (y, i)) := by
    rw [spatialSliceEquiv_apply]
    congr 1; congr 1
    exact (spatialEdgeEquiv l).symm_apply_apply (y, i)
  have hShift (i : YM.SpaceAxis) :
      spatialSiteEquiv l (fun k => x k + if k = i then 1 else 0) =
        (slabSpatialTorus l).dst (spatialSiteEquiv l x, i) :=
    spatialSiteEquiv_shift l x i
  fin_cases d
  · -- d = 0: (0, 1)
    change halfReTr (suTwoEquivSU2Mat (YM.Lattice.faceValue V
      (mkSite x t, ⟨((0 : YM.SpaceAxis).castSucc, (1 : YM.SpaceAxis).castSucc), by decide⟩))) = _
    rw [hfv 0 1 (by decide)]
    simp only [map_mul, map_inv, plaqHolonomy, ← hEdge, hShift]
    congr 1
    dsimp only [slabSpatialTorus, spatialTorus3D]
    rw [mul_assoc, mul_assoc]; rfl
  · -- d = 1: (1, 2)
    change halfReTr (suTwoEquivSU2Mat (YM.Lattice.faceValue V
      (mkSite x t, ⟨((1 : YM.SpaceAxis).castSucc, (2 : YM.SpaceAxis).castSucc), by decide⟩))) = _
    rw [hfv 1 2 (by decide)]
    simp only [map_mul, map_inv, plaqHolonomy, ← hEdge, hShift]
    congr 1
    dsimp only [slabSpatialTorus, spatialTorus3D]
    rw [mul_assoc, mul_assoc]; rfl
  · -- d = 2: (0, 2) vs (2, 0) in `spatialTorus3D` (inverses of each other; `halfReTr_inv`!)
    change halfReTr (suTwoEquivSU2Mat (YM.Lattice.faceValue V
      (mkSite x t, ⟨((0 : YM.SpaceAxis).castSucc, (2 : YM.SpaceAxis).castSucc), by decide⟩))) = _
    rw [hfv 0 2 (by decide), ← halfReTr_inv]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, plaqHolonomy, ← hEdge, hShift]
    congr 1

/-- **Exact Width-1 Slab Weight Identity on `NovSUtwo` (`l ≥ 3`, `SeamDisjointWindow l a 1`):**
the width-1 native slab Boltzmann weight equals `exp(-6 l³ β)` times `wilsonTransferKernel`
with the temporal links `W.2 0` acting as a right-boundary gauge transformation on `U_plus`. -/
theorem slabWeight_widthOne_eq_wilsonTransferKernel
    (l : YM.Lattice.Side) (_hl : 3 ≤ l.val) (a : ℕ) (hw : SeamDisjointWindow l a 1)
    (β : ℝ) (U_minus U_plus : SpatialSliceConfig NovSUtwo l)
    (W : SlabInteriorConfig NovSUtwo l 1) :
    slabWeight l a 1 β (assembleSlab l a 1 U_minus U_plus W) =
      Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) *
        wilsonTransferKernel (slabSpatialTorus l) β
          (spatialSliceEquiv l U_minus)
          (gaugeAct (slabSpatialTorus l) (spatialGaugeGroupEquiv l (W.2 0))
            (spatialSliceEquiv l U_plus)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  set V := assembleSlab l a 1 U_minus U_plus W
  set S := slabSpatialTorus l
  set U_m := spatialSliceEquiv l U_minus
  set U_p := spatialSliceEquiv l U_plus
  set g := spatialGaugeGroupEquiv l (W.2 0)
  set ta : YM.Lattice.Per l := (a : YM.Lattice.Per l)
  set ta1 : YM.Lattice.Per l := ((a + 1 : ℕ) : YM.Lattice.Per l)
  have hta_val : ta.val = a := ZMod.val_natCast_of_lt (by have := hw.hi_lt; omega)
  have hta1_val : ta1.val = a + 1 := ZMod.val_natCast_of_lt (by have := hw.hi_lt; omega)
  have hta_ne : ta ≠ ta1 := by
    intro h
    have := congrArg ZMod.val h
    rw [hta_val, hta1_val] at this
    omega
  have hta_succ : ta + 1 = ta1 := by simp [ta, ta1]
  have hcard_sp : (Fintype.card (SpatialSite l) : ℝ) = (l.val : ℝ) ^ 3 := by
    simp [SpatialSite, YM.SpaceAxis, YM.Lattice.Per, ZMod.card]
  -- Evaluate `slabEnergy l a 1 V` by decomposing faces into `(s, t)` and `spatial ⊕ temporal`.
  have henergy : slabEnergy l a 1 V =
      6 * (l.val : ℝ) ^ 3 -
        (1 / 2) * spatialWilsonAction S U_m -
        (1 / 2) * spatialWilsonAction S (gaugeAct S g U_p) -
        interSliceKinetic S U_m (gaugeAct S g U_p) := by
    unfold slabEnergy
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (siteTimeSplitEquiv l)]
    rw [Fintype.sum_prod_type]
    have hsplit_dir : ∀ x : SpatialSite l, ∀ t : YM.Lattice.Per l,
        (∑ d : {p : YM.Axis × YM.Axis // p.1 < p.2},
          slabPlaqWeight l a 1 (mkSite x t, d) * NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, d))) =
        (∑ d : Fin 3,
          slabPlaqWeight l a 1 (mkSite x t, spatialDirOfFin3 d) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, spatialDirOfFin3 d))) +
        (∑ i : Fin 3,
          slabPlaqWeight l a 1 (mkSite x t, temporalDirOfFin3 i) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, temporalDirOfFin3 i))) := by
      intro x t
      rw [← Equiv.sum_comp dirSplitEquiv, Fintype.sum_sum_type]
      rfl
    have hsite_eval : ∀ (x : SpatialSite l) (t : YM.Lattice.Per l),
        siteTimeSplitEquiv l (x, t) = mkSite x t := fun _ _ => rfl
    simp_rw [hsite_eval, hsplit_dir, Finset.sum_add_distrib]
    -- Part 1: Spatial plaquettes sum (only `t = ta` and `t = ta1` contribute, each with weight 1/2).
    have hsp_sum :
        (∑ x : SpatialSite l, ∑ t : YM.Lattice.Per l, ∑ d : Fin 3,
          slabPlaqWeight l a 1 (mkSite x t, spatialDirOfFin3 d) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, spatialDirOfFin3 d))) =
        (1 / 2) * (3 * (l.val : ℝ) ^ 3 - spatialWilsonAction S U_m) +
        (1 / 2) * (3 * (l.val : ℝ) ^ 3 - spatialWilsonAction S U_p) := by
      have hsp_t : ∀ x : SpatialSite l,
          (∑ t : YM.Lattice.Per l, ∑ d : Fin 3,
            slabPlaqWeight l a 1 (mkSite x t, spatialDirOfFin3 d) *
              NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, spatialDirOfFin3 d))) =
          (∑ d : Fin 3, (1 / 2 : ℝ) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x ta, spatialDirOfFin3 d))) +
          (∑ d : Fin 3, (1 / 2 : ℝ) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x ta1, spatialDirOfFin3 d))) := by
        intro x
        rw [Finset.sum_eq_add ta ta1 hta_ne]
        · congr 1
          · refine Finset.sum_congr rfl fun d _ => ?_
            have hne3 : (spatialDirOfFin3 d).val.2 ≠ YM.timeAxis := by fin_cases d <;> decide
            simp [slabPlaqWeight, hne3, hta_val]
          · refine Finset.sum_congr rfl fun d _ => ?_
            have hne3 : (spatialDirOfFin3 d).val.2 ≠ YM.timeAxis := by fin_cases d <;> decide
            simp [slabPlaqWeight, hne3, hta1_val]
        · intro t _ ⟨ht1, ht2⟩
          refine Finset.sum_eq_zero fun d _ => ?_
          have hne3 : (spatialDirOfFin3 d).val.2 ≠ YM.timeAxis := by fin_cases d <;> decide
          have hv1 : t.val ≠ a := fun h => ht1 (by rw [← ZMod.natCast_zmod_val t, h])
          have hv2 : t.val ≠ a + 1 := fun h => ht2 (by rw [← ZMod.natCast_zmod_val t, h])
          simp [slabPlaqWeight, hne3, hv1, hv2]
        · intro h; exact absurd (Finset.mem_univ ta) h
        · intro h; exact absurd (Finset.mem_univ ta1) h
      simp_rw [hsp_t, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hVa : ∀ (y : SpatialSite l) (i : YM.SpaceAxis),
          V (mkSite y ta, i.castSucc) = U_minus (y, i) := by
        intro y i
        simp [V, assembleSlab, hta_val]
      have hVa1 : ∀ (y : SpatialSite l) (i : YM.SpaceAxis),
          V (mkSite y ta1, i.castSucc) = U_plus (y, i) := by
        intro y i
        simp [V, assembleSlab, hta1_val]
      have hhalf_a :
          (∑ x : SpatialSite l, ∑ d : Fin 3,
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x ta, spatialDirOfFin3 d))) =
          3 * (l.val : ℝ) ^ 3 - spatialWilsonAction S U_m := by
        simp_rw [price_eq_one_sub_halfReTr, halfReTr_spatialFace_eq_plaqHolonomy l V ta U_minus hVa,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fin]
        rw [hcard_sp]
        congr 1
        · ring
        · unfold spatialWilsonAction
          change (∑ x : SpatialSite l, ∑ d : Fin 3,
              halfReTr (plaqHolonomy S U_m (spatialSiteEquiv l x, d))) =
            ∑ p : (slabSpatialTorus l).Site × Fin 3, halfReTr (plaqHolonomy S U_m p)
          rw [Fintype.sum_prod_type]
          exact Equiv.sum_comp (spatialSiteEquiv l)
            (fun s => ∑ d : Fin 3, halfReTr (plaqHolonomy S U_m (s, d)))
      have hhalf_a1 :
          (∑ x : SpatialSite l, ∑ d : Fin 3,
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x ta1, spatialDirOfFin3 d))) =
          3 * (l.val : ℝ) ^ 3 - spatialWilsonAction S U_p := by
        simp_rw [price_eq_one_sub_halfReTr, halfReTr_spatialFace_eq_plaqHolonomy l V ta1 U_plus hVa1,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fin]
        rw [hcard_sp]
        congr 1
        · ring
        · unfold spatialWilsonAction
          change (∑ x : SpatialSite l, ∑ d : Fin 3,
              halfReTr (plaqHolonomy S U_p (spatialSiteEquiv l x, d))) =
            ∑ p : (slabSpatialTorus l).Site × Fin 3, halfReTr (plaqHolonomy S U_p p)
          rw [Fintype.sum_prod_type]
          exact Equiv.sum_comp (spatialSiteEquiv l)
            (fun s => ∑ d : Fin 3, halfReTr (plaqHolonomy S U_p (s, d)))
      rw [hhalf_a, hhalf_a1]
    -- Part 2: Temporal plaquettes sum (only `t = ta` contributes, with weight 1).
    have htm_sum :
        (∑ x : SpatialSite l, ∑ t : YM.Lattice.Per l, ∑ i : Fin 3,
          slabPlaqWeight l a 1 (mkSite x t, temporalDirOfFin3 i) *
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, temporalDirOfFin3 i))) =
        3 * (l.val : ℝ) ^ 3 - interSliceKinetic S U_m (gaugeAct S g U_p) := by
      have htm_t : ∀ x : SpatialSite l,
          (∑ t : YM.Lattice.Per l, ∑ i : Fin 3,
            slabPlaqWeight l a 1 (mkSite x t, temporalDirOfFin3 i) *
              NovSUtwo.price (YM.Lattice.faceValue V (mkSite x t, temporalDirOfFin3 i))) =
          ∑ i : Fin 3,
            NovSUtwo.price (YM.Lattice.faceValue V (mkSite x ta, temporalDirOfFin3 i)) := by
        intro x
        rw [Finset.sum_eq_single ta]
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [slabPlaqWeight, temporalDirOfFin3]
          simp [hta_val]
        · intro t _ hne
          refine Finset.sum_eq_zero fun i _ => ?_
          have hv : t.val ≠ a := fun h => hne (by rw [← ZMod.natCast_zmod_val t, h])
          dsimp only [slabPlaqWeight, temporalDirOfFin3]
          rw [if_pos rfl, if_neg (by rw [mkSite_timeAxis]; omega), zero_mul]
        · intro h; exact absurd (Finset.mem_univ ta) h
      simp_rw [htm_t, price_eq_one_sub_halfReTr]
      have hfv_tm : ∀ (x : SpatialSite l) (i : Fin 3),
          suTwoEquivSU2Mat (YM.Lattice.faceValue V (mkSite x ta, temporalDirOfFin3 i)) =
            U_m (spatialSiteEquiv l x, i) * (gaugeAct S g U_p (spatialSiteEquiv l x, i))⁻¹ := by
        intro x i
        have hfv4 : YM.Lattice.faceValue V (mkSite x ta, temporalDirOfFin3 i) =
            V (mkSite x ta, i.castSucc) *
              (V (mkSite x ta + (YM.Lattice.step i.castSucc : YM.Lattice.Site l), YM.timeAxis) *
                ((V (mkSite x ta + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l), i.castSucc))⁻¹ *
                  (V (mkSite x ta, YM.timeAxis))⁻¹)) := by
          simp only [temporalDirOfFin3, YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
            YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
            YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
          congr 4 <;> abel_nf
        rw [hfv4, mkSite_add_step_space, mkSite_add_step_time, hta_succ]
        have h1 : V (mkSite x ta, i.castSucc) = U_minus (x, i) := by
          simp [V, assembleSlab, hta_val]
        have h2 : V (mkSite (fun j => x j + if j = i then 1 else 0) ta, YM.timeAxis) =
            W.2 0 (fun j => x j + if j = i then 1 else 0) := by
          dsimp only [V, assembleSlab]
          rw [dif_neg (by decide)]
          have htm_cond : a ≤ (mkSite (fun j => x j + if j = i then 1 else 0) ta YM.timeAxis).val ∧
              (mkSite (fun j => x j + if j = i then 1 else 0) ta YM.timeAxis).val < a + 1 := by
            rw [mkSite_timeAxis, hta_val]; omega
          rw [dif_pos htm_cond, spatialProj_mkSite]
          exact congrFun (congrArg W.2 (Fin.ext (by dsimp; rw [mkSite_timeAxis, hta_val]; omega))) _
        have h3 : V (mkSite x ta1, i.castSucc) = U_plus (x, i) := by
          simp [V, assembleSlab, hta1_val]
        have h4 : V (mkSite x ta, YM.timeAxis) = W.2 0 x := by
          dsimp only [V, assembleSlab]
          rw [dif_neg (by decide)]
          have htm_cond : a ≤ (mkSite x ta YM.timeAxis).val ∧ (mkSite x ta YM.timeAxis).val < a + 1 := by
            rw [mkSite_timeAxis, hta_val]; omega
          rw [dif_pos htm_cond, spatialProj_mkSite]
          exact congrFun (congrArg W.2 (Fin.ext (by dsimp; rw [mkSite_timeAxis, hta_val]; omega))) _
        rw [h1, h2, h3, h4]
        have he_symm : (spatialEdgeEquiv l).symm (spatialSiteEquiv l x, i) = (x, i) :=
          (spatialEdgeEquiv l).symm_apply_apply (x, i)
        simp only [map_mul, map_inv, gaugeAct, U_m, U_p, g, spatialSliceEquiv_apply,
          spatialGaugeGroupEquiv_apply, he_symm]
        have hsrc : S.src (spatialSiteEquiv l x, i) = spatialSiteEquiv l x := rfl
        have hdst : (spatialSiteEquiv l).symm (S.dst (spatialSiteEquiv l x, i)) =
            fun j => x j + if j = i then 1 else 0 := by
          apply (spatialSiteEquiv l).injective
          rw [Equiv.apply_symm_apply, spatialSiteEquiv_shift]
          rfl
        rw [hsrc, Equiv.symm_apply_apply, hdst, mul_inv_rev, mul_inv_rev, inv_inv]
      simp_rw [hfv_tm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Fintype.card_fin]
      rw [hcard_sp]
      congr 1
      · ring
      · unfold interSliceKinetic
        change (∑ x : SpatialSite l, ∑ i : Fin 3,
            halfReTr (U_m (spatialSiteEquiv l x, i) * (gaugeAct S g U_p (spatialSiteEquiv l x, i))⁻¹)) =
          ∑ e : (slabSpatialTorus l).Site × Fin 3,
            halfReTr (U_m e * (gaugeAct S g U_p e)⁻¹)
        rw [Fintype.sum_prod_type]
        exact Equiv.sum_comp (spatialSiteEquiv l)
          (fun s => ∑ i : Fin 3, halfReTr (U_m (s, i) * (gaugeAct S g U_p (s, i))⁻¹))
    rw [hsp_sum, htm_sum, spatialWilsonAction_gauge_invariant S g U_p]
    ring
  unfold slabWeight wilsonTransferKernel
  rw [henergy]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Helper: extracting the single temporal link layer `W ↦ spatialGaugeGroupEquiv l (W.2 0)`
from `SlabInteriorConfig NovSUtwo l 1` is measure-preserving onto `gaugeHaar (slabSpatialTorus l)`. -/
private theorem measurePreserving_widthOne_temporal (l : YM.Lattice.Side) :
    MeasurePreserving
      (fun W : SlabInteriorConfig NovSUtwo l 1 => spatialGaugeGroupEquiv l (W.2 0))
      (slabInteriorPrior NovSUtwo l 1)
      (gaugeHaar (slabSpatialTorus l)) := by
  unfold slabInteriorPrior
  have h1 : MeasurePreserving
      (Prod.snd : (Fin 0 → SpatialSliceConfig NovSUtwo l) ×
        (Fin 1 → SpatialSite l → NovSUtwo.El) →
        (Fin 1 → SpatialSite l → NovSUtwo.El))
      ((Measure.pi fun _ : Fin 0 => spatialPrior NovSUtwo l).prod
        (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : SpatialSite l => NovSUtwo.probHaar))
      (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : SpatialSite l => NovSUtwo.probHaar) :=
    MeasureTheory.measurePreserving_snd
  have h2 : MeasurePreserving
      (fun f : Fin 1 → SpatialSite l → NovSUtwo.El => f 0)
      (Measure.pi fun _ : Fin 1 => Measure.pi fun _ : SpatialSite l => NovSUtwo.probHaar)
      (spatialGaugeGroupPrior NovSUtwo l) :=
    MeasureTheory.measurePreserving_funUnique (α := Fin 1) (spatialGaugeGroupPrior NovSUtwo l)
  have h3 := measurePreserving_spatialGaugeGroupEquiv l
  exact h3.comp (h2.comp h1)

/-- **Width-1 Literal Correspondence with `physTransferKernel` on Native `YM.timeAxis = 3`:**
integrating out the single interior temporal layer reproduces `exp(-6 l³ β) * physTransferKernel`
verbatim on `NovSUtwo` for every `l ≥ 3` and seam-disjoint width-1 window `[a, a + 1]`. -/
theorem unmarkedSlabKernel_widthOne_eq_physTransferKernel
    (l : YM.Lattice.Side) (hl : 3 ≤ l.val) (a : ℕ) (hw : SeamDisjointWindow l a 1)
    (β : ℝ) (U_minus U_plus : SpatialSliceConfig NovSUtwo l) :
    unmarkedSlabKernel NovSUtwo l a 1 β U_minus U_plus =
      Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) *
        physTransferKernel (slabSpatialTorus l) β
          (spatialSliceEquiv l U_minus, spatialSliceEquiv l U_plus) := by
  unfold unmarkedSlabKernel physTransferKernel
  have hrew : (fun W : SlabInteriorConfig NovSUtwo l 1 =>
      slabWeight l a 1 β (assembleSlab l a 1 U_minus U_plus W)) =
      fun W => Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) *
        wilsonTransferKernel (slabSpatialTorus l) β (spatialSliceEquiv l U_minus)
          (gaugeAct (slabSpatialTorus l) (spatialGaugeGroupEquiv l (W.2 0))
            (spatialSliceEquiv l U_plus)) := by
    funext W
    exact slabWeight_widthOne_eq_wilsonTransferKernel l hl a hw β U_minus U_plus W
  rw [hrew, integral_const_mul]
  congr 1
  have hmp := measurePreserving_widthOne_temporal l
  have hmeas : Measurable (fun g : GaugeGroup (slabSpatialTorus l) =>
      wilsonTransferKernel (slabSpatialTorus l) β (spatialSliceEquiv l U_minus)
        (gaugeAct (slabSpatialTorus l) g (spatialSliceEquiv l U_plus))) :=
    (measurable_wilsonTransferKernel_right (slabSpatialTorus l) β
      (spatialSliceEquiv l U_minus)).comp
      (measurable_gaugeAct_left (slabSpatialTorus l) (spatialSliceEquiv l U_plus))
  have hmap := integral_map hmp.aemeasurable
    (by rw [hmp.map_eq]; exact hmeas.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

end WidthOneTransferCorrespondence

-- ============================================================================
-- Section 4: Explicit Real-to-Complex Coercion & Exact Operator Identification
-- ============================================================================

section ComplexificationAndOperatorBridge

open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace

private instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Real-part continuous `ℝ`-linear map `Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
def lpReCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.reCLM.compLpL 2 μ

/-- Imaginary-part continuous `ℝ`-linear map `Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ`. -/
def lpImCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  Complex.imCLM.compLpL 2 μ

/-- Real-to-complex embedding `Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ`. -/
def lpOfRealCLM {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  Complex.ofRealCLM.compLpL 2 μ

private lemma lpReCLM_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Lp ℂ 2 μ) :
    (lpReCLM μ ψ : Ω → ℝ) =ᵐ[μ] fun x => ((ψ : Ω → ℂ) x).re :=
  Complex.reCLM.coeFn_compLpL ψ

private lemma lpImCLM_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ψ : Lp ℂ 2 μ) :
    (lpImCLM μ ψ : Ω → ℝ) =ᵐ[μ] fun x => ((ψ : Ω → ℂ) x).im :=
  Complex.imCLM.coeFn_compLpL ψ

private lemma lpOfRealCLM_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Lp ℝ 2 μ) :
    (lpOfRealCLM μ f : Ω → ℂ) =ᵐ[μ] fun x => ((f : Ω → ℝ) x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

private lemma lpRe_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    lpReCLM μ (lpOfRealCLM μ f) = f := by
  apply Lp.ext
  filter_upwards [lpReCLM_coeFn_ae μ (lpOfRealCLM μ f), lpOfRealCLM_coeFn_ae μ f] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

private lemma lpIm_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    lpImCLM μ (lpOfRealCLM μ f) = 0 := by
  apply Lp.ext
  filter_upwards [lpImCLM_coeFn_ae μ (lpOfRealCLM μ f), lpOfRealCLM_coeFn_ae μ f,
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h0
  rw [h1, h2, h0, Complex.ofReal_im, Pi.zero_apply]

private lemma lpRe_I_smul_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    lpReCLM μ (Complex.I • lpOfRealCLM μ f) = 0 := by
  apply Lp.ext
  filter_upwards [lpReCLM_coeFn_ae μ (Complex.I • lpOfRealCLM μ f),
    Lp.coeFn_smul Complex.I (lpOfRealCLM μ f), lpOfRealCLM_coeFn_ae μ f,
    Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3 h0
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h0, Pi.zero_apply]
  simp

private lemma lpIm_I_smul_ofReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    lpImCLM μ (Complex.I • lpOfRealCLM μ f) = f := by
  apply Lp.ext
  filter_upwards [lpImCLM_coeFn_ae μ (Complex.I • lpOfRealCLM μ f),
    Lp.coeFn_smul Complex.I (lpOfRealCLM μ f), lpOfRealCLM_coeFn_ae μ f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  simp

private lemma lp_re_add_I_im {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : Lp ℂ 2 μ) :
    lpOfRealCLM μ (lpReCLM μ ψ) + Complex.I • lpOfRealCLM μ (lpImCLM μ ψ) = ψ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (lpOfRealCLM μ (lpReCLM μ ψ)) (Complex.I • lpOfRealCLM μ (lpImCLM μ ψ)),
    Lp.coeFn_smul Complex.I (lpOfRealCLM μ (lpImCLM μ ψ)),
    lpOfRealCLM_coeFn_ae μ (lpReCLM μ ψ), lpOfRealCLM_coeFn_ae μ (lpImCLM μ ψ),
    lpReCLM_coeFn_ae μ ψ, lpImCLM_coeFn_ae μ ψ] with x hadd hsmul hr hi hre him
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hr, hi, hre, him, mul_comm]
  exact Complex.re_add_im _

private lemma lpRe_smul_complex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ℂ) (ψ : Lp ℂ 2 μ) :
    lpReCLM μ (c • ψ) = c.re • lpReCLM μ ψ - c.im • lpImCLM μ ψ := by
  apply Lp.ext
  filter_upwards [lpReCLM_coeFn_ae μ (c • ψ), Lp.coeFn_smul c ψ,
    Lp.coeFn_sub (c.re • lpReCLM μ ψ) (c.im • lpImCLM μ ψ),
    Lp.coeFn_smul c.re (lpReCLM μ ψ), Lp.coeFn_smul c.im (lpImCLM μ ψ),
    lpReCLM_coeFn_ae μ ψ, lpImCLM_coeFn_ae μ ψ] with x h1 h2 hsub hs1 hs2 hre him
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, hsub, Pi.sub_apply,
    hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hre, him]

private lemma lpIm_smul_complex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ℂ) (ψ : Lp ℂ 2 μ) :
    lpImCLM μ (c • ψ) = c.im • lpReCLM μ ψ + c.re • lpImCLM μ ψ := by
  apply Lp.ext
  filter_upwards [lpImCLM_coeFn_ae μ (c • ψ), Lp.coeFn_smul c ψ,
    Lp.coeFn_add (c.im • lpReCLM μ ψ) (c.re • lpImCLM μ ψ),
    Lp.coeFn_smul c.im (lpReCLM μ ψ), Lp.coeFn_smul c.re (lpImCLM μ ψ),
    lpReCLM_coeFn_ae μ ψ, lpImCLM_coeFn_ae μ ψ] with x h1 h2 hadd hs1 hs2 hre him
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, hadd, Pi.add_apply,
    hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hre, him]
  ring

/-- Isometric `ℝ`-linear pullback `Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →ₗᵢ[ℝ] Lp ℝ 2 (spatialPrior NovSUtwo l)`. -/
def slicePullbackR (l : YM.Lattice.Side) :
    Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →ₗᵢ[ℝ] Lp ℝ 2 (spatialPrior NovSUtwo l) :=
  Lp.compMeasurePreservingₗᵢ ℝ (spatialSliceEquiv l) (measurePreserving_spatialSliceEquiv l)

/-- Isometric `ℝ`-linear pushforward `Lp ℝ 2 (spatialPrior NovSUtwo l) →ₗᵢ[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l))`. -/
def slicePushforwardR (l : YM.Lattice.Side) :
    Lp ℝ 2 (spatialPrior NovSUtwo l) →ₗᵢ[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (spatialSliceEquiv l).symm (measurePreserving_spatialSliceEquiv_symm l)

private lemma slicePullbackR_coeFn_ae (l : YM.Lattice.Side)
    (f : Lp ℝ 2 (sliceHaar (slabSpatialTorus l))) :
    (slicePullbackR l f : SpatialSliceConfig NovSUtwo l → ℝ) =ᵐ[spatialPrior NovSUtwo l]
      fun U => (f : SpatialConfig (slabSpatialTorus l) → ℝ) (spatialSliceEquiv l U) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialSliceEquiv l)

private lemma slicePushforwardR_coeFn_ae (l : YM.Lattice.Side)
    (f : Lp ℝ 2 (spatialPrior NovSUtwo l)) :
    (slicePushforwardR l f : SpatialConfig (slabSpatialTorus l) → ℝ) =ᵐ[sliceHaar (slabSpatialTorus l)]
      fun U => (f : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm U) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialSliceEquiv_symm l)

private lemma slicePushforwardR_pullbackR (l : YM.Lattice.Side)
    (f : Lp ℝ 2 (sliceHaar (slabSpatialTorus l))) :
    slicePushforwardR l (slicePullbackR l f) = f := by
  apply Lp.ext
  have h1 := slicePushforwardR_coeFn_ae l (slicePullbackR l f)
  have h2 := (measurePreserving_spatialSliceEquiv_symm l).quasiMeasurePreserving.ae_eq_comp
    (slicePullbackR_coeFn_ae l f)
  filter_upwards [h1, h2] with U hu1 hu2
  dsimp only [Function.comp_apply] at hu2
  rw [hu1, hu2, Homeomorph.apply_symm_apply]

private lemma slicePullbackR_pushforwardR (l : YM.Lattice.Side)
    (f : Lp ℝ 2 (spatialPrior NovSUtwo l)) :
    slicePullbackR l (slicePushforwardR l f) = f := by
  apply Lp.ext
  have h1 := slicePullbackR_coeFn_ae l (slicePushforwardR l f)
  have h2 := (measurePreserving_spatialSliceEquiv l).quasiMeasurePreserving.ae_eq_comp
    (slicePushforwardR_coeFn_ae l f)
  filter_upwards [h1, h2] with U hu1 hu2
  dsimp only [Function.comp_apply] at hu2
  rw [hu1, hu2, Homeomorph.symm_apply_apply]

/-- **Explicit Real-to-Complex Operator Complexification `complexifySliceOp`:**
transports any bounded `ℝ`-linear operator `A` on `Lp ℝ 2 (sliceHaar (slabSpatialTorus l))`
along `spatialSliceEquiv l` and applies it separately to the real and imaginary parts
of `ψ : Lp ℂ 2 (spatialPrior NovSUtwo l)`. -/
def complexifySliceOp (l : YM.Lattice.Side)
    (A : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l))) :
    Lp ℂ 2 (spatialPrior NovSUtwo l) →L[ℂ] Lp ℂ 2 (spatialPrior NovSUtwo l) :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        lpOfRealCLM (spatialPrior NovSUtwo l)
          (slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ)))) +
        Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
          (slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))))
      map_add' := fun ψ₁ ψ₂ => by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply, lpRe_smul_complex, lpIm_smul_complex,
          map_sub, map_add, map_smul]
        have hreal : ∀ (r : ℝ) (x : Lp ℂ 2 (spatialPrior NovSUtwo l)), r • x = (r : ℂ) • x :=
          fun r x => by rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]
        simp_rw [hreal]
        set u := lpOfRealCLM (spatialPrior NovSUtwo l)
          (slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))))
        set v := lpOfRealCLM (spatialPrior NovSUtwo l)
          (slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))))
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          rw [mul_comm]; exact (Complex.re_add_im c).symm
        calc ((c.re : ℂ) • u - (c.im : ℂ) • v) + Complex.I • ((c.im : ℂ) • u + (c.re : ℂ) • v)
            = ((c.re : ℂ) • u + (Complex.I * (c.im : ℂ)) • u) +
              ((c.re : ℂ) • (Complex.I • v) + (Complex.I * (c.im : ℂ)) • (Complex.I • v)) := by
                rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                  mul_comm (c.re : ℂ) Complex.I, mul_assoc Complex.I (c.im : ℂ) Complex.I,
                  mul_comm (c.im : ℂ) Complex.I, ← mul_assoc Complex.I Complex.I (c.im : ℂ),
                  Complex.I_mul_I, neg_one_mul, neg_smul, sub_eq_add_neg]
                abel
          _ = c • (u + Complex.I • v) := by
                rw [← add_smul, ← add_smul, ← smul_add, ← hc] }
    (2 * ‖A‖)
    (fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hre_norm : ‖lpReCLM (spatialPrior NovSUtwo l) ψ‖ ≤ ‖ψ‖ := by
        have h := (lpReCLM (spatialPrior NovSUtwo l)).le_opNorm ψ
        have h1 : ‖lpReCLM (spatialPrior NovSUtwo l)‖ ≤ ‖Complex.reCLM‖ :=
          ContinuousLinearMap.norm_compLpL_le _
        have h2 : ‖Complex.reCLM‖ ≤ 1 := by simp
        calc ‖lpReCLM (spatialPrior NovSUtwo l) ψ‖
            ≤ ‖lpReCLM (spatialPrior NovSUtwo l)‖ * ‖ψ‖ := h
          _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
          _ = ‖ψ‖ := one_mul _
      have him_norm : ‖lpImCLM (spatialPrior NovSUtwo l) ψ‖ ≤ ‖ψ‖ := by
        have h := (lpImCLM (spatialPrior NovSUtwo l)).le_opNorm ψ
        have h1 : ‖lpImCLM (spatialPrior NovSUtwo l)‖ ≤ ‖Complex.imCLM‖ :=
          ContinuousLinearMap.norm_compLpL_le _
        have h2 : ‖Complex.imCLM‖ ≤ 1 := by simp
        calc ‖lpImCLM (spatialPrior NovSUtwo l) ψ‖
            ≤ ‖lpImCLM (spatialPrior NovSUtwo l)‖ * ‖ψ‖ := h
          _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
          _ = ‖ψ‖ := one_mul _
      have hofR : ∀ f : Lp ℝ 2 (spatialPrior NovSUtwo l),
          ‖lpOfRealCLM (spatialPrior NovSUtwo l) f‖ ≤ ‖f‖ := fun f => by
        have h := (lpOfRealCLM (spatialPrior NovSUtwo l)).le_opNorm f
        have h1 : ‖lpOfRealCLM (spatialPrior NovSUtwo l)‖ ≤ ‖Complex.ofRealCLM‖ :=
          ContinuousLinearMap.norm_compLpL_le _
        have h2 : ‖Complex.ofRealCLM‖ ≤ 1 := by simp
        calc ‖lpOfRealCLM (spatialPrior NovSUtwo l) f‖
            ≤ ‖lpOfRealCLM (spatialPrior NovSUtwo l)‖ * ‖f‖ := h
          _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
          _ = ‖f‖ := one_mul _
      calc ‖lpOfRealCLM (spatialPrior NovSUtwo l)
              (slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ)))) +
            Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
              (slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))))‖
          ≤ ‖lpOfRealCLM (spatialPrior NovSUtwo l)
              (slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))))‖ +
            ‖Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
              (slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))))‖ :=
            norm_add_le _ _
        _ ≤ ‖slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ)))‖ +
            ‖slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ)))‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
            exact add_le_add (hofR _) (hofR _)
        _ = ‖A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))‖ +
            ‖A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))‖ := by
            rw [(slicePullbackR l).norm_map, (slicePullbackR l).norm_map]
        _ ≤ ‖A‖ * ‖slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ)‖ +
            ‖A‖ * ‖slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ)‖ :=
            add_le_add (A.le_opNorm _) (A.le_opNorm _)
        _ = ‖A‖ * ‖lpReCLM (spatialPrior NovSUtwo l) ψ‖ +
            ‖A‖ * ‖lpImCLM (spatialPrior NovSUtwo l) ψ‖ := by
            rw [(slicePushforwardR l).norm_map, (slicePushforwardR l).norm_map]
        _ ≤ ‖A‖ * ‖ψ‖ + ‖A‖ * ‖ψ‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hre_norm (norm_nonneg _))
              (mul_le_mul_of_nonneg_left him_norm (norm_nonneg _))
        _ = 2 * ‖A‖ * ‖ψ‖ := by ring)

theorem complexifySliceOp_re (l : YM.Lattice.Side)
    (A : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
    (ψ : Lp ℂ 2 (spatialPrior NovSUtwo l)) :
    lpReCLM (spatialPrior NovSUtwo l) (complexifySliceOp l A ψ) =
      slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))) := by
  change lpReCLM _ (lpOfRealCLM _ _ + Complex.I • lpOfRealCLM _ _) = _
  rw [map_add, lpRe_ofReal, lpRe_I_smul_ofReal, add_zero]

theorem complexifySliceOp_im (l : YM.Lattice.Side)
    (A : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
    (ψ : Lp ℂ 2 (spatialPrior NovSUtwo l)) :
    lpImCLM (spatialPrior NovSUtwo l) (complexifySliceOp l A ψ) =
      slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))) := by
  change lpImCLM _ (lpOfRealCLM _ _ + Complex.I • lpOfRealCLM _ _) = _
  rw [map_add, lpIm_ofReal, lpIm_I_smul_ofReal, zero_add]

theorem complexifySliceOp_one (l : YM.Lattice.Side) :
    complexifySliceOp l (1 : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ]
      Lp ℝ 2 (sliceHaar (slabSpatialTorus l))) = 1 := by
  ext1 ψ
  change lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))) +
    Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))) = ψ
  rw [slicePullbackR_pushforwardR, slicePullbackR_pushforwardR, lp_re_add_I_im]

/-- Multiplicativity of `complexifySliceOp` under operator composition. -/
theorem complexifySliceOp_comp (l : YM.Lattice.Side)
    (A B : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l))) :
    complexifySliceOp l (A.comp B) = (complexifySliceOp l A).comp (complexifySliceOp l B) := by
  ext1 ψ
  rw [ContinuousLinearMap.comp_apply]
  change lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (A (B (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l) ψ))))) +
    Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (A (B (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l) ψ))))) =
    lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (A (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l)
        (complexifySliceOp l B ψ))))) +
    Complex.I • lpOfRealCLM (spatialPrior NovSUtwo l)
      (slicePullbackR l (A (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l)
        (complexifySliceOp l B ψ)))))
  rw [complexifySliceOp_re, complexifySliceOp_im,
    slicePushforwardR_pullbackR, slicePushforwardR_pullbackR]

/-- Power preservation for `complexifySliceOp`. -/
theorem complexifySliceOp_pow (l : YM.Lattice.Side)
    (A : Lp ℝ 2 (sliceHaar (slabSpatialTorus l)) →L[ℝ] Lp ℝ 2 (sliceHaar (slabSpatialTorus l)))
    (m : ℕ) :
    complexifySliceOp l (A ^ m) = (complexifySliceOp l A) ^ m := by
  induction m with
  | zero => exact complexifySliceOp_one l
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      complexifySliceOp_comp, ih]

/-- **Kernel-Operator Complexification Theorem:**
complexifying a real `kernelOp` on `sliceHaar (slabSpatialTorus l)` yields the pulled-back
complex `integralOp` on `spatialPrior NovSUtwo l`. -/
theorem complexifySliceOp_kernelOp (l : YM.Lattice.Side)
    (K : SpatialConfig (slabSpatialTorus l) × SpatialConfig (slabSpatialTorus l) → ℝ)
    (hKm : Measurable K) {M : ℝ} (hM0 : 0 ≤ M) (hKb : ∀ U V, |K (U, V)| ≤ M)
    (K_nov : SpatialSliceConfig NovSUtwo l → SpatialSliceConfig NovSUtwo l → ℂ)
    (hK_nov : Continuous (Function.uncurry K_nov))
    (hK_eq : ∀ U V, K_nov U V = (K (spatialSliceEquiv l U, spatialSliceEquiv l V) : ℂ)) :
    complexifySliceOp l (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb) =
      integralOp (spatialPrior NovSUtwo l) K_nov hK_nov := by
  ext1 ψ
  -- Show both sides agree on real and imaginary parts via `lp_re_add_I_im`.
  have hpart : ∀ (f : Lp ℝ 2 (spatialPrior NovSUtwo l))
      (proj : ℂ →L[ℝ] ℝ) (hproj : ∀ (r : ℝ) (z : ℂ), proj ((r : ℂ) * z) = r * proj z)
      (hf_ae : (f : SpatialSliceConfig NovSUtwo l → ℝ) =ᵐ[spatialPrior NovSUtwo l]
        fun V => proj ((ψ : SpatialSliceConfig NovSUtwo l → ℂ) V)),
      (slicePullbackR l (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb
          (slicePushforwardR l f)) : SpatialSliceConfig NovSUtwo l → ℝ) =ᵐ[spatialPrior NovSUtwo l]
        fun U => proj ((integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ :
          SpatialSliceConfig NovSUtwo l → ℂ) U) := by
    intro f proj hproj hf_ae
    have h1 := slicePullbackR_coeFn_ae l
      (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb (slicePushforwardR l f))
    have h2 := (measurePreserving_spatialSliceEquiv l).quasiMeasurePreserving.ae_eq_comp
      (kernelOp_coeFn_ae (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb (slicePushforwardR l f))
    have h3 := integralOp_coeFn (spatialPrior NovSUtwo l) K_nov hK_nov ψ
    filter_upwards [h1, h2, h3] with U hu1 hu2 hu3
    dsimp only [Function.comp_apply] at hu2
    rw [hu1, hu2, inner_kernelSlice_eq_integral, hu3]
    unfold integralOpFun
    have hint_Kψ : Integrable (fun V : SpatialSliceConfig NovSUtwo l =>
        K_nov U V * (ψ : SpatialSliceConfig NovSUtwo l → ℂ) V) (spatialPrior NovSUtwo l) := by
      have hψ_int : Integrable (fun V => (ψ : SpatialSliceConfig NovSUtwo l → ℂ) V)
          (spatialPrior NovSUtwo l) := (Lp.memLp ψ).integrable one_le_two
      have hm : AEStronglyMeasurable (fun V => K_nov U V * (ψ : SpatialSliceConfig NovSUtwo l → ℂ) V)
          (spatialPrior NovSUtwo l) :=
        ((hK_nov.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)
      refine (hψ_int.norm.const_mul M).mono' hm (Eventually.of_forall fun V => ?_)
      rw [norm_mul, hK_eq U V, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hKb _ _) (norm_nonneg _)
    rw [← proj.integral_comp_comm hint_Kψ]
    have hmp := measurePreserving_spatialSliceEquiv l
    have hpush_ae := slicePushforwardR_coeFn_ae l f
    have hint_rhs : ∫ V : SpatialConfig (slabSpatialTorus l),
        K (spatialSliceEquiv l U, V) *
          (slicePushforwardR l f : SpatialConfig (slabSpatialTorus l) → ℝ) V
        ∂sliceHaar (slabSpatialTorus l) =
      ∫ V : SpatialConfig (slabSpatialTorus l),
        K (spatialSliceEquiv l U, V) * (f : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm V)
        ∂sliceHaar (slabSpatialTorus l) := by
      refine integral_congr_ae ?_
      filter_upwards [hpush_ae] with V hV
      rw [hV]
    rw [hint_rhs]
    have hm_rhs : AEStronglyMeasurable (fun V : SpatialConfig (slabSpatialTorus l) =>
        K (spatialSliceEquiv l U, V) *
          (f : SpatialSliceConfig NovSUtwo l → ℝ) ((spatialSliceEquiv l).symm V))
        (sliceHaar (slabSpatialTorus l)) :=
      ((hKm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_spatialSliceEquiv_symm l).quasiMeasurePreserving)
    have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hm_rhs)
    rw [hmp.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae] with V hV
    rw [Homeomorph.symm_apply_apply, hK_eq U V, hproj, hV]
  have hre_eq : lpReCLM (spatialPrior NovSUtwo l)
      (complexifySliceOp l (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb) ψ) =
      lpReCLM (spatialPrior NovSUtwo l) (integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ) := by
    rw [complexifySliceOp_re]
    apply Lp.ext
    filter_upwards [hpart (lpReCLM (spatialPrior NovSUtwo l) ψ) Complex.reCLM
        (fun r z => by simp) (lpReCLM_coeFn_ae _ ψ),
      lpReCLM_coeFn_ae _ (integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ)] with U h1 h2
    rw [h1, h2]; rfl
  have him_eq : lpImCLM (spatialPrior NovSUtwo l)
      (complexifySliceOp l (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb) ψ) =
      lpImCLM (spatialPrior NovSUtwo l) (integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ) := by
    rw [complexifySliceOp_im]
    apply Lp.ext
    filter_upwards [hpart (lpImCLM (spatialPrior NovSUtwo l) ψ) Complex.imCLM
        (fun r z => by simp) (lpImCLM_coeFn_ae _ ψ),
      lpImCLM_coeFn_ae _ (integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ)] with U h1 h2
    rw [h1, h2]; rfl
  rw [← lp_re_add_I_im (spatialPrior NovSUtwo l)
      (complexifySliceOp l (kernelOp (sliceHaar (slabSpatialTorus l)) K hKm hM0 hKb) ψ),
    ← lp_re_add_I_im (spatialPrior NovSUtwo l)
      (integralOp (spatialPrior NovSUtwo l) K_nov hK_nov ψ),
    hre_eq, him_eq]

/-- Pointwise gauge average of a continuous complex function on `SpatialSliceConfig NovSUtwo l`,
packaged as a continuous map. -/
private def gaugeAvgCont (l : YM.Lattice.Side)
    (f : C(SpatialSliceConfig NovSUtwo l, ℂ)) : C(SpatialSliceConfig NovSUtwo l, ℂ) where
  toFun U := ∫ g, f (spatialGauge g U) ∂spatialGaugeGroupPrior NovSUtwo l
  continuous_toFun := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    refine continuous_iff_continuousAt.mpr fun U₀ => ?_
    refine continuousAt_of_dominated (bound := fun _ => max K 0) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun U =>
        (f.continuous.comp ((continuous_spatialGauge_uncurry NovSUtwo l).comp
          (continuous_id.prodMk (continuous_const (y := U))))).aestronglyMeasurable
    · exact Eventually.of_forall fun U => Eventually.of_forall fun g =>
        (hK _ (mem_univ _)).trans (le_max_left _ _)
    · exact Eventually.of_forall fun g =>
        (f.continuous.comp (continuous_spatialGauge g)).continuousAt

/-- Helper 1 for `spatialGaugeProj_eq_complexify_gaugeProjL2`: evaluating `spatialGaugeProj`
on a continuous function `f : C(SpatialSliceConfig NovSUtwo l, ℂ)` yields its pointwise gauge average. -/
private lemma spatialGaugeProj_toLp_continuous (l : YM.Lattice.Side)
    (f : C(SpatialSliceConfig NovSUtwo l, ℂ)) :
    spatialGaugeProj NovSUtwo l
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f) =
    ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ (gaugeAvgCont l f) := by
  let avgF : C(SpatialSliceConfig NovSUtwo l, ℂ) := gaugeAvgCont l f
  apply ext_inner_right ℂ
  intro φ
  rw [spatialGaugeProj_apply]
  have hL : ⟪∫ g, spatialGaugeActOp NovSUtwo l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f)
        ∂spatialGaugeGroupPrior NovSUtwo l, φ⟫_ℂ =
      ∫ g, ⟪spatialGaugeActOp NovSUtwo l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f), φ⟫_ℂ
        ∂spatialGaugeGroupPrior NovSUtwo l := by
    have h1 := (innerSL ℂ φ).integral_comp_comm
      (integrable_spatialGaugeActOp_apply NovSUtwo l
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f))
    simp only [innerSL_apply_apply] at h1
    rw [← inner_conj_symm, ← h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact inner_conj_symm _ _
  rw [hL, L2.inner_def]
  have hinner_g : ∀ g : SpatialSite l → NovSUtwo.El,
      ⟪spatialGaugeActOp NovSUtwo l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f), φ⟫_ℂ =
      ∫ U, ⟪f (spatialGauge g U), (φ : SpatialSliceConfig NovSUtwo l → ℂ) U⟫_ℂ
        ∂spatialPrior NovSUtwo l := by
    intro g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [spatialGaugeActOp_coeFn_ae NovSUtwo l g
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f),
      (measurePreserving_spatialGauge l g).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (spatialPrior NovSUtwo l) f)]
      with U h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2]
  simp_rw [hinner_g]
  have hprod_int : Integrable
      (fun p : (SpatialSite l → NovSUtwo.El) × SpatialSliceConfig NovSUtwo l =>
        ⟪f (spatialGauge p.1 p.2), (φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2⟫_ℂ)
      ((spatialGaugeGroupPrior NovSUtwo l).prod (spatialPrior NovSUtwo l)) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have hm : AEStronglyMeasurable
        (fun p : (SpatialSite l → NovSUtwo.El) × SpatialSliceConfig NovSUtwo l =>
          ⟪f (spatialGauge p.1 p.2), (φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2⟫_ℂ)
        ((spatialGaugeGroupPrior NovSUtwo l).prod (spatialPrior NovSUtwo l)) :=
      ((f.continuous.comp (continuous_spatialGauge_uncurry NovSUtwo l)).aestronglyMeasurable).inner
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
    have hdom : Integrable
        (fun p : (SpatialSite l → NovSUtwo.El) × SpatialSliceConfig NovSUtwo l =>
          max C 0 * ‖(φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2‖)
        ((spatialGaugeGroupPrior NovSUtwo l).prod (spatialPrior NovSUtwo l)) :=
      (integrable_const (max C 0)).mul_prod ((Lp.memLp φ).integrable one_le_two).norm
    refine hdom.mono' hm (Eventually.of_forall fun p => ?_)
    calc ‖⟪f (spatialGauge p.1 p.2), (φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2⟫_ℂ‖
        ≤ ‖f (spatialGauge p.1 p.2)‖ * ‖(φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2‖ :=
          norm_inner_le_norm _ _
      _ ≤ max C 0 * ‖(φ : SpatialSliceConfig NovSUtwo l → ℂ) p.2‖ :=
          mul_le_mul_of_nonneg_right ((hC _ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _)
  haveI : SFinite (spatialPrior NovSUtwo l) := sfinite_of_prob _
  haveI : SFinite (spatialGaugeGroupPrior NovSUtwo l) := sfinite_of_prob _
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (spatialPrior NovSUtwo l) avgF]
    with U hU
  rw [hU]
  have hfU_int : Integrable (fun g : SpatialSite l → NovSUtwo.El => f (spatialGauge g U))
      (spatialGaugeGroupPrior NovSUtwo l) :=
    (f.continuous.comp ((continuous_spatialGauge_uncurry NovSUtwo l).comp
      (continuous_id.prodMk (continuous_const (y := U))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := (innerSL ℂ ((φ : SpatialSliceConfig NovSUtwo l → ℂ) U)).integral_comp_comm hfU_int
  simp only [innerSL_apply_apply] at hcomm
  calc ∫ g, ⟪f (spatialGauge g U), (φ : SpatialSliceConfig NovSUtwo l → ℂ) U⟫_ℂ
          ∂spatialGaugeGroupPrior NovSUtwo l
      = ∫ g, star ⟪(φ : SpatialSliceConfig NovSUtwo l → ℂ) U, f (spatialGauge g U)⟫_ℂ
          ∂spatialGaugeGroupPrior NovSUtwo l := by
        refine integral_congr_ae (Eventually.of_forall fun g => (inner_conj_symm _ _).symm)
    _ = star (∫ g, ⟪(φ : SpatialSliceConfig NovSUtwo l → ℂ) U, f (spatialGauge g U)⟫_ℂ
          ∂spatialGaugeGroupPrior NovSUtwo l) := integral_conj
    _ = star ⟪(φ : SpatialSliceConfig NovSUtwo l → ℂ) U,
          ∫ g, f (spatialGauge g U) ∂spatialGaugeGroupPrior NovSUtwo l⟫_ℂ := by rw [hcomm]
    _ = ⟪∫ g, f (spatialGauge g U) ∂spatialGaugeGroupPrior NovSUtwo l,
          (φ : SpatialSliceConfig NovSUtwo l → ℂ) U⟫_ℂ := inner_conj_symm _ _

/-- Helper 2 for `spatialGaugeProj_eq_complexify_gaugeProjL2`: real/imaginary part comparison
for `gaugeProjL2` on a continuous function `f`. -/
private lemma complexify_gaugeProjL2_part (l : YM.Lattice.Side)
    (f : C(SpatialSliceConfig NovSUtwo l, ℂ)) (proj : ℂ →L[ℝ] ℝ) :
    (proj.compLpL 2 (spatialPrior NovSUtwo l))
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ (gaugeAvgCont l f)) =
    slicePullbackR l (gaugeProjL2 (slabSpatialTorus l)
      (slicePushforwardR l ((proj.compLpL 2 (spatialPrior NovSUtwo l))
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f)))) := by
  let avgF : C(SpatialSliceConfig NovSUtwo l, ℂ) := gaugeAvgCont l f
  let projC : C(ℂ, ℝ) := ⟨proj, proj.continuous⟩
  have hcomp_eq : ∀ g : C(SpatialSliceConfig NovSUtwo l, ℂ),
      (proj.compLpL 2 (spatialPrior NovSUtwo l))
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ g) =
      ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℝ
        (projC.comp g) := fun g => by
    apply Lp.ext
    filter_upwards [proj.coeFn_compLpL
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ g),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) (spatialPrior NovSUtwo l) g,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (spatialPrior NovSUtwo l)
        (projC.comp g)] with U h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hcomp_eq avgF, hcomp_eq f]
  let fR : C(SpatialConfig (slabSpatialTorus l), ℝ) :=
    (projC.comp f).comp ⟨(spatialSliceEquiv l).symm, (spatialSliceEquiv l).symm.continuous⟩
  have hpush_f : slicePushforwardR l
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℝ (projC.comp f)) =
      ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar (slabSpatialTorus l)) ℝ fR := by
    apply Lp.ext
    filter_upwards [slicePushforwardR_coeFn_ae l
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℝ (projC.comp f)),
      (measurePreserving_spatialSliceEquiv_symm l).quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (spatialPrior NovSUtwo l)
          (projC.comp f)),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (sliceHaar (slabSpatialTorus l)) fR]
      with U h1 h2 h3
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3]; rfl
  rw [hpush_f, continuousMap_toLp_eq_obsToL2, gaugeProjL2_obsToL2]
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℝ) (spatialPrior NovSUtwo l)
      (projC.comp avgF),
    slicePullbackR_coeFn_ae l
      (obsToL2 (slabSpatialTorus l) (gaugeProj (slabSpatialTorus l) (contToObs (slabSpatialTorus l) fR))),
    (measurePreserving_spatialSliceEquiv l).quasiMeasurePreserving.ae_eq_comp
      (obsToL2_coeFn_ae (slabSpatialTorus l)
        (gaugeProj (slabSpatialTorus l) (contToObs (slabSpatialTorus l) fR)))] with U h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3, gaugeProj_apply]
  have hfU_int : Integrable (fun g : SpatialSite l → NovSUtwo.El => f (spatialGauge g U))
      (spatialGaugeGroupPrior NovSUtwo l) :=
    (f.continuous.comp ((continuous_spatialGauge_uncurry NovSUtwo l).comp
      (continuous_id.prodMk (continuous_const (y := U))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change proj (∫ g, f (spatialGauge g U) ∂spatialGaugeGroupPrior NovSUtwo l) =
    ∫ g, proj (f ((spatialSliceEquiv l).symm (gaugeAct (slabSpatialTorus l) g (spatialSliceEquiv l U))))
      ∂gaugeHaar (slabSpatialTorus l)
  rw [← proj.integral_comp_comm hfU_int]
  have hmp := measurePreserving_spatialGaugeGroupEquiv l
  have hm : Measurable (fun g : GaugeGroup (slabSpatialTorus l) =>
      proj (f ((spatialSliceEquiv l).symm (gaugeAct (slabSpatialTorus l) g (spatialSliceEquiv l U))))) :=
    (proj.continuous.comp (f.continuous.comp ((spatialSliceEquiv l).symm.continuous.comp
      ((continuous_gaugeAct_uncurry (slabSpatialTorus l)).comp
        (continuous_id.prodMk (continuous_const (y := spatialSliceEquiv l U))))))).measurable
  have hmap := integral_map hmp.aemeasurable (by rw [hmp.map_eq]; exact hm.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← spatialSliceEquiv_spatialGauge l g U, Homeomorph.symm_apply_apply]

/-- **Exact Gauge-Projection Identification:**
`spatialGaugeProj NovSUtwo l` is literally the complexification of `gaugeProjL2 (slabSpatialTorus l)`. -/
theorem spatialGaugeProj_eq_complexify_gaugeProjL2 (l : YM.Lattice.Side) :
    spatialGaugeProj NovSUtwo l = complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l)) := by
  haveI : (spatialPrior NovSUtwo l).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ) :=
    ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := spatialPrior NovSUtwo l) (𝕜 := ℂ)
      (by norm_num)
  ext1 ψ
  refine congrFun (hdense.equalizer (spatialGaugeProj NovSUtwo l).continuous
    (complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l))).continuous (funext fun f => ?_)) ψ
  dsimp only [Function.comp_apply]
  rw [spatialGaugeProj_toLp_continuous l f]
  have hre_eq : lpReCLM (spatialPrior NovSUtwo l)
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ (gaugeAvgCont l f)) =
      slicePullbackR l (gaugeProjL2 (slabSpatialTorus l)
        (slicePushforwardR l (lpReCLM (spatialPrior NovSUtwo l)
          (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f)))) :=
    complexify_gaugeProjL2_part l f Complex.reCLM
  have him_eq : lpImCLM (spatialPrior NovSUtwo l)
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ (gaugeAvgCont l f)) =
      slicePullbackR l (gaugeProjL2 (slabSpatialTorus l)
        (slicePushforwardR l (lpImCLM (spatialPrior NovSUtwo l)
          (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f)))) :=
    complexify_gaugeProjL2_part l f Complex.imCLM
  rw [← complexifySliceOp_re l (gaugeProjL2 (slabSpatialTorus l))] at hre_eq
  rw [← complexifySliceOp_im l (gaugeProjL2 (slabSpatialTorus l))] at him_eq
  rw [← lp_re_add_I_im (spatialPrior NovSUtwo l)
      (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ _),
    ← lp_re_add_I_im (spatialPrior NovSUtwo l)
      (complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l))
        (ContinuousMap.toLp (2 : ℝ≥0∞) (spatialPrior NovSUtwo l) ℂ f)),
    hre_eq, him_eq]

/-- **Headline Width-1 Operator Identity (`l ≥ 3`, `SeamDisjointWindow l a 1`):**
the width-1 unmarked native slab operator equals `exp(-6 l³ β)` times the complexified
physical gauge-projected Wilson transfer operator `P_phys ∘L T`. -/
theorem unmarkedSlabOp_widthOne_eq_complexify_physTransfer
    (l : YM.Lattice.Side) (hl : 3 ≤ l.val) (a : ℕ) (hw : SeamDisjointWindow l a 1) (β : ℝ) :
    unmarkedSlabOp NovSUtwo l a 1 β =
      ((Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) : ℂ) •
        complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l) ∘L
          transferOpL2 (slabSpatialTorus l) β)) := by
  rw [gaugeProjL2_comp_transferOpL2_eq_kernelOp (slabSpatialTorus l) β]
  let c : ℂ := (Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) : ℂ)
  let K_phys_nov : SpatialSliceConfig NovSUtwo l → SpatialSliceConfig NovSUtwo l → ℂ :=
    fun U V => (physTransferKernel (slabSpatialTorus l) β
      (spatialSliceEquiv l U, spatialSliceEquiv l V) : ℂ)
  have hK_phys_cont : Continuous (Function.uncurry K_phys_nov) := by
    have hc_pos : Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) ≠ 0 := (Real.exp_pos _).ne'
    have hfun : Function.uncurry K_phys_nov =
        fun p : SpatialSliceConfig NovSUtwo l × SpatialSliceConfig NovSUtwo l =>
          (((Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)))⁻¹ *
            unmarkedSlabKernel NovSUtwo l a 1 β p.1 p.2 : ℝ) : ℂ) := by
      funext ⟨U, V⟩
      change (physTransferKernel (slabSpatialTorus l) β
        (spatialSliceEquiv l U, spatialSliceEquiv l V) : ℂ) = _
      congr 1
      rw [unmarkedSlabKernel_widthOne_eq_physTransferKernel l hl a hw β U V,
        inv_mul_cancel_left₀ hc_pos]
    rw [hfun]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_unmarkedSlabKernel NovSUtwo l a 1 β))
  rw [complexifySliceOp_kernelOp l (physTransferKernel (slabSpatialTorus l) β)
    (measurable_physTransferKernel (slabSpatialTorus l) β)
    (kernelCMax_pos (slabSpatialTorus l) |β|).le
    (physTransferKernel_abs_le (slabSpatialTorus l) β)
    K_phys_nov hK_phys_cont (fun _ _ => rfl)]
  ext1 ψ
  apply Lp.ext
  unfold unmarkedSlabOp
  rw [smul_apply]
  have h1 := integralOp_coeFn (spatialPrior NovSUtwo l)
    (unmarkedSlabKernelC NovSUtwo l a 1 β) (continuous_unmarkedSlabKernelC NovSUtwo l a 1 β) ψ
  have h2 := Lp.coeFn_smul c (integralOp (spatialPrior NovSUtwo l) K_phys_nov hK_phys_cont ψ)
  have h3 := integralOp_coeFn (spatialPrior NovSUtwo l) K_phys_nov hK_phys_cont ψ
  filter_upwards [h1, h2, h3] with U hu1 hu2 hu3
  rw [hu1, hu2, Pi.smul_apply, smul_eq_mul, hu3]
  unfold integralOpFun
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [unmarkedSlabKernelC, K_phys_nov, c,
    unmarkedSlabKernel_widthOne_eq_physTransferKernel l hl a hw β U V, Complex.ofReal_mul, mul_assoc]

/-- **Headline `m`-Fold Operator Identity (`l ≥ 3`, `SeamDisjointWindow l a m`):**
the width-`m` unmarked native slab operator equals `exp(-6 m l³ β)` times the complexified
physical gauge-projected `m`-th power `P_phys ∘L T^m`. -/
theorem unmarkedSlabOp_eq_complexify_physTransfer_pow
    (l : YM.Lattice.Side) (hl : 3 ≤ l.val) (a m : ℕ) (hw : SeamDisjointWindow l a m) (β : ℝ) :
    unmarkedSlabOp NovSUtwo l a m β =
      ((Real.exp (-(6 * (m : ℝ) * (l.val : ℝ) ^ 3 * β)) : ℂ) •
        complexifySliceOp l (gaugeProjL2 (slabSpatialTorus l) ∘L
          (transferOpL2 (slabSpatialTorus l) β) ^ m)) := by
  have hw1 : SeamDisjointWindow l a 1 := ⟨hw.a_pos, le_rfl, by have := hw.m_pos; have := hw.hi_lt; omega⟩
  rw [unmarkedSlabOp_eq_pow_one NovSUtwo l a m hw β,
    unmarkedSlabOp_widthOne_eq_complexify_physTransfer l hl a hw1 β,
    smul_pow, ← complexifySliceOp_pow]
  have hpow_exp : ((Real.exp (-(6 * (l.val : ℝ) ^ 3 * β)) : ℂ) ^ m) =
      (Real.exp (-(6 * (m : ℝ) * (l.val : ℝ) ^ 3 * β)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 1; congr 1; ring
  rw [hpow_exp]
  congr 2
  have hP_T : (gaugeProjL2 (slabSpatialTorus l) ∘L transferOpL2 (slabSpatialTorus l) β) =
      gaugeProjL2 (slabSpatialTorus l) ∘L
        (transferOpL2 (slabSpatialTorus l) β ∘L gaugeProjL2 (slabSpatialTorus l)) := by
    rw [transferOpL2_comm_gaugeProjL2, ← ContinuousLinearMap.comp_assoc, gaugeProjL2_idem]
  rw [hP_T]
  exact (gaugeProjL2_comp_transferOpL2_pow_eq_all_orders (slabSpatialTorus l) β m hw.m_pos).2.1.symm

end ComplexificationAndOperatorBridge

end NovemberBridge
