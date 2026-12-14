import MathIR.YM.BalabanStage9ExteriorBridge
import MathIR.YM.BalabanGaussianEventComparison
import MathIR.YM.BalabanGaussianConcentration

/-! Concentration on the exact exterior-conditioned Wilson chart. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder NNReal

namespace MathIR.YM.BalabanStage9

open BalabanStage1BlockPropagator BalabanStage3BackgroundField
open BalabanStage5CoarseConditional BalabanStage8 BalabanGaussianConcentration SU2WilsonMeasureAndGauge
open BalabanStage2FreeGaussianRG (matCLM)

variable {d s N : ℕ} [NeZero s] [NeZero N]
variable {β P δ ε : ℝ} {q : Block d N} {e : EL d s N q → SU2}

/-- Event comparison under the actual chart law and its shifted Gaussian.
The Wilson probability outside the good box enters additively. -/
theorem LocalBridgeE.event_le (B : LocalBridgeE d s N q β e P δ ε)
    (hε : ε < 1) {A : Set (EuclideanSpace ℝ (FreeIdxB d s N q))} (hA : MeasurableSet A) :
    (locLawE β q e A).toReal ≤ (Real.exp (2 * δ) / (1 - ε)) * (gaussE β q e A).toReal + ε := by
  obtain ⟨C⟩ := B.cmp
  exact C.event_le hε hA

/-- Transport an arbitrary Lipschitz observable under the paired chart laws.
The event is centered at its expectation under the shifted Gaussian. -/
theorem LocalBridgeE.lipschitz_tail (B : LocalBridgeE d s N q β e P δ ε)
    (hε : ε < 1) (hn : 0 < Fintype.card (FreeIdxB d s N q))
    {f : EuclideanSpace ℝ (FreeIdxB d s N q) → ℝ} {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hK : 0 < K)
    (hcap : L * ‖matCLM (CFC.sqrt ((Kq d s N q)⁻¹))‖₊ ≤ K)
    {t : ℝ} (ht : 0 < t) :
    let A := {x | t ≤ |f x - ∫ y, f y ∂gaussE β q e|}
    (locLawE β q e A).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) * (2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2))) + ε := by
  intro A
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const ((hf.continuous.measurable.sub_const _).abs)
  have hC : 0 ≤ Real.exp (2 * δ) / (1 - ε) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  have htail : (gaussE β q e A).toReal ≤ 2 * Real.exp (-t ^ 2 / (2 * (K : ℝ) ^ 2)) :=
    affine_gaussian_lipschitz_tail hn _ _ hf hK hcap ht
  exact (B.event_le hε hA).trans (add_le_add (mul_le_mul_of_nonneg_left htail hC) le_rfl)

private theorem gaussian_centered_coordinate_subgaussian (hs : 2 ≤ s) (hd : 2 ≤ d)
    (β : ℝ) (q : Block d N) (e : EL d s N q → SU2) (i : FreeIdxB d s N q) :
    HasSubgaussianMGF (fun x => x.ofLp i - mE β q e i)
      ((coercLoc d s)⁻¹.toNNReal) (gaussE β q e) := by
  let m := WithLp.toLp 2 (mE β q e)
  let S := (Kq d s N q)⁻¹
  let X := fun x : EuclideanSpace ℝ (FreeIdxB d s N q) => x.ofLp i - mE β q e i
  have heval : (gaussE β q e).map (fun x => x.ofLp i) =
      gaussianReal (m.ofLp i) (S i i).toNNReal :=
    (measurePreserving_eval_multivariateGaussian (μ := m) (Kq_inv_posDef q).posSemidef).map_eq
  have hX : Measurable X := by dsimp [X]; fun_prop
  have hmap : (gaussE β q e).map X = gaussianReal 0 (S i i).toNNReal := by
    change (gaussE β q e).map ((fun z : ℝ => z - m.ofLp i) ∘ fun x => x.ofLp i) = _
    rw [← Measure.map_map (by fun_prop : Measurable (fun z : ℝ => z - m.ofLp i))
      (by fun_prop), heval, gaussianReal_map_sub_const, sub_self]
  apply (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp
  rw [hmap]
  refine ⟨fun r => integrable_exp_mul_gaussianReal r, fun r => ?_⟩
  have hv : (S i i).toNNReal ≤ (coercLoc d s)⁻¹.toNNReal :=
    Real.toNNReal_mono (by simpa [S, one_div] using Kq_inv_diag_le hs hd q i)
  rw [mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (sq_nonneg r)) (by norm_num))

/-- The Gaussian-centered coordinate excursion under the exact Wilson
chart law. For fixed block dimension and scale, the right side is independent
of the ambient torus, the block location, the coordinate and the exterior
within the admissible class. -/
theorem LocalBridgeE.coordinate_tail (B : LocalBridgeE d s N q β e P δ ε)
    (hε : ε < 1) (hs : 2 ≤ s) (hd : 2 ≤ d) (i : FreeIdxB d s N q)
    {t : ℝ} (ht : 0 ≤ t) :
    (locLawE β q e {x | t ≤ |x.ofLp i - mE β q e i|}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) *
        (2 * Real.exp (-(coercLoc d s * t ^ 2 / 2))) + ε := by
  let X := fun x : EuclideanSpace ℝ (FreeIdxB d s N q) => x.ofLp i - mE β q e i
  let ν := gaussE β q e
  have hXm : Measurable X := by dsimp [X]; fun_prop
  have hA : MeasurableSet {x | t ≤ |X x|} := measurableSet_le measurable_const hXm.abs
  have hX := gaussian_centered_coordinate_subgaussian hs hd β q e i
  have hpos := hX.measure_ge_le ht
  have hneg := hX.neg.measure_ge_le ht
  have hunion : {x | t ≤ |X x|} = {x | t ≤ X x} ∪ {x | t ≤ -X x} := by
    ext x
    simp [abs_eq_max_neg]
  have htail : (ν {x | t ≤ |X x|}).toReal ≤
      2 * Real.exp (-(coercLoc d s * t ^ 2 / 2)) := by
    rw [hunion, Measure.real_def] at *
    have hu := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν _, measure_ne_top ν _⟩)
      (measure_union_le (μ := ν) {x | t ≤ X x} {x | t ≤ -X x})
    rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hu
    have hc : 0 ≤ (coercLoc d s)⁻¹ := inv_nonneg.mpr (coercLoc_pos hs hd).le
    have hh : -t ^ 2 / (2 * (coercLoc d s)⁻¹) = -(coercLoc d s * t ^ 2 / 2) := by
      field_simp [(coercLoc_pos hs hd).ne']
    rw [Real.coe_toNNReal _ hc, hh] at hpos hneg
    exact hu.trans ((add_le_add hpos hneg).trans_eq (by ring))
  have hC : 0 ≤ Real.exp (2 * δ) / (1 - ε) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  exact (B.event_le hε hA).trans (add_le_add (mul_le_mul_of_nonneg_left htail hC) le_rfl)

/-- Apply the chart estimate on the exact finite Wilson block kernel to a
bounded observable, the absolute excursion clipped at `R`. -/
theorem LocalBridgeE.clipped_coordinate_tail (B : LocalBridgeE d s N q β e P δ ε)
    (hε : ε < 1) (hs : 2 ≤ s) (hd : 2 ≤ d) (i : FreeIdxB d s N q)
    {t R : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) :
    (specK β q e {a | t ≤ min R |(locChart β q a).ofLp i - mE β q e i|}).toReal ≤
      (Real.exp (2 * δ) / (1 - ε)) *
        (2 * Real.exp (-(coercLoc d s * t ^ 2 / 2))) + ε := by
  let A : Set (EuclideanSpace ℝ (FreeIdxB d s N q)) :=
    {x | t ≤ |x.ofLp i - mE β q e i|}
  have hA : MeasurableSet A := by
    apply measurableSet_le measurable_const
    fun_prop
  have h := B.coordinate_tail hε hs hd i ht
  change (locLawE β q e A).toReal ≤ _ at h
  rw [locLawE, Measure.map_apply (measurable_locChart β q) hA] at h
  simpa [A, Set.preimage, le_min_iff, hR] using h

/-- The Stage 9 small-field choice makes the same clipped bound hold for
every ambient torus at all sufficiently large bare couplings, conditional on
the exterior satisfying the existing `ExtSmall` predicate. -/
theorem eventually_wilson_clipped_coordinate_tail (hs : 2 ≤ s) (hd : 2 ≤ d) :
    ∀ᶠ β : ℝ in Filter.atTop, ∀ (N : ℕ) [NeZero N] (q : Block d N)
      (e : EL d s N q → SU2), e ∈ ExtSmall β (β ^ (1 / 8 : ℝ)) q →
      ∀ (i : FreeIdxB d s N q) (t R : ℝ), 0 ≤ t → t ≤ R →
      let δ := deltaE d s β (boxScale d s * β ^ (1 / 8 : ℝ))
      let ε := epsE d s β (β ^ (1 / 8 : ℝ))
      (specK β q e {a | t ≤ min R |(locChart β q a).ofLp i - mE β q e i|}).toReal ≤
        (Real.exp (2 * δ) / (1 - ε)) *
          (2 * Real.exp (-(coercLoc d s * t ^ 2 / 2))) + ε := by
  have h := localBridge_uniform hs hd
  filter_upwards [h.1, h.2.2.1.eventually_lt_const zero_lt_one] with β hb hε
  intro N _ q e he i t R ht hR
  exact (hb N q e he).1.clipped_coordinate_tail hε hs hd i ht hR

#print axioms LocalBridgeE.event_le
#print axioms LocalBridgeE.lipschitz_tail
#print axioms gaussian_centered_coordinate_subgaussian
#print axioms LocalBridgeE.coordinate_tail
#print axioms LocalBridgeE.clipped_coordinate_tail
#print axioms eventually_wilson_clipped_coordinate_tail

end MathIR.YM.BalabanStage9
