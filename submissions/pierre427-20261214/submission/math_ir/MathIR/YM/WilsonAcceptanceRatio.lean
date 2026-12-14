import MathIR.YM.SU2WilsonFreeEnergyConvexityBridge

/-! A bounded two-ensemble measurement of an exact finite Wilson partition ratio. -/
open scoped BigOperators
open MeasureTheory MathIR.YM.SU2PhysicalWilson MathIR.YM.SU2WilsonFreeEnergyConvexity
namespace FiniteWilsonSearch
noncomputable section

/-- Compare the forward and backward acceptance means at a trial ratio. -/
def acceptanceTest (L : FiniteLattice) (μ : Measure (GaugeConfig L.E)) (a b c : ℝ) : Prop :=
  let A := wilsonBoltzmann a L
  let B := wilsonBoltzmann b L
  wilsonExpect a L μ (fun U => B U / (B U + c*A U)) ≤
    wilsonExpect b L μ (fun U => c*A U / (B U + c*A U))

/-- A one-sided Bennett test for two weights on the same probability space. -/
def positiveWeightAcceptance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → ℝ) (c : ℝ) : Prop :=
  (∫ x, A x ∂μ)⁻¹ * (∫ x, (B x / (B x + c*A x)) * A x ∂μ) ≤
    (∫ x, B x ∂μ)⁻¹ * (∫ x, (c*A x / (B x + c*A x)) * B x ∂μ)

/-- The Bennett ordering applies to arbitrary positive continuous
weights, including interpolating actions with changed seam couplings. -/
theorem positiveWeightAcceptance_iff {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Ω → ℝ) (hA : Continuous A) (hB : Continuous B)
    (ha : ∀ x, 0 < A x) (hb : ∀ x, 0 < B x) {c : ℝ} (hc : 0 < c) :
    positiveWeightAcceptance μ A B c ↔ (∫ x, B x ∂μ) ≤ c * (∫ x, A x ∂μ) := by
  let f := fun x => B x / (B x + c*A x)
  let k := fun x => f x * A x
  have hd (x : Ω) : 0 < B x + c*A x := add_pos (hb x) (mul_pos hc (ha x))
  have hf : Continuous f := hB.div (hB.add (continuous_const.mul hA)) (fun x => (hd x).ne')
  have hk (x : Ω) : 0 < k x := mul_pos (div_pos (hb x) (hd x)) (ha x)
  have hpos (w : Ω → ℝ) (hw : Continuous w) (hp : ∀ x, 0 < w x) :
      0 < ∫ x, w x ∂μ := by
    have hi := hw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace w)
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr
    rw [show Function.support w = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne')]
    simp
  have hpoint : (fun x => c*A x / (B x+c*A x)*B x) = fun x => c*k x := by
    funext x
    dsimp [k, f]
    ring
  unfold positiveWeightAcceptance
  rw [hpoint, integral_const_mul]
  change (∫ x, A x ∂μ)⁻¹ * (∫ x, k x ∂μ) ≤
    (∫ x, B x ∂μ)⁻¹ * (c * ∫ x, k x ∂μ) ↔ _
  rw [← mul_assoc, mul_le_mul_iff_left₀ (hpos k (hf.mul hA) hk)]
  rw [← one_div, mul_comm (∫ x, B x ∂μ)⁻¹, ← div_eq_mul_inv,
    div_le_div_iff₀ (hpos A hA ha) (hpos B hB hb), one_mul]

/-- Multiplying certified one-sided bounds on a ladder controls the
endpoint partition ratio, independent of the spacing of the ensembles. -/
theorem partition_le_acceptance_product {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → Ω → ℝ)
    (hW : ∀ j, Continuous (W j)) (hpos : ∀ j x, 0 < W j x) (n : ℕ)
    (c : ℕ → ℝ) (hc : ∀ j < n, 0 < c j)
    (hTest : ∀ j < n, positiveWeightAcceptance μ (W j) (W (j+1)) (c j)) :
    (∫ x, W n x ∂μ) ≤ (∏ j ∈ Finset.range n, c j) * (∫ x, W 0 x ∂μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := (positiveWeightAcceptance_iff μ (W n) (W (n+1)) (hW n) (hW (n+1))
      (hpos n) (hpos (n+1)) (hc n n.lt_succ_self)).mp (hTest n n.lt_succ_self)
    have hprev := ih (fun j hj => hc j (hj.trans n.lt_succ_self))
      (fun j hj => hTest j (hj.trans n.lt_succ_self))
    rw [Finset.prod_range_succ, mul_comm _ (c n), mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left hprev (hc n n.lt_succ_self).le)

/-- Equal-sample Bennett bridge. The sign of the difference between two bounded
Wilson expectations tests a proposed partition ratio, on any finite Wilson lattice. -/
theorem acceptance_ratio_iff (L : FiniteLattice) (μ : Measure (GaugeConfig L.E))
    [IsProbabilityMeasure μ] (a b c : ℝ) (hc : 0 < c) :
    acceptanceTest L μ a b c ↔
        wilsonZ b L μ ≤ c * wilsonZ a L μ := by
  simpa only [acceptanceTest, positiveWeightAcceptance, wilsonExpect, wilsonZ] using
    positiveWeightAcceptance_iff μ (wilsonBoltzmann a L) (wilsonBoltzmann b L)
      (continuous_wilsonBoltzmann a L) (continuous_wilsonBoltzmann b L)
      (wilsonBoltzmann_pos a L) (wilsonBoltzmann_pos b L) hc

/-- Opposite one-sided acceptance tests on the short and doubled lattices propagate
a ratio bound across one coupling interval. Iteration starts at normalized Haar. -/
theorem trace_ratio_step (short long : FiniteLattice)
    (μ : Measure (GaugeConfig short.E)) [IsProbabilityMeasure μ]
    (ν : Measure (GaugeConfig long.E)) [IsProbabilityMeasure ν]
    (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hs : acceptanceTest short μ a b u) (hl : acceptanceTest long ν b a v) :
    (wilsonZ b short μ)^2 / wilsonZ b long ν ≤
      u^2 * v * ((wilsonZ a short μ)^2 / wilsonZ a long ν) := by
  have h1 := (acceptance_ratio_iff short μ a b u hu).1 hs
  have h2 := (acceptance_ratio_iff long ν b a v hv).1 hl
  have hsq := pow_le_pow_left₀ (wilsonZ_pos b short μ).le h1 2
  have haa := wilsonZ_pos a long ν
  have hbb := wilsonZ_pos b long ν
  apply (div_le_iff₀ hbb).mpr
  calc
    _ ≤ (u * wilsonZ a short μ)^2 := hsq
    _ = ((u * wilsonZ a short μ)^2 / wilsonZ a long ν) * wilsonZ a long ν := by field_simp
    _ ≤ ((u * wilsonZ a short μ)^2 / wilsonZ a long ν) * (v * wilsonZ b long ν) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg _) haa.le)
    _ = _ := by ring

#print axioms partition_le_acceptance_product
#print axioms acceptance_ratio_iff
#print axioms trace_ratio_step
end
end FiniteWilsonSearch
