import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compact weak limits of finite measures with convergent positive moments. -/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MathIR.YM.CompactUnitIntervalMomentLimit

/-- A sequence of finite positive measures on the unit interval with
uniform mass at most one has a weak cluster measure with the same mass
bound. Every convergent positive-degree moment is inherited by this
cluster measure. No convergence of the zeroth moment is needed. -/
theorem exists_finiteMeasure_unitInterval_moment_cluster
    (μ : ℕ → FiniteMeasure unitInterval) (hmass : ∀ n, (μ n).mass ≤ 1)
    (C : ℕ → ℝ)
    (hC : ∀ k : ℕ, 1 ≤ k → Tendsto
      (fun n => ∫ x : unitInterval, (x : ℝ)^k ∂(μ n : Measure unitInterval))
      atTop (𝓝 (C k))) :
    ∃ ν : FiniteMeasure unitInterval, ν.mass ≤ 1 ∧ MapClusterPt ν atTop μ ∧
      ∀ k : ℕ, 1 ≤ k → (∫ x : unitInterval, (x : ℝ)^k ∂(ν : Measure unitInterval)) = C k := by
  let K := {ν : FiniteMeasure unitInterval | ν.mass ≤ 1}
  have hK : IsCompact K := isCompact_setOf_finiteMeasure_le_of_compactSpace unitInterval 1
  have hm : Filter.map μ atTop ≤ 𝓟 K := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n : ℕ in atTop, (μ n).mass ≤ 1
    exact Filter.Eventually.of_forall hmass
  obtain ⟨ν, hν, hcluster⟩ := hK.exists_mapClusterPt hm
  obtain ⟨U, hU, hweak⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  refine ⟨ν, hν, hcluster, fun k hk => ?_⟩
  let p : C(unitInterval, ℝ) := ⟨fun x => (x : ℝ)^k, continuous_subtype_val.pow k⟩
  have hcont := FiniteMeasure.continuous_integral_continuousMap p
  have hp := (hcont.tendsto ν).comp hweak
  exact tendsto_nhds_unique hp ((hC k hk).mono_left hU)

private theorem finMeasure_pow_eq_clamped (μ : FiniteMeasure ℝ)
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (k : ℕ) :
    (∫ x, (max 0 (min 1 x)) ^ k ∂(μ : Measure ℝ)) = ∫ x, x ^ k ∂(μ : Measure ℝ) := by
  apply integral_congr_ae
  have hI : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
    change (μ : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp hsupp
  filter_upwards [hI] with x hx
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- A finite positive measure on the unit interval realizes the whole
moment sequence if every finite moment block can be approximated to
arbitrary precision by one finite positive measure on that interval.
The approximation may choose a different measure at every horizon.
The zeroth moment bounds masses, including when the target mass is zero. -/
theorem exists_finiteMeasure_Icc_of_finite_powerMoment_approximations
    (C : ℕ → ℝ)
    (h : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ μ : FiniteMeasure ℝ, μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ k ≤ K, |(∫ x, x ^ k ∂(μ : Measure ℝ)) - C k| < ε) :
    ∃ ν : FiniteMeasure ℝ, ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∀ k : ℕ, (∫ x, x ^ k ∂(ν : Measure ℝ)) = C k := by
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₁ (n : ℕ) : δ n ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose μ hμ suppApprox using fun n => h n (δ n) (hδ n)
  let B : ℝ≥0 := ⟨|C 0| + 1, by positivity⟩
  have hmass (n : ℕ) : (μ n).mass ≤ B := by
    have hzero := (abs_lt.mp (suppApprox n 0 (Nat.zero_le _))).2
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at hzero
    rw [Measure.real_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at hzero
    change ((μ n).mass : ℝ) ≤ |C 0| + 1
    linarith [le_abs_self (C 0), hδ₁ n]
  let K := {ν : FiniteMeasure ℝ | ν.mass ≤ B ∧ ν (Set.Icc (0 : ℝ) 1)ᶜ = 0}
  have hK : IsCompact K := isCompact_setOf_finiteMeasure_le_of_isCompact B isCompact_Icc
  have hevent : Filter.map μ atTop ≤ 𝓟 K := by
    apply Filter.le_principal_iff.mpr
    change ∀ᶠ n : ℕ in atTop, μ n ∈ K
    exact Eventually.of_forall fun n => ⟨hmass n, hμ n⟩
  obtain ⟨ν, hν, hCluster⟩ := hK.exists_mapClusterPt hevent
  obtain ⟨U, hU, hweak⟩ := mapClusterPt_iff_ultrafilter.mp hCluster
  refine ⟨ν, hν.2, fun k => ?_⟩
  let p : C(ℝ, ℝ) := ⟨fun x => (max 0 (min 1 x)) ^ k,
    (continuous_const.max (continuous_const.min continuous_id)).pow k⟩
  have hp (x : ℝ) : 0 ≤ p x ∧ p x ≤ 1 :=
    ⟨pow_nonneg (le_max_left _ _) _, pow_le_one₀ (le_max_left _ _)
      (max_le zero_le_one (min_le_left _ _))⟩
  let pb : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound p 1 fun x y => by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hp x).1, (hp x).2, (hp y).1, (hp y).2]
  have hlim : Tendsto (fun n => ∫ x, x ^ k ∂(μ n : Measure ℝ)) atTop (𝓝 (C k)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop k, hδlim.eventually_lt_const hε] with n hn hne
    rw [Real.dist_eq]
    exact (suppApprox n k hn).trans hne
  have hcont := FiniteMeasure.continuous_integral_boundedContinuousFunction pb
  have hlim' := (hcont.tendsto ν).comp hweak
  have hre (m : FiniteMeasure ℝ) (hm : m (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
      (∫ x, pb x ∂(m : Measure ℝ)) = ∫ x, x ^ k ∂(m : Measure ℝ) := by
    exact finMeasure_pow_eq_clamped m hm k
  rw [show (∫ x, pb x ∂(ν : Measure ℝ)) = _ from hre ν hν.2] at hlim'
  change Tendsto (fun n => ∫ x, pb x ∂(μ n : Measure ℝ)) _ _ at hlim'
  simp_rw [fun n => hre (μ n) (hμ n)] at hlim'
  exact tendsto_nhds_unique hlim' (hlim.mono_left hU)

end MathIR.YM.CompactUnitIntervalMomentLimit

#print axioms MathIR.YM.CompactUnitIntervalMomentLimit.exists_finiteMeasure_unitInterval_moment_cluster
#print axioms MathIR.YM.CompactUnitIntervalMomentLimit.exists_finiteMeasure_Icc_of_finite_powerMoment_approximations
