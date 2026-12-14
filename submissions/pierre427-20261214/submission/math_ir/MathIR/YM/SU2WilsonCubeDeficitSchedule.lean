import MathIR.YM.SU2WilsonBoxCubeDeficitDivergenceBridge

/-!
# A renormalisation-condition coupling schedule for the cube deficit

At every fixed side `L ≥ 2`, `β ↦ cubeDeficit L β` is continuous on `ℝ` and vanishes at
`β = 0`. It also diverges like `(39/2) log β` (`cubeDeficit_ge_log_sub_const`). So every
target value `t ≥ 0` is reached at some coupling `β ≥ 0` (`exists_coupling_of_deficit`).

`firstCrossing L t` is the least such coupling. Below it the deficit is at most `t`
(`firstCrossing_spec`). This needs no monotonicity of the deficit in `β`.

**Why this matters.** In the 4D Migdal–Kadanoff toy
(`output/claude-notes/mk4d-toy-2026-12-11/`), the S2 comparison converges at a power rate
only along a non-perturbative line of constant physics, for example one defined by holding a
finite-box quantity fixed. This file shows such a line exists for the actual Wilson cube
deficit at each lattice side. It does not show that the line flows to weak coupling. It also
does not show that the November run's coupling lies below it. Those are the remaining targets
(see `NovemberBridge/WilsonCubeSeedRCTarget.lean`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open MathIR.YM.SU2WilsonBoxPurity
open MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2PeriodicTorus4D
open MathIR.YM.SU2WilsonBoxCubeDeficitDivergence

namespace MathIR.YM.SU2WilsonCubeDeficitSchedule

/-- The finite-volume Wilson partition function is continuous in the coupling. -/
theorem continuous_wilsonZ (L : FiniteLattice) (μ : Measure (GaugeConfig L.E))
    [IsFiniteMeasure μ] : Continuous (fun β : ℝ => wilsonZ β L μ) := by
  rw [continuous_iff_continuousAt]
  intro β₀
  unfold wilsonZ
  refine continuousAt_of_dominated
    (bound := fun _ => Real.exp ((|β₀| + 1) * (L.P : ℝ))) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun β => (continuous_wilsonBoltzmann β L).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds β₀ one_pos] with β hβ
    refine Eventually.of_forall fun U => ?_
    rw [Real.norm_eq_abs, abs_of_pos (wilsonBoltzmann_pos _ _ _)]
    refine (wilsonBoltzmann_bounds β L U).2.trans (Real.exp_le_exp.mpr ?_)
    have hd : |β - β₀| < 1 := by simpa [Real.dist_eq] using hβ
    have : |β| ≤ |β₀| + 1 := by
      have := abs_sub_abs_le_abs_sub β β₀
      linarith
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  · refine Eventually.of_forall fun U => ?_
    unfold wilsonBoltzmann wilsonAction
    exact Continuous.continuousAt (by fun_prop)

/-- On valid side lengths the rectangular partition is continuous in the coupling. -/
theorem continuous_partition {n : Lengths} (h : ∀ i, 2 ≤ n i) : Continuous (partition n) := by
  have hfun : partition n =
      fun β => boxWilsonZ (n 0) (n 1) (n 2) (n 3) (h 0) (h 1) (h 2) (h 3) β :=
    funext fun β => by rw [partition, dif_pos h]
  rw [hfun]
  unfold boxWilsonZ
  exact @continuous_wilsonZ _ _ (inferInstance : IsFiniteMeasure (prodHaarMeasure
    (periodicTorus4D (n 0) (n 1) (n 2) (n 3) (h 0) (h 1) (h 2) (h 3)).E canonicalHaarSU2))

/-- At zero coupling the normalised partition is one. -/
theorem partition_zero {n : Lengths} (h : ∀ i, 2 ≤ n i) : partition n 0 = 1 := by
  rw [partition, dif_pos h]
  unfold boxWilsonZ wilsonZ wilsonBoltzmann wilsonAction
  simp only [zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
  exact @probReal_univ _ _ _ (isProbabilityMeasure_prodHaarMeasure _ _)

private theorem cube_valid {L : ℕ} (hL : 2 ≤ L) : ∀ i, 2 ≤ cube L i := fun _ => hL

private theorem cube_two_valid {L : ℕ} (hL : 2 ≤ L) : ∀ i, 2 ≤ cube (2 * L) i :=
  fun _ => by change 2 ≤ 2 * L; omega

/-- The cube deficit written through the public partition function. -/
theorem cubeDeficit_eq_log (L : ℕ) (β : ℝ) :
    cubeDeficit L β =
      16 * Real.log (partition (cube L) β) - Real.log (partition (cube (2 * L)) β) := by
  unfold cubeDeficit
  rfl

/-- **Continuity.** At every side `L ≥ 2` the cube deficit is continuous in the coupling. -/
theorem continuous_cubeDeficit {L : ℕ} (hL : 2 ≤ L) : Continuous (cubeDeficit L) := by
  have h1 := cube_valid hL
  have h2 := cube_two_valid hL
  have hfun : cubeDeficit L = fun β =>
      16 * Real.log (partition (cube L) β) - Real.log (partition (cube (2 * L)) β) :=
    funext (cubeDeficit_eq_log L)
  rw [hfun]
  exact (continuous_const.mul ((continuous_partition h1).log fun β => (partition_pos h1 β).ne')).sub
    ((continuous_partition h2).log fun β => (partition_pos h2 β).ne')

/-- The cube deficit vanishes at zero coupling. -/
theorem cubeDeficit_zero {L : ℕ} (hL : 2 ≤ L) : cubeDeficit L 0 = 0 := by
  rw [cubeDeficit_eq_log, partition_zero (cube_valid hL), partition_zero (cube_two_valid hL)]
  simp

/-- **Schedule existence.** At every side `L ≥ 2` and every target `t ≥ 0` some coupling
`β ≥ 0` has cube deficit exactly `t`. The weak-coupling endpoint comes from the
logarithmic divergence `cubeDeficit_ge_log_sub_const`. -/
theorem exists_coupling_of_deficit {L : ℕ} (hL : 2 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    ∃ β, 0 ≤ β ∧ cubeDeficit L β = t := by
  obtain ⟨K, hK⟩ := cubeDeficit_ge_log_sub_const hL
  set B : ℝ := max 1 (Real.exp ((t + |K|) / (39 / 2)))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBe : Real.exp ((t + |K|) / (39 / 2)) ≤ B := le_max_right _ _
  have hlog : (t + |K|) / (39 / 2) ≤ Real.log B := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hBe
  have htB : t ≤ cubeDeficit L B := by
    have := hK hB1
    have hk : K ≤ |K| := le_abs_self K
    have : (39 / 2 : ℝ) * ((t + |K|) / (39 / 2)) ≤ (39 / 2) * Real.log B :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    have heq : (39 / 2 : ℝ) * ((t + |K|) / (39 / 2)) = t + |K| := by field_simp
    linarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hmem : t ∈ Icc (cubeDeficit L 0) (cubeDeficit L B) := by
    rw [cubeDeficit_zero hL]
    exact ⟨ht, htB⟩
  obtain ⟨β, hβ, hβt⟩ :=
    intermediate_value_Icc hB0 (continuous_cubeDeficit hL).continuousOn hmem
  exact ⟨β, hβ.1, hβt⟩

/-- The least nonnegative coupling at which the cube deficit reaches `t`. -/
def firstCrossing (L : ℕ) (t : ℝ) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ t ≤ cubeDeficit L β}

/-- **First crossing.** For `L ≥ 2` and `t > 0`, `firstCrossing L t` is positive, the deficit
equals `t` there, and at every coupling in `[0, firstCrossing L t]` the deficit is at most `t`. -/
theorem firstCrossing_spec {L : ℕ} (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t) :
    0 < firstCrossing L t ∧ cubeDeficit L (firstCrossing L t) = t ∧
      ∀ β, 0 ≤ β → β ≤ firstCrossing L t → cubeDeficit L β ≤ t := by
  set S : Set ℝ := {β : ℝ | 0 ≤ β ∧ t ≤ cubeDeficit L β}
  have hf := continuous_cubeDeficit hL
  obtain ⟨β₁, hβ₁, hβ₁t⟩ := exists_coupling_of_deficit hL ht.le
  have hne : S.Nonempty := ⟨β₁, hβ₁, hβ₁t.ge⟩
  have hbdd : BddBelow S := ⟨0, fun β hβ => hβ.1⟩
  have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const hf)
  have hmem : sInf S ∈ S := hclosed.csInf_mem hne hbdd
  change sInf S ∈ S at hmem
  have hb : firstCrossing L t = sInf S := rfl
  rw [hb]
  set b := sInf S
  have hbelow : ∀ β, 0 ≤ β → β < b → cubeDeficit L β < t := by
    intro β hβ hβb
    by_contra hcon
    have : b ≤ β := csInf_le hbdd ⟨hβ, not_lt.mp hcon⟩
    linarith
  have hb0 : 0 < b := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · have := hmem.2
      rw [← h, cubeDeficit_zero hL] at this
      linarith
  have hivt : t ∈ Icc (cubeDeficit L 0) (cubeDeficit L b) := by
    rw [cubeDeficit_zero hL]
    exact ⟨ht.le, hmem.2⟩
  obtain ⟨β', hβ', hβ't⟩ := intermediate_value_Icc hb0.le hf.continuousOn hivt
  have hbβ' : b ≤ β' := csInf_le hbdd ⟨hβ'.1, hβ't.ge⟩
  have hβ'eq : β' = b := le_antisymm hβ'.2 hbβ'
  have hbt : cubeDeficit L b = t := hβ'eq ▸ hβ't
  refine ⟨hb0, hbt, fun β hβ hβb => ?_⟩
  rcases hβb.lt_or_eq with h | h
  · exact (hbelow β hβ h).le
  · rw [h, hbt]

end MathIR.YM.SU2WilsonCubeDeficitSchedule

end
