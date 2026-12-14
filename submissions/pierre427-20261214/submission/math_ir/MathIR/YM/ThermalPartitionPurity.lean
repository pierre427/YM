import MathIR.YM.BridgeTwoMarkedThermalToVacuum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators
open Filter Topology

/-!
# A sharp thermal partition-ratio criterion

A purity threshold derived from a two-level system bounds the total Boltzmann weight off a
specified vacuum for any nonnegative spectrum with summable partition traces.
-/

set_option autoImplicit false

namespace MathIR.YM.ThermalPartitionPurity

open MathIR.YM.BridgeTwoMarkedThermalToVacuum

noncomputable section

/-- Thermal purity of a vacuum of Boltzmann weight one and one excited weight `q`. -/
def twoLevelPurity (q : ℝ) : ℝ := (1 + q ^ 2) / (1 + q) ^ 2

/-- Purity of `m` states of Boltzmann weight one and one excited state of weight `q`. -/
def groundSpacePurity (m q : ℝ) : ℝ := (m + q ^ 2) / (m + q) ^ 2

private theorem inv_card_succ_lt_groundSpacePurity {m q : ℝ} (hm : 0 < m)
    (hq : 0 ≤ q) (hqlt : q < 1) : 1 / (m + 1) < groundSpacePurity m q := by
  unfold groundSpacePurity
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hd := mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr hqlt.ne))
  nlinarith only [hd]

private theorem groundSpacePurity_strictAnti {m x y : ℝ} (hm : 1 ≤ m) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y < 1) : groundSpacePurity m y < groundSpacePurity m x := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hy0 : 0 ≤ y := hx.trans hxy.le
  have hprod : x * y < 1 := calc
    x * y ≤ 1 * y := mul_le_mul_of_nonneg_right (hxy.le.trans hy.le) hy0
    _ < 1 := by simpa using hy
  unfold groundSpacePurity
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hinner : 0 < (m - 1) * (2 - x - y) + 2 * (1 - x * y) := by
    apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (by linarith) (by linarith)
    · positivity
  have hd := mul_pos (mul_pos hm0 (sub_pos.mpr hxy)) hinner
  linarith [show (m + x ^ 2) * (m + y) ^ 2 - (m + y ^ 2) * (m + x) ^ 2 =
    m * (y - x) * ((m - 1) * (2 - x - y) + 2 * (1 - x * y)) by ring]

/-- Total Boltzmann weight outside the specified weight-one ground-state indices. -/
def outsideGroundZ {ι : Type*} [DecidableEq ι] (E : ι → ℝ) (T : ℝ) (G : Finset ι) : ℝ :=
  ∑' i, if i ∈ G then 0 else Real.exp (-(T * E i))

private theorem Zth_eq_card_add_outsideGroundZ {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (G : Finset ι) (hG : ∀ i ∈ G, E i = 0) {T : ℝ}
    (hs : Summable fun i => Real.exp (-(T * E i))) :
    Zth E T = G.card + outsideGroundZ E T G := by
  let g : ι → ℝ := fun i => if i ∈ G then 1 else 0
  let w : ι → ℝ := fun i => if i ∈ G then 0 else Real.exp (-(T * E i))
  have hg : ∀ i ∉ G, g i = 0 := fun i hi => by simp [g, hi]
  have hw : Summable w := hs.of_nonneg_of_le (fun i => by dsimp [w]; split <;> positivity)
    (fun i => by
      dsimp [w]
      split
      · exact (Real.exp_pos _).le
      · rfl)
  have hsplit (i : ι) : Real.exp (-(T * E i)) = g i + w i := by
    by_cases hi : i ∈ G <;> simp [g, w, hi, hG]
  unfold Zth outsideGroundZ
  rw [tsum_congr hsplit, (summable_of_ne_finset_zero hg).tsum_add hw, tsum_eq_sum hg]
  simp [g, w]

/-- This threshold controls the entire thermal weight outside any listed ground eigenspace.
Additional unlisted zero energies are incompatible with the threshold. -/
theorem outsideGroundZ_le_of_partition_purity {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (G : Finset ι) (hGn : G.Nonempty) (hG : ∀ i ∈ G, E i = 0) (hE : ∀ i, 0 ≤ E i)
    {T q : ℝ} (hT : 0 ≤ T) (hq : 0 ≤ q) (hqlt : q < 1)
    (hs : Summable fun i => Real.exp (-(T * E i)))
    (hs2 : Summable fun i => Real.exp (-((2 * T) * E i)))
    (hP : groundSpacePurity G.card q ≤ Zth E (2 * T) / (Zth E T) ^ 2) :
    outsideGroundZ E T G ≤ q := by
  let w : ι → ℝ := fun i => if i ∈ G then 0 else Real.exp (-(T * E i))
  have hw0 (i : ι) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  have hw1 (i : ι) : w i ≤ 1 := by
    dsimp [w]
    split
    · norm_num
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hT (hE i)))
  have hsw : Summable w := hs.of_nonneg_of_le hw0 (fun i => by
    dsimp [w]
    split
    · exact (Real.exp_pos _).le
    · rfl)
  let x := outsideGroundZ E T G
  have hx0 : 0 ≤ x := tsum_nonneg hw0
  have hxi (i : ι) : w i ≤ x := by
    exact hsw.le_tsum i (fun j _ => hw0 j)
  have heq (i : ι) :
      (if i ∈ G then 0 else Real.exp (-((2 * T) * E i))) = w i ^ 2 := by
    by_cases hi : i ∈ G
    · simp [w, hi]
    · simp [w, hi, pow_two, ← Real.exp_add]; ring
  have hsw2 : Summable fun i => w i ^ 2 := hsw.of_nonneg_of_le
    (fun i => sq_nonneg _) (fun i => by nlinarith [mul_nonneg (hw0 i) (sub_nonneg.mpr (hw1 i))])
  have hexc : outsideGroundZ E (2 * T) G = ∑' i, w i ^ 2 := tsum_congr heq
  have hexc_le : outsideGroundZ E (2 * T) G ≤ x := by
    rw [hexc]
    exact hsw2.tsum_le_tsum
      (fun i => by nlinarith [mul_nonneg (hw0 i) (sub_nonneg.mpr (hw1 i))]) hsw
  have hexc_sq : outsideGroundZ E (2 * T) G ≤ x ^ 2 := by
    rw [hexc]
    calc
      (∑' i, w i ^ 2) ≤ ∑' i, w i * x :=
        hsw2.tsum_le_tsum (fun i => by
          nlinarith [mul_nonneg (hw0 i) (sub_nonneg.mpr (hxi i))]) (hsw.mul_right x)
      _ = x ^ 2 := by
        rw [tsum_mul_right, pow_two]
        rfl
  rw [Zth_eq_card_add_outsideGroundZ G hG hs, Zth_eq_card_add_outsideGroundZ G hG hs2] at hP
  let m : ℝ := G.card
  have hcard : 1 ≤ G.card := Finset.card_pos.mpr hGn
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ (G.card : ℝ)
    exact_mod_cast hcard
  change groundSpacePurity m q ≤ (m + outsideGroundZ E (2 * T) G) / (m + x) ^ 2 at hP
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hP_rank := (inv_card_succ_lt_groundSpacePurity hm0 hq hqlt).trans_le hP
  have hxlt : x < 1 := by
    have hp' := (div_lt_div_iff₀ (show 0 < m + 1 by positivity)
      (show 0 < (m + x) ^ 2 by positivity)).mp hP_rank
    by_contra! hx
    have hmul := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ m + x by positivity)
    have hmul' := mul_nonneg (sub_nonneg.mpr hexc_le) (show 0 ≤ m + 1 by positivity)
    nlinarith only [hp', hmul, hmul']
  by_contra! hqx
  have htop : groundSpacePurity m q ≤ groundSpacePurity m x := hP.trans
    (div_le_div_of_nonneg_right (add_le_add_right hexc_sq m) (sq_nonneg _))
  exact (not_lt_of_ge htop) (groundSpacePurity_strictAnti hm hq hqx hxlt)

/-- A ground eigenspace with at least `G.card` states caps the ordinary thermal purity at
`1/G.card`, uniformly in nonnegative temperature parameter. -/
theorem partition_purity_le_inv_ground_card {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (G : Finset ι) (hGn : G.Nonempty) (hG : ∀ i ∈ G, E i = 0) (hE : ∀ i, 0 ≤ E i)
    {T : ℝ} (hT : 0 ≤ T)
    (hs : Summable fun i => Real.exp (-(T * E i)))
    (hs2 : Summable fun i => Real.exp (-((2 * T) * E i))) :
    Zth E (2 * T) / (Zth E T) ^ 2 ≤ 1 / (G.card : ℝ) := by
  have hm : 0 < (G.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hGn
  have hmZ : (G.card : ℝ) ≤ Zth E T := by
    rw [Zth_eq_card_add_outsideGroundZ G hG hs]
    exact le_add_of_nonneg_right (tsum_nonneg fun i => by split <;> positivity)
  have hZ0 : 0 < Zth E T := hm.trans_le hmZ
  have hZZ : Zth E (2 * T) ≤ Zth E T :=
    hs2.tsum_le_tsum (exp_le_exp_of_le hE (by linarith)) hs
  apply (div_le_div_iff₀ (by positivity) hm).2
  calc
    Zth E (2 * T) * (G.card : ℝ) ≤ Zth E T * Zth E T :=
      mul_le_mul hZZ hmZ hm.le hZ0.le
    _ = 1 * (Zth E T) ^ 2 := by ring

/-- The threshold for a single vacuum is the cardinality-one specialization. -/
theorem excZ_le_of_partition_purity {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (i₀ : ι) (hEi₀ : E i₀ = 0) (hE : ∀ i, 0 ≤ E i) {T q : ℝ}
    (hT : 0 ≤ T) (hq : 0 ≤ q) (hqlt : q < 1)
    (hs : Summable fun i => Real.exp (-(T * E i)))
    (hs2 : Summable fun i => Real.exp (-((2 * T) * E i)))
    (hP : twoLevelPurity q ≤ Zth E (2 * T) / (Zth E T) ^ 2) :
    excZ E T i₀ ≤ q := by
  have h := outsideGroundZ_le_of_partition_purity {i₀} (Finset.singleton_nonempty i₀)
    (fun i hi => by simpa [Finset.mem_singleton.mp hi] using hEi₀)
    hE hT hq hqlt hs hs2 (by simpa [groundSpacePurity, twoLevelPurity] using hP)
  simpa [outsideGroundZ, excZ] using h

/-- The spectral threshold is attained on a two-level system at temperature parameter one.
The assumption `q < 1` gives a strictly positive excited energy. -/
theorem twoLevelPurity_attained {q : ℝ} (hq : 0 < q) (hqlt : q < 1) :
    let E : Bool → ℝ := fun i => if i then -Real.log q else 0
    0 < E true ∧ excZ E 1 false = q ∧ Zth E 2 / (Zth E 1) ^ 2 = twoLevelPurity q := by
  dsimp
  have h1 : Real.exp (-((1 : ℝ) * -Real.log q)) = q := by
    rw [one_mul, neg_neg, Real.exp_log hq]
  have h2 : Real.exp (-((2 : ℝ) * -Real.log q)) = q ^ 2 := by
    rw [show -((2 : ℝ) * -Real.log q) = Real.log q + Real.log q by ring,
      Real.exp_add, Real.exp_log hq, pow_two]
  unfold excZ Zth twoLevelPurity
  simp only [tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, if_false,
    if_true, mul_zero, neg_zero, Real.exp_zero, h1, h2, add_zero]
  exact ⟨neg_pos.mpr (Real.log_neg hq hqlt), by simp [add_comm]⟩

/-- A spectrum of `m` degenerate ground states and one genuinely excited state attains
the cardinality-dependent threshold exactly. -/
theorem groundSpacePurity_attained (m : ℕ) {q : ℝ} (hq : 0 < q) (hqlt : q < 1) :
    let E : Option (Fin m) → ℝ := fun i => i.elim (-Real.log q) (fun _ => 0)
    0 < E none ∧ Zth E 2 / (Zth E 1) ^ 2 = groundSpacePurity m q := by
  dsimp
  refine ⟨neg_pos.mpr (Real.log_neg hq hqlt), ?_⟩
  unfold Zth groundSpacePurity
  simp [tsum_fintype, Fintype.sum_option, Real.exp_log hq,
    show (2 : ℝ) * Real.log q = Real.log q + Real.log q by ring, Real.exp_add, pow_two, add_comm]

/-- Energy of independent two-level sites with common positive excitation cost. -/
def independentSiteEnergy {n : ℕ} (d : ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, if s i then d else 0

/-- Every nonvacuum configuration has energy at least the single-site excitation cost. -/
theorem independentSiteEnergy_gap {n : ℕ} {d : ℝ} (hd : 0 < d) {s : Fin n → Bool}
    (hs : s ≠ fun _ => false) : d ≤ independentSiteEnergy d s := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ false := not_forall.mp (fun h => hs (funext h))
  have htrue : s i = true := by cases h : s i <;> simp_all
  unfold independentSiteEnergy
  calc
    d = (if s i then d else 0) := by simp [htrue]
    _ ≤ ∑ j, if s j then d else 0 :=
      Finset.single_le_sum (f := fun j => if s j then d else 0)
        (fun j _ => by split <;> positivity) (Finset.mem_univ i)

/-- One flipped site attains the energy floor for every nonempty system. -/
theorem independentSiteEnergy_gap_attained (n : ℕ) (d : ℝ) :
    let s : Fin (n + 1) → Bool := fun i => decide (i = 0)
    s ≠ (fun _ => false) ∧ independentSiteEnergy d s = d := by
  dsimp
  constructor
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · unfold independentSiteEnergy
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi
      simp [hi]
    · simp

theorem independentSiteZ_eq (n : ℕ) (d T : ℝ) :
    Zth (independentSiteEnergy (n := n) d) T = (1 + Real.exp (-(T * d))) ^ n := by
  unfold Zth independentSiteEnergy
  rw [tsum_fintype]
  calc
    (∑ s : Fin n → Bool, Real.exp (-(T * ∑ i, if s i then d else 0))) =
        ∑ s : Fin n → Bool, ∏ i, Real.exp (-(T * (if s i then d else 0))) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) =>
        Real.exp (-(T * (if b then d else 0))))]
      simp [add_comm]

/-- At fixed finite inverse temperature the purity of independent sites tends to zero
as the number of sites grows. Positive `d` simultaneously gives a uniform energy gap. -/
theorem independentSitePurity_tendsto_zero (d T : ℝ) :
    Tendsto (fun n : ℕ => Zth (independentSiteEnergy (n := n) d) (2 * T) /
      (Zth (independentSiteEnergy (n := n) d) T) ^ 2) atTop (𝓝 0) := by
  have hq : 0 < Real.exp (-(T * d)) := Real.exp_pos _
  have hEq (n : ℕ) : Zth (independentSiteEnergy (n := n) d) (2 * T) /
      (Zth (independentSiteEnergy (n := n) d) T) ^ 2 =
      twoLevelPurity (Real.exp (-(T * d))) ^ n := by
    have htwice : Real.exp (-((2 * T) * d)) = Real.exp (-(T * d)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [independentSiteZ_eq, independentSiteZ_eq, htwice, twoLevelPurity, div_pow,
      ← pow_mul, Nat.mul_comm n 2, pow_mul]
  simp_rw [hEq]
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · unfold twoLevelPurity
    positivity
  · unfold twoLevelPurity
    apply (div_lt_one (by positivity)).2
    nlinarith only [hq]

end

end MathIR.YM.ThermalPartitionPurity

#print axioms MathIR.YM.ThermalPartitionPurity.excZ_le_of_partition_purity
#print axioms MathIR.YM.ThermalPartitionPurity.twoLevelPurity_attained

#print axioms MathIR.YM.ThermalPartitionPurity.outsideGroundZ_le_of_partition_purity

#print axioms MathIR.YM.ThermalPartitionPurity.partition_purity_le_inv_ground_card
#print axioms MathIR.YM.ThermalPartitionPurity.groundSpacePurity_attained

#print axioms MathIR.YM.ThermalPartitionPurity.independentSiteEnergy_gap
#print axioms MathIR.YM.ThermalPartitionPurity.independentSitePurity_tendsto_zero

#print axioms MathIR.YM.ThermalPartitionPurity.independentSiteEnergy_gap_attained
