import MathIR.YM.SU2PeriodicGlueballVisibleWeight
import MathIR.YM.WilsonDiscreteThermalSusceptibility

/-!
# A vacuum spectral window from periodic Wilson differences

The symmetric pair expansion splits the finite-period difference into the
explicit forward/backward vacuum arm and a nonnegative excited-pair residual
before the temporal midpoint. The residual is controlled by the excited
trace at the full temporal period.
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped RealInnerProductSpace
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace (seamGaugeProjectedCyclicKernelIntegral)
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.WilsonDiscreteThermalSusceptibility
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.SU2FixedSlicePressureAndExcitedTrace

namespace MathIR.YM.SU2PeriodicGlueballVacuumWindow

noncomputable section

/-- Before the midpoint, a symmetrized periodic difference factors into
two aligned differences in powers. Both terms vanish for coincident energies. -/
theorem pairCorr_sub_factor {R t s : ℕ} (h : 2 * t + s ≤ R) (x y : ℝ) :
    pairCorr R t x y - pairCorr R (t + s) x y =
      x ^ t * y ^ t * (x ^ s - y ^ s) *
        (x ^ (R - (2 * t + s)) - y ^ (R - (2 * t + s))) / 2 := by
  have h₁ : R - t = t + s + (R - (2 * t + s)) := by omega
  have h₂ : R - (t + s) = t + (R - (2 * t + s)) := by omega
  unfold pairCorr
  rw [h₁, h₂]
  simp only [pow_add]
  ring

theorem pairCorr_sub_nonneg {R t s : ℕ} (h : 2 * t + s ≤ R)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ pairCorr R t x y - pairCorr R (t + s) x y := by
  rw [pairCorr_sub_factor h]
  refine div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) ?_ |>.trans_eq
    (by ring : x ^ t * y ^ t * ((x ^ s - y ^ s) *
      (x ^ (R - (2 * t + s)) - y ^ (R - (2 * t + s)))) = _)) (by norm_num)
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
      (sub_nonpos.mpr (pow_le_pow_left₀ hx hxy _))
  · exact mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hy hyx _))

variable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
  (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

/-- The normalized transfer eigenvalue of a positive physical eigenstate. -/
def transferValue (i : physPosIdx S hβ) : ℝ := Real.exp (-physExcitationEnergy S hβ E i)

/-- Passing from positive ratios to excitation energies cannot decrease their separation. -/
theorem normalizedRatio_distance_le_energy_distance {slice : SpatialSlice}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair slice β) (i j : physPosIdx slice hβ) :
    |transferValue slice hβ E i - transferValue slice hβ E j| ≤
      |physExcitationEnergy slice hβ E i - physExcitationEnergy slice hβ E j| := by
  let u := physExcitationEnergy slice hβ E i
  let v := physExcitationEnergy slice hβ E j
  have hu : 0 ≤ u := physExcitationEnergy_nonneg slice hβ E i
  have hv : 0 ≤ v := physExcitationEnergy_nonneg slice hβ E j
  change |Real.exp (-u) - Real.exp (-v)| ≤ |u-v|
  suffices ordered : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |Real.exp (-a) - Real.exp (-b)| ≤ |a-b| by
    rcases le_total u v with h | h
    · exact ordered u v hu h
    · rw [abs_sub_comm (Real.exp (-u)) _, abs_sub_comm u v]
      exact ordered v u hv h
  intro a b ha hab
  have hfactor : Real.exp (-b) = Real.exp (-a) * Real.exp (a-b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hn : 0 ≤ 1 - Real.exp (a-b) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab))
  have hle : 1 - Real.exp (a-b) ≤ b-a := by
    linarith [Real.add_one_le_exp (a-b)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, hfactor, ← mul_one_sub]
  exact (mul_le_of_le_one_left hn (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans hle

private theorem transferValue_nonneg (i : physPosIdx S hβ) : 0 ≤ transferValue S hβ E i :=
  (Real.exp_pos _).le

private theorem transferValue_le_one (i : physPosIdx S hβ) : transferValue S hβ E i ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E i))

private theorem transferValue_vac : transferValue S hβ E (physZeroIdx S hβ E) = 1 := by
  unfold transferValue
  rw [show physExcitationEnergy S hβ E (physZeroIdx S hβ E) = 0 from
    physExcitationEnergy_zero S hβ E, neg_zero, Real.exp_zero]

theorem transferValue_pow (i : physPosIdx S hβ) (k : ℕ) :
    transferValue S hβ E i ^ k = Real.exp (-((k : ℝ) * physExcitationEnergy S hβ E i)) := by
  rw [transferValue, ← Real.exp_nat_mul, mul_neg]

theorem transferValue_eq_ratio (i : physPosIdx S hβ) :
    transferValue S hβ E i = physEigenval S hβ i.1 / E.r0 := by
  unfold transferValue physExcitationEnergy
  rw [neg_neg, Real.exp_log (div_pos i.2 E.r0_pos)]


/-- Exact periodic coefficient from the two ordered pairs involving the
vacuum and one positive excited eigenstate. -/
def vacuumArm (R t s : ℕ) : ℝ :=
  ∑' j : physPosIdx S hβ,
    let x := transferValue S hβ E j
    (x ^ t * (1 - x ^ s) * (1 - x ^ (R - (2 * t + s)))) *
      sliceMulWeights S hβ f hf j (physZeroIdx S hβ E)

/-- Exact thermal interference after removing all vacuum pairs. -/
def excitedPairContrast (R t s : ℕ) : ℝ :=
  ∑' p : physPosIdx S hβ × physPosIdx S hβ,
    if p.1 = physZeroIdx S hβ E ∨ p.2 = physZeroIdx S hβ E then 0 else
      let x := transferValue S hβ E p.1
      let y := transferValue S hβ E p.2
      sliceMulWeights S hβ f hf p.2 p.1 * (pairCorr R t x y - pairCorr R (t + s) x y)

private theorem scaled_observation_eq_pairs {R t : ℕ} [NeZero R] (ht : 1 ≤ t)
    (htR : t < R) :
    Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R ⟨t, htR⟩ =
      spectralCorr R (fun p : physPosIdx S hβ × physPosIdx S hβ =>
        sliceMulWeights S hβ f hf p.2 p.1)
        (fun p => transferValue S hβ E p.1) (fun p => transferValue S hβ E p.2) t := by
  have hR : 2 ≤ R := by omega
  have hpair := wilson_positive_spectrum_pairCorr S hβ E f hf hR t htR
  change spectralCorr R (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      sliceMulWeights S hβ f hf p.2 p.1)
      (fun p => transferValue S hβ E p.1) (fun p => transferValue S hβ E p.2) t = _ at hpair
  rw [hpair]
  exact scaled_periodic_eq_perNum S hβ E f hf ht (by omega)

private theorem weighted_pair_summable {R : ℕ} [NeZero R] (hR : 2 ≤ R) (k : ℕ) (hk : k ≤ R) :
    Summable (fun p : physPosIdx S hβ × physPosIdx S hβ =>
      sliceMulWeights S hβ f hf p.2 p.1 *
        pairCorr R k (transferValue S hβ E p.1) (transferValue S hβ E p.2)) := by
  refine (positive_weighted_pairs_summable S hβ E f hf hR).of_nonneg_of_le
    (fun p => mul_nonneg (sliceMulWeights_nonneg S hβ f hf p.2 p.1)
      (pairCorr_nonneg R k (transferValue_nonneg S hβ E _) (transferValue_nonneg S hβ E _)))
    (fun p => mul_le_mul_of_nonneg_left
      (pairCorr_le_zero R k hk (transferValue_nonneg S hβ E _) (transferValue_nonneg S hβ E _))
      (sliceMulWeights_nonneg S hβ f hf p.2 p.1))

private theorem symmetric_tsum_vacuum_split {I : Type} [DecidableEq I]
    (d : I × I → ℝ) (i₀ : I) (hd : Summable d) (hdn : ∀ p, 0 ≤ d p)
    (hdiag : d (i₀, i₀) = 0) (hdSym : ∀ p, d p.swap = d p) :
    (∑' p, d p) = 2 * (∑' j, d (i₀, j)) +
      (∑' p, (if p.1 = i₀ ∨ p.2 = i₀ then 0 else d p)) := by
  let outgoing (p : I × I) := if p.1 = i₀ then d p else 0
  let incoming (p : I × I) := if p.2 = i₀ then d p else 0
  let exc (p : I × I) := if p.1 = i₀ ∨ p.2 = i₀ then 0 else d p
  have ho : Summable outgoing := hd.of_nonneg_of_le
    (fun p => by dsimp only [outgoing]; split_ifs <;> first | exact hdn p | exact le_rfl)
    (fun p => by dsimp only [outgoing]; split_ifs <;> first | exact le_rfl | exact hdn p)
  have hi : Summable incoming := hd.of_nonneg_of_le
    (fun p => by dsimp only [incoming]; split_ifs <;> first | exact hdn p | exact le_rfl)
    (fun p => by dsimp only [incoming]; split_ifs <;> first | exact le_rfl | exact hdn p)
  have he : Summable exc := hd.of_nonneg_of_le
    (fun p => by dsimp only [exc]; split_ifs <;> first | exact hdn p | exact le_rfl)
    (fun p => by dsimp only [exc]; split_ifs <;> first | exact le_rfl | exact hdn p)
  have hsplit (p : I × I) : d p = outgoing p + incoming p + exc p := by
    rcases p with ⟨i,j⟩
    by_cases hp : i = i₀ <;> by_cases hq : j = i₀ <;>
      simp [outgoing, incoming, exc, hp, hq, hdiag]
  have hsame : (∑' p, incoming p) = ∑' p, outgoing p := by
    calc
      _ = ∑' p : I × I, outgoing p.swap := by
        refine tsum_congr fun p => ?_
        simp only [outgoing, incoming, Prod.fst_swap, hdSym]
      _ = _ := (Equiv.prodComm I I).tsum_eq outgoing
  have hrow : (∑' p, outgoing p) = ∑' j : I, d (i₀, j) := by
    have hz (i : I) (h : i ≠ i₀) : (∑' j : I, outgoing (i,j)) = 0 := by
      simp [outgoing, h]
    rw [ho.tsum_prod, tsum_eq_single i₀ hz]
    exact tsum_congr fun j => by simp [outgoing]
  change (∑' p, d p) = 2 * (∑' j, d (i₀,j)) + (∑' p, exc p)
  rw [tsum_congr hsplit, (ho.add hi).tsum_add he, ho.tsum_add hi, hsame, hrow, two_mul]

/-- Exact countable-spectrum split of the all-links finite-period contrast. -/
theorem scaled_periodic_difference_eq_vacuumArm_add_excited {R t s : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hR : t + s < R) (hmid : 2 * t + s ≤ R) :
    Zth (physExcitationEnergy S hβ E) (R : ℝ) *
        (periodicObservation S β f R ⟨t, by omega⟩ -
          periodicObservation S β f R ⟨t + s, hR⟩) =
      vacuumArm S hβ E f hf R t s + excitedPairContrast S hβ E f hf R t s := by
  classical
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let a := transferValue S hβ E
  let w := sliceMulWeights S hβ f hf
  let d (p : I × I) := w p.2 p.1 * (pairCorr R t (a p.1) (a p.2) -
    pairCorr R (t + s) (a p.1) (a p.2))
  have hR2 : 2 ≤ R := by omega
  have hs₁ := weighted_pair_summable S hβ E f hf hR2 t (by omega : t ≤ R)
  have hs₂ := weighted_pair_summable S hβ E f hf hR2 (t + s) hR.le
  have hd : Summable d := by simpa only [d, a, w, mul_sub] using hs₁.sub hs₂
  have hdn (p : I × I) : 0 ≤ d p :=
    mul_nonneg (sliceMulWeights_nonneg S hβ f hf _ _)
      (pairCorr_sub_nonneg hmid (transferValue_nonneg S hβ E _) (transferValue_nonneg S hβ E _))
  have hdSym (p : I × I) : d p.swap = d p := by
    dsimp only [d, Prod.fst_swap, Prod.snd_swap]
    rw [show w p.1 p.2 = w p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
    simp only [pairCorr, add_comm]
  have hdiag : d (i₀, i₀) = 0 := by simp [d, pairCorr_sub_factor hmid]
  have harm : 2 * (∑' j : I, d (i₀, j)) = vacuumArm S hβ E f hf R t s := by
    unfold vacuumArm
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [d]
    rw [pairCorr_sub_factor hmid, show a i₀ = 1 from transferValue_vac S hβ E]
    simp only [one_pow, one_mul]
    ring
  rw [mul_sub, scaled_observation_eq_pairs S hβ E f hf ht (by omega),
    scaled_observation_eq_pairs S hβ E f hf (by omega : 1 ≤ t + s) hR]
  unfold spectralCorr
  rw [← hs₁.tsum_sub hs₂]
  have hdf : (fun p : I × I => w p.2 p.1 * pairCorr R t (a p.1) (a p.2) -
      w p.2 p.1 * pairCorr R (t + s) (a p.1) (a p.2)) = d := by
    funext p
    exact (mul_sub _ _ _).symm
  change (∑' p : I × I, (w p.2 p.1 * pairCorr R t (a p.1) (a p.2) -
    w p.2 p.1 * pairCorr R (t + s) (a p.1) (a p.2))) = _
  rw [hdf, symmetric_tsum_vacuum_split d i₀ hd hdn hdiag hdSym, harm]
  rfl

/-- The full-period thermal weight of the marked columns with excited
incoming state. -/
def markedExcitedDiagonal (R : ℕ) : ℝ :=
  ∑' i : physPosIdx S hβ,
    if i = physZeroIdx S hβ E then 0 else
      transferValue S hβ E i ^ R * col (sliceMulWeights S hβ f hf) i

/-- The full-period marked excited diagonal bounds the excited-pair
difference before the midpoint. -/
theorem excitedPairContrast_le_markedExcitedDiagonal {R t s : ℕ} [NeZero R]
    (hR : 2 ≤ R) (hmid : 2 * t + s ≤ R) :
    0 ≤ excitedPairContrast S hβ E f hf R t s ∧
    excitedPairContrast S hβ E f hf R t s ≤ markedExcitedDiagonal S hβ E f hf R := by
  classical
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let a := transferValue S hβ E
  let w := sliceMulWeights S hβ f hf
  let pBudget (p : I × I) := if p.1 = i₀ then 0 else a p.1 ^ R * w p.2 p.1
  let d (p : I × I) := if p.1 = i₀ ∨ p.2 = i₀ then 0 else
    w p.2 p.1 * (pairCorr R t (a p.1) (a p.2) - pairCorr R (t + s) (a p.1) (a p.2))
  have hw (i j : I) : 0 ≤ w j i := sliceMulWeights_nonneg S hβ f hf j i
  have ha (i : I) : 0 ≤ a i := transferValue_nonneg S hβ E i
  have hb (p : I × I) : 0 ≤ pBudget p := by
    dsimp only [pBudget]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (ha _) _) (hw _ _)
  have hd (p : I × I) : 0 ≤ d p := by
    dsimp only [d]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw _ _) (pairCorr_sub_nonneg hmid (ha _) (ha _))
  have hbase : Summable (fun p : I × I => a p.1 ^ R * w p.2 p.1) := by
    refine (sliceMul_df_summable_h0 S hβ E f hf hR).congr fun p => ?_
    unfold BridgeTwoPeriodicFirstDifference.coef
    rw [show a p.1 ^ R = _ from transferValue_pow S hβ E p.1 R]
  have hbudget : Summable pBudget := hbase.of_nonneg_of_le hb fun p => by
    dsimp only [pBudget]
    split_ifs
    · exact mul_nonneg (pow_nonneg (ha _) _) (hw _ _)
    · exact le_rfl
  have hswap : Summable fun p : I × I => pBudget p.swap :=
    hbudget.comp_injective Prod.swap_injective
  have hbudgets := (hbudget.add hswap).mul_right (1 / 2)
  have hpoint (p : I × I) : d p ≤ (pBudget p + pBudget p.swap) * (1 / 2) := by
    by_cases hz : p.1 = i₀ ∨ p.2 = i₀
    · change (if p.1 = i₀ ∨ p.2 = i₀ then 0 else _) ≤ _
      rw [if_pos hz]
      exact mul_nonneg (add_nonneg (hb p) (hb p.swap)) (by norm_num)
    · have htR : t ≤ R := by omega
      have hp0 := pairCorr_le_zero R t htR (ha p.1) (ha p.2)
      have hp2 := pairCorr_nonneg R (t + s) (ha p.1) (ha p.2)
      have hle := mul_le_mul_of_nonneg_left (show
        pairCorr R t (a p.1) (a p.2) - pairCorr R (t + s) (a p.1) (a p.2) ≤
          pairCorr R 0 (a p.1) (a p.2) by linarith only [hp0, hp2]) (hw p.1 p.2)
      have hi : p.1 ≠ i₀ := fun h => hz (Or.inl h)
      have hj : p.2 ≠ i₀ := fun h => hz (Or.inr h)
      dsimp only [d, pBudget, Prod.fst_swap, Prod.snd_swap]
      rw [if_neg hz, if_neg hi, if_neg hj]
      rw [show w p.1 p.2 = w p.2 p.1 from sliceMulWeights_symm S hβ f hf p.1 p.2]
      unfold pairCorr at hle
      simp only [Nat.sub_zero, pow_zero, mul_one] at hle
      exact hle.trans_eq (show w p.2 p.1 * ((a p.1 ^ R + a p.2 ^ R) / 2) =
          (a p.1 ^ R * w p.2 p.1 + a p.2 ^ R * w p.2 p.1) * (1 / 2) by ring)
  have hsum := (hbudgets.of_nonneg_of_le hd hpoint).tsum_le_tsum hpoint hbudgets
  have hSwapSum : (∑' p : I × I, pBudget p.swap) = ∑' p : I × I, pBudget p :=
    (Equiv.prodComm I I).tsum_eq pBudget
  rw [tsum_mul_right, hbudget.tsum_add hswap, hSwapSum] at hsum
  have hsum' : (∑' p, d p) ≤ ∑' p, pBudget p := by linarith only [hsum]
  change 0 ≤ (∑' p, d p) ∧ (∑' p, d p) ≤ _
  refine ⟨tsum_nonneg hd, hsum'.trans ?_⟩
  rw [hbudget.tsum_prod]
  have hinner (i : I) : (∑' j : I, pBudget (i,j)) =
      if i = i₀ then 0 else a i ^ R * col w i := by
    by_cases hz : i = i₀
    · simp [pBudget, hz]
    · simp only [pBudget, if_neg hz, col, tsum_mul_left]
      rfl
  simp only [markedExcitedDiagonal, hinner]
  exact le_rfl

/-- A supremum bound on the mark gives the unmarked full-period excited
trace estimate. -/
theorem excitedPairContrast_le_full_period_trace {R t s : ℕ} [NeZero R]
    (hR : 2 ≤ R) (hmid : 2 * t + s ≤ R)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) :
    0 ≤ excitedPairContrast S hβ E f hf R t s ∧
    excitedPairContrast S hβ E f hf R t s ≤
      B ^ 2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) := by
  classical
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let w := sliceMulWeights S hβ f hf
  let r (i : I) := if i = i₀ then 0 else transferValue S hβ E i ^ R
  have hr (i : I) : 0 ≤ r i := by
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (transferValue_nonneg S hβ E i) _
  have hrsum : Summable r := by
    have hs : Summable (fun i : I => transferValue S hβ E i ^ R) := by
      simpa only [transferValue_pow] using (physZth_eq_normalized_seamGauge S hβ E R hR).1
    apply hs.of_nonneg_of_le hr
    intro i
    dsimp [r]
    split_ifs
    · exact pow_nonneg (transferValue_nonneg S hβ E i) _
    · exact le_rfl
  have hrEq : (∑' i, r i) = excZ (physExcitationEnergy S hβ E) (R : ℝ) i₀ := by
    simp only [r, excZ, transferValue_pow]
    rfl
  have hPoint (i : I) : r i * col w i ≤ B ^ 2 * r i := by
    rw [mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_left (sliceMulWeights_col_le S hβ f hf hB0 hB i).2 (hr i)
  have hSumm : Summable (fun i => r i * col w i) :=
    (hrsum.mul_left (B ^ 2)).of_nonneg_of_le
      (fun i => mul_nonneg (hr i) (tsum_nonneg fun j => sliceMulWeights_nonneg S hβ f hf j i)) hPoint
  have hDiag : markedExcitedDiagonal S hβ E f hf R = ∑' i, r i * col w i := by
    unfold markedExcitedDiagonal
    apply tsum_congr
    intro i
    dsimp [r, i₀, w]
    split_ifs <;> simp
  obtain ⟨hPos, hBound⟩ := excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR hmid
  refine ⟨hPos, hBound.trans ?_⟩
  rw [hDiag, ← hrEq, ← tsum_mul_left]
  exact hSumm.tsum_le_tsum hPoint (hrsum.mul_left (B ^ 2))

/-- Moving both endpoints of a fixed-stride vacuum contrast forward by
`d` suppresses it by at least the `d`-th power of any upper bound on
the transfer values visible to the mark. The return arm shrinks as well. -/
theorem vacuumArm_shift_le {R t s d : ℕ} {q : ℝ}
    (hvisible : ∀ j, j ≠ physZeroIdx S hβ E →
      0 < sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) →
      transferValue S hβ E j ≤ q) :
    vacuumArm S hβ E f hf R (t + d) s ≤ q ^ d * vacuumArm S hβ E f hf R t s := by
  classical
  let a := transferValue S hβ E
  let i₀ := physZeroIdx S hβ E
  let w (j : physPosIdx S hβ) := sliceMulWeights S hβ f hf j i₀
  let arm (u : ℕ) (j : physPosIdx S hβ) :=
    a j ^ u * (1 - a j ^ s) * (1 - a j ^ (R - (2 * u + s))) * w j
  have hw (j) : 0 ≤ w j := sliceMulWeights_nonneg S hβ f hf j i₀
  have hs : Summable w :=
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ 0))).1
  have hp (j) (n : ℕ) : a j ^ n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (transferValue_nonneg S hβ E j) _,
      pow_le_one₀ (transferValue_nonneg S hβ E j) (transferValue_le_one S hβ E j)⟩
  have hfactor (j) (n : ℕ) : 1 - a j ^ n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (hp j n).2, sub_le_self _ (hp j n).1⟩
  have hsum (u : ℕ) : Summable (arm u) := hs.of_nonneg_of_le
    (fun j => mul_nonneg (mul_nonneg (mul_nonneg (hp j u).1 (hfactor j s).1)
      (hfactor j _).1) (hw j))
    (fun j => mul_le_of_le_one_left (hw j)
      ((mul_le_of_le_one_right (mul_nonneg (hp j u).1 (hfactor j s).1)
        (hfactor j _).2).trans ((mul_le_of_le_one_right (hp j u).1 (hfactor j s).2).trans
          (hp j u).2)))
  have hpoint (j) : arm (t + d) j ≤ q ^ d * arm t j := by
    by_cases hj : j = i₀
    · subst j
      simp [arm, a, i₀, transferValue_vac]
    by_cases hz : w j = 0
    · simp [arm, hz]
    have hx := hvisible j hj (lt_of_le_of_ne (hw j) (Ne.symm hz))
    have hback : 1 - a j ^ (R - (2 * (t + d) + s)) ≤ 1 - a j ^ (R - (2 * t + s)) :=
      sub_le_sub_left (pow_le_pow_of_le_one (transferValue_nonneg S hβ E j)
        (transferValue_le_one S hβ E j) (by omega)) 1
    calc
      arm (t + d) j ≤ a j ^ d * arm t j := by
        calc
          arm (t + d) j ≤ a j ^ (t + d) * (1 - a j ^ s) *
              (1 - a j ^ (R - (2 * t + s))) * w j :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hback (mul_nonneg (hp j _).1 (hfactor j s).1)) (hw j)
          _ = a j ^ d * arm t j := by rw [pow_add]; dsimp only [arm]; ring
      _ ≤ q ^ d * arm t j := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (transferValue_nonneg S hβ E j) hx _)
        (mul_nonneg (mul_nonneg (mul_nonneg (hp j t).1 (hfactor j s).1)
          (hfactor j _).1) (hw j))
  change (∑' j, arm (t + d) j) ≤ q ^ d * ∑' j, arm t j
  rw [← tsum_mul_left]
  exact (hsum (t + d)).tsum_le_tsum hpoint ((hsum t).mul_left (q ^ d))

/-- A periodic equal-stride contrast that decays too slowly after thermal
subtraction certifies an excited mode visible to this same Wilson mark.
`ε` bounds the marked excited diagonal after division by the partition trace. -/
theorem exists_visible_mode_of_shifted_periodic_contrast {R t s d : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hmid : 2 * (t + d) + s ≤ R) {q ε : ℝ} (hq : 0 ≤ q)
    (hthermal : markedExcitedDiagonal S hβ E f hf R ≤
      Zth (physExcitationEnergy S hβ E) (R : ℝ) * ε)
    (hobs : q ^ d * (periodicObservation S β f R ⟨t, by omega⟩ -
        periodicObservation S β f R ⟨t + s, by omega⟩) + ε <
      periodicObservation S β f R ⟨t + d, by omega⟩ -
        periodicObservation S β f R ⟨t + d + s, by omega⟩) :
    ∃ j, j ≠ physZeroIdx S hβ E ∧
      0 < sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) ∧
      q < transferValue S hβ E j := by
  by_contra! h
  let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
  have hR : 2 ≤ R := by omega
  have hZ : 0 < Z :=
    lt_of_lt_of_le zero_lt_one (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have h₁ := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf ht
    (by omega : t + s < R) (by omega : 2 * t + s ≤ R)
  have h₂ := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf
    (by omega : 1 ≤ t + d) (by omega : t + d + s < R) hmid
  have hVac := vacuumArm_shift_le S hβ E f hf (R := R) (t := t) (s := s) (d := d) h
  have hExc₁ := (excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR
    (by omega : 2 * t + s ≤ R)).1
  have hExc₂ := (excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR hmid).2.trans hthermal
  have hscaled := mul_lt_mul_of_pos_left hobs hZ
  rw [mul_add, mul_left_comm Z (q ^ d), h₁, h₂] at hscaled
  have hmul := mul_le_mul_of_nonneg_left hExc₁ (pow_nonneg hq d)
  rw [mul_add] at hscaled
  linarith only [hscaled, hVac, hExc₂, hmul]

/-- Weighted Cauchy–Schwarz controls the marked diagonal by the excited trace
and the fourth-order positive-spectrum column moment of the same mark. -/
theorem markedExcitedDiagonal_sq_le_excZ_mul_columnMoment {R : ℕ} [NeZero R]
    (hR : 2 ≤ R) :
    markedExcitedDiagonal S hβ E f hf R ^ 2 ≤
      excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) *
        ∑' i : physPosIdx S hβ,
          if i = physZeroIdx S hβ E then 0 else
            transferValue S hβ E i ^ R * (col (sliceMulWeights S hβ f hf) i) ^ 2 := by
  classical
  let I := physPosIdx S hβ
  let i₀ := physZeroIdx S hβ E
  let p (i : I) := transferValue S hβ E i ^ R
  let q (i : I) := if i = i₀ then 0 else p i
  let c (i : I) := col (sliceMulWeights S hβ f hf) i
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 := (abs_nonneg (f (fun _ => 1))).trans (hB _)
  have hc0 (i : I) : 0 ≤ c i := tsum_nonneg fun j => sliceMulWeights_nonneg S hβ f hf j i
  have hc1 (i : I) : c i ≤ B ^ 2 := (sliceMulWeights_col_le S hβ f hf hB0 hB i).2
  have hp0 (i : I) : 0 ≤ p i := pow_nonneg (transferValue_nonneg S hβ E i) _
  have hq0 (i : I) : 0 ≤ q i := by
    dsimp [q]
    split_ifs
    · exact le_rfl
    · exact hp0 i
  have hp : Summable p := by
    simpa only [p, transferValue_pow] using (physZth_eq_normalized_seamGauge S hβ E R hR).1
  have hq : Summable q := hp.of_nonneg_of_le hq0 fun i => by
    dsimp [q]
    split_ifs
    · exact hp0 i
    · exact le_rfl
  have hM₁ : Summable (fun i => q i * c i) := (hq.mul_right (B ^ 2)).of_nonneg_of_le
    (fun i => mul_nonneg (hq0 i) (hc0 i))
    (fun i => mul_le_mul_of_nonneg_left (hc1 i) (hq0 i))
  have hM₂ : Summable (fun i => q i * c i ^ 2) := (hq.mul_right ((B ^ 2) ^ 2)).of_nonneg_of_le
    (fun i => mul_nonneg (hq0 i) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc0 i) (hc1 i) 2) (hq0 i))
  let A := ∑' i, q i
  let C := ∑' i, q i * c i
  let D := ∑' i, q i * c i ^ 2
  have hquad (x : ℝ) : 0 ≤ A * (x * x) + (-2 * C) * x + D := by
    have hsum : 0 ≤ ∑' i, (q i * (x - c i) ^ 2) :=
      tsum_nonneg fun i => mul_nonneg (hq0 i) (sq_nonneg _)
    have hExpand (i : I) : q i * (x - c i) ^ 2 =
        q i * (x * x) + (-2 * (q i * c i)) * x + q i * c i ^ 2 := by ring
    simp_rw [hExpand] at hsum
    rw [Summable.tsum_add ((hq.mul_right (x*x)).add ((hM₁.mul_left (-2)).mul_right x)) hM₂,
      Summable.tsum_add (hq.mul_right (x*x)) ((hM₁.mul_left (-2)).mul_right x),
      tsum_mul_right, tsum_mul_right, tsum_mul_left] at hsum
    exact hsum
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hCS : C ^ 2 ≤ A * D := by nlinarith only [hdisc]
  have hCA : markedExcitedDiagonal S hβ E f hf R = C := by
    unfold markedExcitedDiagonal C
    apply tsum_congr
    intro i
    dsimp [q, p, i₀, c]
    split_ifs <;> simp
  have hA : A = excZ (physExcitationEnergy S hβ E) (R : ℝ) i₀ := by
    simp only [A, q, p, excZ, transferValue_pow]
    rfl
  have hD : D = ∑' i : physPosIdx S hβ, if i = i₀ then 0 else p i * (c i)^2 := by
    unfold D
    apply tsum_congr
    intro i
    dsimp [q]
    split_ifs <;> simp
  rw [hCA, ← hA, ← hD]
  exact hCS

/-- The fourth-order column moment is bounded by the coincident fourth
moment of the same mark on the original periodic Wilson cylinder. -/
theorem markedColumnMoment_le_periodicFourth {R : ℕ} [NeZero R] (hR : 2 ≤ R) :
    (∑' i : physPosIdx S hβ, if i = physZeroIdx S hβ E then 0 else
      transferValue S hβ E i ^ R * (col (sliceMulWeights S hβ f hf) i) ^ 2) ≤
      Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β (mulObs S f f) R 0 := by
  classical
  let I := physPosIdx S hβ
  let g := mulObs S f f
  have hg : IsGaugeInvariantObs S g := by
    intro G U
    change f (gaugeAct S G U) * f (gaugeAct S G U) = f U * f U
    rw [hf G U]
  let M := sliceMulPhysOp S f hf
  let N := sliceMulPhysOp S g hg
  let v (i : I) := physEigenvec S hβ i.1
  let c (i : I) := col (sliceMulWeights S hβ f hf) i
  let p (i : I) := Real.exp (-((R : ℝ) * physExcitationEnergy S hβ E i))
  let a (i : I) := if i = physZeroIdx S hβ E then 0 else p i * c i ^ 2
  obtain ⟨B, hB⟩ := f.bounded'
  have hB0 := (abs_nonneg (f (fun _ => 1))).trans (hB _)
  obtain ⟨C, hC⟩ := g.bounded'
  have hC0 := (abs_nonneg (g (fun _ => 1))).trans (hC _)
  have hv (i : I) : ‖v i‖ = 1 := (physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i
  have hcomp (x : physSubspace S) : M (M x) = N x := by
    apply Subtype.ext
    change sliceMulOpL2 S f (sliceMulOpL2 S f x.1) = sliceMulOpL2 S g x.1
    apply Lp.ext
    filter_upwards [sliceMulOpL2_coeFn_ae S f (sliceMulOpL2 S f x.1),
      sliceMulOpL2_coeFn_ae S f x.1, sliceMulOpL2_coeFn_ae S g x.1] with U h1 h2 h3
    rw [h1, h2, h3]
    change f U * (f U * x.1 U) = f U * f U * x.1 U
    ring
  have hcol (i : I) : c i ≤ ‖N (v i)‖ := by
    calc
      _ ≤ ‖M (v i)‖ ^ 2 := (sliceMulWeights_col_le S hβ f hf hB0 hB i).1
      _ = ⟪v i, N (v i)⟫ := by
        rw [← hcomp, ← sliceMulPhysOp_selfAdjoint S f hf, real_inner_self_eq_norm_sq]
      _ ≤ ‖N (v i)‖ := by simpa only [hv i, one_mul] using real_inner_le_norm (v i) (N (v i))
  have hp (i : I) : 0 ≤ p i := (Real.exp_pos _).le
  have hZ := physZth_eq_normalized_seamGauge S hβ E R hR
  let n (i : I) := p i * ‖N (v i)‖ ^ 2
  have hn : Summable n := (hZ.1.mul_right (C ^ 2)).of_nonneg_of_le
    (fun i => mul_nonneg (hp i) (sq_nonneg _)) (fun i => by
      have h := sliceMulPhysOp_norm_le S g hg hC0 hC (v i)
      rw [hv i, mul_one] at h
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (hp i))
  have han (i : I) : a i ≤ n i := by
    dsimp [a, n]
    split_ifs
    · exact mul_nonneg (hp i) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tsum_nonneg fun j => sliceMulWeights_nonneg S hβ f hf j i)
          (hcol i) 2) (hp i)
  have ha : Summable a := hn.of_nonneg_of_le (fun i => by
    dsimp [a]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp i) (sq_nonneg _)) han
  rw [show (∑' i : I, if i = physZeroIdx S hβ E then 0 else
    transferValue S hβ E i ^ R * (col (sliceMulWeights S hβ f hf) i) ^ 2) = ∑' i, a i by
      simp only [a, p, c, transferValue_pow]]
  refine (ha.tsum_le_tsum han hn).trans_eq ?_
  have hEnd := (markedSeamEndpointKernelIntegral_div_r0_eq_perNum_add_ker
    S hβ E g hg hC0 hC R hR).1
  rw [← hEnd]
  unfold periodicObservation
  rw [full4DMarkedPeriodicWilsonIntegral_zero_eq_endpoint S β (mulObs S f f) hg R hR,
    full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral, hZ.2.1]
  have hden : seamGaugeProjectedCyclicKernelIntegral S β R ≠ 0 := by
    have hz := zero_lt_one.trans_le hZ.2.2
    rw [hZ.2.1] at hz
    exact ((div_pos_iff_of_pos_right (pow_pos E.r0_pos R)).mp hz).ne'
  field_simp [E.r0_pos.ne', hden, g]
  rfl

/-- The normalized marked excited diagonal is controlled by
the excited trace fraction and the original-period coincident fourth moment. -/
theorem markedExcitedDiagonal_div_sq_le_excFraction_mul_fourth {R : ℕ} [NeZero R]
    (hR : 2 ≤ R) :
    let e := physExcitationEnergy S hβ E
    let Z := Zth e (R : ℝ)
    (markedExcitedDiagonal S hβ E f hf R / Z)^2 ≤
      (excZ e (R : ℝ) (physZeroIdx S hβ E) / Z) * periodicObservation S β (mulObs S f f) R 0 := by
  intro e Z
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hExc : 0 ≤ excZ e (R : ℝ) (physZeroIdx S hβ E) := by
    unfold excZ
    exact tsum_nonneg fun i => by split_ifs <;> positivity
  have h := (markedExcitedDiagonal_sq_le_excZ_mul_columnMoment S hβ E f hf hR).trans
    (mul_le_mul_of_nonneg_left (markedColumnMoment_le_periodicFourth S hβ E f hf hR) hExc)
  rw [div_pow]
  calc
    _ ≤ (excZ e (R : ℝ) (physZeroIdx S hβ E) *
        (Z * periodicObservation S β (mulObs S f f) R 0)) / Z^2 :=
      div_le_div_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp [hZ.ne']

/-- At a pre-midpoint lag, the normalized thermal contrast is controlled by
the excited trace fraction and the original-period coincident fourth moment. -/
theorem excitedPairContrast_div_sq_le_excFraction_mul_fourth {R t s : ℕ} [NeZero R]
    (hR : 2 ≤ R) (hmid : 2 * t + s ≤ R) :
    let e := physExcitationEnergy S hβ E
    let Z := Zth e (R : ℝ)
    (excitedPairContrast S hβ E f hf R t s / Z)^2 ≤
      (excZ e (R : ℝ) (physZeroIdx S hβ E) / Z) * periodicObservation S β (mulObs S f f) R 0 := by
  intro e Z
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  obtain ⟨hPos, hDiag⟩ := excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR hmid
  exact (pow_le_pow_left₀ (div_nonneg hPos hZ.le) (div_le_div_of_nonneg_right hDiag hZ.le) 2).trans
    (markedExcitedDiagonal_div_sq_le_excFraction_mul_fourth S hβ E f hf hR)

/-- The shifted periodic contrast certifies an excitation below the trial
energy `M` using only the normalized excited trace fraction and the
same-mark coincident fourth moment for its thermal allowance. -/
theorem exists_visible_energy_lt_of_shifted_periodic_contrast {R t s d : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hmid : 2 * (t + d) + s ≤ R) {M ε : ℝ} (hε : 0 ≤ ε)
    (hthermal : (excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) /
        Zth (physExcitationEnergy S hβ E) (R : ℝ)) *
          periodicObservation S β (mulObs S f f) R 0 ≤ ε ^ 2)
    (hobs : Real.exp (-M) ^ d * (periodicObservation S β f R ⟨t, by omega⟩ -
        periodicObservation S β f R ⟨t + s, by omega⟩) + ε <
      periodicObservation S β f R ⟨t + d, by omega⟩ -
        periodicObservation S β f R ⟨t + d + s, by omega⟩) :
    ∃ j, j ≠ physZeroIdx S hβ E ∧
      0 < sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) ∧
      physExcitationEnergy S hβ E j < M := by
  let Z := Zth (physExcitationEnergy S hβ E) (R : ℝ)
  have hR : 2 ≤ R := by omega
  have hZ : 0 < Z := zero_lt_one.trans_le
    (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hsq : (markedExcitedDiagonal S hβ E f hf R / Z) ^ 2 ≤ ε ^ 2 :=
    (markedExcitedDiagonal_div_sq_le_excFraction_mul_fourth S hβ E f hf hR).trans hthermal
  have hdiv : markedExcitedDiagonal S hβ E f hf R / Z ≤ ε := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hε.trans_lt h) hε)
    nlinarith only [hp, hsq]
  have hbudget : markedExcitedDiagonal S hβ E f hf R ≤ Z * ε := by
    rw [mul_comm]
    exact (div_le_iff₀ hZ).mp hdiv
  obtain ⟨j, hj, hw, hq⟩ :=
    exists_visible_mode_of_shifted_periodic_contrast S hβ E f hf ht hmid
      (Real.exp_pos (-M)).le hbudget hobs
  exact ⟨j, hj, hw, neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hq)⟩

/-- Vacuum spectral weight whose stride transfer lies strictly between
the specified endpoints. This is a sum over the actual physical eigenbasis. -/
def vacuumInteriorWeight (t : ℕ) (δ : ℝ) : ℝ :=
  ∑' j : physPosIdx S hβ,
    if δ < transferValue S hβ E j ^ t ∧ transferValue S hβ E j ^ t < 1 - δ then
      sliceMulWeights S hβ f hf j (physZeroIdx S hβ E)
    else 0

private theorem unit_interval_bump_le {x δ : ℝ} (hδ : δ ≤ 1 / 2) :
    x * (1 - x) ≤ δ * (1 - δ) +
      (if δ < x ∧ x < 1 - δ then (1 - 2 * δ)^2 / 4 else 0) := by
  split_ifs with h
  · nlinarith [sq_nonneg (x - 1/2)]
  · have hbound : x ≤ δ ∨ 1 - δ ≤ x := by
      rcases le_or_gt x δ with hxd | hdx
      · exact Or.inl hxd
      · exact Or.inr (le_of_not_gt fun hxu => h ⟨hdx, hxu⟩)
    rcases hbound with hlow | hhigh
    · nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ 1 - δ - x by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (show 0 ≤ x - δ by linarith)]

/-- The same-period coincident marked endpoint and interior vacuum window
bound the stride vacuum arm. This estimate isolates the vacuum argument,
so any independent thermal upper bound can be used with it. -/
theorem vacuumArm_le_strideWindow {R t : ℕ} [NeZero R]
    (hR : 2 ≤ R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    vacuumArm S hβ E f hf R t t ≤
      δ * (1 - δ) * (Zth (physExcitationEnergy S hβ E) (R : ℝ) *
        periodicObservation S β f R 0) +
      ((1 - 2 * δ)^2 / 4) * vacuumInteriorWeight S hβ E f hf t δ := by
  classical
  let a := transferValue S hβ E
  let w := sliceMulWeights S hβ f hf
  let i₀ := physZeroIdx S hβ E
  let coeff := δ * (1 - δ)
  let K := (1 - 2 * δ)^2 / 4
  have hcoeff : 0 ≤ coeff := mul_nonneg hδ0 (by linarith)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hnorm := vacuumNormSq_le_scaled_periodic_zero S hβ E f hf hB0 hB R hR
  have hcol := (sliceMulWeights_col_le S hβ f hf hB0 hB i₀).1
  have hw : ∀ j, 0 ≤ w j i₀ := fun j => sliceMulWeights_nonneg S hβ f hf j i₀
  have hs : Summable (fun j => w j i₀) :=
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ 0))).1
  let window (j : physPosIdx S hβ) :=
    if δ < a j ^ t ∧ a j ^ t < 1 - δ then w j i₀ else 0
  let va (j : physPosIdx S hβ) :=
    (a j ^ t * (1 - a j ^ t) * (1 - a j ^ (R - (2 * t + t)))) * w j i₀
  have hwindow : Summable window := hs.of_nonneg_of_le
    (fun j => by dsimp only [window]; split_ifs <;> first | exact hw j | exact le_rfl)
    (fun j => by dsimp only [window]; split_ifs <;> first | exact le_rfl | exact hw j)
  have hva (j : physPosIdx S hβ) : 0 ≤ va j := by
    have ha0 := transferValue_nonneg S hβ E j
    have ha1 := transferValue_le_one S hβ E j
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (pow_nonneg ha0 _) (sub_nonneg.mpr (pow_le_one₀ ha0 ha1)))
      (sub_nonneg.mpr (pow_le_one₀ ha0 ha1))) (hw j)
  have hpoint (j : physPosIdx S hβ) : va j ≤ coeff * w j i₀ + K * window j := by
    have ha0 := transferValue_nonneg S hβ E j
    have ha1 := transferValue_le_one S hβ E j
    have hb := unit_interval_bump_le (x := a j ^ t) hδ
    have hle : va j ≤ a j ^ t * (1 - a j ^ t) * w j i₀ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (pow_nonneg ha0 _) (sub_nonneg.mpr
          (pow_le_one₀ ha0 ha1))) (sub_le_self _ (pow_nonneg ha0 _))) (hw j)
    refine hle.trans ((mul_le_mul_of_nonneg_right hb (hw j)).trans_eq ?_)
    dsimp only [window, coeff, K]
    split_ifs <;> ring
  have hall := (hs.mul_left coeff).add (hwindow.mul_left K)
  have hVac := (hall.of_nonneg_of_le hva hpoint).tsum_le_tsum hpoint hall
  rw [Summable.tsum_add (hs.mul_left coeff) (hwindow.mul_left K), tsum_mul_left, tsum_mul_left] at hVac
  change vacuumArm S hβ E f hf R t t ≤ coeff * col w i₀ +
    K * vacuumInteriorWeight S hβ E f hf t δ at hVac
  have hnorm' := mul_le_mul_of_nonneg_left (hcol.trans hnorm) hcoeff
  exact hVac.trans (add_le_add_left hnorm' _)

/-- A vacuum window measured at stride k still pays a later vacuum difference.
The factor includes loss from translating the mark, the difference stride,
and the backward part of the same finite period. -/
theorem strideWindow_le_laterVacuumArm {R k t s m : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ht : t ≤ m*k) (hs : k ≤ s) (hreturn : k ≤ R-(2*t+s)) :
    δ^(m+2) * vacuumInteriorWeight S hβ E f hf k δ ≤
      vacuumArm S hβ E f hf R t s := by
  classical
  let x := transferValue S hβ E
  let w (j : physPosIdx S hβ) := sliceMulWeights S hβ f hf j (physZeroIdx S hβ E)
  let W (j : physPosIdx S hβ) := if δ < x j ^ k ∧ x j ^ k < 1 - δ then w j else 0
  let V (j : physPosIdx S hβ) :=
    x j ^ t * (1 - x j ^ s) * (1 - x j ^ (R-(2*t+s))) * w j
  have hw (j : physPosIdx S hβ) : 0 ≤ w j := sliceMulWeights_nonneg S hβ f hf _ _
  have hX (j : physPosIdx S hβ) : x j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨transferValue_nonneg S hβ E j, transferValue_le_one S hβ E j⟩
  have hWs (j : physPosIdx S hβ) : 0 ≤ W j := by
    dsimp only [W]
    split_ifs <;> first | exact hw _ | exact le_rfl
  have hWw (j : physPosIdx S hβ) : W j ≤ w j := by
    dsimp only [W]
    split_ifs <;> first | exact le_rfl | exact hw _
  have hV (j : physPosIdx S hβ) : 0 ≤ V j := by
    obtain ⟨hx₀, hx₁⟩ := hX j
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx₀ _)
      (sub_nonneg.mpr (pow_le_one₀ hx₀ hx₁))) (sub_nonneg.mpr (pow_le_one₀ hx₀ hx₁))) (hw _)
  have hVw (j : physPosIdx S hβ) : V j ≤ w j := by
    obtain ⟨hx₀, hx₁⟩ := hX j
    have hstep (n : ℕ) : 1 - x j ^ n ≤ 1 := sub_le_self _ (pow_nonneg hx₀ _)
    have hsmall₁ : x j ^ t * (1 - x j ^ s) ≤ 1 :=
      (mul_le_of_le_one_right (pow_nonneg hx₀ _) (hstep s)).trans (pow_le_one₀ hx₀ hx₁)
    have hsmall₂ : x j ^ t * (1 - x j ^ s) * (1 - x j ^ (R-(2*t+s))) ≤ 1 :=
      (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hx₀ _)
        (sub_nonneg.mpr (pow_le_one₀ hx₀ hx₁))) (hstep _)).trans hsmall₁
    exact mul_le_of_le_one_left (hw _) hsmall₂
  have hS : Summable w :=
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ 0))).1
  have hpoint (j : physPosIdx S hβ) : δ^(m+2) * W j ≤ V j := by
    by_cases hwin : δ < x j ^ k ∧ x j ^ k < 1 - δ
    · rw [show W j = w j by simp only [W, if_pos hwin]]
      obtain ⟨hx₀, hx₁⟩ := hX j
      have ht₀ : δ ^ m ≤ x j ^ t := by
        refine (pow_le_pow_left₀ hδ hwin.1.le _).trans ?_
        rw [← pow_mul, mul_comm k m]
        exact pow_le_pow_of_le_one hx₀ hx₁ ht
      have hleg (v : ℕ) (hv : k ≤ v) : δ ≤ 1 - x j ^ v := by
        have hpow := (pow_le_pow_of_le_one hx₀ hx₁ hv).trans hwin.2.le
        linarith only [hpow]
      have hfirst := mul_le_mul ht₀ (hleg s hs) hδ (pow_nonneg hx₀ _)
      have hsecond := mul_le_mul hfirst (hleg _ hreturn) hδ
        (mul_nonneg (pow_nonneg hx₀ _) (sub_nonneg.mpr (pow_le_one₀ hx₀ hx₁)))
      rw [pow_add, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsecond (hw j)
    · rw [show W j = 0 by simp only [W, if_neg hwin], mul_zero]
      exact hV _
  have hsW := hS.of_nonneg_of_le hWs hWw
  have hsV := hS.of_nonneg_of_le hV hVw
  simpa only [vacuumInteriorWeight, vacuumArm, ← tsum_mul_left] using
    (hsW.mul_left (δ^(m+2))).tsum_le_tsum hpoint hsV

/-- A finite-period first difference yields a lower bound in an interior
vacuum spectral window after the full-period thermal trace correction.
The interval excludes the vacuum and, for \`δ ≥ 0\`, transfer-null states. -/
theorem periodic_two_stride_vacuum_window {R t : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hmid : 3 * t ≤ R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    Zth (physExcitationEnergy S hβ E) (R : ℝ) *
        (periodicObservation S β f R ⟨t, by omega⟩ -
          periodicObservation S β f R ⟨2 * t, by omega⟩ -
          δ * (1 - δ) * periodicObservation S β f R 0) ≤
      ((1 - 2 * δ)^2 / 4) * vacuumInteriorWeight S hβ E f hf t δ +
        B ^ 2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) := by
  classical
  have hR : 2 ≤ R := by omega
  have hmid' : 2 * t + t ≤ R := by omega
  have hsplit := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf ht
    (by omega : t + t < R) hmid'
  have hVac := vacuumArm_le_strideWindow S hβ E f hf hR hB0 hB hδ0 hδ (t := t)
  have hExc := (excitedPairContrast_le_full_period_trace S hβ E f hf hR hmid' hB0 hB).2
  have hfin : (⟨2 * t, by omega⟩ : Fin R) = ⟨t + t, by omega⟩ := by
    apply Fin.ext
    change 2 * t = t + t
    omega
  rw [hfin, mul_sub, hsplit, ← mul_assoc, mul_comm
    (Zth (physExcitationEnergy S hβ E) (R : ℝ)), mul_assoc]
  change vacuumArm S hβ E f hf R t t + excitedPairContrast S hβ E f hf R t t -
    δ * (1 - δ) * (Zth (physExcitationEnergy S hβ E) (R : ℝ) * periodicObservation S β f R 0) ≤
      ((1 - 2 * δ)^2 / 4) * vacuumInteriorWeight S hβ E f hf t δ +
        B ^ 2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E)
  linarith only [hVac, hExc]


end

end MathIR.YM.SU2PeriodicGlueballVacuumWindow

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.scaled_periodic_difference_eq_vacuumArm_add_excited

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.excitedPairContrast_le_full_period_trace
#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.vacuumArm_le_strideWindow
#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.strideWindow_le_laterVacuumArm
#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.periodic_two_stride_vacuum_window

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.excitedPairContrast_le_markedExcitedDiagonal

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.markedExcitedDiagonal_sq_le_excZ_mul_columnMoment

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.markedColumnMoment_le_periodicFourth

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.excitedPairContrast_div_sq_le_excFraction_mul_fourth

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.markedExcitedDiagonal_div_sq_le_excFraction_mul_fourth

#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.vacuumArm_shift_le
#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.exists_visible_mode_of_shifted_periodic_contrast
#print axioms MathIR.YM.SU2PeriodicGlueballVacuumWindow.exists_visible_energy_lt_of_shifted_periodic_contrast
