import MathIR.Bridge.GramCompression
import MathIR.YM.SU2WilsonSameMarkThermal
import MathIR.YM.SU2PeriodicGlueballVacuumWindow

/-!
# Low-energy Wilson observability from a single-mark time Gram

The entries must be correlations of the same mark on the same spatial slice.
A band truncation constructs the comparison Gram directly from the physical
transfer eigenvectors and pays only their omitted marked spectral weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Filter
open MathIR.Bridge.GramCompression
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonSameMarkThermal
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.BridgeTwoMarkedThermalToVacuum

namespace MathIR.YM.SU2WilsonSpectralGramObservability

noncomputable section

private theorem frobenius_le_of_abs_entry_le {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    ‖A‖ ≤ (m : ℝ) * C := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_sq (show 0 ≤ (m : ℝ) * C by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Real.rpow_two]
  calc
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ ∑ _i : Fin m, ∑ _j : Fin m, C ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hA i j) 2
    _ = ((m : ℝ) * C) ^ 2 := by simp [pow_two, mul_assoc, mul_left_comm, mul_comm]

variable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
variable (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

/-- The physical mark's vacuum-column weights, including the vacuum entry if the mark
has a nonzero ground-state mean. -/
def vacuumWeight (j : physPosIdx S hβ) : ℝ :=
  sliceMulWeights S hβ f hf j (physZeroIdx S hβ E)

/-- The stationary time Gram uses a single mark at summed positive transfer lags. -/
def timeGram {m : ℕ} (n : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[n i + n j] f)

/-- The finite-band features are those of the existing eigenbasis of the actual transfer
operator, with the vacuum-column weight incorporated into each row. -/
def bandFeatures {m : ℕ} (n : Fin m → ℕ) (J : Finset (physPosIdx S hβ)) :
    Matrix J (Fin m) ℝ :=
  fun j i => Real.sqrt (vacuumWeight S hβ E f hf j.1) *
      transferValue S hβ E j.1 ^ (n i)

private theorem weight_nonneg (j : physPosIdx S hβ) :
    0 ≤ vacuumWeight S hβ E f hf j := sliceMulWeights_nonneg S hβ f hf _ _

private theorem value_nonneg (j : physPosIdx S hβ) :
    0 ≤ transferValue S hβ E j := (Real.exp_pos _).le

private theorem value_le_one (j : physPosIdx S hβ) :
    transferValue S hβ E j ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E j))

private theorem weights_summable :
    Summable (vacuumWeight S hβ E f hf) :=
  (physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ (physZeroIdx S hβ E).1))).1

/-- The observed stationary Gram has the exact positive spectral expansion on the same
gauge-invariant Hilbert space as the periodic trace. -/
theorem timeGram_eq_tsum {m : ℕ} (n : Fin m → ℕ) (i j : Fin m)
    (hij : 1 ≤ n i + n j) :
    timeGram S E f n i j =
      ∑' k, transferValue S hβ E k ^ (n i + n j) * vacuumWeight S hβ E f hf k := by
  unfold timeGram
  rw [← vac_sliceMulWeights_eq_doobMoment S hβ E f hf hij]
  unfold vac BridgeTwoMarkedThermalToVacuum.inner
  exact tsum_congr fun k => by rw [transferValue_pow]; rfl

/-- The compressed Gram is the exact finite truncation of the preceding expansion. -/
theorem bandGram_eq_sum {m : ℕ} (n : Fin m → ℕ) (J : Finset (physPosIdx S hβ)) (i j : Fin m) :
    ((bandFeatures S hβ E f hf n J)ᴴ * bandFeatures S hβ E f hf n J) i j =
      ∑ k ∈ J, transferValue S hβ E k ^ (n i + n j) * vacuumWeight S hβ E f hf k := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ k : J, transferValue S hβ E k.1 ^ (n i + n j) *
        vacuumWeight S hβ E f hf k.1 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.conjTranspose_apply, star_trivial, bandFeatures, pow_add]
      rw [show √(vacuumWeight S hβ E f hf k.1) * transferValue S hβ E k.1 ^ n i *
          (√(vacuumWeight S hβ E f hf k.1) * transferValue S hβ E k.1 ^ n j) =
          transferValue S hβ E k.1 ^ n i * transferValue S hβ E k.1 ^ n j *
            (√(vacuumWeight S hβ E f hf k.1))^2 by ring,
        Real.sq_sqrt (weight_nonneg S hβ E f hf k.1)]
    _ = _ := by
      simpa only [tsum_fintype] using
        (Finset.tsum_subtype J (fun k =>
          transferValue S hβ E k ^ (n i + n j) * vacuumWeight S hβ E f hf k))

/-- The entrywise cut error is nonnegative and bounded by a common transfer decay
times the total spectral mark mass outside the selected modes. -/
theorem timeGram_sub_bandGram_entry {m : ℕ} (n : Fin m → ℕ) (J : Finset (physPosIdx S hβ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hJ : ∀ k ∉ J, transferValue S hβ E k ≤ q ∨ vacuumWeight S hβ E f hf k = 0)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i) (i j : Fin m) :
    let H := (bandFeatures S hβ E f hf n J)ᴴ * bandFeatures S hβ E f hf n J
    let d := timeGram S E f n i j - H i j
    0 ≤ d ∧ d ≤ q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k := by
  classical
  dsimp only
  rw [timeGram_eq_tsum S hβ E f hf n i j (by have := hn i; omega), bandGram_eq_sum]
  let F := fun k => transferValue S hβ E k ^ (n i + n j) * vacuumWeight S hβ E f hf k
  let W := vacuumWeight S hβ E f hf
  have hW := weights_summable S hβ E f hf
  have hF0 (k : physPosIdx S hβ) : 0 ≤ F k :=
    mul_nonneg (pow_nonneg (value_nonneg S hβ E k) _) (weight_nonneg S hβ E f hf k)
  have hF : Summable F := hW.of_nonneg_of_le hF0 (fun k =>
    mul_le_of_le_one_left (weight_nonneg S hβ E f hf k)
      (pow_le_one₀ (value_nonneg S hβ E k) (value_le_one S hβ E k)))
  let C := fun k => if k ∈ J then F k else 0
  have hC : Summable C := summable_of_ne_finset_zero (s := J) (fun k hk => by simp [C, hk])
  have hs : ∑' k, C k = ∑ k ∈ J, F k := by
    rw [tsum_eq_sum (s := J) (fun k hk => by simp [C, hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [C, hk]
  have hrem : (∑' k, F k) - ∑ k ∈ J, F k = ∑' k, if k ∈ J then 0 else F k := by
    rw [← hs, ← hF.tsum_sub hC]
    exact tsum_congr fun k => by by_cases hk : k ∈ J <;> simp [C, hk]
  change 0 ≤ (∑' k, F k) - ∑ k ∈ J, F k ∧ _ ≤ _
  rw [hrem]
  constructor
  · exact tsum_nonneg fun k => by by_cases hk : k ∈ J <;> simp [hk, hF0 k]
  · rw [← tsum_mul_left]
    refine ((hF.sub hC).congr (fun k => by by_cases hk : k ∈ J <;> simp [C, hk])).tsum_le_tsum
      (fun k => ?_) (hW.mul_left _)
    by_cases hk : k ∈ J
    · simpa only [if_pos hk] using
        mul_nonneg (pow_nonneg hq0 (2 * t)) (weight_nonneg S hβ E f hf k)
    · rw [if_neg hk]
      rcases hJ k hk with hq | hw
      · have hnij : 2 * t ≤ n i + n j := by have := hn i; have := hn j; omega
        exact mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (value_nonneg S hβ E k) hq _).trans
            (pow_le_pow_of_le_one hq0 hq1 hnij)) (weight_nonneg S hβ E f hf k)
      · simp [F, hw]

private theorem timeGram_lowBand_rank_obstruction {m d : ℕ} (n : Fin m → ℕ)
    (J : Finset (physPosIdx S hβ))
    (hHrank : ((bandFeatures S hβ E f hf n J)ᴴ * bandFeatures S hβ E f hf n J).rank ≤ d)
    (hdm : d ≤ m)
    {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hJ : ∀ k ∉ J, transferValue S hβ E k ≤ q ∨ vacuumWeight S hβ E f hf k = 0)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i) :
    s * Real.sqrt ((m : ℝ) - d) ≤
      (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) +
      ‖timeGram S E f n - s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ := by
  let G := timeGram S E f n
  let B := bandFeatures S hβ E f hf n J
  let H := Bᴴ * B
  have hErr : ‖G - H‖ ≤ (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) := by
    apply frobenius_le_of_abs_entry_le
      (mul_nonneg (pow_nonneg hq0 _) (tsum_nonneg (weight_nonneg S hβ E f hf)))
    intro i j
    have h := timeGram_sub_bandGram_entry S hβ E f hf n J hq0 hq1 hJ ht hn i j
    exact (abs_of_nonneg h.1).trans_le h.2
  have hI := scaled_identity_frobenius_lower_bound
    (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian hHrank hdm hs
  refine hI.trans ?_
  rw [show H - s • (1 : Matrix (Fin m) (Fin m) ℝ) =
    (H - G) + (G - s • (1 : Matrix (Fin m) (Fin m) ℝ)) by abel]
  exact (norm_add_le _ _).trans (add_le_add_left (by rwa [norm_sub_rev H G]) _)

/-- Sister Gram compression applied to the actual Wilson finite-band feature matrix.
The distance of the measured time Gram to a scaled identity leaves an explicit
budget for omitted physical spectral modes. -/
theorem timeGram_lowBand_dimension_obstruction {m d : ℕ} (n : Fin m → ℕ)
    (J : Finset (physPosIdx S hβ)) (hJcard : J.card ≤ d) (hdm : d ≤ m)
    {q s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hJ : ∀ k ∉ J, transferValue S hβ E k ≤ q ∨ vacuumWeight S hβ E f hf k = 0)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i) :
    s * Real.sqrt ((m : ℝ) - d) ≤
      (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) +
      ‖timeGram S E f n - s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ := by
  let B := bandFeatures S hβ E f hf n J
  have hHrank : (Bᴴ * B).rank ≤ d := by
    rw [Matrix.rank_conjTranspose_mul_self]
    exact B.rank_le_card_height.trans (by simpa using hJcard)
  exact timeGram_lowBand_rank_obstruction S hβ E f hf n J hHrank hdm hq0 hq1 hs hJ ht hn

/-- Ratios rather than eigenvector labels are the feature rows for a single
marked time Gram. Degenerate modes contribute to a common row. -/
def bandRatios (J : Finset (physPosIdx S hβ)) : Finset ℝ :=
  J.image (transferValue S hβ E)

private def bandLevelWeight (J : Finset (physPosIdx S hβ)) (x : ℝ) : ℝ :=
  ∑ k ∈ J with transferValue S hβ E k = x, vacuumWeight S hβ E f hf k

private def groupedBandFeatures {m : ℕ} (n : Fin m → ℕ)
    (J : Finset (physPosIdx S hβ)) : Matrix (bandRatios S hβ E J) (Fin m) ℝ :=
  fun x i => Real.sqrt (bandLevelWeight S hβ E f hf J x.1) * x.1 ^ (n i)

private theorem groupedBandGram_eq {m : ℕ} (n : Fin m → ℕ)
    (J : Finset (physPosIdx S hβ)) :
    (groupedBandFeatures S hβ E f hf n J)ᴴ * groupedBandFeatures S hβ E f hf n J =
      (bandFeatures S hβ E f hf n J)ᴴ * bandFeatures S hβ E f hf n J := by
  ext i j
  rw [bandGram_eq_sum, Matrix.mul_apply]
  calc
    _ = ∑ x : bandRatios S hβ E J, x.1 ^ (n i + n j) *
        bandLevelWeight S hβ E f hf J x.1 := by
      apply Finset.sum_congr rfl
      intro x _
      have hW : 0 ≤ bandLevelWeight S hβ E f hf J x.1 :=
        Finset.sum_nonneg fun k _ => weight_nonneg S hβ E f hf k
      simp only [Matrix.conjTranspose_apply, star_trivial, groupedBandFeatures, pow_add]
      rw [show √(bandLevelWeight S hβ E f hf J x.1) * x.1 ^ n i *
          (√(bandLevelWeight S hβ E f hf J x.1) * x.1 ^ n j) =
          x.1 ^ n i * x.1 ^ n j * (√(bandLevelWeight S hβ E f hf J x.1))^2 by ring,
        Real.sq_sqrt hW]
    _ = ∑ x ∈ bandRatios S hβ E J, x ^ (n i + n j) * bandLevelWeight S hβ E f hf J x := by
      simpa only [tsum_fintype] using
        (Finset.tsum_subtype (bandRatios S hβ E J)
          (fun x => x ^ (n i + n j) * bandLevelWeight S hβ E f hf J x))
    _ = _ := by
      unfold bandRatios
      apply Finset.sum_image'
      intro a ha
      unfold bandLevelWeight
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2]

/-- Coincident transfer ratios share a single Gram feature regardless of their
multiplicity. -/
theorem bandGram_rank_le_distinct_ratios {m : ℕ} (n : Fin m → ℕ)
    (J : Finset (physPosIdx S hβ)) :
    ((bandFeatures S hβ E f hf n J)ᴴ * bandFeatures S hβ E f hf n J).rank ≤
      (bandRatios S hβ E J).card := by
  rw [← groupedBandGram_eq S hβ E f hf n J, Matrix.rank_conjTranspose_mul_self]
  simpa using (groupedBandFeatures S hβ E f hf n J).rank_le_card_height

/-- The positive transfer ratios above the threshold which the given mark actually
sees. Weight-zero modes are omitted even if their energies are low. -/
def visibleMarkBand (q : ℝ) : Set (physPosIdx S hβ) :=
  {k | q < transferValue S hβ E k ∧ 0 < vacuumWeight S hβ E f hf k}

theorem visibleMarkBand_finite {q : ℝ} (hq : 0 < q) :
    (visibleMarkBand S hβ E f hf q).Finite := by
  have hqr := mul_pos hq E.r0_pos
  have hlim := (physTransferOpL2_spectral S hβ).2.2.2.2.2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hqr)
  refine ((Finset.range N).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
  intro k hk
  have hv : q < transferValue S hβ E k := hk.1
  rw [transferValue_eq_ratio] at hv
  have hgt := (lt_div_iff₀ E.r0_pos).mp hv
  change k.1 ∈ Finset.range N
  exact Finset.mem_range.mpr (lt_of_not_ge fun hn => (hN _ hn).not_gt hgt)

private theorem omitted_visibleMarkBand_le_or_zero {q : ℝ} (hq : 0 < q)
    {k : physPosIdx S hβ} (hk : k ∉ (visibleMarkBand_finite S hβ E f hf hq).toFinset) :
    transferValue S hβ E k ≤ q ∨ vacuumWeight S hβ E f hf k = 0 := by
  have hkn : ¬(q < transferValue S hβ E k ∧ 0 < vacuumWeight S hβ E f hf k) :=
    fun h => hk ((Set.Finite.mem_toFinset _).mpr h)
  by_cases h : transferValue S hβ E k ≤ q
  · exact Or.inl h
  · exact Or.inr (le_antisymm (not_lt.mp (fun hpos => hkn ⟨lt_of_not_ge h, hpos⟩))
      (weight_nonneg S hβ E f hf k))

/-- A strictly positive certificate margin forces at least `d+1` physically visible
eigenvectors, counted with multiplicity, above the selected transfer threshold. -/
theorem visibleMarkBand_card_gt_of_timeGram_margin {m d : ℕ} (n : Fin m → ℕ)
    (hdm : d ≤ m) {q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i)
    (hmargin : (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) +
      ‖timeGram S E f n - s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ <
      s * Real.sqrt ((m : ℝ) - d)) :
    d < (visibleMarkBand S hβ E f hf q).ncard := by
  let J := (visibleMarkBand_finite S hβ E f hf hq).toFinset
  rw [Set.ncard_eq_toFinset_card _ (visibleMarkBand_finite S hβ E f hf hq)]
  by_contra! hcard
  exact hmargin.not_ge
    (timeGram_lowBand_dimension_obstruction S hβ E f hf n J hcard hdm hq.le hq1 hs
      (fun _ hk => omitted_visibleMarkBand_le_or_zero S hβ E f hf hq hk) ht hn)

/-- A strict stationary Gram margin detects distinct physical transfer ratios with
nonzero total marked weight. This count does not depend on a choice of basis within
an eigenspace. -/
theorem visibleRatioBand_card_gt_of_timeGram_margin {m d : ℕ} (n : Fin m → ℕ)
    (hdm : d ≤ m) {q s : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i)
    (hmargin : (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) +
      ‖timeGram S E f n - s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ <
      s * Real.sqrt ((m : ℝ) - d)) :
    d < (transferValue S hβ E '' visibleMarkBand S hβ E f hf q).ncard := by
  classical
  have hfinite := visibleMarkBand_finite S hβ E f hf hq
  let J := hfinite.toFinset
  rw [Set.ncard_eq_toFinset_card _ (hfinite.image _),
    Set.Finite.toFinset_image (transferValue S hβ E) hfinite (hfinite.image _)]
  by_contra! hcard
  have hRank := (bandGram_rank_le_distinct_ratios S hβ E f hf n J).trans hcard
  exact hmargin.not_ge
    (timeGram_lowBand_rank_obstruction S hβ E f hf n J hRank hdm hq.le hq1 hs
      (fun _ hk => omitted_visibleMarkBand_le_or_zero S hβ E f hf hq hk) ht hn)

/-- The same summed lags measured by the all-links periodic Wilson marked integrals. -/
def periodicTimeGram {m : ℕ} (n : Fin m → ℕ) (R : ℕ) [NeZero R]
    (hR : ∀ i j, n i + n j + 2 ≤ R) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => periodicObservation S β f R ⟨n i + n j, by have := hR i j; omega⟩

theorem excZ_antitone_nat (u v : ℕ) [NeZero u] [NeZero v]
    (hu : 2 ≤ u) (hv : 2 ≤ v) (huv : u ≤ v) :
    excZ (physExcitationEnergy S hβ E) v (physZeroIdx S hβ E) ≤
      excZ (physExcitationEnergy S hβ E) u (physZeroIdx S hβ E) := by
  let e := physExcitationEnergy S hβ E
  let j₀ := physZeroIdx S hβ E
  have hsum (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
      Summable fun i => if i = j₀ then (0 : ℝ) else Real.exp (-((n : ℝ) * e i)) :=
    (physZth_eq_normalized_seamGauge S hβ E n hn).1.of_nonneg_of_le
      (fun _ => by split <;> positivity) (fun _ => by
        split
        · exact (Real.exp_pos _).le
        · exact le_rfl)
  exact (hsum v hv).tsum_le_tsum (fun i => by
    change (if i = j₀ then 0 else Real.exp (-((v : ℝ) * e i))) ≤
      (if i = j₀ then 0 else Real.exp (-((u : ℝ) * e i)))
    by_cases hi : i = j₀
    · simp [hi]
    · simpa only [if_neg hi] using
        (exp_le_exp_of_le (physExcitationEnergy_nonneg S hβ E)
          (by exact_mod_cast huv : (u : ℝ) ≤ v) i)) (hsum u hu)

include hf in
/-- Symmetric periodic Gram versus its stationary limit with one error budget
at the shortest complementary period. The lag and the Wilson mark agree entrywise. -/
theorem periodicTimeGram_sub_timeGram_frobenius_le {m : ℕ} (n : Fin m → ℕ)
    (R U : ℕ) [NeZero R] (hR : 2 * U + 2 ≤ R)
    (h1 : ∀ i, 1 ≤ n i) (hU : ∀ i, n i ≤ U)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ X, |f X| ≤ B) :
    ‖periodicTimeGram S (β := β) f n R (by intro i j; have := hU i; have := hU j; omega) -
        timeGram S E f n‖ ≤
      (m : ℝ) * (B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - 2 * U)
        (physZeroIdx S hβ E) / Zth (physExcitationEnergy S hβ E) R) := by
  have hZ0 : 0 < Zth (physExcitationEnergy S hβ E) R :=
    zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R (by omega)).2.2
  apply frobenius_le_of_abs_entry_le
    (div_nonneg (mul_nonneg (sq_nonneg _) (excZ_nonneg _ _)) hZ0.le)
  intro i j
  have hp := abs_allLinksCorrelation_sub_doobMoment_le S hβ E f hf hB0 hB
    (R := R) (k := n i + n j) (by have := h1 i; omega) (by have := hU i; have := hU j; omega)
  refine hp.trans ?_
  haveI : NeZero (R - 2 * U) := ⟨by omega⟩
  haveI : NeZero (R - (n i + n j)) := ⟨by have := hU i; have := hU j; omega⟩
  have hm := excZ_antitone_nat S hβ E (R - 2 * U) (R - (n i + n j))
    (by omega) (by have := hU i; have := hU j; omega)
    (by have := hU i; have := hU j; omega)
  have hlow : 2 * U ≤ R := by omega
  have hhigh : n i + n j ≤ R := by have := hU i; have := hU j; omega
  rw [Nat.cast_sub hlow, Nat.cast_sub hhigh, Nat.cast_mul, Nat.cast_ofNat] at hm
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) hZ0.le

private theorem timeGram_margin_of_periodicTimeGram_margin
    {m d : ℕ} (n : Fin m → ℕ) (R U : ℕ) [NeZero R]
    (hR : 2 * U + 2 ≤ R) (hU : ∀ i, n i ≤ U)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i)
    {B q s : ℝ} (hB0 : 0 ≤ B) (hB : ∀ X, |f X| ≤ B)
    (hq : 0 ≤ q)
    (hmargin : (m : ℝ) * (q ^ (2 * t) * B ^ 2) +
      (m : ℝ) * (B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - 2 * U)
        (physZeroIdx S hβ E) / Zth (physExcitationEnergy S hβ E) R) +
      ‖periodicTimeGram S (β := β) f n R (by intro i j; have := hU i; have := hU j; omega) -
        s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ < s * Real.sqrt ((m : ℝ) - d)) :
    (m : ℝ) * (q ^ (2 * t) * ∑' k, vacuumWeight S hβ E f hf k) +
      ‖timeGram S E f n - s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ <
      s * Real.sqrt ((m : ℝ) - d) := by
  let G := timeGram S E f n
  let P := periodicTimeGram S (β := β) f n R (by intro i j; have := hU i; have := hU j; omega)
  let A := s • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hmatch := periodicTimeGram_sub_timeGram_frobenius_le S hβ E f hf n R U hR
    (fun i => ht.trans (hn i)) hU hB0 hB
  have hnorm : ‖G - A‖ ≤ ‖P - G‖ + ‖P - A‖ := by
    rw [show G - A = (G - P) + (P - A) by abel]
    simpa only [norm_sub_rev G P] using (norm_add_le (G - P) (P - A))
  have hw : (∑' k, vacuumWeight S hβ E f hf k) ≤ B ^ 2 :=
    (sliceMulWeights_col_le S hβ f hf hB0 hB (physZeroIdx S hβ E)).2
  refine lt_of_le_of_lt ?_ hmargin
  have hweight := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (pow_nonneg hq (2 * t))) (Nat.cast_nonneg m)
  have hg := hnorm.trans (add_le_add_left hmatch ‖P - A‖)
  exact (add_le_add hweight hg).trans_eq (by rw [add_assoc])

/-- A strictly positive measured periodic margin certifies visible physical low-energy
modes after paying the thermal-to-stationary budget and the finite-band truncation. -/
theorem visibleMarkBand_card_gt_of_periodicTimeGram_margin
    {m d : ℕ} (n : Fin m → ℕ) (hdm : d ≤ m) (R U : ℕ) [NeZero R]
    (hR : 2 * U + 2 ≤ R) (hU : ∀ i, n i ≤ U)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i)
    {B q s : ℝ} (hB0 : 0 ≤ B) (hB : ∀ X, |f X| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hmargin : (m : ℝ) * (q ^ (2 * t) * B ^ 2) +
      (m : ℝ) * (B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - 2 * U)
        (physZeroIdx S hβ E) / Zth (physExcitationEnergy S hβ E) R) +
      ‖periodicTimeGram S (β := β) f n R (by intro i j; have := hU i; have := hU j; omega) -
        s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ < s * Real.sqrt ((m : ℝ) - d)) :
    d < (visibleMarkBand S hβ E f hf q).ncard :=
  visibleMarkBand_card_gt_of_timeGram_margin S hβ E f hf n hdm hq hq1 hs ht hn
    (timeGram_margin_of_periodicTimeGram_margin S hβ E f hf n R U hR hU ht hn hB0 hB hq.le hmargin)

/-- The all-links certificate counts distinct transfer ratios after exactly
grouping all equal-eigenvalue contributions. -/
theorem visibleRatioBand_card_gt_of_periodicTimeGram_margin
    {m d : ℕ} (n : Fin m → ℕ) (hdm : d ≤ m) (R U : ℕ) [NeZero R]
    (hR : 2 * U + 2 ≤ R) (hU : ∀ i, n i ≤ U)
    {t : ℕ} (ht : 1 ≤ t) (hn : ∀ i, t ≤ n i)
    {B q s : ℝ} (hB0 : 0 ≤ B) (hB : ∀ X, |f X| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 ≤ s)
    (hmargin : (m : ℝ) * (q ^ (2 * t) * B ^ 2) +
      (m : ℝ) * (B ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - 2 * U)
        (physZeroIdx S hβ E) / Zth (physExcitationEnergy S hβ E) R) +
      ‖periodicTimeGram S (β := β) f n R (by intro i j; have := hU i; have := hU j; omega) -
        s • (1 : Matrix (Fin m) (Fin m) ℝ)‖ < s * Real.sqrt ((m : ℝ) - d)) :
    d < (transferValue S hβ E '' visibleMarkBand S hβ E f hf q).ncard :=
  visibleRatioBand_card_gt_of_timeGram_margin S hβ E f hf n hdm hq hq1 hs ht hn
    (timeGram_margin_of_periodicTimeGram_margin S hβ E f hf n R U hR hU ht hn hB0 hB hq.le hmargin)

/-- Finite arithmetic calibration of a strict two-level Gram margin.
The ratios are one half and one quarter, each of weight one, at lags one and two.
This witness concerns the spectral criterion alone. -/
theorem twoLevelTimeGram_margin :
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    let n : Fin 2 → ℕ := ![1, 2]
    let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ∑ k, x k ^ (n i + n j)
    (1 / 1024 : ℝ) + ‖G - (97 / 256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ <
      (97 / 256 : ℝ) := by
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let n : Fin 2 → ℕ := ![1, 2]
  let G : Matrix (Fin 2) (Fin 2) ℝ := fun i j => ∑ k, x k ^ (n i + n j)
  have hG : G = !![5 / 16, 9 / 64; 9 / 64, 17 / 256] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G, x, n, Fin.sum_univ_two]
  change (1 / 1024 : ℝ) + ‖G - (97 / 256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ <
    (97 / 256 : ℝ)
  have hsq : ‖G - (97 / 256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 =
      (9281 / 65536 : ℝ) := by
    rw [hG, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    norm_num [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Real.rpow_two]
  have h : ‖G - (97 / 256 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ < (387 / 1024 : ℝ) := by
    by_contra! hb
    have hbad := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 387 / 1024) hb 2
    rw [hsq] at hbad
    norm_num at hbad
  linarith only [h]

end

end MathIR.YM.SU2WilsonSpectralGramObservability

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.timeGram_eq_tsum
#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.timeGram_sub_bandGram_entry
#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.timeGram_lowBand_dimension_obstruction

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.visibleMarkBand_card_gt_of_timeGram_margin

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.periodicTimeGram_sub_timeGram_frobenius_le
#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.visibleMarkBand_card_gt_of_periodicTimeGram_margin

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.bandGram_rank_le_distinct_ratios
#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.visibleRatioBand_card_gt_of_timeGram_margin

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.visibleRatioBand_card_gt_of_periodicTimeGram_margin

#print axioms MathIR.YM.SU2WilsonSpectralGramObservability.twoLevelTimeGram_margin
