import MathIR.YM.SU2WilsonSpectralGramObservability
import MathIR.YM.SU2PeriodicBarePlaquetteTransition

/-!
# Two-shift spectral rank of the actual centered Wilson plaquette

The stationary two-by-two determinant detects distinct vacuum-visible
positive transfer ratios. Periodic measurements use the same mark and
the same three summed lags, with explicit thermal perturbations.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonSameMarkThermal
open MathIR.YM.SU2WilsonSpectralGramObservability
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.SU2PeriodicBarePlaquetteTransition
open MathIR.YM.WilsonTimeMomentCertificate
open MathIR.YM.BridgeTwoMarkedThermalToVacuum

namespace MathIR.YM.SU2CenteredPlaquetteHankel

noncomputable section

/-- Determinant of the symmetric two-by-two matrix with consecutive entries. -/
def hankelDet (p₀ p₁ p₂ : ℝ) : ℝ := p₀ * p₂ - p₁ ^ 2

section Weighted

variable {ι : Type*} {a x : ι → ℝ}
variable (ha : ∀ i, 0 ≤ a i) (hx₀ : ∀ i, 0 ≤ x i) (hx₁ : ∀ i, x i ≤ 1)
variable (hsa : Summable a)

include ha hx₀ hx₁ hsa

private theorem weighted_summable (n : ℕ) : Summable fun i => a i * x i ^ n :=
  hsa.of_nonneg_of_le (fun i => mul_nonneg (ha i) (pow_nonneg (hx₀ i) _))
    (fun i => mul_le_of_le_one_right (ha i) (pow_le_one₀ (hx₀ i) (hx₁ i)))

private theorem weighted_centered_summable (c : ℝ) : Summable fun i => a i * (x i - c)^2 := by
  refine (hsa.mul_right ((1 + |c|)^2)).of_nonneg_of_le
    (fun i => mul_nonneg (ha i) (sq_nonneg _)) (fun i => mul_le_mul_of_nonneg_left ?_ (ha i))
  have h : |x i - c| ≤ 1 + |c| := calc
    _ ≤ |x i| + |c| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg (hx₀ i)]; linarith only [hx₁ i]
  rw [← sq_abs (x i - c)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

private theorem weighted_centered_identity (c : ℝ) :
    (∑' i, a i * (x i - c)^2) =
      (∑' i, a i * x i ^ 2) - 2 * c * (∑' i, a i * x i) + c ^ 2 * ∑' i, a i := by
  have hs1 : Summable fun i => a i * x i := by
    simpa only [pow_one] using weighted_summable ha hx₀ hx₁ hsa 1
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (weighted_summable ha hx₀ hx₁ hsa 2).tsum_sub (hs1.mul_left _),
    ← ((weighted_summable ha hx₀ hx₁ hsa 2).sub (hs1.mul_left _)).tsum_add (hsa.mul_left _)]
  exact tsum_congr fun i => by ring

/-- A positive weighted Hankel determinant is equivalent to seeing two distinct
values. Zero mass and repeated values are included in the criterion. -/
theorem weighted_hankelDet_pos_iff :
    0 < hankelDet (∑' i, a i) (∑' i, a i * x i) (∑' i, a i * x i ^ 2) ↔
      ∃ i j, 0 < a i ∧ 0 < a j ∧ x i ≠ x j := by
  let M := ∑' i, a i
  let N := ∑' i, a i * x i
  let Q := ∑' i, a i * x i ^ 2
  change 0 < hankelDet M N Q ↔ _
  have hcenter (c : ℝ) :
      M * (∑' i, a i * (x i - c)^2) = hankelDet M N Q + (N - c * M)^2 := by
    rw [weighted_centered_identity ha hx₀ hx₁ hsa]
    change M * (Q - 2 * c * N + c ^ 2 * M) = _
    unfold hankelDet
    ring
  classical
  constructor
  · intro hdet
    by_contra! h
    by_cases hm : ∃ i, 0 < a i
    · obtain ⟨i, hi⟩ := hm
      have hz : (∑' j, a j * (x j - x i)^2) = 0 := by
        calc
          _ = ∑' _ : ι, (0 : ℝ) := by
            apply tsum_congr
            intro j
            by_cases hj : 0 < a j
            · rw [← h i j hi hj, sub_self]; ring
            · simp [le_antisymm (not_lt.mp hj) (ha j)]
          _ = 0 := tsum_zero
      have hbad := hcenter (x i)
      rw [hz, mul_zero] at hbad
      linarith [sq_nonneg (N - x i * M)]
    · have hzero (i : ι) : a i = 0 := le_antisymm (not_lt.mp fun hi => hm ⟨i, hi⟩) (ha i)
      have hM : M = 0 := by simp [M, hzero]
      have hN : N = 0 := by simp [N, hzero]
      simp [hankelDet, hM, hN] at hdet
  · rintro ⟨i, j, hi, hj, hij⟩
    have hM : 0 < M := hi.trans_le (hsa.le_tsum i fun k _ => ha k)
    let c := N / M
    have hz : N - c * M = 0 := by dsimp [c]; field_simp [hM.ne']; ring
    have hpos : 0 < ∑' k, a k * (x k - c)^2 := by
      have hterm (r : ι) (hr : 0 < a r) (hneq : x r ≠ c) :
          0 < ∑' k, a k * (x k - c)^2 :=
        (mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq))).trans_le
          ((weighted_centered_summable ha hx₀ hx₁ hsa c).le_tsum r
            (fun k _ => mul_nonneg (ha k) (sq_nonneg _)))
      by_cases h : x i = c
      · exact hterm j hj (fun hjc => hij (h.trans hjc.symm))
      · exact hterm i hi h
    have hc := hcenter c
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hc
    rw [← hc]
    exact mul_pos hM hpos

/-- Any two occupied indices contribute a quantitative lower bound. -/
theorem weighted_hankelDet_ge_pair {i j : ι} (hij : i ≠ j) (hi : 0 < a i) :
    a i * a j * (x i - x j)^2 ≤
      hankelDet (∑' k, a k) (∑' k, a k * x k) (∑' k, a k * x k^2) := by
  classical
  let M := ∑' k, a k
  let N := ∑' k, a k * x k
  let Q := ∑' k, a k * x k ^ 2
  let c := N / M
  let W := fun k => a k * (x k - c)^2
  have hM : 0 < M := hi.trans_le (hsa.le_tsum i fun k _ => ha k)
  have hsum : a i + a j ≤ M := by
    simpa [Finset.sum_insert, hij] using (hsa.sum_le_tsum {i,j} (fun k _ => ha k))
  have hw (k : ι) : 0 ≤ W k := mul_nonneg (ha k) (sq_nonneg _)
  have hW : W i + W j ≤ ∑' k, W k := by
    simpa [Finset.sum_insert, hij] using
      ((weighted_centered_summable ha hx₀ hx₁ hsa c).sum_le_tsum {i,j} (fun k _ => hw k))
  have hN : N - c * M = 0 := by dsimp [c]; field_simp [hM.ne']; ring
  have hcenter : M * (∑' k, W k) = hankelDet M N Q := by
    change M * (∑' k, a k * (x k - c)^2) = _
    rw [weighted_centered_identity ha hx₀ hx₁ hsa]
    change M * (Q - 2*c*N + c^2*M) = _
    unfold hankelDet
    calc
      _ = M * Q - N^2 + (N-c*M)^2 := by ring
      _ = _ := by rw [hN]; ring
  have hf : a i * a j * (x i - x j)^2 ≤ (a i + a j) * (W i + W j) := by
    dsimp [W]
    linarith [show (a i + a j) * (a i * (x i - c)^2 + a j * (x j - c)^2) -
      a i * a j * (x i - x j)^2 = (a i * (x i-c) + a j * (x j-c))^2 by ring,
      sq_nonneg (a i * (x i-c) + a j * (x j-c))]
  exact hf.trans ((mul_le_mul hsum hW (add_nonneg (hw i) (hw j)) hM.le).trans_eq hcenter)

/-- If the normalized Hankel determinant exceeds a proposed squared gap,
there are two occupied indices whose values are farther apart than that gap. -/
theorem weighted_hankelDet_exists_pair_gap (d : ℝ) (hd : 0 ≤ d)
    (hgap : (∑' i, a i)^2 * d^2 <
      hankelDet (∑' i, a i) (∑' i, a i * x i) (∑' i, a i * x i ^ 2)) :
    ∃ i j, 0 < a i ∧ 0 < a j ∧ d < |x i - x j| := by
  let M := ∑' i, a i
  let N := ∑' i, a i * x i
  let Q := ∑' i, a i * x i ^ 2
  change M^2 * d^2 < hankelDet M N Q at hgap
  have hpos : 0 < hankelDet M N Q :=
    (mul_nonneg (sq_nonneg M) (pow_nonneg hd 2)).trans_lt hgap
  obtain ⟨i, _, hi, _, _⟩ := (weighted_hankelDet_pos_iff ha hx₀ hx₁ hsa).mp hpos
  have hM : 0 ≤ M := tsum_nonneg ha
  by_contra! hg
  have hbound (j : ι) : a j * (x j - x i)^2 ≤ a j * d^2 := by
    by_cases hj : 0 < a j
    · have hji := hg j i hj hi
      rw [← sq_abs (x j - x i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hji 2) (ha j)
    · rw [le_antisymm (not_lt.mp hj) (ha j), zero_mul, zero_mul]
  have hsum : (∑' j, a j * (x j - x i)^2) ≤ M * d^2 := by
    rw [← tsum_mul_right]
    exact (weighted_centered_summable ha hx₀ hx₁ hsa (x i)).tsum_le_tsum hbound (hsa.mul_right _)
  have hcenter : M * (∑' j, a j * (x j - x i)^2) =
      hankelDet M N Q + (N - x i * M)^2 := by
    rw [weighted_centered_identity ha hx₀ hx₁ hsa]
    change M * (Q - 2 * x i * N + x i ^ 2 * M) = _
    unfold hankelDet
    ring
  have he : M * (∑' j, a j * (x j - x i)^2) ≤ M^2 * d^2 := by
    calc
      _ ≤ M * (M * d^2) := mul_le_mul_of_nonneg_left hsum hM
      _ = _ := by ring
  rw [hcenter] at he
  linarith [sq_nonneg (N - x i * M)]

/-- A positive determinant gives explicit mass in two separated windows.
The windows are on opposite sides of the weighted mean and include their
endpoints. The lower bound applies to the whole window weight. -/
theorem weighted_hankelDet_two_window_mass
    (hM : 0 < ∑' i, a i)
    (hD : 0 < hankelDet (∑' i, a i) (∑' i, a i*x i) (∑' i, a i*x i^2)) :
    let M := ∑' i, a i
    let N := ∑' i, a i*x i
    let D := hankelDet M N (∑' i, a i*x i^2)
    let c := N/M
    let d := D/(4*M^2)
    D/(4*M) ≤ (∑' i, if x i ≤ c-d then a i else 0) ∧
      D/(4*M) ≤ (∑' i, if c+d ≤ x i then a i else 0) := by
  classical
  let M := ∑' i, a i
  let N := ∑' i, a i*x i
  let Q := ∑' i, a i*x i^2
  let D := hankelDet M N Q
  let c := N/M
  let d := D/(4*M^2)
  have hd : 0 ≤ d := div_nonneg hD.le (by positivity)
  have hsN : Summable (fun i => a i*x i) := by
    simpa only [pow_one] using weighted_summable ha hx₀ hx₁ hsa 1
  have hN : 0 ≤ N := tsum_nonneg (fun i => mul_nonneg (ha i) (hx₀ i))
  have hNM : N ≤ M := hsN.tsum_le_tsum
    (fun i => mul_le_of_le_one_right (ha i) (hx₁ i)) hsa
  have hc₀ : 0 ≤ c := div_nonneg hN hM.le
  have hc₁ : c ≤ 1 := (div_le_iff₀ hM).mpr (by simpa only [one_mul] using hNM)
  have hcM : c*M = N := div_mul_cancel₀ _ hM.ne'
  let plus := fun i => a i * max (x i-c) 0
  let minus := fun i => a i * max (c-x i) 0
  have hsp : Summable plus :=
    hsa.of_nonneg_of_le (fun i => mul_nonneg (ha i) (le_max_right _ _))
      (fun i => mul_le_of_le_one_right (ha i) (max_le (by linarith only [hx₁ i,hc₀]) zero_le_one))
  have hsm : Summable minus :=
    hsa.of_nonneg_of_le (fun i => mul_nonneg (ha i) (le_max_right _ _))
      (fun i => mul_le_of_le_one_right (ha i) (max_le (by linarith only [hx₀ i,hc₁]) zero_le_one))
  have hp_eq : (∑' i, plus i) = ∑' i, minus i := by
    apply sub_eq_zero.mp
    rw [← hsp.tsum_sub hsm]
    calc
      _ = tsum (fun i : ι => a i * x i - c * a i) := by
        refine tsum_congr fun i => ?_
        dsimp only [plus, minus]
        by_cases hi : c ≤ x i
        · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi)]
          ring
        · have hi' := (lt_of_not_ge hi).le
          rw [max_eq_right (sub_nonpos.mpr hi'), max_eq_left (sub_nonneg.mpr hi')]
          ring
      _ = N - c*M := by rw [hsN.tsum_sub (hsa.mul_left c), tsum_mul_left]
      _ = 0 := by rw [hcM, sub_self]
  have hv : (∑' i, a i*(x i-c)^2) = D/M := by
    rw [weighted_centered_identity ha hx₀ hx₁ hsa]
    change Q - 2*c*N + c^2*M = D/M
    dsimp only [c, D, hankelDet]
    have hm : M ≠ 0 := hM.ne'
    field_simp [hm]
    ring
  have hp_bound (i : ι) : a i*(x i-c)^2 ≤ plus i + minus i := by
    rw [show plus i+minus i = a i*|x i-c| by
      dsimp only [plus, minus]
      by_cases hi : c ≤ x i
      · rw [max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi),
          abs_of_nonneg (sub_nonneg.mpr hi)]
        ring
      · have hi' := (lt_of_not_ge hi).le
        rw [max_eq_right (sub_nonpos.mpr hi'), max_eq_left (sub_nonneg.mpr hi'),
          abs_of_nonpos (sub_nonpos.mpr hi')]
        ring]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    rw [← sq_abs (x i-c)]
    have ht : |x i-c| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hx₀ i,hc₁], by linarith only [hx₁ i,hc₀]⟩
    nlinarith only [mul_nonneg (abs_nonneg (x i-c)) (sub_nonneg.mpr ht)]
  have hv' := (weighted_centered_summable ha hx₀ hx₁ hsa c).tsum_le_tsum hp_bound (hsp.add hsm)
  rw [hv, hsp.tsum_add hsm, hp_eq] at hv'
  have hm_bound (s : ι → Prop) [DecidablePred s] (g : ι → ℝ) (hg : Summable g)
      (hlo : D/M ≤ 2 * ∑' i, g i)
      (hpt : ∀ i, g i ≤ d*a i + (if s i then a i else 0)) :
      D/(4*M) ≤ ∑' i, if s i then a i else 0 := by
    have hs : Summable (fun i => if s i then a i else 0) := hsa.of_nonneg_of_le
      (fun i => by by_cases hi : s i <;> simp [hi,ha i])
      (fun i => by by_cases hi : s i <;> simp [hi,ha i])
    have ht := hg.tsum_le_tsum hpt ((hsa.mul_left d).add hs)
    rw [(hsa.mul_left d).tsum_add hs, tsum_mul_left] at ht
    have hid : d*M = D/(4*M) := by
      dsimp only [d]
      field_simp [hM.ne']
    rw [hid] at ht
    have hid' : D/M = 4*(D/(4*M)) := by
      field_simp [hM.ne']
    rw [hid'] at hlo
    linarith only [ht,hlo]
  constructor
  · apply hm_bound (fun i => x i ≤ c-d) minus hsm (by linarith only [hv'])
    intro i
    dsimp only [minus]
    by_cases hi : x i ≤ c-d
    · rw [if_pos hi]
      have hh := mul_le_of_le_one_right (ha i)
        (max_le (show c-x i ≤ 1 by linarith only [hc₁,hx₀ i]) zero_le_one)
      linarith only [hh, mul_nonneg hd (ha i)]
    · rw [if_neg hi, add_zero, mul_comm d]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith only [lt_of_not_ge hi]) hd) (ha i)
  · apply hm_bound (fun i => c+d ≤ x i) plus hsp (by rw [hp_eq]; linarith only [hv'])
    intro i
    dsimp only [plus]
    by_cases hi : c+d ≤ x i
    · rw [if_pos hi]
      have hh := mul_le_of_le_one_right (ha i)
        (max_le (show x i-c ≤ 1 by linarith only [hx₁ i,hc₀]) zero_le_one)
      linarith only [hh, mul_nonneg hd (ha i)]
    · rw [if_neg hi, add_zero, mul_comm d]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith only [lt_of_not_ge hi]) hd) (ha i)

/-- Pointwise domination of a summable nonnegative weight by another
preserves the Hankel determinant lower bound with the squared factor.
The minimizing center for the new law may differ from the original mean. -/
theorem weighted_hankelDet_ge_of_weight_domination {b : ι → ℝ} {θ : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hsb : Summable b) (hθ : 0 < θ)
    (hdom : ∀ i, θ*a i ≤ b i) (hMa : 0 < ∑' i, a i) :
    θ^2 * hankelDet (∑' i, a i) (∑' i, a i*x i) (∑' i, a i*x i^2) ≤
      hankelDet (∑' i, b i) (∑' i, b i*x i) (∑' i, b i*x i^2) := by
  let Ma := ∑' i, a i
  let Mb := ∑' i, b i
  let Na := ∑' i, a i*x i
  let Nb := ∑' i, b i*x i
  let Qa := ∑' i, a i*x i^2
  let Qb := ∑' i, b i*x i^2
  let c := Nb/Mb
  have hM : θ*Ma ≤ Mb := by
    rw [← tsum_mul_left]
    exact (hsa.mul_left θ).tsum_le_tsum hdom hsb
  have hMb : 0 < Mb := (mul_pos hθ hMa).trans_le hM
  have hcb : c*Mb = Nb := div_mul_cancel₀ _ hMb.ne'
  let Sa := ∑' i, a i*(x i-c)^2
  let Sb := ∑' i, b i*(x i-c)^2
  have hSa : 0 ≤ Sa := tsum_nonneg fun i => mul_nonneg (ha i) (sq_nonneg _)
  have hS : θ*Sa ≤ Sb := by
    rw [← tsum_mul_left]
    exact ((weighted_centered_summable ha hx₀ hx₁ hsa c).mul_left θ).tsum_le_tsum
      (fun i => by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg (x i-c)))
      (weighted_centered_summable hb hx₀ hx₁ hsb c)
  have haid : Ma*Sa = hankelDet Ma Na Qa + (Na - c*Ma)^2 := by
    unfold Sa
    rw [weighted_centered_identity ha hx₀ hx₁ hsa]
    change Ma*(Qa - 2*c*Na + c^2*Ma) = _
    unfold hankelDet
    ring
  have hbid : Mb*Sb = hankelDet Mb Nb Qb := by
    unfold Sb
    rw [weighted_centered_identity hb hx₀ hx₁ hsb]
    change Mb*(Qb - 2*c*Nb + c^2*Mb) = _
    unfold hankelDet
    rw [show c^2*Mb = c*Nb by rw [pow_two, mul_assoc, hcb]]
    linear_combination -Nb * hcb
  have hA : hankelDet Ma Na Qa ≤ Ma*Sa := by rw [haid]; linarith only [sq_nonneg (Na - c*Ma)]
  calc
    _ ≤ θ^2*(Ma*Sa) := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
    _ = (θ*Ma)*(θ*Sa) := by ring
    _ ≤ Mb*Sb := mul_le_mul hM hS (mul_nonneg hθ.le hSa) hMb.le
    _ = _ := hbid

end Weighted

variable (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)

local notation "Obs" => BoundedMeasurableObs (SpatialConfig S)

/-- The stationary moment of the literal slice observable. -/
def stationaryMoment (f : Obs) (n : ℕ) : ℝ :=
  l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[n] f)

variable (hβ : 0 ≤ β)
variable (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

theorem stationaryMoment_eq (t : ℕ) (ht : 1 ≤ t) :
    stationaryMoment S E f t =
      ∑' r, transferValue S hβ E r ^ t * vacuumWeight S hβ E f hf r := by
  simpa [stationaryMoment, timeGram] using
    timeGram_eq_tsum S hβ E f hf (m := 2) (fun i : Fin 2 => if i = 0 then t else 0)
      0 1 (by simpa using ht)

/-- Two distinct stationary vacuum-visible ratios are equivalent to a strictly
positive determinant at every positive starting lag and strictly positive step. -/
theorem stationaryHankel_pos_iff_distinct {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    0 < hankelDet (stationaryMoment S E f t)
      (stationaryMoment S E f (t + s)) (stationaryMoment S E f (t + 2 * s)) ↔
      ∃ i j : physPosIdx S hβ, 0 < vacuumWeight S hβ E f hf i ∧
        0 < vacuumWeight S hβ E f hf j ∧
          transferValue S hβ E i ≠ transferValue S hβ E j := by
  let x := transferValue S hβ E
  let w := vacuumWeight S hβ E f hf
  let a := fun i => x i ^ t * w i
  let y := fun i => x i ^ s
  have hxp (i : physPosIdx S hβ) : 0 < x i := Real.exp_pos _
  have hx1 (i : physPosIdx S hβ) : x i ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E i))
  have hwp (i : physPosIdx S hβ) : 0 ≤ w i := sliceMulWeights_nonneg S hβ f hf _ _
  have hwa : Summable w := (physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ (physZeroIdx S hβ E).1))).1
  have ha (i : physPosIdx S hβ) : 0 ≤ a i := mul_nonneg (pow_nonneg (hxp i).le _) (hwp i)
  have hsa : Summable a := hwa.of_nonneg_of_le ha
    (fun i => mul_le_of_le_one_left (hwp i) (pow_le_one₀ (hxp i).le (hx1 i)))
  have hay (i : physPosIdx S hβ) : 0 < a i ↔ 0 < w i :=
    ⟨fun h => pos_of_mul_pos_right h (pow_nonneg (hxp i).le _),
      mul_pos (pow_pos (hxp i) _)⟩
  have hyne (i j : physPosIdx S hβ) : y i ≠ y j ↔ x i ≠ x j := by
    constructor
    · exact fun h he => h (congrArg (fun z : ℝ => z ^ s) he)
    · intro h he
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact (pow_lt_pow_left₀ hlt (hxp i).le (by omega : s ≠ 0)).ne he
      · exact (pow_lt_pow_left₀ hgt (hxp j).le (by omega : s ≠ 0)).ne he.symm
  rw [stationaryMoment_eq S E hβ f hf t ht,
    stationaryMoment_eq S E hβ f hf (t+s) (by omega),
    stationaryMoment_eq S E hβ f hf (t+2*s) (by omega)]
  have h1 : (∑' i, x i ^ (t + s) * w i) = ∑' i, a i * y i :=
    tsum_congr fun i => by simp only [a, y, pow_add]; ring
  have h2 : (∑' i, x i ^ (t + 2 * s) * w i) = ∑' i, a i * y i ^ 2 :=
    tsum_congr fun i => by simp only [a, y, pow_add, pow_mul]; ring
  change 0 < hankelDet (∑' i, a i) (∑' i, x i ^ (t+s) * w i)
    (∑' i, x i ^ (t+2*s) * w i) ↔ _
  rw [h1, h2, weighted_hankelDet_pos_iff ha
    (fun i => pow_nonneg (hxp i).le _) (fun i => pow_le_one₀ (hxp i).le (hx1 i)) hsa]
  constructor
  · rintro ⟨i,j,hi,hj,hij⟩
    exact ⟨i,j,(hay i).mp hi,(hay j).mp hj,(hyne i j).mp hij⟩
  · rintro ⟨i,j,hi,hj,hij⟩
    exact ⟨i,j,(hay i).mpr hi,(hay j).mpr hj,(hyne i j).mpr hij⟩

/-- The normalized stationary minor gives a quantitative separation of two
vacuum-visible transfer ratios for the same bounded gauge-invariant mark. -/
theorem stationaryHankel_exists_transfer_gap {t : ℕ} (ht : 1 ≤ t)
    (d : ℝ) (hd : 0 ≤ d)
    (hgap : (stationaryMoment S E f t)^2 * d^2 <
      hankelDet (stationaryMoment S E f t)
        (stationaryMoment S E f (t + 1)) (stationaryMoment S E f (t + 2))) :
    ∃ i j : physPosIdx S hβ, 0 < vacuumWeight S hβ E f hf i ∧
      0 < vacuumWeight S hβ E f hf j ∧
      d < |transferValue S hβ E i - transferValue S hβ E j| := by
  let x := transferValue S hβ E
  let w := vacuumWeight S hβ E f hf
  let a := fun i => x i ^ t * w i
  have hxp (i : physPosIdx S hβ) : 0 < x i := Real.exp_pos _
  have hx1 (i : physPosIdx S hβ) : x i ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E i))
  have hwp (i : physPosIdx S hβ) : 0 ≤ w i := sliceMulWeights_nonneg S hβ f hf _ _
  have hwa : Summable w := (physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ (physZeroIdx S hβ E).1))).1
  have ha (i : physPosIdx S hβ) : 0 ≤ a i := mul_nonneg (pow_nonneg (hxp i).le _) (hwp i)
  have hsa : Summable a := hwa.of_nonneg_of_le ha
    (fun i => mul_le_of_le_one_left (hwp i) (pow_le_one₀ (hxp i).le (hx1 i)))
  have hrewrite (n : ℕ) : stationaryMoment S E f (t + n) = ∑' i, a i * x i ^ n := by
    rw [stationaryMoment_eq S E hβ f hf _ (by omega)]
    exact tsum_congr fun i => by simp only [a, pow_add]; ring
  have h0 : stationaryMoment S E f t = ∑' i, a i := by
    simpa only [Nat.add_zero, pow_zero, mul_one] using hrewrite 0
  rw [h0, hrewrite 1, hrewrite 2] at hgap
  simp only [pow_one] at hgap
  obtain ⟨i, j, hi, hj, hij⟩ :=
    weighted_hankelDet_exists_pair_gap ha (fun k => (hxp k).le) hx1 hsa d hd hgap
  exact ⟨i, j, pos_of_mul_pos_right hi (pow_nonneg (hxp i).le _),
    pos_of_mul_pos_right hj (pow_nonneg (hxp j).le _), hij⟩

/-- The positive stationary minor puts explicit vacuum mass in two intervals
of the same physical transfer column. A mass is a sum of all the marked
weights in its interval. -/
theorem stationaryHankel_two_window_vacuum_mass {t : ℕ} (ht : 1 ≤ t)
    (hD : 0 < hankelDet (stationaryMoment S E f t)
      (stationaryMoment S E f (t+1)) (stationaryMoment S E f (t+2))) :
    let M := stationaryMoment S E f t
    let N := stationaryMoment S E f (t+1)
    let D := hankelDet M N (stationaryMoment S E f (t+2))
    let c := N/M
    let d := D/(4*M^2)
    (D/(4*M) ≤ ∑' i, if transferValue S hβ E i ≤ c-d then
        vacuumWeight S hβ E f hf i else 0) ∧
    (D/(4*M) ≤ ∑' i, if c+d ≤ transferValue S hβ E i then
        vacuumWeight S hβ E f hf i else 0) := by
  let x := transferValue S hβ E
  let w := vacuumWeight S hβ E f hf
  let a := fun i => x i ^ t * w i
  have hxp (i : physPosIdx S hβ) : 0 < x i := Real.exp_pos _
  have hx1 (i : physPosIdx S hβ) : x i ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E i))
  have hwp (i : physPosIdx S hβ) : 0 ≤ w i := sliceMulWeights_nonneg S hβ f hf _ _
  have hwa : Summable w := (physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ (physZeroIdx S hβ E).1))).1
  have ha (i : physPosIdx S hβ) : 0 ≤ a i := mul_nonneg (pow_nonneg (hxp i).le _) (hwp i)
  have haw (i : physPosIdx S hβ) : a i ≤ w i :=
    mul_le_of_le_one_left (hwp i) (pow_le_one₀ (hxp i).le (hx1 i))
  have hsa := hwa.of_nonneg_of_le ha haw
  have hrewrite (n : ℕ) : stationaryMoment S E f (t+n) = ∑' i, a i*x i^n := by
    rw [stationaryMoment_eq S E hβ f hf _ (by omega)]
    exact tsum_congr fun i => by simp only [a, pow_add]; ring
  have h0 : stationaryMoment S E f t = ∑' i, a i := by
    simpa only [Nat.add_zero, pow_zero, mul_one] using hrewrite 0
  let M := ∑' i, a i
  let N := ∑' i, a i*x i
  let D := hankelDet M N (∑' i, a i*x i^2)
  let c := N/M
  let d := D/(4*M^2)
  have hd : 0 < D := by
    rw [h0, hrewrite 1, hrewrite 2] at hD
    simpa only [pow_one, D, M, N] using hD
  have hm : 0 < M := by
    have hn : 0 ≤ M := tsum_nonneg ha
    by_contra! h
    have hz := le_antisymm h hn
    have hh : D ≤ 0 := by
      dsimp only [D, hankelDet]
      rw [hz, zero_mul, zero_sub]
      exact neg_nonpos.mpr (sq_nonneg _)
    exact hd.not_ge hh
  have hh := weighted_hankelDet_two_window_mass ha (fun i => (hxp i).le) hx1 hsa hm hd
  have htail (s : physPosIdx S hβ → Prop) [DecidablePred s] :
      (∑' i, if s i then a i else 0) ≤ ∑' i, if s i then w i else 0 := by
    have hh₁ : Summable (fun i => if s i then a i else 0) :=
      hsa.of_nonneg_of_le (fun i => by by_cases hi : s i <;> simp [hi,ha i])
        (fun i => by by_cases hi : s i <;> simp [hi,ha i])
    have hh₂ : Summable (fun i => if s i then w i else 0) :=
      hwa.of_nonneg_of_le (fun i => by by_cases hi : s i <;> simp [hi,hwp i])
        (fun i => by by_cases hi : s i <;> simp [hi,hwp i])
    exact hh₁.tsum_le_tsum (fun i => by by_cases hi : s i <;> simp [hi,haw i]) hh₂
  dsimp only
  rw [h0, hrewrite 1, hrewrite 2]
  simp only [pow_one]
  exact ⟨hh.1.trans (htail fun i => x i ≤ c-d), hh.2.trans (htail fun i => c+d ≤ x i)⟩

/-- Two visible ratios give rank two for the shifted stationary moment matrix. -/
theorem stationaryHankel_rank_two_of_distinct {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hvisible : ∃ i j : physPosIdx S hβ, 0 < vacuumWeight S hβ E f hf i ∧
        0 < vacuumWeight S hβ E f hf j ∧
        transferValue S hβ E i ≠ transferValue S hβ E j) :
    (!![stationaryMoment S E f t, stationaryMoment S E f (t+s);
        stationaryMoment S E f (t+s), stationaryMoment S E f (t+2*s)] :
          Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![stationaryMoment S E f t, stationaryMoment S E f (t+s);
        stationaryMoment S E f (t+s), stationaryMoment S E f (t+2*s)]
  have hD : 0 < A.det := by
    dsimp [A]
    rw [Matrix.det_fin_two_of]
    simpa only [hankelDet, pow_two] using
      (stationaryHankel_pos_iff_distinct S E hβ f hf ht hs).mpr hvisible
  simpa using Matrix.rank_of_isUnit A
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hD.ne'))

/-- A data-dependent error bound for the determinant, using absolute errors in
the three moments and the absolute values of the measured entries. -/
theorem hankelDet_perturbation {p₀ p₁ p₂ c₀ c₁ c₂ e₀ e₁ e₂ : ℝ}
    (h₀ : |p₀ - c₀| ≤ e₀) (h₁ : |p₁ - c₁| ≤ e₁) (h₂ : |p₂ - c₂| ≤ e₂) :
    |hankelDet p₀ p₁ p₂ - hankelDet c₀ c₁ c₂| ≤
      |p₀| * e₂ + |p₂| * e₀ + e₀ * e₂ + (2 * |p₁| + e₁) * e₁ := by
  let d₀ := p₀ - c₀
  let d₁ := p₁ - c₁
  let d₂ := p₂ - c₂
  have he₀ := (abs_nonneg _).trans h₀
  have he₁ := (abs_nonneg _).trans h₁
  have he₂ := (abs_nonneg _).trans h₂
  have hprod : |p₀ * p₂ - c₀ * c₂| ≤ |p₀| * e₂ + |p₂| * e₀ + e₀ * e₂ := by
    rw [show p₀ * p₂ - c₀ * c₂ = (p₀ * d₂ + p₂ * d₀) - d₀ * d₂ by dsimp [d₀, d₂]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul d₀ d₂]
    apply add_le_add
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul p₀ d₂, abs_mul p₂ d₀]
      exact add_le_add (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    · exact mul_le_mul h₀ h₂ (abs_nonneg _) he₀
  have hsq : |p₁^2 - c₁^2| ≤ (2 * |p₁| + e₁) * e₁ := by
    rw [show p₁^2 - c₁^2 = (2 * p₁ - d₁) * d₁ by dsimp [d₁]; ring, abs_mul]
    apply mul_le_mul _ h₁ (abs_nonneg _) (by positivity)
    have hsum := abs_sub (2 * p₁) d₁
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsum
    exact hsum.trans (add_le_add_right h₁ _)
  unfold hankelDet
  rw [show p₀ * p₂ - p₁ ^ 2 - (c₀ * c₂ - c₁ ^ 2) =
      (p₀ * p₂ - c₀ * c₂) - (p₁ ^ 2 - c₁ ^ 2) by ring]
  exact (abs_sub _ _).trans (add_le_add hprod hsq)

private theorem bareDefect_mem_Icc (p : S.Plaq) (U : SpatialConfig S) :
    barePlaquetteDefect p U ∈ Set.Icc (0 : ℝ) 2 := by
  have h := halfReTr_mem_Icc (plaqHolonomy S U p)
  change 0 ≤ 1 - halfReTr (plaqHolonomy S U p) ∧
    1 - halfReTr (plaqHolonomy S U p) ≤ 2
  constructor <;> linarith [h.1, h.2]

/-- Stationary centering keeps the actual defect within the width-two
range of the uncentered mark. -/
theorem centeredPlaquette_abs_le_two (p : S.Plaq) (U : SpatialConfig S) :
    |centeredBarePlaquetteDefect E p U| ≤ 2 := by
  let d := barePlaquetteDefect p
  let μ := groundStateMeasure E
  have hmean₀ : 0 ≤ ∫ V, d V ∂μ := integral_nonneg (fun V => (bareDefect_mem_Icc S p V).1)
  have hmean₂ : (∫ V, d V ∂μ) ≤ 2 := by
    calc
      _ ≤ ∫ _ : SpatialConfig S, (2 : ℝ) ∂μ :=
        integral_mono (d.integrable _) (integrable_const _) (fun V => (bareDefect_mem_Icc S p V).2)
      _ = 2 := by simp
  change |d U - (∫ V, d V ∂μ) * 1| ≤ _
  rw [mul_one, abs_le]
  constructor <;> linarith [(bareDefect_mem_Icc S p U).1, (bareDefect_mem_Icc S p U).2]

private theorem centeredPlaquette_mean_zero (p : S.Plaq) :
    (∫ U, centeredBarePlaquetteDefect E p U ∂groundStateMeasure E) = 0 := by
  let d := barePlaquetteDefect p
  let c := ∫ U, d U ∂groundStateMeasure E
  change (∫ U, d U - c * 1 ∂groundStateMeasure E) = 0
  simp only [mul_one]
  rw [integral_sub (d.integrable _) (integrable_const c), integral_const,
    probReal_univ, one_smul]
  exact sub_self _

/-- A mean-zero mark has zero vacuum weight on the same physical Hilbert space. -/
theorem stationaryCenteredMark_vacuumWeight_zero
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) :
    vacuumWeight S hβ E f hf (physZeroIdx S hβ E) = 0 := by
  let ψ := psi0Phys S E
  let v := sliceMulPhysOp S f hf ψ
  have hv : ⟪ψ, v⟫ = 0 := by
    rw [Submodule.coe_inner]
    change ⟪obsToL2 S E.ψ0, (sliceMulPhysOp S f hf (psi0Phys S E) : Lp ℝ 2 (sliceHaar S))⟫ = 0
    rw [marked_groundState_eq_Lp, obsToL2_inner]
    have h := doobUnitary_inner E (1 : Obs) f
    have aux : E.ψ0 * (1 : Obs) = E.ψ0 := by
      ext U
      change E.ψ0 U * 1 = _
      exact mul_one _
    rw [aux] at h
    rw [h]
    change (∫ U, 1 * f U ∂groundStateMeasure E) = 0
    simp only [one_mul]
    exact hmean
  have he : physTransferOpL2 S β (physEigenvec S hβ 0) = E.r0 • physEigenvec S hβ 0 := by
    rw [(physTransferOpL2_spectral S hβ).2.2.2.1,
      (physEigenval_zero_eq_r0 S hβ E).1]
  have hvac := physTransferOpL2_r0_eigenspace_simple S hβ E (physEigenvec S hβ 0) he
  unfold vacuumWeight
  rw [vacuumColumnWeight_eq_groundCoeff_sq S hβ E f hf]
  change ⟪physEigenvec S hβ 0, v⟫ ^ 2 = 0
  rw [Submodule.coe_inner] at hv
  rw [hvac, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left]
  change (_ * ⟪(ψ : Lp ℝ 2 (sliceHaar S)), (v : Lp ℝ 2 (sliceHaar S))⟫) ^ 2 = 0
  rw [hv, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The stationary center removes the vacuum component of the plaquette mark. -/
theorem centeredPlaquette_vacuumWeight_zero (p : S.Plaq) :
    vacuumWeight S hβ E (centeredBarePlaquetteDefect E p)
      (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1)
      (physZeroIdx S hβ E) = 0 :=
  stationaryCenteredMark_vacuumWeight_zero S E hβ _ _
    (centeredPlaquette_mean_zero S E p)

/-- The marked contribution of two physical modes at a positive starting time
is quantified at any difference step in physical time. -/
theorem stationaryHankel_ge_pair_at_physical_shift {t s : ℕ} (ht : 1 ≤ t)
    {i j : physPosIdx S hβ} (hij : i ≠ j) (hi : 0 < vacuumWeight S hβ E f hf i)
    {a : ℝ} (hspacing : 0 < a) :
    (transferValue S hβ E i ^ t * vacuumWeight S hβ E f hf i) *
      (transferValue S hβ E j ^ t * vacuumWeight S hβ E f hf j) *
      (Real.exp (-((s : ℝ) * a) * (physExcitationEnergy S hβ E i / a)) -
        Real.exp (-((s : ℝ) * a) * (physExcitationEnergy S hβ E j / a)))^2 ≤
      hankelDet (stationaryMoment S E f t)
        (stationaryMoment S E f (t+s)) (stationaryMoment S E f (t+2*s)) := by
  let x := transferValue S hβ E
  let w := vacuumWeight S hβ E f hf
  let A := fun r => x r ^ t * w r
  let y := fun r => x r ^ s
  have hxp (r : physPosIdx S hβ) : 0 < x r := Real.exp_pos _
  have hx1 (r : physPosIdx S hβ) : x r ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E r))
  have hwp (r : physPosIdx S hβ) : 0 ≤ w r := sliceMulWeights_nonneg S hβ f hf _ _
  have hwa : Summable w := (physTransferOpL2_endpoint_parseval_split S hβ
    (sliceMulPhysOp S f hf (physEigenvec S hβ (physZeroIdx S hβ E).1))).1
  have hA (r : physPosIdx S hβ) : 0 ≤ A r := mul_nonneg (pow_nonneg (hxp r).le _) (hwp r)
  have hsA : Summable A := hwa.of_nonneg_of_le hA
    (fun r => mul_le_of_le_one_left (hwp r) (pow_le_one₀ (hxp r).le (hx1 r)))
  have hpair := weighted_hankelDet_ge_pair hA
    (fun r => pow_nonneg (hxp r).le s) (fun r => pow_le_one₀ (hxp r).le (hx1 r) (n := s)) hsA
    hij (mul_pos (pow_pos (hxp i) t) hi)
  have hratio (r : physPosIdx S hβ) :
      Real.exp (-((s : ℝ) * a) * (physExcitationEnergy S hβ E r / a)) = y r := by
    rw [show -((s : ℝ) * a) * (physExcitationEnergy S hβ E r / a) =
      -((s : ℝ) * physExcitationEnergy S hβ E r) by field_simp [hspacing.ne']]
    exact (transferValue_pow S hβ E r s).symm
  rw [hratio, hratio, stationaryMoment_eq S E hβ f hf t ht,
    stationaryMoment_eq S E hβ f hf (t+s) (by omega),
    stationaryMoment_eq S E hβ f hf (t+2*s) (by omega)]
  have h1 : (∑' r, x r ^ (t + s) * w r) = ∑' r, A r * y r :=
    tsum_congr fun r => by simp only [A, y, pow_add]; ring
  have h2 : (∑' r, x r ^ (t + 2 * s) * w r) = ∑' r, A r * y r ^ 2 :=
    tsum_congr fun r => by simp only [A, y, pow_add, pow_mul]; ring
  change A i * A j * (y i-y j)^2 ≤
    hankelDet (∑' r, A r) (∑' r, x r ^ (t+s) * w r) (∑' r, x r ^ (t+2*s) * w r)
  rw [h1, h2]
  exact hpair

/-- The explicit complementary-arm error for each periodic centered-plaquette entry. -/
def centeredPlaquetteThermalError (R k : ℕ) : ℝ :=
  (2 : ℝ) ^ 2 * excZ (physExcitationEnergy S hβ E) ((R : ℝ) - k) (physZeroIdx S hβ E) /
    Zth (physExcitationEnergy S hβ E) R

/-- A positive vacuum weight of a centered mark occurs at strictly positive energy. -/
theorem physExcitationEnergy_pos_of_centeredMark_weight
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (i : physPosIdx S hβ) (hi : 0 < vacuumWeight S hβ E f hf i) :
    0 < physExcitationEnergy S hβ E i := by
  apply physExcitationEnergy_pos_of_ne_zero S hβ E i
  intro he
  have hie : i = physZeroIdx S hβ E := Subtype.ext he
  rw [hie, stationaryCenteredMark_vacuumWeight_zero S E hβ f hf hmean] at hi
  exact lt_irrefl _ hi

/-- A positive stationary minor of a centered gauge-invariant mark detects
two distinct positive energies in its own physical vacuum column. -/
theorem stationaryCenteredMark_two_excited_of_hankel_pos
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hpos : 0 < hankelDet (stationaryMoment S E f t)
        (stationaryMoment S E f (t+s)) (stationaryMoment S E f (t+2*s))) :
    ∃ i j : physPosIdx S hβ,
      0 < physExcitationEnergy S hβ E i ∧ 0 < physExcitationEnergy S hβ E j ∧
      physExcitationEnergy S hβ E i ≠ physExcitationEnergy S hβ E j ∧
      0 < vacuumWeight S hβ E f hf i ∧ 0 < vacuumWeight S hβ E f hf j := by
  obtain ⟨i,j,hi,hj,hne⟩ := (stationaryHankel_pos_iff_distinct S E hβ f hf ht hs).mp hpos
  refine ⟨i,j,physExcitationEnergy_pos_of_centeredMark_weight S E hβ f hf hmean i hi,
    physExcitationEnergy_pos_of_centeredMark_weight S E hβ f hf hmean j hj,
    fun he => hne ?_,hi,hj⟩
  unfold transferValue
  exact congrArg (fun z : ℝ => Real.exp (-z)) he

/-- A positive stationary minor of the physical centered plaquette detects
two strict positive energies, since the stationary centering kills the vacuum. -/
theorem centeredPlaquette_two_excited_of_stationaryHankel_pos
    (p : S.Plaq) {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hpos :
      let g := centeredBarePlaquetteDefect E p
      0 < hankelDet (stationaryMoment S E g t)
        (stationaryMoment S E g (t+s)) (stationaryMoment S E g (t+2*s))) :
    ∃ i j : physPosIdx S hβ,
      0 < physExcitationEnergy S hβ E i ∧ 0 < physExcitationEnergy S hβ E j ∧
      physExcitationEnergy S hβ E i ≠ physExcitationEnergy S hβ E j ∧
      0 < vacuumWeight S hβ E (centeredBarePlaquetteDefect E p)
        (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) i ∧
      0 < vacuumWeight S hβ E (centeredBarePlaquetteDefect E p)
        (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) j :=
  stationaryCenteredMark_two_excited_of_hankel_pos S E hβ _ _
    (centeredPlaquette_mean_zero S E p) ht hs hpos

/-- A positive stationary minor separates the occupied transfer ratios of
the same centered mark by half the lag-weighted standard deviation. -/
theorem stationaryCenteredMark_transfer_gap_of_hankel_pos
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    {t : ℕ} (ht : 1 ≤ t)
    (hpos : 0 < hankelDet (stationaryMoment S E f t)
      (stationaryMoment S E f (t+1)) (stationaryMoment S E f (t+2))) :
    let M := stationaryMoment S E f t
    let D := hankelDet M (stationaryMoment S E f (t+1)) (stationaryMoment S E f (t+2))
    ∃ i j : physPosIdx S hβ,
      0 < physExcitationEnergy S hβ E i ∧ 0 < physExcitationEnergy S hβ E j ∧
      0 < vacuumWeight S hβ E f hf i ∧ 0 < vacuumWeight S hβ E f hf j ∧
      Real.sqrt D / (2 * M) < |transferValue S hβ E i - transferValue S hβ E j| := by
  let M := stationaryMoment S E f t
  let D := hankelDet M (stationaryMoment S E f (t + 1)) (stationaryMoment S E f (t + 2))
  change 0 < D at hpos
  have hM_nonneg : 0 ≤ M := by
    rw [show M = stationaryMoment S E f t from rfl, stationaryMoment_eq S E hβ f hf t ht]
    exact tsum_nonneg fun i => mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (sliceMulWeights_nonneg S hβ f hf _ _)
  have hM : 0 < M := by
    refine lt_of_le_of_ne hM_nonneg ?_
    intro h
    have hD : D ≤ 0 := by simp [D, hankelDet, ← h, sq_nonneg]
    exact hpos.not_ge hD
  let d := Real.sqrt D / (2 * M)
  have hd : 0 ≤ d := div_nonneg (Real.sqrt_nonneg D) (by positivity)
  have hmargin : M^2 * d^2 < D := by
    have hvalue : M^2 * d^2 = D / 4 := by
      rw [show d = Real.sqrt D / (2 * M) from rfl, div_pow, mul_pow, Real.sq_sqrt hpos.le]
      field_simp [hM.ne']
      norm_num
    rw [hvalue]
    linarith
  obtain ⟨i, j, hi, hj, hij⟩ := stationaryHankel_exists_transfer_gap S E hβ f hf ht d hd hmargin
  exact ⟨i, j, physExcitationEnergy_pos_of_centeredMark_weight S E hβ f hf hmean i hi,
    physExcitationEnergy_pos_of_centeredMark_weight S E hβ f hf hmean j hj, hi, hj, hij⟩

/-- A positive stationary minor separates two actual excited transfer ratios
for the centered bare plaquette by half the standard deviation of the
lag-weighted spectral law. This bound uses the same measured minor and
its own leading moment. -/
theorem centeredPlaquette_transfer_gap_of_stationaryHankel_pos
    (p : S.Plaq) {t : ℕ} (ht : 1 ≤ t)
    (hpos :
      let g := centeredBarePlaquetteDefect E p
      0 < hankelDet (stationaryMoment S E g t)
        (stationaryMoment S E g (t + 1)) (stationaryMoment S E g (t + 2))) :
    let g := centeredBarePlaquetteDefect E p
    let M := stationaryMoment S E g t
    let D := hankelDet M (stationaryMoment S E g (t + 1)) (stationaryMoment S E g (t + 2))
    ∃ i j : physPosIdx S hβ,
      0 < physExcitationEnergy S hβ E i ∧ 0 < physExcitationEnergy S hβ E j ∧
      0 < vacuumWeight S hβ E g (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) i ∧
      0 < vacuumWeight S hβ E g (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) j ∧
      Real.sqrt D / (2 * M) < |transferValue S hβ E i - transferValue S hβ E j| :=
  stationaryCenteredMark_transfer_gap_of_hankel_pos S E hβ _ _
    (centeredPlaquette_mean_zero S E p) ht hpos

/-- Positive measured determinant after thermal correction certifies two distinct
excited energies of the actual centered bare-plaquette vacuum column. -/
theorem centeredPlaquette_two_excited_of_periodicHankel_margin
    (p : S.Plaq) {t s R : ℕ} [NeZero R] (ht : 1 ≤ t) (hs : 1 ≤ s)
    (hR : t + 2*s + 2 ≤ R)
    (hmargin :
      let g := centeredBarePlaquetteDefect E p
      let p₀ := periodicObservation S β g R ⟨t, by omega⟩
      let p₁ := periodicObservation S β g R ⟨t+s, by omega⟩
      let p₂ := periodicObservation S β g R ⟨t+2*s, by omega⟩
      let e₀ := centeredPlaquetteThermalError S E hβ R t
      let e₁ := centeredPlaquetteThermalError S E hβ R (t+s)
      let e₂ := centeredPlaquetteThermalError S E hβ R (t+2*s)
      |p₀| * e₂ + |p₂| * e₀ + e₀ * e₂ + (2 * |p₁| + e₁) * e₁ < hankelDet p₀ p₁ p₂) :
    ∃ i j : physPosIdx S hβ,
      0 < physExcitationEnergy S hβ E i ∧ 0 < physExcitationEnergy S hβ E j ∧
      physExcitationEnergy S hβ E i ≠ physExcitationEnergy S hβ E j ∧
      0 < vacuumWeight S hβ E (centeredBarePlaquetteDefect E p)
        (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) i ∧
      0 < vacuumWeight S hβ E (centeredBarePlaquetteDefect E p)
        (by simpa using centeredBarePlaquetteDefect_gaugeInvariant E p 1) j := by
  let g := centeredBarePlaquetteDefect E p
  have hg : IsGaugeInvariantObs S g := by simpa [g] using centeredBarePlaquetteDefect_gaugeInvariant E p 1
  have hsample (k : ℕ) (hk : 1 ≤ k) (hRk : k + 2 ≤ R) :
      |periodicObservation S β g R ⟨k, by omega⟩ - stationaryMoment S E g k| ≤
        centeredPlaquetteThermalError S E hβ R k := by
    simpa [periodicObservation, stationaryMoment, centeredPlaquetteThermalError] using
      abs_allLinksCorrelation_sub_doobMoment_le S hβ E g hg (B := 2) (by norm_num)
        (centeredPlaquette_abs_le_two S E p) hk hRk
  have h := hankelDet_perturbation (hsample t ht (by omega))
    (hsample (t+s) (by omega) (by omega)) (hsample (t+2*s) (by omega) hR)
  dsimp only at hmargin
  have hpos : 0 < hankelDet (stationaryMoment S E g t)
      (stationaryMoment S E g (t+s)) (stationaryMoment S E g (t+2*s)) :=
    by linarith [(abs_le.mp h).2]
  exact centeredPlaquette_two_excited_of_stationaryHankel_pos S E hβ p ht hs hpos

end

end MathIR.YM.SU2CenteredPlaquetteHankel

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.weighted_hankelDet_pos_iff
#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryHankel_pos_iff_distinct

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.hankelDet_perturbation

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryCenteredMark_vacuumWeight_zero
#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryCenteredMark_two_excited_of_hankel_pos
#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryCenteredMark_transfer_gap_of_hankel_pos
#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.centeredPlaquette_vacuumWeight_zero

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.centeredPlaquette_two_excited_of_periodicHankel_margin

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryHankel_ge_pair_at_physical_shift

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryHankel_rank_two_of_distinct

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryHankel_exists_transfer_gap
#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.centeredPlaquette_transfer_gap_of_stationaryHankel_pos

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.stationaryHankel_two_window_vacuum_mass

#print axioms MathIR.YM.SU2CenteredPlaquetteHankel.weighted_hankelDet_ge_of_weight_domination
