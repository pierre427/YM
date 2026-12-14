import NovemberBridge.WilsonMarkedShorterPeriod

/-!
# Relative marked pressure for the Wilson first difference

Keep the long-period partition in the denominator and subtract the long
marked numerator from the shortened one. The stationary incoming row
cancels exactly. Dividing the resulting increment by the Boltzmann
increment gives a bound for the marked transition window.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonMarkedPressureIncrement

open ReflectedSlabTransferTrace
open WilsonThermalTransitionWindow
open WilsonMarkedShorterPeriod

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

private theorem summable_marked (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun i => D.ρ i ^ p * D.inner d i) :=
  ((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
    (fun i => mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i))
    (fun i => mul_le_mul_of_nonneg_left (D.inner_le d i) (D.pow_nonneg' i p))

private theorem summable_excitedMarked (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow d i) :=
  (summable_marked D d hp).of_nonneg_of_le
    (D.ite_nonneg (fun i => mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i)))
    (fun i => (D.ite_le (fun i => mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i)) i).trans
      (mul_le_mul_of_nonneg_left (D.exRow_le_inner d i) (D.pow_nonneg' i p)))

/-- Shortening the incoming leg keeps the original denominator. This
increment uses precisely the same mark and outgoing distance in both terms. -/
def markedShorteningExcess (p d m : ℕ) (Z : ℝ) : ℝ :=
  (D.numer p d - D.numer (p + m) d) / Z

/-- A finite normalized increment of the marked trace controls the high
incoming block at any chosen cutoff. The unchanged vacuum row contributes
zero, and the remaining low incoming block stays exactly at the long period. -/
theorem highIncoming_mul_le_markedShorteningExcess {p d m : ℕ} (hp : 2 ≤ p)
    {Z cap : ℝ} (hZ : 0 ≤ Z) (hc0 : 0 ≤ cap) (hc1 : cap ≤ 1) :
    (1 - cap ^ m) * ((D.bss (p + m) d - lowIncoming D (p + m) d cap) / Z) ≤
      cap ^ m * markedShorteningExcess D p d m Z := by
  let B (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ (p + m) * D.exRow d i
  let Low (i : ι) := if i = D.i₀ then 0 else if cap < D.ρ i
    then D.ρ i ^ (p + m) * D.exRow d i else 0
  have hc : 0 ≤ cap ^ m := pow_nonneg hc0 _
  have hc' : 0 ≤ 1 - cap ^ m := sub_nonneg.mpr (pow_le_one₀ hc0 hc1)
  have hp' : 2 ≤ p + m := by omega
  have hweight (i : ι) := mul_nonneg (D.pow_nonneg' i (p + m)) (D.exRow_nonneg d i)
  have hrow (i : ι) :
      (1 - cap ^ m) * (B i - Low i) ≤
      cap ^ m * (D.ρ i ^ p * D.inner d i - D.ρ i ^ (p + m) * D.inner d i) := by
    by_cases hi : i = D.i₀
    · simp [B, Low, hi, D.ρ_i₀]
    by_cases hlow : cap < D.ρ i
    · simp only [B, Low, if_neg hi, if_pos hlow, sub_self, mul_zero]
      apply mul_nonneg hc
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (D.ρ_nonneg i) (D.ρ_le_one i) (by omega)) (D.inner_nonneg d i))
    simp only [B, Low, if_neg hi, if_neg hlow, sub_zero]
    have hu : 0 ≤ D.ρ i ^ p * D.inner d i :=
      mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i)
    have hpow := pow_le_pow_left₀ (D.ρ_nonneg i) (le_of_not_gt hlow) m
    calc
      _ ≤ (1 - cap ^ m) * (D.ρ i ^ (p + m) * D.inner d i) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (D.exRow_le_inner d i) (D.pow_nonneg' i _)) hc'
      _ ≤ _ := by
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left hpow hu]
  have he : Summable B := summable_excitedMarked D d hp'
  have hlo : Summable Low := he.of_nonneg_of_le
    (fun i => by unfold Low; split_ifs <;> first | exact le_rfl | exact hweight i)
    (fun i => by unfold B Low; split_ifs <;> first | exact le_rfl | exact hweight i)
  have hs := summable_marked D d hp
  have hl := summable_marked D d hp'
  have h := ((he.sub hlo).mul_left _).tsum_le_tsum hrow ((hs.sub hl).mul_left _)
  simp only [tsum_mul_left, Summable.tsum_sub he hlo, Summable.tsum_sub hs hl] at h
  simpa only [B, Low, lowIncoming, markedShorteningExcess, SpectralPairData.bss,
    SpectralPairData.numer, mul_div_assoc] using div_le_div_of_nonneg_right h hZ

/-- At the transfer gap cutoff all excited incoming rows are high. -/
theorem excitedBlock_mul_gap_le_markedShorteningExcess {p d m : ℕ} (hp : 2 ≤ p)
    {Z : ℝ} (hZ : 0 ≤ Z) :
    (1 - D.q ^ m) * (D.bss (p + m) d / Z) ≤
      D.q ^ m * markedShorteningExcess D p d m Z := by
  have h := highIncoming_mul_le_markedShorteningExcess D hp hZ D.q_nonneg D.q_le_one
    (d := d) (m := m)
  rw [lowIncoming_eq_zero_of_cap D _ _ D.gap, sub_zero] at h
  exact h

/-- With a positive time shortening, the signed transition window pays only
the corresponding relative marked increment. -/
theorem window_le_markedShorteningExcess {L p d m : ℕ} (hp : 2 ≤ p)
    (hL : L - d = p + m) {Z : ℝ} (hZ : 0 ≤ Z) (hq : D.q ^ m < 1) :
    transitionWindow D L d Z ≤
      D.q ^ m / (1 - D.q ^ m) * markedShorteningExcess D p d m Z := by
  have hx := transitionWindow_le_excitedBlock D (show 2 ≤ L - d by omega) hZ
  rw [hL] at hx
  have h := (mul_le_mul_of_nonneg_left hx (sub_pos.mpr hq).le).trans
    (excitedBlock_mul_gap_le_markedShorteningExcess D hp hZ (d := d) (m := m))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hq)]
  rwa [mul_comm (transitionWindow D L d Z)]


/-- Extending the incoming leg pays the high part of the original marked
row by its loss on extension. Both terms use the original partition. -/
theorem highIncoming_mul_le_markedExtensionLoss {p d m : ℕ} (hp : 2 ≤ p)
    {Z cap : ℝ} (hZ : 0 ≤ Z) (hc0 : 0 ≤ cap) (hc1 : cap ≤ 1) :
    (1 - cap ^ m) * ((D.bss p d - lowIncoming D p d cap) / Z) ≤
      markedShorteningExcess D p d m Z := by
  let B (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow d i
  let Low (i : ι) := if i = D.i₀ then 0 else if cap < D.ρ i then D.ρ i ^ p * D.exRow d i else 0
  let a (i : ι) := D.ρ i ^ p * D.inner d i
  let b (i : ι) := D.ρ i ^ (p+m) * D.inner d i
  have hc : 0 ≤ 1 - cap^m := sub_nonneg.mpr (pow_le_one₀ hc0 hc1)
  have hB₀ (i : ι) : 0 ≤ B i := by
    dsimp only [B]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i)
  have ha (i : ι) : 0 ≤ a i := mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i)
  have hloss (i : ι) : a i - b i = (1 - (D.ρ i)^m) * a i := by
    dsimp only [a, b]
    rw [pow_add]
    ring
  have hrow (i : ι) : (1-cap^m)*(B i-Low i) ≤ a i-b i := by
    rw [hloss]
    by_cases hi : i = D.i₀
    · subst i
      simp [B, Low, D.ρ_i₀]
    by_cases hlow : cap < D.ρ i
    · simp only [Low, B, if_neg hi, if_pos hlow, sub_self, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (D.ρ_nonneg i) (D.ρ_le_one i))) (ha i)
    have hpow := pow_le_pow_left₀ (D.ρ_nonneg i) (le_of_not_gt hlow) m
    have hBa : B i ≤ a i := by
      simp only [B, if_neg hi, a]
      exact mul_le_mul_of_nonneg_left (D.exRow_le_inner d i) (D.pow_nonneg' i p)
    simp only [Low, if_neg hi, if_neg hlow, sub_zero]
    exact (mul_le_mul_of_nonneg_left hBa hc).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) (ha i))
  have he : Summable B := summable_excitedMarked D d hp
  have hlo : Summable Low := he.of_nonneg_of_le
    (fun i => by dsimp only [Low]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
    (fun i => by dsimp only [Low, B]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
  have hs : Summable a := summable_marked D d hp
  have ht : Summable b := summable_marked D d (by omega)
  have h := ((he.sub hlo).mul_left _).tsum_le_tsum hrow (hs.sub ht)
  simp only [tsum_mul_left, he.tsum_sub hlo, hs.tsum_sub ht] at h
  simpa only [B, Low, a, b, lowIncoming, markedShorteningExcess, SpectralPairData.bss,
    SpectralPairData.numer, mul_div_assoc] using div_le_div_of_nonneg_right h hZ

theorem markedExtensionLoss_bounds {p d m : ℕ} (hp : 2 ≤ p) {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ markedShorteningExcess D p d m Z ∧
      markedShorteningExcess D p d m Z ≤ D.numer p d / Z := by
  have hs := summable_marked D d hp
  have ht := summable_marked D d (p := p+m) (by omega)
  have ht_le : D.numer (p+m) d ≤ D.numer p d := ht.tsum_le_tsum (fun i =>
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (D.ρ_nonneg i) (D.ρ_le_one i) (by omega)) (D.inner_nonneg d i)) hs
  exact ⟨div_nonneg (sub_nonneg.mpr ht_le) hZ,
    div_le_div_of_nonneg_right (sub_le_self _ (D.numer_nonneg (by omega) d)) hZ⟩

#print axioms highIncoming_mul_le_markedExtensionLoss
#print axioms markedExtensionLoss_bounds


/-- The quadratic loss uses three marked periods with the original
normalization. Each row pays the square of its one-extension loss. -/
def markedQuadraticExtensionLoss (p d m : ℕ) (Z : ℝ) : ℝ :=
  2 * markedShorteningExcess D p d m Z - markedShorteningExcess D p d (2*m) Z

private theorem markedQuadraticExtensionLoss_eq_sum {p d m : ℕ} (hp : 2 ≤ p) (Z : ℝ) :
    markedQuadraticExtensionLoss D p d m Z =
      (∑' i, D.ρ i^p * D.inner d i * (1-D.ρ i^m)^2) / Z := by
  let W (n : ℕ) (i : ι) := D.ρ i^n * D.inner d i
  have h₀ : Summable (W p) := summable_marked D d hp
  have h₁ : Summable (W (p+m)) := summable_marked D d (by omega)
  have h₂ : Summable (W (p+2*m)) := summable_marked D d (by omega)
  have he : (fun i => W p i - 2*W (p+m) i+W (p+2*m) i) =
      fun i => D.ρ i^p * D.inner d i * (1-D.ρ i^m)^2 := by
    funext i
    dsimp only [W]
    rw [pow_add (D.ρ i) p m, pow_add (D.ρ i) p (2*m), pow_mul (D.ρ i) 2 m]
    rw [show (D.ρ i^2)^m = (D.ρ i^m)^2 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    ring
  rw [← he, ((h₀.sub (h₁.mul_left 2))).tsum_add h₂, h₀.tsum_sub (h₁.mul_left 2),
    tsum_mul_left]
  unfold markedQuadraticExtensionLoss markedShorteningExcess SpectralPairData.numer W
  ring

/-- High incoming rows pay at least the squared cutoff loss, while a
soft or nearly stationary incoming row only contributes quadratically. -/
theorem highIncoming_mul_sq_le_markedQuadraticExtensionLoss {p d m : ℕ} (hp : 2 ≤ p)
    {Z cap : ℝ} (hZ : 0 ≤ Z) (hc0 : 0 ≤ cap) (hc1 : cap ≤ 1) :
    (1-cap^m)^2 * ((D.bss p d - lowIncoming D p d cap)/Z) ≤
      markedQuadraticExtensionLoss D p d m Z := by
  let B (i : ι) := if i = D.i₀ then 0 else D.ρ i^p * D.exRow d i
  let Low (i : ι) := if i = D.i₀ then 0 else if cap < D.ρ i
    then D.ρ i^p * D.exRow d i else 0
  let A (i : ι) := D.ρ i^p * D.inner d i
  let T (i : ι) := A i * (1-D.ρ i^m)^2
  have hc : 0 ≤ 1-cap^m := sub_nonneg.mpr (pow_le_one₀ hc0 hc1)
  have hA (i : ι) : 0 ≤ A i := mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i)
  have hT0 (i : ι) : 0 ≤ T i := mul_nonneg (hA i) (sq_nonneg _)
  have hrow (i : ι) : (1-cap^m)^2 * (B i - Low i) ≤ T i := by
    by_cases hi : i = D.i₀
    · simpa [B, Low, hi] using hT0 i
    by_cases hlow : cap < D.ρ i
    · simpa [B, Low, hi, hlow] using hT0 i
    have hpwr := pow_le_pow_left₀ (D.ρ_nonneg i) (le_of_not_gt hlow) m
    have hsq := pow_le_pow_left₀ hc (sub_le_sub_left hpwr 1) 2
    have hBA : D.ρ i^p * D.exRow d i ≤ A i :=
      mul_le_mul_of_nonneg_left (D.exRow_le_inner d i) (D.pow_nonneg' i p)
    simp only [B, Low, if_neg hi, if_neg hlow, sub_zero]
    rw [mul_comm]
    exact mul_le_mul hBA hsq (sq_nonneg _) (hA i)
  have hT : Summable T := (summable_marked D d hp).of_nonneg_of_le hT0 (fun i =>
    mul_le_of_le_one_right (hA i)
      (pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (D.ρ_nonneg i) (D.ρ_le_one i)))
        (sub_le_self _ (D.pow_nonneg' i m))))
  have hB : Summable B := summable_excitedMarked D d hp
  have hL : Summable Low := hB.of_nonneg_of_le
    (fun i => by dsimp only [Low]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
    (fun i => by dsimp only [Low, B]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
  have h := ((hB.sub hL).mul_left _).tsum_le_tsum hrow hT
  simp only [tsum_mul_left, hB.tsum_sub hL] at h
  rw [markedQuadraticExtensionLoss_eq_sum D hp]
  simpa only [B, Low, A, T, lowIncoming, SpectralPairData.bss, mul_div_assoc] using
    div_le_div_of_nonneg_right h hZ

#print axioms highIncoming_mul_sq_le_markedQuadraticExtensionLoss


/-- The extension polynomial kills the stationary row and one chosen
soft incoming ratio. Every period retains the original normalization. -/
def markedCenteredExtensionLoss (p d m : ℕ) (Z center : ℝ) : ℝ :=
  (center^2+2*center) * markedShorteningExcess D p d m Z -
    (1+2*center) * markedShorteningExcess D p d (2*m) Z +
    markedShorteningExcess D p d (3*m) Z

omit [DecidableEq ι] in
private theorem markedCenteredExtensionLoss_eq_sum {p d m : ℕ}
    (hp : 2 ≤ p) (Z center : ℝ) :
    markedCenteredExtensionLoss D p d m Z center =
      (∑' i, D.ρ i^p * D.inner d i * ((1-D.ρ i^m) * (D.ρ i^m-center)^2)) / Z := by
  classical
  let W (n : ℕ) (i : ι) := D.ρ i^n * D.inner d i
  have h₀ : Summable (W p) := summable_marked D d hp
  have h₁ : Summable (W (p+m)) := summable_marked D d (by omega)
  have h₂ : Summable (W (p+2*m)) := summable_marked D d (by omega)
  have h₃ : Summable (W (p+3*m)) := summable_marked D d (by omega)
  let a := center^2+2*center
  let b := 1+2*center
  have he : (fun i => a*(W p i-W (p+m) i) - b*(W p i-W (p+2*m) i) +
        (W p i-W (p+3*m) i)) =
      fun i => D.ρ i^p * D.inner d i * ((1-D.ρ i^m) * (D.ρ i^m-center)^2) := by
    funext i
    dsimp only [W, a, b]
    rw [pow_add, pow_add, pow_add, Nat.mul_comm 2 m, Nat.mul_comm 3 m,
      pow_mul (D.ρ i) m 2, pow_mul (D.ρ i) m 3]
    ring
  rw [← he, (((h₀.sub h₁).mul_left a).sub ((h₀.sub h₂).mul_left b)).tsum_add (h₀.sub h₃),
    ((h₀.sub h₁).mul_left a).tsum_sub ((h₀.sub h₂).mul_left b),
    tsum_mul_left, tsum_mul_left, h₀.tsum_sub h₁, h₀.tsum_sub h₂, h₀.tsum_sub h₃]
  unfold markedCenteredExtensionLoss markedShorteningExcess SpectralPairData.numer W a b
  ring

private theorem centeredExtensionKernel_bounds (x center : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hc : 0 ≤ center) (hc₁ : center ≤ 1) :
    0 ≤ (1-x)*(x-center)^2 ∧ (1-x)*(x-center)^2 ≤ 1-x := by
  have ha : |x-center| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : (x-center)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) ha
  exact ⟨mul_nonneg (sub_nonneg.mpr hx₁) (sq_nonneg _),
    mul_le_of_le_one_right (sub_nonneg.mpr hx₁) hs⟩

/-- Rows at or above the incoming energy threshold pay the centered
extension loss at the threshold. The selected soft root lies strictly
above the threshold in the survival-ratio coordinate. -/
theorem highIncoming_mul_le_markedCenteredExtensionLoss {p d m : ℕ} (hp : 2 ≤ p)
    {Z cap center : ℝ} (hZ : 0 ≤ Z) (hc0 : 0 ≤ cap) (hc1 : cap ≤ 1)
    (hcenter : cap^m ≤ center) (hcenter₁ : center ≤ 1) :
    (1-cap^m)*(center-cap^m)^2*((D.bss p d - lowIncoming D p d cap)/Z) ≤
      markedCenteredExtensionLoss D p d m Z center := by
  let B (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow d i
  let Low (i : ι) := if i = D.i₀ then 0 else if cap < D.ρ i
    then D.ρ i^p * D.exRow d i else 0
  let A (i : ι) := D.ρ i^p * D.inner d i
  let x (i : ι) := D.ρ i^m
  let T (i : ι) := A i * ((1-x i)*(x i-center)^2)
  let c := (1-cap^m)*(center-cap^m)^2
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc0 hc1)) (sq_nonneg _)
  have hA (i : ι) : 0 ≤ A i := mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i)
  have hx (i : ι) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨D.pow_nonneg' i m, pow_le_one₀ (D.ρ_nonneg i) (D.ρ_le_one i)⟩
  have hb (i : ι) := centeredExtensionKernel_bounds (x i) center (hx i).1 (hx i).2
    ((pow_nonneg hc0 _).trans hcenter) hcenter₁
  have hT0 (i : ι) : 0 ≤ T i := mul_nonneg (hA i) (hb i).1
  have hrow (i : ι) : c*(B i-Low i) ≤ T i := by
    by_cases hi : i = D.i₀
    · simpa [B, Low, hi] using hT0 i
    by_cases hlow : cap < D.ρ i
    · simpa [B, Low, hi, hlow] using hT0 i
    have hpower : x i ≤ cap^m :=
      pow_le_pow_left₀ (D.ρ_nonneg i) (le_of_not_gt hlow) m
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hcenter) (sub_le_sub_left hpower center) 2
    have hcT : c ≤ (1-x i)*(x i-center)^2 := by
      rw [show (x i-center)^2 = (center-x i)^2 by ring]
      exact mul_le_mul (sub_le_sub_left hpower 1) hsq (sq_nonneg _) (sub_nonneg.mpr (hx i).2)
    have hBA : D.ρ i^p * D.exRow d i ≤ A i :=
      mul_le_mul_of_nonneg_left (D.exRow_le_inner d i) (D.pow_nonneg' i p)
    simp only [B, Low, if_neg hi, if_neg hlow, sub_zero]
    change _ ≤ A i * ((1-x i)*(x i-center)^2)
    rw [mul_comm (A i)]
    exact mul_le_mul hcT hBA (mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i)) (hb i).1
  have hT : Summable T := (summable_marked D d hp).of_nonneg_of_le hT0 (fun i =>
    mul_le_of_le_one_right (hA i) ((hb i).2.trans (sub_le_self _ (hx i).1)))
  have hB : Summable B := summable_excitedMarked D d hp
  have hL : Summable Low := hB.of_nonneg_of_le
    (fun i => by dsimp only [Low]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
    (fun i => by dsimp only [Low, B]; split_ifs <;> first | exact le_rfl |
      exact mul_nonneg (D.pow_nonneg' i p) (D.exRow_nonneg d i))
  have h := ((hB.sub hL).mul_left _).tsum_le_tsum hrow hT
  simp only [tsum_mul_left, hB.tsum_sub hL] at h
  rw [markedCenteredExtensionLoss_eq_sum D hp]
  simpa only [B, Low, A, T, x, c, lowIncoming, SpectralPairData.bss, mul_div_assoc] using
    div_le_div_of_nonneg_right h hZ

/-- Vanishing quadratic loss with bounded native reference implies
vanishing centered loss, with explicit room for the reference. -/
theorem markedCenteredExtensionLoss_le_quadratic {p d m : ℕ} (hp : 2 ≤ p)
    {Z center ε : ℝ} (hZ : 0 ≤ Z) (hc : 0 ≤ center) (hc₁ : center ≤ 1) (hε : 0 < ε) :
    markedCenteredExtensionLoss D p d m Z center ≤
      ε*(D.numer p d/Z) + markedQuadraticExtensionLoss D p d m Z/(4*ε) := by
  let A (i : ι) := D.ρ i^p * D.inner d i
  let x (i : ι) := D.ρ i^m
  let B (i : ι) := A i * (1-x i)^2
  let T (i : ι) := A i * ((1-x i)*(x i-center)^2)
  have ha (i : ι) : 0 ≤ A i := mul_nonneg (D.pow_nonneg' i p) (D.inner_nonneg d i)
  have hx (i : ι) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨D.pow_nonneg' i m, pow_le_one₀ (D.ρ_nonneg i) (D.ρ_le_one i)⟩
  have hk (i : ι) := centeredExtensionKernel_bounds (x i) center (hx i).1 (hx i).2 hc hc₁
  have hs : Summable A := summable_marked D d hp
  have hsB : Summable B := hs.of_nonneg_of_le
    (fun i => mul_nonneg (ha i) (sq_nonneg _))
    (fun i => mul_le_of_le_one_right (ha i)
      (pow_le_one₀ (sub_nonneg.mpr (hx i).2) (sub_le_self _ (hx i).1)))
  have hsT : Summable T := hs.of_nonneg_of_le
    (fun i => mul_nonneg (ha i) (hk i).1)
    (fun i => mul_le_of_le_one_right (ha i) ((hk i).2.trans (sub_le_self _ (hx i).1)))
  have hrow (i : ι) : T i ≤ ε*A i+(1/(4*ε))*B i := by
    have hscalar : 1-x i ≤ ε+(1/(4*ε))*(1-x i)^2 := by
      have hn : 0 < 4*ε := by positivity
      have h : 1-x i-ε ≤ (1-x i)^2/(4*ε) := (le_div_iff₀ hn).mpr (by
        nlinarith only [sq_nonneg ((1-x i)-2*ε)])
      rw [one_div, inv_mul_eq_div]
      linarith only [h]
    calc
      _ ≤ A i*(1-x i) := mul_le_mul_of_nonneg_left (hk i).2 (ha i)
      _ ≤ A i*(ε+(1/(4*ε))*(1-x i)^2) := mul_le_mul_of_nonneg_left hscalar (ha i)
      _ = _ := by dsimp only [B]; ring
  have h := hsT.tsum_le_tsum hrow ((hs.mul_left _).add (hsB.mul_left _))
  rw [(hs.mul_left _).tsum_add (hsB.mul_left _), tsum_mul_left, tsum_mul_left] at h
  rw [markedCenteredExtensionLoss_eq_sum D hp, markedQuadraticExtensionLoss_eq_sum D hp]
  have hd := div_le_div_of_nonneg_right h hZ
  dsimp only [A, B, T, x] at hd
  unfold SpectralPairData.numer
  convert hd using 1 <;> first | rfl | ring

#print axioms highIncoming_mul_le_markedCenteredExtensionLoss
#print axioms markedCenteredExtensionLoss_le_quadratic

end Spectral

section ActualWilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

/-- The real and imaginary components of the same native marked trace.
The actual `normPartition` of the long torus normalizes both periods. -/
def complexMarkedShorteningExcess (F : ComplexSlabMark (NovSpatialTorus l) w)
    {μ : ℝ} (hμ : 0 ≤ μ) (hgap : PhysTransferGap l hβ μ) (p d m : ℕ) : ℝ :=
  markedShorteningExcess (specData l hβ F.rePart F.re_gaugeInvariant μ hμ hgap)
      p d m (normPartition l hβ l.val) +
    markedShorteningExcess (specData l hβ F.imPart F.im_gaugeInvariant μ hμ hgap)
      p d m (normPartition l hβ l.val)

/-- One-sided first differences for the actual complex Wilson slab mark
with the normalized short-minus-long marked trace as the only thermal
remainder. The anchor is the original long-period reflected moment. -/
theorem nativeReflectedComplexSlabPair_firstDiff_le_markedPressureIncrement (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a E : ℝ}
    (ha : 0 < a) (hE : 0 < E) (hgap : PhysTransferGap l hβ (a * E))
    {p d m k s : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hlen : l.val - 2 * w - d = p + m) (hd : 1 ≤ d) (hk : d ≤ k)
    (hL : 2 * w + k + s + 2 ≤ l.val) :
    let hμ := (mul_pos ha hE).le
    nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k + s) (by omega) ≤
      Real.exp (-(a * E)) ^ (k - d) * nativeReflectedComplexSlabPair l β F d (by omega) +
      (1 - Real.exp (-(a * E)) ^ s) *
        (complexMarkedShorteningExcess l hβ F hμ hgap p d m /
          (Real.exp (E * (a * (m : ℝ))) - 1)) := by
  dsimp only
  let hμ := (mul_pos ha hE).le
  let q := Real.exp (-(a * E))
  let V := E * (a * (m : ℝ))
  have hV : 0 < V := by unfold V; positivity
  have he : q ^ m = Real.exp (-V) := by
    unfold q V
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hq : q ^ m < 1 := by
    rw [he]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hV)
  have hnZ : 0 ≤ normPartition l hβ l.val := zero_le_one.trans
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant (a * E) hμ hgap)
  have hRe := window_le_markedShorteningExcess
    (specData l hβ F.rePart F.re_gaugeInvariant (a * E) hμ hgap) hp hlen hnZ hq
  have hIm := window_le_markedShorteningExcess
    (specData l hβ F.imPart F.im_gaugeInvariant (a * E) hμ hgap) hp hlen hnZ hq
  have hfactor : q ^ m / (1 - q ^ m) = 1 / (Real.exp V - 1) := by
    rw [he]
    have hden : 0 < Real.exp V - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hV)
    have hden' : 0 < 1 - Real.exp (-V) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hV))
    apply (div_eq_div_iff hden'.ne' hden.ne').mpr
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hC : complexTransitionWindow l hβ hμ hgap F d ≤
      complexMarkedShorteningExcess l hβ F hμ hgap p d m / (Real.exp V - 1) := by
    change _ ≤ (q ^ m / (1 - q ^ m)) * _ at hRe hIm
    have h := add_le_add hRe hIm
    have h' : complexTransitionWindow l hβ hμ hgap F d ≤
        (q ^ m / (1 - q ^ m)) * complexMarkedShorteningExcess l hβ F hμ hgap p d m := by
      simpa only [complexTransitionWindow, complexMarkedShorteningExcess, mul_add] using h
    rw [hfactor] at h'
    exact h'.trans_eq (by rw [one_div, div_eq_mul_inv, mul_comm])
  have hc : 0 ≤ 1 - Real.exp (-(a * E)) ^ s := sub_nonneg.mpr
    (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ)))
  exact (nativeReflectedComplexSlabPair_firstDiff_le_window l hβ hl F hμ hgap hd hk hL).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hC hc) _)

/-- The relative increment between the two time lengths, for the same
complex mark and on the same spatial torus. -/
def relativeComplexMarkedTraceIncrement (F : ComplexSlabMark (NovSpatialTorus l) w)
    (p d m : ℕ) : ℝ :=
  complexShorterMarked l hβ F p d - complexShorterMarked l hβ F (p + m) d


/-- The high incoming thermal reference on the actual native cylinder is
paid by the same mark with an extended incoming time leg. The unchanged
vacuum row cancels, and the bare denominator stays at the native period. -/
theorem complexThermalReference_le_lowIncoming_add_extensionLoss (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {cut : ℝ} (hcut : 0 < cut)
    {p d m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (hlen : l.val - 2*w - d = p) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d cut +
      relativeComplexMarkedTraceIncrement l hβ F p d m /
        (1 - Real.exp (-cut*(m : ℝ))) := by
  let cap := Real.exp (-cut)
  let c := 1 - Real.exp (-cut*(m : ℝ))
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith only [mul_pos hcut hm']))
  have he : cap^m = Real.exp (-cut*(m : ℝ)) := by
    dsimp [cap]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ : 0 ≤ normPartition l hβ l.val := zero_le_one.trans
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant μ hμ.le hgap)
  let DRe := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let DIm := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hc₀ : 0 ≤ cap := (Real.exp_pos _).le
  have hc₁ : cap ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcut.le)
  have hRe := highIncoming_mul_le_markedExtensionLoss DRe hp hZ hc₀ hc₁ (d := d) (m := m)
  have hIm := highIncoming_mul_le_markedExtensionLoss DIm hp hZ hc₀ hc₁ (d := d) (m := m)
  rw [he] at hRe hIm
  have hsum : c * (complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut) ≤
      relativeComplexMarkedTraceIncrement l hβ F p d m := by
    unfold complexThermalReference complexLowIncoming relativeComplexMarkedTraceIncrement
      complexShorterMarked
    rw [hlen]
    dsimp only [c, markedShorteningExcess] at hRe hIm ⊢
    convert add_le_add hRe hIm using 1 <;> first | rfl | (dsimp only [DRe, DIm, cap]; ring)
  have hdiv : complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut ≤
      relativeComplexMarkedTraceIncrement l hβ F p d m / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hsum)
  change _ ≤ _ + _ / c
  linarith only [hdiv]

#print axioms complexThermalReference_le_lowIncoming_add_extensionLoss


/-- The marked second loss at three actual cylinder periods. All three
numerators retain the original vacuum normalization and partition. -/
def relativeComplexMarkedQuadraticExtensionLoss (F : ComplexSlabMark (NovSpatialTorus l) w)
    (p d m : ℕ) : ℝ :=
  2 * relativeComplexMarkedTraceIncrement l hβ F p d m -
    relativeComplexMarkedTraceIncrement l hβ F p d (2*m)

/-- The quadratic extension comparison controls the high incoming
reference of the original native slab without a bare trace bound. -/
theorem complexThermalReference_le_lowIncoming_add_quadraticExtensionLoss (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {cut : ℝ} (hcut : 0 < cut)
    {p d m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (hlen : l.val - 2*w - d = p) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d cut +
      relativeComplexMarkedQuadraticExtensionLoss l hβ F p d m /
        (1 - Real.exp (-cut*(m : ℝ)))^2 := by
  let cap := Real.exp (-cut)
  let c := 1 - Real.exp (-cut*(m : ℝ))
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith only [mul_pos hcut hm']))
  have he : cap^m = Real.exp (-cut*(m : ℝ)) := by
    dsimp [cap]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ : 0 ≤ normPartition l hβ l.val := zero_le_one.trans
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant μ hμ.le hgap)
  let DRe := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let DIm := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hc₀ : 0 ≤ cap := (Real.exp_pos _).le
  have hc₁ : cap ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcut.le)
  have hRe := highIncoming_mul_sq_le_markedQuadraticExtensionLoss DRe hp hZ hc₀ hc₁ (d := d) (m := m)
  have hIm := highIncoming_mul_sq_le_markedQuadraticExtensionLoss DIm hp hZ hc₀ hc₁ (d := d) (m := m)
  rw [he] at hRe hIm
  have hsum : c^2 * (complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut) ≤
      relativeComplexMarkedQuadraticExtensionLoss l hβ F p d m := by
    unfold complexThermalReference complexLowIncoming relativeComplexMarkedQuadraticExtensionLoss
      relativeComplexMarkedTraceIncrement complexShorterMarked
    rw [hlen]
    dsimp only [c, markedQuadraticExtensionLoss, markedShorteningExcess] at hRe hIm ⊢
    convert add_le_add hRe hIm using 1 <;> first | rfl | (dsimp only [DRe, DIm, cap]; ring)
  have hdiv : complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut ≤
      relativeComplexMarkedQuadraticExtensionLoss l hβ F p d m / c^2 :=
    (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [mul_comm] using hsum)
  change _ ≤ _ + _ / c^2
  linarith only [hdiv]

#print axioms complexThermalReference_le_lowIncoming_add_quadraticExtensionLoss

/-- Three relative increments of a single mark form the centered loss,
with the original partition as denominator throughout. -/
def relativeComplexMarkedCenteredExtensionLoss (F : ComplexSlabMark (NovSpatialTorus l) w)
    (p d m : ℕ) (center : ℝ) : ℝ :=
  (center^2+2*center) * relativeComplexMarkedTraceIncrement l hβ F p d m -
    (1+2*center) * relativeComplexMarkedTraceIncrement l hβ F p d (2*m) +
    relativeComplexMarkedTraceIncrement l hβ F p d (3*m)

/-- The centered extension controls the high incoming reference of the
original slab and discards the weight of a chosen soft incoming ratio. -/
theorem complexThermalReference_le_lowIncoming_add_centeredExtensionLoss (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {cut : ℝ} (hcut : 0 < cut)
    {p d m : ℕ} {center : ℝ} (hcenter : Real.exp (-cut*(m : ℝ)) < center)
    (hcenter₁ : center ≤ 1) (hp : 2 ≤ p) (hm : 0 < m) (hlen : l.val - 2*w - d = p) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d cut +
      relativeComplexMarkedCenteredExtensionLoss l hβ F p d m center /
        ((1 - Real.exp (-cut*(m : ℝ))) * (center - Real.exp (-cut*(m : ℝ)))^2) := by
  let cap := Real.exp (-cut)
  let c := (1 - Real.exp (-cut*(m : ℝ))) * (center - Real.exp (-cut*(m : ℝ)))^2
  have hq : 0 < 1 - Real.exp (-cut*(m : ℝ)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith only [mul_pos hcut hm']))
  have hc : 0 < c := mul_pos hq (sq_pos_of_pos (sub_pos.mpr hcenter))
  have he : cap^m = Real.exp (-cut*(m : ℝ)) := by
    dsimp [cap]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  obtain ⟨μ, hμ, hgap⟩ := exists_physTransferGap l hβ
  have hZ : 0 ≤ normPartition l hβ l.val := zero_le_one.trans
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant μ hμ.le hgap)
  let DRe := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let DIm := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hc₀ : 0 ≤ cap := (Real.exp_pos _).le
  have hc₁ : cap ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcut.le)
  have hRe := highIncoming_mul_le_markedCenteredExtensionLoss DRe (d := d) hp hZ hc₀ hc₁ (he.trans_le hcenter.le) hcenter₁
  have hIm := highIncoming_mul_le_markedCenteredExtensionLoss DIm (d := d) hp hZ hc₀ hc₁ (he.trans_le hcenter.le) hcenter₁
  rw [he] at hRe hIm
  have hsum : c * (complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut) ≤
      relativeComplexMarkedCenteredExtensionLoss l hβ F p d m center := by
    unfold complexThermalReference complexLowIncoming relativeComplexMarkedCenteredExtensionLoss
      relativeComplexMarkedTraceIncrement complexShorterMarked
    rw [hlen]
    dsimp only [c, markedCenteredExtensionLoss, markedShorteningExcess] at hRe hIm ⊢
    convert add_le_add hRe hIm using 1 <;> first | rfl | (dsimp only [DRe, DIm, cap]; ring)
  have hdiv : complexThermalReference l hβ F d - complexLowIncoming l hβ F d cut ≤
      relativeComplexMarkedCenteredExtensionLoss l hβ F p d m center / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hsum)
  change _ ≤ _ + _ / c
  linarith only [hdiv]

#print axioms complexThermalReference_le_lowIncoming_add_centeredExtensionLoss

/-- The high incoming part can be estimated by a relative increment at
an arbitrary positive energy cutoff without using a physical gap. -/
theorem complexThermalReference_le_lowIncoming_add_increment (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {μ : ℝ} (hμ : 0 < μ)
    {p d m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) (hlen : l.val - 2 * w - d = p + m) :
    complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d μ +
      relativeComplexMarkedTraceIncrement l hβ F p d m /
        (Real.exp (μ * (m : ℝ)) - 1) := by
  let c := Real.exp (-μ)
  let V := μ * (m : ℝ)
  have hV : 0 < V := by unfold V; positivity
  have he : c ^ m = Real.exp (-V) := by
    unfold c V
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hden : 0 < Real.exp V - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hV)
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ.le)
  have hm0 : 0 < c ^ m := pow_pos (Real.exp_pos _) _
  have hf : c ^ m * (Real.exp V - 1) = 1 - c ^ m := by
    rw [he, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  obtain ⟨μ', hμ', hgap⟩ := exists_physTransferGap l hβ
  have hZ : 0 ≤ normPartition l hβ l.val := zero_le_one.trans
    (one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant μ' hμ'.le hgap)
  let DRe := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let DIm := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hRe := highIncoming_mul_le_markedShorteningExcess DRe hp hZ hc0 hc1
    (d := d) (m := m)
  have hIm := highIncoming_mul_le_markedShorteningExcess DIm hp hZ hc0 hc1
    (d := d) (m := m)
  have h := add_le_add hRe hIm
  have hsum : (1 - c ^ m) * (complexThermalReference l hβ F d -
        complexLowIncoming l hβ F d μ) ≤ c ^ m * relativeComplexMarkedTraceIncrement l hβ F p d m := by
    unfold complexThermalReference complexLowIncoming relativeComplexMarkedTraceIncrement
      complexShorterMarked
    rw [hlen]
    dsimp only [markedShorteningExcess] at h
    convert h using 1 <;> first | rfl | (dsimp only [DRe, DIm, c]; ring)
  rw [← hf, mul_assoc, mul_le_mul_iff_right₀ hm0] at hsum
  have hin : complexThermalReference l hβ F d - complexLowIncoming l hβ F d μ ≤
      relativeComplexMarkedTraceIncrement l hβ F p d m / (Real.exp V - 1) :=
    (le_div_iff₀ hden).mpr
      (by rwa [mul_comm (complexThermalReference l hβ F d - complexLowIncoming l hβ F d μ)])
  change complexThermalReference l hβ F d ≤ complexLowIncoming l hβ F d μ +
    relativeComplexMarkedTraceIncrement l hβ F p d m / (Real.exp V - 1)
  linarith only [hin]

/-- The actual native reflected ray consumes the relative marked trace
increment at a freely chosen incoming-energy cutoff. -/
theorem nativeComplexSlabRay_firstDiff_le_vac_add_increment (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {μ : ℝ} (hμ : 0 < μ)
    {p d m s r : ℕ}
    (hp : 2 ≤ p) (hm : 0 < m) (hlen : l.val - 2 * w - d = p + m)
    (hd : 1 ≤ d) (hr : 0 < r) (hL : 2 * w + (d + r * s) + s + 2 ≤ l.val) :
    nativeComplexSlabRay l β F d s r - nativeComplexSlabRay l β F d s (r + 1) ≤
      complexVacuumLaunch l hβ F (d + r * s) -
        complexVacuumLaunch l hβ F (d + (r + 1) * s) +
        (complexLowIncoming l hβ F d μ +
          relativeComplexMarkedTraceIncrement l hβ F p d m /
            (Real.exp (μ * (m : ℝ)) - 1)) / (r : ℝ) := by
  exact (nativeComplexSlabRay_firstDiff_le_vac_add_thermal l hβ hl F hd hr hL).trans
    (add_le_add_right
      (div_le_div_of_nonneg_right
        (complexThermalReference_le_lowIncoming_add_increment l hβ hl F hμ hp hm hlen)
        (Nat.cast_nonneg r)) _)

end ActualWilson

end NovemberBridge.WilsonMarkedPressureIncrement

#print axioms NovemberBridge.WilsonMarkedPressureIncrement.excitedBlock_mul_gap_le_markedShorteningExcess
#print axioms NovemberBridge.WilsonMarkedPressureIncrement.nativeReflectedComplexSlabPair_firstDiff_le_markedPressureIncrement

#print axioms NovemberBridge.WilsonMarkedPressureIncrement.nativeComplexSlabRay_firstDiff_le_vac_add_increment
