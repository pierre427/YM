import NovemberBridge.WilsonThermalTransitionWindow

/-!
# Signed vacuum and thermal terms for a native complex Wilson slab

Both real components of the same native mark use the same physical partition.
The vacuum-arrival difference has the opposite sign from the vacuum-launch
difference, even when the two associated spectral channels differ.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonNativeSlabSignedContrast

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open MathIR.YM.SU2PhysicalTransferEigenbasis

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

private theorem unitGap : PhysTransferGap l hβ 0 := by
  unfold PhysTransferGap
  simpa using (physTransferOpL2_spectral (NovSpatialTorus l) hβ).2.2.1 (show 0 ≤ (1 : ℕ) by omega)

/-- The positive vacuum-arrival block at a specified complementary lag. -/
def complexVacuumArrival (F : ComplexSlabMark (NovSpatialTorus l) w) (p : ℕ) : ℝ :=
  ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bs0 p +
    (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bs0 p) / normPartition l hβ l.val

private theorem reflectedMoment_sub_eq_blocks (hl : 3 ≤ l.val)
    (M : BoundedSlabMark (NovSpatialTorus l) w)
    (hM : IsSlabGaugeInvariant (NovSpatialTorus l) M) {k s : ℕ}
    (hk : 1 ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) :
    let D := unitCapSpecData l hβ M hM
    let p := l.val - 2 * w - k
    let p' := l.val - 2 * w - (k + s)
    reflectedMoment l M β k - reflectedMoment l M β (k + s) =
      (D.b0s k - D.b0s (k + s) - (D.bs0 p' - D.bs0 p) +
        (D.bss p k - D.bss p' (k + s))) / normPartition l hβ l.val := by
  dsimp only [unitCapSpecData]
  let hgap := unitGap l hβ
  rw [reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap hk (by omega),
    reflectedMoment_eq_ratio l hβ M hl hM 0 le_rfl hgap (by omega) (by omega)]
  unfold SpectralPairData.ratio
  rw [← sub_div, SpectralPairData.numer_eq_blocks _ (by omega) k,
    SpectralPairData.numer_eq_blocks _ (by omega) (k + s)]
  congr 1
  ring

/-- The exact reflected difference uses the forward vacuum difference, the
oppositely signed vacuum arrival, and a difference of excited-pair masses. -/
theorem nativeReflectedComplexSlabPair_sub_eq_blocks (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {k s : ℕ}
    (hk : 1 ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) :
    nativeReflectedComplexSlabPair l β F k (by omega) -
        nativeReflectedComplexSlabPair l β F (k + s) (by omega) =
      (complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k + s)) -
        (complexVacuumArrival l hβ F (l.val - 2 * w - (k + s)) -
          complexVacuumArrival l hβ F (l.val - 2 * w - k)) +
        (complexThermalReference l hβ F k - complexThermalReference l hβ F (k + s)) := by
  have hRe := reflectedMoment_sub_eq_blocks l hβ hl F.rePart F.re_gaugeInvariant hk hL
  have hIm := reflectedMoment_sub_eq_blocks l hβ hl F.imPart F.im_gaugeInvariant hk hL
  rw [reflectedMoment_eq_native l β F.rePart _ (by omega),
    reflectedMoment_eq_native l β F.rePart _ (by omega)] at hRe
  rw [reflectedMoment_eq_native l β F.imPart _ (by omega),
    reflectedMoment_eq_native l β F.imPart _ (by omega)] at hIm
  simp only [nativeReflectedComplexSlabPair_eq_add, complexVacuumLaunch, complexVacuumArrival,
    complexThermalReference, add_div, sub_div] at hRe hIm ⊢
  linarith only [hRe, hIm]

/-- Shortening the complementary leg adds nonnegative vacuum-arrival weight. -/
theorem complexVacuumArrival_antitone (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) :
    Antitone (complexVacuumArrival l hβ F) := by
  intro p p' hp
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl (unitGap l hβ)
  exact div_le_div_of_nonneg_right
    (add_le_add ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bs0_anti hp)
      ((unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bs0_anti hp)) (by linarith)

/-- Bounds on the excited masses at both endpoints give a signed error interval
around the forward vacuum term corrected by its actual backward arrival. -/
theorem nativeReflectedComplexSlabPair_sub_between (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {k s : ℕ}
    (hk : 1 ≤ k) (hL : 2 * w + k + s + 2 ≤ l.val) {U₀ U₁ : ℝ}
    (h₀ : complexThermalReference l hβ F k ≤ U₀)
    (h₁ : complexThermalReference l hβ F (k + s) ≤ U₁) :
    let vac := (complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k + s)) -
      (complexVacuumArrival l hβ F (l.val - 2 * w - (k + s)) -
        complexVacuumArrival l hβ F (l.val - 2 * w - k))
    let diff := nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k + s) (by omega)
    vac - U₁ ≤ diff ∧ diff ≤ vac + U₀ := by
  dsimp only
  rw [nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F hk hL]
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl (unitGap l hβ)
  have hnonneg (q : ℕ) : 0 ≤ complexThermalReference l hβ F q :=
    div_nonneg (add_nonneg (SpectralPairData.bss_nonneg _ _ _)
      (SpectralPairData.bss_nonneg _ _ _)) (by linarith)
  constructor <;> linarith only [h₀, h₁, hnonneg k, hnonneg (k + s)]

private theorem b0s_forwardDiff_ge {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)
    {a k t s : ℕ} (ha : a ≤ k) (hk : k ≤ t) {q : ℝ} (hq : 0 ≤ q) :
    q^(t-k) * (D.b0s k - D.b0s (k+s) - q^(k-a)*D.b0s a) ≤
      D.b0s t - D.b0s (t+s) := by
  let W (n : ℕ) (i : ι) := if i = D.i₀ then 0 else D.ρ i ^ n * D.c D.i₀ i
  have hS (n : ℕ) : Summable (W n) := D.summable_ite
    (fun i => mul_nonneg (D.pow_nonneg' i n) (D.c_nonneg D.i₀ i)) (D.summable_row_pow n D.i₀)
  change q^(t-k) * ((∑' i, W k i) - (∑' i, W (k+s) i) - q^(k-a)*(∑' i, W a i)) ≤
    (∑' i, W t i) - (∑' i, W (t+s) i)
  rw [← tsum_mul_left, ← Summable.tsum_sub (hS k) (hS (k+s)),
    ← Summable.tsum_sub ((hS k).sub (hS (k+s))) ((hS a).mul_left _), ← tsum_mul_left,
    ← Summable.tsum_sub (hS t) (hS (t+s))]
  apply (((hS k).sub (hS (k+s))).sub ((hS a).mul_left _)).mul_left _ |>.tsum_le_tsum
    _ ((hS t).sub (hS (t+s)))
  intro i
  by_cases hi : i = D.i₀
  · simp [W, hi]
  let x := D.ρ i
  have hx : 0 ≤ x := D.ρ_nonneg i
  have hxs : 0 ≤ 1 - x^s := sub_nonneg.mpr (D.pow_le_one' i s)
  simp only [W, if_neg hi, pow_add]
  change q^(t-k) * (x^k * D.c D.i₀ i - x^k*x^s*D.c D.i₀ i - q^(k-a)*(x^a*D.c D.i₀ i)) ≤
    x^t*D.c D.i₀ i - x^t*x^s*D.c D.i₀ i
  have hka : x^k = x^(k-a)*x^a := by rw [← pow_add, Nat.sub_add_cancel ha]
  have htk : x^t = x^(t-k)*x^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  have hdiff : 0 ≤ x^k*(1-x^s)*D.c D.i₀ i :=
    mul_nonneg (mul_nonneg (pow_nonneg hx _) hxs) (D.c_nonneg _ _)
  have hbase : 0 ≤ x^a*D.c D.i₀ i := mul_nonneg (pow_nonneg hx _) (D.c_nonneg _ _)
  calc
    _ = q^(t-k) * (x^k*(1-x^s)*D.c D.i₀ i - q^(k-a)*(x^a*D.c D.i₀ i)) := by ring
    _ ≤ x^(t-k)*(x^k*(1-x^s)*D.c D.i₀ i) := by
      by_cases hqx : q ≤ x
      · exact (mul_le_mul_of_nonneg_left
          (sub_le_self _ (mul_nonneg (pow_nonneg hq _) hbase)) (pow_nonneg hq _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqx _) hdiff)
      · have hw : x^k*(1-x^s)*D.c D.i₀ i ≤ q^(k-a)*(x^a*D.c D.i₀ i) := by
          calc
            _ ≤ x^k*D.c D.i₀ i := mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (pow_nonneg hx _) (by linarith [pow_nonneg hx s])) (D.c_nonneg _ _)
            _ = x^(k-a)*(x^a*D.c D.i₀ i) := by rw [← mul_assoc, ← hka]
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (le_of_not_ge hqx) _) hbase
        exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq _) (sub_nonpos.mpr hw)).trans
          (mul_nonneg (pow_nonneg hx _) hdiff)
    _ = _ := by rw [htk]; ring

/-- The earlier forward vacuum signal, after discarding energies whose
transfer value is below `q`, certifies a later lower bound for the same mark.
The discarded part is paid by the vacuum launch at an earlier reference. -/
theorem complexVacuumLaunch_forwardDiff_ge (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a k t s : ℕ}
    (ha : a ≤ k) (hk : k ≤ t) {q : ℝ} (hq : 0 ≤ q) :
    q^(t-k) * (complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k+s) -
      q^(k-a)*complexVacuumLaunch l hβ F a) ≤
      complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s) := by
  have hZ := one_le_normPartition l hβ F.rePart hl F.re_gaugeInvariant 0 le_rfl (unitGap l hβ)
  have hRe := div_le_div_of_nonneg_right
    (b0s_forwardDiff_ge (unitCapSpecData l hβ F.rePart F.re_gaugeInvariant) (s := s) ha hk hq)
    (by linarith : 0 ≤ normPartition l hβ l.val)
  have hIm := div_le_div_of_nonneg_right
    (b0s_forwardDiff_ge (unitCapSpecData l hβ F.imPart F.im_gaugeInvariant) (s := s) ha hk hq)
    (by linarith : 0 ≤ normPartition l hβ l.val)
  simp only [complexVacuumLaunch, add_div, sub_div, ← mul_div_assoc, mul_add, mul_sub] at hRe hIm ⊢
  linarith only [hRe, hIm]

/-- A positive earlier observed margin gives a later lower bound on the
forward vacuum signal. An absolute excited-pair budget and the actual backward
vacuum arrival give a relative error bound on the later observed difference. -/
theorem nativeReflectedComplexSlabPair_relative_of_earlier_margin (hl : 3 ≤ l.val)
    (F : ComplexSlabMark (NovSpatialTorus l) w) {a k t s : ℕ}
    (hfirst : 1 ≤ k) (ha : a ≤ k) (hk : k ≤ t) (hL : 2*w+t+s+2 ≤ l.val)
    {q ε U₀ U₁ : ℝ} (hq : 0 < q) (hε : 0 ≤ ε)
    (h₀ : complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤ U₀)
    (h₁ : |complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)| ≤ U₁) :
    let early := nativeReflectedComplexSlabPair l β F k (by omega) -
      nativeReflectedComplexSlabPair l β F (k+s) (by omega)
    let J := early - U₀ - q^(k-a)*complexVacuumLaunch l hβ F a
    let arrival := complexVacuumArrival l hβ F (l.val - 2*w - (t+s)) -
      complexVacuumArrival l hβ F (l.val - 2*w - t)
    let forward := complexVacuumLaunch l hβ F t - complexVacuumLaunch l hβ F (t+s)
    let later := nativeReflectedComplexSlabPair l β F t (by omega) -
      nativeReflectedComplexSlabPair l β F (t+s) (by omega)
    0 < J → arrival + U₁ ≤ ε * q^(t-k) * J →
      0 < forward ∧ |later - forward| ≤ ε * forward := by
  intro early J arrival forward later hJ hmargin
  have hArrival (x : ℕ) : 0 ≤ complexVacuumArrival l hβ F (l.val - 2*w - (x+s)) -
      complexVacuumArrival l hβ F (l.val - 2*w - x) :=
    sub_nonneg.mpr (complexVacuumArrival_antitone l hβ hl F (by omega))
  have hEarly := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F hfirst
    (show 2*w+k+s+2 ≤ l.val by omega)
  change early = _ at hEarly
  have hJle : J ≤ complexVacuumLaunch l hβ F k - complexVacuumLaunch l hβ F (k+s) -
      q^(k-a)*complexVacuumLaunch l hβ F a := by
    dsimp only [J]
    linarith only [hEarly, h₀, hArrival k]
  have hp := pow_pos hq (t-k)
  have hForward : q^(t-k) * J ≤ forward :=
    (mul_le_mul_of_nonneg_left hJle hp.le).trans
      (complexVacuumLaunch_forwardDiff_ge l hβ hl F (s := s) ha hk hq.le)
  refine ⟨(mul_pos hp hJ).trans_le hForward, ?_⟩
  have hLater := nativeReflectedComplexSlabPair_sub_eq_blocks l hβ hl F
    (show 1 ≤ t by omega) hL
  change later = forward - arrival + _ at hLater
  have hArrival' : 0 ≤ arrival := hArrival t
  calc
    |later - forward| =
        |(complexThermalReference l hβ F t - complexThermalReference l hβ F (t+s)) - arrival| := by
      congr 1
      linarith only [hLater]
    _ ≤ U₁ + arrival := by
      exact (abs_sub _ _).trans (add_le_add h₁ (le_of_eq (abs_of_nonneg hArrival')))
    _ ≤ ε * (q^(t-k) * J) := by linarith only [hmargin]
    _ ≤ ε * forward := mul_le_mul_of_nonneg_left hForward hε

end NovemberBridge.WilsonNativeSlabSignedContrast
