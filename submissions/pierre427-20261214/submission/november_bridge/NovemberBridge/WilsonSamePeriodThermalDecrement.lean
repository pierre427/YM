import NovemberBridge.WilsonNativeSlabThermalBridge

/-!
# Same-period reference for the directed Wilson thermal decrement

Use the native cylinder itself as the first reference, and extend only its
outgoing leg in the second cylinder. A positive transition in the periodic
difference has outgoing eigenvalue at most its incoming eigenvalue. Its
fixed-period loss is bounded by the outgoing loss of the earlier reference.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonSamePeriodThermalDecrement

open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonMarkedShorterPeriod WilsonMarkedRectangularPressure
open WilsonComplexSlabThermalDecrement WilsonNativeSlabThermalBridge
open WilsonMeshFirstThermalPressure
open MathIR.YM.OsterwalderSeiler

private theorem pow_shift {x y : ℝ} (hx : 0 < x) {L u k : ℕ}
    (huk : u ≤ k) (hk : k ≤ L) :
    x^(L-k) * y^k = (x^(L-u)*y^u) * (y/x)^(k-u) := by
  rw [div_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ hx.ne')).mpr
  calc
    _ = (x^(L-k)*x^(k-u))*y^k := by ring
    _ = x^(L-u)*y^k := by rw [← pow_add, show L-k+(k-u) = L-u by omega]
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le huk]

private theorem samePeriod_pointwise {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {L u k s d : ℕ}
    (huk : u ≤ k) (hfit : k+s < L) (hsd : s ≤ d) :
    x^(L-k)*y^k - x^(L-(k+s))*y^(k+s) ≤ x^(L-u)*(y^u-y^(u+d)) := by
  have hanchor : 0 ≤ x^(L-u)*y^u := mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hy0 _)
  have hout : 0 ≤ 1-y^d := sub_nonneg.mpr (pow_le_one₀ hy0 hy1)
  have htail : x^(L-u)*(y^u-y^(u+d)) = (x^(L-u)*y^u)*(1-y^d) := by
    rw [pow_add y u d]
    ring
  by_cases hx : x = 0
  · simp only [hx, zero_pow (show L-k ≠ 0 by omega), zero_pow (show L-(k+s) ≠ 0 by omega),
      zero_mul, sub_self, zero_pow (show L-u ≠ 0 by omega), le_refl]
  rw [pow_shift (lt_of_le_of_ne hx0 (Ne.symm hx)) huk (by omega),
    pow_shift (lt_of_le_of_ne hx0 (Ne.symm hx)) (show u ≤ k+s by omega) (by omega),
    show k+s-u = k-u+s by omega, pow_add, htail]
  let r := y/x
  change (x^(L-u)*y^u)*r^(k-u) - (x^(L-u)*y^u)*(r^(k-u)*r^s) ≤ _
  have he : (x^(L-u)*y^u)*r^(k-u) - (x^(L-u)*y^u)*(r^(k-u)*r^s) =
      (x^(L-u)*y^u)*(r^(k-u)*(1-r^s)) := by ring
  rw [he]
  have hx' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hr0 : 0 ≤ r := div_nonneg hy0 hx0
  by_cases hr1 : r ≤ 1
  · have hyr : y ≤ r := (le_div_iff₀ hx').mpr (mul_le_of_le_one_right hy0 hx1)
    have hydr : y^d ≤ r^s :=
      (pow_le_pow_of_le_one hy0 hy1 hsd).trans (pow_le_pow_left₀ hy0 hyr s)
    apply mul_le_mul_of_nonneg_left _ hanchor
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hr0 hr1))
      (pow_le_one₀ hr0 hr1)).trans (sub_le_sub_left hydr 1)
  · exact (mul_nonpos_of_nonneg_of_nonpos hanchor
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _)
        (sub_nonpos.mpr (one_le_pow₀ (le_of_not_ge hr1))))).trans (mul_nonneg hanchor hout)

section Spectral

variable {ι : Type*} [DecidableEq ι] (D : SpectralPairData ι)

private def exWeight (p q : ℕ) (i j : ι) : ℝ :=
  if i = D.i₀ then 0 else if j = D.i₀ then 0 else D.ρ i ^ p * (D.ρ j ^ q * D.c i j)

private theorem exWeight_row (p q : ℕ) (i : ι) :
    Summable (exWeight D p q i) := by
  change Summable (fun j => exWeight D p q i j)
  by_cases hi : i = D.i₀
  · simp [exWeight, hi]
  · simpa [exWeight, hi] using
      D.summable_ite
        (fun j => mul_nonneg (D.pow_nonneg' i _) (mul_nonneg (D.pow_nonneg' j _) (D.c_nonneg i j)))
        ((D.summable_row_pow q i).mul_left (D.ρ i ^ p))

private theorem exWeight_row_eq (p q : ℕ) (i : ι) :
    ∑' j, exWeight D p q i j = if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i := by
  by_cases hi : i = D.i₀
  · simp [exWeight, hi]
  · simp only [exWeight, hi, if_false, SpectralPairData.exRow, ← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j = D.i₀ <;> simp [hj]

private theorem exWeight_outer {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => ∑' j, exWeight D p q i j) := by
  simp only [exWeight_row_eq]
  exact D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
    (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i _)))

/-- A fixed-period signed excited loss is bounded by extending the outgoing
arm at any earlier lag on that same period. The increment may equal the
stride of the target comparison. -/
theorem bss_sub_le_samePeriodOutgoing {L u k s d : ℕ}
    (huk : u ≤ k) (hfit : k+s+2 ≤ L) (hsd : s ≤ d) :
    D.bss (L-k) k - D.bss (L-(k+s)) (k+s) ≤
      D.bss (L-u) u - D.bss (L-u) (u+d) := by
  have hpoint (i j : ι) :
      exWeight D (L-k) k i j - exWeight D (L-(k+s)) (k+s) i j ≤
        exWeight D (L-u) u i j - exWeight D (L-u) (u+d) i j := by
    by_cases hi : i = D.i₀
    · simp [exWeight, hi]
    by_cases hj : j = D.i₀
    · simp [exWeight, hj]
    have h := samePeriod_pointwise (D.ρ_nonneg i) (D.ρ_le_one i) (D.ρ_nonneg j)
      (D.ρ_le_one j) huk (by omega : k+s<L) hsd
    have h' := mul_le_mul_of_nonneg_right h (D.c_nonneg i j)
    simpa only [exWeight, if_neg hi, if_neg hj, sub_mul, mul_sub, mul_assoc] using h'
  have hrows (i : ι) :=
    ((exWeight_row D (L-k) k i).sub (exWeight_row D (L-(k+s)) (k+s) i)).tsum_le_tsum (hpoint i)
      ((exWeight_row D (L-u) u i).sub (exWeight_row D (L-u) (u+d) i))
  simp only [Summable.tsum_sub (exWeight_row D _ _ _) (exWeight_row D _ _ _)] at hrows
  have hleft := exWeight_outer D (by omega : 2 ≤ L-k) k
  have hleft' := exWeight_outer D (by omega : 2 ≤ L-(k+s)) (k+s)
  have hright := exWeight_outer D (by omega : 2 ≤ L-u) u
  have hright' := exWeight_outer D (by omega : 2 ≤ L-u) (u+d)
  have h := (hleft.sub hleft').tsum_le_tsum hrows (hright.sub hright')
  change (∑' i, ((∑' j, exWeight D (L-k) k i j) -
      ∑' j, exWeight D (L-(k+s)) (k+s) i j)) ≤
    ∑' i, ((∑' j, exWeight D (L-u) u i j) - ∑' j, exWeight D (L-u) (u+d) i j) at h
  rw [hleft.tsum_sub hleft', hright.tsum_sub hright'] at h
  simpa only [exWeight_row_eq, SpectralPairData.bss] using h

end Spectral

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}

local notation "S" => NovSpatialTorus l

/-- The same-period comparison applies to both components of the actual
native complex mark. Its first measurement uses the original period. -/
theorem complexThermalReference_sub_le_samePeriodOutgoing (F : ComplexSlabMark S w)
    {u k s d : ℕ} (huk : u ≤ k) (hfit : 2*w+k+s+2 ≤ l.val) (hsd : s ≤ d) :
    complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s) ≤
      complexOutgoingThermalDecrement l hβ F (l.val-2*w-u) u d := by
  let Re := unitCapSpecData l hβ F.rePart F.re_gaugeInvariant
  let Im := unitCapSpecData l hβ F.imPart F.im_gaugeInvariant
  have hz : 0 ≤ normPartition l hβ l.val := tsum_nonneg (fun i => Re.pow_nonneg' i _)
  have hr := bss_sub_le_samePeriodOutgoing Re huk (show k+s+2 ≤ l.val-2*w by omega) hsd
  have hi := bss_sub_le_samePeriodOutgoing Im huk (show k+s+2 ≤ l.val-2*w by omega) hsd
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F (by omega) u d]
  unfold complexThermalReference
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hz
  exact (add_sub_add_comm ..).le.trans (add_le_add hr hi)

/-- At a common earlier reference lag, the two OS orientations on the same
spatial Wilson slice supply a two-sided thermal bound. -/
theorem abs_complexThermalReference_sub_le_samePeriodOutgoing (F : ComplexSlabMark S w)
    {u k s d : ℕ} (hk : 2 ≤ k) (huk : u ≤ k) (hufit : u ≤ l.val-2*w-(k+s))
    (hfit : 2*w+k+s+2 ≤ l.val) (hsd : s ≤ d) :
    |complexThermalReference l hβ F k - complexThermalReference l hβ F (k+s)| ≤
      max (complexOutgoingThermalDecrement l hβ F (l.val-2*w-u) u d)
        (complexOutgoingThermalDecrement l hβ (reflectComplexSlabMark S F) (l.val-2*w-u) u d) := by
  apply abs_complexThermalReference_sub_le_of_reflect l hβ F hk hfit
  · exact (complexThermalReference_sub_le_samePeriodOutgoing l hβ F huk hfit hsd).trans
      (le_max_left _ _)
  · dsimp only
    exact (complexThermalReference_sub_le_samePeriodOutgoing l hβ _ hufit (by omega) hsd).trans
      (le_max_right _ _)

/-- The first cylindrical reference uses the very same spatial size, period
and normalization as the original thermal comparison. Only the second
reference extends the outgoing leg. -/
theorem samePeriodOutgoing_eq_native_sub_extended {m : ℕ}
    (F : ComplexSlabMark S (m+1)) {u d : ℕ} (hu : 1 ≤ u)
    (hfit : 2*(m+1)+u+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*(m+1)-u) u d =
      complexCylinderPair l (β := β) F l.val u (by omega) -
        (normPartition l hβ (l.val+d) / normPartition l hβ l.val) *
          complexCylinderPair l (β := β) F (l.val+d) (u+d) (by omega) -
        (complexStationaryLaunchCorr l (β := β) F u -
          complexStationaryLaunchCorr l (β := β) F (u+d)) / normPartition l hβ l.val := by
  have hZ : 0 < normPartition l hβ l.val := zero_lt_one.trans_le
    (one_le_normPartition_at l hβ (by omega))
  rw [complexOutgoingThermalDecrement_eq_cylinders_sub_stationary l hβ F
    (by omega) hu (R := l.val) (T := l.val+d) (by omega) rfl, div_self hZ.ne', one_mul]

end Wilson

#print axioms complexThermalReference_sub_le_samePeriodOutgoing
#print axioms abs_complexThermalReference_sub_le_samePeriodOutgoing
#print axioms samePeriodOutgoing_eq_native_sub_extended

end NovemberBridge.WilsonSamePeriodThermalDecrement
