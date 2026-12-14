import MathIR.YM.ThermalPartitionPurity
import MathIR.YM.SU2PhysicalTransferEigenbasisBridge
import MathIR.YM.SU2PeriodicPressureErrorBridge

/-!
# A sharp partition-ratio test for Wilson transfer energies

Compare unmarked partition functions on the same spatial slice at periods `R` and `2 * R`.
The normalized excited Boltzmann weight is bounded by the unique two-level spectrum with
the stated thermal purity. The resulting estimate applies to each positive transfer eigenvalue
above the vacuum. Volume- and cutoff-uniform control of the partition ratio is a separate input.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2PeriodicPartitionPurity

open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.ThermalPartitionPurity
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonAreaLaw
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicTemporalWindingClusterTrace
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PeriodicAllLinksHaarBridge
open MathIR.YM.SU2PeriodicCylinderClusterLift
open MathIR.YM.SU2PeriodicKPInstantiation
open MathIR.YM.SU2PeriodicPressureError

noncomputable section

/-- All-link Wilson Haar partition function at temporal length `R`. -/
def allLinksZ (S : SpatialSlice) (β : ℝ) (R : ℕ) [NeZero R] : ℝ :=
  wilsonZ (prodHaar (PerLink S R) su2HaarOnSU2) β (allPerPlaqs S R)

private theorem allLinksZ_eq_normalized_trace_mul (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (V : PrincipalEigenpair S β) (R : ℕ) [NeZero R] (hR : 2 ≤ R) :
    allLinksZ S β R = Zth (physExcitationEnergy S hβ V) R * V.r0 ^ R := by
  rw [allLinksZ, wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S R hp0,
    full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
  exact (eq_div_iff (pow_ne_zero _ V.r0_pos.ne')).mp
    (physZth_eq_normalized_seamGauge S hβ V R hR).2.1 |>.symm

/-- The all-link partition ratio exactly equals physical thermal purity. The normalization by
the leading eigenvalue cancels using the same spatial slice and bare coupling twice. -/
theorem allLinksZ_ratio_eq_thermal_purity (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (V : PrincipalEigenpair S β) (R : ℕ) [NeZero R] [NeZero (2 * R)] (hR : 2 ≤ R) :
    allLinksZ S β (2 * R) / (allLinksZ S β R) ^ 2 =
      Zth (physExcitationEnergy S hβ V) (2 * (R : ℝ)) /
        (Zth (physExcitationEnergy S hβ V) R) ^ 2 := by
  have hR2 : 2 ≤ 2 * R := by omega
  have hpos : 0 < Zth (physExcitationEnergy S hβ V) R :=
    zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ V R hR).2.2
  rw [allLinksZ_eq_normalized_trace_mul S hp0 hβ V _ hR2,
    allLinksZ_eq_normalized_trace_mul S hp0 hβ V _ hR, Nat.cast_mul, Nat.cast_ofNat,
    Nat.mul_comm 2 R, pow_mul, mul_pow]
  field_simp [V.r0_pos.ne', hpos.ne']

/-- Any excited Boltzmann weight is bounded by the sharp two-level threshold of the actual
Wilson partition ratio. The same estimate bounds the sum of all excited weights. -/
theorem allLinksZ_purity_controls_excitation (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (V : PrincipalEigenpair S β) (R : ℕ) [NeZero R] [NeZero (2 * R)] (hR : 2 ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hqlt : q < 1)
    (hP : twoLevelPurity q ≤ allLinksZ S β (2 * R) / (allLinksZ S β R) ^ 2) :
    excZ (physExcitationEnergy S hβ V) R (physZeroIdx S hβ V) ≤ q ∧
      ∀ k : physPosIdx S hβ, k ≠ physZeroIdx S hβ V →
        Real.exp (-((R : ℝ) * physExcitationEnergy S hβ V k)) ≤ q := by
  have hR2 : 2 ≤ 2 * R := by omega
  have hs := (physZth_eq_normalized_seamGauge S hβ V R hR).1
  have hs2 := (physZth_eq_normalized_seamGauge S hβ V (2 * R) hR2).1
  rw [Nat.cast_mul, Nat.cast_ofNat] at hs2
  rw [allLinksZ_ratio_eq_thermal_purity S hp0 hβ V R hR] at hP
  have hex := excZ_le_of_partition_purity (physZeroIdx S hβ V)
    (physExcitationEnergy_zero S hβ V) (physExcitationEnergy_nonneg S hβ V)
    (Nat.cast_nonneg R) hq hqlt hs hs2 hP
  refine ⟨hex, fun k hk => ?_⟩
  have hs' := hs.of_nonneg_of_le
    (g := fun k => if k = physZeroIdx S hβ V then 0 else
      Real.exp (-((R : ℝ) * physExcitationEnergy S hβ V k)))
    (fun i => by split <;> positivity) (fun i => by
      split
      · exact (Real.exp_pos _).le
      · rfl)
  apply le_trans _ hex
  simpa only [excZ, if_neg hk] using hs'.le_tsum k (fun i _ => by split <;> positivity)

/-- A fixed physical time test yields a physical energy bound on the same Wilson transfer
operator. If the test holds over several cutoffs, the same `M` applies at every cutoff. -/
theorem allLinksZ_purity_gap_in_physical_units (S : SpatialSlice)
    (hp0 : Function.Injective S.p0) {β : ℝ} (hβ : 0 ≤ β)
    (V : PrincipalEigenpair S β) (R : ℕ) [NeZero R] [NeZero (2 * R)] (hR : 2 ≤ R)
    {a M : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hP : twoLevelPurity (Real.exp (-((R : ℝ) * (a * M)))) ≤
      allLinksZ S β (2 * R) / (allLinksZ S β R) ^ 2) :
    ∀ k : physPosIdx S hβ, k ≠ physZeroIdx S hβ V →
      M ≤ physExcitationEnergy S hβ V k / a := by
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hq0 := (Real.exp_pos (-((R : ℝ) * (a * M)))).le
  have hqlt : Real.exp (-((R : ℝ) * (a * M))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  intro k hk
  have h := Real.exp_le_exp.mp
    ((allLinksZ_purity_controls_excitation S hp0 hβ V R hR hq0 hqlt hP).2 k hk)
  have hmul : (R : ℝ) * (a * M) ≤ (R : ℝ) * physExcitationEnergy S hβ V k := by
    linarith only [h]
  exact (le_div_iff₀ ha).mpr (by
    rw [mul_comm M a]
    exact le_of_mul_le_mul_left hmul hRpos)

/-- At strong coupling the common-cutoff polymer pressure comparison gives a quantitative lower
bound on actual partition purity, without computing a principal transfer eigenpair. The volume
factor is explicit and the estimate holds for every spatial size and admissible period. -/
theorem allLinksZ_ratio_ge_of_strongCoupling (L R : ℕ) [NeZero L] [NeZero R] [NeZero (2 * R)]
    (hR : 3 ≤ R) {r β : ℝ} (hr : 1 < r) (hβ : 0 ≤ β) (hβle : β ≤ perKPBeta0 r) :
    Real.exp (-((2 * (R : ℝ)) *
      (((9 / 100 : ℝ) * (L : ℝ) ^ 3) / (r ^ (R - 2) * (r - 1))))) ≤
      allLinksZ (spatialTorus3D L) β (2 * R) / (allLinksZ (spatialTorus3D L) β R) ^ 2 := by
  let S := spatialTorus3D L
  have hR2 : 2 ≤ 2 * R := by omega
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hp0 := spatialTorus3D_p0_injective L
  let V := MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair S β
  have hZpos (n : ℕ) [NeZero n] (hn : 2 ≤ n) : 0 < allLinksZ S β n := by
    rw [allLinksZ_eq_normalized_trace_mul S hp0 hβ V n hn]
    exact mul_pos (zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ V n hn).2.2)
      (pow_pos V.r0_pos n)
  have hZeq (n : ℕ) [NeZero n] : allLinksZ S β n =
      seamGaugeProjectedCyclicKernelIntegral S β n := by
    rw [allLinksZ, wilsonZ_perLink_eq_full4DPeriodicWilsonPartition S n hp0,
      full4DPeriodicWilsonPartition_eq_seamGaugeProjectedCyclicKernelIntegral]
  have hcomp := (abs_le.mp
    (spatialTorus3D_per_period_pressure_diff_le L R (2 * R) hR (by omega) hr hβ hβle)).2
  change _ ≤ allLinksZ S β (2 * R) / (allLinksZ S β R) ^ 2
  rw [← hZeq R, ← hZeq (2 * R), Nat.cast_mul, Nat.cast_ofNat] at hcomp
  rw [← Real.exp_log (div_pos (hZpos _ hR2) (pow_pos (hZpos _ (by omega)) _))]
  apply Real.exp_le_exp.mpr
  rw [Real.log_div (hZpos _ hR2).ne' (pow_ne_zero _ (hZpos _ (by omega)).ne'),
    Real.log_pow]
  have hscaled := mul_le_mul_of_nonneg_left hcomp (show 0 ≤ 2 * (R : ℝ) by positivity)
  have hleft : 2 * (R : ℝ) *
      (Real.log (allLinksZ S β R) / (R : ℝ) -
        Real.log (allLinksZ S β (2 * R)) / (2 * (R : ℝ))) =
      2 * Real.log (allLinksZ S β R) - Real.log (allLinksZ S β (2 * R)) := by
    field_simp [hRpos.ne']
  rw [hleft] at hscaled
  linarith only [hscaled]

/-- On the explicit strong-coupling window, the finite torus with 64 sites on each spatial axis
and 64 time slices passes the sharp purity threshold for total excited thermal weight `1/2`. -/
theorem allLinksZ_64_purity_at_least_five_ninths {β : ℝ} (hβ : 0 ≤ β)
    (hβle : β ≤ perKPBeta0 2) :
    (5 / 9 : ℝ) ≤ allLinksZ (spatialTorus3D 64) β (2 * 64) /
      (allLinksZ (spatialTorus3D 64) β 64) ^ 2 := by
  refine le_trans ?_ (allLinksZ_ratio_ge_of_strongCoupling 64 64 (by norm_num)
    (by norm_num) hβ hβle)
  have h := Real.add_one_le_exp (-((2 * (64 : ℝ)) *
    (((9 / 100 : ℝ) * (64 : ℝ) ^ 3) / ((2 : ℝ) ^ (64 - 2 : ℕ) * (2 - 1)))))
  refine le_trans ?_ h
  norm_num

/-- On the 64-period strong-coupling test, the combined excited Boltzmann weight is at most
one half and every excited positive transfer state has energy at least `log 2 / 64` in lattice
units. This is a finite-torus instantiation of the partition-only criterion. -/
theorem physicalTransfer_64_excZ_and_gap_of_strongCoupling {β : ℝ} (hβ : 0 ≤ β)
    (hβle : β ≤ perKPBeta0 2) (V : PrincipalEigenpair (spatialTorus3D 64) β) :
    excZ (physExcitationEnergy (spatialTorus3D 64) hβ V) 64
      (physZeroIdx (spatialTorus3D 64) hβ V) ≤ 1 / 2 ∧
    ∀ k : physPosIdx (spatialTorus3D 64) hβ, k ≠ physZeroIdx (spatialTorus3D 64) hβ V →
      Real.log 2 / 64 ≤ physExcitationEnergy (spatialTorus3D 64) hβ V k := by
  have hthreshold : twoLevelPurity (1 / 2) = 5 / 9 := by norm_num [twoLevelPurity]
  have hP := allLinksZ_64_purity_at_least_five_ninths hβ hβle
  rw [← hthreshold] at hP
  have hc := allLinksZ_purity_controls_excitation (spatialTorus3D 64)
    (spatialTorus3D_p0_injective 64) hβ V 64 (by norm_num)
    (q := 1 / 2) (by norm_num) (by norm_num) hP
  refine ⟨by simpa only [Nat.cast_ofNat] using hc.1, fun k hk => ?_⟩
  have hq : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have he := hc.2 k hk
  rw [← hq] at he
  have hle := Real.exp_le_exp.mp he
  rw [Nat.cast_ofNat] at hle
  exact (div_le_iff₀ (by norm_num : 0 < (64 : ℝ))).2 (by linarith)

end

end MathIR.YM.SU2PeriodicPartitionPurity

#print axioms MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ_ratio_eq_thermal_purity
#print axioms MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ_purity_controls_excitation
#print axioms MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ_purity_gap_in_physical_units

#print axioms MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ_ratio_ge_of_strongCoupling
#print axioms MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ_64_purity_at_least_five_ninths

#print axioms MathIR.YM.SU2PeriodicPartitionPurity.physicalTransfer_64_excZ_and_gap_of_strongCoupling
